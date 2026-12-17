# rustrand

SystemVerilog-style **constrained random** for Rust: `rand`/`randc`, constraint blocks, `soft`, `dist`, `solve…before`, `inside`, implication, `if/else`, `foreach`, `unique`, `rand_mode`, `constraint_mode`, inline `randomize() with`, `pre/post_randomize`, and per-object random stability.

The default solver is a hybrid: each independent group of variables goes to a cached BDD (exact uniform sampling), Z3 over bit-vectors (nonlinear constraints), or randomized search as a last resort. The repo also contains **crbench**, a nine-problem benchmark with exact answers, run against PyVSC, constrainedrandom and Verilator.

No Rust crate dependencies; the proc macros are hand-written (no `syn`/`quote`). The SMT tier needs `z3` on `PATH` (set `RUSTRAND_NO_SMT=1` to turn it off).

```bash
cargo test                                                   # unit and feature tests
cargo run --release -p rustrand --example distribution       # solver mode vs. distribution
cargo run --release -p rustrand --example crbench -- hybrid  # one crbench run
```

## Headline results

From [`bench/results.md`](bench/results.md) (time per `randomize()` call after a warm-up call):

| | rustrand hybrid | PyVSC 1.1.0 | Verilator 5.054 | constrainedrandom 1.3.0 |
|---|---|---|---|---|
| Time per call | 1 µs – 7.4 ms | 1.0 – 25.6 ms | 0.9 – 223 ms | fails 4 of 9 |
| B4 mean of first value (exact 6.81) | 7.03 | 10.52 | 4.35 (n = 325) | 4.00 (n = 7) |
| B2 rare case (exact 0.0013) | 0.0020 | 0.0305 | 0.0005 | 0.0010 |

rustrand hybrid had the lowest time per call on 7 of the 9 problems. On B3 (`dist`) and B7 (16-value permutation), rustrand's search-only fast mode and constrainedrandom were faster. constrainedrandom failed every call on B4, B5, B6 and B9.

See [`bench/README.md`](bench/README.md) for the method and how to rerun it.

## Using it

```rust
rustrand::randclass! {
    pub struct BusTxn {
        pub rand  addr:  u32,
        pub rand  len:   u8,
        pub randc id:    u8,
        pub rand  kind:  u8,
        pub rand  write: bool,
        pub       tag:   u16,            // not random; readable from constraints
    }
    constraint c_addr  { addr % 4 == 0; addr inside { [0x1000:0x1FFF], [0x8000:0x8FFF] }; }
    constraint c_len   { len inside {1, 2, 4, 8}; (kind == 0) -> (len == 1); }
    constraint c_soft  { soft len == 4; }
    constraint c_kind  { kind dist { 0 := 1, 1 := 3, [2:3] :/ 4 }; }
    constraint c_write { if (write) { addr < 0x8000; } else { len <= 4; } }
    constraint order   { solve kind before len; }
    post_randomize     { self.tag = self.addr as u16; }
}

let mut t = BusTxn::default();
t.randomize()?;
let lim = 0x1100;
rustrand::randomize_with!(t, |addr, len| { addr < lim; len != 8; })?;   // SV: randomize() with {...}
t.constraint_mode("c_soft", false);
t.rand_mode("addr", false);
```

Arrays work the SV way:

```rust
rustrand::randclass! {
    pub struct Packet { pub rand data: [u8; 8], pub rand ids: [u8; 4] }
    constraint c_data { foreach (data[i]) { if (i > 0) data[i] >= data[i-1]; data[i] < 100; } }
    constraint c_sum  { data.sum() < 400; }
    constraint c_ids  { unique { ids }; foreach (ids[i]) ids[i] < 4; }
}
```

**Solver.** Randomized backtracking with interval narrowing of each variable's
domain, three-valued forward checking, and HC4-style bounds propagation through
`+ - *const` and comparisons. The propagation is what makes `sum()` constraints
practical. Soft constraints are resolved greedily by priority (later beats
earlier, inline beats class). An unsatisfiable problem returns a **minimal
conflicting set of constraint blocks** (deletion-based unsat core), e.g.
`Unsat { blocks: ["c_len", "inline"] }`.

**Hybrid mode (default).** Each `randomize()` splits the constraints into
independent partitions (union-find over shared variables) and gives each
one the cheapest engine that handles it exactly:

```
partition ──► BDD    bit-blasted ROBDD (src/bdd.rs, src/bitblast.rs), compiled once
          │          and cached per thread; exact LRM sampling: state inputs plugged
          │          in, randc / solve-before / dist variables chosen first from the
          │          BDD's projection, the rest drawn by a uniform counting walk
          ├─► SMT    if the BDD is unsupported or too big (1-4M nodes / 1.5 s) and the
          │          partition multiplies or divides two variables: Z3 over QF_BV,
          │          width from range analysis, partition kept loaded across calls
          └─► search otherwise (the Uniform engine below)
```

Non-random fields become *state inputs* of the BDD, so one compiled BDD
serves every value of them. When that blows up (the MIPS generator's
`pos + imm + 2 < len` over 16-bit state), the partition goes to search,
so Hybrid is never slower than Uniform by more than the one-time build attempt.
Results: [`bench/results.md`](bench/results.md).

**Distribution is the interesting part.** The solver has two modes:

* `Mode::Uniform` (search only): each value is weighted by the number of
  complete solutions it leads to. This is what IEEE 1800 §18.5.10 asks for.
  Counting is memoized, but it's exponential in general, so it is capped and
  falls back per step (the fallbacks are counted in `Stats`).
* `Mode::Fast`: each variable is drawn uniformly, in order. It's cheap, but
  the results depend on the order the solver picks variables in.

Results from `examples/distribution.rs` (20k samples each):

| problem | strategy | measured | exact |
|---|---|---|---|
| `x<4; (x==0) -> (y==0)` → P(x==0) | Uniform | 0.12 % | 0.13 % |
| | Fast | 25.2 % | 25 % (per-var) |
| | Uniform + `solve x before y` | 25.2 % | 25 % |
| 8 sorted bytes <100, sum<400 → E[data[0]] | Uniform (capped) | 24.5 (1,375 µs) | **6.81** |
| | Fast | 24.4 (71 µs) | **6.81** |

The first row reproduces the LRM's `solve…before` example exactly. The second
shows where a search-based solver stops being uniform: 1.7×10¹¹ solutions is
beyond explicit counting, which is why commercial solvers use BDDs and #SAT.

**Deliberate differences from SV:**
* Constraint arithmetic uses mathematical integers (i128), not
  width-truncated vectors, so `a + b < 10` on 8-bit fields doesn't wrap. This
  removes a classic SV trap.
* Fields used by inline constraints must be listed, as in
  `randomize_with!(t, |addr| {...})`. Every other identifier comes from the
  Rust scope. That makes the SV `local::` shadowing bug impossible.
* Rand fields are `bool`/integers ≤ 64 bits, or fixed arrays of them. There
  are no dynamic arrays, enums or object handles yet. Array indices in
  constraints must be constants or `foreach` variables.
* `randclass!` derives `Clone`, `Debug` and `Default` itself, so don't derive
  them again.

## Limitations

* No dynamic arrays, enums, object handles, `randcase` or `std::randomize` yet.
* BDDs are capped at 4M nodes and 1.5 s of build time (`RUSTRAND_BDD_LIMIT`); bigger partitions fall back to Z3 or search, which are not uniform.
* The Z3 tier gives correct, spread-out solutions, not uniform ones.
* Constraint arithmetic uses mathematical integers rather than SV's width-truncated vectors.

## License

Licensed under either of [Apache License, Version 2.0](LICENSE-APACHE) or [MIT license](LICENSE-MIT), at your option.
