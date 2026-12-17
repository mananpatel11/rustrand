# crbench — open constrained-random solver benchmark

Nine SystemVerilog-style constraint problems (see `SPEC.md`), each ported to:

| tool | version | how it solves | port |
|---|---|---|---|
| `rustrand` (this repo), Fast and Uniform modes | 0.1 | backtracking + interval propagation; Uniform weights by solution counts | `../rustrand/examples/crbench.rs` |
| `rustrand` Hybrid mode (default) | 0.2 | per-partition: cached BDD → Z3 bit-vectors (nonlinear) → search | same |
| PyVSC | 1.1.0 | Boolector SMT + randomized "swizzling" | `pyvsc_bench.py` |
| constrainedrandom | 1.3.0 | random sampling + python-constraint CSP fallback | `cr_bench.py` |
| Verilator | 5.054 | SV `randomize()` compiled to SMT-LIB2, solved by Z3 | `sv/B*.sv` |

Run (needs `pip install pyvsc constrainedrandom`, Z3 on PATH, Verilator ≥ 5.054):

    VERILATOR=/path/to/bin/verilator python3 run_all.py 2000 20   # N calls, seconds cap per cell
    python3 table.py > results.md

Method: one object, one warm-up `randomize()` (model building, solver
start-up, BDD compilation; reported separately for rustrand-hybrid), then
`randomize()` called N times (or until the cap), every result checked by an
independent legality function, wall time per call.
Verilator time = (run with N) − (run with 1), so process start, elaboration and
Z3 start-up are excluded. Single core, 2-vCPU cloud VM, nothing else running.
These are open-source tools only: commercial simulator licences forbid
publishing benchmark results.

Port notes:
* PyVSC `weight((lo,hi), w)` spreads `w` over the range (SV `:/`); the port
  uses that.
* PyVSC B6 declares x, y as 32-bit with `< 65536` so the product is 32-bit,
  as in SV.
* constrainedrandom has no `solve…before`; `order=` is the closest feature.
* rustrand-hybrid's SMT tier needs `z3` on PATH (set `RUSTRAND_NO_SMT=1` to disable).

Results: see `results.md`.
