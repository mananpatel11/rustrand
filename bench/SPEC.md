# crbench — a small open benchmark for constrained-random solvers

Each case is written once in SystemVerilog terms and ported to every solver.
Every port runs `randomize()` repeatedly on ONE object (as a UVM sequence
does), up to N calls or a time cap, and reports:

* `us`     — mean wall time per randomize() call (setup excluded where possible)
* `fail`   — calls that returned failure / raised / produced an illegal value
* `metric` — a distribution statistic with a known exact answer (where defined)

| id | case | source / why | metric (exact) |
|----|------|--------------|----------------|
| B1 | `solve_before`: `rand bit s; rand bit[31:0] d; s -> d==0; solve s before d` | IEEE 1800 §18.5.10 example | P(s==1) = 0.5 |
| B2 | `implication`: `x,y:u8; x<4; (x==0)->(y==0)` | uniformity over the joint space | P(x==0) = 1/769 = 0.130% |
| B3 | `dist`: `k:u8; k dist {0:=1, 1:=3, [2:3]:/4}` | weighted distribution | max abs error vs [.125,.375,.25,.25] |
| B4 | `sorted_sum`: `d[8]:u8; d[i]<100; d[i]>=d[i-1]; sum<400` | array + sum (bounds propagation) | E[d[0]] = 6.81 |
| B5 | `checker8`: 8x8 bits, every cell differs from its left and upper neighbour | constrainedrandom issue #2 (PyVSC vs constrainedrandom) | only 2 solutions; P(cell[0][0]==1)=0.5 |
| B6 | `factor`: `x,y:u16; z:u32; z==0x6161; x*y==z; x<z; y<z; x<y` | Verilator constrained-random blog example (narrowed to 16-bit factors so no overflow) | unique solution (97, 257) |
| B7 | `perm16`: `a[16]:u8; a[i]<16; unique{a}` | permutation / all-different | P(a[0]==0) = 1/16 |
| B8 | `instr`: op dist over 4 classes, register pool, mem ops `rs==28, imm%4==0, imm<256`, branches `imm<8` | typical CPU sequence item | P(op class LOAD) = 0.2 |
| B9 | `align4k`: `addr:u32; addr%4096==0; addr inside {[0x10000000:0x1FFFFFFF],[0x80000000:0x8FFFFFFF]}` | big sparse domain | P(low range) = 0.5 |
