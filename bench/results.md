
### µs per randomize() (lower is better; % = calls that failed)

| case | rustrand-fast | rustrand-uniform | rustrand-hybrid | pyvsc | constrainedrandom | verilator |
|---|---|---|---|---|---|---|
| B1 solve_before | 2.1 | 1.9 | 1.5 | 1,302 | 5.5 | 5,205 |
| B2 implication | 6.1 | 21 | 1.4 | 1,578 | 4.5 | 877 |
| B3 dist | 1.6 | 1.6 | 3.3 | 982 | 2.7 | 1,962 |
| B4 sorted_sum | 73 | 1,440 | 5.9 | 6,461 | 3,055 (100% fail) | 4,086 |
| B5 checker8 | 416 | 432 | 77 | 6,787 | 419,955 (100% fail) | 3,991 |
| B6 factor | 5,325 (100% fail) | 5,203 (100% fail) | 7,366 | 25,631 | 33 (100% fail) | 72,845 |
| B7 perm16 | 591 | 818 | 981 | 12,550 | 873 | 223,152 |
| B8 instr | 20 | 94 | 5.4 | 4,315 | 16 | 5,743 |
| B9 align4k | 55 | 55 | 1.0 | 1,556 | 39 (100% fail) | 1,001 |

### distribution metric vs exact

| case | exact | rustrand-fast | rustrand-uniform | rustrand-hybrid | pyvsc | constrainedrandom | verilator |
|---|---|---|---|---|---|---|---|
| B1 solve_before | P(s=1) = 0.500 | 0.543 | 0.543 | 0.495 | 0.516 | 0.000 | 0.501 |
| B2 implication | P(x=0) = 0.0013 | 0.2480 | 0.0010 | 0.0020 | 0.0305 | 0.0010 | 0.0005 |
| B3 dist | max err = 0.000 | 0.015 | 0.015 | 0.015 | 0.009 | 0.011 | 0.014 |
| B4 sorted_sum | E[d0] = 6.810 | 25.227 | 25.122 | 7.027 | 10.519 | 4.000 (n=7) | 4.354 |
| B5 checker8 | P(b0=1) = 0.500 | 0.478 | 0.478 | 0.496 | 0.499 | — | 0.500 |
| B6 factor | correct = 1.000 | 1.000 (n=5) | 1.000 (n=5) | 1.000 | 1.000 | — | 1.000 (n=238) |
| B7 perm16 | P(a0=0) = 0.062 | 0.064 | 0.064 | 0.064 | 0.076 | 0.066 | 0.032 (n=31) |
| B8 instr | P(load) = 0.200 | 0.206 | 0.194 | 0.194 | 0.191 | 0.000 | 0.214 |
| B9 align4k | P(low) = 0.500 | 0.494 | 0.494 | 0.517 | 0.504 | 0.333 (n=9) | 0.500 |

### rustrand-hybrid: engine chosen per partition and one-time first-call cost

| case | engine | BDD nodes | first call (build), ms | steady-state µs |
|---|---|---|---|---|
| B1 solve_before | bdd | 100 | 0.1 | 1.5 |
| B2 implication | bdd | 84 | 0.1 | 1.4 |
| B3 dist | bdd | 129 | 0.1 | 3.3 |
| B4 sorted_sum | bdd | 1,134,894 | 812.3 | 5.9 |
| B5 checker8 | bdd | 215,257 | 69.2 | 77.5 |
| B6 factor | smt | — | 1,706.7 | 7,365.9 |
| B7 perm16 | search | — | 1,518.8 | 980.9 |
| B8 instr | bdd | 385 | 0.2 | 5.4 |
| B9 align4k | bdd | 116 | 0.0 | 1.0 |
