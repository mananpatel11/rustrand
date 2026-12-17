"""PyVSC port of SPEC.md.   python3 pyvsc_bench.py <case> <N> <cap_s>"""
import sys, vsc
from harness import run, mean, dist_err, checker_ok, instr_ok

@vsc.randobj
class B1:
    def __init__(self):
        self.s = vsc.rand_bit_t(1); self.d = vsc.rand_bit_t(32)
    @vsc.constraint
    def c(self):
        with vsc.implies(self.s == 1):
            self.d == 0
        vsc.solve_order(self.s, self.d)

@vsc.randobj
class B2:
    def __init__(self):
        self.x = vsc.rand_bit_t(8); self.y = vsc.rand_bit_t(8)
    @vsc.constraint
    def c(self):
        self.x < 4
        with vsc.implies(self.x == 0):
            self.y == 0

@vsc.randobj
class B3:
    def __init__(self):
        self.k = vsc.rand_bit_t(8)
    @vsc.constraint
    def c(self):
        vsc.dist(self.k, [vsc.weight(0, 1), vsc.weight(1, 3), vsc.weight(2, 2), vsc.weight(3, 2)])

@vsc.randobj
class B4:
    def __init__(self):
        self.d = vsc.rand_list_t(vsc.uint8_t(), 8)
    @vsc.constraint
    def c(self):
        for i in range(8):
            self.d[i] < 100
            if i > 0:
                self.d[i] >= self.d[i-1]
        self.d.sum < 400

@vsc.randobj
class B5:
    def __init__(self):
        self.b = vsc.rand_list_t(vsc.bit_t(1), 64)
    @vsc.constraint
    def c(self):
        for i in range(64):
            if i % 8:
                self.b[i] != self.b[i-1]
            if i >= 8:
                self.b[i] != self.b[i-8]

@vsc.randobj
class B6:
    # x,y declared 32-bit (+ <65536) so the product is computed at 32 bits, as in SV
    def __init__(self):
        self.x = vsc.rand_bit_t(32); self.y = vsc.rand_bit_t(32); self.z = vsc.rand_bit_t(32)
    @vsc.constraint
    def c(self):
        self.x < 65536; self.y < 65536
        self.z == 0x6161
        self.x * self.y == self.z
        self.x < self.z; self.y < self.z; self.x < self.y

@vsc.randobj
class B7:
    def __init__(self):
        self.a = vsc.rand_list_t(vsc.uint8_t(), 16)
    @vsc.constraint
    def c(self):
        with vsc.foreach(self.a, idx=True) as i:
            self.a[i] < 16
        vsc.unique(self.a)

@vsc.randobj
class B8:
    def __init__(self):
        self.op = vsc.rand_bit_t(8); self.rd = vsc.rand_bit_t(8); self.rs = vsc.rand_bit_t(8)
        self.rt = vsc.rand_bit_t(8); self.imm = vsc.rand_bit_t(16)
    @vsc.constraint
    def c(self):
        vsc.dist(self.op, [vsc.weight((0, 9), 100), vsc.weight((10, 11), 40), vsc.weight((12, 13), 30), vsc.weight((14, 15), 30)])
        self.rd.inside(vsc.rangelist(vsc.rng(1, 8)))
        self.rs.inside(vsc.rangelist(vsc.rng(0, 8), 28))
        self.rt.inside(vsc.rangelist(vsc.rng(0, 8)))
        with vsc.if_then((self.op >= 10) & (self.op <= 13)):
            self.rs == 28; self.imm % 4 == 0; self.imm < 256
        with vsc.else_then:
            self.rs != 28
        with vsc.implies(self.op >= 14):
            self.imm < 8

@vsc.randobj
class B9:
    def __init__(self):
        self.addr = vsc.rand_bit_t(32)
    @vsc.constraint
    def c(self):
        self.addr % 4096 == 0
        self.addr.inside(vsc.rangelist(vsc.rng(0x10000000, 0x1FFFFFFF), vsc.rng(0x80000000, 0x8FFFFFFF)))

CASES = {
 "B1": (B1, lambda o: not o.s or o.d == 0, lambda o: int(o.s), mean),
 "B2": (B2, lambda o: o.x < 4 and (o.x != 0 or o.y == 0), lambda o: int(o.x == 0), mean),
 "B3": (B3, lambda o: o.k <= 3, lambda o: int(o.k), dist_err),
 "B4": (B4, lambda o: all(o.d[i] < 100 for i in range(8)) and all(o.d[i] >= o.d[i-1] for i in range(1, 8)) and sum(o.d[i] for i in range(8)) < 400,
        lambda o: int(o.d[0]), mean),
 "B5": (B5, lambda o: checker_ok([int(o.b[i]) for i in range(64)]), lambda o: int(o.b[0]), mean),
 "B6": (B6, lambda o: (o.x, o.y, o.z) == (97, 257, 0x6161), lambda o: 1, mean),
 "B7": (B7, lambda o: sorted(int(o.a[i]) for i in range(16)) == list(range(16)), lambda o: int(o.a[0] == 0), mean),
 "B8": (B8, instr_ok, lambda o: int(10 <= o.op <= 11), mean),
 "B9": (B9, lambda o: o.addr % 4096 == 0 and (0x10000000 <= o.addr <= 0x1FFFFFFF or 0x80000000 <= o.addr <= 0x8FFFFFFF),
        lambda o: int(o.addr < 0x80000000), mean),
}

if __name__ == "__main__":
    c, n, cap = sys.argv[1], int(sys.argv[2]), float(sys.argv[3])
    make, legal, metric, fin = CASES[c]
    run("pyvsc", c, make, legal, metric, fin, n, cap)
