"""constrainedrandom port of SPEC.md.   python3 cr_bench.py <case> <N> <cap_s>
SV `inside`/`dist` map to `domain=`; everything else is a Python predicate,
which is how the library is meant to be used."""
import sys, random
from constrainedrandom import RandObj
from constrainedrandom.utils import unique
from harness import run, mean, dist_err, checker_ok, instr_ok

def R():
    return RandObj(random.Random(12345))

def b1():
    o = R()
    o.add_rand_var('s', domain=range(2), order=0)
    o.add_rand_var('d', bits=32, order=1)
    o.add_constraint(lambda s, d: not s or d == 0, ('s', 'd'))
    return o

def b2():
    o = R()
    o.add_rand_var('x', bits=8); o.add_rand_var('y', bits=8)
    o.add_constraint(lambda x: x < 4, ('x',))
    o.add_constraint(lambda x, y: x != 0 or y == 0, ('x', 'y'))
    return o

def b3():
    o = R(); o.add_rand_var('k', domain={0: 1, 1: 3, 2: 2, 3: 2}); return o

def b4():
    o = R()
    o.add_rand_var('d', domain=range(100), length=8, list_constraints=[
        lambda l: all(l[i] >= l[i-1] for i in range(1, len(l))), lambda l: sum(l) < 400])
    return o

def b5():
    o = R()
    o.add_rand_var('b', domain=range(2), length=64, list_constraints=[checker_ok])
    return o

def b6():
    o = R()
    o.add_rand_var('x', bits=16); o.add_rand_var('y', bits=16); o.add_rand_var('z', bits=32)
    o.add_constraint(lambda z: z == 0x6161, ('z',))
    o.add_constraint(lambda x, y, z: x * y == z and x < z and y < z and x < y, ('x', 'y', 'z'))
    return o

def b7():
    o = R(); o.add_rand_var('a', domain=range(16), length=16, list_constraints=[unique]); return o

def b8():
    o = R()
    w = {i: 10 for i in range(10)}; w.update({10: 20, 11: 20, 12: 15, 13: 15, 14: 15, 15: 15})
    o.add_rand_var('op', domain=w); o.add_rand_var('rd', domain=range(1, 9))
    o.add_rand_var('rs', domain=list(range(9)) + [28]); o.add_rand_var('rt', domain=range(9))
    o.add_rand_var('imm', bits=16)
    o.add_constraint(lambda op, rs, imm: (rs == 28 and imm % 4 == 0 and imm < 256) if 10 <= op <= 13 else rs != 28, ('op', 'rs', 'imm'))
    o.add_constraint(lambda op, imm: op < 14 or imm < 8, ('op', 'imm'))
    return o

def b9():
    o = R()
    o.add_rand_var('addr', bits=32)
    o.add_constraint(lambda addr: addr % 4096 == 0 and (0x10000000 <= addr <= 0x1FFFFFFF or 0x80000000 <= addr <= 0x8FFFFFFF), ('addr',))
    return o

CASES = {
 "B1": (b1, lambda o: not o.s or o.d == 0, lambda o: o.s, mean),
 "B2": (b2, lambda o: o.x < 4 and (o.x != 0 or o.y == 0), lambda o: int(o.x == 0), mean),
 "B3": (b3, lambda o: o.k <= 3, lambda o: o.k, dist_err),
 "B4": (b4, lambda o: all(o.d[i] >= o.d[i-1] for i in range(1, 8)) and sum(o.d) < 400 and max(o.d) < 100, lambda o: o.d[0], mean),
 "B5": (b5, lambda o: checker_ok(o.b), lambda o: o.b[0], mean),
 "B6": (b6, lambda o: (o.x, o.y, o.z) == (97, 257, 0x6161), lambda o: 1, mean),
 "B7": (b7, lambda o: sorted(o.a) == list(range(16)), lambda o: int(o.a[0] == 0), mean),
 "B8": (b8, instr_ok, lambda o: int(10 <= o.op <= 11), mean),
 "B9": (b9, lambda o: o.addr % 4096 == 0 and (0x10000000 <= o.addr <= 0x1FFFFFFF or 0x80000000 <= o.addr <= 0x8FFFFFFF), lambda o: int(o.addr < 0x80000000), mean),
}

if __name__ == "__main__":
    c, n, cap = sys.argv[1], int(sys.argv[2]), float(sys.argv[3])
    make, legal, metric, fin = CASES[c]
    run("constrainedrandom", c, make, legal, metric, fin, n, cap)
