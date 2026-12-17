"""Shared timing/metric harness for the Python ports. Each case runs in its
own process (see run_case) so a hung solver can be killed by a timeout."""
import json, sys, time

def run(tool, bench, make, legal, metric, finish, n, cap):
    o = make()
    fail = 0; k = 0; vals = []
    t0 = time.perf_counter()
    try:
        o.randomize()  # warm-up, excluded from the per-call time (as for every tool)
    except Exception:
        pass
    first_us = (time.perf_counter() - t0) * 1e6
    t = time.perf_counter()
    while k < n and time.perf_counter() - t < cap:
        k += 1
        try:
            o.randomize()
            ok = legal(o)
        except Exception as e:
            ok = False
        if not ok:
            fail += 1
            continue
        vals.append(metric(o))
    us = (time.perf_counter() - t) * 1e6 / max(k, 1)
    m = finish(vals) if vals else None
    print(json.dumps({"tool": tool, "bench": bench, "n": k, "us": round(us, 2), "fail": fail,
                      "metric": None if m is None else round(m, 5), "first_us": round(first_us)}), flush=True)

mean = lambda v: sum(v) / len(v)
def dist_err(v):
    e = [0.125, 0.375, 0.25, 0.25]
    return max(abs(v.count(i) / len(v) - e[i]) for i in range(4))

def checker_ok(b):
    return all(b[i] in (0, 1) and (i % 8 == 0 or b[i] != b[i-1]) and (i < 8 or b[i] != b[i-8]) for i in range(64))

def instr_ok(o):
    op, rd, rs, rt, imm = int(o.op), int(o.rd), int(o.rs), int(o.rt), int(o.imm)
    mem = 10 <= op <= 13
    return (op <= 15 and 1 <= rd <= 8 and (rs <= 8 or rs == 28) and rt <= 8
            and (not mem or (rs == 28 and imm % 4 == 0 and imm < 256))
            and (mem or rs != 28) and (op < 14 or imm < 8))
