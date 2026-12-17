"""Run every port of SPEC.md and print a comparison table.
    python3 run_all.py [N] [cap_seconds]
Writes results.jsonl next to this file."""
import json, os, re, shutil, subprocess, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
N = int(sys.argv[1]) if len(sys.argv) > 1 else 2000
CAP = float(sys.argv[2]) if len(sys.argv) > 2 else 20.0
HARD = CAP * 3 + 30
CASES = [f"B{i}" for i in range(1, 10)]
VL = os.environ.get("VERILATOR", "verilator")
res = []

def add(r):
    res.append(r); print(json.dumps(r), flush=True)

# ---- rustrand (Rust) -------------------------------------------------------
subprocess.run(["cargo", "build", "--release", "-q", "-p", "rustrand", "--example", "crbench"], cwd=ROOT, check=True)
for mode in ("fast", "uniform", "hybrid"):
    out = subprocess.run([os.path.join(ROOT, "target/release/examples/crbench"), mode, str(N), str(CAP)],
                         capture_output=True, text=True, timeout=HARD * 9).stdout
    for line in out.splitlines():
        add(json.loads(line))

# ---- Python libraries ---------------------------------------------------
for tool, script in (("pyvsc", "pyvsc_bench.py"), ("constrainedrandom", "cr_bench.py")):
    for c in CASES:
        try:
            p = subprocess.run([sys.executable, script, c, str(N), str(CAP)], cwd=HERE,
                               capture_output=True, text=True, timeout=HARD)
            lines = [l for l in p.stdout.splitlines() if l.startswith("{")]
            if lines:
                add(json.loads(lines[-1]))
            else:
                err = (p.stderr.strip().splitlines() or ["no output"])[-1]
                add({"tool": tool, "bench": c, "error": err[:120]})
        except subprocess.TimeoutExpired:
            add({"tool": tool, "bench": c, "error": f"single randomize() exceeded {HARD:.0f}s"})

# ---- Verilator (SystemVerilog randomize() -> SMT solver) ----------------
def vl_run(exe, n):
    t = time.perf_counter()
    p = subprocess.run([exe, f"+n={n}"], capture_output=True, text=True, timeout=HARD)
    return time.perf_counter() - t, p.stdout + p.stderr

if shutil.which(VL) or os.path.exists(VL):
    for c in CASES:
        d = os.path.join(HERE, "sv", "obj_" + c)
        shutil.rmtree(d, ignore_errors=True)
        t0 = time.perf_counter()
        b = subprocess.run([VL, "--binary", "-O3", "-Wno-fatal", "-Wno-lint", "-Wno-style", "--Mdir", d, "-o", "sim",
                            os.path.join(HERE, "sv", c + ".sv")], capture_output=True, text=True)
        build_s = time.perf_counter() - t0
        if b.returncode != 0:
            msg = next((l for l in (b.stdout + b.stderr).splitlines() if "%Error" in l), "build failed")
            add({"tool": "verilator", "bench": c, "error": re.sub(r"^.*?%Error[^:]*: ", "", msg)[:140]})
            continue
        exe = os.path.join(d, "sim")
        try:
            t1, _ = vl_run(exe, 1)
            # find an n that fits the time cap
            n = 10
            tn, out = vl_run(exe, n)
            per = max((tn - t1) / (n - 1), 1e-6)
            n = int(max(10, min(N, CAP / per)))
            tn, out = vl_run(exe, n)
        except subprocess.TimeoutExpired:
            add({"tool": "verilator", "bench": c, "error": f"exceeded {HARD:.0f}s"}); continue
        m = re.search(r"RESULT n=(\d+) fail=(\d+) ok=(\d+) mean=([\d.eE+-]+) h0=(\d+) h1=(\d+) h2=(\d+) h3=(\d+)", out)
        if not m:
            add({"tool": "verilator", "bench": c, "error": (out.strip().splitlines() or ["no output"])[-1][:140]}); continue
        n_, fail, ok, mean = int(m[1]), int(m[2]), int(m[3]), float(m[4])
        h = [int(m[i]) for i in range(5, 9)]
        metric = mean
        if c == "B3" and ok:
            e = [0.125, 0.375, 0.25, 0.25]
            metric = max(abs(h[i] / ok - e[i]) for i in range(4))
        warn = "solver warnings" if "Warning" in out else None
        add({"tool": "verilator", "bench": c, "n": n_, "us": round((tn - t1) * 1e6 / max(n_ - 1, 1), 2),
             "fail": fail, "metric": round(metric, 5) if ok else None, "build_s": round(build_s, 1)})
else:
    print("verilator not found; skipping", file=sys.stderr)

with open(os.path.join(HERE, "results.jsonl"), "w") as f:
    for r in res:
        f.write(json.dumps(r) + "\n")
