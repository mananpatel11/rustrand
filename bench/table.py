"""Render results.jsonl as a markdown table."""
import json, os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
rows = [json.loads(l) for l in open(os.path.join(HERE, "results.jsonl"))]
tools = []
for r in rows:
    if r["tool"] not in tools:
        tools.append(r["tool"])
EXACT = {"B1": ("P(s=1)", 0.5), "B2": ("P(x=0)", 1 / 769), "B3": ("max err", 0.0), "B4": ("E[d0]", 6.81),
         "B5": ("P(b0=1)", 0.5), "B6": ("correct", 1.0), "B7": ("P(a0=0)", 1 / 16), "B8": ("P(load)", 0.2), "B9": ("P(low)", 0.5)}
NAMES = {"B1": "solve_before", "B2": "implication", "B3": "dist", "B4": "sorted_sum", "B5": "checker8",
         "B6": "factor", "B7": "perm16", "B8": "instr", "B9": "align4k"}
def cell(r, kind):
    if r is None: return "—"
    if "error" in r: return "✗ " + r["error"][:48] if kind == "t" else "—"
    if kind == "t":
        s = f'{r["us"]:,.0f}' if r["us"] >= 10 else f'{r["us"]:.1f}'
        if r["fail"]: s += f' ({100*r["fail"]/r["n"]:.0f}% fail)'
        return s
    if r["metric"] is None: return "—"
    v = r["metric"]; ok = r["n"] - r["fail"]
    s = f"{v:.4f}" if r["bench"] == "B2" else f"{v:.3f}"
    if ok < 300: s += f" (n={ok})"
    return s
for kind, title in (("t", "µs per randomize() (lower is better; % = calls that failed)"), ("m", "distribution metric vs exact")):
    print(f"\n### {title}\n")
    hdr = "| case |" + (" exact |" if kind == "m" else "") + "".join(f" {t} |" for t in tools)
    print(hdr); print("|" + "---|" * (hdr.count("|") - 1))
    for c in sorted(EXACT):
        line = f"| {c} {NAMES[c]} |"
        if kind == "m":
            lab, ex = EXACT[c]; line += f" {lab} = {ex:.4f} |" if c == "B2" else f" {lab} = {ex:.3f} |"
        for t in tools:
            r = next((x for x in rows if x["tool"] == t and x["bench"] == c), None)
            line += f" {cell(r, kind)} |"
        print(line)

hy = [r for r in rows if r["tool"] == "rustrand-hybrid"]
if hy:
    print("\n### rustrand-hybrid: engine chosen per partition and one-time first-call cost\n")
    print("| case | engine | BDD nodes | first call (build), ms | steady-state µs |")
    print("|---|---|---|---|---|")
    for c in sorted(EXACT):
        r = next((x for x in hy if x["bench"] == c), None)
        if r is None or "error" in r:
            continue
        nodes = f'{r.get("bdd_nodes", 0):,}' if r.get("bdd_nodes") else "—"
        print(f'| {c} {NAMES[c]} | {r.get("engine", "?")} | {nodes} | {r.get("first_us", 0) / 1000:,.1f} | {r["us"]:,.1f} |')
