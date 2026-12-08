"""Time to factor a quad-double (or octo-double) matrix by getf2 and by the blocked order with Ozaki II trailing
products, against n, one panel per machine, for the README. Standard library only, with the shared drawing primitives
data_graphs.py and this repository's graph_extras.py beside it. Reads the JSON lines of examples/lu_speedups.rs, one
file per machine, writes docs/qd-lu.svg (docs/od-lu.svg) and prints the chart's numbers.

usage: cargo run --release --example lu_speedups > docs/qd-lu-aarch64.jsonl         # on ARM64
       cargo run --release --example lu_speedups > docs/qd-lu-x86_64.jsonl          # on x86-64
       cargo run --release --example lu_speedups -- od > docs/od-lu-aarch64.jsonl   # octo-double, likewise
       python3 scripts/lu_graph.py [--format od] [--warn TEXT]

--warn adds a warning line to the footnote, for conditions that make the timings suspect (load, throttling).
"""
import argparse
import json
import os

from data_graphs import (INK, SERIES, Svg, axes, better_hint, callout, caption, dodge_markers, fmt_pct, footnote,
                         legend, marker)
from graph_extras import polyline

DOCS = os.path.join(os.path.dirname(os.path.abspath(__file__)), os.pardir, "docs")
REPO = "https://github.com/nmoinvaz/multidouble"
# per format: its name, the order from which factor took the blocked path in 6.4.0 (linalg::QD_BLOCKED_MIN,
# OD_BLOCKED_MIN), for data whose settings line does not record it as blocked_min, the time axis's range in ms, and
# the offsets of the two callouts' labels
FORMATS = {
    "qd": ("quad-double", 64, (0.1, 2000), ((26, 48), (-6, 150))),
    "od": ("octo-double", 40, (1, 10000), ((14, -170), (-6, 150))),
}

ap = argparse.ArgumentParser()
ap.add_argument("--format", choices=FORMATS, default="qd")
ap.add_argument("--warn", action="append", default=[])
args = ap.parse_args()
NAME, BLOCKED_MIN, YRANGE, OFFSETS = FORMATS[args.format]

ISA = {"neon": "NEON", "avx512": "AVX-512", "avx2": "AVX2", "sse2": "SSE2", "portable": "the portable backend"}
ARCH = {"aarch64": "ARM64", "x86_64": "x86-64"}
panels = []
for arch in ("aarch64", "x86_64"):
    lines = [json.loads(line) for line in open(os.path.join(DOCS, f"{args.format}-lu-{arch}.jsonl"))]
    panels.append((lines[0], lines[1:]))
# getf2 in the neutral last slot: the baseline
methods = [("blocked_ms", "blocked, Ozaki II", SERIES[0], "circle"),
           ("getf2_ms", "getf2", SERIES[-1], "circle")]


def cpu(machine):
    """the CPU's name as the example recorded it, without trademarks, clock and OS, e.g. Intel Core i7-7700"""
    name = machine.split(",")[0].replace("(R)", "").replace("(TM)", "").split(" CPU")[0]
    return " ".join(name.split())


def change(r):
    """the blocked order's change in time against getf2's, in percent"""
    return (r["blocked_ms"] - r["getf2_ms"]) / r["getf2_ms"] * 100


# table on stdout
for meta, rows in panels:
    print(f"{ARCH[meta['arch']]}, {ISA.get(meta['isa'], meta['isa'])}, {meta['machine']}")
    print(f"{'n':>5}{'getf2 ms':>12}{'blocked ms':>12}{'change':>10}")
    for r in rows:
        print(f"{r['n']:>5}{r['getf2_ms']:>12.3f}{r['blocked_ms']:>12.3f}{fmt_pct(change(r)):>10}")

# layout: two panels side by side, each with the vertical faster arrow in its right margin
W = 960
top, pw, ph = 104, 340, 300
lefts = (84, 84 + pw + 136)
svg = Svg(W)
meta0 = panels[0][0]
caption(svg, 16, 24, f"The {NAME} LU: getf2 against the blocked order with Ozaki II trailing products",
        f"time to factor a random well-conditioned n x n matrix on one thread, least thread CPU time of "
        f"{meta0['runs']} factorizations each; lower is faster")
legend(svg, W - 16, 62, [(label, color) for _, label, color, _ in methods])

for left, (meta, rows) in zip(lefts, panels):
    svg.text(left, top - 14, f"{ARCH[meta['arch']]}: {cpu(meta['machine'])}, "
             f"{ISA.get(meta['isa'], meta['isa'])}", size=11, fill=INK, weight="bold")
    xmap, ymap = axes(svg, left, top, pw, ph, (30, 600, "log"), (*YRANGE, "log"), "matrix size n (log scale)",
                      "time to factor (ms, log scale)", xfmt=lambda v: f"{v:g}", yfmt=lambda v: f"{v:g}")
    pts = {key: {r["n"]: (xmap(r["n"]), ymap(r[key])) for r in rows} for key, *_ in methods}
    dodged = dodge_markers(pts, step=6.0, tol=7.0)
    for key, label, color, _ in methods:
        polyline(svg, [pts[key][r["n"]] for r in rows], color)
    for key, label, color, shape in methods:
        for r in rows:
            x, y = dodged[key][r["n"]]
            marker(svg, shape, x, y, color, f"{label}, n = {r['n']}: {r[key]:.3f} ms")
    better_hint(svg, left, top, pw, ph, where="right", label="faster", reverse=True)
    # points of interest: the order from which factor takes the blocked path, and the largest order
    by_n = {r["n"]: r for r in rows}
    blocked_min = meta.get("blocked_min", BLOCKED_MIN)
    for n, (dx, dy) in zip((blocked_min, rows[-1]["n"]), OFFSETS):
        x, y = dodged["blocked_ms"][n]
        what = "blocked from here" if n == blocked_min else f"n = {n}"
        callout(svg, x, y, f"{what}: {fmt_pct(change(by_n[n])).replace('-', '−')}", dx=dx, dy=dy)

body_bottom = top + ph + 44
sources = [f"multidouble {meta0['version']} of {meta0['date']}", "examples/lu_speedups.rs"]
# the machines the timings ran on, as the example recorded them, not the one drawing the graph
machines = "; ".join(meta["machine"] for meta, _ in panels)
height = footnote(svg, sources, machines, args.warn, body_bottom, repo_url=REPO)
with open(os.path.join(DOCS, f"{args.format}-lu.svg"), "w") as f:
    f.write(svg.finish(height))
