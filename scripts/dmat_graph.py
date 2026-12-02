"""Time to apply the spectral derivative matrix to a quad-double (or octo-double) field by the ordered sums and by
residues (Ozaki II, the matrix's residues cached), against the order M, one panel per machine, with the orders at
which DMat::apply takes the residues, for the README.
Standard library only, with the shared drawing primitives data_graphs.py and this repository's graph_extras.py beside
it. Reads the JSON lines of examples/dmat_speedups.rs, one file per machine, writes docs/qd-dmat.svg
(docs/od-dmat.svg) and prints the chart's numbers.

usage: cargo run --release --example dmat_speedups > docs/qd-dmat-aarch64.jsonl         # on ARM64
       cargo run --release --example dmat_speedups > docs/qd-dmat-x86_64.jsonl          # on x86-64
       cargo run --release --example dmat_speedups -- od > docs/od-dmat-aarch64.jsonl   # octo-double, likewise
       python3 scripts/dmat_graph.py [--format od] [--warn TEXT]

--warn adds a warning line to the footnote, for conditions that make the timings suspect (load, throttling).
"""
import argparse
import json
import os

from data_graphs import (INK, INK_SOFT, SERIES, Svg, axes, better_hint, callout, caption, dodge_markers, fmt_pct,
                         footnote, legend, marker)
from graph_extras import polyline

DOCS = os.path.join(os.path.dirname(os.path.abspath(__file__)), os.pardir, "docs")
REPO = "https://github.com/nmoinvaz/multidouble"
# per format: its name, the orders at which DMat::apply takes the residues (Wide::MIN_M and MAX_M in field.rs), the
# time axis's range in microseconds per column, and the callouts: the change at an order on a series (0 one column,
# 1 the jet), or "cap", where apply goes back to the ordered sums, each with its label's offset in x from the point
# and its height below the panel's top, the same in both panels so that the labels clear each other
FORMATS = {
    "qd": ("quad-double", (32, 128), (0.5, 5000), [(80, 0, -10, 48), ("cap", None, -12, 16)]),
    "od": ("octo-double", (8, 512), (2, 20000), [(80, 0, -10, 16), (320, 1, -10, 235)]),
}
XRANGE = (6, 400)

ap = argparse.ArgumentParser()
ap.add_argument("--format", choices=FORMATS, default="qd")
ap.add_argument("--warn", action="append", default=[])
args = ap.parse_args()
NAME, (MIN_M, MAX_M), YRANGE, CALLOUTS = FORMATS[args.format]

ISA = {"neon": "NEON", "avx512": "AVX-512", "avx2": "AVX2", "sse2": "SSE2", "portable": "the portable backend"}
ARCH = {"aarch64": "ARM64", "x86_64": "x86-64"}
panels = []
for arch in ("aarch64", "x86_64"):
    lines = [json.loads(line) for line in open(os.path.join(DOCS, f"{args.format}-dmat-{arch}.jsonl"))]
    panels.append((lines[0], lines[1:]))
    # the routing the run recorded, where it did, must be the one drawn
    for r in lines[1:]:
        assert r.get("apply_residues", MIN_M <= r["m"] <= MAX_M) == (MIN_M <= r["m"] <= MAX_M), r
NJ = max(r["cols"] for _, rows in panels for r in rows)
# (key, columns, label, color): the ordered sums of one column in the neutral last slot, the baseline
series = [("residues_us", 1, "residues, one column", SERIES[0]),
          ("residues_us", NJ, f"residues, a jet of {NJ} (per column)", SERIES[1]),
          ("ordered_us", 1, "ordered sums", SERIES[-1])]


def cpu(machine):
    """the CPU's name as the example recorded it, without trademarks, clock and OS, e.g. Intel Core i7-7700"""
    name = machine.split(",")[0].replace("(R)", "").replace("(TM)", "").split(" CPU")[0]
    return " ".join(name.split())


def per_col(r, key):
    """microseconds per apply and column"""
    return r[key] / r["cols"]


def change(r):
    """the residues' change in time against the ordered sums', in percent"""
    return (r["residues_us"] - r["ordered_us"]) / r["ordered_us"] * 100


# table on stdout
for meta, rows in panels:
    print(f"{ARCH[meta['arch']]}, {ISA.get(meta['isa'], meta['isa'])}, {meta['machine']}")
    print(f"{'M':>5}{'columns':>9}{'ordered us':>13}{'residues us':>13}{'change':>10}{'differ':>8}"
          f"{'log2 diff/S':>13}{'apply':>10}")
    for r in rows:
        print(f"{r['m']:>5}{r['cols']:>9}{r['ordered_us']:>13.2f}{r['residues_us']:>13.2f}"
              f"{fmt_pct(change(r)):>10}{r['differ']:>8}{r['diff_log2']:>13.1f}"
              f"{'residues' if MIN_M <= r['m'] <= MAX_M else 'ordered':>10}")

# layout: two panels side by side, each with the vertical faster arrow in its right margin
W = 960
top, pw, ph = 104, 340, 300
lefts = (84, 84 + pw + 136)
svg = Svg(W)
meta0 = panels[0][0]
caption(svg, 16, 24, f"D f in {NAME}: the ordered sums against exact products from residues",
        f"time per column to apply the M x M spectral derivative matrix to a random field on one thread, least "
        f"thread CPU time of {meta0['runs']} rounds; lower is faster")
legend(svg, W - 16, 62, [(label, color) for _, _, label, color in series])

for left, (meta, rows) in zip(lefts, panels):
    svg.text(left, top - 14, f"{ARCH[meta['arch']]}: {cpu(meta['machine'])}, "
             f"{ISA.get(meta['isa'], meta['isa'])}", size=11, fill=INK, weight="bold")
    xmap, ymap = axes(svg, left, top, pw, ph, (*XRANGE, "log"), (*YRANGE, "log"), "matrix order M (log scale)",
                      "time per column (µs, log scale)", xfmt=lambda v: f"{v:g}", yfmt=lambda v: f"{v:g}")
    pts = {}
    for i, (key, nc, label, _) in enumerate(series):
        sel = [r for r in rows if r["cols"] == nc]
        pts[i] = {r["m"]: (xmap(r["m"]), ymap(per_col(r, key))) for r in sel}
    dodged = dodge_markers(pts, step=6.0, tol=7.0)
    for i, (key, nc, label, color) in enumerate(series):
        sel = [r for r in rows if r["cols"] == nc]
        polyline(svg, [pts[i][r["m"]] for r in sel], color)
    for i, (key, nc, label, color) in enumerate(series):
        for r in (r for r in rows if r["cols"] == nc):
            x, y = dodged[i][r["m"]]
            marker(svg, "circle", x, y, color, f"{label}, M = {r['m']}: {per_col(r, key):.2f} µs")
    better_hint(svg, left, top, pw, ph, where="right", label="faster", reverse=True)
    # the orders at which apply takes the residues, bounded by dashed lines where they end within the orders measured
    ms = sorted({r["m"] for r in rows})
    lo, hi = MIN_M > ms[0], MAX_M < ms[-1]
    for m in [MIN_M] * lo + [MAX_M] * hi:
        polyline(svg, [(xmap(m), top), (xmap(m), top + ph)], INK_SOFT, width=1.0, dash="4 4")
    if lo or hi:
        svg.text(xmap(MIN_M if lo else ms[0]) + 6, top + ph - 10, "apply: residues", size=11, fill=INK_SOFT)
    # points of interest: the change by residues at an order, and where apply goes back to the ordered sums
    by = {(r["m"], r["cols"]): r for r in rows}
    for m, i, dx, ly in CALLOUTS:
        if m == "cap":
            # on the ordered sums' line at M = MAX_M, between the orders measured on either side (straight on log axes)
            m0, m1 = max(v for v in ms if v <= MAX_M), min(v for v in ms if v > MAX_M)
            (x0, y0), (x1, y1) = pts[2][m0], pts[2][m1]
            x = xmap(MAX_M)
            y = y0 + (y1 - y0) * (x - x0) / (x1 - x0)
            callout(svg, x, y, f"ordered sums above M = {MAX_M}", dx=dx, dy=top + ly - y)
            continue
        x, y = dodged[i][m]
        nc = series[i][1]
        what = "one column" if nc == 1 else f"jet of {nc}"
        callout(svg, x, y, f"{what}, M = {m}: {fmt_pct(change(by[(m, nc)])).replace('-', '−')}", dx=dx,
                dy=top + ly - y)

body_bottom = top + ph + 44
sources = [f"multidouble {meta0['version']} of {meta0['date']}", "examples/dmat_speedups.rs"]
# the machines the timings ran on, as the example recorded them, not the one drawing the graph
machines = "; ".join(meta["machine"] for meta, _ in panels)
height = footnote(svg, sources, machines, args.warn, body_bottom, repo_url=REPO)
with open(os.path.join(DOCS, f"{args.format}-dmat.svg"), "w") as f:
    f.write(svg.finish(height))
