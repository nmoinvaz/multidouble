#!/usr/bin/env python3
"""ns per output term against transform length for each exact variant: one panel per precision and machine.

usage: graph.py OUT.svg LABEL=CSV [LABEL=CSV ...]

Each CSV is the bench's output, optionally led by `# machine:`, `# build:` and `# load:` comment lines that go in the
footnote. The float FFT is drawn at the widest digits each bound allows at each length (choptuik-large-d
notes/RELAXED_RANGE.md section 7.3): proved B < 3/4, measured worst case under 1/8, measured worst case under 1/4.
Prints the plotted numbers as a table.
"""
import csv
import sys
from collections import defaultdict
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from data_graphs import (SERIES, INK, Svg, axes, callout, better_hint, footnote, legend, marker,  # noqa: E402
                         dodge_markers, nice_step)

ORDER = {"proved": 0, "meas18": 1, "meas14": 2, "outside": 3}
FLOATS = [("float proved", 0), ("float measured <1/8", 1), ("float measured <1/4", 2)]
NAMES = [n for n, _ in FLOATS] + ["ntt32x2", "ntt64"]
EXACT = ["float proved", "ntt32x2", "ntt64"]  # exact on all data by proof or by range
LENS = [13, 14, 15, 16, 17]
PRECS = [("dd", "double-double"), ("qd", "quad-double"), ("od", "octo-double")]


def load(path):
    """(rows[(prec, lg)][series] = (ns, cv, b), notes{key: text}, loads[])"""
    rows, notes, loads = defaultdict(dict), {}, []
    lines = open(path).read().splitlines()
    for l in lines:
        if l.startswith("# ") and ":" in l:
            k, v = l[2:].split(":", 1)
            notes[k.strip()] = v.strip()
    for r in csv.DictReader(l for l in lines if not l.startswith("#")):
        prec, lg, v = r["prec"], int(r["lg"]), r["variant"]
        ns, cv, b = float(r["ns_cpu"]), float(r["cv_cpu"]), int(r["b"])
        try:
            loads.append(float(r["load1"]))
        except ValueError:
            pass
        d = rows[(prec, lg)]
        if v.startswith("float"):
            # the widest float run whose bound class is within each rule's
            for name, k in FLOATS:
                if ORDER[r["class"]] <= k and (name not in d or b > d[name][2]):
                    d[name] = (ns, cv, b)
        else:
            d[v] = (ns, cv, b)
    return rows, notes, loads


def main():
    out, specs = sys.argv[1], [a.split("=", 1) for a in sys.argv[2:]]
    data = [(label, *load(path)) for label, path in specs]
    color = dict(zip(NAMES, SERIES))
    shape = dict(zip(NAMES, ["circle", "diamond", "triangle", "square", "cross"]))
    cw, ch, lm, rm = 400, 190, 78, 44
    pitch = lm + cw + rm
    w = 16 + len(data) * pitch
    svg = Svg(w)
    svg.text(16, 22, "Exact long convolutions: ns per output term, one thread", size=14, fill=INK)
    legend(svg, w - 16, 44, [(n, color[n]) for n in NAMES])
    y0 = 108
    gap = ch + 92
    noisy = total = 0
    table = []
    for pi, (prec, pname) in enumerate(PRECS):
        for mi, (label, rows, notes, loads) in enumerate(data):
            x0 = 16 + mi * pitch + lm
            y = y0 + pi * gap
            vals = [v[0] for lg in LENS for v in rows.get((prec, lg), {}).values()]
            if not vals:
                continue
            top = max(vals) * 1.06
            step = nice_step(top, 4)
            hi = -(-top // step) * step
            svg.text(x0 - lm + 16, y - 36, f"{pname}, {label}", size=12, fill=INK)
            svg.text(x0 - lm + 16, y - 20, "block pair of 2^(lg-1) + 2^(lg-1) terms", size=10)
            xmap, ymap = axes(svg, x0, y, cw, ch, (12.6, 17.4), (0, hi), "transform length (lg L)",
                              "ns per output term",
                              xfmt=lambda v: f"{v:g}" if abs(v - round(v)) < 1e-9 else "", yfmt=lambda v: f"{v:g}")
            pts = {}
            for i, n in enumerate(NAMES):
                pts[i] = {lg: (xmap(lg), ymap(rows[(prec, lg)][n][0])) for lg in LENS if n in rows.get((prec, lg), {})}
            placed = dodge_markers(pts)
            for i, n in enumerate(NAMES):
                if not pts[i]:
                    continue
                path = " ".join(("M" if j == 0 else "L") + f"{x:.1f},{yy:.1f}" for j, (x, yy) in enumerate(pts[i].values()))
                svg.add(f'<path d="{path}" fill="none" stroke="{color[n]}" stroke-width="2"/>')
                for lg, (px, py) in placed[i].items():
                    ns, cv, b = rows[(prec, lg)][n]
                    marker(svg, shape[n], px, py, color[n], f"{n}, lg {lg}: {ns:.0f} ns/term, b {b}, CV {cv * 100:.1f}%")
                    noisy += cv > 0.03
                    total += 1
                    table.append((label, prec, lg, n, b, ns, cv))
            # the fastest exact variant at the longest length
            last = max((lg for lg in LENS if any(n in rows.get((prec, lg), {}) for n in EXACT)), default=None)
            if last:
                best = min((n for n in EXACT if n in rows[(prec, last)]), key=lambda n: rows[(prec, last)][n][0])
                px, py = pts[NAMES.index(best)][last]
                # the label goes below the winner when it is the lowest mark at that length, else above
                low = all(v[0] >= rows[(prec, last)][best][0] for v in rows[(prec, last)].values())
                callout(svg, px, py, f"{best} {rows[(prec, last)][best][0]:.0f}", dx=-30, dy=36 if low else -26)
            better_hint(svg, x0, y, cw, ch, "right", label="faster", reverse=True)
    body = y0 + len(PRECS) * gap - 30
    warn = []
    if noisy:
        warn.append(f"{noisy} of {total} points have CV above 3%")
    # each machine's own load note (win2 counts busy logical processors, the Mac reports a load average)
    loads = [f"{l} {d['load']}" if "load" in d else f"{l} {min(v):g} to {max(v):g}" for l, _, d, v in data if "load" in d or v]
    if loads:
        warn.append("load while timing: " + "; ".join(loads))
    warn.append("float widths past the proved bound rest on a measured worst case")
    descs = [f"{l}: {d.get('machine', '')}, {d.get('build', '')}".strip(", ") for l, _, d, _ in data]
    h = footnote(svg, descs[:-1], descs[-1], warn, body, repo_url="https://github.com/nmoinvaz/multidouble")
    Path(out).write_text(svg.finish(h))
    print("machine,prec,lg,series,b,ns_per_term,cv")
    for r in table:
        print(f"{r[0]},{r[1]},{r[2]},{r[3]},{r[4]},{r[5]:.1f},{r[6]:.4f}")


if __name__ == "__main__":
    main()
