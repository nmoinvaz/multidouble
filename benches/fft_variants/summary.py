#!/usr/bin/env python3
"""The matrix as markdown tables: ns per output term at each length, one table per machine and precision, and the
fastest variant of each class at each length.

usage: summary.py LABEL=CSV [LABEL=CSV ...]
"""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from graph import LENS, NAMES, PRECS, load  # noqa: E402

EXACT = ["float proved", "ntt32x2", "ntt64"]  # exact on all data by proof or by range


def main():
    for spec in sys.argv[1:]:
        label, path = spec.split("=", 1)
        rows, notes, loads = load(path)
        for prec, pname in PRECS:
            if not any((prec, lg) in rows for lg in LENS):
                continue
            print(f"\n{label}, {pname}: ns per output term (digit width b, CV above 3% starred)\n")
            print("| lg | " + " | ".join(NAMES) + " | fastest exact | fastest measured-width |")
            print("|---|" + "---|" * (len(NAMES) + 2))
            for lg in LENS:
                d = rows.get((prec, lg))
                if not d:
                    continue
                cells = []
                for n in NAMES:
                    if n in d:
                        ns, cv, b = d[n]
                        cells.append(f"{ns:.0f} (b {b}){'*' if cv > 0.03 else ''}")
                    else:
                        cells.append("")
                ex = min((n for n in EXACT if n in d), key=lambda n: d[n][0])
                al = min(d, key=lambda n: d[n][0])
                print(f"| {lg} | " + " | ".join(cells) + f" | {ex} | {al} |")


if __name__ == "__main__":
    main()
