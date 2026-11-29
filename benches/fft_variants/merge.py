#!/usr/bin/env python3
"""Merge repeated runs of the matrix: for each (prec, variant, b, lg) keep one run.

usage: merge.py [--by cv|ns] OUT.csv IN.csv [IN.csv ...]   (a `# merged` line of OUT lists the inputs; the inputs stay
as raw logs)

The bench's median of reps is each row's number. `--by cv` (default) keeps the run with the lowest CPU-time CV, so a
noisy row (CV above 3%) gets a second chance. `--by ns` keeps the run with the lowest median, the estimate of the
undisturbed cost on a machine whose load shifts the level between runs (the Mac, load 40 to 110 on 10 cores).
"""
import csv
import sys


def main():
    args = sys.argv[1:]
    by = "cv_cpu"
    if args[:1] == ["--by"]:
        by = {"cv": "cv_cpu", "ns": "ns_cpu"}[args[1]]
        args = args[2:]
    out, ins = args[0], args[1:]
    best, order, head, notes = {}, [], None, []
    for path in ins:
        lines = open(path).read().splitlines()
        notes += [l for l in lines if l.startswith("#") and not l.startswith("# merged")]
        body = [l for l in lines if not l.startswith("#") and l.strip()]
        if not body:
            continue
        rd = csv.DictReader(body)
        head = head or rd.fieldnames
        for r in rd:
            key = (r["prec"], r["variant"], r["b"], r["lg"])
            if key not in best:
                order.append(key)
            if key not in best or float(r[by]) < float(best[key][0][by]):
                best[key] = (r, path)
    with open(out, "w", newline="") as f:
        f.write(f"# merged: lowest {by} per row of " + ", ".join(ins) + "\n")
        for n in dict.fromkeys(notes):
            f.write(n + "\n")
        w = csv.DictWriter(f, head, lineterminator="\n")
        w.writeheader()
        for k in order:
            w.writerow(best[k][0])
    cvs = [float(best[k][0]["cv_cpu"]) for k in order]
    print(f"{len(order)} rows, {sum(c > 0.03 for c in cvs)} above 3% CV")


if __name__ == "__main__":
    main()
