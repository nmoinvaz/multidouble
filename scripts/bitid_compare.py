"""Compare the fingerprints of examples/fingerprint.rs from several machines and builds (the bit-identity workflow's
last job): every item's hash must be the same in every file, and the same as in the baseline. A deliberate change of
results updates the baseline in the same pull request (--write-baseline). Exits 1 naming each item that differs and
the jobs on each side, or a job that is missing.

python3 scripts/bitid_compare.py [--baseline FILE] [--expect N] [--write-baseline FILE] FINGERPRINT.json ...
python3 scripts/bitid_compare.py --selftest
"""
import argparse
import json
import os
import sys
from pathlib import Path


def job_name(path):
    """the job a fingerprint file came from: its name without fingerprint- and .json"""
    stem = Path(path).stem
    return stem[len("fingerprint-"):] if stem.startswith("fingerprint-") else stem


def job_names(paths):
    """each fingerprint file's job; raises ValueError where two files give one job, which would hide one of them"""
    names = [job_name(p) for p in paths]
    dup = sorted({n for n in names if names.count(n) > 1})
    if dup:
        raise ValueError(f"files give the same job: {', '.join(dup)}; give each fingerprint its own file name")
    return names


def compare(runs, baseline, expect=None):
    """the problems with runs ({job: {item: hash}}) against each other and against baseline ({item: hash} or None),
    as messages; none means every job agrees with every other and with the baseline"""
    bad = []
    if expect is not None and len(runs) != expect:
        bad.append(f"{len(runs)} fingerprints, {expect} expected: {sorted(runs)}")
    items = sorted(set().union(*(r.keys() for r in runs.values()))) if runs else []
    for item in items:
        by_hash = {}
        for job, r in sorted(runs.items()):
            by_hash.setdefault(r.get(item, "<missing>"), []).append(job)
        if len(by_hash) > 1:
            sides = "; ".join(f"{h[:16]} in {', '.join(jobs)}" for h, jobs in sorted(by_hash.items()))
            bad.append(f"{item} differs between jobs: {sides}")
        elif baseline is not None:
            (h, jobs), = by_hash.items()
            want = baseline.get(item, "<missing>")
            if h != want:
                bad.append(f"{item} differs from the baseline in every job: {h[:16]} against {want[:16]}")
    if baseline is not None:
        for item in sorted(set(baseline) - set(items)):
            bad.append(f"{item} is in the baseline but in no fingerprint")
    return bad


# a path the self-test's refused baseline write must not create
NOWHERE = Path(__file__).with_name("bitid_selftest_never_written.json")


def raises(f):
    """whether f() raises ValueError"""
    try:
        f()
    except ValueError:
        return True
    return False


def selftest():
    """planted fingerprints: agreeing ones pass, and each kind of difference is caught and named"""
    base = {"a": "1" * 64, "b": "2" * 64}
    same = {"x": dict(base), "y": dict(base)}
    one = {"x": dict(base), "y": {**base, "a": "3" * 64}}
    every = {"x": {**base, "a": "3" * 64}, "y": {**base, "a": "3" * 64}}
    missing = {"x": dict(base), "y": {"a": base["a"]}}
    checks = [
        ("agreeing runs pass", compare(same, base, 2) == []),
        ("one job's change is caught and named", any("a differs between jobs" in m and "in y" in m
                                                     for m in compare(one, base, 2))),
        ("a change in every job is caught against the baseline", any("differs from the baseline" in m
                                                                      for m in compare(every, base, 2))),
        ("a change in every job passes without the baseline", compare(every, None, 2) == []),
        ("a missing item is caught", compare(missing, base, 2) != []),
        ("a missing job is caught", compare(same, base, 3) != []),
        ("an item left out of every job is caught", compare({"x": {"a": base["a"]}}, base, 1) != []),
        ("two files of one job name are refused", raises(lambda: job_names(["l/fingerprint.json",
                                                                             "w/fingerprint.json"]))),
        ("distinct file names give their jobs", job_names(["f/fingerprint-a.json", "f/fingerprint-b.json"])
         == ["a", "b"]),
        ("no fingerprints is refused, and no baseline written", main(["--write-baseline", str(NOWHERE)]) == 2
         and not NOWHERE.exists()),
    ]
    for name, ok in checks:
        print(f"{'ok' if ok else 'FAILED'}: {name}")
    return all(ok for _, ok in checks)


def main(argv=None):
    """the comparison of argv (sys.argv's arguments by default); returns the exit status: 0 when every fingerprint
    agrees, 1 when one differs, 2 for unusable input"""
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("files", nargs="*")
    ap.add_argument("--baseline")
    ap.add_argument("--expect", type=int, help="the number of fingerprints there must be")
    ap.add_argument("--write-baseline", help="write the agreed hashes here, after the comparison passes")
    ap.add_argument("--selftest", action="store_true")
    a = ap.parse_args(argv)
    if a.selftest:
        return 0 if selftest() else 1
    if not a.files:
        print("no fingerprints to compare", file=sys.stderr)
        return 2
    try:
        names = job_names(a.files)
    except ValueError as e:
        print(e, file=sys.stderr)
        return 2
    runs = {}
    for name, f in zip(names, a.files):
        d = json.loads(Path(f).read_text())
        runs[name] = d["items"]
        print(f"{name}: isa {d['isa']}, backends {d['backends']}, target {d['target']}"
              + (f", perturbed {d['perturbed']}" if d.get("perturbed") else "")
              + (f", planted {d['planted']}" if d.get("planted") else ""))
    baseline = json.loads(Path(a.baseline).read_text())["items"] if a.baseline else None
    bad = compare(runs, baseline, a.expect)
    for m in bad:
        print(f"::error::{m}" if "GITHUB_ACTIONS" in os.environ else m)
    if bad:
        return 1
    items = next(iter(runs.values()))
    print(f"{len(items)} items agree in {len(runs)} fingerprints" + (" and with the baseline" if baseline else ""))
    if a.write_baseline:
        Path(a.write_baseline).write_text(json.dumps({"items": dict(sorted(items.items()))}, indent=2) + "\n")
    return 0

if __name__ == "__main__":
    sys.exit(main())
