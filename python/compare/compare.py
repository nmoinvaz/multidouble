#!/usr/bin/env python3
"""Time and error of multidouble against other Python libraries of extended precision.

    python compare.py [--sections elementwise,dot,matmul,solve,horner] [--repeat 5] [--max-seconds 60] [--quick]

Prints markdown tables. Every library gets the same inputs, drawn from one seed, each value exact at
the precision compared (106 bits for double-double, 212 for quad-double, 424 for octo-double).
numpy float64 gets the leading part only and numpy longdouble the value rounded to its significand,
so their errors include the inputs' rounding. Errors are against python-flint's Arb at REF_PREC
bits. A library that is not installed is listed as skipped.
"""
import os

# One thread for every library: the multidouble functions timed here are serial, and a threaded
# BLAS would time the core count rather than the arithmetic.
for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_v] = "1"

import argparse  # noqa: E402
import importlib  # noqa: E402
import importlib.metadata  # noqa: E402
import math  # noqa: E402
import platform  # noqa: E402
import subprocess  # noqa: E402
import sys  # noqa: E402
import textwrap  # noqa: E402
import time  # noqa: E402

import numpy as np  # noqa: E402
# Before xprec: numpy.ma calls finfo on every registered scalar type at import, which fails for
# xprec's ddouble.
import numpy.ma  # noqa: E402,F401

import multidouble as md  # noqa: E402

SEED = 20261205
REF_PREC = 1024
DD, QD, OD = 106, 212, 424
SKIPPED = {}


def _try(module, dist):
    try:
        return importlib.import_module(module)
    except Exception as e:  # a missing package, or one built against another numpy
        SKIPPED[dist] = f"{type(e).__name__}: {e}"
        return None


flint = _try("flint", "python-flint")
mpmath = _try("mpmath", "mpmath")
gmpy2 = _try("gmpy2", "gmpy2")
xprec = _try("xprec", "xprec")
quad = _try("numpy_quaddtype", "numpy-quaddtype")
flamp = _try("flamp", "flamp")
if xprec:
    import xprec.linalg  # noqa: F401
if quad:
    QDT = quad.QuadPrecDType()
    quad.set_num_threads(1)
if flint is None:
    sys.exit("python-flint is needed for the reference values: pip install python-flint")
arb, arf, arb_mat, fctx = flint.arb, flint.arf, flint.arb_mat, flint.ctx


# ---------------------------------------------------------------------------------------------------------------
# Inputs


def expansion(rng, lead, parts):
    """parts float64 arrays: lead, then part j = k 2^(e - 52 - 53 j) for random integers |k| < 2^52,
    where 2^e <= |lead| < 2^(e + 1). The sum is a multiple of 2^(e - 53 parts + 1) below 2^(e + 1)
    in magnitude, so it is exact at 53 parts bits, and |part 1| < ulp(lead) / 2, so (lead, part 1)
    is a normalized double-double."""
    _, x = np.frexp(lead)
    out = [np.asarray(lead, dtype=np.float64)]
    for j in range(1, parts):
        k = rng.integers(-(2**52) + 1, 2**52, size=lead.shape).astype(np.float64)
        out.append(np.ldexp(k, x - 53 - 53 * j))
    return tuple(out)


def normalized(parts, sub):
    """the same values in parts as quad-double arithmetic returns them, each at most half an ulp of
    the one before: the exact sum renormalized by multidouble, untimed, the first sub values checked
    against the drawn ones"""
    z = np.zeros_like(parts[0])
    out = md.qd_add(*parts, z, z, z, z)
    if not all((x - y).is_zero() for x, y in zip(arbs(out, range(sub)), arbs(parts, range(sub)))):
        raise SystemExit("renormalized quad-double inputs changed value")
    return out


def signed(rng, shape, lo, hi):
    return rng.choice([-1.0, 1.0], size=shape) * rng.uniform(lo, hi, size=shape)


# ---------------------------------------------------------------------------------------------------------------
# Conversions: parts (float64 arrays summing to the value) to each library, and results to Arb


def to_xprec(parts):
    return np.ascontiguousarray(np.stack(parts[:2], -1)).view(xprec.ddouble)[..., 0]


def to_quad(parts):
    out = parts[0].astype(QDT)
    for p in parts[1:]:
        out = out + p.astype(QDT)
    return out


def to_longdouble(parts):
    out = parts[0].astype(np.longdouble)
    for p in parts[1:]:
        out = out + p.astype(np.longdouble)
    return out


def split(x, dtype, n):
    """n float64 parts summing exactly to the array x of a wider binary dtype: each part the float64
    nearest to the remainder, the subtraction exact as the remainder fits in dtype"""
    out = []
    for _ in range(n):
        p = x.astype(np.float64)
        out.append(p)
        x = x - p.astype(dtype)
    return tuple(out)


def obj(parts, make):
    """an object array of the scalars make(p0) + make(p1) + ..., at the precision set by the
    caller"""
    flat = [p.ravel().tolist() for p in parts]
    vals = []
    for t in zip(*flat):
        v = make(t[0])
        for p in t[1:]:
            v = v + make(p)
        vals.append(v)
    out = np.empty(len(vals), dtype=object)
    out[:] = vals
    return out.reshape(parts[0].shape)


def arb_of(v):
    """an exact Arb of one value of any library here"""
    if isinstance(v, arb):
        return arb(v.mid())
    if mpmath and isinstance(v, mpmath.mpf):
        # man_exp drops the sign, which _mpf_ keeps apart
        s, m, e, _ = v._mpf_
        return arb(arf((-int(m) if s else int(m), int(e))))
    if gmpy2 and isinstance(v, type(gmpy2.mpfr(0))):
        m, e = v.as_mantissa_exp()
        return arb(arf((int(m), int(e))))
    return arb(float(v))


def arbs(result, idx=None):
    """the values of a result as a list of exact Arbs (flattened, the entries idx if given), at
    REF_PREC"""
    fctx.prec = REF_PREC
    if isinstance(result, tuple):
        parts = [np.asarray(p, dtype=np.float64).ravel() for p in result]
        if idx is not None:
            parts = [p[idx] for p in parts]
        out = []
        for t in zip(*[p.tolist() for p in parts]):
            s = arb(0)
            for v in t:
                s += arb(v)
            out.append(s)
        return out
    if isinstance(result, arb_mat):
        vals = [arb(v.mid()) for v in result.entries()]
    elif mpmath and isinstance(result, mpmath.matrix):
        vals = [arb_of(result[i, j]) for i in range(result.rows) for j in range(result.cols)]
    else:
        a = np.asarray(result)
        if xprec and a.dtype == xprec.ddouble:
            # flattened first: a 0-d array cannot change its itemsize in a view
            f = np.ascontiguousarray(a).reshape(-1).view(np.float64).reshape(-1, 2)
            return arbs((f[:, 0], f[:, 1]), idx)
        if quad and a.dtype == QDT:
            return arbs(split(a.ravel(), QDT, 3), idx)
        if a.dtype == np.longdouble and np.finfo(np.longdouble).nmant > 52:
            # 53 significand bits a part: two for x87's 64, three for binary128's 113
            return arbs(split(a.ravel(), np.longdouble, -(-(np.finfo(np.longdouble).nmant + 1) // 53)), idx)
        vals = [arb_of(v) for v in a.ravel().tolist()] if a.dtype != object else [arb_of(v) for v in a.ravel()]
    return vals if idx is None else [vals[i] for i in idx]


def max_rel(vals, refs, normwise):
    """max |v - r| / |r| over the entries, or max |v - r| / max |r| (normwise) for vector and matrix
    results"""
    fctx.prec = REF_PREC
    if normwise:
        return max(float(abs(v - r)) for v, r in zip(vals, refs)) / max(float(abs(r)) for r in refs)
    return max(float(abs(v - r) / abs(r)) for v, r in zip(vals, refs))


def control(err, what):
    """The error of a deliberately wrong result (a multidouble result rounded to float64) must show;
    otherwise the measurement could not tell a wrong library from a right one."""
    if not err > 2.0**-60:
        raise SystemExit(f"control failed: {what} measured {err:.1e}, expected above 2^-60")
    return f"Control: {what} measures {err:.1e}."


def check_ref(refs, what):
    """the reference must be far more accurate than any result it judges"""
    fctx.prec = REF_PREC
    worst = max(float(r.rad()) / float(abs(r)) for r in refs if float(abs(r)) > 0)
    if not worst < 2.0**-500:
        raise SystemExit(f"reference for {what} has relative radius {worst:.1e}")


# ---------------------------------------------------------------------------------------------------------------
# Timing


ARGS = None


def timed(fn):
    """the minimum time of at least ARGS.repeat calls and ARGS.min_seconds in all, and the last call's
    result; the budget wins: no further call once the fastest so far says it would take the total
    past ARGS.max_seconds, the first always running"""
    best, spent, k, out = math.inf, 0.0, 0, None
    # a call of a few milliseconds needs many runs for its minimum to settle on a busy machine
    while (k < ARGS.repeat or spent < ARGS.min_seconds) and (k == 0 or spent + best <= ARGS.max_seconds):
        t = time.perf_counter()
        out = fn()
        dt = time.perf_counter() - t
        best, spent, k = min(best, dt), spent + dt, k + 1
    return best, out


class Scaled:
    """skips a library at a size whose time, extrapolated from its last measured size as n^power,
    passes ARGS.max_seconds"""

    def __init__(self, power):
        self.power, self.last = power, {}

    def estimate(self, name, n):
        if name not in self.last:
            return None
        n0, t0 = self.last[name]
        est = t0 * (n / n0) ** self.power
        return est if est > ARGS.max_seconds else None

    def record(self, name, n, t):
        self.last[name] = (n, t)


def fmt_ns(sec, n):
    v = sec / n * 1e9
    return f"{v:.3g}" if v < 1000 else f"{v:,.0f}"


def fmt_ms(sec):
    v = sec * 1e3
    return f"{v:.3g}" if v < 1000 else f"{v:,.0f}"


def fmt_err(e):
    return "0" if e == 0 else f"{e:.1e}"


def para(text):
    """text wrapped at 120 columns, its leading and trailing newlines kept"""
    body = text.strip("\n")
    lead, trail = text[: len(text) - len(text.lstrip("\n"))], text[len(text.rstrip("\n")):]
    return lead + textwrap.fill(body, 120, break_long_words=False, break_on_hyphens=False) + trail


def table(head, rows, numeric=True):
    align = ["---" if i == 0 or not numeric else "--:" for i in range(len(head))]
    lines = ["| " + " | ".join(head) + " |", "|" + "|".join(align) + "|"]
    lines += ["| " + " | ".join(str(c) for c in r) + " |" for r in rows]
    return "\n".join(lines)


def set_prec(bits):
    if mpmath:
        mpmath.mp.prec = bits
    if gmpy2:
        gmpy2.get_context().precision = bits
    fctx.prec = bits


# ---------------------------------------------------------------------------------------------------------------
# Elementwise add, mul and div


def elementwise():
    n, ns = (10**4, 10**3) if ARGS.quick else (10**6, 10**5)
    sub = min(4096, ns)
    rows, notes = [], []
    for bits, nparts in ((DD, 2), (QD, 4)):
        rng = np.random.default_rng(SEED)
        a = expansion(rng, rng.uniform(-1, 1, n), nparts)
        b = expansion(rng, signed(rng, n, 0.5, 2.0), nparts)
        if bits == QD:
            a, b = normalized(a, sub), normalized(b, sub)
        ra, rb = arbs(a, range(sub)), arbs(b, range(sub))
        fctx.prec = REF_PREC
        refs = {"add": [x + y for x, y in zip(ra, rb)], "mul": [x * y for x, y in zip(ra, rb)],
                "div": [x / y for x, y in zip(ra, rb)]}
        for op, r in refs.items():
            check_ref(r, op)

        libs = []
        if bits == DD:
            libs.append(("multidouble", bits, n, (a, b), {"add": lambda a, b: md.add(*a, *b),
                                                          "mul": lambda a, b: md.mul(*a, *b),
                                                          "div": lambda a, b: md.div(*a, *b)}))
            # the division by two quotients, div's faster and less accurate sibling
            libs.append(("multidouble fast_div", bits, n, (a, b), {"div": lambda a, b: md.fast_div(*a, *b)}))
        else:
            libs.append(("multidouble QD", bits, n, (a, b), {"add": lambda a, b: md.qd_add(*a, *b),
                                                             "mul": lambda a, b: md.qd_mul(*a, *b),
                                                             "div": lambda a, b: md.qd_div(*a, *b)}))
        ops = {"add": lambda a, b: a + b, "mul": lambda a, b: a * b, "div": lambda a, b: a / b}
        if bits == DD:
            libs.append(("numpy float64", 53, n, (a[0], b[0]), ops))
            ld = np.finfo(np.longdouble).nmant + 1
            libs.append(("numpy longdouble", ld, n, (to_longdouble(a), to_longdouble(b)), ops))
            if xprec:
                libs.append(("xprec ddouble", DD, n, (to_xprec(a), to_xprec(b)), ops))
            if quad:
                libs.append(("numpy-quaddtype", 113, n, (to_quad(a), to_quad(b)), ops))
        set_prec(bits)
        head = tuple(p[:ns] for p in a), tuple(p[:ns] for p in b)
        if mpmath:
            libs.append(("mpmath", bits, ns, tuple(obj(x, mpmath.mpf) for x in head), ops))
        if gmpy2:
            libs.append(("gmpy2", bits, ns, tuple(obj(x, gmpy2.mpfr) for x in head), ops))
        libs.append(("python-flint arb", bits, ns, tuple(obj(x, arb) for x in head), ops))

        for name, lbits, count, (x, y), fns in libs:
            times, errs = [], []
            for op in ("add", "mul", "div"):
                if op not in fns:
                    times.append("")
                    errs.append("")
                    continue
                # arbs() below leaves python-flint at REF_PREC
                set_prec(lbits)
                t, out = timed(lambda: fns[op](x, y))
                times.append(fmt_ns(t, count))
                errs.append(fmt_err(max_rel(arbs(out, range(sub)), refs[op], False)))
                if name in ("multidouble", "multidouble QD") and op == "div":
                    wrong = max_rel(arbs((out[0],), range(sub)), refs[op], False)
                    notes.append(control(wrong, f"{name} div rounded to float64"))
            rows.append((name, lbits, f"{count:.0e}".replace("+0", ""), *times, *errs))
    print("## Elementwise add, mul and div\n")
    print(table(("Library", "Bits", "n", "add ns", "mul ns", "div ns", "add err", "mul err", "div err"), rows))
    print(para(f"\nTime per element. Error: max |x - ref| / |ref| over the first {sub} elements. " + " ".join(notes)
               + "\n"))


# ---------------------------------------------------------------------------------------------------------------
# Dot product


def dot():
    n = 10**4 if ARGS.quick else 10**6
    rng = np.random.default_rng(SEED + 1)
    x = expansion(rng, rng.uniform(-1, 1, n), 2)
    y = expansion(rng, rng.uniform(-1, 1, n), 2)
    rx, ry = arbs(x), arbs(y)
    fctx.prec = REF_PREC
    ref = arb(0)
    for u, v in zip(rx, ry):
        ref += u * v
    check_ref([ref], "dot")
    cond = sum(abs(float(u) * float(v)) for u, v in zip(rx, ry)) / abs(float(ref))
    libs = [("multidouble", DD, (x, y), lambda a, b: md.dd_dot(*a, *b)),
            ("multidouble fast", DD, (x, y), lambda a, b: md.dd_dot(*a, *b, fast=True)),
            ("numpy float64", 53, (x[0], y[0]), np.dot)]
    if xprec:
        libs.append(("xprec ddouble", DD, (to_xprec(x), to_xprec(y)), np.dot))
    if quad:
        libs.append(("numpy-quaddtype", 113, (to_quad(x), to_quad(y)), np.matmul))
    set_prec(DD)
    if mpmath:
        libs.append(("mpmath fdot", DD, (list(obj(x, mpmath.mpf)), list(obj(y, mpmath.mpf))), mpmath.fdot))
    if gmpy2:
        libs.append(("gmpy2 fsum of products", DD, (obj(x, gmpy2.mpfr), obj(y, gmpy2.mpfr)),
                     lambda a, b: gmpy2.fsum(a * b)))
    libs.append(("python-flint arb_mat", DD, (arb_mat(1, n, list(obj(x, arb))), arb_mat(n, 1, list(obj(y, arb)))),
                 lambda a, b: a * b))
    floor = tuple(float(p[0]) for p in nearest_parts([ref], 2))
    rows, note, on_floor = [], "", {}
    for name, bits, (a, b), fn in libs:
        set_prec(bits)
        t, out = timed(lambda: fn(a, b))
        err = max_rel(arbs(out), [ref], False)
        rows.append((name, bits, fmt_ns(t, n), fmt_ms(t), fmt_err(err)))
        if name.startswith("multidouble"):
            on_floor[name] = "is" if tuple(map(float, out)) == floor else "is not"
        if name == "multidouble":
            note = control(max_rel(arbs(out[:1]), [ref], False), "multidouble's dot rounded to float64")
            if (float(out[0]), 0.0) == floor:
                raise SystemExit("control failed: multidouble's dot rounded to float64 is the floor")
    floor_err = max_rel(arbs(floor), [ref], False)
    print(f"## Dot product, n = {n:.0e}\n".replace("+0", ""))
    print(table(("Library", "Bits", "ns per element", "ms", "error"), rows))
    print(para(f"\nError: |s - ref| / |ref|. The sum's condition number sum |x_i y_i| / |sum x_i y_i| is {cond:.0f}. "
               f"Floor: the exact sum rounded to double-double, each part the float nearest the rest, errs "
               f"{fmt_err(floor_err)}; multidouble's sum {on_floor['multidouble']} that rounding, and multidouble "
               f"fast's {on_floor['multidouble fast']}. {note}\n"))


# ---------------------------------------------------------------------------------------------------------------
# Matrix multiply


def matmul():
    sizes = (16, 32) if ARGS.quick else (64, 128, 256)
    scale = Scaled(3)
    res = {}
    notes = []
    md_last = None
    floors, on_floor = {}, {}
    for n in sizes:
        rng = np.random.default_rng(SEED + 2)
        a = expansion(rng, rng.uniform(-1, 1, (n, n)), 2)
        b = expansion(rng, rng.uniform(-1, 1, (n, n)), 2)
        ra, rb = arbs(a), arbs(b)
        fctx.prec = REF_PREC
        ref = (arb_mat(n, n, ra) * arb_mat(n, n, rb)).entries()
        check_ref(ref, f"matmul at n = {n}")
        libs = [("multidouble", DD, (a, b), lambda a, b: md.dd_matmul(*a, *b)),
                ("multidouble fast", DD, (a, b), lambda a, b: md.dd_matmul(*a, *b, fast=True)),
                ("numpy float64", 53, (a[0], b[0]), np.matmul)]
        if xprec:
            libs.append(("xprec ddouble", DD, (to_xprec(a), to_xprec(b)), np.matmul))
        if quad:
            libs.append(("numpy-quaddtype", 113, (to_quad(a), to_quad(b)), np.matmul))
        set_prec(DD)
        if mpmath:
            libs.append(("mpmath matrix", DD, lambda: (mpmath.matrix(obj(a, mpmath.mpf).tolist()),
                                                       mpmath.matrix(obj(b, mpmath.mpf).tolist())),
                         lambda a, b: a * b))
        if gmpy2:
            libs.append(("gmpy2 object matmul", DD, lambda: (obj(a, gmpy2.mpfr), obj(b, gmpy2.mpfr)), np.matmul))
        libs.append(("python-flint arb_mat", DD, lambda: (arb_mat(obj(a, arb).tolist()), arb_mat(obj(b, arb).tolist())),
                     lambda a, b: a * b))
        for name, bits, inputs, fn in libs:
            row = res.setdefault(name, {"bits": bits})
            est = scale.estimate(name, n)
            if est is not None:
                row[n] = (f"({fmt_ms(est)})", "")
                continue
            set_prec(bits)
            x, y = inputs() if callable(inputs) else inputs
            t, out = timed(lambda: fn(x, y))
            scale.record(name, n, t)
            row[n] = (fmt_ms(t), fmt_err(max_rel(arbs(out), ref, True)))
            if name.startswith("multidouble"):
                if n not in floors:
                    fl = nearest_parts(ref, 2)
                    floors[n] = (fl, max_rel(arbs(fl), ref, True))
                fl = floors[n][0]
                hit = (np.ravel(out[0]) == fl[0]) & (np.ravel(out[1]) == fl[1])
                on_floor.setdefault(name, {})[n] = int(hit.sum())
            if name == "multidouble":
                md_last = (n, out[:1], ref)
                if ((np.ravel(out[0]) == fl[0]) & (fl[1] == 0.0)).all():
                    raise SystemExit(f"control failed: multidouble at n = {n} rounded to float64 is the floor")
    def where(name):
        hits = on_floor[name]
        if all(v == n * n for n, v in hits.items()):
            return "every entry"
        return ", ".join(f"{v} of {n * n} entries at n = {n}" for n, v in hits.items())

    notes.append(f"Floor: A B rounded to double-double entrywise, each part the float nearest the rest, errs "
                 + ", ".join(f"{fmt_err(e)} at n = {n}" for n, (_, e) in floors.items())
                 + f"; multidouble's product is that rounding in {where('multidouble')}, and multidouble fast's in "
                 f"{where('multidouble fast')}.")
    # on the largest size multidouble ran, which the extrapolation may stop short of the last
    n, out, ref = md_last
    notes.append(control(max_rel(arbs(out), ref, True), f"multidouble at n = {n} rounded to float64"))
    rows = [(name, r["bits"], *(r[n][0] for n in sizes), *(r[n][1] for n in sizes)) for name, r in res.items()]
    print("## Matrix multiply\n")
    print(table(("Library", "Bits", *(f"{n} ms" for n in sizes), *(f"{n} err" for n in sizes)), rows))
    print(para("\nError: max |C - ref| / max |ref|. A time in parentheses is extrapolated from the largest measured "
               f"size as n^3, not measured, as it would pass {ARGS.max_seconds:g} s. " + " ".join(notes) + "\n"))


# ---------------------------------------------------------------------------------------------------------------
# Linear solve


def xprec_qr_solve(a, b):
    """x with A x = b by xprec's Householder QR: Q^T b from the reflectors, then back substitution
    with R"""
    h, r = xprec.linalg.qr(a, reflectors=True)
    n = a.shape[0]
    y = b.copy()
    for j in range(n):
        beta = h[j, j]
        if beta == 0:
            continue
        v = np.empty(n - j, dtype=a.dtype)
        v[0] = 1
        v[1:] = h[j + 1:, j]
        y[j:] -= beta * (v @ y[j:]) * v
    x = np.empty_like(y)
    for i in range(n - 1, -1, -1):
        x[i] = (y[i] - r[i, i + 1:] @ x[i + 1:]) / r[i, i]
    return x


def nearest_parts(refs, parts):
    """the references rounded to parts float64 parts, each the float nearest the rest: the floor of a result in that
    many parts"""
    fctx.prec = REF_PREC
    out = [[] for _ in range(parts)]
    for r in refs:
        rest = r
        for q in range(parts):
            v = float(rest.mid())
            out[q].append(v)
            rest = rest - arb(v)
    return tuple(np.array(p) for p in out)


def solve():
    sizes = (20, 40) if ARGS.quick else (100, 200, 500)
    # each with its LU alone: the LU it refines (max_steps=0), or at 424 bits the octo-double LU, od_solve
    blocks = ((DD, 2, lambda a, b: md.dd_solve(*a, *b), lambda a, b: md.dd_solve(*a, *b, max_steps=0)),
              (QD, 4, lambda a, b: md.qd_solve(*a, *b), lambda a, b: md.qd_solve(*a, *b, max_steps=0)),
              (OD, 8, lambda a, b: md.od_solve_mixed(*a, *b), lambda a, b: md.od_solve(*a, *b)))
    out_tables = []
    conds = {}
    for bits, nparts, md_solve, md_lu in blocks:
        scale = Scaled(3)
        res, notes, md_last = {}, [], None
        floors, off, lu_off, mp_bits, mp_round = {}, {}, {}, {}, {}
        for n in sizes:
            rng = np.random.default_rng(SEED + 3 + n)
            a = expansion(rng, rng.standard_normal((n, n)), 8)[:nparts]
            b = expansion(rng, rng.standard_normal(n), 8)[:nparts]
            conds[n] = np.linalg.cond(a[0])
            ra, rb = arbs(a), arbs(b)
            fctx.prec = REF_PREC
            ref = arb_mat(n, n, ra).solve(arb_mat(n, 1, rb)).entries()
            check_ref(ref, f"solve at n = {n}")
            near = nearest_parts(ref, nparts)
            floors[n] = max_rel(arbs(near), ref, True)
            libs = [("multidouble", bits, (a, b), md_solve)]
            if md_lu:
                libs.append(("multidouble LU alone", bits, (a, b), md_lu))
            if bits == DD:
                libs.append(("numpy float64", 53, (a[0], b[0]), np.linalg.solve))
                if xprec:
                    libs.append(("xprec QR", DD, (to_xprec(a), to_xprec(b)), xprec_qr_solve))
            set_prec(bits)
            if mpmath:
                libs.append(("mpmath lu_solve", bits, lambda: (mpmath.matrix(obj(a, mpmath.mpf).tolist()),
                                                               mpmath.matrix(obj(b, mpmath.mpf).tolist())),
                             mpmath.lu_solve))
            if flamp:
                libs.append(("flamp lu_solve", bits, lambda: (obj(a, gmpy2.mpfr), obj(b, gmpy2.mpfr)), flamp.lu_solve))
            mats = lambda: (arb_mat(obj(a, arb).tolist()), arb_mat(n, 1, list(obj(b, arb))))  # noqa: E731
            libs.append(("python-flint approx", bits, mats, lambda a, b: a.solve(b, algorithm="approx")))
            libs.append(("python-flint certified", bits, mats, lambda a, b: a.solve(b)))
            for name, lbits, inputs, fn in libs:
                row = res.setdefault(name, {"bits": lbits})
                est = scale.estimate(name, n)
                if est is not None:
                    row[n] = (f"({fmt_ms(est)})", "")
                    continue
                set_prec(lbits)
                x, y = inputs() if callable(inputs) else inputs
                try:
                    t, out = timed(lambda: fn(x, y))
                except (ZeroDivisionError, ValueError) as e:
                    row[n] = ("failed", type(e).__name__)
                    continue
                scale.record(name, n, t)
                vals = arbs(out)
                row[n] = (fmt_ms(t), fmt_err(max_rel(vals, ref, True)))
                if name.startswith("multidouble"):
                    # the entries that are not the rounding, with their relative errors
                    miss = [float(abs(vals[i] - ref[i]) / abs(ref[i])) for i in range(n)
                            if any(out[q][i] != near[q][i] for q in range(nparts))]
                    (off if name == "multidouble" else lu_off)[n] = miss
                if name == "multidouble":
                    md_last = (n, out[:1], ref)
                if name == "mpmath lu_solve":
                    # mpmath keeps the guard bits of its working precision; unary plus rounds to mp.prec
                    mp_bits[n] = max(out[i]._mpf_[3] for i in range(n))
                    mp_round[n] = max_rel([arb_of(+out[i]) for i in range(n)], ref, True)
        n = max(lu_off)
        if not lu_off[n]:
            raise SystemExit(f"control failed: the LU alone at {bits} bits, n = {n}, is the floor's rounding")
        missed = {n: v for n, v in off.items() if v}
        where = "every entry" if not missed else (
            "every entry but " + ", ".join(f"{len(v)} of {n} at n = {n}" for n, v in missed.items())
            + f", whose relative error is at most {fmt_err(max(max(v) for v in missed.values()))}")
        notes.append(f"Floor: A^-1 b rounded to {nparts} parts, each the float nearest the rest, errs "
                     + ", ".join(f"{fmt_err(floors[n])} at n = {n}" for n in sizes)
                     + f"; multidouble's x is that rounding in {where}, and the LU alone in "
                     f"{n - len(lu_off[n])} of {n} at n = {n}.")
        if mp_bits:
            notes.append(f"mpmath's lu_solve keeps its guard bits: its x carries up to {max(mp_bits.values())} "
                         f"significand bits at {bits}. Rounded to {bits} bits it errs "
                         + ", ".join(f"{fmt_err(v)} at n = {n}" for n, v in mp_round.items()) + ".")
        n, out, ref = md_last
        notes.append(control(max_rel(arbs(out), ref, True), f"multidouble at n = {n} rounded to float64"))
        rows = [(name, r["bits"], *(r[n][0] for n in sizes), *(r[n][1] for n in sizes)) for name, r in res.items()]
        out_tables.append((bits, rows, notes))
    print("## Linear solve\n")
    print(para("Random normal A and b; cond(A) in the 2-norm: "
               + ", ".join(f"{c:.0f} at n = {n}" for n, c in conds.items()) + ".\n"))
    for bits, rows, notes in out_tables:
        print(f"### {bits} bits\n")
        print(table(("Library", "Bits", *(f"{n} ms" for n in sizes), *(f"{n} err" for n in sizes)), rows))
        print(para("\n" + " ".join(notes) + "\n"))
    print(para("Error: max |x - ref| / max |ref|. A time in parentheses is extrapolated from the largest measured size "
               f"as n^3, not measured, as it would pass {ARGS.max_seconds:g} s.\n"))


# ---------------------------------------------------------------------------------------------------------------
# Horner


def horner():
    deg, n, ns = 15, (10**3 if ARGS.quick else 10**5), (10**2 if ARGS.quick else 10**4)
    av = 0.7
    rng = np.random.default_rng(SEED + 4)
    c = expansion(rng, rng.uniform(-1, 1, (deg + 1, n)), 2)
    fctx.prec = REF_PREC
    rc = arbs(tuple(p[:, :ns] for p in c))
    ra = arb(av)
    ref = []
    for j in range(ns):
        p = arb(0)
        for k in range(deg, -1, -1):
            p = p * ra + rc[k * ns + j]
        ref.append(p)
    check_ref(ref, "horner")

    def horner_np(cs):
        p = cs[deg]
        for k in range(deg - 1, -1, -1):
            p = p * av + cs[k]
        return p

    libs = [("multidouble dd_horner", DD, n, c, lambda cs: md.dd_horner(*cs, av)),
            ("numpy polyval", 53, n, c[0], lambda cs: np.polynomial.polynomial.polyval(av, cs))]
    if xprec:
        libs.append(("xprec ddouble", DD, n, to_xprec(c), horner_np))
    if quad:
        libs.append(("numpy-quaddtype", 113, n, to_quad(c), horner_np))
    set_prec(DD)
    if mpmath:
        polys = [[mpmath.mpf(c[0][k, j]) + mpmath.mpf(c[1][k, j]) for k in range(deg, -1, -1)] for j in range(ns)]
        libs.append(("mpmath polyval", DD, ns, polys, lambda ps: [mpmath.polyval(p, av) for p in ps]))
    rows, note = [], ""
    for name, bits, count, cs, fn in libs:
        set_prec(bits)
        t, out = timed(lambda: fn(cs))
        if isinstance(out, list):
            out = np.array(out, dtype=object)
        idx = range(ns)
        vals = arbs(out, idx) if not isinstance(out, tuple) else arbs(tuple(p[:ns] for p in out))
        rows.append((name, bits, f"{count:.0e}".replace("+0", ""), fmt_ns(t, count), fmt_err(max_rel(vals, ref, True))))
        if name == "multidouble dd_horner":
            note = control(max_rel(arbs((out[0][:ns],)), ref, True), "multidouble rounded to float64")
    print(f"## Horner, degree {deg} at a = {av}\n")
    print(table(("Library", "Bits", "polynomials", "ns per polynomial", "error"), rows))
    print(para(f"\nEach of n polynomials with its own coefficients, all at one float a. Error: max |p - ref| / "
               f"max |ref| over the first {ns}. {note}\n"))


# ---------------------------------------------------------------------------------------------------------------
# Environment


def cpu_name():
    try:
        if sys.platform == "darwin":
            return subprocess.run(["sysctl", "-n", "machdep.cpu.brand_string"], capture_output=True,
                                  text=True).stdout.strip()
        with open("/proc/cpuinfo") as f:
            for line in f:
                if line.startswith("model name"):
                    return line.split(":", 1)[1].strip()
    except OSError:
        pass
    return platform.processor() or platform.machine()


def version(dist):
    try:
        return importlib.metadata.version(dist)
    except importlib.metadata.PackageNotFoundError:
        return "not installed"


def load():
    try:
        return " ".join(f"{v:.1f}" for v in os.getloadavg())
    except (AttributeError, OSError):  # Unix only
        return "unavailable"


def environment():
    print("## Environment\n")
    rows = [("CPU", f"{cpu_name()} ({platform.machine()})"), ("OS", platform.platform()),
            ("Python", platform.python_version()), ("multidouble backend", md.isa())]
    for dist in ("multidouble", "numpy", "xprec", "numpy-quaddtype", "mpmath", "gmpy2", "python-flint", "flamp"):
        rows.append((dist, version(dist)))
    if mpmath:
        rows.append(("mpmath backend", mpmath.libmp.BACKEND))
    ld = np.finfo(np.longdouble)
    rows.append(("numpy longdouble", f"{ld.nmant + 1}-bit significand, {ld.dtype.itemsize * 8}-bit storage"))
    rows.append(("Load average at start", load()))
    print(table(("Item", "Value"), rows, numeric=False))
    if SKIPPED:
        print(para("\nSkipped: " + "; ".join(f"{k} ({v})" for k, v in SKIPPED.items()) + "."))
    print(para(f"\nOne thread for every library. Each time is the minimum over at least {ARGS.repeat} runs and "
               f"{ARGS.min_seconds:g} s, but no run is added once the fastest so far says it would take the "
               f"measurement past {ARGS.max_seconds:g} s; the first always runs.\n"))


SECTIONS = {"elementwise": elementwise, "dot": dot, "matmul": matmul, "solve": solve, "horner": horner}


def main():
    global ARGS
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--sections", default=",".join(SECTIONS), help="comma-separated: " + ", ".join(SECTIONS))
    ap.add_argument("--repeat", type=int, default=5,
                    help="runs per measurement at least, unless they would pass --max-seconds; the minimum is reported")
    ap.add_argument("--min-seconds", type=float, default=0.5,
                    help="time per measurement at least, in runs, unless they would pass --max-seconds")
    ap.add_argument("--max-seconds", type=float, default=60.0,
                    help="no further run once the fastest says it would pass this total, and skip a size extrapolated "
                    "to take longer")
    ap.add_argument("--quick", action="store_true", help="small sizes, for a smoke test")
    ARGS = ap.parse_args()
    environment()
    for s in ARGS.sections.split(","):
        before = load()
        SECTIONS[s.strip()]()
        # other work on the machine slows the timings, so each section records the load it ran under
        print(f"Load average (1, 5, 15 min) before this section: {before}; after: {load()}.\n")
        sys.stdout.flush()


if __name__ == "__main__":
    main()
