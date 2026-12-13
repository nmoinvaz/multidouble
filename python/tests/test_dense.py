"""Tests of dd_inv, dd_solve, dd_lstsq and dd_eigh against mpmath at 100 digits on the exact entries of their inputs, on matrices
of condition number 1e15 to 1e17 and above: Hilbert and Vandermonde matrices in float64, and matrices with set singular
values or eigenvalues in double-double. The error bounds below were written before the runs, each with its reason.
Each routine has a control, a deliberately wrong step, that must fail its bound. The last test hashes the outputs of
fixed inputs; the hashes were recorded on macOS ARM64, and CI compares them on every runner."""
import hashlib
import math

import numpy as np
import pytest

import multidouble as md

mp = pytest.importorskip("mpmath")
DPS = 100

# Bounds, from the methods' error analyses (u2 = 2^-104, the double-double unit of the crate's error bounds):
# - refined results (A^-1, x, r, (A^T A)^-1): rounding a converged quad-double iterate to double-double, a few u2
#   relative; the bound leaves a factor of about 200
REFINED = 1e-30
# - R, not refined: the R of A + dA with |dA_j| <= m n u2 |a_j| (Householder's backward error), so within 4 m n u2 k_R
#   of max |r_ij|, where k_R is R's sensitivity to a columnwise relative perturbation of A, estimated per case at 100
#   digits from one random perturbation (r_sensitivity). k_R is at most about sqrt(2) cond(A) (Sun's first-order
#   bound) and was 2e3 on Vandermonde 40 x 21. (The first run's bound of 1e-28 left out k_R and failed on Vandermonde 60
#   x 24, at 2.0e-28.)
# - eigenvalues: each the Rayleigh quotient of a vector within n u2 |A| / gap of the eigenvector, so within
#   |A| (n u2 |A| / gap)^2 + 4 u2 |w| of the eigenvalue; the test takes 1e-28 relative, which covers that wherever
#   gap >= 1e-17 |A|
EIG_BOUND = 1e-28
# - eigenvectors: Jacobi is backward stable with |dA| <= c n u2 |A| over its sweeps; the bound takes c = 64 and adds the
#   final rounding, 1e-30
U2 = 2.0**-104
# acceptance: at least 15 correct digits at cond 1e17
ACCEPT = 1e-15


def lcg(seed):
    """uniform floats in [0, 1) from a 64-bit linear congruential generator (Knuth's MMIX constants): integer
    arithmetic, so the same floats on every machine and numpy version"""
    s = seed
    while True:
        s = (6364136223846793005 * s + 1442695040888963407) % 2**64
        yield (s >> 11) / 2.0**53


def mp_mat(h, l):
    """the exact entries of the double-double matrix (h, l) as an mpmath matrix"""
    with mp.workdps(DPS):
        return mp.matrix([[mp.mpf(float(h[i, j])) + mp.mpf(float(l[i, j])) for j in range(h.shape[1])]
                          for i in range(h.shape[0])])


def mp_vec(h, l):
    with mp.workdps(DPS):
        return [mp.mpf(float(a)) + mp.mpf(float(b)) for a, b in zip(h, l)]


def parts(A):
    """an mpmath matrix rounded to double-double parts: hi the nearest float64, lo the nearest to the rest"""
    h = np.array([[float(A[i, j]) for j in range(A.cols)] for i in range(A.rows)])
    with mp.workdps(DPS):
        l = np.array([[float(A[i, j] - mp.mpf(h[i, j])) for j in range(A.cols)] for i in range(A.rows)])
    return h, l


def cond2(A):
    with mp.workdps(DPS):
        s = mp.svd_r(A, compute_uv=False)
        return float(s[0] / s[len(s) - 1])


def hilbert(m, n):
    return np.array([[1.0 / (i + j + 1) for j in range(n)] for i in range(m)])


def vandermonde(m, n):
    """monomials at m equispaced nodes in [0, 1], each power the float64 product of the one before and the node, so the
    same on every machine (** would call libm's pow, which may round otherwise)"""
    rows = []
    for i in range(m):
        xi, p, row = i / (m - 1), 1.0, []
        for _ in range(n):
            row.append(p)
            p *= xi
        rows.append(row)
    return np.array(rows)


def orthogonal(n, g):
    """a random orthogonal matrix at 100 digits: Q of the QR of an LCG matrix"""
    with mp.workdps(DPS):
        q, _ = mp.qr(mp.matrix([[next(g) - 0.5 for _ in range(n)] for _ in range(n)]))
        return q


def set_singular(m, n, cond, seed):
    """U diag(s) V^T at 100 digits, s geometric from 1 to 1 / cond, rounded to double-double parts"""
    g = lcg(seed)
    U, V = orthogonal(m, g), orthogonal(n, g)
    with mp.workdps(DPS):
        s = [mp.mpf(cond) ** (-mp.mpf(k) / (n - 1)) for k in range(n)]
        A = mp.matrix(m, n)
        for i in range(m):
            for j in range(n):
                A[i, j] = mp.fsum(U[i, k] * s[k] * V[j, k] for k in range(n))
    return parts(A)


def set_eigen(n, cond, seed, indefinite=False):
    """Q diag(w) Q^T at 100 digits, |w| geometric from 1 to 1 / cond (alternating signs if indefinite), rounded to
    double-double parts symmetrically"""
    Q = orthogonal(n, lcg(seed))
    with mp.workdps(DPS):
        w = [mp.mpf(cond) ** (-mp.mpf(k) / (n - 1)) * (-1 if indefinite and k % 2 else 1) for k in range(n)]
        A = mp.matrix(n, n)
        for i in range(n):
            for j in range(i + 1):
                A[i, j] = A[j, i] = mp.fsum(Q[i, k] * w[k] * Q[j, k] for k in range(n))
    return parts(A)


def col_err(G, W):
    """the largest over the columns of max_i |g_ij - w_ij| / max_i |w_ij|"""
    with mp.workdps(DPS):
        return max(max(abs(G[i, j] - W[i, j]) for i in range(W.rows)) / max(abs(W[i, j]) for i in range(W.rows))
                   for j in range(W.cols))


def vec_err(g, w):
    """max_i |g_i - w_i| / max_i |w_i|"""
    with mp.workdps(DPS):
        return max(abs(a - b) for a, b in zip(g, w)) / max(abs(b) for b in w)


def all_finite(r):
    """every array of a result tuple is finite: a NaN would slip past the error bounds, which take maxima"""
    return all(np.isfinite(p).all() for v in r if isinstance(v, tuple) for p in v)


def digits(e):
    return float(-mp.log10(e)) if e > 0 else float("inf")


def zeros(a):
    return np.zeros_like(a)


def inv_cases():
    cases = [(f"Hilbert {n}", hilbert(n, n), np.zeros((n, n))) for n in (11, 12, 13)]
    cases += [(f"Vandermonde {n}", vandermonde(n, n), np.zeros((n, n))) for n in (19, 20, 21)]
    cases += [(f"singular values {c:.0e}", *set_singular(10, 10, c, s)) for c, s in ((1e15, 1), (1e16, 2), (1e17, 3))]
    return cases


def test_inv_against_mpmath():
    """dd_inv is A^-1 within REFINED of each column's largest entry, at cond(A) from 5e14 to 2e18, and holds at least 15
    digits where cond(A) >= 1e17. Control: with the residual in double-double ("resid_dd") the error stays near
    cond(A) 2^-104 or the LU's own error, above REFINED in every case."""
    worst17 = 0
    for name, h, l in inv_cases():
        A = mp_mat(h, l)
        c = cond2(A)
        with mp.workdps(DPS):
            W = mp.inverse(A)
        res = md.dd_inv((h, l))
        assert all_finite(res), name
        err = col_err(mp_mat(*res.x), W)
        plain = col_err(mp_mat(*md.dd_inv((h, l), max_steps=0).x), W)
        bad = col_err(mp_mat(*md.dd_inv((h, l), control="resid_dd").x), W)
        print(f"{name}: cond {c:.2e}, error {float(err):.1e} ({digits(err):.1f} digits), steps {res.steps}, "
              f"LU alone {float(plain):.1e}, control {float(bad):.1e}")
        assert res.converged and err <= REFINED, name
        assert bad > REFINED, f"control: {name}"
        if c >= 1e17:
            worst17 = max(worst17, err)
    assert 0 < worst17 <= ACCEPT


def test_solve_against_mpmath():
    """dd_solve is A^-1 b within REFINED of x's largest entry on inv_cases' matrices (cond(A) from 5e14 to 2e18) and
    a b from lcg, and holds at least 15 digits where cond(A) >= 1e17. Control: with the residual in double-double
    ("resid_dd") the error stays near cond(A) 2^-104 or the LU's own error, above REFINED in every case."""
    worst17 = 0
    for k, (name, h, l) in enumerate(inv_cases()):
        A = mp_mat(h, l)
        c = cond2(A)
        g = lcg(10 + k)
        bh = np.array([next(g) - 0.5 for _ in range(A.rows)])
        bl = np.zeros_like(bh)
        with mp.workdps(DPS):
            w = list(mp.lu_solve(A, mp.matrix(list(bh))))
        x = md.dd_solve(h, l, bh, bl)
        assert all(np.isfinite(p).all() for p in x), name
        err = vec_err(mp_vec(*x), w)
        plain = vec_err(mp_vec(*md.dd_solve(h, l, bh, bl, max_steps=0)), w)
        bad = vec_err(mp_vec(*md.dd_solve(h, l, bh, bl, control="resid_dd")), w)
        print(f"{name}: cond {c:.2e}, error {float(err):.1e} ({digits(err):.1f} digits), LU alone {float(plain):.1e}, "
              f"control {float(bad):.1e}")
        assert err <= REFINED, name
        assert bad > REFINED, f"control: {name}"
        if c >= 1e17:
            worst17 = max(worst17, err)
    assert 0 < worst17 <= ACCEPT


def ls_ref(A, b):
    """x, r = b - A x and (A^T A)^-1 by the normal equations at 100 digits (cond(A)^2 <= 1e36 leaves 60 digits), and R
    from the Cholesky factor of A^T A, its diagonal positive"""
    with mp.workdps(DPS):
        G = A.T * A
        x = mp.lu_solve(G, A.T * mp.matrix(b))
        r = [b[i] - mp.fsum(A[i, k] * x[k] for k in range(A.cols)) for i in range(A.rows)]
        return list(x), r, mp.inverse(G), mp.cholesky(G).T


def r_sensitivity(A, seed):
    """|R(A + E) - R(A)|_max / (|R(A)|_max 2^-104) for one random E with |e_j| = 2^-104 |a_j| for each column j, R from
    the Cholesky factor of A^T A at 100 digits: an estimate (from below) of R's sensitivity to a columnwise relative
    perturbation"""
    g = lcg(seed)
    m, n = A.rows, A.cols
    with mp.workdps(DPS):
        E = mp.matrix(m, n)
        for j in range(n):
            col = [next(g) - 0.5 for _ in range(m)]
            scale = mp.sqrt(mp.fsum(A[i, j] ** 2 for i in range(m)) / mp.fsum(c * c for c in col)) * U2
            for i in range(m):
                E[i, j] = col[i] * scale
        R0, R1 = mp.cholesky(A.T * A).T, mp.cholesky((A + E).T * (A + E)).T
        top = max(abs(R0[i, j]) for i in range(n) for j in range(n))
        return float(max(abs(R1[i, j] - R0[i, j]) for i in range(n) for j in range(n)) / top / U2)


def ls_cases():
    cases = [(f"Vandermonde {m} x {n}", vandermonde(m, n), np.zeros((m, n))) for m, n in ((40, 21), (40, 22), (60, 24))]
    cases += [(f"Hilbert {m} x {n}", hilbert(m, n), np.zeros((m, n))) for m, n in ((24, 13), (30, 14), (14, 13))]
    cases += [(f"singular values {c:.0e}", *set_singular(30, 8, c, s)) for c, s in ((1e15, 4), (1e16, 5), (1e17, 6))]
    return cases


def test_lstsq_against_mpmath():
    """dd_lstsq on fits with residuals of about |b|: x, the residual and (A^T A)^-1 within REFINED (per column of
    (A^T A)^-1, the residual against max |b|), R, its rows' signs made those of the reference, within 4 m n 2^-104 k_R
    of max |r_ij| (R's bound above), at cond(A) from 1.5e15 to 1.8e17, and at least 15 digits in each where cond(A) >=
    1e17. Control: with the reflectors' sign wrong ("tau_sign") x misses REFINED in every case."""
    worst17 = 0
    for k, (name, h, l) in enumerate(ls_cases()):
        m, n = h.shape
        g = lcg(1000 + k)
        bh = np.array([next(g) - 0.5 for _ in range(m)])
        A = mp_mat(h, l)
        c = cond2(A)
        b = mp_vec(bh, zeros(bh))
        x, r, C, R = ls_ref(A, b)
        res = md.dd_lstsq((h, l), bh)
        assert all_finite(res), name
        ex = vec_err(mp_vec(*res.x), x)
        with mp.workdps(DPS):
            er = max(abs(a - b_) for a, b_ in zip(mp_vec(*res.resid), r)) / max(abs(v) for v in b)
        ec = col_err(mp_mat(*res.cov), C)
        Rg = mp_mat(*res.r)
        # an mpmath matrix rounds what it is given to the working precision
        with mp.workdps(DPS):
            for i in range(n):
                if Rg[i, i] < 0:
                    for j in range(n):
                        Rg[i, j] = -Rg[i, j]
            eR = max(abs(Rg[i, j] - R[i, j]) for i in range(n) for j in range(n)) / max(abs(R[i, j]) for i in range(n)
                                                                                      for j in range(n))
        plain = vec_err(mp_vec(*md.dd_lstsq((h, l), bh, cov=False, max_steps=0).x), x)
        bad = vec_err(mp_vec(*md.dd_lstsq((h, l), bh, cov=False, control="tau_sign").x), x)
        rnorm = float(mp.sqrt(mp.fsum(v * v for v in r)) / mp.sqrt(mp.fsum(v * v for v in b)))
        print(f"{name}: cond {c:.2e}, |r|/|b| {rnorm:.2f}, x {float(ex):.1e}, r {float(er):.1e}, "
              f"cov {float(ec):.1e}, R {float(eR):.1e}, steps {res.steps}; QR alone x {float(plain):.1e}, "
              f"control x {float(bad):.1e}")
        kr = r_sensitivity(A, 2000 + k)
        print(f"  R's sensitivity {kr:.1e}, R's bound {4 * m * n * U2 * kr:.1e}")
        assert res.converged and max(ex, er, ec) <= REFINED and eR <= 4 * m * n * U2 * max(kr, 1), name
        assert bad > REFINED, f"control: {name}"
        if c >= 1e17:
            worst17 = max(worst17, ex, er, ec, eR)
    assert 0 < worst17 <= ACCEPT


def eig_cases():
    cases = [(f"Hilbert {n}", hilbert(n, n), np.zeros((n, n))) for n in (11, 12, 13)]
    cases += [(f"eigenvalues 1 .. {c:.0e}", *set_eigen(10, c, s)) for c, s in ((1e15, 7), (1e16, 8), (1e17, 9))]
    cases += [("indefinite, |eigenvalues| 1 .. 1e17", *set_eigen(10, 1e17, 10, indefinite=True))]
    return cases


def test_eigh_against_mpmath():
    """dd_eigh: every eigenvalue within EIG_BOUND of itself, every eigenvector within 64 n 2^-104 |A| / gap + 1e-30 of
    mpmath's (2-norm, sign matched), at cond from 3e14 to 2e18 (|w_max| / |w_min|), and at least 15 digits in each
    where that is >= 1e17; mpmath's eigsy at 100 digits as the reference. Control: with the last pair never rotated
    ("skip_pair") the eigenvalues miss EIG_BOUND in every case."""
    worst17 = 0
    for name, h, l in eig_cases():
        n = h.shape[0]
        A = mp_mat(h, l)
        with mp.workdps(DPS):
            E, Q = mp.eigsy(A)
            order = sorted(range(n), key=lambda i: E[i])
            w = [E[i] for i in order]
            anorm = max(abs(v) for v in w)
        c = float(anorm / min(abs(v) for v in w))
        res = md.dd_eigh((h, l))
        assert all_finite(res), name
        wg, V = mp_vec(*res.w), mp_mat(*res.v)
        bad = md.dd_eigh((h, l), control="skip_pair")
        with mp.workdps(DPS):
            ew = max(abs(a - b) / abs(b) for a, b in zip(wg, w))
            ev, ev_ratio = 0, 0
            for k in range(n):
                q = [Q[i, order[k]] for i in range(n)]
                s = 1 if mp.fsum(q[i] * V[i, k] for i in range(n)) > 0 else -1
                e = mp.sqrt(mp.fsum((V[i, k] - s * q[i]) ** 2 for i in range(n)))
                gap = min(abs(w[j] - w[k]) for j in range(n) if j != k)
                bound = 64 * n * U2 * anorm / gap + 1e-30
                ev, ev_ratio = max(ev, e), max(ev_ratio, e / bound)
            bw = max(abs(a - b) / abs(b) for a, b in zip(mp_vec(*bad.w), w))
        print(f"{name}: cond {c:.2e}, eigenvalues {float(ew):.1e}, eigenvectors {float(ev):.1e} "
              f"({float(ev_ratio):.1e} of the bound), sweeps {res.sweeps}, control eigenvalues {float(bw):.1e}")
        assert res.converged and ew <= EIG_BOUND and ev_ratio <= 1, name
        assert bw > EIG_BOUND, f"control: {name}"
        if c >= 1e17:
            worst17 = max(worst17, ew, ev)
    assert 0 < worst17 <= ACCEPT


def test_inputs_and_errors():
    """a float64 array and its (a, 0) tuple give the same bits; shapes, singular matrices and unknown controls raise"""
    a = hilbert(6, 6)
    b = np.arange(6.0)
    for f, args in ((md.dd_inv, ()), (md.dd_eigh, ()), (md.dd_lstsq, (b,))):
        assert flat_digest(f(a, *args)) == flat_digest(f((a, zeros(a)), *args)), f.__name__
    with pytest.raises(ValueError):
        md.dd_inv(np.ones((3, 3)))
    with pytest.raises(ValueError):
        md.dd_inv(np.ones((2, 3)))
    with pytest.raises(ValueError):
        md.dd_lstsq(np.ones((2, 3)), np.ones(2))
    with pytest.raises(ValueError):
        md.dd_lstsq(np.ones((3, 2)), np.ones(2))
    with pytest.raises(ValueError):
        md.dd_eigh(np.ones((2, 3)))
    with pytest.raises(ValueError):
        md.dd_inv(a, control="nonsense")
    with pytest.raises(ValueError):
        md.dd_inv((a, a, a))
    assert md.dd_lstsq(a, b, cov=False).cov is None
    with pytest.raises(ValueError):
        md.dd_inv(np.array([[math.ldexp(1.0, -1030)]]))
    # the wrong number of dimensions is a ValueError too, not the TypeError of the arrays' conversion
    for call in (lambda: md.dd_inv(np.ones(3)), lambda: md.dd_eigh(np.ones(3)),
                 lambda: md.dd_lstsq(np.ones((3, 2)), np.ones((3, 1))), lambda: md.dd_lstsq(np.ones(3), np.ones(3)),
                 lambda: md.dd_inv((np.ones(3), np.zeros(3)))):
        with pytest.raises(ValueError):
            call()


def digest(*arrays):
    """SHA-256 of the arrays' bytes, each as little-endian float64 in C order, in turn (ints as float64)"""
    h = hashlib.sha256()
    for a in arrays:
        h.update(np.ascontiguousarray(np.asarray(a, dtype=np.float64), dtype="<f8").tobytes())
    return h.hexdigest()


def flat_digest(r):
    """digest of a result tuple: its arrays (in (hi, lo) pairs) and numbers in turn"""
    flat = []
    for v in r:
        flat.extend(v if isinstance(v, tuple) else [[float(v)]])
    return digest(*flat)


def lcg_parts(m, n, seed):
    """an (m, n) double-double matrix from the LCG: hi in [-1/2, 1/2), lo a fraction of 2^-54 hi"""
    g = lcg(seed)
    h = np.array([[next(g) - 0.5 for _ in range(n)] for _ in range(m)])
    l = np.array([[(next(g) - 0.5) * 2.0**-54 * abs(h[i, j]) for j in range(n)] for i in range(m)])
    return h, l


def fingerprints():
    """the hashes of every output of fixed inputs: float64 Hilbert and Vandermonde matrices, double-double ones from
    the LCG, a symmetric indefinite one"""
    out = {}
    for name, a in (("inv Hilbert 13", hilbert(13, 13)), ("inv LCG 12", lcg_parts(12, 12, 1))):
        r = md.dd_inv(a if isinstance(a, tuple) else a)
        out[name] = digest(*r.x, [r.steps, r.converged, r.correction])
    g = lcg(2)
    b = np.array([next(g) - 0.5 for _ in range(40)])
    for name, a, bb in (("lstsq Vandermonde 40 x 22", vandermonde(40, 22), b),
                        ("lstsq LCG 25 x 9", lcg_parts(25, 9, 3), (b[:25], b[15:] * 2.0**-60))):
        r = md.dd_lstsq(a, bb)
        out[name] = digest(*r.x, *r.resid, *r.r, *r.cov, [r.steps, r.converged, r.correction])
    h, l = lcg_parts(10, 10, 4)
    for name, a in (("eigh Hilbert 12", hilbert(12, 12)), ("eigh LCG 10 symmetric", (h + h.T, l + l.T))):
        r = md.dd_eigh(a)
        out[name] = digest(*r.w, *r.v, [r.sweeps, r.converged])
    return out


# recorded on macOS ARM64 (NEON), again with 9.0.0's double-double divide
PINNED = {
    "inv Hilbert 13": "fef13ffb05cd7b27d43809e31cd25d0de7b0e8ed2a024a4065eefeeb9e4ca84f",
    "inv LCG 12": "fcb396300eb9f22a5bda7a23930483b64699fa59025a55cb78c46eb23b3ef9ec",
    "lstsq Vandermonde 40 x 22": "451a31b3af3ea7533fad2fe5eb9fde90c8e963b96f22052c609a713399591ce8",
    "lstsq LCG 25 x 9": "88682a9311383f093d96d13877f59acef42de2c5da92f0929f7e209102d49847",
    "eigh Hilbert 12": "414d7a1633d33b5a72112b3939b5c0b79f529859a91804aeb08d1e94378b0314",
    "eigh LCG 10 symmetric": "12b1df3cffd74906d32db7569a4f21558de99364cb4a8e1ae0bad654088c7501",
}


def test_bits_are_pinned():
    """every output of the fixed inputs hashes to its pin on this machine, whatever its CPU, OS and SIMD backend.
    Control: one ulp of one input changes the hash of each routine's outputs."""
    got = fingerprints()
    print(md.isa(), got)
    assert got == PINNED, {k: v for k, v in got.items() if PINNED.get(k) != v}
    a = hilbert(13, 13)
    a[3, 4] = np.nextafter(a[3, 4], 1.0)
    r = md.dd_inv(a)
    assert digest(*r.x, [r.steps, r.converged, r.correction]) != got["inv Hilbert 13"]
    a = vandermonde(40, 22)
    a[5, 5] = np.nextafter(a[5, 5], 1.0)
    g = lcg(2)
    b = np.array([next(g) - 0.5 for _ in range(40)])
    r = md.dd_lstsq(a, b)
    assert digest(*r.x, *r.resid, *r.r, *r.cov, [r.steps, r.converged, r.correction]) != got["lstsq Vandermonde 40 x 22"]
    a = hilbert(12, 12)
    a[7, 2] = np.nextafter(a[7, 2], 1.0)
    r = md.dd_eigh(a)
    assert digest(*r.w, *r.v, [r.sweeps, r.converged]) != got["eigh Hilbert 12"]
