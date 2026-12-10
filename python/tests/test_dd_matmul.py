"""Tests of dd_matmul, the double-double matrix product, against exact rational arithmetic (fractions.Fraction) and
against dd_matvec bit for bit, with controls that feed the same checks a wrong result."""
from fractions import Fraction

import numpy as np
import pytest

import multidouble as md

U2 = Fraction(1, 2**106)


def dd(rng, shape, spread=20):
    """hi and lo arrays of random double-doubles of the shape, exponents within 2^+-spread, the lo parts full width"""
    h = rng.uniform(-1, 1, shape) * np.exp2(rng.integers(-spread, spread, shape))
    return md.two_sum(h, h * rng.uniform(-1, 1, shape) * 2.0**-54)


def bits(*v):
    return np.concatenate([np.ascontiguousarray(a, dtype=np.float64).ravel().view(np.uint64) for a in v])


def floor_dd(want):
    """the exact value rounded to double-double: hi the float nearest it, lo the float nearest the rest"""
    hi = float(want)
    return hi, float(want - Fraction(hi))


def flip_bit(a, i, j):
    """a copy of a with the last bit of a[i, j] flipped"""
    f = a.copy()
    f[i, j] = np.frombuffer((f[i, j:j + 1].view(np.uint64) ^ 1).tobytes(), dtype=np.float64)[0]
    return f


def test_dd_matmul_is_dd_matvec_and_accurate():
    """A (13 x 37) times B (37 x 11) with fast=True: column j is bitwise dd_matvec(A, B[:, j], fast=True), and
    every entry is within (min(m, 64) / 8 + 13 + m^3 2^-71 / 3) 2^-106 of sum_l |a_il b_lj| of the exact product.
    Controls: the result's lo parts dropped miss the bound, and B with one bit flipped changes that column."""
    rng = np.random.default_rng(4)
    n, m, k = 13, 37, 11
    Ah, Al = dd(rng, (n, m))
    Bh, Bl = dd(rng, (m, k))
    Ch, Cl = md.dd_matmul(Ah, Al, Bh, Bl, fast=True)
    assert Ch.shape == Cl.shape == (n, k)
    for j in range(k):
        vh, vl = md.dd_matvec(Ah, Al, np.ascontiguousarray(Bh[:, j]), np.ascontiguousarray(Bl[:, j]), fast=True)
        assert np.array_equal(bits(Ch[:, j], Cl[:, j]), bits(vh, vl)), j
    bound = Fraction(min(m, 64), 8) + 13 + Fraction(m**3, 3 * 2**71)
    worst, misses = Fraction(0), 0
    for i in range(n):
        for j in range(k):
            terms = [(Fraction(Ah[i, l]) + Fraction(Al[i, l])) * (Fraction(Bh[l, j]) + Fraction(Bl[l, j]))
                     for l in range(m)]
            s, scale = sum(terms), sum(abs(t) for t in terms)
            e = abs(Fraction(Ch[i, j]) + Fraction(Cl[i, j]) - s) / scale
            worst = max(worst, e)
            misses += abs(Fraction(Ch[i, j]) - s) / scale > bound * U2
    print(f"worst error {float(worst / U2):.3g} 2^-106 of sum |a b| (bound {float(bound):.3g})")
    assert worst <= bound * U2
    assert misses == n * k, "control: the hi parts alone met the bound"
    Fh, Fl = md.dd_matmul(Ah, Al, flip_bit(Bh, 5, 3), Bl, fast=True)
    assert not np.array_equal(bits(Fh[:, 3], Fl[:, 3]), bits(Ch[:, 3], Cl[:, 3]))
    rest = lambda h, l: bits(np.delete(h, 3, 1), np.delete(l, 3, 1))
    assert np.array_equal(rest(Fh, Fl), rest(Ch, Cl))


def test_dd_matmul_is_the_exact_product_rounded():
    """A (13 x 70) times B (70 x 11) by default, entries spanning 2^+-20 (13 columns of C^T: a block of 8 and one of
    5 padded; 70 terms: two runs of 32 and one of 6): column j is bitwise dd_matvec(A, B[:, j]), and every entry is
    the exact sum rounded to double-double (floor_dd). Controls: with fast=True most entries miss that, and A with
    one bit flipped changes that row of C alone."""
    rng = np.random.default_rng(5)
    n, m, k = 13, 70, 11
    Ah, Al = dd(rng, (n, m))
    Bh, Bl = dd(rng, (m, k))
    Ch, Cl = md.dd_matmul(Ah, Al, Bh, Bl)
    Fh, Fl = md.dd_matmul(Ah, Al, Bh, Bl, fast=True)
    for j in range(k):
        vh, vl = md.dd_matvec(Ah, Al, np.ascontiguousarray(Bh[:, j]), np.ascontiguousarray(Bl[:, j]))
        assert np.array_equal(bits(Ch[:, j], Cl[:, j]), bits(vh, vl)), j
    misses = 0
    for i in range(n):
        for j in range(k):
            want = sum((Fraction(Ah[i, l]) + Fraction(Al[i, l])) * (Fraction(Bh[l, j]) + Fraction(Bl[l, j]))
                       for l in range(m))
            assert (Ch[i, j], Cl[i, j]) == floor_dd(want), (i, j)
            misses += (Fh[i, j], Fl[i, j]) != floor_dd(want)
    assert misses > n * k // 2, misses
    Gh, Gl = md.dd_matmul(flip_bit(Ah, 6, 40), Al, Bh, Bl)
    assert not np.array_equal(bits(Gh[6], Gl[6]), bits(Ch[6], Cl[6]))
    rest = lambda h, l: bits(np.delete(h, 6, 0), np.delete(l, 6, 0))
    assert np.array_equal(rest(Gh, Gl), rest(Ch, Cl))


def test_dd_matmul_by_ozaki_is_the_exact_product_rounded():
    """A (130 x 140) times B (140 x 129) by default, sizes at which dd_matmul takes Ozaki scheme II, entries spanning
    2^+-20; in rows 0, 64 and 129 of A the entries past the middle are 2^-100 smaller, and in B the rows before it, so
    that those rows' entries are flagged and take dd_dot's sums. Every entry is bitwise dd_dot of its row and column,
    and 64 sampled ones are the exact sums rounded to double-double (floor_dd). Controls: with fast=True most sampled
    entries miss that, and A with one bit flipped changes that row of C alone."""
    rng = np.random.default_rng(7)
    n, m, k = 130, 140, 129
    Ah, Al = dd(rng, (n, m))
    Bh, Bl = dd(rng, (m, k))
    for i in (0, 64, 129):
        Ah[i, m // 2:] *= 2.0**-100
        Al[i, m // 2:] *= 2.0**-100
    Bh[:m // 2] *= 2.0**-100
    Bl[:m // 2] *= 2.0**-100
    Ch, Cl = md.dd_matmul(Ah, Al, Bh, Bl)
    Fh, Fl = md.dd_matmul(Ah, Al, Bh, Bl, fast=True)
    Th, Tl = Bh.T.copy(), Bl.T.copy()
    for i in range(n):
        for j in range(k):
            assert (Ch[i, j], Cl[i, j]) == md.dd_dot(Ah[i], Al[i], Th[j], Tl[j]), (i, j)
    misses = 0
    for i, j in zip(rng.integers(0, n, 64), rng.integers(0, k, 64)):
        want = sum((Fraction(Ah[i, l]) + Fraction(Al[i, l])) * (Fraction(Bh[l, j]) + Fraction(Bl[l, j]))
                   for l in range(m))
        assert (Ch[i, j], Cl[i, j]) == floor_dd(want), (i, j)
        misses += (Fh[i, j], Fl[i, j]) != floor_dd(want)
    assert misses > 32, misses
    Gh, Gl = md.dd_matmul(flip_bit(Ah, 6, 100), Al, Bh, Bl)
    assert not np.array_equal(bits(Gh[6], Gl[6]), bits(Ch[6], Cl[6]))
    rest = lambda h, l: bits(np.delete(h, 6, 0), np.delete(l, 6, 0))
    assert np.array_equal(rest(Gh, Gl), rest(Ch, Cl))


@pytest.mark.parametrize("fast", [False, True])
def test_dd_matmul_shapes(fast):
    """empty dimensions give empty or zero products; mismatched shapes raise ValueError, as does a product whose n k
    entries overflow (A (2^32, 0) by B (0, 2^32), which hold none), and a vector for B a TypeError (the binding takes
    matrices)"""
    z = lambda *s: np.zeros(s)
    h, l = md.dd_matmul(z(3, 0), z(3, 0), z(0, 2), z(0, 2), fast=fast)
    assert h.shape == (3, 2) and not h.any() and not l.any()
    assert md.dd_matmul(z(0, 4), z(0, 4), z(4, 2), z(4, 2), fast=fast)[0].shape == (0, 2)
    assert md.dd_matmul(z(3, 4), z(3, 4), z(4, 0), z(4, 0), fast=fast)[0].shape == (3, 0)
    with pytest.raises(ValueError, match=r"\(m, k\)"):
        md.dd_matmul(z(3, 4), z(3, 4), z(5, 2), z(5, 2))
    with pytest.raises(ValueError, match=r"\(m, k\)"):
        md.dd_matmul(z(3, 4), z(3, 3), z(4, 2), z(4, 2))
    if np.dtype(np.intp).itemsize == 8:
        with pytest.raises(ValueError, match="overflow"):
            md.dd_matmul(z(2**32, 0), z(2**32, 0), z(0, 2**32), z(0, 2**32), fast=fast)
    with pytest.raises(TypeError):
        md.dd_matmul(z(3, 4), z(3, 4), z(4), z(4))
