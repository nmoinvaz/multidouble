"""Tests of qd_matmul, the quad-double matrix product, against exact rational arithmetic (fractions.Fraction), and of
the matrix products' release of the GIL, with controls that feed the same checks a wrong result."""
import threading
from fractions import Fraction
from time import perf_counter

import numpy as np
import pytest

import multidouble as md


def qd(rng, shape, spread=20):
    """the four parts of random quad-doubles of the shape, exponents within 2^+-spread, every part full width"""
    e = np.exp2(rng.integers(-spread, spread, shape))
    x = [(rng.uniform(-1, 1, shape) * e * 2.0 ** (-54 * q)).ravel() for q in range(4)]
    zero = np.zeros_like(x[0])
    return [p.reshape(shape) for p in md.qd_op(0, *x, zero, zero, zero, zero)]


def misses(a, b, c, rng, bound=203):
    """how many of 40 sampled entries of c are further than 2^-bound sum_l |a_il b_lj| from the exact product"""
    exact = lambda x, i: sum((Fraction(float(p[i])) for p in x), Fraction(0))
    count = 0
    for i, j in zip(rng.integers(0, c[0].shape[0], 40), rng.integers(0, c[0].shape[1], 40)):
        terms = [exact(a, (i, l)) * exact(b, (l, j)) for l in range(b[0].shape[0])]
        count += abs(exact(c, (i, j)) - sum(terms)) > sum(map(abs, terms)) / 2**bound
    return count


@pytest.mark.parametrize("n, m, k", [(30, 45, 41), (5, 9, 11)])
def test_qd_matmul_is_accurate(n, m, k):
    """by Ozaki scheme II and by sums of products (n below 16). Control: A without its last parts misses every entry"""
    rng = np.random.default_rng(3)
    a, b = qd(rng, (n, m)), qd(rng, (m, k))
    c = md.qd_matmul(*a, *b)
    assert [p.shape for p in c] == [(n, k)] * 4
    assert misses(a, b, c, rng) == 0
    cut = md.qd_matmul(*a[:3], np.zeros((n, m)), *b)
    assert misses(a, b, cut, rng) == 40


def test_qd_matmul_shapes():
    z = lambda *s: [np.zeros(s)] * 4
    assert md.qd_matmul(*z(3, 0), *z(0, 2))[0].tolist() == [[0.0, 0.0]] * 3
    for a, b in ((z(3, 4), z(5, 2)), (z(3, 4)[:3] + [np.zeros((3, 3))], z(4, 2))):
        with pytest.raises(ValueError, match=r"\(m, k\)"):
            md.qd_matmul(*a, *b)
    with pytest.raises(TypeError):
        md.qd_matmul(*z(3, 4), *z(4))
    with pytest.raises(TypeError, match="b2"):
        md.qd_matmul(*z(3, 4), np.zeros((4, 2)), np.zeros((4, 2)), np.zeros((4, 2), complex), np.zeros((4, 2)))


def silence(f):
    """the longest time this thread does not run while another one runs f, as a share of the time f takes"""
    span, fault = [], []

    def run():
        start = perf_counter()
        try:
            f()
        except BaseException as e:
            fault.append(e)
        finally:
            span.extend((start, perf_counter()))

    t = threading.Thread(target=run)
    seen = []
    t.start()
    while not span:
        seen.append(perf_counter())
    t.join()
    if fault:
        raise fault[0]
    a, b = span
    at = [a] + [s for s in seen if a < s < b] + [b]
    return max(y - x for x, y in zip(at, at[1:])) / (b - a)


def test_products_release_the_gil():
    """another Python thread runs during a product. Control: it is silent for most of dd_horner, which holds the GIL"""
    rng = np.random.default_rng(4)
    h, z = rng.uniform(-1, 1, (300, 300)), np.zeros((300, 300))
    c = rng.uniform(-1, 1, (300, 60000))
    zero = np.zeros_like(c)
    shares = lambda f: [silence(f) for _ in range(3)]
    assert min(shares(lambda: md.dd_matmul(h, z, h, z))) < 0.5
    assert min(shares(lambda: md.qd_matmul(h, z, z, z, h, z, z, z))) < 0.5
    assert max(shares(lambda: md.dd_horner(c, zero, 0.5))) > 0.5
    with pytest.raises(ZeroDivisionError):
        silence(lambda: 1 / 0)
