"""DDArray against exact rational arithmetic and the functions it calls. Each check has a control: the same computation in
float64, or with a part dropped, must fail it."""

import operator
import pickle
from fractions import Fraction

import numpy as np
import pytest

import multidouble as md
from multidouble import DDArray

U2 = Fraction(1, 2**106)
OPS = [operator.add, operator.sub, operator.mul, operator.truediv]


def exact(a):
    """the exact values of a DDArray or a float64 array, as an object array of fractions"""
    hi, lo = (a.hi, a.lo) if isinstance(a, DDArray) else (np.asarray(a, dtype=float), np.zeros(np.shape(a)))
    out = np.empty(hi.shape, dtype=object)
    for i in np.ndindex(hi.shape):
        out[i] = Fraction(float(hi[i])) + Fraction(float(lo[i]))
    return out


def worst(got, want):
    """the largest relative error"""
    got = exact(got)
    assert got.shape == np.shape(want)
    return max(abs(got[i] - want[i]) / abs(want[i]) for i in np.ndindex(got.shape))


def random(seed, shape):
    rng = np.random.default_rng(seed)
    hi = rng.uniform(1, 2, shape) * rng.choice([-1, 1], shape)
    return DDArray(hi, hi * rng.uniform(-1, 1, shape) * 2.0**-54)


@pytest.mark.parametrize("op", OPS)
def test_operators_broadcast_and_keep_the_digits(op):
    """Each operator within 16 2^-106 of the exact result for every pair of shapes and types, from both sides. Control:
    float64 misses it."""
    a, b = random(1, (3, 4)), random(2, (3, 4))
    x = b.to_float64()
    others = [b, b[0], b[:, :1], b[1, 2], x, x[1], 3, 0.1, np.float64(0.1), np.float32(0.5), [1, 2, 3, 4]]
    for other in others:
        o = exact(other)
        for got, want in ((op(a, other), op(exact(a), o)), (op(other, a), op(o, exact(a)))):
            assert isinstance(got, DDArray) and worst(got, want) <= 16 * U2
            assert np.array_equal(got.hi + got.lo, got.hi)
    assert worst(op(a.to_float64(), x), op(exact(a), exact(b))) > 16 * U2


def test_operators_are_the_functions():
    """bit for bit the package's functions on the flat parts"""
    a, b = random(3, (2, 5)), random(4, (2, 5))
    for op, f in zip(OPS, (md.add, md.sub, md.mul, md.div)):
        got, want = op(a, b), f(a.hi.ravel(), a.lo.ravel(), b.hi.ravel(), b.lo.ravel())
        assert np.array_equal(got.hi.ravel(), want[0]) and np.array_equal(got.lo.ravel(), want[1])


def product_error(got, x, y):
    """the largest error of an entry of the product x y, over the sum of its terms' sizes"""
    got, x, y = exact(got), exact(x), exact(y)
    want, size = np.asarray(x @ y, dtype=object), np.asarray(np.abs(x) @ np.abs(y), dtype=object)
    assert got.shape == want.shape
    return max(abs(got[i] - want[i]) / size[i] for i in np.ndindex(got.shape))


def test_products_take_the_default_mode():
    """@ for matrices and vectors on either side is the exact sum within 1.001 2^-106 of sum |a b|; fast=True gives the
    bits of the functions' fast mode, which are others. Control: the hi parts alone miss the bound."""
    a, b, v, w = random(5, (6, 40)), random(6, (40, 5)), random(7, (40,)), random(8, (6,))
    for x, y in ((a, b), (a, v), (w, a), (v, v), (a, b.to_float64()), (w.to_float64(), a)):
        assert product_error(x @ y, x, y) <= Fraction(1001, 1000) * U2
        h = [z.hi if isinstance(z, DDArray) else z for z in (x, y)]
        assert product_error(DDArray(h[0]) @ h[1], x, y) > Fraction(1001, 1000) * U2
    fast = a.matmul(b, fast=True)
    want = md.dd_matmul(a.hi, a.lo, b.hi, b.lo, fast=True)
    assert np.array_equal(fast.lo, want[1]) and not np.array_equal(fast.lo, (a @ b).lo)
    for x, y in ((a, a), (a, random(9, (2, 2, 2))), (a, DDArray(1.0))):
        with pytest.raises(ValueError):
            x @ y


def test_products_are_normalized():
    """A default sum next to a midpoint comes from the functions with a hi that is not the float nearest hi + lo. The
    array holds the same number with the nearest one. Control: the function's own pair."""
    x, one = DDArray([1.0, 2.0**-53, 2.0**-107]), np.ones(3)
    hi, lo = md.dd_dot(x.hi, x.lo, one, 0 * one)
    assert hi + lo != hi
    rows = DDArray(np.stack([x.hi, x.hi]))
    for got in (x @ one, (rows @ one)[0], (rows @ one[:, None])[0, 0], rows.sum(1)[1]):
        assert got.hi + got.lo == got.hi and exact(got)[()] == Fraction(hi) + Fraction(lo)
        assert got == DDArray(1.0, 2.0**-53)


def test_construction_is_exact():
    """Any two parts are held as their exact sum, normalized, and integers up to 2^53. Control: one beyond is refused."""
    a = DDArray([1.0, 2.0**-60, 3.0], [2.0**-54, 1.0, -3.0])
    assert list(exact(a)) == [1 + Fraction(1, 2**54), 1 + Fraction(1, 2**60), 0]
    assert np.array_equal(a.hi, [1.0, 1.0, 0.0])
    assert exact(DDArray(2**53))[()] == 2**53
    for bad in (2**53 + 1, [0, -(2**53) - 1], [2**53 + 1, 0.0], [[0.5], [2**53 + 1]], 1j, "1", None, np.longdouble(1) if np.longdouble(1).nbytes > 8 else 1j):
        with pytest.raises(TypeError):
            DDArray(bad)
        with pytest.raises(TypeError):
            a + bad
    with pytest.raises(TypeError, match="masked"):
        DDArray(np.ma.masked_array([1.0, 2.0], [0, 1]))
    with pytest.raises(ValueError, match="one shape"):
        DDArray([1.0, 2.0], [1.0])
    assert DDArray(a) == a if a.size == 1 else (DDArray(a) == a).all()


def test_infinities_and_nan():
    """An infinity has no lo part, beside numbers that need normalizing too, and NaN is equal to nothing."""
    a = DDArray([np.inf, -np.inf, 2.0**-60, np.nan], [-1.0, 1.0, 1.0, 0.0])
    assert (a == [np.inf, -np.inf, 1 + 0.0, 0]).tolist() == [True, True, False, False]
    assert a.lo.tolist()[:3] == [0.0, 0.0, 2.0**-60] and a.hi[2] == 1.0 and np.isnan(a.hi[3])
    assert not (a[:2] < [np.inf, -np.inf]).any() and (a[:2] <= [np.inf, -np.inf]).all()
    assert not (a[3:] <= a[3:]).any()


def test_numpy_does_not_round_in_silence():
    """Every numpy function, ufunc and conversion raises TypeError. Control: on the hi parts they work."""
    a = random(10, (3, 3))
    calls = [np.exp, np.sum, np.abs, np.asarray, np.array, np.dot, np.linalg.norm, np.transpose, np.concatenate, np.max]
    for f in calls:
        args = {np.dot: (a, a), np.concatenate: ([a, a],)}.get(f, (a,))
        with pytest.raises(TypeError):
            f(*args)
        f(*({np.dot: (a.hi, a.hi), np.concatenate: ([a.hi, a.hi],)}.get(f, (a.hi,))))
    for f in (np.add, np.multiply, np.matmul):
        with pytest.raises(TypeError):
            f(a.hi, a)
    with pytest.raises(TypeError):
        np.zeros((3, 3))[:] = a
    with pytest.raises(TypeError):
        float(a)
    assert float(a[0, 0]) == a.hi[0, 0]


def test_comparisons_see_the_lo_part():
    """1 and 1 + 2^-80 are told apart in every comparison, both ways round. Control: float64 gets each of them wrong."""
    a, b = DDArray([1.0, 1.0, 2.0], [0.0, 2.0**-80, 0.0]), DDArray([1.0, 1.0, 1.0], [2.0**-80, 0.0, 0.0])
    for op in (operator.lt, operator.le, operator.gt, operator.ge, operator.eq, operator.ne):
        want = [op(x, y) for x, y in zip(exact(a), exact(b))]
        assert list(op(a, b)) == want
        assert list(op(a.to_float64(), b.to_float64())) != want
    assert (a == 1).tolist() == [True, False, False] and (1 < b).tolist() == [True, False, False]
    with pytest.raises(ValueError, match="ambiguous"):
        bool(a)
    with pytest.raises(TypeError):
        hash(a)
    assert (DDArray([np.nan]) == DDArray([np.nan])).tolist() == [False]


def test_shapes_sums_and_solves():
    """Views, sums along each axis and a solve of a planted system. Controls: float64's sum and solve miss the bounds."""
    a = random(11, (4, 4))
    assert a.T.shape == a.shape and (a.T.T == a).all() and a[1:, ::2].shape == (3, 2)
    assert np.shares_memory(a[1].hi, a.hi) and len(a) == 4 and (next(iter(a)) == a[0]).all()
    assert (abs(-a) == abs(a)).all() and (abs(a) >= 0).all() and ((-a) + a == 0).all()
    assert (a.reshape(2, 8).reshape(4, 4) == a).all() and (pickle.loads(pickle.dumps(a)) == a).all()
    for axis in (None, 0, 1, -1):
        size = np.sum(np.abs(exact(a)), axis=axis)
        err = np.abs(exact(a.sum(axis)) - np.sum(exact(a), axis=axis)) / size
        assert np.max(err) <= Fraction(1001, 1000) * U2
    lost = np.abs(exact(a.to_float64().sum(0)) - np.sum(exact(a), axis=0)) / np.sum(np.abs(exact(a)), axis=0)
    assert np.max(lost) > U2
    x = random(12, (4,))
    hilbert = DDArray(1.0) / (np.arange(4)[:, None] + np.arange(4) + 1)
    got = hilbert.solve(hilbert @ x)
    assert worst(got, exact(x)) <= 1e-27
    assert worst(np.linalg.solve(hilbert.to_float64(), (hilbert @ x).to_float64()), exact(x)) > 1e-27
    assert (DDArray.eye(4) @ a == a).all()
    assert "DDArray(hi=" in repr(a)


def test_running_sums_and_products():
    """Along every axis of several shapes, bit for bit the operators one after another, within 3 k 2^-106 of the sum of the
    sizes at step k, and with the last sum near the one that rounds once. Control: float64 misses that bound."""
    for shape in ((40,), (7, 23), (23, 7), (2, 9, 1), (1, 5), (3, 0), (0, 3)):
        a = random(13, shape)
        for axis in range(-len(shape), len(shape)):
            s, p = a.cumsum(axis), a.cumprod(axis)
            assert s.shape == p.shape == shape
            m, sm, pm = (DDArray._of(np.moveaxis(x.hi, axis, 0), np.moveaxis(x.lo, axis, 0)) for x in (a, s, p))
            for k in range(len(m)):
                want = (m[0], m[0]) if k == 0 else (sm[k - 1] + m[k], pm[k - 1] * m[k])
                for got, w in zip((sm[k], pm[k]), want):
                    assert np.array_equal(got.hi, w.hi) and np.array_equal(got.lo, w.lo)
    a = random(14, (500,))
    want, size = np.cumsum(exact(a)), np.cumsum(np.abs(exact(a)))

    def worst_step(got):
        return max(abs(g - w) / (z * (k + 1)) for k, (g, w, z) in enumerate(zip(exact(got), want, size)))

    assert worst_step(a.cumsum()) <= 3 * U2 < worst_step(np.cumsum(a.to_float64()))
    assert (random(13, (4, 5)).cumsum() == random(13, (4, 5)).reshape(-1).cumsum(0)).all()
    with pytest.raises(ValueError):
        a.cumsum(1)
    # memory that is not aligned for float64, in reverse or with gaps
    odd = np.ndarray((6,), np.float64, buffer=bytearray(49), offset=1)
    odd[:] = [1, 2, 3, 4, 5, 6]
    for view, want in ((odd, 21), (odd[::-1], 21), (odd[::2], 9)):
        assert DDArray(view).cumsum()[-1] == want and DDArray(view).cummax()[-1] == view.max()


def test_maxima_see_the_lo_part_and_nan():
    """Elementwise and running maxima of numbers with equal hi parts are the exact ones. Control: those of the hi parts
    differ. NaN spreads as in numpy."""
    rng = np.random.default_rng(15)
    a, b = (DDArray(rng.integers(1, 3, (30, 4)).astype(float), rng.uniform(-1, 1, (30, 4)) * 2.0**-60) for _ in "ab")
    assert (exact(DDArray.maximum(a, b)) == np.maximum(exact(a), exact(b))).all()
    assert (exact(DDArray.maximum(a, b.hi)) == np.maximum(exact(a), exact(b.hi))).all()
    assert (exact(DDArray.maximum(1.5, a[0])) == np.maximum(Fraction(3, 2), exact(a[0]))).all()
    for axis in (0, 1):
        want = np.maximum.accumulate(exact(a), axis=axis)
        assert (exact(a.cummax(axis)) == want).all()
        lost = np.maximum.accumulate(a.hi, axis=axis)
        assert (exact(lost) != want).any()
    odd = np.array([1.0, np.nan, 3.0, 0.0])
    assert np.array_equal(DDArray(odd).cummax().hi, np.maximum.accumulate(odd), equal_nan=True)
    for x, y in ((odd, 2.0), (2.0, odd), (odd, odd)):
        assert np.array_equal(DDArray.maximum(x, y).hi, np.maximum(x, y), equal_nan=True)


def test_concatenate():
    """both parts are joined, with a float64 array among them. Control: numpy's own function refuses."""
    a, b = random(16, (2, 3)), random(17, (1, 3))
    got = DDArray.concatenate([a, b, np.ones((1, 3))])
    assert (exact(got) == np.concatenate([exact(a), exact(b), exact(np.ones((1, 3)))])).all()
    assert DDArray.concatenate([a, a[:, :1]], axis=1).shape == (2, 4)
    shifted = a[:, 1:] - a[:, :-1]
    assert (np.abs(exact(shifted.cumsum(1))[:, -1] - exact(a)[:, -1] + exact(a)[:, 0]) < Fraction(1, 2**100)).all()
    with pytest.raises(TypeError):
        np.concatenate([a, b])
    with pytest.raises(ValueError):
        DDArray.concatenate([a, a[:, :1]])
