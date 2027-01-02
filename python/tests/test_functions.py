"""DDArray's exp, log, sin, cos, sinh and cosh against mpmath at 400 bits, within the bounds that the package states. Each
check has a control: the same computation in float64, or a formula that cancels, must fail it."""

import mpmath
import numpy as np
import pytest
from mpmath import mp, mpf

import multidouble as md
from multidouble import DDArray

# relative bound in units of 2^-106 and absolute bound of each function
BOUNDS = {
    "exp": (5.465, mpf(2) ** -1073),
    "log": (15.351, mpf(2) ** -1071),
    "sin": (7.85, mpf(2) ** -1163),
    "cos": (7.85, mpf(2) ** -1163),
    "sinh": (9.83, 0),
    "cosh": (8.96, 0),
}
NAMES = list(BOUNDS)


@pytest.fixture(autouse=True)
def digits():
    with mp.workprec(400):
        yield


def worst(name, x, y):
    """the largest error of y as the function of x, in units of its bound"""
    relative, absolute = BOUNDS[name]
    f = getattr(mpmath, name)
    errors = []
    for a, b, c, d in zip(x.hi, x.lo, y.hi, y.lo):
        want = f(mpf(a) + mpf(b))
        size = mpf(relative) * mpf(2) ** -106 * abs(want) + absolute
        error = abs(mpf(c) + mpf(d) - want)
        errors.append(error / size if size else (mpf(0) if error == 0 else mpf("inf")))
    return max(errors)


def with_low(rng, hi):
    """hi with random low parts, a quarter of them zero"""
    return DDArray(hi, hi * 2.0**-54 * rng.uniform(-1, 1, len(hi)) * (rng.integers(0, 4, len(hi)) > 0))


def near(rng, step, k):
    """the double-doubles next to k step for a step given as an mpf, and points at random distances from 1/2 to 2^-100"""
    centers = [int(i) * step for i in k]
    offsets = rng.choice([-1, 1], len(k)) * 2.0 ** -rng.uniform(1, 100, len(k)) * (rng.integers(0, 3, len(k)) > 0)
    return DDArray(*md.dd_from_mp([c + mpf(o) for c, o in zip(centers, offsets)]))


def arguments(name, n=600):
    """by kind: the ranges in use, near 0, and around the points where the function's steps change"""
    rng = np.random.default_rng(41)
    signs = rng.choice([-1, 1], n)
    small = with_low(rng, signs * 2.0 ** -rng.uniform(0, 1000, n))
    if name == "log":
        return {
            "range": with_low(rng, 2.0 ** rng.uniform(-960, 1023, n)),
            "near 1": DDArray(1.0 + signs * 2.0 ** -rng.uniform(1, 60, n), 2.0**-54 * rng.uniform(-1, 1, n)),
            "subnormal": DDArray(rng.integers(1, 2**52, n) * 2.0**-1074),
            "powers of 2": DDArray(2.0 ** rng.integers(-1022, 1024, n)),
        }
    if name in ("sin", "cos"):
        return {
            "to 2000": with_low(rng, rng.uniform(-2000, 2000, n)),
            "to 2^52": with_low(rng, signs * 2.0 ** rng.uniform(11, 52, n)),
            "near 0": small,
            "near k pi/2": near(rng, mp.pi / 2, rng.integers(-1300, 1300, n)),
            "near large k pi/2": near(rng, mp.pi / 2, rng.integers(-(2**51), 2**51, n)),
        }
    low, high = (-700, 130) if name == "exp" else (-130, 130)
    return {
        "in use": with_low(rng, rng.uniform(low, high, n)),
        "range": with_low(rng, rng.uniform(-745 if name == "exp" else -710.4, 709.7, n)),
        "near 0": small,
        "near k ln 2 / 2": near(rng, mp.ln2 / 2, rng.integers(-300, 300, n)),
        "branches": with_low(rng, np.ravel([c * (1 + d * 2.0**-52) for c in (1, 1.5, 40) for d in range(-4, 5)])),
    }


@pytest.mark.parametrize("name", NAMES)
def test_within_the_bounds(name):
    """Control: float64, and the results without their low parts, miss the bounds."""
    for kind, x in arguments(name).items():
        y = getattr(x, name)()
        assert worst(name, x, y) <= 1, kind
        assert (y.hi + y.lo == y.hi).all()
    x = next(iter(arguments(name).values()))
    for hi in (getattr(np, name)(x.hi), getattr(x, name)().hi):
        assert worst(name, x, DDArray(hi)) > 1e10


def test_sinh_near_zero_control():
    """The difference of two exponentials misses sinh's bound near 0."""
    x = arguments("sinh")["near 0"]
    assert worst("sinh", x, (x.exp() - (-x).exp()) * 0.5) > 1e10


def same(a, b):
    """the same bits, NaNs aside"""
    return all(np.array_equal(p, q, equal_nan=True) and np.array_equal(np.signbit(p), np.signbit(q))
               for p, q in ((a.hi, b.hi), (a.lo, b.lo)))


@pytest.mark.parametrize("name", NAMES)
def test_bits_of_the_scalar_functions(name):
    """An array of one number takes the Rust crate's scalar function, and eight or more its lanes: the same bits, for
    special values among the others too. Control: the neighboring numbers' results differ."""
    special = [0.0, -0.0, np.inf, -np.inf, np.nan, 2.0**53, -1.0, 800.0, -800.0, 5e-324]
    x = DDArray.concatenate([*arguments(name, 200).values(), DDArray(special)])
    x = x[np.random.default_rng(42).permutation(x.size)]
    f = getattr(DDArray, name)
    one_by_one = DDArray.concatenate([f(x[i : i + 1]) for i in range(x.size)])
    assert same(f(x), one_by_one)
    assert not same(f(x), f(DDArray(np.nextafter(x.hi, 1.0), x.lo)))


def test_parity():
    """sinh and sin are odd and cosh and cos even, to the last bit, but for the sign of a zero low part, which the negation
    of a DDArray changes"""
    for name in ("sinh", "sin"):
        for x in arguments(name).values():
            y, z = getattr(x, name)(), -getattr(-x, name)()
            assert (z == y).all() and np.array_equal(np.signbit(z.hi), np.signbit(y.hi))
    for name in ("cosh", "cos"):
        for x in arguments(name).values():
            assert same(getattr(x, name)(), getattr(-x, name)())


@pytest.mark.parametrize("name", NAMES)
def test_any_shape(name):
    rng = np.random.default_rng(43)
    a = DDArray(rng.uniform(1, 2, (3, 4, 5)), rng.uniform(-1, 1, (3, 4, 5)) * 2.0**-54)
    f = getattr(DDArray, name)
    flat = f(a.reshape(-1))
    assert same(f(a), flat.reshape(3, 4, 5))
    assert same(f(a.T), f(a).T) and same(f(a[::-1, 1:3]), f(a)[::-1, 1:3])
    assert f(a[0, 0, 0]).shape == () and f(a[0, 0, 0]) == flat[0]
    assert f(a[:0]).shape == (0, 4, 5)


def test_edges():
    """Overflow, underflow, zeros, infinities, NaN and the arguments a function is not defined for"""
    inf, nan = np.inf, np.nan

    def check(name, x, want):
        y = getattr(DDArray(x), name)()
        assert np.array_equal(y.hi, want, equal_nan=True) and (np.signbit(y.hi) == np.signbit(want)).all(), name
        assert (y.lo == 0).all()

    check("exp", [0.0, -0.0, inf, -inf, nan, 709.79, 1e300, -745.21, -1e300], [1, 1, inf, 0.0, nan, inf, inf, 0.0, 0.0])
    check("log", [1.0, 0.0, -0.0, -1.0, -5e-324, -inf, inf, nan], [0.0, -inf, -inf, nan, nan, nan, inf, nan])
    beyond = np.nextafter(2.0**52, inf)
    check("sin", [0.0, -0.0, beyond, -beyond, 1e300, inf, -inf, nan], [0.0, -0.0] + [nan] * 6)
    check("cos", [0.0, -0.0, beyond, -beyond, 1e300, inf, -inf, nan], [1, 1] + [nan] * 6)
    check("sinh", [0.0, -0.0, 5e-324, 710.48, -710.48, inf, -inf, nan], [0.0, -0.0, 5e-324, inf, -inf, inf, -inf, nan])
    check("cosh", [0.0, -0.0, 5e-324, 710.48, -710.48, inf, -inf, nan], [1, 1, 1, inf, inf, inf, inf, nan])
    # the last arguments inside each range
    assert np.isfinite(DDArray([2.0**52, -(2.0**52)]).sin().hi).all()
    assert np.isfinite(DDArray([709.78, -745.13]).exp().hi).all() and DDArray(-745.13).exp().hi > 0
    assert np.isfinite(DDArray([710.47, -710.47]).sinh().hi).all() and np.isfinite(DDArray(710.47).cosh().hi)


def test_exp_loses_the_low_part_near_underflow():
    """At -700 the relative error can pass 2^-70, which the absolute term of the bound allows. Control: at -600 it stays
    within the relative term alone."""
    rng = np.random.default_rng(44)

    def relative(center):
        x = with_low(rng, center + rng.uniform(-1, 1, 500))
        y = x.exp()
        pairs = zip(x.hi, x.lo, y.hi, y.lo)
        return max(abs((mpf(c) + mpf(d)) / mpmath.exp(mpf(a) + mpf(b)) - 1) for a, b, c, d in pairs)

    assert mpf(2) ** -70 < relative(-700) < mpf(2) ** -60
    assert relative(-600) < 5.465 * mpf(2) ** -106
