"""The error bounds of DD::sinh and DD::cosh (src/explog/hyperbolic.rs) in exact rational arithmetic, from the recursion
that the module's documentation proves. Every value printed is rounded up.

usage: python3 scripts/hyperbolic_bounds.py          the bounds in units of u^2 = 2^-106, per branch
       python3 scripts/hyperbolic_bounds.py check    the quoted bounds hold, and the controls exceed them: a series
                                                     three terms shorter, the reciprocal left out from 20 on, and sinh
                                                     by the exponential from 1/2 on; exits non-zero otherwise"""
import math
import sys
from fractions import Fraction as Fr

U = Fr(1, 2**53)
E_P = 5 * U**2 / (1 + U) ** 2      # DWTimesDW2
E_A = 3 * U**2 / (1 - 4 * U)       # AccurateDWPlusDW
E_F = 2 * U**2                     # DWPlusFP
E_D = 15 * U**2 + 56 * U**3        # DWDivDW2
E_X = Fr(5465, 1000) * U**2 + Fr(1, 2**1073)  # DD::exp
TINY = Fr(1, 2**900)               # what underflow of a low part can add, relative to the result
QUOTED = {"sinh": Fr(983, 100), "cosh": Fr(896, 100)}
# the argument where the series ends, its number of terms, and where e^-x / 2 is left out
START = {"sinh": Fr(3, 2), "cosh": Fr(1)}
TERMS = {"sinh": 17, "cosh": 15}
FAR = Fr(40)


def exp_interval(x, n=200):
    """e^x for a rational 0 <= x <= 40, by its partial sum and the bound of the rest"""
    s = t = Fr(1)
    for i in range(1, n):
        t *= x / i
        s += t
    return s, s + t * (x / n) / (1 - x / (n + 1))


def coefficient(n):
    """1/n! in two parts as src/explog.rs holds it: its relative error"""
    c = Fr(1, math.factorial(n))
    hi = float(c)
    lo = float(c - Fr(hi))
    assert float(Fr(hi) + Fr(lo)) == hi, f"1/{n}! is no double word"
    return abs(Fr(hi) + Fr(lo) - c) / c


def series(name, top, terms):
    """the series' bound for 0 <= x <= top"""
    odd = name == "sinh"
    z = top * top
    c = [Fr(1, math.factorial(2 * j + odd)) for j in range(terms + 1)]
    phi = [coefficient(2 * j + odd) for j in range(terms + 1)]
    exact, err = c[terms], phi[terms]
    for j in range(terms - 1, 0, -1):
        part = z * exact
        product = (1 + E_P) ** 2 * (1 + err) - 1
        exact = part + c[j]
        err = (1 + E_A) * (1 + (part * product + c[j] * phi[j]) / exact) - 1
    w = z * exact
    product = (1 + E_P) ** 2 * (1 + err) - 1
    if odd:
        product, last = (1 + product) * (1 + E_P) - 1, E_A
    else:
        last = E_F
    k = 2 * terms + 2 + odd
    rest = top ** (2 * terms + 2) / math.factorial(k) / (1 - z / ((k + 1) * (k + 2)))
    return (1 + last) * (1 + product * w / (1 + w)) - 1 + rest + TINY


def exponential(name, start, far):
    """the exponential's bound for x from start up, the reciprocal left out above far"""
    lo, _ = exp_interval(start * (1 - U))
    sign = 1 if name == "sinh" else -1
    f = 1 / (lo * lo)               # e^-2x
    ratio = f / (1 - f) if name == "sinh" else f / (1 + f)  # (e^-x / 2) / f(x)
    sum_error = E_X * (1 + 2 * sign * ratio) + E_D * ratio + 200 * U**4
    near = (1 + E_A) * (1 + sum_error) - 1 + TINY
    g = 1 / exp_interval(far * (1 - U))[0] ** 2
    return near, E_X + (1 + E_X) * g / (1 - g)


def bound(name, start=None, terms=None, far=FAR):
    start = START[name] if start is None else start
    terms = TERMS[name] if terms is None else terms
    return (series(name, start, terms), *exponential(name, start, far))


def up(x):
    return math.ceil(x / U**2 * 10**4) / 10**4


def main():
    for name in QUOTED:
        s, near, far = bound(name)
        print(f"{name}: series to {float(START[name])}, {TERMS[name]} terms: {up(s)}; by e^x from there: {up(near)}; "
              f"above {FAR}: {up(far)}; quoted {float(QUOTED[name])} u^2")
    if sys.argv[1:] != ["check"]:
        return
    for name, quoted in QUOTED.items():
        controls = {"series three terms shorter": dict(terms=TERMS[name] - 3), "no reciprocal from 20 on": dict(far=Fr(20))}
        if name == "sinh":
            controls["by e^x from 1/2 on"] = dict(start=Fr(1, 2))
        if max(bound(name)) > quoted * U**2:
            sys.exit(f"{name}: the quoted bound is too small")
        for what, change in controls.items():
            if max(bound(name, **change)) <= quoted * U**2:
                sys.exit(f"{name}: the control '{what}' did not exceed the bound")
            print(f"{name}: control '{what}': {up(max(bound(name, **change)))}")


if __name__ == "__main__":
    main()
