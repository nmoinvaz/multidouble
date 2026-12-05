"""The tables of src/fastpath.rs, the fast paths of the f64 exp, ln and atan2, from first principles in exact integer
and rational arithmetic, written to src/fastpath/tables.rs.

Every value is known to an interval of exact rationals, and each double-double is the greedy two-part rounding
(x_0 = RN(v), x_1 = RN(v - x_0)) where both ends of the interval give the same parts, which is checked.

* ln 2 from scripts/explog_constants.py's interval (the series sum 1 / (j 2^j)), pi from scripts/trig_tables.py's
  (Machin's formula, checked against Gauss's).
* exp: INV_LN2_128 = RN(128 / ln 2); LN2_128_HI, ln 2 / 128 rounded to 35 significant bits, so that k LN2_128_HI is
  exact for every integer |k| < 2^18; LN2_128_LO = RN(ln 2 / 128 - LN2_128_HI). EXP2[j] = 2^(j/128), j = 0..127, from
  the Taylor series of e^a at both ends of the interval of a = j ln 2 / 128: the partial sum is a lower bound for
  a >= 0, and the remainder after N terms is below twice the first omitted term for a < 1.
* ln: LN2_HI, ln 2 rounded to 42 significant bits (k LN2_HI exact for |k| < 2^11), and LN2_LO = RN(ln 2 - LN2_HI).
  The reduction writes a positive normal x as 2^e m, m in [OFF, 2 OFF), OFF = 0x1.6bp-1, from the bits of x less
  those of OFF: subinterval i = 0..127 holds the 2^45 bit patterns from OFF + i 2^45 on. INVC[i] = RN(1 / c_i), c_i
  the midpoint of its ends, but 1 for i = 74, the subinterval [1 - 2^-9, 1 + 2^-8) around 1 itself; LOGC[i] = -ln
  INVC[i] from 2 atanh(s), s = (v - 1) / (v + 1), its remainder bounded by a geometric series; 0 for i = 74. The
  largest |m INVC[i] - 1| over the subintervals is checked to be at most 2^-8 (1 + 2^-40).
* atan2: ATAN[i] = atan(i / 128), i = 0..=128, from Euler's series atan x = sum 2^(2n) (n!)^2 / (2n + 1)! x^(2n+1) /
  (1 + x^2)^(n+1), whose ratio of terms is below x^2 / (1 + x^2) <= 1/2, in fixed point: each term's floor errs by at
  most 2 units (its error halves and gains one floor per term), and the sum stops at the first zero term, past which
  the exact terms sum to at most 4 units. ATAN[128] is checked against pi / 4. PI_2 and PI are pi/2 and pi.

Bounds: the relative errors of the approximations h + l (src/fastpath.rs gives each term's origin), in exact
rationals, every rounding bounded by u = 2^-53 of the magnitude bound of its result, and each magnitude bound
carried up: exp's over the range of r, ln's per subinterval (at e = 0, the subinterval's least |ln m| from below; for
e != 0, |ln x| > -ln OFF) and around 1 relative to |r|, atan2's for i >= 1 against phi >= atan(1/256) and for i = 0
relative to |d|. Each must lie below 2^-67 and, with the roundings of l -+ E (2^-70.9 |h|) and the double-double's
16 u^2, below the test's E = 2^-65 |h|; the script stops otherwise.

usage: python3 scripts/fastpath_tables.py [out.rs]   (default src/fastpath/tables.rs; prints a summary)"""
import os
import struct
import sys
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import explog_constants as EC  # noqa: E402
import trig_tables as TT  # noqa: E402

P = 256  # fractional bits of the fixed-point and interval computations
OFF = 0x3fe6b00000000000  # 0x1.6bp-1: bits(1) - OFF = 74.5 2^45, so 1 lies mid-subinterval 74
CENTRAL = 74


def check(ok, what):
    """a failed check stops the generator before it writes, also under python -O (which drops asserts)"""
    if not ok:
        sys.exit(f'fastpath_tables.py: {what}')


def rn(x):
    """binary64 nearest to the rational x (Python's int / int true division is correctly rounded)"""
    return x.numerator / x.denominator if x != 0 else 0.0


def greedy(x, n):
    out = []
    for _ in range(n):
        f = rn(x)
        out.append(f)
        x -= Fr(f)
    return out


def dd(lo, hi, what):
    """the greedy two parts of every value in [lo, hi]"""
    a, b = greedy(lo, 2), greedy(hi, 2)
    check(a == b, f'{what}: the interval straddles a rounding boundary')
    return a


def bits(f):
    return struct.unpack('<Q', struct.pack('<d', f))[0]


def value(b):
    """the binary64 with bits b, as an exact rational"""
    return Fr(struct.unpack('<d', struct.pack('<Q', b))[0])


def exp_interval(alo, ahi, n=90):
    """[lower, upper] of e^a for every a in [alo, ahi], 0 <= alo <= ahi < 1"""
    def partial(a):
        s, t = Fr(0), Fr(1)
        for k in range(n):
            s += t
            t = t * a / (k + 1)
        return s, t  # t = a^n / n!, the first omitted term

    lo, _ = partial(alo)
    hi, t = partial(ahi)
    return lo, hi + 2 * t


def ln_interval(v, n=70):
    """[lower, upper] of ln v for a rational v in [1/2, 2]"""
    s = (v - 1) / (v + 1)
    z = s * s
    acc, t = Fr(0), s
    for k in range(n):
        acc += t / (2 * k + 1)
        t *= z
    # the remainder sum_{k >= n} s^(2k+1) / (2k+1) is at most |t| / (2n + 1) / (1 - z) in magnitude
    rem = abs(t) / (2 * n + 1) / (1 - z)
    return 2 * (acc - rem), 2 * (acc + rem)


def atan_interval(i, p=P):
    """[lower, upper] of atan(i / 128), 0 <= i <= 128"""
    if i == 0:
        return Fr(0), Fr(0)
    num, den = i * i, 16384 + i * i  # y = x^2 / (1 + x^2)
    t = (128 * i << p) // den  # floor(2^p x / (1 + x^2))
    s, n = 0, 0
    while t > 0:
        s += t
        t = t * (2 * n + 2) * num // ((2 * n + 3) * den)
        n += 1
    return Fr(s, 1 << p), Fr(s + 2 * n + 4, 1 << p)


U = Fr(1, 2 ** 53)


def lg2(x):
    """log2 of a positive rational, as a float for printing"""
    import math
    return math.log2(x.numerator) - math.log2(x.denominator)


def exp_bound(inv, c_hi, c_lo, l2lo, l2hi, xl=Fr(0)):
    """relative error bound of exp's h + l against e^(x + xl) 2^-e, |xl| <= xl joining the reduction's second term"""
    u = U
    K = Fr(130928)  # |k| <= RN(709 RN(128 / ln 2)) + 1
    tail = max(abs(l2lo / 128 - c_hi - Fr(c_lo)), abs(l2hi / 128 - c_hi - Fr(c_lo)))
    # the rounding of k LN2_128_LO (+ xl) and ln 2 / 128's omitted tail
    r_err = u * (K * abs(Fr(c_lo)) + xl) + K * tail
    dk = 709 * (abs(Fr(inv) - 128 / l2lo) + abs(Fr(inv) - 128 / l2hi) + u * Fr(inv))  # k's distance past 1/2
    R = ((Fr(1, 2) + dk) * l2hi / 128 + xl + r_err) * (1 + 2 * u)  # |rh|
    eR = 1 + 2 * R  # e^R for R < 1/2
    trunc = R ** 7 / 5040 * eR
    qv = Fr(1, 2) + R / 6 + R ** 2 / 24 + R ** 3 / 120 + R ** 4 / 720
    q_err = u * qv + 2 * u * R * (Fr(1, 6) + R / 24 + R ** 2 / 120 + R ** 3 / 720) + u * R * (Fr(1, 6) + R)
    pv = R * R * (qv + q_err) * (1 + u) ** 2
    p_err = R * R * qv * (2 * u + u * u) + R * R * q_err * (1 + u) ** 2
    m1 = u * R + pv  # |rl + p|
    mlo = (m1 * (1 + u) + u * R * R) * (1 + u)  # |lo|
    lo_err = u * m1 + u * mlo
    omit = u * R ** 3 / 2 * eR + (u * R) ** 2
    err1 = trunc + p_err + lo_err + omit + eR * r_err  # 1 + rh + lo against e^r
    # 2^(j/128) = th + tl in [1, 2): |tl| <= u th, the table's own error u^2 th; th rh = ah + al, th + ah = sh + sl
    i1 = 2 * u * (1 + R)
    i2 = (i1 + 2 * u * R) * (1 + u)
    i3 = (i2 + u * 2 * (1 + R)) * (1 + u)
    w = 2 * mlo + i3
    rec = u * i1 + u * i2 + u * i3 + u * w + 2 * u * mlo  # the four roundings and the omitted tl lo
    # relative to th e^r: the terms in th scale with it, the others are largest at th = 1
    return err1 * eR + (rec + 2 * u * u * eR) / (1 - R)


def ln_bound(lnt, rmaxes):
    """relative error bound of ln's h + l against ln x: the worst over the subintervals at e = 0, the one around 1
    relative to |r|, and e != 0; and the absolute bound over them all"""
    u = U
    worst, where, absolute = Fr(0), None, Fr(0)

    def abs_err(R, lch):
        t3 = R ** 3 / 3 * (1 + R) * (1 + 5 * u)
        t3_err = Fr(9, 2) * u * R ** 3 / 3 * (1 + R)
        trunc = R ** 10 / 10 / (1 - R)
        omit = u * R * R * R / (1 - R) + (u * R) ** 2
        h = (abs(lch) + R + R * R) * (1 + u) ** 3
        t = u * (abs(lch) + 2 * h + 2 * R + R * R) + Fr(1024) / 2 ** 44  # the tail before t3, e LN2_LO included
        rounds = 7 * u * t + u * (t + t3)
        return t3_err + trunc + omit + rounds + u * u * abs(lch) + Fr(1024) / 2 ** 98
    for i in range(128):
        if i == CENTRAL:
            continue
        a, b = value(OFF + (i << 45)), value(OFF + ((i + 1) << 45))
        # the least |ln m| on [a, b), which does not hold 1: at the end nearer 1, from below
        near = b if b <= 1 else a
        lo, hi = ln_interval(near)
        least = min(abs(lo), abs(hi))
        err = abs_err(rmaxes[i], Fr(lnt[i][1]))
        absolute = max(absolute, err)
        rel = err / least
        if rel > worst:
            worst, where = rel, i
    # around 1: c = 1, rl = 0, every term relative to |r| <= 2^-8, |ln(1 + r)| >= |r| (1 - |r|/2)
    R = Fr(1, 256)
    central = (Fr(9, 2) * u * R * R / 3 * (1 + R) + R ** 9 / 10 / (1 - R) + 8 * u * u
               + u * (R * R / 3 * (1 + R) * (1 + 5 * u) + 3 * u)) / (1 - R / 2)
    # e != 0: |ln x| > min(-ln OFF, ln 2 OFF), R <= 2^-8 (1 + 2^-40), |-ln c| < 0.35
    off = value(OFF)
    least = min(-ln_interval(off)[1], ln_interval(2 * off)[0])
    other_abs = abs_err(Fr(1, 256) * (1 + Fr(1, 2 ** 40)), Fr(35, 100) + 1075 * Fr(7, 10))
    other = other_abs / least
    # the terms around 1 bound the error by central (1 - R/2) |r| <= central (1 - R/2) R
    absolute = max(absolute, central * (1 - R / 2) * R, other_abs)
    return max(worst, central, other), where, central, other, absolute


def atan2_bound():
    """relative error bound of atan2's h + l against |atan2(y, x)|"""
    u = U
    D = Fr(1, 256) * (1 + 2 * u)  # |d|
    p_err = Fr(9, 2) * u * D ** 3 / 3
    trunc = D ** 11 / 11
    omit = u * D * D ** 4 + (u * D) ** 2
    # the quotient's absolute error: nh + tl is no normalized double-word (tl nears nh where th lies an ulp from c),
    # so each rounding is bounded by u of its operands' magnitudes; t's own rounding, |t - th - tl| <= u^2 t, moves
    # atan t by at most as much
    dl = 4 * u * (1 + u) ** 3  # |dl|: 1 + ph's tail <= 2u, pl <= u, c tl <= u (1 + u)
    s1 = (u * (1 + u) + D * dl) * (1 + u)  # |tl - qh dl|
    s2 = (2 * u * D + s1) * (1 + u)  # |rem + s1|, the remainder nh - qh dh below 2 u |qh|
    ql = s2 * (1 + u)
    quot = u * s1 + u * s2 + u * ql + s2 * dl / (1 - dl) + D * 8 * u * u + u * u
    ft = (2 * u * Fr(8, 10) + u * D + D ** 3 / 3) * (1 + u) ** 3  # |ft|, phi <= pi/4 + 2^-8
    rounds = 3 * u * ft + u * (4 * u * 4 + ft)  # the tail's roundings and the final one with gl + bl
    table = u * u * 4
    phi = Fr(1, 256) - Fr(1, 256) ** 3 / 3  # atan(1/256) >= 1/256 - 1/(3 256^3)
    i_ge1 = (p_err + trunc + omit + quot + rounds + table) / phi
    # i = 0: relative to |d|, as |atan d| >= |d| (1 - d^2/3); c = 0 leaves the quotient th + tl, within u^2 |d|
    i_0 = Fr(9, 2) * u * D * D / 3 + D ** 10 / 11 + u * u * (1 + u) + u * (D * D / 3 * (1 + u) ** 3) + u * u
    i_0 /= 1 - D * D / 3
    return max(i_ge1, i_0), i_ge1, i_0


def main():
    out = sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, '..', 'src', 'fastpath', 'tables.rs')
    l2lo, l2hi = EC.ln2_interval(P)

    # exp's reduction
    inv = rn(128 / l2hi)
    check(inv == rn(128 / l2lo), 'RN(128 / ln 2) not determined')
    c_hi = EC.rn_bits(l2lo / 128, 35)
    check(c_hi == EC.rn_bits(l2hi / 128, 35), 'ln 2 / 128 rounds to two 35-bit values')
    num = c_hi * Fr(2) ** (35 - 1 + 8)
    check(num.denominator == 1 and num.numerator < 2 ** 35, 'LN2_128_HI has more than 35 bits')
    c_lo = rn(l2lo / 128 - c_hi)
    check(c_lo == rn(l2hi / 128 - c_hi), 'RN(ln 2 / 128 - LN2_128_HI) not determined')
    exp2 = [dd(*exp_interval(j * l2lo / 128, j * l2hi / 128), f'2^({j}/128)') for j in range(128)]
    check(exp2[0] == [1.0, 0.0], '2^0')

    # ln's reduction
    l2_42 = EC.rn_bits(l2lo, 42)
    check(l2_42 == EC.rn_bits(l2hi, 42), 'ln 2 rounds to two 42-bit values')
    l2_42lo = rn(l2lo - l2_42)
    check(l2_42lo == rn(l2hi - l2_42), 'RN(ln 2 - LN2_HI) not determined')
    check(value(OFF + (CENTRAL << 45)) == 1 - Fr(1, 512) and value(OFF + ((CENTRAL + 1) << 45)) == 1 + Fr(1, 256),
          'subinterval 74 is not [1 - 2^-9, 1 + 2^-8)')
    lnt, rmax, rmaxes = [], Fr(0), []
    for i in range(128):
        a, b = value(OFF + (i << 45)), value(OFF + ((i + 1) << 45))
        invc = 1.0 if i == CENTRAL else rn(2 / (a + b))
        rmaxes.append(max(abs(a * Fr(invc) - 1), abs(b * Fr(invc) - 1)))
        rmax = max(rmax, rmaxes[-1])
        logc = [0.0, 0.0] if i == CENTRAL else dd(*[-v for v in reversed(ln_interval(Fr(invc)))], f'-ln INVC[{i}]')
        lnt.append([invc] + logc)
    check(rmax <= Fr(1, 256) * (1 + Fr(1, 2 ** 40)), f'|m INVC - 1| reaches {float(rmax)}')

    # atan2
    plo, phi = TT.pi_interval(TT.MACHIN, P)
    glo, ghi = TT.pi_interval(TT.GAUSS, P)
    check(max(plo, glo) <= min(phi, ghi), 'Machin and Gauss disagree on pi')
    pi_lo, pi_hi = Fr(plo, 1 << P), Fr(phi, 1 << P)
    atan = []
    for i in range(129):
        lo, hi = atan_interval(i)
        atan.append(dd(lo, hi, f'atan({i}/128)'))
    a1lo, a1hi = atan_interval(128)
    check(a1lo <= pi_hi / 4 and pi_lo / 4 <= a1hi, 'atan 1 is not pi/4')
    pi_2 = dd(pi_lo / 2, pi_hi / 2, 'pi/2')
    pi = dd(pi_lo, pi_hi, 'pi')

    be = exp_bound(inv, c_hi, c_lo, l2lo, l2hi)
    bl, where, bc, bo, bla = ln_bound(lnt, rmaxes)
    ba, ba1, ba0 = atan2_bound()
    for name, b in (('exp', be), ('ln', bl), ('atan2', ba)):
        check(b < Fr(1, 2 ** 67), f'{name}: bound 2^{lg2(b):.3f}')
        check(b + Fr(1, 2 ** 70) / Fr(181, 128) + 16 * U * U < Fr(1, 2 ** 65), f'{name}: past the test')
    # powr: e^(zh + zl), |zl| <= 2^-42, |z| <= 709, z's own roundings 6 u^2 |z|; ln's error to |w| 2^-74 and
    # |z| 2^-66 in the margin, its roundings relative u inside each term's slack
    bp = exp_bound(inv, c_hi, c_lo, l2lo, l2hi, Fr(1, 2 ** 42))
    check(bp < Fr(1, 2 ** 67), f'powr: exp bound 2^{lg2(bp):.3f}')
    check(bp + Fr(1, 2 ** 70) / Fr(181, 128) + 6 * U * U * 709 < Fr(1, 2 ** 65), 'powr: past the test')
    check(bla < Fr(1, 2 ** 74) * (1 - 4 * U), f'ln: absolute bound 2^{lg2(bla):.3f}')
    check(bl * (1 + Fr(1, 2 ** 40)) < Fr(1, 2 ** 66) * (1 - 4 * U), 'ln: relative bound past 2^-66')

    def f(x):
        return f'f64::from_bits(0x{bits(x):016x})'

    def arr(v):
        return '[' + ', '.join(f(x) for x in v) + ']'

    L = ['// Generated by scripts/fastpath_tables.py; do not edit. The derivations are in its docstring.', '']
    w = L.append
    w('/// RN(128 / ln 2)')
    w(f'pub(crate) const INV_LN2_128: f64 = {f(inv)};')
    w('/// ln 2 / 128 rounded to 35 significant bits: k LN2_128_HI is exact for every integer |k| < 2^18')
    w(f'pub(crate) const LN2_128_HI: f64 = {f(c_hi)};')
    w('/// RN(ln 2 / 128 - LN2_128_HI)')
    w(f'pub(crate) const LN2_128_LO: f64 = {f(c_lo)};')
    w('/// 2^(j/128), greedy two parts, j = 0..127')
    w('pub(crate) const EXP2: [[f64; 2]; 128] = [')
    for v in exp2:
        w(f'    {arr(v)},')
    w('];')
    w('/// ln 2 rounded to 42 significant bits: k LN2_HI is exact for every integer |k| < 2^11')
    w(f'pub(crate) const LN2_HI: f64 = {f(l2_42)};')
    w('/// RN(ln 2 - LN2_HI)')
    w(f'pub(crate) const LN2_LO: f64 = {f(l2_42lo)};')
    w('/// bits of 0x1.6bp-1, the bottom of the reduced argument\'s range [OFF, 2 OFF)')
    w(f'pub(crate) const OFF: u64 = 0x{OFF:016x};')
    w('/// [INVC, -ln INVC greedy two parts] of subinterval i = 0..127, INVC = RN(1 / its midpoint), 1 for i = 74')
    w('pub(crate) const LN: [[f64; 3]; 128] = [')
    for v in lnt:
        w(f'    {arr(v)},')
    w('];')
    w('/// atan(i/128), greedy two parts, i = 0..=128')
    w('pub(crate) const ATAN: [[f64; 2]; 129] = [')
    for v in atan:
        w(f'    {arr(v)},')
    w('];')
    w('/// pi/2, greedy two parts')
    w(f'pub(crate) const PI_2: [f64; 2] = {arr(pi_2)};')
    w('/// pi, greedy two parts')
    w(f'pub(crate) const PI: [f64; 2] = {arr(pi)};')
    tmp = out + '.tmp'
    with open(tmp, 'w') as fh:
        fh.write('\n'.join(L) + '\n')
    os.replace(tmp, out)
    print(f'RN(128/ln 2) = {inv!r}; LN2_128_HI = {float(c_hi)!r}; max |m INVC - 1| = 2^{float(rmax).hex()}')
    print(f'bounds: exp 2^{lg2(be):.3f}; ln 2^{lg2(bl):.3f} (worst subinterval {where} at e = 0, around 1 '
          f'2^{lg2(bc):.3f}, e != 0 2^{lg2(bo):.3f}); atan2 2^{lg2(ba):.3f} (i >= 1 2^{lg2(ba1):.3f}, '
          f'i = 0 2^{lg2(ba0):.3f}); powr: exp of zh + zl 2^{lg2(bp):.3f}, ln absolute 2^{lg2(bla):.3f}')
    print(f'wrote {out}')


if __name__ == '__main__':
    main()
