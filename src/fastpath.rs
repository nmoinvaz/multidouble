//! Fast paths of the f64 functions that round a double-double value once (`exp`, `ln`, `powr`, `atan2`): an
//! approximation h + l of the function in f64 operations, within a relative error bounded below, that settles the
//! rounding of the double-double value wherever it can, and gives way to the double-double function elsewhere. The
//! result is the double-double function's bits at every input, on every platform, at a small part of its cost.
//!
//! The test (A. Ziv, ACM TOMS 17(3), 1991): with E at least the approximation's error plus the double-double's own,
//! RN(h + (l - E)) = RN(h + (l + E)) makes RN constant on [h + l - E, h + l + E], as RN is monotone. That interval
//! holds the exact value and the double-double value, whose high part, normalized, is its RN; so that high part is
//! RN(h + l). Here E = 2^-65 |h|, which covers each approximation's bound (below 2^-67.49), the double-double's (at
//! most 16 u^2 relative, u = 2^-53) and the roundings of l -+ E (below 2^-70.9 |h|); `powr` adds terms for its
//! logarithm's error and the double-double power's. The approximations decide all but about one input in 2^11.
//!
//! The tables are `tables`, from `scripts/fastpath_tables.py`, which also sums each bound's terms in exact rationals;
//! their double-doubles are within 2^-106 relative.
use crate::dd::{quick_two_sum, two_prod, two_sum};
use crate::explog::mutate;
use crate::simd::Simd;
use crate::v8::V8;

#[rustfmt::skip]
mod tables;
use tables::*;

/// the test's margin E / |h|
const EPS: f64 = f64::from_bits((1023 - 65) << 52);

/// RN(h + l) where every value within E = 2^-65 |h| of h + l rounds the same, else None
#[inline(always)]
fn decided(h: f64, l: f64) -> Option<f64> {
    decided_by(h, l, EPS)
}

/// RN(h + l) where every value within E = m |h| of h + l rounds the same, else None
#[inline(always)]
fn decided_by(h: f64, l: f64, m: f64) -> Option<f64> {
    // a negative e swaps the two ends, which the comparison does not mind
    let e = h * m;
    if h + (l - e) == h + (l + e) || mutate::on(mutate::FAST_UNTESTED) {
        Some(h + l)
    } else {
        None
    }
}

/// The f64 operations of the approximations, on one value or on each lane of a `V8` by the same steps, so that one
/// derivation bounds both
trait Lane: Copy {
    fn splat(v: f64) -> Self;
    fn add(self, b: Self) -> Self;
    fn sub(self, b: Self) -> Self;
    fn mul(self, b: Self) -> Self;
    /// self b + c with one rounding
    fn fma(self, b: Self, c: Self) -> Self;
    /// f of each lane's value
    fn map(self, f: impl Fn(f64) -> f64) -> Self;
}

impl Lane for f64 {
    #[inline(always)]
    fn splat(v: f64) -> f64 {
        v
    }
    #[inline(always)]
    fn add(self, b: f64) -> f64 {
        self + b
    }
    #[inline(always)]
    fn sub(self, b: f64) -> f64 {
        self - b
    }
    #[inline(always)]
    fn mul(self, b: f64) -> f64 {
        self * b
    }
    #[inline(always)]
    fn fma(self, b: f64, c: f64) -> f64 {
        self.mul_add(b, c)
    }
    #[inline(always)]
    fn map(self, f: impl Fn(f64) -> f64) -> f64 {
        f(self)
    }
}

impl<S: Simd> Lane for V8<S> {
    #[inline(always)]
    fn splat(v: f64) -> Self {
        V8::splat(v)
    }
    #[inline(always)]
    fn add(self, b: Self) -> Self {
        V8::add(self, b)
    }
    #[inline(always)]
    fn sub(self, b: Self) -> Self {
        V8::sub(self, b)
    }
    #[inline(always)]
    fn mul(self, b: Self) -> Self {
        V8::mul(self, b)
    }
    #[inline(always)]
    fn fma(self, b: Self, c: Self) -> Self {
        V8::fma(self, b, c)
    }
    #[inline(always)]
    fn map(self, f: impl Fn(f64) -> f64) -> Self {
        V8::from_array(self.to_array().map(f))
    }
}

/// (s, e) with s + e = a + b exactly
#[inline(always)]
fn sum2<L: Lane>(a: L, b: L) -> (L, L) {
    let s = a.add(b);
    let bb = s.sub(a);
    (s, a.sub(s.sub(bb)).add(b.sub(bb)))
}

/// (s, e) with s + e = a + b exactly, for |a| >= |b| or a = 0
#[inline(always)]
fn fast2<L: Lane>(a: L, b: L) -> (L, L) {
    let s = a.add(b);
    (s, b.sub(s.sub(a)))
}

/// (p, e) with p + e = a b exactly
#[inline(always)]
fn prod2<L: Lane>(a: L, b: L) -> (L, L) {
    let p = a.mul(b);
    (p, a.fma(b, p.mul(L::splat(-1.0))))
}

/// the lanes' results y where ok has their bit, `slow` of x elsewhere
#[inline(always)]
fn finish<S: Simd>(x: V8<S>, y: V8<S>, ok: u8, slow: impl Fn(f64) -> f64) -> V8<S> {
    if ok == 0xff {
        return y;
    }
    let (xa, mut ya) = (x.to_array(), y.to_array());
    for j in 0..8 {
        if ok >> j & 1 == 0 {
            ya[j] = slow(xa[j]);
        }
    }
    V8::from_array(ya)
}

/// the lanes of `ok` that the test decides with margin m |h|, every lane of it under `FAST_UNTESTED`
#[inline(always)]
fn decided_lanes<S: Simd>(h: V8<S>, l: V8<S>, m: V8<S>, ok: u8) -> u8 {
    let e = h.mul(m);
    if mutate::on(mutate::FAST_UNTESTED) {
        ok
    } else {
        h.add(l.sub(e)).eq(h.add(l.add(e))).bits() & ok
    }
}

/// 2^e for -1022 <= e <= 1023
#[inline(always)]
fn two(e: i64) -> f64 {
    f64::from_bits(((1023 + e) as u64) << 52)
}

/// `DD::exp(x).hi` for -680 <= x <= 709, where e^x lies in [2^-982, 2^1023.9] and `DD::exp`'s high part is
/// RN(e^x 2^-e) 2^e within its relative bound 5.465 u^2; None outside, and where the approximation does not decide.
///
/// x = (128 e + j) ln 2 / 128 + r: k = 128 e + j = RN(x RN(128 / ln 2)) by the addition of 1.5 2^52, |k| <= 130928,
/// and |r| < 0.0027077. r = (x - k `LN2_128_HI`) - k `LN2_128_LO` = rh + rl within 2^-78.8: the first difference is
/// exact (k `LN2_128_HI` is, and for k != 0 both terms are multiples of 2^-61 with a difference below 2^-8.5), and
/// the product k `LN2_128_LO` and ln 2 / 128's omitted tail make the error. e^(rh + rl) = 1 + rh + lo, lo = rl + p +
/// rl rh, p = rh^2 q the Taylor terms of degrees 2 to 6 by Horner's rule: its remainder, below 2^-72, p's roundings,
/// below 3 u rh^2 q, lo's own two, and the omitted rl rh^2 / 2. Then 2^(j/128) = th + tl (`EXP2`) times it is sh + w:
/// th rh = ah + al and th + ah = sh + sl exactly, w = th lo + ((tl (1 + rh) + al) + sl) with four roundings, tl lo
/// omitted. In all h + l is within 2^-67.79 of e^r 2^(j/128) (`scripts/fastpath_tables.py` sums the terms), and the
/// scaling by 2^e is exact.
#[inline]
pub(crate) fn exp(x: f64) -> Option<f64> {
    // a NaN fails both comparisons
    if !(-680.0..=709.0).contains(&x) {
        return None;
    }
    let (h, l, kd) = exp_approx(x, None);
    decided(h, l).map(|y| y * two((kd as i64) >> 7))
}

/// `exp` on every lane, `slow` of each lane it does not give
#[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
#[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
pub(crate) fn exp_lanes<S: Simd>(x: V8<S>, slow: fn(f64) -> f64) -> V8<S> {
    let (lo, hi) = (x.ge(V8::splat(-680.0)), V8::splat(709.0).ge(x));
    let inside = lo.bits() & hi.bits();
    // the lanes outside run e^0
    let xs = if inside == 0xff {
        x
    } else {
        lo.and(hi).sel(x, V8::zero())
    };
    let (h, l, kd) = exp_approx(xs, None);
    let y = h.add(l).mul(kd.map(|k| two((k as i64) >> 7)));
    finish(x, y, decided_lanes(h, l, V8::splat(EPS), inside), slow)
}

/// (h, l, k) with h + l within 2^-67.79 of e^(x + xl) 2^-e, e = floor(k / 128) (`exp`'s derivation; xl, |xl| <=
/// 2^-42, joins the reduction's second term in its one rounding), for -680 <= x <= 709
#[inline(always)]
fn exp_approx<L: Lane>(x: L, xl: Option<L>) -> (L, L, L) {
    const SHIFT: f64 = 6755399441055744.0; // 1.5 2^52: adding it rounds to an integer, ties to even
    let kd = x.mul(L::splat(INV_LN2_128)).add(L::splat(SHIFT)).sub(L::splat(SHIFT));
    let b = match xl {
        Some(xl) => kd.fma(L::splat(-LN2_128_LO), xl),
        None => kd.mul(L::splat(-LN2_128_LO)),
    };
    let (rh, rl) = sum2(x.sub(kd.mul(L::splat(LN2_128_HI))), b);
    let th = kd.map(|k| EXP2[(k as i64 & 127) as usize][0]);
    let tl = kd.map(|k| EXP2[(k as i64 & 127) as usize][1]);
    let q = rh.fma(L::splat(1.0 / 720.0), L::splat(1.0 / 120.0));
    let q = rh.fma(q, L::splat(1.0 / 24.0));
    let q = rh.fma(q, L::splat(1.0 / 6.0));
    let q = rh.fma(q, L::splat(0.5));
    let p = rh.mul(rh).mul(q);
    let lo = rl.fma(rh, rl.add(p));
    let (ah, al) = prod2(th, rh);
    let (sh, sl) = fast2(th, ah);
    let w = th.fma(lo, tl.fma(rh, tl).add(al).add(sl));
    (sh, w, kd)
}

/// `DD::ln(x).hi` for a positive normal finite x, where `DD::ln`'s high part is RN(ln x) within its bound 15.351 u^2
/// |ln x| + 2^-1071 (2^-1071 is below 2^-1000 |ln x| for x != 1); None for other x, and where the approximation does
/// not decide.
///
/// x = 2^e m, m in [`OFF`, 2 `OFF`) = [0.709, 1.418), from x's bits less `OFF`'s: their top 12 bits are e and the
/// next 7 the subinterval i of m. With `LN`'s c = INVC[i], ln x = e ln 2 - ln c + ln(1 + r), r = m c - 1 = rh + rl
/// exactly (m c = ph + pl, and ph - 1 is exact by Sterbenz's lemma), |r| <= 2^-8 (1 + 2^-40); for i = 74, around 1,
/// c = 1 and r = m - 1. ln(1 + r) = rh - rh^2/2 + rl (1 - rh) + rh^3 q, rh^2 = sh + sl exactly and q the Taylor terms
/// 1/3 - rh/4 + ... + rh^6/9 by Horner's rule, its remainder below |r|^10/10 and rl rh^2 omitted. The sum
/// e `LN2_HI` + (-ln c)_hi + rh - sh/2 is exact as h and three two-sum errors (e `LN2_HI` is exact for |e| < 2^11);
/// the tail adds those errors, (-ln c)_lo, e `LN2_LO` and the small terms, then rh^3 q. Bounded per subinterval
/// against its least |ln m| at e = 0, relative to |r| around 1, and against |ln x| > -ln OFF for e != 0, h + l is
/// within 2^-67.51 |ln x| (`scripts/fastpath_tables.py`; the worst is subinterval 75, just above 1 + 2^-8).
#[inline]
pub(crate) fn ln(x: f64) -> Option<f64> {
    if !ln_takes(x) {
        return None;
    }
    let (h, l) = ln_approx(x);
    decided(h, l)
}

/// x positive, normal and finite: its bits in [bits(2^-1022), bits(inf))
#[inline(always)]
fn ln_takes(x: f64) -> bool {
    x.to_bits().wrapping_sub(0x0010_0000_0000_0000) < 0x7fe0_0000_0000_0000
}

/// `ln` on every lane, `slow` of each lane it does not give
#[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
#[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
pub(crate) fn ln_lanes<S: Simd>(x: V8<S>, slow: fn(f64) -> f64) -> V8<S> {
    let xa = x.to_array();
    let inside = (0..8).fold(0u8, |m, j| m | (ln_takes(xa[j]) as u8) << j);
    // the lanes outside run ln 1
    let xs = if inside == 0xff {
        x
    } else {
        V8::from_array(std::array::from_fn(|j| if inside >> j & 1 == 1 { xa[j] } else { 1.0 }))
    };
    let (h, l) = ln_approx(xs);
    finish(x, h.add(l), decided_lanes(h, l, V8::splat(EPS), inside), slow)
}

/// (h, l) with h + l within 2^-67.51 |ln x| of ln x (`ln`'s derivation), for a positive normal finite x
#[inline(always)]
fn ln_approx<L: Lane>(x: L) -> (L, L) {
    // x - OFF's bits: e in the top 12, the subinterval in the next 7
    let off = |v: f64| v.to_bits().wrapping_sub(OFF);
    let m = x.map(|v| f64::from_bits(v.to_bits().wrapping_sub(off(v) & 0xfff0_0000_0000_0000)));
    let e = x.map(|v| ((off(v) as i64) >> 52) as f64);
    let row = |v: f64| LN[((off(v) >> 45) & 127) as usize];
    let (c, lch, lcl) = (x.map(|v| row(v)[0]), x.map(|v| row(v)[1]), x.map(|v| row(v)[2]));
    let (ph, pl) = prod2(m, c);
    let (rh, rl) = fast2(ph.sub(L::splat(1.0)), pl);
    let (sh, sl) = prod2(rh, rh);
    let q = rh.fma(L::splat(1.0 / 9.0), L::splat(-1.0 / 8.0));
    let q = rh.fma(q, L::splat(1.0 / 7.0));
    let q = rh.fma(q, L::splat(-1.0 / 6.0));
    let q = rh.fma(q, L::splat(1.0 / 5.0));
    let q = rh.fma(q, L::splat(-1.0 / 4.0));
    let q = rh.fma(q, L::splat(1.0 / 3.0));
    let t3 = rh.mul(sh).mul(q);
    let (ah, al) = sum2(e.mul(L::splat(LN2_HI)), lch);
    let (bh, bl) = sum2(ah, rh);
    let (h, ch) = sum2(bh, sh.mul(L::splat(-0.5)));
    let rl1 = rl.mul(L::splat(-1.0)).fma(rh, rl);
    let t = L::splat(-0.5).fma(sl, rl1).add(lcl);
    let t = e.fma(L::splat(LN2_LO), t).add(al.add(bl).add(ch));
    (h, t.add(t3))
}

/// `powr`'s margin per unit of |p/q|: ln's absolute error, within 2^-75.48 (`scripts/fastpath_tables.py`)
const POWR_LN_ABS: f64 = f64::from_bits((1023 - 74) << 52);
/// `powr`'s margin per unit of |z|: ln's relative error, within 2^-67.51
const POWR_LN_REL: f64 = f64::from_bits((1023 - 66) << 52);
/// `powr`'s margin per unit of |p| + 16: the double-double power's own error, measured within 0.73 (|p| + 16) u^2
/// against the quad-double power, 44 times below the margin
const POWR_DD: f64 = f64::from_bits((1023 - 101) << 52);

/// `DD::powr(x, p, q).hi` for a positive normal finite x, p != 0 and q >= 1, where -670 <= z <= 709 below; None for
/// other arguments and where the approximation does not decide. Where it decides, the result is also RN(x^(p/q)).
///
/// x^(p/q) = e^z, z = w ln x, w = p/q. ln x = lh + ll from `ln`'s approximation, renormalized (exactly, as |ll| <
/// |lh|), within 2^-75.48 absolutely and 2^-67.51 |ln x| relatively. w = wh + wl with wl the exact remainder p - q wh
/// over q, rounded, and z = zh + zl the double-word product, within 6 u^2 |z| of w (lh + ll), |zl| <= 2^-42. So z errs
/// by at most |w| min(2^-75.48, 2^-67.51 |ln x|) + 2^-93, which is e^z's relative error, and `exp`'s approximation of
/// e^(zh + zl) adds 2^-67.79. The test's margin is 2^-65 |h| (`exp`'s, which also covers 2^-93) + min(|w| 2^-74, |zh|
/// 2^-66) |h| + (|p| + 16) 2^-101 |h|, the last term for the double-double power's own error, which grows with its
/// squarings; the margin's own roundings, relative u, fall within each term's slack. The double-double power's high
/// part is RN of its value: its last step scales a normalized double-double by a power of two, exactly for z >= -670,
/// as x^(p/q) >= 2^-966 keeps the low part normal.
#[inline]
pub(crate) fn powr(x: f64, p: i32, q: u32) -> Option<f64> {
    if p == 0 || q == 0 || !ln_takes(x) {
        return None;
    }
    let (zh, zl) = powr_arg(x, p, q);
    if !(-670.0..=709.0).contains(&zh) {
        return None;
    }
    let (h, l, kd) = exp_approx(zh, Some(zl));
    let (a, b) = powr_terms(p, q);
    decided_by(h, l, powr_margin(zh, a, b)).map(|y| y * two((kd as i64) >> 7))
}

/// `powr` on every lane, `slow` for a lane it leaves undecided or does not take; p != 0, q >= 1
#[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
#[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
pub(crate) fn powr_lanes<S: Simd>(x: V8<S>, p: i32, q: u32, slow: impl Fn(f64) -> f64) -> V8<S> {
    let takes = x.map(|v| if ln_takes(v) { 1.0 } else { 0.0 }).eq(V8::splat(1.0));
    // the lanes outside run 1^(p/q)
    let xs = if takes.bits() == 0xff {
        x
    } else {
        takes.sel(x, V8::splat(1.0))
    };
    let (zh, zl) = powr_arg(xs, p, q);
    let (lo, hi) = (zh.ge(V8::splat(-670.0)), V8::splat(709.0).ge(zh));
    let inside = takes.bits() & lo.bits() & hi.bits();
    // the lanes outside run e^0
    let (zh, zl) = if inside == 0xff {
        (zh, zl)
    } else {
        let m = lo.and(hi);
        (m.sel(zh, V8::zero()), m.sel(zl, V8::zero()))
    };
    let (h, l, kd) = exp_approx(zh, Some(zl));
    let (a, b) = powr_terms(p, q);
    let y = h.add(l).mul(kd.map(|k| two((k as i64) >> 7)));
    finish(
        x,
        y,
        decided_lanes(h, l, zh.map(|z| powr_margin(z, a, b)), inside),
        slow,
    )
}

/// z = (p/q) ln x as zh + zl (`powr`'s derivation)
#[inline(always)]
fn powr_arg<L: Lane>(x: L, p: i32, q: u32) -> (L, L) {
    let (lh, ll) = ln_approx(x);
    let (lh, ll) = fast2(lh, ll);
    let (pf, qf) = (p as f64, q as f64);
    let wh = pf / qf;
    let wl = (-wh).mul_add(qf, pf) / qf;
    let (zh, zl) = prod2(L::splat(wh), lh);
    (zh, L::splat(wh).fma(ll, L::splat(wl).fma(lh, zl)))
}

/// `powr`'s margin terms that do not depend on z: 2^-65 + (|p| + 16) 2^-101, and |p/q| 2^-74
#[inline(always)]
fn powr_terms(p: i32, q: u32) -> (f64, f64) {
    let a = EPS + (p.unsigned_abs() as f64 + 16.0) * POWR_DD;
    (a, (p as f64 / q as f64).abs() * POWR_LN_ABS)
}

/// `powr`'s margin relative to |h| at z = zh
#[inline(always)]
fn powr_margin(zh: f64, a: f64, b: f64) -> f64 {
    a + b.min(zh.abs() * POWR_LN_REL)
}

/// `real::atan2(y, x)`, `atan2_dd(y, x).hi`, for |x| and |y| in [2^-450, 2^451), where it is RN(atan2(y, x))
/// within the double-double's tested bound of 4 u^2 relative; None for other x and y, and where the approximation does
/// not decide.
///
/// With a = |y| and b = |x|, t = min / max = th + tl (th = RN(t), tl the exact remainder over the larger,
/// rounded), t in [2^-901, 1]; i = RN(128 th) and c = i/128, so |th - c| <= 1/256 and th - c is exact (Sterbenz's
/// lemma for i >= 1). atan t = atan c + atan d, d = (t - c) / (1 + t c), |d| <= 2^-8, d = dh + dl by one step of
/// the double-word quotient from 1 + t c = Dh + Dl (th c exact as a two-product): within 8.2 u^2 absolute with t's
/// own rounding, as th - c + tl is no normalized double-word, and th + tl itself for i = 0. atan d = dh + dl (1 -
/// dh^2) + p, p = dh^3 q, q = -1/3 + dh^2/5 - dh^4/7 + dh^6/9 by Horner's rule: its remainder is below |d|^11/11,
/// p within 4.5 u |d|^3/3, and dl dh^4 and dl^2 are omitted. atan c (`ATAN`) plus dh is exact as a two-sum; the
/// tail adds its error, atan c's low part, dl (1 - dh^2) and p. The angle is that sum phi, pi/2 - phi, pi - phi or
/// pi/2 + phi (`PI_2`, `PI`, exact as a two-sum and a tail) by the quadrant, then y's sign; it is at least
/// min(phi, pi/4), with phi >= atan(1/256) for i >= 1, and for i = 0 every term but dh is below 2^-16 |d|. In all
/// h + l is within 2^-67.49 of the angle (`scripts/fastpath_tables.py`), inside the test's 2^-65 with the
/// double-double's 4 u^2.
#[inline]
pub(crate) fn atan2(y: f64, x: f64) -> Option<f64> {
    let (h, l) = atan2_approx(y, x)?;
    decided(h, l).map(|v| v.copysign(y))
}

/// (h, l) with h + l within 2^-67.49 of |atan2(y, x)| (`atan2`'s derivation), for |x| and |y| in [2^-450, 2^451)
#[inline(always)]
fn atan2_approx(y: f64, x: f64) -> Option<(f64, f64)> {
    let (a, b) = (y.abs(), x.abs());
    // finite, nonzero and in [2^-450, 2^451): the quotient is normal and its remainder exact
    let near = |v: f64| (v.to_bits() >> 52).wrapping_sub(1023 - 450) < 901;
    if !(near(a) && near(b)) {
        return None;
    }
    let swap = a > b;
    let (n, d) = if swap { (b, a) } else { (a, b) };
    let th = n / d;
    let tl = (-th).mul_add(d, n) / d;
    const SHIFT: f64 = 6755399441055744.0; // 1.5 2^52: adding it rounds to an integer, ties to even
    let ci = (th * 128.0 + SHIFT) - SHIFT;
    let c = ci * (1.0 / 128.0);
    let nh = th - c;
    let (ph, pl) = two_prod(th, c);
    let (dh, dl) = quick_two_sum(1.0, ph);
    let dl = c.mul_add(tl, dl + pl);
    let qh = nh / dh;
    let ql = ((-qh).mul_add(dh, nh) + (-qh).mul_add(dl, tl)) / dh;
    let z = qh * qh;
    let q = z.mul_add(z.mul_add(z.mul_add(1.0 / 9.0, -1.0 / 7.0), 1.0 / 5.0), -1.0 / 3.0);
    let p = (qh * z) * q;
    let [ah, al] = ATAN[ci as usize];
    let (fh, fl) = two_sum(ah, qh);
    let ft = ((fl + al) + (-z).mul_add(ql, ql)) + p;
    let (bh, bl, s) = match (swap, x > 0.0) {
        (false, true) => (0.0, 0.0, 1.0),
        (true, true) => (PI_2[0], PI_2[1], -1.0),
        (false, false) => (PI[0], PI[1], -1.0),
        (true, false) => (PI_2[0], PI_2[1], 1.0),
    };
    let (gh, gl) = two_sum(bh, s * fh);
    Some((gh, (gl + bl) + s * ft))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::dd::DD;
    use crate::qd::QD;
    use crate::real::atan2_dd;

    struct Rng(u64);
    impl Rng {
        fn next(&mut self) -> u64 {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            self.0
        }
        /// uniform in [0, 1)
        fn u(&mut self) -> f64 {
            (self.next() >> 11) as f64 / (1u64 << 53) as f64
        }
        /// +-2^t with t uniform in [lo, hi)
        fn log(&mut self, lo: f64, hi: f64) -> f64 {
            let v = 2f64.powf(lo + (hi - lo) * self.u());
            if self.next() & 1 == 1 {
                -v
            } else {
                v
            }
        }
    }

    /// inputs whose function lies within the approximation's own error of a midpoint, so that the approximation
    /// rounds them differently from the double-double function; found by a search of 2^23 (exp) and 2^28 (ln,
    /// atan2, powr) random inputs
    const EXP_HARD: [u64; 6] = [
        0x40628d2fc02811ac,
        0x40805f7b9358cc7c,
        0xc079f9968c7132bb,
        0x40732df1ee5583b6,
        0x4082d826cad9f430,
        0xc07b960375643afe,
    ];
    const LN_HARD: [u64; 8] = [
        0x3ff00e30bc85c005,
        0x3ff25202ce964f06,
        0x3fefd69d759c2a74,
        0x3fefd115e419ad34,
        0x3ff02efb40b1fdeb,
        0x3ff039fff62f8864,
        0x3ff12e6a3fcdb02a,
        0x3ff00b9559e4a2bc,
    ];
    const ATAN2_HARD: [(u64, u64); 8] = [
        (0xbf63945f6dd9d82b, 0x3fe755f58ee33549),
        (0xbf663b69d867526e, 0x3fe0e6f84f80f927),
        (0x3f92fdef354be462, 0x3ff757ec5a336dcc),
        (0x3f72ff2dbf039a91, 0x3feff39cc7bd81d7),
        (0xbf66c67fbaf53a01, 0x3fef9c5f866644f4),
        (0xbfa01ca1f74310e8, 0x3fee06e46a452b18),
        (0xbfe593f011dc0810, 0x3fa66e2575038bab),
        (0x3f71b2a01c101308, 0x3ff51ed852445644),
    ];

    const POWR_HARD: [(u64, i32, u32); 8] = [
        (0x0654626460e4f056, 1, 3),
        (0x2bb0144da83de8fc, 2, 3),
        (0x4c451d7c42539e04, -1, 3),
        (0x3bfe6da7f9e6d243, 5, 7),
        (0x343a6a5ba1b2f4d7, 3, 2),
        (0x393be1533c10e7ca, -1, 2),
        (0x47b73e6c5f5174c2, 7, 1),
        (0x7e6cd31495dea50d, -2, 5),
    ];
    /// powr's (p, q): roots and powers of both signs, unreduced pairs, and large |p/q|
    const POWR_PQ: [(i32, u32); 16] = [
        (1, 3),
        (2, 3),
        (-1, 3),
        (5, 7),
        (3, 2),
        (-3, 2),
        (1, 2),
        (-1, 2),
        (7, 1),
        (-7, 1),
        (2, 1),
        (-2, 5),
        (4, 6),
        (31, 1),
        (-1001, 7),
        (100_000, 3),
    ];

    fn hard<const N: usize>(b: [u64; N]) -> Vec<f64> {
        b.map(f64::from_bits).to_vec()
    }

    fn atan2_hard() -> Vec<(f64, f64)> {
        ATAN2_HARD.map(|(y, x)| (f64::from_bits(y), f64::from_bits(x))).to_vec()
    }

    fn powr_hard() -> Vec<(f64, i32, u32)> {
        POWR_HARD.map(|(x, p, q)| (f64::from_bits(x), p, q)).to_vec()
    }

    /// powr's inputs, for each (p, q) of `POWR_PQ` and for p = 0, the extreme p and q = 1000: x = e^(z q/p) for z
    /// uniform over the fast path's range and past its ends (|z| <= 700 |p/q| below that, so that x is finite), x near
    /// 1, random bits over the normal range, exact powers, the hard cases, and zero, subnormal, negative and special
    /// values
    fn powr_inputs() -> Vec<(f64, i32, u32)> {
        let mut r = Rng(0x94d049bb133111eb);
        let mut v = powr_hard();
        let sp = [
            0.0,
            -0.0,
            1e-310,
            -1.0,
            f64::INFINITY,
            f64::NAN,
            f64::MIN_POSITIVE,
            f64::MAX,
            1.0,
            2.0,
            0.5,
            4.0,
            8.0,
            9.0,
            27.0,
            1.0 + f64::EPSILON,
        ];
        let extra = [(0, 1), (0, 3), (i32::MAX, 1), (i32::MIN, 3), (1, 1000), (-3, 1000)];
        for (p, q) in POWR_PQ.into_iter().chain(extra) {
            v.extend(sp.iter().map(|&x| (x, p, q)));
            let w = p as f64 / q as f64;
            for _ in 0..8000 {
                if w != 0.0 {
                    let (lo, hi) = (700f64.min(700.0 * w.abs()), 720f64.min(700.0 * w.abs()));
                    v.push((crate::explog::exp_f64((-lo + (hi + lo) * r.u()) / w), p, q));
                }
                v.push((1.0 + r.log(-52.0, -1.0), p, q));
                v.push((
                    f64::from_bits(0x0010_0000_0000_0000 + r.next() % 0x7fe0_0000_0000_0000),
                    p,
                    q,
                ));
            }
        }
        v
    }

    /// exp's inputs: uniform over the fast path's range and past its ends, log-uniform near 0, next to the ends of the
    /// reduction's intervals (|r| near its bound), the range's ends and the hard cases
    fn exp_inputs() -> Vec<f64> {
        let mut r = Rng(0x9e3779b97f4a7c15);
        let mut v = hard(EXP_HARD);
        v.extend([
            0.0,
            -0.0,
            -680.0,
            709.0,
            -708.0,
            -680.0000000000001,
            709.0000000000001,
            f64::NAN,
            f64::INFINITY,
        ]);
        for _ in 0..100_000 {
            v.push(-700.0 + 1420.0 * r.u());
            v.push(r.log(-60.0, 3.0));
            let k = (r.u() * 260_000.0) as i64 - 125_000;
            let x = (k as f64 + 0.5) * std::f64::consts::LN_2 / 128.0;
            v.push(f64::from_bits(x.to_bits().wrapping_add(r.next() % 7).wrapping_sub(3)));
        }
        v
    }

    /// ln's inputs: random bits over the normal range, near 1, next to the subintervals' ends, powers of two, the hard
    /// cases, and zero, subnormal, negative and special values
    fn ln_inputs() -> Vec<f64> {
        let mut r = Rng(0x2545f4914f6cdd1d);
        let mut v = hard(LN_HARD);
        v.extend([
            1.0,
            2.0,
            0.5,
            f64::MIN_POSITIVE,
            f64::MAX,
            0.0,
            -0.0,
            1e-310,
            -1.0,
            f64::INFINITY,
            f64::NAN,
        ]);
        v.extend((-1022..1024).map(|e| 2f64.powi(e)));
        for j in 1..200u64 {
            v.push(f64::from_bits(1f64.to_bits() + j));
            v.push(f64::from_bits(1f64.to_bits() - j));
        }
        for _ in 0..100_000 {
            v.push(f64::from_bits(0x0010_0000_0000_0000 + r.next() % 0x7fe0_0000_0000_0000));
            v.push(1.0 + r.log(-52.0, -1.0));
            let i = r.next() % 129;
            let e = (r.next() % 64) as i32 - 32;
            let b = (OFF + (i << 45)).wrapping_add(r.next() % 9).wrapping_sub(4);
            v.push(f64::from_bits(b) * 2f64.powi(e));
        }
        v
    }

    /// atan2's inputs, in every quadrant: random magnitudes over and past the fast path's range, ratios near 1 and
    /// next to the ends of the table's intervals, the hard cases, and zeros, infinities and NaNs
    fn atan2_inputs() -> Vec<(f64, f64)> {
        let mut r = Rng(0x5851f42d4c957f2d);
        let mut v = atan2_hard();
        let sp = [
            0.0,
            -0.0,
            1.0,
            -1.0,
            f64::INFINITY,
            f64::NEG_INFINITY,
            f64::NAN,
            1e-300,
            2f64.powi(451),
        ];
        v.extend(sp.iter().flat_map(|&y| sp.iter().map(move |&x| (y, x))));
        for _ in 0..100_000 {
            let (y, x) = (r.log(-460.0, 460.0), r.log(-460.0, 460.0));
            v.push((y, x));
            v.push((y, y * (1.0 + r.log(-50.0, -2.0))));
            let t = ((r.next() % 128) as f64 + 0.5) / 128.0;
            let x = r.log(-20.0, 20.0);
            let y = f64::from_bits((t * x.abs()).to_bits().wrapping_add(r.next() % 7).wrapping_sub(3));
            v.push(if r.next() & 1 == 0 { (y, x) } else { (x, -y) });
        }
        v
    }

    /// (inputs the fast path left undecided, inputs where it differs from the double-double function)
    fn compare<T: Copy>(xs: &[T], fast: impl Fn(T) -> Option<f64>, dd: impl Fn(T) -> f64) -> (usize, Vec<T>) {
        let (mut none, mut bad) = (0, vec![]);
        for &x in xs {
            match fast(x) {
                None => none += 1,
                Some(y) if y.to_bits() == dd(x).to_bits() => {}
                Some(_) => bad.push(x),
            }
        }
        (none, bad)
    }

    fn dd_exp(x: f64) -> f64 {
        DD::from_f64(x).exp().hi
    }

    fn dd_ln(x: f64) -> f64 {
        DD::from_f64(x).ln().hi
    }

    fn fast_atan2((y, x): (f64, f64)) -> Option<f64> {
        atan2(y, x)
    }

    fn dd_atan2((y, x): (f64, f64)) -> f64 {
        atan2_dd(y, x).hi
    }

    fn fast_powr((x, p, q): (f64, i32, u32)) -> Option<f64> {
        powr(x, p, q)
    }

    fn dd_powr((x, p, q): (f64, i32, u32)) -> f64 {
        DD::from_f64(x).powr(p, q).hi
    }

    /// Every result of the fast paths is the double-double function's high part, and they leave the hard cases
    /// undecided
    #[test]
    fn fast_paths_are_the_double_double_rounded() {
        let (_, bad) = compare(&exp_inputs(), exp, dd_exp);
        assert!(
            bad.is_empty(),
            "exp differs from DD::exp at {:?}",
            &bad[..bad.len().min(10)]
        );
        assert_eq!(
            compare(&hard(EXP_HARD), exp, dd_exp).0,
            EXP_HARD.len(),
            "exp decided a hard case"
        );
        let (_, bad) = compare(&ln_inputs(), ln, dd_ln);
        assert!(
            bad.is_empty(),
            "ln differs from DD::ln at {:?}",
            &bad[..bad.len().min(10)]
        );
        assert_eq!(
            compare(&hard(LN_HARD), ln, dd_ln).0,
            LN_HARD.len(),
            "ln decided a hard case"
        );
        let (_, bad) = compare(&atan2_inputs(), fast_atan2, dd_atan2);
        assert!(
            bad.is_empty(),
            "atan2 differs from atan2_dd at {:?}",
            &bad[..bad.len().min(10)]
        );
        assert_eq!(
            compare(&atan2_hard(), fast_atan2, dd_atan2).0,
            ATAN2_HARD.len(),
            "atan2 decided a hard case"
        );
        let (_, bad) = compare(&powr_inputs(), fast_powr, dd_powr);
        assert!(
            bad.is_empty(),
            "powr differs from DD::powr at {:?}",
            &bad[..bad.len().min(10)]
        );
        assert_eq!(
            compare(&powr_hard(), fast_powr, dd_powr).0,
            POWR_HARD.len(),
            "powr decided a hard case"
        );
    }

    /// The fast paths decide all but 2^-9 of uniformly random inputs in their ranges (the structured inputs above,
    /// such as 1 + d with few bits in d, whose ln d - d^2/2 + ... can lie next to a midpoint, are left out)
    #[test]
    fn fast_paths_decide_most_inputs() {
        let mut r = Rng(0xda942042e4dd58b5);
        let n = 100_000;
        let e = (0..n).filter(|_| exp(-680.0 + 1389.0 * r.u()).is_none()).count();
        let l = (0..n).filter(|_| ln(0.7 + 0.75 * r.u()).is_none()).count();
        let l2 = (0..n)
            .filter(|_| ln(f64::from_bits(0x0010_0000_0000_0000 + r.next() % 0x7fe0_0000_0000_0000)).is_none())
            .count();
        let a = (0..n)
            .filter(|_| atan2(r.log(-60.0, 60.0), r.log(-60.0, 60.0)).is_none())
            .count();
        // powr: |p/q| <= 7, so that ln's error, |p/q| 2^-74 in the margin, stays below the test's 2^-65
        let pq = [(1, 3), (2, 3), (-1, 2), (5, 7), (3, 2), (7, 1), (-2, 5)];
        let pw = (0..n)
            .filter(|&i| {
                let (p, q) = pq[i % pq.len()];
                let w = p as f64 / q as f64;
                let (lo, hi) = (670f64.min(700.0 * w.abs()), 709f64.min(700.0 * w.abs()));
                let x = crate::explog::exp_f64((-lo + (hi + lo) * r.u()) / w);
                powr(x, p, q).is_none()
            })
            .count();
        eprintln!("undecided of {n}: exp {e}, ln near 1 {l}, ln {l2}, atan2 {a}, powr {pw}");
        assert!(e.max(l).max(l2).max(a).max(pw) < n >> 9);
    }

    /// `V8::exp`, `V8::ln` and `V8::powr` give each lane the scalar's bits, among them lanes left undecided (the hard
    /// cases) and lanes outside the fast paths' ranges, on every backend the build has
    #[test]
    fn lanes_are_the_scalar() {
        fn check<S: Simd>(xs: &[f64], lanes: fn(V8<S>) -> V8<S>, scalar: fn(f64) -> f64, what: &str) {
            for c in xs.as_chunks::<8>().0 {
                let got = lanes(V8::from_array(*c)).to_array();
                for j in 0..8 {
                    assert_eq!(
                        got[j].to_bits(),
                        scalar(c[j]).to_bits(),
                        "{what} {} at {:e}",
                        S::NAME,
                        c[j]
                    );
                }
            }
        }
        fn all<S: Simd>() {
            let mut e = exp_inputs();
            e.splice(3..3, hard(EXP_HARD));
            check::<S>(&e, V8::exp, crate::explog::exp_f64, "exp");
            let mut l = ln_inputs();
            l.splice(5..5, hard(LN_HARD));
            check::<S>(&l, V8::ln, crate::explog::ln_of_f64, "ln");
            let (v, h) = (powr_inputs(), powr_hard());
            for (p, q) in POWR_PQ.into_iter().chain([(0, 1), (i32::MIN, 3), (1, 1000)]) {
                let mut xs: Vec<f64> = v.iter().filter(|t| (t.1, t.2) == (p, q)).map(|t| t.0).collect();
                // a hard case in each vector's lanes for its (p, q), at a lane each
                for (j, t) in h.iter().enumerate().filter(|(_, t)| (t.1, t.2) == (p, q)) {
                    xs.splice(8 * j + j % 8..8 * j + j % 8, [t.0]);
                }
                for c in xs.as_chunks::<8>().0 {
                    let got = V8::<S>::from_array(*c).powr(p, q).to_array();
                    for j in 0..8 {
                        assert_eq!(
                            got[j].to_bits(),
                            dd_powr((c[j], p, q)).to_bits(),
                            "powr {} at {:e}^({p}/{q})",
                            S::NAME,
                            c[j]
                        );
                    }
                }
            }
        }
        all::<crate::simd::Native>();
        all::<crate::simd::backend::Portable>();
    }

    /// relative error of h + l against the double-double reference, in units of 2^-67
    fn rel(h: f64, l: f64, want: DD) -> f64 {
        let e = ((DD::from_f64(h) + DD::from_f64(l) - want) / want).hi.abs() * 2f64.powi(67);
        assert!(e.is_finite(), "error {e} at h = {h:e}, l = {l:e}");
        e
    }

    /// the worst error of h + l, and the least of h alone where l is significant: the control, a wrong result fed
    /// through the same measurement
    struct Worst(f64, f64, usize);
    impl Worst {
        fn new() -> Self {
            Worst(0.0, f64::INFINITY, 0)
        }
        fn add(&mut self, h: f64, l: f64, want: DD) {
            self.add_in(h, l, want, 1.0);
        }
        /// in units of b 2^-67
        fn add_in(&mut self, h: f64, l: f64, want: DD, b: f64) {
            self.0 = self.0.max(rel(h, l, want) / b);
            if l.abs() > h.abs() * 2f64.powi(-60) {
                self.1 = self.1.min(rel(h, 0.0, want) / b);
                self.2 += 1;
            }
        }
        fn check(&self, bound: f64, what: &str) {
            eprintln!(
                "{what}: worst {:.4} of {bound:.4}, control {:.3e} of {}",
                self.0, self.1, self.2
            );
            assert!(self.0 <= bound, "{what}: {} past {bound}", self.0);
            assert!(self.2 > 0 && self.1 > bound, "{what} control: {} of {}", self.1, self.2);
        }
    }

    /// The approximations lie within their bounds of the double-double functions (themselves within 16 u^2): exp
    /// within 2^-67.79, ln within 2^-67.51, atan2 within 2^-67.49, and powr's within its own (`powr`'s derivation).
    /// Control: h alone is outside each.
    #[test]
    fn approximations_are_within_their_bounds() {
        let (mut we, mut wl, mut wa) = (Worst::new(), Worst::new(), Worst::new());
        for x in exp_inputs() {
            if (-680.0..=709.0).contains(&x) {
                let (h, l, kd) = exp_approx(x, None);
                let s = 2f64.powi(-((kd as i64) >> 7) as i32);
                let want = DD::from_f64(x).exp();
                let want = DD {
                    hi: want.hi * s,
                    lo: want.lo * s,
                };
                we.add(h, l, want);
            }
        }
        for x in ln_inputs() {
            if ln_takes(x) && x != 1.0 {
                let (h, l) = ln_approx(x);
                // `powr` renormalizes h + l with a fast two-sum, exact for |l| <= |h|
                assert!(l.abs() <= h.abs(), "ln's low part passes its high part at {x:e}");
                wl.add(h, l, DD::from_f64(x).ln());
            }
        }
        for (y, x) in atan2_inputs() {
            if let Some((h, l)) = atan2_approx(y, x) {
                let want = atan2_dd(y, x);
                wa.add(h, l, if y < 0.0 { -want } else { want });
            }
        }
        // powr, against the quad-double power: e^(zh + zl)'s 2^-67.79 + z's error, |p/q| min(2^-75.48, 2^-67.51 |ln x|)
        // + 2^-93, in units of that bound
        let mut wp = Worst::new();
        for (x, p, q) in powr_inputs() {
            if p == 0 || !ln_takes(x) {
                continue;
            }
            let (zh, zl) = powr_arg(x, p, q);
            if !(-670.0..=709.0).contains(&zh) {
                continue;
            }
            let (h, l, kd) = exp_approx(zh, Some(zl));
            let s = two((kd as i64) >> 7);
            let want = QD::from_f64(x).powr(p, q);
            let want = DD {
                hi: want.x[0],
                lo: want.x[1],
            };
            let w = (p as f64 / q as f64).abs();
            let b = 2f64.powf(-0.79) + (w * 2f64.powf(-8.48)).min(zh.abs() * 2f64.powf(-0.51)) + 2f64.powi(-26);
            wp.add_in(h * s, l * s, want, b);
        }
        we.check(2f64.powf(-0.79), "exp");
        wl.check(2f64.powf(-0.51), "ln");
        wa.check(2f64.powf(-0.49), "atan2");
        wp.check(1.0, "powr, in units of its bound");
    }

    /// Control (feature `mutate`): without the rounding test, the hard cases differ from the double-double functions
    #[cfg(feature = "mutate")]
    #[test]
    fn untested_fast_paths_differ() {
        mutate::set(mutate::FAST_UNTESTED);
        let e = compare(&hard(EXP_HARD), exp, dd_exp).1.len();
        let l = compare(&hard(LN_HARD), ln, dd_ln).1.len();
        let a = compare(&atan2_hard(), fast_atan2, dd_atan2).1.len();
        let p = compare(&powr_hard(), fast_powr, dd_powr).1.len();
        mutate::set(0);
        assert_eq!(
            (e, l, a, p),
            (EXP_HARD.len(), LN_HARD.len(), ATAN2_HARD.len(), POWR_HARD.len())
        );
    }
}
