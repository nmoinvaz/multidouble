//! The hyperbolic sine and cosine of the double-double type and of its lanes, each lane bitwise the scalar function of
//! its value.
//!
//! With a = |x| and a_h its leading part:
//!
//! * sinh below a_h = 3/2 is a + a w, w = z P(z) with z = a^2 and P the sum of z^(j-1) / (2j + 1)! for j = 1..=17, and
//!   x itself below a_h = 2^-53. cosh below a_h = 1 is 1 + w, with the sum of z^(j-1) / (2j)! for j = 1..=15. No term
//!   cancels, so sinh keeps its relative accuracy down to 0.
//! * From there on they are p - q and p + q, with p = e^a / 2 from `DD::exp`'s steps, scaled by 2^(k-1) instead of 2^k
//!   so that p overflows only where the result does, and q = 1 / (4 p). Above a_h = 40 they are p.
//!
//! sinh takes the sign of x last, so that sinh(-x) = -sinh(x) and cosh(-x) = cosh(x) bit for bit.
//!
//! Error bounds (u = 2^-53), for a double-word x: a finite result is within 9.83 u^2 |sinh x| or 8.96 u^2 cosh x. They
//! are proved here, not in the paper, and checked by Lean 4 on a model of this code without overflow (`ddSinh_ddB` and
//! `ddCosh_ddB` of paper/lean/ExpansionBounds/DDHyp2.lean). The proof takes the published bounds of the double-word
//! operations (`crate::dw`), e_P = 5u^2 / (1 + u)^2 for DWTimesDW2, e_A = 3u^2 / (1 - 4u) for AccurateDWPlusDW, e_F =
//! 2u^2 for DWPlusFP and e_D = 15u^2 + 56u^3 for DWDivDW2 (`DD::fast_div`), and `DD::exp`'s e_X = 5.465 u^2.
//!
//! * Series. Let c_j be the exact coefficients, phi_j the relative errors of their two parts, P_j = c_j + a^2 P_(j+1)
//!   the exact partial sums and d_j the relative error of the computed one. The computed z is a^2 (1 + e), |e| <= e_P,
//!   so the computed a^2 P_(j+1) errs by at most m_j = (1 + e_P)^2 (1 + d_(j+1)) - 1, and as all terms are positive
//!   1 + d_j <= (1 + e_A) (1 + s_j m_j + (1 - s_j) phi_j) with s_j = a^2 P_(j+1) / P_j. The last product and sum add
//!   (1 + e_P) and (1 + e_A) for sinh and (1 + e_F) for cosh in the same way, and the terms left out their sum. s_j
//!   grows with a, and with it each bound, so the bound at a = 3/2 or 1 holds below.
//! * Exponential. p = (e^a / 2) (1 + A), |A| <= e_X, and q = (1 + B) / (4 p), |B| <= e_D. So p -+ q errs from the
//!   result f by at most |A| (e^a +- e^-a) / 2 + |B| e^-a / 2 up to terms of order u^4, and the last sum adds e_A f.
//!   Relative to f that is e_A + e_X (1 +- 2s) + e_D s with s = e^-a / (2 f), which grows with s as e_D > 2 e_X, and s
//!   falls as a grows, so it is largest at the least a. Above 40, where q is left out, it is e_X + e^-2a / (1 - e^-2a).
//! * Underflow. Every product has a value above 2^-967, where DWTimesDW2 keeps e_P in binary64 with its subnormals
//!   (paper, Proposition 44), but for those of cosh near a = 0, which lose at most 2^-1068 beside 1. In the quotient only
//!   a product of p's low part can underflow, and then moves q by less than 2^-900 of it.
//!
//! `scripts/hyperbolic_bounds.py` evaluates both bounds in exact rational arithmetic: 9.824 u^2 for sinh just above 3/2
//! and 8.951 u^2 for cosh just above 1.
//!
//! A NaN gives a NaN, an infinity the infinity of sinh's sign and +inf for cosh, and a zero itself for sinh and one for
//! cosh. Past |x| = 710.4758..., where the result exceeds f64::MAX, it is infinite, with a zero low part.
use super::{expm1_red, mutate, scalar_nans, scale, Prec, INV_FACT};
use crate::dd::DD;
use crate::dv::DV;
use crate::simd::Simd;

/// the results overflow above this leading part: cosh 710.48 > f64::MAX
const OVERFLOW: f64 = 710.48;
/// above this leading part e^-a / 2 is below 2^-115 of the result and left out
const FAR: f64 = 40.0;

trait Quotient: Prec {
    /// 1 / (4 self) by DWDivDW2
    fn quarter_recip(self) -> Self;
}

impl Quotient for DD {
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn quarter_recip(self) -> DD {
        DD::from_f64(0.25).fast_div(self)
    }
}

impl<S: Simd> Quotient for DV<S> {
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn quarter_recip(self) -> Self {
        DV::splat_f(0.25).fast_div(self)
    }
}

/// sinh a or cosh a by the Taylor series, for 0 <= a_h < 3/2 or 1
#[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
#[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
fn by_series<T: Prec>(a: T, sinh: bool) -> T {
    let (mut terms, odd) = if sinh { (17, 1) } else { (15, 0) };
    if mutate::on(mutate::HYP_TERMS) {
        terms -= 3;
    }
    let z = a.times(a);
    let mut p = T::konst(&INV_FACT[2 * terms + odd]);
    for j in (1..terms).rev() {
        p = T::konst(&INV_FACT[2 * j + odd]).plus(z.times(p));
    }
    let w = z.times(p);
    if sinh {
        a.plus(a.times(w))
    } else {
        w.plus_one()
    }
}

/// sinh a or cosh a from e^a, for 1 <= a_h <= `OVERFLOW`, without e^-a / 2 on the lanes of far; an overflowing result
/// has an infinite leading part
#[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
#[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
fn by_exp<T: Quotient>(a: T, sinh: bool, far: u8) -> T {
    let (mut k, t) = expm1_red(a);
    for kj in &mut k[..T::L] {
        *kj -= 1;
    }
    let p = scale(t.plus_one(), &k);
    let q = p.quarter_recip();
    let q = if sinh { q.neg() } else { q };
    let far = if mutate::on(mutate::HYP_RECIP) { T::ALL } else { far };
    T::sel(T::mask(far), p, p.plus(q))
}

/// sinh x or cosh x (see the module doc)
#[inline]
fn hyperbolic<T: Quotient>(x: T, sinh: bool) -> T {
    T::hot(
        #[inline(always)]
        move || {
            let start = if sinh { 1.5 } else { 1.0 };
            let h = x.his();
            let (mut neg, mut tiny, mut small, mut far) = (0u8, 0u8, 0u8, 0u8);
            // the lanes whose result is special, and their results' magnitudes
            let (mut sp, mut v) = (0u8, [0.0; 8]);
            for j in 0..T::L {
                let a = h[j].abs();
                neg |= ((h[j] < 0.0) as u8) << j;
                tiny |= ((a < f64::EPSILON / 2.0) as u8) << j;
                small |= ((a < start) as u8) << j;
                far |= ((a > FAR) as u8) << j;
                if a.is_nan() {
                    (sp, v[j]) = (sp | 1 << j, h[j]);
                } else if a > OVERFLOW {
                    (sp, v[j]) = (sp | 1 << j, f64::INFINITY);
                }
            }
            // negated twice where positive, so that both signs of x give a low part of one sign of zero
            let m = x.neg();
            let a = T::sel(T::mask(neg), m, m.neg());
            let mut y = a;
            if small != 0 {
                y = by_series(a, sinh);
                if sinh {
                    y = T::sel(T::mask(tiny), a, y);
                }
            }
            if small != T::ALL {
                // the lanes of the series and the special values run e^2
                let e = by_exp(T::sel(T::mask(small | sp), T::from_f64(2.0), a), sinh, far);
                let eh = e.his();
                for j in 0..T::L {
                    if eh[j] == f64::INFINITY {
                        (sp, v[j]) = (sp | 1 << j, f64::INFINITY);
                    }
                }
                y = T::sel(T::mask(small), y, e);
                y = T::sel(T::mask(sp), T::from_f64s(&v), y);
            }
            if sinh {
                T::sel(T::mask(neg), y.neg(), y)
            } else {
                y
            }
        },
    )
}

impl DD {
    /// The hyperbolic sine, within 9.83 u^2 |sinh x| (u = 2^-53) for a double-word, proved in `explog::hyperbolic`
    /// (src/explog/hyperbolic.rs), also next to 0. An odd function bit for bit. A zero gives itself, and a result above
    /// f64::MAX is infinite.
    pub fn sinh(self) -> DD {
        hyperbolic(self, true)
    }
    /// The hyperbolic cosine, within 8.96 u^2 cosh x (u = 2^-53) for a double-word, proved beside `sinh`'s bound. An
    /// even function bit for bit. A result above f64::MAX is +inf.
    pub fn cosh(self) -> DD {
        hyperbolic(self, false)
    }
}

impl<S: Simd> DV<S> {
    /// sinh x on every lane, each lane bitwise `DD::sinh` of its value
    #[inline]
    pub fn sinh(self) -> Self {
        S::vectorize(
            #[inline(always)]
            || scalar_nans(self, hyperbolic(self, true), DD::sinh),
        )
    }
    /// cosh x on every lane, each lane bitwise `DD::cosh` of its value
    #[inline]
    pub fn cosh(self) -> Self {
        S::vectorize(
            #[inline(always)]
            || scalar_nans(self, hyperbolic(self, false), DD::cosh),
        )
    }
}
