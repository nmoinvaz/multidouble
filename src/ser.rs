//! `Ser<T, K>`: a scalar truncated power series in one variable t over [`Real`] (f64, [`DD`](crate::dd::DD),
//! [`QD`](crate::qd::QD) and [`OD`](crate::od::OD)), with at most K coefficients and a count `n` of the leading
//! coefficients that may be nonzero.
//!
//! It is the series of the code that integrates a system by Taylor expansion: `add`, `sub`, `neg`, `scale`, `mul`,
//! `recip`, `div`, `powi`, `sqrt`, `eval` and the shift of the expansion point ([`taylor_shift`]). The count `n` keeps a
//! constant or a linear function cheap in a product: `mul` forms `min(a.n + b.n - 1, K)` coefficients, each a sum over
//! the terms that can be nonzero. `recip` and `sqrt` return `n = K`, the series being dense in general.
//!
//! The sums of products (the coefficients of `mul`, the inner sums of the recurrences of `recip` and `sqrt`) go through
//! the type's accumulator ([`Real::acc_add_prod`], [`Real::acc_finish`]): `DdAcc`, `QdAcc` and `OdAcc` keep the error
//! terms of every product and every addition and round once, which is what a cancelling sum needs. For f64 the
//! accumulator is the plain sum. [`taylor_shift`] is not a Cauchy sum (each step is one product and one sum) and stays
//! in the type's own operations.
//!
//! It differs from [`jet::Series`](crate::jet::Series), [`jet::QSeries`](crate::jet::QSeries) and
//! [`jet::OSeries`](crate::jet::OSeries), the parameter arithmetic of the jets, in being generic over the number type
//! (f64 included), of any length K, with `n`, `sqrt`, `powi` and the shift. Those three keep their own code, so their
//! bits do not change. [`series`](crate::series) forms products of series whose coefficients are lane vectors.
//!
//! ```
//! use multidouble::dd::DD;
//! use multidouble::ser::Ser;
//!
//! // (1 + t)^3 / (1 + t)^2 = 1 + t
//! let x = Ser::<DD, 8>::var(DD::ONE);
//! let q = x.powi(3) / x.powi(2);
//! assert_eq!((q.get(0), q.get(1), q.get(2)), (DD::ONE, DD::ONE, DD::ZERO));
//! assert_eq!(x.powi(-1).get(3), -DD::ONE);
//! ```
use crate::real::{self, Real};
use std::ops::{Add, Div, Mul, Neg, Sub};

/// Deliberate breakage of the series' operations for the controls of the tests (feature `mutate`). The accumulator's
/// own control is [`real::mutate::PLAIN_CAUCHY`], which `mul`, `recip` and `sqrt` also honor.
pub mod mutate {
    /// `mul`'s `n` one short
    pub const MUL_N_SHORT: u32 = 1;
    /// the Cauchy range of `mul` ends one term early
    pub const MUL_DROP_LAST: u32 = 2;
    /// `recip` without its minus sign
    pub const RECIP_SIGN: u32 = 3;
    /// `sqrt` divides by o_0, not 2 o_0
    pub const SQRT_FACTOR: u32 = 4;
    /// `taylor_shift` one pass short
    pub const SHIFT_SHORT: u32 = 5;
    /// `powi` of a negative exponent forms the positive power
    pub const POWI_NEG_ABS: u32 = 6;
    /// number of ids
    pub const N: u32 = 6;
    /// the mutations' descriptions, by id
    pub const NAMES: [&str; 7] = [
        "none",
        "ser: mul's n one short",
        "ser: mul's Cauchy range one term short",
        "ser: recip without its minus sign",
        "ser: sqrt divides by o_0, not 2 o_0",
        "ser: taylor_shift one pass short",
        "ser: powi of a negative exponent is the positive power",
    ];

    #[cfg(feature = "mutate")]
    thread_local!(static ID: std::cell::Cell<u32> = const { std::cell::Cell::new(0) });

    /// select the mutation for the current thread (0 = none)
    #[cfg(feature = "mutate")]
    pub fn set(id: u32) {
        ID.with(|m| m.set(id));
    }

    /// whether mutation id is selected in the current thread
    #[cfg(feature = "mutate")]
    #[inline]
    pub fn on(id: u32) -> bool {
        ID.with(|m| m.get() == id)
    }

    /// whether mutation id is selected: never, without the feature `mutate`
    #[cfg(not(feature = "mutate"))]
    #[inline]
    pub fn on(_id: u32) -> bool {
        false
    }
}

/// A truncated power series c\[0\] + c\[1\] t + ... + c\[n - 1\] t^(n - 1) with room for K coefficients.
///
/// `n <= K` counts the leading coefficients that may be nonzero (0 is the zero series); `c[k]` for `k >= n` is zero and
/// is never read by the operations. Code that builds a series by hand keeps both.
#[derive(Clone, Copy, Debug)]
pub struct Ser<T: Real, const K: usize> {
    pub c: [T; K],
    pub n: usize,
}

/// sum_(i = lo..=hi) a\[i\] b\[k - i\] through the type's accumulator, zero for an empty range
#[inline]
fn cauchy_range<T: Real>(a: &[T], b: &[T], lo: usize, hi: usize, k: usize) -> T {
    if lo > hi {
        return T::ZERO;
    }
    if real::mutate::on(real::mutate::PLAIN_CAUCHY) {
        let mut s = a[lo] * b[k - lo];
        for i in lo + 1..=hi {
            s = s + a[i] * b[k - i];
        }
        return s;
    }
    let mut acc = T::acc_zero();
    for i in lo..=hi {
        acc = T::acc_add_prod(acc, a[i], b[k - i]);
    }
    T::acc_finish(acc)
}

impl<T: Real, const K: usize> Ser<T, K> {
    /// the zero series
    pub fn zero() -> Self {
        const { assert!(K >= 1, "a series has room for at least its value") }
        Ser { c: [T::ZERO; K], n: 0 }
    }

    /// the constant x
    pub fn cst(x: T) -> Self {
        let mut s = Self::zero();
        s.c[0] = x;
        s.n = 1;
        s
    }

    /// x0 + t
    ///
    /// # Panics
    ///
    /// Unless K >= 2.
    pub fn var(x0: T) -> Self {
        let mut s = Self::cst(x0);
        s.c[1] = T::ONE;
        s.n = 2;
        s
    }

    /// the series with the first K values of `v` as its coefficients
    pub fn from_slice(v: &[T]) -> Self {
        let mut s = Self::zero();
        let n = v.len().min(K);
        s.c[..n].copy_from_slice(&v[..n]);
        s.n = n;
        s
    }

    /// coefficient k, zero past `n`
    #[inline]
    pub fn get(&self, k: usize) -> T {
        if k < self.n {
            self.c[k]
        } else {
            T::ZERO
        }
    }

    /// the value at t, by Horner's rule in the type's own operations
    pub fn eval(&self, t: T) -> T {
        let mut s = T::ZERO;
        for k in (0..self.n).rev() {
            s = s * t + self.c[k];
        }
        s
    }

    /// self times the scalar x
    pub fn scale(&self, x: T) -> Self {
        let mut o = Self::zero();
        for k in 0..self.n {
            o.c[k] = self.c[k] * x;
        }
        o.n = self.n;
        o
    }

    /// self plus the scalar x
    pub fn add_scalar(&self, x: T) -> Self {
        let mut o = *self;
        if o.n == 0 {
            o.n = 1;
            o.c[0] = x;
        } else {
            o.c[0] = o.c[0] + x;
        }
        o
    }

    /// the product, truncated at K coefficients: coefficient k is the Cauchy sum over the terms with both indices below
    /// the factors' `n`, through the accumulator. `n` is `min(a.n + b.n - 1, K)`, and 0 when either factor is 0.
    fn mul_of(&self, o: &Self) -> Self {
        let mut r = Self::zero();
        if self.n == 0 || o.n == 0 {
            return r;
        }
        let mut n = (self.n + o.n - 1).min(K);
        if mutate::on(mutate::MUL_N_SHORT) && n > 1 {
            n -= 1;
        }
        for k in 0..n {
            let lo = k.saturating_sub(o.n - 1);
            let mut hi = k.min(self.n - 1);
            if mutate::on(mutate::MUL_DROP_LAST) && hi > lo {
                hi -= 1;
            }
            r.c[k] = cauchy_range(&self.c, &o.c, lo, hi, k);
        }
        r.n = n;
        r
    }

    /// 1 / self, with o_0 = 1 / a_0 and o_k = -(o_0 sum_(i = 1..=k) a_i o_(k-i)) formed in the type's precision. `n` is K
    /// (1 for a constant).
    ///
    /// # Panics
    ///
    /// When self is the zero series. A zero a_0 gives infinities or NaN, as the type's `recip` does.
    pub fn recip(&self) -> Self {
        assert!(self.n >= 1, "recip of the zero series");
        let mut o = Self::zero();
        let b0 = self.c[0].recip();
        o.c[0] = b0;
        if self.n == 1 {
            o.n = 1;
            return o;
        }
        for k in 1..K {
            let s = cauchy_range(&self.c, &o.c, 1, k.min(self.n - 1), k);
            o.c[k] = if mutate::on(mutate::RECIP_SIGN) {
                b0 * s
            } else {
                -(b0 * s)
            };
        }
        o.n = K;
        o
    }

    /// self times the reciprocal of `d`
    ///
    /// # Panics
    ///
    /// When `d` is the zero series.
    fn div_of(&self, d: &Self) -> Self {
        self.mul_of(&d.recip())
    }

    /// self^e by binary powering (`mul`), the power of the reciprocal for e < 0, and the constant 1 for e = 0
    ///
    /// # Panics
    ///
    /// For e < 0 when self is the zero series.
    pub fn powi(&self, e: i32) -> Self {
        if e < 0 {
            if mutate::on(mutate::POWI_NEG_ABS) {
                return self.powu(e.unsigned_abs());
            }
            return self.recip().powu(e.unsigned_abs());
        }
        self.powu(e as u32)
    }

    fn powu(&self, mut e: u32) -> Self {
        let mut r = Self::cst(T::ONE);
        let mut b = *self;
        let mut first = true;
        while e > 0 {
            if e & 1 == 1 {
                r = if first { b } else { r.mul_of(&b) };
                first = false;
            }
            e >>= 1;
            if e > 0 {
                b = b.mul_of(&b);
            }
        }
        if first {
            Self::cst(T::ONE)
        } else {
            r
        }
    }

    /// the square root: o_0 = sqrt(a_0) and o_k = (a_k - sum_(i = 1..k-1) o_i o_(k-i)) / (2 o_0), the division as a
    /// product by the reciprocal of 2 o_0. `n` is K (1 for a constant).
    ///
    /// # Panics
    ///
    /// When self is the zero series. A negative a_0 gives NaN, as the type's `sqrt` does. A zero a_0 with `n` > 1 gives
    /// infinities or NaN, as in [`Ser::recip`]: such a series has no power series square root.
    pub fn sqrt(&self) -> Self {
        assert!(self.n >= 1, "sqrt of the zero series");
        let mut o = Self::zero();
        let b0 = self.c[0].sqrt();
        o.c[0] = b0;
        if self.n == 1 {
            o.n = 1;
            return o;
        }
        let inv2b0 = if mutate::on(mutate::SQRT_FACTOR) {
            b0.recip()
        } else {
            (b0 + b0).recip()
        };
        for k in 1..K {
            let s = cauchy_range(&o.c, &o.c, 1, k - 1, k);
            o.c[k] = (self.get(k) - s) * inv2b0;
        }
        o.n = K;
        o
    }

    /// the series of f(x0 + delta + t) from that of f(x0 + t): [`taylor_shift`] on the `n` coefficients, all of them valid
    pub fn shifted(&self, delta: T) -> Self {
        let mut o = *self;
        taylor_shift(&mut o.c[..self.n], delta, self.n);
        o
    }
}

/// The coefficients of f(x0 + delta + t) from those of f(x0 + t) by repeated synthetic division (Horner's scheme), in
/// place: pass i = 0..min(kk, c.len()) adds delta times the next coefficient from the top down to index i, which leaves
/// c\[i\] final, so the first kk coefficients are those of the shifted series (all of them when kk >= c.len()). Each
/// step is one product and one sum in the type's own operations, not a Cauchy sum.
pub fn taylor_shift<T: Real>(c: &mut [T], delta: T, kk: usize) {
    let nb = c.len();
    let passes = if mutate::on(mutate::SHIFT_SHORT) {
        kk.saturating_sub(1)
    } else {
        kk
    };
    for i in 0..passes.min(nb) {
        for m in (i..nb - 1).rev() {
            c[m] = c[m] + delta * c[m + 1];
        }
    }
}

impl<T: Real, const K: usize> Add for Ser<T, K> {
    type Output = Self;
    /// `n` is the larger of the two
    fn add(self, o: Self) -> Self {
        let n = self.n.max(o.n);
        let mut r = Self::zero();
        for k in 0..n {
            r.c[k] = self.get(k) + o.get(k);
        }
        r.n = n;
        r
    }
}

impl<T: Real, const K: usize> Sub for Ser<T, K> {
    type Output = Self;
    /// `n` is the larger of the two
    fn sub(self, o: Self) -> Self {
        let n = self.n.max(o.n);
        let mut r = Self::zero();
        for k in 0..n {
            r.c[k] = self.get(k) - o.get(k);
        }
        r.n = n;
        r
    }
}

impl<T: Real, const K: usize> Neg for Ser<T, K> {
    type Output = Self;
    fn neg(self) -> Self {
        let mut r = self;
        for k in 0..self.n {
            r.c[k] = -self.c[k];
        }
        r
    }
}

impl<T: Real, const K: usize> Mul for Ser<T, K> {
    type Output = Self;
    fn mul(self, o: Self) -> Self {
        self.mul_of(&o)
    }
}
impl<T: Real, const K: usize> Mul for &Ser<T, K> {
    type Output = Ser<T, K>;
    fn mul(self, o: Self) -> Ser<T, K> {
        self.mul_of(o)
    }
}

impl<T: Real, const K: usize> Div for Ser<T, K> {
    type Output = Self;
    fn div(self, o: Self) -> Self {
        self.div_of(&o)
    }
}
impl<T: Real, const K: usize> Div for &Ser<T, K> {
    type Output = Ser<T, K>;
    fn div(self, o: Self) -> Ser<T, K> {
        self.div_of(o)
    }
}

macro_rules! by_ref {
    ($tr:ident, $f:ident) => {
        impl<T: Real, const K: usize> $tr for &Ser<T, K> {
            type Output = Ser<T, K>;
            fn $f(self, o: Self) -> Ser<T, K> {
                $tr::$f(*self, *o)
            }
        }
    };
}
by_ref!(Add, add);
by_ref!(Sub, sub);
