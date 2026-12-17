//! Fields: N = 8 B values of a lane type as B lane vectors (`Fl<T, B>`; a function on a grid of 8 B points, or 8 B
//! independent problems), with the power-series arithmetic that series methods for ODEs need on them: Cauchy products
//! of coefficient sequences (`cs`, `cs_range`, `cs_w`), Horner evaluation (`horner`), and a constant double-double
//! matrix applied to a field (`DMat`, for instance a spectral derivative). Every operation is the lane type's, so code
//! written over `Fl<T, B>` runs with values, dual numbers or quad-double lanes alike (`dual::Lane`).
//!
//! The products accumulate with the lane type's dot accumulator (`Lane::acc`), in the order of the index; for the f64
//! lanes (`VAL_F64` or `TAN_F64`) the B lane vectors' accumulations are interleaved, since a single f64 chain is
//! latency-bound, and each still sums its terms in index order. `cs_into`, `cs_range_into` and `cs_w_into` write the
//! same sums, bitwise, into a caller's field, with the accumulator and the terms borrowed (`Lane::acc_mut`), which
//! for jet lanes saves copying kilobytes per term. `cs_lane_into` and `cs_w_lane_into` are one lane vector of them,
//! for a caller that sums the lane vectors on separate threads, and `cs_par`, `cs_range_par` and `cs_w_par` do so for
//! long jet sums (`cs_splits`), bitwise the same. The order-k sums of a series formed one jet coefficient at a time
//! (`cs_at`, `cs_range_at`, `cs_w_at`) have the same pieces: one lane vector (`cs_lane_at`, `cs_w_lane_at`), and the
//! lane vectors on separate threads (`cs_at_par`, `cs_range_at_par`, `cs_w_at_par`, when `cs_at_splits`, which weighs
//! a product by its precision's cost), bitwise the same, and several independent order-k sums at once, every lane
//! vector of each its own task (`sums_at_par`, `SumAt`). The square of a series (`cs_sq` and the same kin, `SumAt::sq`)
//! sums each pair `x[j] x[k-j]` once for both of its orders, about half the products of `cs(x, x, k)`. A matrix product
//! is `MatLane::dmat_apply`: the double-double columns through the accumulator by default, the columns' f64 copy for
//! the f64 lanes, and on the quad- and octo-double lanes each column exactly from residues of the matrix (formed once)
//! and of the field (Ozaki scheme II).
use crate::dd::DD;
use crate::dual::{mutate, Counted, Dc, Dtn, Du, Dun, Fu, Fun, Lane, Ou, Oun, Qu, Qun, Tangents, F8};
use crate::dv::{DDotAcc, DV};
use crate::jet::{Jet, OJet, QJet};
use crate::linalg::DDLu;
use crate::od::OD;
use crate::ov::OV;
use crate::ozaki::{Od, Qd, KLONG};
use crate::qd::QD;
use crate::qv::QV;
use crate::simd::Simd;
use crate::v8::{M8, V8};
use rayon::prelude::*;
use std::ops::{Add, Div, Mul, Neg, Sub};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::OnceLock;

mod fft;

/// 8 B values of the lane type T as B lane vectors: value j is lane j % 8 of vector j / 8.
#[derive(Clone, Copy, Debug)]
#[repr(transparent)]
pub struct Fl<T: Lane, const B: usize>(pub [T; B]);

/// Scratch space for a series computed one lane vector at a time. `s[b][k]` holds order k
/// of vector b as a one-vector field. Each vector's orders are contiguous, so the ordinary
/// Cauchy sums can read them without striding across the other vectors.
///
/// This view reuses the allocation. It does **not** transpose existing coefficients.
/// Write the series through the view and keep the same order count when reusing it.
pub struct LaneSeries<'a, T: Lane, const B: usize> {
    data: &'a mut [Fl<T, 1>],
    orders: usize,
}

impl<'a, T: Lane, const B: usize> LaneSeries<'a, T, B> {
    /// Use the space of B vectors at each order for B contiguous series of the same length.
    #[inline]
    pub fn scratch(fields: &'a mut [Fl<T, B>]) -> Self {
        let orders = fields.len();
        let len = orders.checked_mul(B).expect("too many lane vectors");
        // SAFETY: Fl is transparent over [T; B]. Each field holds B consecutive Fl<T, 1>
        // with the same alignment as T. The exclusive borrow covers the same bytes and lifetime.
        let data = unsafe { std::slice::from_raw_parts_mut(fields.as_mut_ptr().cast(), len) };
        Self { data, orders }
    }
}

impl<T: Lane, const B: usize> std::ops::Index<usize> for LaneSeries<'_, T, B> {
    type Output = [Fl<T, 1>];

    #[inline]
    fn index(&self, b: usize) -> &Self::Output {
        assert!(b < B, "lane vector out of range");
        &self.data[b * self.orders..(b + 1) * self.orders]
    }
}

impl<T: Lane, const B: usize> std::ops::IndexMut<usize> for LaneSeries<'_, T, B> {
    #[inline]
    fn index_mut(&mut self, b: usize) -> &mut Self::Output {
        assert!(b < B, "lane vector out of range");
        &mut self.data[b * self.orders..(b + 1) * self.orders]
    }
}

/// The lane type's double-double vector (constants and values of `Fl<T, B>` come as these)
type Dv<T> = DV<<T as Lane>::S>;

macro_rules! fl_binop {
    ($tr:ident, $f:ident, $op:tt) => {
        impl<T: Lane, const B: usize> $tr for Fl<T, B> {
            type Output = Fl<T, B>;
            #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
            #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
            fn $f(self, o: Fl<T, B>) -> Fl<T, B> {
                let mut r = self.0;
                for b in 0..B {
                    r[b] = self.0[b] $op o.0[b];
                }
                Fl(r)
            }
        }
    };
}
fl_binop!(Add, add, +);
fl_binop!(Sub, sub, -);
fl_binop!(Mul, mul, *);
fl_binop!(Div, div, /);

impl<T: Lane, const B: usize> Neg for Fl<T, B> {
    type Output = Fl<T, B>;
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn neg(self) -> Fl<T, B> {
        let mut r = self.0;
        for b in 0..B {
            r[b] = -self.0[b];
        }
        Fl(r)
    }
}

impl<T: Lane, const B: usize> Fl<T, B> {
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    pub fn zero() -> Self {
        Fl([T::zero(); B])
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    pub fn splat(x: DD) -> Self {
        Fl([T::splat(x); B])
    }
    /// a constant field (zero tangents)
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    pub fn cst(c: &Fl<Dv<T>, B>) -> Self {
        let mut r = [T::zero(); B];
        for b in 0..B {
            r[b] = T::cst(c.0[b]);
        }
        Fl(r)
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    pub fn muls(self, s: DD) -> Self {
        let sv = DV::splat(s);
        let mut r = self.0;
        for b in 0..B {
            r[b] = self.0[b].mulc(sv);
        }
        Fl(r)
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    pub fn mulf(self, s: f64) -> Self {
        let mut r = self.0;
        for b in 0..B {
            r[b] = self.0[b].mulf(s);
        }
        Fl(r)
    }
    /// times a power of two, every part exact (`Lane::mul_pwr2`): bitwise `mulf(s)` for such s
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    pub fn mul_pwr2(self, s: f64) -> Self {
        let mut r = self.0;
        for b in 0..B {
            r[b] = self.0[b].mul_pwr2(s);
        }
        Fl(r)
    }
    /// times a lane-constant scalar of the lane type (e.g. a frequency that carries a tangent)
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    pub fn mul_t(self, s: T) -> Self {
        let mut r = self.0;
        for b in 0..B {
            r[b] = self.0[b] * s;
        }
        Fl(r)
    }
    /// the square root of every value, with its tangents or series coefficients (`Lane::sqrt`)
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    pub fn sqrt(self) -> Self {
        let mut r = self.0;
        for b in 0..B {
            r[b] = self.0[b].sqrt();
        }
        Fl(r)
    }
    /// e^x of every value, with its tangents or series coefficients (`Lane::exp`)
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    pub fn exp(self) -> Self {
        let mut r = self.0;
        for b in 0..B {
            r[b] = self.0[b].exp();
        }
        Fl(r)
    }
    /// the natural logarithm of every value, with its tangents or series coefficients (`Lane::ln`)
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    pub fn ln(self) -> Self {
        let mut r = self.0;
        for b in 0..B {
            r[b] = self.0[b].ln();
        }
        Fl(r)
    }
    /// x^(p/q) of every value, q >= 1, with its tangents or series coefficients (`Lane::powr`)
    pub fn powr(self, p: i32, q: u32) -> Self {
        let mut r = self.0;
        for b in 0..B {
            r[b] = self.0[b].powr(p, q);
        }
        Fl(r)
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    pub fn adds(self, s: DD) -> Self {
        let sv = DV::splat(s);
        let mut r = self.0;
        for b in 0..B {
            r[b] = self.0[b].addc(sv);
        }
        Fl(r)
    }
    pub fn val(&self) -> Fl<Dv<T>, B> {
        let mut r = [DV::zero(); B];
        for b in 0..B {
            r[b] = self.0[b].val();
        }
        Fl(r)
    }
    /// times a parameter constant (`Lane::mulp`)
    pub fn mulp(self, p: T::P) -> Self {
        let mut r = self.0;
        for b in 0..B {
            r[b] = self.0[b].mulp(p);
        }
        Fl(r)
    }
    /// coefficient k of every lane of `from` into this field's, the others unchanged (`Lane::copy_at`)
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    pub fn copy_at(&mut self, from: &Self, k: usize) {
        for b in 0..B {
            T::copy_at(&from.0[b], k, &mut self.0[b]);
        }
    }
    /// coefficient k of `self * o` into coefficient k of every lane of `out`, the others unchanged (`Lane::mul_at`):
    /// one order of a product whose lower orders `out` keeps
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    pub fn mul_at(&self, o: &Self, k: usize, out: &mut Self) {
        for b in 0..B {
            T::mul_at(&self.0[b], &o.0[b], k, &mut out.0[b]);
        }
    }
    /// coefficient k of `self.mul_t(s)` into coefficient k of every lane of `out` (`Lane::mul_at`)
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    pub fn mul_t_at(&self, s: &T, k: usize, out: &mut Self) {
        for b in 0..B {
            T::mul_at(&self.0[b], s, k, &mut out.0[b]);
        }
    }
    /// coefficient k of `self / o` into coefficient k of every lane of `out`, from the quotient's coefficients
    /// 0..k - 1 already in `out` (`Lane::div_at`)
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    pub fn div_at(&self, o: &Self, k: usize, out: &mut Self) {
        for b in 0..B {
            T::div_at(&self.0[b], &o.0[b], k, &mut out.0[b]);
        }
    }
    /// coefficient k of `self.mulp(p)` into coefficient k of every lane of `out` (`Lane::mulp_at`)
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    pub fn mulp_at(&self, p: &T::P, k: usize, out: &mut Self) {
        for b in 0..B {
            T::mulp_at(&self.0[b], p, k, &mut out.0[b]);
        }
    }
    /// plus a parameter constant (`Lane::addp`)
    pub fn addp(self, p: T::P) -> Self {
        let mut r = self.0;
        for b in 0..B {
            r[b] = self.0[b].addp(p);
        }
        Fl(r)
    }
    /// coefficient k of every lane (`Lane::coef`)
    pub fn coef(&self, k: usize) -> Fl<Dv<T>, B> {
        let mut r = [DV::zero(); B];
        for b in 0..B {
            r[b] = self.0[b].coef(k);
        }
        Fl(r)
    }
    /// set coefficient k of every lane (`Lane::set_coef`, jets)
    pub fn set_coef(&mut self, k: usize, c: &Fl<Dv<T>, B>) {
        for b in 0..B {
            self.0[b].set_coef(k, c.0[b]);
        }
    }
    /// coefficient k of every lane in quad-double (`Lane::coef_qd`)
    pub fn coef_qd(&self, k: usize) -> Fl<QV<T::S>, B> {
        let mut r = [QV::zero(); B];
        for b in 0..B {
            r[b] = self.0[b].coef_qd(k);
        }
        Fl(r)
    }
    /// set coefficient k of every lane from quad-double (`Lane::set_coef_qd`, jets)
    pub fn set_coef_qd(&mut self, k: usize, c: &Fl<QV<T::S>, B>) {
        for b in 0..B {
            self.0[b].set_coef_qd(k, c.0[b]);
        }
    }
    /// coefficient k of every lane in octo-double (`Lane::coef_od`)
    pub fn coef_od(&self, k: usize) -> Fl<OV<T::S>, B> {
        let mut r = [OV::zero(); B];
        for b in 0..B {
            r[b] = self.0[b].coef_od(k);
        }
        Fl(r)
    }
    /// set coefficient k of every lane from octo-double (`Lane::set_coef_od`, jets)
    pub fn set_coef_od(&mut self, k: usize, c: &Fl<OV<T::S>, B>) {
        for b in 0..B {
            self.0[b].set_coef_od(k, c.0[b]);
        }
    }
    pub fn tan(&self) -> Fl<Dv<T>, B> {
        let mut r = [DV::zero(); B];
        for b in 0..B {
            r[b] = self.0[b].tan();
        }
        Fl(r)
    }
    pub fn from_vt(v: &Fl<Dv<T>, B>, t: &Fl<Dv<T>, B>) -> Self {
        let mut r = [T::zero(); B];
        for b in 0..B {
            r[b] = T::from_vt(v.0[b], t.0[b]);
        }
        Fl(r)
    }
    /// tangent k of every lane rounded to double-double (`Lane::tan_k`)
    pub fn tan_k(&self, k: usize) -> Fl<Dv<T>, B> {
        Fl(std::array::from_fn(|b| self.0[b].tan_k(k)))
    }
    /// value v and tangents t of every lane, exactly (`Lane::from_vt_n`)
    pub fn from_vt_n(v: &Fl<Dv<T>, B>, t: &[Fl<Dv<T>, B>]) -> Self {
        Fl(std::array::from_fn(|b| {
            let tb: Vec<Dv<T>> = t.iter().map(|f| f.0[b]).collect();
            T::from_vt_n(v.0[b], &tb)
        }))
    }
    /// f64 tangent k of every value, as an `F8` field (the `TAN_F64` lane types)
    pub fn tan64(&self, k: usize) -> Fl<F8<T::S>, B> {
        let mut r = [F8(V8::zero()); B];
        for b in 0..B {
            r[b] = F8(self.0[b].tan64(k));
        }
        Fl(r)
    }
    /// set f64 tangent k of every value from an `F8` field, the inverse of `tan64`, on the `TAN_F64` lane types
    /// (`Fu`, `Dtn`, `Fun`) with k < `Lane::NT`. Any other lane type, or a k past the last tangent, panics.
    pub fn set_tan64(&mut self, k: usize, t: &Fl<F8<T::S>, B>) {
        assert!(
            T::TAN_F64 && k < T::NT,
            "Fl::set_tan64: f64 tangent {k} of a lane type with {} f64 tangents",
            T::NT
        );
        for b in 0..B {
            self.0[b].set_tan64(k, t.0[b].0);
        }
    }
    /// the unit field e_j, one at value j and zero at the others, as constants of the lane type (zero tangents)
    pub fn unit(j: usize) -> Self {
        assert!(j < 8 * B, "Fl::unit: value {j} of a field of {} values", 8 * B);
        let mut e = [0.0; 8];
        e[j % 8] = 1.0;
        let mut r = Self::zero();
        r.0[j / 8] = T::cst(DV {
            hi: V8::from_array(e),
            lo: V8::zero(),
        });
        r
    }
    /// values v with the tangent e_j (`unit`), the seed of a Jacobian column in forward mode. It is `from_vt(v, e_j)`,
    /// so it sets the tangent of `Du` and `Qu`, the real part of `Dc`'s, order 1 of a jet, and the first f64 tangent
    /// of `Fu`, `Dtn` and `Fun`, whose other tangents `set_tan64` with `unit` seeds. A lane type without a tangent
    /// panics.
    pub fn unit_tangent(v: &Fl<Dv<T>, B>, j: usize) -> Self {
        assert!(T::TANGENT, "Fl::unit_tangent: a lane type without a tangent");
        Self::from_vt(v, &Fl::<Dv<T>, B>::unit(j))
    }
}

impl<S: Simd, const B: usize> Fl<Dc<S>, B> {
    /// the real part of the tangent (`Lane::tan`)
    pub fn tan_re(&self) -> Fl<DV<S>, B> {
        let mut r = [DV::zero(); B];
        for b in 0..B {
            r[b] = self.0[b].r;
        }
        Fl(r)
    }
    /// the imaginary part of the tangent
    pub fn tan_im(&self) -> Fl<DV<S>, B> {
        let mut r = [DV::zero(); B];
        for b in 0..B {
            r[b] = self.0[b].i;
        }
        Fl(r)
    }
    /// a field from its values and the real and imaginary parts of its tangent
    pub fn from_vri(v: &Fl<DV<S>, B>, re: &Fl<DV<S>, B>, im: &Fl<DV<S>, B>) -> Self {
        let mut r = [Dc::zero(); B];
        for b in 0..B {
            r[b] = Dc {
                v: v.0[b],
                r: re.0[b],
                i: im.0[b],
            };
        }
        Fl(r)
    }
}

impl<S: Simd, const B: usize> Fl<Qu<S>, B> {
    /// a field from quad-double values and tangents, exactly (`from_vt` takes them in double-double), for instance the
    /// values with the tangent `Fl::<QV<S>, B>::unit(j)`, a quad-double Jacobian column's seed. `coef_qd(0)` and
    /// `coef_qd(1)` read them back.
    pub fn from_vt_qd(v: &Fl<QV<S>, B>, t: &Fl<QV<S>, B>) -> Self {
        let mut r = [Qu::zero(); B];
        for b in 0..B {
            r[b] = Qu { v: v.0[b], d: t.0[b] };
        }
        Fl(r)
    }
}

impl<S: Simd, const B: usize> Fl<Ou<S>, B> {
    /// a field from octo-double values and tangents, exactly (`from_vt` takes them in double-double), for instance the
    /// values with the tangent `Fl::<OV<S>, B>::unit(j)`, an octo-double Jacobian column's seed. `coef_od(0)` and
    /// `coef_od(1)` read them back.
    pub fn from_vt_od(v: &Fl<OV<S>, B>, t: &Fl<OV<S>, B>) -> Self {
        let mut r = [Ou::zero(); B];
        for b in 0..B {
            r[b] = Ou { v: v.0[b], d: t.0[b] };
        }
        Fl(r)
    }
}

impl<S: Simd, const B: usize> Fl<DV<S>, B> {
    /// from the 8 B values f(0), ..., f(8 B - 1): lane j is f(j), as `get(j)` reads it
    pub fn from_fn(mut f: impl FnMut(usize) -> DD) -> Self {
        let (mut hi, mut lo) = (vec![0.0; 8 * B], vec![0.0; 8 * B]);
        for j in 0..8 * B {
            let x = f(j);
            (hi[j], lo[j]) = (x.hi, x.lo);
        }
        Self::load(&hi, &lo)
    }
    /// from 8 B values (hi, lo)
    pub fn load(hi: &[f64], lo: &[f64]) -> Self {
        let mut r = [DV::zero(); B];
        for b in 0..B {
            r[b] = DV::load(&hi[8 * b..8 * b + 8], &lo[8 * b..8 * b + 8]);
        }
        Fl(r)
    }
    pub fn store(&self, hi: &mut [f64], lo: &mut [f64]) {
        for b in 0..B {
            self.0[b].store(&mut hi[8 * b..8 * b + 8], &mut lo[8 * b..8 * b + 8]);
        }
    }
    pub fn get(&self, j: usize) -> DD {
        self.0[j / 8].lane(j % 8)
    }
    /// max |hi| over the values
    pub fn amax(&self) -> f64 {
        let mut m = 0.0f64;
        for b in 0..B {
            m = m.max(self.0[b].hi.abs().hmax());
        }
        m
    }
}

impl<S: Simd, const B: usize> Fl<QV<S>, B> {
    /// from 8 B quad-double values given as their four parts' arrays (part q of value j at `c[q][j]`, `QV::load` per
    /// lane vector: the parts as they are, not renormalized). Arrays shorter than 8 B panic. Named by its precision,
    /// as `load_parts_od`, so that each keeps its type inferred from where it is used.
    pub fn load_parts_qd(c: [&[f64]; 4]) -> Self {
        let mut r = [QV::zero(); B];
        for b in 0..B {
            let o = 8 * b;
            r[b] = QV::load(c.map(|p| &p[o..o + 8]));
        }
        Fl(r)
    }
    /// the 8 B values' four parts into four arrays, the inverse of `load_parts_qd`
    pub fn store_parts_qd(&self, c: [&mut [f64]; 4]) {
        for (q, part) in c.into_iter().enumerate() {
            for b in 0..B {
                self.0[b].c[q].store(&mut part[8 * b..8 * b + 8]);
            }
        }
    }
    pub fn get(&self, j: usize) -> QD {
        self.0[j / 8].lane(j % 8)
    }
}

impl<S: Simd, const B: usize> Fl<OV<S>, B> {
    /// from 8 B octo-double values given as their eight parts' arrays (part q of value j at `c[q][j]`, `OV::load` per
    /// lane vector: the parts as they are, not renormalized). Arrays shorter than 8 B panic.
    pub fn load_parts_od(c: [&[f64]; 8]) -> Self {
        let mut r = [OV::zero(); B];
        for b in 0..B {
            let o = 8 * b;
            r[b] = OV::load(c.map(|p| &p[o..o + 8]));
        }
        Fl(r)
    }
    /// the 8 B values' eight parts into eight arrays, the inverse of `load_parts_od`
    pub fn store_parts_od(&self, c: [&mut [f64]; 8]) {
        for (q, part) in c.into_iter().enumerate() {
            for b in 0..B {
                self.0[b].c[q].store(&mut part[8 * b..8 * b + 8]);
            }
        }
    }
    /// value j as a scalar octo-double
    pub fn get(&self, j: usize) -> OD {
        self.0[j / 8].lane(j % 8)
    }
}

/// Coefficient k (in the jet variable) of `cs(x, y, j)` into coefficient k of every lane of `out`, the others
/// unchanged: on jets the terms' products of order k alone (`Lane::acc_at`), in `cs`'s order, so bit for bit `cs`'s
/// coefficient k when x and y hold their coefficients 0..=k. A series in the jet variable is then formed one order at
/// a time from the lower orders kept, at k + 1 products per term instead of a jet product's (N + 1) N / 2. On every
/// other lane `out` is `cs(x, y, j)`.
#[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
#[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
pub fn cs_at<T: Lane, const B: usize>(out: &mut Fl<T, B>, x: &[Fl<T, B>], y: &[Fl<T, B>], j: usize, k: usize) {
    cs_range_at(out, x, y, j, 0, j, k)
}

/// `cs_range(x, y, j, lo, hi)`'s coefficient k into `out`, as `cs_at`
#[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
#[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
pub fn cs_range_at<T: Lane, const B: usize>(
    out: &mut Fl<T, B>,
    x: &[Fl<T, B>],
    y: &[Fl<T, B>],
    j: usize,
    lo: usize,
    hi: usize,
    k: usize,
) {
    if T::NJ == 0 {
        *out = cs_range(x, y, j, lo, hi);
        return;
    }
    for b in 0..B {
        cs_lane_at(&mut out.0[b], b, x, y, j, lo, hi, k);
    }
}

/// `cs_w(x, y, j, lo, hi, w)`'s coefficient k into `out`, as `cs_at`
#[allow(clippy::too_many_arguments)]
#[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
#[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
pub fn cs_w_at<T: Lane, const B: usize>(
    out: &mut Fl<T, B>,
    x: &[Fl<T, B>],
    y: &[Fl<T, B>],
    j: usize,
    lo: usize,
    hi: usize,
    w: impl Fn(usize) -> f64,
    k: usize,
) {
    if T::NJ == 0 {
        *out = cs_w(x, y, j, lo, hi, w);
        return;
    }
    for b in 0..B {
        cs_w_lane_at(&mut out.0[b], b, x, y, j, lo, hi, &w, k);
    }
}

/// Lane vector b of `cs_range_at`: coefficient k of `sum_{i=lo..=hi} x[i].0[b] y[j-i].0[b]` into coefficient k of out,
/// its other coefficients unchanged, bitwise `cs_range_at`'s lane vector b on a jet lane. On every other lane, out is
/// the whole sum's lane vector b, bitwise `cs_lane_into`'s. A caller can form the B lane vectors, or the lane vectors
/// of several independent sums, on separate threads.
#[allow(clippy::too_many_arguments)]
#[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
#[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
pub fn cs_lane_at<T: Lane, const B: usize>(
    out: &mut T,
    b: usize,
    x: &[Fl<T, B>],
    y: &[Fl<T, B>],
    j: usize,
    lo: usize,
    hi: usize,
    k: usize,
) {
    let mut a = T::acc0();
    for i in lo..=hi {
        T::acc_at(&mut a, &x[i].0[b], &y[j - i].0[b], k);
    }
    T::fin_at(&a, k, out);
}

/// Lane vector b of `cs_w_at`, coefficient k of `sum_{i=lo..=hi} (w(i) x[i].0[b]) y[j-i].0[b]`, as `cs_lane_at`. Each
/// term weights only the coefficients 0..=k that its products read (`Lane::mulf_upto`), so the bits are the whole
/// weighted jet's.
#[allow(clippy::too_many_arguments)]
#[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
#[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
pub fn cs_w_lane_at<T: Lane, const B: usize>(
    out: &mut T,
    b: usize,
    x: &[Fl<T, B>],
    y: &[Fl<T, B>],
    j: usize,
    lo: usize,
    hi: usize,
    w: impl Fn(usize) -> f64,
    k: usize,
) {
    let mut a = T::acc0();
    for i in lo..=hi {
        T::acc_at(&mut a, &x[i].0[b].mulf_upto(w(i), k), &y[j - i].0[b], k);
    }
    T::fin_at(&a, k, out);
}

/// Cauchy product coefficient `sum_{j=0..k} x[j] y[k-j]`
#[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
#[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
pub fn cs<T: Lane, const B: usize>(x: &[Fl<T, B>], y: &[Fl<T, B>], k: usize) -> Fl<T, B> {
    if T::VAL_F64 || T::TAN_F64 {
        return cs_il(x, y, k, 0, k, |_| 1.0, false);
    }
    let mut out = [T::zero(); B];
    for b in 0..B {
        let mut a = T::acc0();
        for j in 0..=k {
            a = T::acc(a, x[j].0[b], y[k - j].0[b]);
        }
        out[b] = T::fin(a);
    }
    Fl(out)
}

/// `sum_{j=lo..=hi} x[j] y[k-j]`
#[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
#[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
pub fn cs_range<T: Lane, const B: usize>(x: &[Fl<T, B>], y: &[Fl<T, B>], k: usize, lo: usize, hi: usize) -> Fl<T, B> {
    if T::VAL_F64 || T::TAN_F64 {
        return cs_il(x, y, k, lo, hi, |_| 1.0, false);
    }
    let mut out = [T::zero(); B];
    for b in 0..B {
        let mut a = T::acc0();
        for j in lo..=hi {
            a = T::acc(a, x[j].0[b], y[k - j].0[b]);
        }
        out[b] = T::fin(a);
    }
    Fl(out)
}

/// `sum_{j=lo..=hi} (w(j) x[j]) y[k-j]` with exact f64 weights w(j) (small integers, as in the coefficients of a
/// derivative)
#[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
#[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
pub fn cs_w<T: Lane, const B: usize>(
    x: &[Fl<T, B>],
    y: &[Fl<T, B>],
    k: usize,
    lo: usize,
    hi: usize,
    w: impl Fn(usize) -> f64,
) -> Fl<T, B> {
    if T::VAL_F64 || T::TAN_F64 {
        return cs_il(x, y, k, lo, hi, w, true);
    }
    let mut out = [T::zero(); B];
    for b in 0..B {
        let mut a = T::acc0();
        for j in lo..=hi {
            a = T::acc(a, x[j].0[b].mulf(w(j)), y[k - j].0[b]);
        }
        out[b] = T::fin(a);
    }
    Fl(out)
}

/// Coefficient k of the series g = f^(p/q), q >= 1, from g's coefficients 0..k - 1: `f[0].powr(p, q)` at k = 0, and
/// `sum_{j=1..=k} (p j - q (k - j)) f[j] g[k-j] / (q k f[0])` after, from q f g' = p f' g, its weights the exact
/// integers of `cs_w`. Every lane of `f[0]` must be positive.
pub fn cs_powr<T: Lane, const B: usize>(g: &[Fl<T, B>], f: &[Fl<T, B>], p: i32, q: u32, k: usize) -> Fl<T, B> {
    if k == 0 {
        return f[0].powr(p, q);
    }
    let (pf, qf) = (p as f64, q as f64);
    cs_w(f, g, k, 1, k, |j| pf * j as f64 - qf * (k - j) as f64) / f[0].mulf(qf * k as f64)
}

/// The weight of term i of a square's half sum of order k: 2 on a pair x[i] x[k-i], i < k - i, which stands for both
/// of its orders, and 1 on the middle term of an even k
#[inline(always)]
fn sq_w(k: usize) -> impl Fn(usize) -> f64 + Sync + Copy {
    move |i| if 2 * i == k { 1.0 } else { 2.0 }
}

/// Lane vector b of `cs_sq` on a lane without jet coefficients: the pairs x[i] x[k-i], i < k - i, in the order of i,
/// then half the middle term of an even k, finished and doubled (`Lane::mul_pwr2`). Halving and doubling are exact and
/// commute with every rounding of the products and the accumulator, so the bits are those of the pairs weighted 2 and
/// the middle term 1 when no part underflows.
#[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
#[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
fn sq_half<T: Lane, const B: usize>(x: &[Fl<T, B>], b: usize, k: usize) -> T {
    let mut a = T::acc0();
    for i in 0..k.div_ceil(2) {
        T::acc_mut(&mut a, &x[i].0[b], &x[k - i].0[b]);
    }
    if k.is_multiple_of(2) {
        let h = x[k / 2].0[b].mul_pwr2(0.5);
        T::acc_mut(&mut a, &h, &x[k / 2].0[b]);
    }
    T::fin(a).mul_pwr2(2.0)
}

/// `sq_half` of every lane vector, the accumulations interleaved as `cs_il`'s, for the f64 lanes
#[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
#[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
fn sq_il_into<T: Lane, const B: usize>(out: &mut Fl<T, B>, x: &[Fl<T, B>], k: usize) {
    let mut a = [T::acc0(); B];
    for i in 0..k.div_ceil(2) {
        let (xi, yi) = (&x[i].0, &x[k - i].0);
        for b in 0..B {
            T::acc_mut(&mut a[b], &xi[b], &yi[b]);
        }
    }
    if k.is_multiple_of(2) {
        let xm = &x[k / 2].0;
        for b in 0..B {
            let h = xm[b].mul_pwr2(0.5);
            T::acc_mut(&mut a[b], &h, &xm[b]);
        }
    }
    for b in 0..B {
        out.0[b] = T::fin(a[b]).mul_pwr2(2.0);
    }
}

/// Coefficient k of the square of the series x, `sum_{j=0..=k} x[j] x[k-j]` (`cs(x, x, k)` in value), from half its
/// terms: each pair `x[j] x[k-j]`, j < k - j, once for both of its orders, and the middle term of an even k. Its bits
/// are those of `cs_w(x, x, k, 0, k / 2, w)`, w = 2 on the pairs and 1 on the middle term, when no part underflows. A
/// jet lane forms that weighted sum (`Lane::mulf` on each pair), so that `cs_sq_at` gives its coefficients bit for
/// bit. Every other lane sums the pairs and half the middle term unweighted and doubles the sum, with no weight per
/// term.
///
/// ```
/// use multidouble::dd::DD;
/// use multidouble::field::{cs, cs_sq, Fl};
/// use multidouble::native::DV;
/// let x: Vec<Fl<DV, 1>> = (1..6).map(|j| Fl::splat(DD::from_f64(j as f64))).collect();
/// assert_eq!(cs_sq(&x, 4).get(0), cs(&x, &x, 4).get(0));
/// ```
#[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
#[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
pub fn cs_sq<T: Lane, const B: usize>(x: &[Fl<T, B>], k: usize) -> Fl<T, B> {
    let mut out = Fl::<T, B>::zero();
    cs_sq_into(&mut out, x, k);
    out
}

/// `cs_sq` into out: bitwise `cs_sq(x, k)`, in place as `cs_into`
#[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
#[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
pub fn cs_sq_into<T: Lane, const B: usize>(out: &mut Fl<T, B>, x: &[Fl<T, B>], k: usize) {
    if T::NJ > 0 {
        cs_w_into(out, x, x, k, 0, k / 2, sq_w(k));
    } else if T::VAL_F64 || T::TAN_F64 {
        sq_il_into(out, x, k);
    } else {
        for b in 0..B {
            out.0[b] = sq_half(x, b, k);
        }
    }
}

/// Lane vector b of `cs_sq_into` into out: bitwise `cs_sq`'s lane vector b on every lane type, as `cs_lane_into`
#[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
#[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
pub fn cs_sq_lane_into<T: Lane, const B: usize>(out: &mut T, b: usize, x: &[Fl<T, B>], k: usize) {
    if T::NJ > 0 {
        cs_w_lane_into(out, b, x, x, k, 0, k / 2, sq_w(k));
    } else {
        *out = sq_half(x, b, k);
    }
}

/// `cs_sq`, bitwise, with a long jet sum's lane vectors summed on separate threads of rayon's current pool, as
/// `cs_par` (`cs_splits` of its ⌊k/2⌋ + 1 terms)
#[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
#[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
pub fn cs_sq_par<T: Lane, const B: usize>(x: &[Fl<T, B>], k: usize) -> Fl<T, B> {
    if T::NJ > 0 {
        return cs_w_par(x, x, k, 0, k / 2, sq_w(k));
    }
    cs_sq(x, k)
}

/// sum_{j=lo..=hi} (w(j) x[j]) y[k-j] (weights only if weighted) with the B lane vectors' accumulations interleaved,
/// for the f64 lanes, whose single accumulation chains are latency-bound; each lane vector still sums its terms in the
/// order j = lo..=hi.
#[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
#[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
fn cs_il<T: Lane, const B: usize>(
    x: &[Fl<T, B>],
    y: &[Fl<T, B>],
    k: usize,
    lo: usize,
    hi: usize,
    w: impl Fn(usize) -> f64,
    weighted: bool,
) -> Fl<T, B> {
    let mut a = [T::acc0(); B];
    for j in lo..=hi {
        let (xj, yj) = (&x[j].0, &y[k - j].0);
        if weighted {
            let wj = w(j);
            for b in 0..B {
                a[b] = T::acc(a[b], xj[b].mulf(wj), yj[b]);
            }
        } else {
            for b in 0..B {
                a[b] = T::acc(a[b], xj[b], yj[b]);
            }
        }
    }
    Fl(a.map(T::fin))
}

/// `cs` into out: bitwise `cs(x, y, k)`, with the accumulator and the terms borrowed (`Lane::acc_mut`) and the sum
/// written in place, so a jet lane's sum makes no copy of its kilobytes per term. out is borrowed apart from x and y;
/// to write a series' own order k, split the vector (`split_at_mut`).
///
/// ```
/// use multidouble::dd::DD;
/// use multidouble::field::{cs, cs_into, Fl};
/// use multidouble::native::QJet;
/// let x: Vec<Fl<QJet<3>, 1>> = (1..4).map(|j| Fl::splat(DD::from_f64(j as f64))).collect();
/// let mut out = Fl::zero();
/// cs_into(&mut out, &x, &x, 2);
/// assert_eq!(out.coef_qd(0).get(0), cs(&x, &x, 2).coef_qd(0).get(0));
/// ```
#[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
#[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
pub fn cs_into<T: Lane, const B: usize>(out: &mut Fl<T, B>, x: &[Fl<T, B>], y: &[Fl<T, B>], k: usize) {
    cs_range_into(out, x, y, k, 0, k);
}

/// `cs_range` into out: bitwise `cs_range(x, y, k, lo, hi)`, in place as `cs_into`
#[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
#[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
pub fn cs_range_into<T: Lane, const B: usize>(
    out: &mut Fl<T, B>,
    x: &[Fl<T, B>],
    y: &[Fl<T, B>],
    k: usize,
    lo: usize,
    hi: usize,
) {
    if T::VAL_F64 || T::TAN_F64 {
        cs_il_into(out, x, y, k, lo, hi, |_| 1.0, false);
    } else {
        for b in 0..B {
            cs_lane_into(&mut out.0[b], b, x, y, k, lo, hi);
        }
    }
}

/// `cs_w` into out: bitwise `cs_w(x, y, k, lo, hi, w)`, in place as `cs_into`
#[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
#[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
pub fn cs_w_into<T: Lane, const B: usize>(
    out: &mut Fl<T, B>,
    x: &[Fl<T, B>],
    y: &[Fl<T, B>],
    k: usize,
    lo: usize,
    hi: usize,
    w: impl Fn(usize) -> f64,
) {
    if T::VAL_F64 || T::TAN_F64 {
        cs_il_into(out, x, y, k, lo, hi, w, true);
    } else {
        for b in 0..B {
            cs_w_lane_into(&mut out.0[b], b, x, y, k, lo, hi, &w);
        }
    }
}

/// Lane vector b of `cs_range_into`, `sum_{j=lo..=hi} x[j].0[b] y[k-j].0[b]` into out: bitwise `cs_range`'s lane
/// vector b on every lane type, the f64 lanes included (their interleaved sums take each vector's terms in the order
/// j = lo..=hi too), so a caller can sum the B lane vectors on separate threads.
#[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
#[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
pub fn cs_lane_into<T: Lane, const B: usize>(
    out: &mut T,
    b: usize,
    x: &[Fl<T, B>],
    y: &[Fl<T, B>],
    k: usize,
    lo: usize,
    hi: usize,
) {
    let mut a = T::acc0();
    for j in lo..=hi {
        T::acc_mut(&mut a, &x[j].0[b], &y[k - j].0[b]);
    }
    *out = T::fin(a);
}

/// Lane vector b of `cs_w_into`, `sum_{j=lo..=hi} (w(j) x[j].0[b]) y[k-j].0[b]` into out: bitwise `cs_w`'s lane
/// vector b on every lane type, as `cs_lane_into`
#[allow(clippy::too_many_arguments)]
#[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
#[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
pub fn cs_w_lane_into<T: Lane, const B: usize>(
    out: &mut T,
    b: usize,
    x: &[Fl<T, B>],
    y: &[Fl<T, B>],
    k: usize,
    lo: usize,
    hi: usize,
    w: impl Fn(usize) -> f64,
) {
    let mut a = T::acc0();
    for j in lo..=hi {
        let xw = x[j].0[b].mulf(w(j));
        T::acc_mut(&mut a, &xw, &y[k - j].0[b]);
    }
    *out = T::fin(a);
}

/// Work, terms times jet coefficients, from which `cs_par`, `cs_range_par` and `cs_w_par` sum the B lane vectors on
/// separate threads.
pub const CS_PAR_MIN: usize = 48;

/// Whether `cs_par`, `cs_range_par` and `cs_w_par` split a sum of `terms` products of T over its lane vectors. Only
/// jet lanes split, each product a truncated convolution of `Lane::NJ` coefficients, once terms × NJ reaches
/// `CS_PAR_MIN`. Other lanes' sums are too short to pay for a thread.
#[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
#[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
pub fn cs_splits<T: Lane>(terms: usize) -> bool {
    T::NJ > 0 && terms * T::NJ >= CS_PAR_MIN
}

/// `sum_{j=lo..=hi} (w(j) x[j]) y[k-j]`, weighted only if w is given, with each lane vector summed by its own rayon
/// task. Each task enters the backend's target features again (`Simd::vectorize`).
fn cs_split<T: Lane, const B: usize>(
    x: &[Fl<T, B>],
    y: &[Fl<T, B>],
    k: usize,
    lo: usize,
    hi: usize,
    w: Option<&(dyn Fn(usize) -> f64 + Sync)>,
) -> Fl<T, B> {
    let mut out = Fl::<T, B>::zero();
    out.0.par_iter_mut().enumerate().for_each(|(b, o)| {
        T::S::vectorize(
            #[inline(always)]
            || match w {
                Some(w) => cs_w_lane_into(o, b, x, y, k, lo, hi, w),
                None => cs_lane_into(o, b, x, y, k, lo, hi),
            },
        )
    });
    out
}

/// `cs`, bitwise, with a jet's lane vectors summed on separate threads of rayon's current pool when the sum is long
/// enough (`cs_splits`). Every other sum is `cs_into`'s. A counting lane (`Counted`) makes the counts of a split sum
/// on the threads that form it.
///
/// ```
/// use multidouble::dd::DD;
/// use multidouble::field::{cs, cs_par, cs_splits, Fl};
/// use multidouble::native::QJet;
/// let x: Vec<Fl<QJet<24>, 2>> = (1..4).map(|j| Fl::splat(DD::from_f64(j as f64))).collect();
/// assert!(cs_splits::<QJet<24>>(3));
/// assert_eq!(cs_par(&x, &x, 2).coef_qd(0).get(0), cs(&x, &x, 2).coef_qd(0).get(0));
/// ```
#[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
#[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
pub fn cs_par<T: Lane, const B: usize>(x: &[Fl<T, B>], y: &[Fl<T, B>], k: usize) -> Fl<T, B> {
    cs_range_par(x, y, k, 0, k)
}

/// `cs_range`, bitwise, split as `cs_par`
#[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
#[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
pub fn cs_range_par<T: Lane, const B: usize>(
    x: &[Fl<T, B>],
    y: &[Fl<T, B>],
    k: usize,
    lo: usize,
    hi: usize,
) -> Fl<T, B> {
    if hi >= lo && cs_splits::<T>(hi - lo + 1) {
        return cs_split(x, y, k, lo, hi, None);
    }
    let mut out = Fl::<T, B>::zero();
    cs_range_into(&mut out, x, y, k, lo, hi);
    out
}

/// `cs_w`, bitwise, split as `cs_par`, for a w that gives an index the same weight on every call and thread. A split
/// sum calls w from several threads and in another order than `cs_w`.
#[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
#[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
pub fn cs_w_par<T: Lane, const B: usize>(
    x: &[Fl<T, B>],
    y: &[Fl<T, B>],
    k: usize,
    lo: usize,
    hi: usize,
    w: impl Fn(usize) -> f64 + Sync,
) -> Fl<T, B> {
    if hi >= lo && cs_splits::<T>(hi - lo + 1) {
        return cs_split(x, y, k, lo, hi, Some(&w));
    }
    let mut out = Fl::<T, B>::zero();
    cs_w_into(&mut out, x, y, k, lo, hi, w);
    out
}

/// Work per lane vector, in products of jet coefficients weighted by `cs_at_cost`, from which `cs_at_par`,
/// `cs_range_at_par` and `cs_w_at_par` form the B lane vectors on separate threads: 48 octo-double products. At 48 the
/// split of an `OJet<28>` sum gained 1.2–2.4× on four threads of a loaded Apple M5, and at 24 nothing.
pub const CS_AT_PAR_MIN: usize = 48 * 64;

/// The weight of one product of T's jet coefficients in `CS_AT_PAR_MIN`, about its time against a double-double one:
/// 64 in octo-double, 8 in quad-double, 1 in double-double (about 1 µs, 140 ns and 15 ns on a loaded Apple M5)
#[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
#[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
pub fn cs_at_cost<T: Lane>() -> usize {
    if T::VAL_OD {
        64
    } else if T::VAL_QD {
        8
    } else {
        1
    }
}

/// Whether `cs_at_par`, `cs_range_at_par` and `cs_w_at_par` split coefficient k of a sum of `terms` products of T over
/// its lane vectors: jet lanes only, once the k + 1 products of each term, terms × (k + 1) × `cs_at_cost`, reach
/// `CS_AT_PAR_MIN`
#[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
#[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
pub fn cs_at_splits<T: Lane>(terms: usize, k: usize) -> bool {
    T::NJ > 0 && terms * (k + 1) * cs_at_cost::<T>() >= CS_AT_PAR_MIN
}

/// Coefficient k of `sum_{i=lo..=hi} (w(i) x[i]) y[j-i]` into out, weighted only if w is given, with each lane vector
/// formed by its own rayon task, which enters the backend's target features again (`Simd::vectorize`)
#[allow(clippy::too_many_arguments)]
fn cs_split_at<T: Lane, const B: usize>(
    out: &mut Fl<T, B>,
    x: &[Fl<T, B>],
    y: &[Fl<T, B>],
    j: usize,
    lo: usize,
    hi: usize,
    w: Option<&(dyn Fn(usize) -> f64 + Sync)>,
    k: usize,
) {
    // read on the calling thread: a mutation is selected per thread, and the tasks run on rayon's workers
    let moved = mutate::on(mutate::CS_AT_SPLIT);
    out.0.par_iter_mut().enumerate().for_each(|(b, o)| {
        T::S::vectorize(
            #[inline(always)]
            || {
                match w {
                    Some(w) => cs_w_lane_at(o, b, x, y, j, lo, hi, w, k),
                    None => cs_lane_at(o, b, x, y, j, lo, hi, k),
                }
                if moved && b + 1 == B {
                    let mut l = o.coef_od(k).lanes();
                    l[0].x[0] = f64::from_bits(l[0].x[0].to_bits() + 1);
                    o.set_coef_od(k, OV::from_lanes(&l));
                }
            },
        )
    });
}

/// `cs_at`, bitwise, with a jet's lane vectors formed on separate threads of rayon's current pool when the sum is long
/// enough (`cs_at_splits`); every other sum is `cs_at`'s. Each lane vector's terms are summed in `cs_at`'s order by
/// one task, so the split changes no bit, whatever the pool's size.
/// Per-thread state stays on the caller: a counting lane (`Counted`) makes the counts of a split sum on the threads
/// that form it, and a mutation selected on the caller (`od`, `qd` and `dual::mutate`, but `CS_AT_SPLIT`) does not
/// reach a split sum's tasks. The bits are the serial sum's when the caller and rayon's workers share the
/// floating-point environment: a flush-to-zero set on the caller alone changes the serial sum and not the split one.
///
/// ```
/// use multidouble::dd::DD;
/// use multidouble::dual::Lane;
/// use multidouble::field::{cs_at, cs_at_par, cs_at_splits, Fl};
/// use multidouble::native::OJet;
/// // the series variable j + h at every point, so that coefficient 1 of the sum is not zero
/// let x: Vec<Fl<OJet<4>, 2>> = (1..30).map(|j| Fl([OJet::var(DD::from_f64(j as f64)); 2])).collect();
/// assert!(cs_at_splits::<OJet<4>>(29, 1));
/// let (mut a, mut b) = (Fl::zero(), Fl::zero());
/// cs_at(&mut a, &x, &x, 28, 1);
/// cs_at_par(&mut b, &x, &x, 28, 1);
/// assert_eq!(a.coef_od(1).get(9), b.coef_od(1).get(9));
/// ```
#[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
#[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
pub fn cs_at_par<T: Lane, const B: usize>(out: &mut Fl<T, B>, x: &[Fl<T, B>], y: &[Fl<T, B>], j: usize, k: usize) {
    cs_range_at_par(out, x, y, j, 0, j, k)
}

/// `cs_range_at`, bitwise, split as `cs_at_par`
#[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
#[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
pub fn cs_range_at_par<T: Lane, const B: usize>(
    out: &mut Fl<T, B>,
    x: &[Fl<T, B>],
    y: &[Fl<T, B>],
    j: usize,
    lo: usize,
    hi: usize,
    k: usize,
) {
    if hi >= lo && cs_at_splits::<T>(hi - lo + 1, k) {
        cs_split_at(out, x, y, j, lo, hi, None, k);
    } else {
        cs_range_at(out, x, y, j, lo, hi, k);
    }
}

/// `cs_w_at`, bitwise, split as `cs_at_par`, for a w that gives an index the same weight on every call and thread. A
/// split sum calls w from several threads.
#[allow(clippy::too_many_arguments)]
#[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
#[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
pub fn cs_w_at_par<T: Lane, const B: usize>(
    out: &mut Fl<T, B>,
    x: &[Fl<T, B>],
    y: &[Fl<T, B>],
    j: usize,
    lo: usize,
    hi: usize,
    w: impl Fn(usize) -> f64 + Sync,
    k: usize,
) {
    if hi >= lo && cs_at_splits::<T>(hi - lo + 1, k) {
        cs_split_at(out, x, y, j, lo, hi, Some(&w), k);
    } else {
        cs_w_at(out, x, y, j, lo, hi, w, k);
    }
}

/// Coefficient k (in the jet variable) of `cs_sq(x, j)` into coefficient k of every lane of out, the others unchanged,
/// as `cs_at`: bit for bit `cs_sq`'s coefficient k when x holds its coefficients 0..=k, its pairs weighted on the
/// coefficients 0..=k alone (`cs_w_at`). On every other lane out is `cs_sq(x, j)`.
#[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
#[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
pub fn cs_sq_at<T: Lane, const B: usize>(out: &mut Fl<T, B>, x: &[Fl<T, B>], j: usize, k: usize) {
    if T::NJ == 0 {
        cs_sq_into(out, x, j);
    } else {
        cs_w_at(out, x, x, j, 0, j / 2, sq_w(j), k);
    }
}

/// Lane vector b of `cs_sq_at`, as `cs_lane_at`: bitwise `cs_sq_at`'s lane vector b on a jet lane, and on every other
/// lane `cs_sq`'s
#[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
#[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
pub fn cs_sq_lane_at<T: Lane, const B: usize>(out: &mut T, b: usize, x: &[Fl<T, B>], j: usize, k: usize) {
    if T::NJ == 0 {
        *out = sq_half(x, b, j);
    } else {
        cs_w_lane_at(out, b, x, x, j, 0, j / 2, sq_w(j), k);
    }
}

/// `cs_sq_at`, bitwise, split as `cs_at_par` (`cs_at_splits` of its ⌊j/2⌋ + 1 terms)
#[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
#[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
pub fn cs_sq_at_par<T: Lane, const B: usize>(out: &mut Fl<T, B>, x: &[Fl<T, B>], j: usize, k: usize) {
    if T::NJ == 0 {
        cs_sq_into(out, x, j);
    } else {
        cs_w_at_par(out, x, x, j, 0, j / 2, sq_w(j), k);
    }
}

/// One order-k Cauchy sum of `sums_at_par`: coefficient k of `sum_{i=lo..=hi} (w(i) x[i]) y[j-i]` into out, weighted
/// only if w is given, the sum of `cs_range_at` or `cs_w_at`
pub struct SumAt<'a, T: Lane, const B: usize> {
    out: &'a mut Fl<T, B>,
    x: &'a [Fl<T, B>],
    y: &'a [Fl<T, B>],
    j: usize,
    lo: usize,
    hi: usize,
    w: Option<&'a (dyn Fn(usize) -> f64 + Sync)>,
    // the square of x from half its terms (`cs_sq_at`), lo..=hi its pairs and middle term
    sq: bool,
}

impl<'a, T: Lane, const B: usize> SumAt<'a, T, B> {
    /// `sum_{i=0..=j} x[i] y[j-i]`, the sum of `cs_at`
    pub fn new(out: &'a mut Fl<T, B>, x: &'a [Fl<T, B>], y: &'a [Fl<T, B>], j: usize) -> Self {
        SumAt {
            out,
            x,
            y,
            j,
            lo: 0,
            hi: j,
            w: None,
            sq: false,
        }
    }
    /// `sum_{i=0..=j} x[i] x[j-i]` from half its terms, the sum of `cs_sq_at`; `range` and `weighted` do not apply to
    /// it
    pub fn sq(out: &'a mut Fl<T, B>, x: &'a [Fl<T, B>], j: usize) -> Self {
        SumAt {
            out,
            x,
            y: x,
            j,
            lo: 0,
            hi: j / 2,
            w: None,
            sq: true,
        }
    }
    /// the terms lo..=hi alone, the sum of `cs_range_at`
    pub fn range(self, lo: usize, hi: usize) -> Self {
        debug_assert!(!self.sq, "a square's sum takes no range");
        SumAt { lo, hi, ..self }
    }
    /// each term i weighted by w(i), the sum of `cs_w_at`, for a w that gives an index the same exact f64 on every call
    /// and thread
    pub fn weighted(self, w: &'a (dyn Fn(usize) -> f64 + Sync)) -> Self {
        debug_assert!(!self.sq, "a square's sum takes no weights");
        SumAt { w: Some(w), ..self }
    }
    /// its number of terms
    pub fn terms(&self) -> usize {
        (self.hi + 1).saturating_sub(self.lo)
    }
}

/// Coefficient k of several independent order-k sums (no sum reads another's output), each bitwise its own
/// `cs_range_at`, `cs_w_at` or `cs_sq_at`, for a recurrence that forms several products' order k at once. When their
/// terms together are long enough (`cs_at_splits` of their sum), every lane vector of every sum is one task of rayon's
/// current pool, which enters the backend's target features again (`Simd::vectorize`) and sums its terms in their
/// order, so neither the split nor the pool's size changes a bit; otherwise the sums are formed one after another. Sums
/// too short to split one by one (`cs_range_at_par`) then share the pool. Per-thread state stays on the caller, as for
/// `cs_at_par`; `dual::mutate::CS_AT_SPLIT` moves the last lane vector of each split sum by an ulp.
///
/// ```
/// use multidouble::dd::DD;
/// use multidouble::dual::Lane;
/// use multidouble::field::{cs_at, cs_range_at, sums_at_par, Fl, SumAt};
/// use multidouble::native::OJet;
/// // the series variable j + h at every point, so that coefficient 1 of the sums is not zero
/// let x: Vec<Fl<OJet<4>, 2>> = (1..30).map(|j| Fl([OJet::var(DD::from_f64(j as f64)); 2])).collect();
/// let (mut a, mut b, mut c, mut d) = (Fl::zero(), Fl::zero(), Fl::zero(), Fl::zero());
/// cs_at(&mut a, &x, &x, 28, 1);
/// cs_range_at(&mut b, &x, &x, 20, 3, 17, 1);
/// sums_at_par(vec![SumAt::new(&mut c, &x, &x, 28), SumAt::new(&mut d, &x, &x, 20).range(3, 17)], 1);
/// assert_eq!(a.coef_od(1).get(9), c.coef_od(1).get(9));
/// assert_eq!(b.coef_od(1).get(9), d.coef_od(1).get(9));
/// ```
pub fn sums_at_par<T: Lane, const B: usize>(sums: Vec<SumAt<'_, T, B>>, k: usize) {
    if !cs_at_splits::<T>(sums.iter().map(SumAt::terms).sum(), k) {
        for SumAt {
            out,
            x,
            y,
            j,
            lo,
            hi,
            w,
            sq,
        } in sums
        {
            match w {
                _ if sq => cs_sq_at(out, x, j, k),
                Some(w) => cs_w_at(out, x, y, j, lo, hi, w, k),
                None => cs_range_at(out, x, y, j, lo, hi, k),
            }
        }
        return;
    }
    // read on the calling thread: a mutation is selected per thread, and the tasks run on rayon's workers
    let moved = mutate::on(mutate::CS_AT_SPLIT);
    let tasks: Vec<_> = sums
        .into_iter()
        .flat_map(
            |SumAt {
                 out,
                 x,
                 y,
                 j,
                 lo,
                 hi,
                 w,
                 sq,
             }| {
                out.0
                    .iter_mut()
                    .enumerate()
                    .map(move |(b, o)| (o, b, x, y, j, lo, hi, w, sq))
            },
        )
        .collect();
    tasks.into_par_iter().for_each(|(o, b, x, y, j, lo, hi, w, sq)| {
        T::S::vectorize(
            #[inline(always)]
            || {
                match w {
                    _ if sq => cs_sq_lane_at(o, b, x, j, k),
                    Some(w) => cs_w_lane_at(o, b, x, y, j, lo, hi, w, k),
                    None => cs_lane_at(o, b, x, y, j, lo, hi, k),
                }
                if moved && b + 1 == B {
                    let mut l = o.coef_od(k).lanes();
                    l[0].x[0] = f64::from_bits(l[0].x[0].to_bits() + 1);
                    o.set_coef_od(k, OV::from_lanes(&l));
                }
            },
        )
    });
}

/// `cs_il` into out, with the accumulators and the terms borrowed (`Lane::acc_mut`): bitwise `cs_il`
#[allow(clippy::too_many_arguments)]
#[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
#[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
fn cs_il_into<T: Lane, const B: usize>(
    out: &mut Fl<T, B>,
    x: &[Fl<T, B>],
    y: &[Fl<T, B>],
    k: usize,
    lo: usize,
    hi: usize,
    w: impl Fn(usize) -> f64,
    weighted: bool,
) {
    let mut a = [T::acc0(); B];
    for j in lo..=hi {
        let (xj, yj) = (&x[j].0, &y[k - j].0);
        if weighted {
            let wj = w(j);
            for b in 0..B {
                let xw = xj[b].mulf(wj);
                T::acc_mut(&mut a[b], &xw, &yj[b]);
            }
        } else {
            for b in 0..B {
                T::acc_mut(&mut a[b], &xj[b], &yj[b]);
            }
        }
    }
    for b in 0..B {
        out.0[b] = T::fin(a[b]);
    }
}

/// Horner evaluation `sum_k s[k] h^k`
#[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
#[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
pub fn horner<T: Lane, const B: usize>(s: &[Fl<T, B>], h: DD) -> Fl<T, B> {
    let mut out = Fl::<T, B>::zero();
    let scale = DV::splat(h);
    for f in s.iter().rev() {
        for (a, x) in out.0.iter_mut().zip(&f.0) {
            *a = a.mulc(scale) + *x;
        }
    }
    out
}

/// Evaluate coefficient j of a jet series by Horner's rule, leaving the other coefficients of out unchanged.
/// Read each coefficient in its own precision as it enters the sum.
pub fn horner_at<T: Lane, const B: usize>(out: &mut Fl<T, B>, s: &[Fl<T, B>], h: DD, j: usize) {
    assert!(j < T::NJ, "horner_at: coefficient outside the jet");
    // Small double-double fields fit in registers and can advance both lanes together.
    if B <= 2 && !T::VAL_QD && !T::VAL_OD {
        let r = s.iter().rev().fold(Fl::zero(), |acc, f| acc.muls(h) + f.coef(j));
        out.set_coef(j, &r);
        return;
    }
    // Keep one lane vector live across orders for larger fields and wider precisions.
    for (b, lane) in out.0.iter_mut().enumerate() {
        let terms = s.iter().rev();
        if T::VAL_OD {
            let r = terms.fold(OV::zero(), |acc, f| acc.muls(h) + f.0[b].coef_od(j));
            lane.set_coef_od(j, r);
        } else if T::VAL_QD {
            let r = terms.fold(QV::zero(), |acc, f| acc.muls(h) + f.0[b].coef_qd(j));
            lane.set_coef_qd(j, r);
        } else {
            let r = terms.fold(DV::zero(), |acc, f| acc.muls(h) + f.0[b].coef(j));
            lane.set_coef(j, r);
        }
    }
}

impl<T: Tangents, const B: usize> Fl<T, B> {
    /// the field with values v and tangents t (`Tangents::from_tangents`, lane by lane, exactly)
    pub fn from_tangents(v: &Fl<T::V, B>, t: &[Fl<T::V, B>]) -> Self {
        Fl(std::array::from_fn(|b| {
            let tb: Vec<T::V> = t.iter().map(|f| f.0[b]).collect();
            T::from_tangents(v.0[b], &tb)
        }))
    }
    /// every lane's value (`Tangents::value`)
    pub fn value(&self) -> Fl<T::V, B> {
        Fl(std::array::from_fn(|b| self.0[b].value()))
    }
    /// every lane's tangent k (`Tangents::tangent`)
    pub fn tangent(&self, k: usize) -> Fl<T::V, B> {
        Fl(std::array::from_fn(|b| self.0[b].tangent(k)))
    }
}

/// A constant (8 B) x (8 B) double-double matrix stored by columns (column j as a field over the rows), with a copy
/// of the columns' hi parts for the f64 lanes, and the residues its quad- and octo-double products take
/// (`MatLane`), formed from the columns on first use and kept: change the columns only by forming a new matrix.
#[derive(Clone)]
pub struct DMat<S: Simd, const B: usize> {
    /// column j as a field over the rows; not to be changed once formed, as the products by residues cache D's data
    pub cols: Vec<Fl<DV<S>, B>>,
    /// `cols64[j][b] = cols[j].0[b].hi`
    pub cols64: Vec<[V8<S>; B]>,
    /// the data of the 8-row blocks for the products by residues (`Wide::FMT`: quad-double, octo-double)
    wide: [OnceLock<WideData>; 2],
    /// `cols64` as one slice, column j at j 8 B, for SME's outer products (`DMat::apply_f64_sme`)
    flat64: OnceLock<Vec<f64>>,
    /// with `use_diagonals`: the hi parts by diagonal, `diag64[8 B - 1 + i - j] = D[i][j]`, for the f64 dual lanes'
    /// products by sliding windows (`Fun::dmat_apply`)
    diag64: Option<Vec<f64>>,
    /// D's two half-order blocks, where the f64 lanes take their products from them (`DMat::use_halves`)
    halves: Option<Halves<S, B>>,
    /// D's eigenvalues and the FFT tables, where the f64 lanes take their products by FFTs (`DMat::use_fft`)
    fft: Option<fft::Fft<S, B>>,
}

/// The largest defect `max |D[8 B - 1 - i][8 B - 1 - j] - s D[i][j]|` that `DMat::use_halves` takes, relative to D's
/// largest entry: 2^-80, so that taking D's top rows for its bottom ones moves a product by at most 2^-27 of the
/// rounding of its largest term
const HALVES_DEFECT_MAX: f64 = 1.0 / (1u128 << 80) as f64;

/// The largest defect `max |D[i][j] - t(i - j)|` (t(k - M) = s t(k)) that `DMat::use_fft` takes, relative to D's
/// largest entry: 2^-80, far below the FFT's own rounding
const FFT_DEFECT_MAX: f64 = 1.0 / (1u128 << 80) as f64;

/// D's two half-order blocks where D J = s J D (`DMat::use_halves`), J the reversal of the rows' order: with
/// P = D's rows and columns i, j < 4 B and `Q[i][j] = D[i][8 B - 1 - j]`, `sum` holds (P + Q) / 2 and `dif` (P - Q) / 2,
/// each rounded once to f64 from the double-double entries, by columns as `DMat::cols64`, in blocks b < ceil(B / 2)
/// and columns j < 8 ceil(B / 2) (rows and columns from 4 B on zero)
#[derive(Clone)]
struct Halves<S: Simd, const B: usize> {
    s: f64,
    sum: Vec<[V8<S>; B]>,
    dif: Vec<[V8<S>; B]>,
    /// `sum` and `dif` as slices, column j at 64 ceil(B / 2) j, for SME's outer products
    flat: OnceLock<[Vec<f64>; 2]>,
}

impl<S: Simd, const B: usize> Halves<S, B> {
    /// the 8-row blocks of a half
    const BH: usize = B.div_ceil(2);
}

/// The fewest 8-row blocks whose f64 lanes take D's products by SME's outer products (on an Apple M5, on 1 to 8
/// threads, they took 0.8 to 1.2 times NEON's time at order 128, 0.63 to 1.03 times at 160 and 0.3 to 0.98 times at
/// 192 to 384)
const SME_DMAT_MIN_B: usize = 20;

/// The most threads in SME's products at once (`DMat::apply_f64_sme`): one, the others taking the lanes' fused
/// multiply-adds, which give the same bits. A core cluster shares one SME unit: on an Apple M5, 8 threads in it at
/// once took longer per product than NEON.
static SME_DMAT_USERS_MAX: AtomicUsize = AtomicUsize::new(1);

/// the threads in SME's products now
static SME_DMAT_USERS: AtomicUsize = AtomicUsize::new(0);

/// a place among `SME_DMAT_USERS`, given back on drop
struct SmeSeat;

impl SmeSeat {
    fn take() -> Option<Self> {
        let n = SME_DMAT_USERS.fetch_add(1, Ordering::Relaxed);
        if n < SME_DMAT_USERS_MAX.load(Ordering::Relaxed) {
            Some(SmeSeat)
        } else {
            SME_DMAT_USERS.fetch_sub(1, Ordering::Relaxed);
            None
        }
    }
}

impl Drop for SmeSeat {
    fn drop(&mut self) {
        SME_DMAT_USERS.fetch_sub(1, Ordering::Relaxed);
    }
}

#[cfg(test)]
std::thread_local!(
    /// the products this thread formed by SME's outer products, for the tests to see which path ran
    static SME_DMAT_PRODUCTS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) }
);

/// D's data for the products by residues in one format, per 8-row block: its residues in f32 (exact, below 2^24 in
/// magnitude) and the rest of `crate::ozaki::Fmt::residues_l`'s data
#[derive(Clone)]
struct WideData {
    r: Vec<f32>,
    t: Vec<f64>,
}

/// Deliberate breakage of `DMat::apply_control` on the quad- and octo-double lanes, for the controls of its tests.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DMatControl {
    None,
    /// the products by residues at every order 8 B <= 512, whatever their speed against the ordered sums
    Residues,
    /// the products by residues with the CRT's last residue zeroed
    DropModulus,
    /// the products by residues kept on the entries flagged for the ordered sums
    NoFallback,
}

impl<S: Simd, const B: usize> DMat<S, B> {
    /// from row-major (8 B, 8 B) hi / lo arrays
    pub fn from_rows(hi: &[f64], lo: &[f64]) -> Self {
        let m = 8 * B;
        let mut cols = Vec::with_capacity(m);
        for j in 0..m {
            let ch: Vec<f64> = (0..m).map(|i| hi[i * m + j]).collect();
            let cl: Vec<f64> = (0..m).map(|i| lo[i * m + j]).collect();
            cols.push(Fl::<DV<S>, B>::load(&ch, &cl));
        }
        let cols64 = cols.iter().map(|c| c.0.map(|v| v.hi)).collect();
        DMat {
            cols,
            cols64,
            wide: Default::default(),
            flat64: OnceLock::new(),
            diag64: None,
            halves: None,
            fft: None,
        }
    }

    /// Form the f64 dual lanes' products (`Fun`) by sliding windows over D's diagonals when its hi parts are
    /// Toeplitz, each `D[i][j]` depending on `i - j` alone, bit for bit; true when they are, and D is unchanged
    /// otherwise. The windows take the columns in the order of the lanes' fused multiply-adds, so the bits are
    /// theirs and SME's. On an Apple M5 at one thread they were slower than the dense products at every B from 6
    /// to 48 (`examples/dmat_diagonals.rs`).
    pub fn use_diagonals(&mut self) -> bool {
        let m = 8 * B;
        let at = |i: usize, j: usize| self.cols64[j][i / 8].to_array()[i % 8];
        let mut diag: Vec<f64> = (1..m).rev().map(|j| at(0, j)).collect();
        diag.extend((0..m).map(|i| at(i, 0)));
        let toeplitz = (0..m).all(|i| (0..m).all(|j| at(i, j).to_bits() == diag[m - 1 + i - j].to_bits()));
        if toeplitz && m > 0 {
            self.diag64 = Some(diag);
        }
        self.diag64.is_some()
    }

    /// true when the f64 dual lanes' products go by D's diagonals (`use_diagonals`)
    pub fn uses_diagonals(&self) -> bool {
        self.diag64.is_some()
    }

    /// Take the f64 lanes' products (`F8`, `Fu`, `Fun`) from D's two half-order blocks where D J = s J D, J the
    /// reversal of the 8 B rows' order and s = 1 or -1: D centrosymmetric or skew-centrosymmetric, as a symmetric or
    /// antisymmetric Toeplitz D is. With r = J x, e = x + r and o = x - r on the top 4 B rows, D x's top half is
    /// u + w and its bottom half, reversed, s (u - w), where u = (P + Q) e / 2 and w = (P - Q) o / 2 (`Halves`;
    /// Cantoni and Butler, Linear Algebra Appl. 13 (1976) 275, doi:10.1016/0024-3795(76)90101-4). The two products
    /// of order 4 B take half the dense product's multiply-adds where B is even, (B + 1) / (2 B) of them where B is
    /// odd. The roundings differ from the dense product's: row i < 4 B is within (4 B + 4) 2^-53 S_i of D x,
    /// S_i = sum over j < 4 B of `(|D[i][j]| + |D[i][8 B - 1 - j]|) (|x_j| + |r_j|)`, and its mirror within that
    /// plus `delta sum_j |x_j|`, since the bottom rows are taken as the mirrors of the top ones and differ from them
    /// by up to the defect delta below. These bounds assume that no product underflows. The halves multiply by
    /// halved sums, so their products can underflow where the dense product's terms, below 2 f64::MIN_POSITIVE, do
    /// not (D = I with x = 2^-1074 e_0 gives zero). e and o add two entries of x, and their products by the half-sums
    /// reach twice the dense product's terms, so they overflow where an entry of x or `max |D| max |x|` is above
    /// f64::MAX / 2 in magnitude, though the dense product may not. Returns s, or the smallest defect relative to
    /// D's largest entry, `delta / max |D|` with `delta = max |D[8 B - 1 - i][8 B - 1 - j] - s D[i][j]|`, and the
    /// products unchanged, where neither sign holds to `HALVES_DEFECT_MAX`, or where an entry is not finite or above
    /// f64::MAX / 2 in magnitude or a sum `D[i][j] +- D[i][8 B - 1 - j]` is not zero and below 2 f64::MIN_POSITIVE,
    /// whose half would drop a bit (an infinite defect).
    pub fn use_halves(&mut self) -> Result<f64, f64> {
        let (m, h, bh) = (8 * B, 4 * B, Halves::<S, B>::BH);
        let d = |i: usize, j: usize| self.cols[j].get(i);
        // an infinite entry would make the bound infinite, and a NaN one drop out of the maxima
        if !(0..m * m).all(|k| {
            let t = d(k % m, k / m);
            t.hi.is_finite() && t.lo.is_finite()
        }) {
            return Err(f64::INFINITY);
        }
        let big = (0..m * m).fold(0.0f64, |a, k| a.max(d(k % m, k / m).hi.abs()));
        // the defect's differences and the blocks' sums add two entries, and their overflow would drop out as well
        if big > f64::MAX / 2.0 {
            return Err(f64::INFINITY);
        }
        let defect = |s: f64| {
            (0..m * m).fold(0.0f64, |a, k| {
                let (i, j) = (k % m, k / m);
                let t = d(i, j);
                let t = if s < 0.0 { -t } else { t };
                a.max((d(m - 1 - i, m - 1 - j) - t).hi.abs())
            })
        };
        let (s, def) = [-1.0, 1.0]
            .map(|s| (s, defect(s)))
            .into_iter()
            .min_by(|a, b| a.1.total_cmp(&b.1))
            .expect("two signs");
        if def > HALVES_DEFECT_MAX * big {
            return Err(def / big);
        }
        let mut sum = vec![[V8::zero(); B]; 8 * bh];
        let mut dif = vec![[V8::zero(); B]; 8 * bh];
        for j in 0..h {
            let (mut cs, mut cd) = ([[0.0f64; 8]; B], [[0.0f64; 8]; B]);
            for i in 0..h {
                let (p, q) = (d(i, j), d(i, m - 1 - j));
                let (a, b) = ((p + q).hi, (p - q).hi);
                // halving a sum below 2 f64::MIN_POSITIVE could drop its last bit
                if [a, b].iter().any(|&v| v != 0.0 && v.abs() < 2.0 * f64::MIN_POSITIVE) {
                    return Err(f64::INFINITY);
                }
                cs[i / 8][i % 8] = 0.5 * a;
                cd[i / 8][i % 8] = 0.5 * b;
            }
            sum[j] = cs.map(V8::from_array);
            dif[j] = cd.map(V8::from_array);
        }
        self.halves = Some(Halves {
            s,
            sum,
            dif,
            flat: OnceLock::new(),
        });
        Ok(s)
    }

    /// whether the f64 lanes take their products from D's halves (`DMat::use_halves`)
    pub fn uses_halves(&self) -> bool {
        self.halves.is_some()
    }

    /// Take the f64 lanes' products (`F8`, `Fu`, `Fun`) by FFTs of length M = 8 B where D is circulant (s = 1) or
    /// skew-circulant (s = -1): `D[i][j] = t(i - j)` for i >= j and `s t(i - j + M)` for i < j, `t(k) = D[k][0]`, as
    /// the odd spectral derivative matrix is skew-circulant. The value and the tangents go through in pairs, each pair
    /// one complex field (module `fft`). B may have no prime factor above 5. The products are those of D', the
    /// circulant or skew-circulant matrix of t, and their roundings differ from the dense product's: to first order
    /// in u = 2^-53, each pair's error against D' x is within `(18 log2 M + 16) u ||D'||_2 ||x||_2` in the 2-norm,
    /// `||D'||_2 = M max |lambda_k|`, x the pair's two parts as one complex vector: about 9 u per level of the
    /// forward and the inverse transform, and the products by psi and lambda (in the manner of Higham, Accuracy and
    /// Stability of Numerical Algorithms, 2nd ed., SIAM 2002, chapter 24). It assumes that no product underflows.
    /// Against D x the bound gains `M delta ||x||_2`, since `||D - D'||_2 <= M delta`. Products of a field whose
    /// entries span many orders of magnitude keep only that normwise accuracy, where the dense product's is entrywise.
    /// The forward transform's sums reach about `sum_j |x_j|` and the inverse's `||D'||_2 sum_j |x_j|`, so they can
    /// overflow where those near f64::MAX, though the dense product may not. Returns s, or D's smallest defect against
    /// either sign relative to its largest entry, `delta / max |D|` with `delta = max |D[i][j] - D'[i][j]|`, and the
    /// products unchanged, where neither sign holds to `FFT_DEFECT_MAX`. The defect is infinite where an entry is not
    /// finite or `max |D|` is outside `[M f64::MIN_POSITIVE, f64::MAX / (2 M)]`, where lambda's sums could overflow or
    /// its largest entry fall below the normal range, and NaN where B is 0 or has a prime factor above 5. The FFT form
    /// takes precedence over the halves and the diagonals.
    pub fn use_fft(&mut self) -> Result<f64, f64> {
        let m = 8 * B;
        let d = |i: usize, j: usize| self.cols[j].get(i);
        // an infinite entry would make the bound infinite, and a NaN one drop out of the maxima
        if !(0..m * m).all(|k| {
            let t = d(k % m, k / m);
            t.hi.is_finite() && t.lo.is_finite()
        }) {
            return Err(f64::INFINITY);
        }
        if fft::radices(B).is_none() {
            return Err(f64::NAN);
        }
        let big = (0..m * m).fold(0.0f64, |a, k| a.max(d(k % m, k / m).hi.abs()));
        // lambda's sums reach M max |D|, and its largest entry is at least max |D| / M; the defect's differences then
        // stay below f64::MAX / M
        if !(m as f64 * f64::MIN_POSITIVE..=f64::MAX / (2 * m) as f64).contains(&big) {
            return Err(f64::INFINITY);
        }
        let defect = |s: f64| {
            (0..m * m).fold(0.0f64, |a, k| {
                let (i, j) = (k % m, k / m);
                let t = if i >= j {
                    d(i - j, 0)
                } else if s < 0.0 {
                    -d(i + m - j, 0)
                } else {
                    d(i + m - j, 0)
                };
                a.max((d(i, j) - t).hi.abs())
            })
        };
        let (s, def) = [-1.0, 1.0]
            .map(|s| (s, defect(s)))
            .into_iter()
            .min_by(|a, b| a.1.total_cmp(&b.1))
            .expect("two signs");
        if def > FFT_DEFECT_MAX * big {
            return Err(def / big);
        }
        let t: Vec<DD> = (0..m).map(|k| d(k, 0)).collect();
        self.fft = Some(fft::Fft::new(s, &t));
        Ok(s)
    }

    /// whether the f64 lanes take their products by FFTs (`DMat::use_fft`)
    pub fn uses_fft(&self) -> bool {
        self.fft.is_some()
    }

    /// D times k <= 8 f64 vectors by SME's outer products (`f64_sme`), with x(jb, t) lane vector jb of vector t
    fn apply_f64_sme(&self, k: usize, x: impl Fn(usize, usize) -> V8<S>) -> Option<[[[f64; 8]; 8]; B]> {
        if !sme_takes::<S>(B, k) {
            return None;
        }
        let d = self.flat64.get_or_init(|| flat_cols(&self.cols64, B));
        f64_sme(B, d, k, x)
    }
}

/// whether SME's outer products would take a product of order 8 nb on k f64 vectors (`f64_sme`)
fn sme_takes<S: Simd>(nb: usize, k: usize) -> bool {
    nb >= SME_DMAT_MIN_B && k <= 8 && S::NAME == "neon" && crate::sme::available()
}

/// the first nb blocks of the columns, as one slice, column j at 8 nb j
fn flat_cols<S: Simd, const B: usize>(cols: &[[V8<S>; B]], nb: usize) -> Vec<f64> {
    cols.iter()
        .flat_map(|c| c[..nb].iter().flat_map(|v| v.to_array()))
        .collect()
}

/// A matrix of order 8 nb <= 8 B (d by columns, column j at 8 nb j) times k <= 8 f64 vectors by SME's outer products
/// (`crate::sme::dmat`), where `sme_takes(nb, k)` and one of `SME_DMAT_USERS_MAX` seats is free: x(jb, t) is lane
/// vector jb < nb of vector t, and the result's [b][t] lane vector b < nb of its product. Each sum is the fused
/// multiply-adds of the columns in order, as the f64 lanes' loops form them, so the bits are theirs. None elsewhere.
fn f64_sme<S: Simd, const B: usize>(
    nb: usize,
    d: &[f64],
    k: usize,
    x: impl Fn(usize, usize) -> V8<S>,
) -> Option<[[[f64; 8]; 8]; B]> {
    if !sme_takes::<S>(nb, k) {
        return None;
    }
    let _seat = SmeSeat::take()?;
    // vector t's entry j at ft[j / 8][j % 8][t]
    let mut ft = [[[0.0f64; 8]; 8]; B];
    for (jb, fb) in ft[..nb].iter_mut().enumerate() {
        for t in 0..k {
            for (jl, v) in x(jb, t).to_array().into_iter().enumerate() {
                fb[jl][t] = v;
            }
        }
    }
    let mut out = [[[0.0f64; 8]; 8]; B];
    crate::sme::dmat(
        nb,
        d,
        ft[..nb].as_flattened().as_flattened(),
        out[..nb].as_flattened_mut().as_flattened_mut(),
        k,
    );
    #[cfg(test)]
    SME_DMAT_PRODUCTS.with(|c| c.set(c.get() + 1));
    Some(out)
}

impl<S: Simd, const B: usize> DMat<S, B> {
    /// D f in the lane type's precision (`MatLane::dmat_apply`)
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    pub fn apply<T: MatLane<S = S>>(&self, f: &Fl<T, B>) -> Fl<T, B> {
        T::dmat_apply(self, f)
    }

    /// `apply` with a control (`DMatControl`; None is `apply`) on the quad- and octo-double lanes, `apply` on others
    pub fn apply_control<T: MatLane<S = S>>(&self, f: &Fl<T, B>, ctl: DMatControl) -> Fl<T, B> {
        T::dmat_apply_control(self, f, ctl)
    }

    /// Lane vector b of `apply`, bitwise (`MatLane::dmat_apply_lane`), so that a caller can form the B lane vectors
    /// on separate threads
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    pub fn apply_lane<T: MatLane<S = S>>(&self, b: usize, f: &Fl<T, B>) -> T {
        T::dmat_apply_lane(self, b, f)
    }

    /// Lane vector b of `apply_dd`: the columns in the order j, as `apply_dd`'s accumulator b
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    pub fn apply_dd_lane<T: Lane<S = S>>(&self, b: usize, f: &Fl<T, B>) -> T {
        let mut acc = T::acc0();
        for jb in 0..B {
            for jl in 0..8 {
                let s = f.0[jb].bcast(jl);
                acc = T::accc(acc, s, self.cols[8 * jb + jl].0[b]);
            }
        }
        T::fin(acc)
    }

    /// D f with the double-double columns, accumulated by `Lane::accc` (column j's contribution in the order j)
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    pub fn apply_dd<T: Lane<S = S>>(&self, f: &Fl<T, B>) -> Fl<T, B> {
        let mut acc = [T::acc0(); B];
        for jb in 0..B {
            for jl in 0..8 {
                let s = f.0[jb].bcast(jl);
                let col = &self.cols[8 * jb + jl];
                for b in 0..B {
                    acc[b] = T::accc(acc[b], s, col.0[b]);
                }
            }
        }
        let mut out = [T::zero(); B];
        for b in 0..B {
            out[b] = T::fin(acc[b]);
        }
        Fl(out)
    }

    /// whether the lanes of columns C take the products by residues: at the orders where they are faster than the
    /// ordered sums (`Wide::MIN_M` to `Wide::MAX_M`, within the CRT's reach `KLONG`), or at every order within the
    /// CRT's reach under `DMatControl::Residues`
    fn by_residues<C: Wide>(ctl: DMatControl) -> bool {
        let (lo, hi) = if ctl == DMatControl::None {
            (C::MIN_M, C::MAX_M)
        } else {
            (8, KLONG)
        };
        (lo..=hi).contains(&(8 * B))
    }

    /// the data of the 8-row blocks of D for columns C (`Wide::residues_d`), formed on first use
    fn wide_data<C: Wide<S = S>>(&self) -> &WideData {
        self.wide[C::FMT].get_or_init(|| {
            let (n, nr) = (C::l_len(8 * B), C::lr_len(8 * B));
            let mut d = WideData {
                r: Vec::with_capacity(B * nr),
                t: Vec::with_capacity(B * (n - nr)),
            };
            let mut o = vec![0.0; n];
            S::vectorize(
                #[inline(always)]
                || {
                    for rb in 0..B {
                        C::residues_d(self, rb, &mut o);
                        d.r.extend(o[..nr].iter().map(|&x| {
                            // NaN from a non-finite entry of D, whose row is flagged in `products`
                            debug_assert!(x.is_nan() || f64::from(x as f32) == x);
                            x as f32
                        }));
                        d.t.extend_from_slice(&o[nr..]);
                    }
                },
            );
            d
        })
    }

    /// D f on a lane of quad- or octo-double columns (`WideLane`): by residues where `by_residues`, D's data cached;
    /// else `apply_dd`
    fn apply_wide<T: WideLane<S = S>>(&self, f: &Fl<T, B>, ctl: DMatControl) -> Fl<T, B> {
        if !Self::by_residues::<T::C>(ctl) {
            return self.apply_dd(f);
        }
        let mut out = [T::zero(); B];
        self.wide_into(f, 0, ctl, &mut out);
        Fl(out)
    }

    /// lane vector b of `apply_wide`, bitwise
    fn apply_wide_lane<T: WideLane<S = S>>(&self, b: usize, f: &Fl<T, B>) -> T {
        if !Self::by_residues::<T::C>(DMatControl::None) {
            return self.apply_dd_lane(b, f);
        }
        let mut out = [T::zero()];
        self.wide_into(f, b, DMatControl::None, &mut out);
        out[0]
    }

    /// The lane vectors b0, b0 + 1, ... of D f by residues into out: each column w of f (`WideLane::col`) scaled and
    /// reduced once over all 8 B entries, then each 8-row block's products with up to four columns at once
    /// (`Wide::products`). The entries flagged there take the ordered sums of their column (`apply_dd_lane` on C),
    /// so a column's product does not depend on the lane's other columns.
    fn wide_into<T: WideLane<S = S>>(&self, f: &Fl<T, B>, b0: usize, ctl: DMatControl, out: &mut [T]) {
        let m = 8 * B;
        let (qr, qt, qu) = (T::C::lr_len(m), T::C::l_len(m) - T::C::lr_len(m), T::C::u_len(m));
        let d = self.wide_data::<T::C>();
        S::vectorize(
            #[inline(always)]
            || {
                let mut br = vec![0.0; T::NC * qu];
                for (w, o) in br.chunks_exact_mut(qu).enumerate() {
                    T::C::residues_f(m, |jb| f.0[jb].col(w), o);
                }
                for (i, o) in out.iter_mut().enumerate() {
                    let rb = b0 + i;
                    let a = (&d.r[rb * qr..(rb + 1) * qr], &d.t[rb * qt..(rb + 1) * qt]);
                    let col = |w: usize| &br[w * qu..(w + 1) * qu];
                    let mut w0 = 0;
                    while w0 < T::NC {
                        let g = (T::NC - w0).min(4);
                        match g {
                            1 => self.wide_group::<T, 1>(f, rb, w0, a, [col(w0)], ctl, o),
                            2 => self.wide_group::<T, 2>(f, rb, w0, a, std::array::from_fn(|w| col(w0 + w)), ctl, o),
                            3 => self.wide_group::<T, 3>(f, rb, w0, a, std::array::from_fn(|w| col(w0 + w)), ctl, o),
                            _ => self.wide_group::<T, 4>(f, rb, w0, a, std::array::from_fn(|w| col(w0 + w)), ctl, o),
                        }
                        w0 += g;
                    }
                }
            },
        )
    }

    /// the columns w0 .. w0 + W of lane vector rb by residues into o, the flagged entries by the ordered sums
    #[allow(clippy::too_many_arguments)]
    #[inline(always)]
    fn wide_group<T: WideLane<S = S>, const W: usize>(
        &self,
        f: &Fl<T, B>,
        rb: usize,
        w0: usize,
        a: (&[f32], &[f64]),
        br: [&[f64]; W],
        ctl: DMatControl,
        o: &mut T,
    ) {
        let (p, flag) = T::C::products::<W>(8 * B, a.0, a.1, br, ctl == DMatControl::DropModulus);
        for w in 0..W {
            let mut x = p[w];
            if flag[w].bits() != 0 && ctl != DMatControl::NoFallback {
                let fw = Fl::<T::C, B>(std::array::from_fn(|jb| f.0[jb].col(w0 + w)));
                x = T::C::sel(flag[w], self.apply_dd_lane(rb, &fw), x);
            }
            o.set_col(w0 + w, x);
        }
    }
}

/// A quad- or octo-double lane vector (`QV`, `OV`), the type of a column of D's products by residues: Ozaki scheme II
/// in f64 (`crate::ozaki`), D's rows (the first factor, entries hi + lo) and f's columns (the second) each scaled by a
/// power of two to integers below 2^218 in quad-double and 2^439 in octo-double, their product formed exactly from
/// residues modulo 18 and 36 primes and rounded to the format. An entry errs by at most 2^-216 and 2^-437 T_i, T_i =
/// max_j |d_ij| sum_j |f_j| + max_j |f_j| sum_j |d_ij|, plus the rounding to the format (up to 2^-212 and 2^-424
/// S_i, S_i = sum_j |d_ij f_j|). Where T_i exceeds 2^10 S_i, or the product is exactly zero with S_i > 0 (every term
/// lost to cancellation or to the scaling), the entry takes the ordered sums instead (`DMat::apply_dd_lane`), so every
/// entry errs by at most about 2^-205.8 S_i and 2^-423.7 S_i, as the ordered sums do (about 2^-209 and 2^-418 S_i).
/// The bounds hold while the parts stay normal: where S_i falls below about 2^-860 in quad-double and 2^-650 in
/// octo-double, an entry may also err by the subnormal spacing 2^-1074 of its last parts, as any expansion in f64
/// parts does. Every backend gives the same bits.
pub(crate) trait Wide: MatLane {
    /// the index of D's data for this format in `DMat::wide`
    const FMT: usize;
    /// the smallest order 8 B whose products by residues are faster than the ordered sums
    const MIN_M: usize;
    /// the largest such order, at most `KLONG`
    const MAX_M: usize;
    /// the length of the data of an 8-row block of D over kk columns (`crate::ozaki::Fmt::l_len`)
    fn l_len(kk: usize) -> usize;
    /// the length of its residues, which lead it (`crate::ozaki::Fmt::lr_len`)
    fn lr_len(kk: usize) -> usize;
    /// the length of the data of a column of kk entries (`crate::ozaki::Fmt::u_len`)
    fn u_len(kk: usize) -> usize;
    /// the data of the 8-row block rb of D: its entries hi + lo as the leading two parts
    fn residues_d<const B: usize>(d: &DMat<Self::S, B>, rb: usize, out: &mut [f64]);
    /// the data of a column of kk entries, x(jb) its lane vector jb
    fn residues_f(kk: usize, x: impl Fn(usize) -> Self, out: &mut [f64]);
    /// the products of an 8-row block, its residues ar and the rest at, with W columns, and their flags
    /// (`crate::ozaki::Fmt::products_long`)
    fn products<const W: usize>(
        kk: usize,
        ar: &[f32],
        at: &[f64],
        br: [&[f64]; W],
        drop_last: bool,
    ) -> ([Self; W], [M8<Self::S>; W]);
    /// per lane: t where set, f elsewhere
    fn sel(m: M8<Self::S>, t: Self, f: Self) -> Self;
}

impl<S: Simd> Wide for QV<S> {
    const FMT: usize = 0;
    // below 32 the ordered sums are faster on x86-64 (AVX2), for one column and for a jet's 8
    const MIN_M: usize = 32;
    // above 128 one column's residues of D (72 B an entry against the ordered sums' 16) outgrow the cache: on an Intel
    // Core i7-7700 under another job's load they took 19% and 33% longer than the ordered sums at M = 160 and 320
    const MAX_M: usize = 128;
    fn l_len(kk: usize) -> usize {
        Qd::l_len(kk)
    }
    fn lr_len(kk: usize) -> usize {
        Qd::lr_len(kk)
    }
    fn u_len(kk: usize) -> usize {
        Qd::u_len(kk)
    }
    #[inline(always)]
    fn residues_d<const B: usize>(d: &DMat<S, B>, rb: usize, out: &mut [f64]) {
        let z = V8::zero();
        Qd::residues_l::<S>(
            8 * B,
            |h| {
                let c = d.cols[h].0[rb];
                [c.hi, c.lo, z, z]
            },
            out,
        );
    }
    #[inline(always)]
    fn residues_f(kk: usize, x: impl Fn(usize) -> Self, out: &mut [f64]) {
        Qd::residues_u::<S>(kk, |jb| x(jb).c, out);
    }
    #[inline(always)]
    fn products<const W: usize>(
        kk: usize,
        ar: &[f32],
        at: &[f64],
        br: [&[f64]; W],
        drop_last: bool,
    ) -> ([Self; W], [M8<S>; W]) {
        let (p, flag) = Qd::products_long::<S, W>(kk, ar, at, br, drop_last);
        (p.map(|c| QV { c }), flag)
    }
    #[inline(always)]
    fn sel(m: M8<S>, t: Self, f: Self) -> Self {
        QV {
            c: std::array::from_fn(|q| m.sel(t.c[q], f.c[q])),
        }
    }
}

impl<S: Simd> Wide for OV<S> {
    const FMT: usize = 1;
    const MIN_M: usize = 8;
    const MAX_M: usize = KLONG;
    fn l_len(kk: usize) -> usize {
        Od::l_len(kk)
    }
    fn lr_len(kk: usize) -> usize {
        Od::lr_len(kk)
    }
    fn u_len(kk: usize) -> usize {
        Od::u_len(kk)
    }
    #[inline(always)]
    fn residues_d<const B: usize>(d: &DMat<S, B>, rb: usize, out: &mut [f64]) {
        Od::residues_l::<S>(
            8 * B,
            |h| {
                let c = d.cols[h].0[rb];
                std::array::from_fn(|q| match q {
                    0 => c.hi,
                    1 => c.lo,
                    _ => V8::zero(),
                })
            },
            out,
        );
    }
    #[inline(always)]
    fn residues_f(kk: usize, x: impl Fn(usize) -> Self, out: &mut [f64]) {
        Od::residues_u::<S>(kk, |jb| x(jb).c, out);
    }
    #[inline(always)]
    fn products<const W: usize>(
        kk: usize,
        ar: &[f32],
        at: &[f64],
        br: [&[f64]; W],
        drop_last: bool,
    ) -> ([Self; W], [M8<S>; W]) {
        let (p, flag) = Od::products_long::<S, W>(kk, ar, at, br, drop_last);
        (p.map(|c| OV { c }), flag)
    }
    #[inline(always)]
    fn sel(m: M8<S>, t: Self, f: Self) -> Self {
        OV {
            c: std::array::from_fn(|q| m.sel(t.c[q], f.c[q])),
        }
    }
}

/// A lane of NC quad- or octo-double columns (the value, the tangents, a jet's coefficients), each multiplied by D on
/// its own (`Wide`)
pub(crate) trait WideLane: Lane {
    type C: Wide<S = Self::S>;
    const NC: usize;
    fn col(&self, w: usize) -> Self::C;
    fn set_col(&mut self, w: usize, c: Self::C);
}

/// A lane type with the product of a constant matrix: `DMat::apply_dd` by default (the double-double columns through
/// the dot accumulator); the f64 lanes multiply by the columns' f64 copy with fused multiply-adds, `Dtn<N>` its value
/// by the double-double columns and its tangents by the f64 copy, each in chunks of 8 columns with the accumulators
/// held across a chunk (bitwise a loop over the columns). The quad- and octo-double lanes (`QV`, `Qu`, `Qun<N>`,
/// `QJet<N>`, `OV`, `Ou`, `Oun<N>`, `OJet<N>`) take each of their columns (value, tangents, coefficients) by residues
/// (`Wide`) at the orders where that is faster, so that a column's product is that of its own entries, the same in
/// every lane type; the others, and the entries flagged there, take `apply_dd`.
pub trait MatLane: Lane {
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn dmat_apply<const B: usize>(d: &DMat<Self::S, B>, f: &Fl<Self, B>) -> Fl<Self, B> {
        d.apply_dd(f)
    }
    /// `dmat_apply` with a control (`DMat::apply_control`): the quad- and octo-double lanes' products by residues
    /// broken or forced; `dmat_apply` on the others
    fn dmat_apply_control<const B: usize>(d: &DMat<Self::S, B>, f: &Fl<Self, B>, ctl: DMatControl) -> Fl<Self, B> {
        let _ = ctl;
        Self::dmat_apply(d, f)
    }
    /// lane vector b of `dmat_apply`: the default's accumulator b alone; a lane type with its own `dmat_apply` forms
    /// the whole product and takes lane vector b of it
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn dmat_apply_lane<const B: usize>(d: &DMat<Self::S, B>, b: usize, f: &Fl<Self, B>) -> Self {
        d.apply_dd_lane(b, f)
    }
}

impl<S: Simd> MatLane for DV<S> {}
impl<S: Simd> MatLane for Du<S> {}
impl<S: Simd, const N: usize> MatLane for Dun<S, N> {}
impl<S: Simd> MatLane for Dc<S> {}
impl<S: Simd, const N: usize> MatLane for Jet<S, N> {}

// The quad- and octo-double lanes: D applied to each column by residues (`DMat::apply_wide`).
macro_rules! wide_lane {
    ([$($g:tt)*] $t:ty, $c:ty, $nc:expr, |$x:ident, $w:ident| $col:expr, |$y:ident, $v:ident, $u:ident| $set:expr) => {
        impl<S: Simd, $($g)*> WideLane for $t {
            type C = $c;
            const NC: usize = $nc;
            #[inline(always)]
            fn col(&self, $w: usize) -> $c {
                let $x = self;
                $col
            }
            #[inline(always)]
            fn set_col(&mut self, $v: usize, $u: $c) {
                let $y = self;
                $set
            }
        }
        impl<S: Simd, $($g)*> MatLane for $t {
            fn dmat_apply<const B: usize>(d: &DMat<S, B>, f: &Fl<Self, B>) -> Fl<Self, B> {
                d.apply_wide(f, DMatControl::None)
            }
            fn dmat_apply_control<const B: usize>(d: &DMat<S, B>, f: &Fl<Self, B>, ctl: DMatControl) -> Fl<Self, B> {
                d.apply_wide(f, ctl)
            }
            fn dmat_apply_lane<const B: usize>(d: &DMat<S, B>, b: usize, f: &Fl<Self, B>) -> Self {
                d.apply_wide_lane(b, f)
            }
        }
    };
}
wide_lane!([] QV<S>, QV<S>, 1, |x, _w| *x, |y, _v, u| *y = u);
wide_lane!([] OV<S>, OV<S>, 1, |x, _w| *x, |y, _v, u| *y = u);
wide_lane!([] Qu<S>, QV<S>, 2, |x, w| if w == 0 { x.v } else { x.d }, |y, v, u| if v == 0 { y.v = u } else { y.d = u });
wide_lane!([] Ou<S>, OV<S>, 2, |x, w| if w == 0 { x.v } else { x.d }, |y, v, u| if v == 0 { y.v = u } else { y.d = u });
wide_lane!([const N: usize] Qun<S, N>, QV<S>, N + 1, |x, w| if w == 0 { x.v } else { x.d[w - 1] },
    |y, v, u| if v == 0 { y.v = u } else { y.d[v - 1] = u });
wide_lane!([const N: usize] Oun<S, N>, OV<S>, N + 1, |x, w| if w == 0 { x.v } else { x.d[w - 1] },
    |y, v, u| if v == 0 { y.v = u } else { y.d[v - 1] = u });
wide_lane!([const N: usize] QJet<S, N>, QV<S>, N, |x, w| x.c[w], |y, v, u| y.c[v] = u);
wide_lane!([const N: usize] OJet<S, N>, OV<S>, N, |x, w| x.c[w], |y, v, u| y.c[v] = u);

// The f64 lanes' products go through D by chunks of 8 columns (one input lane vector jb): each output lane vector's
// accumulators are held in registers across the chunk, the chunk's input values broadcast from memory, so they are
// loaded and stored once per chunk rather than once per column. Every accumulator still takes the columns in the order
// j = 0..8B with the same fused multiply-adds (and `Dtn`'s value the same `DDotAcc` steps) as a loop over the columns,
// so the products are that loop's bit for bit.

/// the control `mutate::DMAT_CHUNK`: lane 0 of v moved to the next f64 up
#[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
#[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
fn dmat_mutated<S: Simd>(v: V8<S>) -> V8<S> {
    if mutate::on(mutate::DMAT_CHUNK) {
        let mut a = v.to_array();
        a[0] = a[0].next_up();
        V8::from_array(a)
    } else {
        v
    }
}

impl<S: Simd> MatLane for F8<S> {
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn dmat_apply_lane<const B: usize>(d: &DMat<S, B>, b: usize, f: &Fl<Self, B>) -> Self {
        Self::dmat_apply(d, f).0[b]
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn dmat_apply<const B: usize>(d: &DMat<S, B>, f: &Fl<Self, B>) -> Fl<Self, B> {
        if let Some(ft) = &d.fft {
            let p = Fun::<S, 0>::dmat_apply_fft(ft, &Fl(f.0.map(|x| Fun { v: x.0, d: [] })));
            return Fl(p.0.map(|x| F8(x.v)));
        }
        if let Some(hv) = &d.halves {
            let p = Fun::<S, 0>::dmat_apply_halves(hv, &Fl(f.0.map(|x| Fun { v: x.0, d: [] })), true);
            return Fl(p.0.map(|x| F8(x.v)));
        }
        if let Some(p) = d.apply_f64_sme(1, |jb, _| f.0[jb].0) {
            let mut out: [Self; B] = std::array::from_fn(|b| F8(V8::from_array(p[b][0])));
            if let Some(o) = out.last_mut() {
                o.0 = dmat_mutated(o.0);
            }
            return Fl(out);
        }
        let mut acc = [V8::zero(); B];
        for jb in 0..B {
            let s = f.0[jb].0.to_array();
            let cols = &d.cols64[8 * jb..8 * jb + 8];
            for (b, a) in acc.iter_mut().enumerate() {
                let mut x = *a;
                for jl in 0..8 {
                    x = V8::splat(s[jl]).fma(cols[jl][b], x);
                }
                *a = x;
            }
        }
        if let Some(a) = acc.last_mut() {
            *a = dmat_mutated(*a);
        }
        Fl(acc.map(F8))
    }
}

impl<S: Simd> MatLane for Fu<S> {
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn dmat_apply_lane<const B: usize>(d: &DMat<S, B>, b: usize, f: &Fl<Self, B>) -> Self {
        Self::dmat_apply(d, f).0[b]
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn dmat_apply<const B: usize>(d: &DMat<S, B>, f: &Fl<Self, B>) -> Fl<Self, B> {
        if let Some(ft) = &d.fft {
            let p = Fun::<S, 1>::dmat_apply_fft(ft, &Fl(f.0.map(|x| Fun { v: x.v, d: [x.d] })));
            return Fl(p.0.map(|x| Fu { v: x.v, d: x.d[0] }));
        }
        if let Some(hv) = &d.halves {
            let p = Fun::<S, 1>::dmat_apply_halves(hv, &Fl(f.0.map(|x| Fun { v: x.v, d: [x.d] })), true);
            return Fl(p.0.map(|x| Fu { v: x.v, d: x.d[0] }));
        }
        if let Some(p) = d.apply_f64_sme(2, |jb, t| if t == 0 { f.0[jb].v } else { f.0[jb].d }) {
            let mut out: [Self; B] = std::array::from_fn(|b| Fu {
                v: V8::from_array(p[b][0]),
                d: V8::from_array(p[b][1]),
            });
            if let Some(o) = out.last_mut() {
                o.v = dmat_mutated(o.v);
            }
            return Fl(out);
        }
        let mut out = [Fu::zero(); B];
        for jb in 0..B {
            let (sv, sd) = (f.0[jb].v.to_array(), f.0[jb].d.to_array());
            let cols = &d.cols64[8 * jb..8 * jb + 8];
            for (b, o) in out.iter_mut().enumerate() {
                let (mut av, mut ad) = (o.v, o.d);
                for jl in 0..8 {
                    let c = cols[jl][b];
                    av = V8::splat(sv[jl]).fma(c, av);
                    ad = V8::splat(sd[jl]).fma(c, ad);
                }
                *o = Fu { v: av, d: ad };
            }
        }
        if let Some(o) = out.last_mut() {
            o.v = dmat_mutated(o.v);
        }
        Fl(out)
    }
}

impl<S: Simd, const N: usize> MatLane for Dtn<S, N> {
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn dmat_apply_lane<const B: usize>(d: &DMat<S, B>, b: usize, f: &Fl<Self, B>) -> Self {
        Self::dmat_apply(d, f).0[b]
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn dmat_apply<const B: usize>(dm: &DMat<S, B>, f: &Fl<Self, B>) -> Fl<Self, B> {
        let mut av = [DDotAcc::zero(); B];
        let mut ad = [[V8::zero(); N]; B];
        for jb in 0..B {
            let (vh, vl) = (f.0[jb].v.hi.to_array(), f.0[jb].v.lo.to_array());
            let sd: [[f64; 8]; N] = std::array::from_fn(|i| f.0[jb].d[i].to_array());
            let cols = &dm.cols[8 * jb..8 * jb + 8];
            let cols64 = &dm.cols64[8 * jb..8 * jb + 8];
            for b in 0..B {
                let (mut v, mut t) = (av[b], ad[b]);
                for jl in 0..8 {
                    let s = DV {
                        hi: V8::splat(vh[jl]),
                        lo: V8::splat(vl[jl]),
                    };
                    v = v.add_prod(s, cols[jl].0[b]);
                    let c = cols64[jl][b];
                    for i in 0..N {
                        t[i] = V8::splat(sd[i][jl]).fma(c, t[i]);
                    }
                }
                av[b] = v;
                ad[b] = t;
            }
        }
        let mut out = [Self::zero(); B];
        for b in 0..B {
            out[b] = Dtn {
                v: av[b].finish(),
                d: ad[b],
            };
        }
        if let Some(o) = out.last_mut() {
            o.v.hi = dmat_mutated(o.v.hi);
        }
        Fl(out)
    }
}

impl<S: Simd, const N: usize> MatLane for Fun<S, N> {
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn dmat_apply_lane<const B: usize>(d: &DMat<S, B>, b: usize, f: &Fl<Self, B>) -> Self {
        Self::dmat_apply(d, f).0[b]
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn dmat_apply<const B: usize>(dm: &DMat<S, B>, f: &Fl<Self, B>) -> Fl<Self, B> {
        if let Some(ft) = &dm.fft {
            return Self::dmat_apply_fft(ft, f);
        }
        if let Some(hv) = &dm.halves {
            return Self::dmat_apply_halves(hv, f, true);
        }
        if let Some(diag) = &dm.diag64 {
            return Self::dmat_apply_diag(diag, f);
        }
        if let Some(p) = dm.apply_f64_sme(N + 1, |jb, t| if t == 0 { f.0[jb].v } else { f.0[jb].d[t - 1] }) {
            let mut out: [Self; B] = std::array::from_fn(|b| Fun {
                v: V8::from_array(p[b][0]),
                d: std::array::from_fn(|i| V8::from_array(p[b][1 + i])),
            });
            if let Some(o) = out.last_mut() {
                o.v = dmat_mutated(o.v);
            }
            return Fl(out);
        }
        Self::dmat_apply_fma(dm, f)
    }
}

impl<S: Simd, const N: usize> Fun<S, N> {
    /// `MatLane::dmat_apply` by sliding windows over D's diagonals (`DMat::use_diagonals`): row block b's
    /// coefficients for column j = 8 jb + jl are the 8 entries of `diag` from 8 B - 1 + 8 b - j, so the window moves
    /// down one entry per column. Each lane's sum takes the columns in order, as `dmat_apply_fma`'s.
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    pub(crate) fn dmat_apply_diag<const B: usize>(diag: &[f64], f: &Fl<Self, B>) -> Fl<Self, B> {
        let m = 8 * B;
        let mut out: [Self; B] = std::array::from_fn(|b| {
            // Check the full span of the sliding eight-row window once per output block.
            let span = &diag[8 * b..8 * b + m + 7];
            let (mut av, mut ad) = (V8::zero(), [V8::zero(); N]);
            for jb in 0..B {
                let sv = f.0[jb].v.to_array();
                let sd: [[f64; 8]; N] = std::array::from_fn(|i| f.0[jb].d[i].to_array());
                for jl in 0..8 {
                    let c = V8::load(&span[m - 1 - (8 * jb + jl)..]);
                    av = V8::splat(sv[jl]).fma(c, av);
                    for i in 0..N {
                        ad[i] = V8::splat(sd[i][jl]).fma(c, ad[i]);
                    }
                }
            }
            Fun { v: av, d: ad }
        });
        if let Some(o) = out.last_mut() {
            o.v = dmat_mutated(o.v);
        }
        Fl(out)
    }

    /// `MatLane::dmat_apply` by the lanes' fused multiply-adds, without SME
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    pub(crate) fn dmat_apply_fma<const B: usize>(dm: &DMat<S, B>, f: &Fl<Self, B>) -> Fl<Self, B> {
        let mut out = [Self::zero(); B];
        for jb in 0..B {
            let sv = f.0[jb].v.to_array();
            let sd: [[f64; 8]; N] = std::array::from_fn(|i| f.0[jb].d[i].to_array());
            let cols = &dm.cols64[8 * jb..8 * jb + 8];
            for (b, o) in out.iter_mut().enumerate() {
                let (mut av, mut ad) = (o.v, o.d);
                for jl in 0..8 {
                    let c = cols[jl][b];
                    av = V8::splat(sv[jl]).fma(c, av);
                    for i in 0..N {
                        ad[i] = V8::splat(sd[i][jl]).fma(c, ad[i]);
                    }
                }
                *o = Fun { v: av, d: ad };
            }
        }
        if let Some(o) = out.last_mut() {
            o.v = dmat_mutated(o.v);
        }
        Fl(out)
    }

    /// `MatLane::dmat_apply` by D's halves (`DMat::use_halves`), with SME's outer products where they take it if
    /// `sme`, the same bits
    fn dmat_apply_halves<const B: usize>(hv: &Halves<S, B>, f: &Fl<Self, B>, sme: bool) -> Fl<Self, B> {
        let flat = |k| if sme { hv.flat(k) } else { None };
        let u = Self::half_product(&hv.sum, flat(0), f, 1.0);
        let w = Self::half_product(&hv.dif, flat(1), f, -1.0);
        let mut out: [Self; B] = std::array::from_fn(|b| Fun {
            v: halves_out::<S, B>(hv.s, b, |k| u[k].v, |k| w[k].v),
            d: std::array::from_fn(|i| halves_out::<S, B>(hv.s, b, |k| u[k].d[i], |k| w[k].d[i])),
        });
        if let Some(o) = out.last_mut() {
            o.v = dmat_mutated(o.v);
        }
        Fl(out)
    }

    /// One half's product of order 8 ceil(B / 2) (columns `cols`, as one slice `flat`) on f + sigma J f
    /// (`halves_fold`): SME's outer products where they take it (`f64_sme`), else the lanes' fused multiply-adds as
    /// `dmat_apply_fma`'s, in the first ceil(B / 2) lane vectors of the result
    fn half_product<const B: usize>(
        cols: &[[V8<S>; B]],
        flat: Option<&[f64]>,
        f: &Fl<Self, B>,
        sigma: f64,
    ) -> [Self; B] {
        let bh = Halves::<S, B>::BH;
        // lanes of the folded value (t = 0) and tangents (t >= 1) on lane vector jb
        let fold = |jb: usize, t: usize| {
            let (a, m) = (&f.0[jb], &f.0[B - 1 - jb]);
            let n = if 2 * jb + 1 == B { 4 } else { 8 };
            if t == 0 {
                halves_fold(a.v, m.v, sigma, n)
            } else {
                halves_fold(a.d[t - 1], m.d[t - 1], sigma, n)
            }
        };
        if let Some(p) = flat.and_then(|d| f64_sme::<S, B>(bh, d, N + 1, |jb, t| V8::from_array(fold(jb, t)))) {
            return std::array::from_fn(|b| Fun {
                v: V8::from_array(p[b][0]),
                d: std::array::from_fn(|i| V8::from_array(p[b][1 + i])),
            });
        }
        let mut out = [Self::zero(); B];
        // an opaque count keeps the loop over output blocks a loop: unrolled over a few blocks (3 at B = 6), its
        // accumulators spill out of the vector registers
        let nb = std::hint::black_box(bh);
        for jb in 0..bh {
            let sv = fold(jb, 0);
            let sd: [[f64; 8]; N] = std::array::from_fn(|i| fold(jb, i + 1));
            let cols = &cols[8 * jb..8 * jb + 8];
            for (b, o) in out[..nb].iter_mut().enumerate() {
                let (mut av, mut ad) = (o.v, o.d);
                for jl in 0..8 {
                    let c = cols[jl][b];
                    av = V8::splat(sv[jl]).fma(c, av);
                    for i in 0..N {
                        ad[i] = V8::splat(sd[i][jl]).fma(c, ad[i]);
                    }
                }
                *o = Fun { v: av, d: ad };
            }
        }
        out
    }
}

impl<S: Simd, const B: usize> Halves<S, B> {
    /// half k's columns (0: `sum`, 1: `dif`) as one slice, where SME's outer products would take its products
    fn flat(&self, k: usize) -> Option<&[f64]> {
        if !sme_takes::<S>(Self::BH, 1) {
            return None;
        }
        let f = self
            .flat
            .get_or_init(|| [flat_cols(&self.sum, Self::BH), flat_cols(&self.dif, Self::BH)]);
        Some(&f[k])
    }
}

/// Lanes l < n of a + sigma J m (sigma = 1 or -1, J the reversal of the 8 lanes), zero from lane n on: lane vector jb
/// of f + sigma J f on a field of B lane vectors, with a its lane vector jb and m its mirror, lane vector B - 1 - jb;
/// n = 4 on the middle lane vector where B is odd, whose second half lies past row 4 B, else 8
#[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
#[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
fn halves_fold<S: Simd>(a: V8<S>, m: V8<S>, sigma: f64, n: usize) -> [f64; 8] {
    let (a, m) = (a.to_array(), m.to_array());
    let flip = !mutate::on(mutate::DMAT_HALVES);
    std::array::from_fn(|l| {
        if l < n {
            a[l] + sigma * m[if flip { 7 - l } else { l }]
        } else {
            0.0
        }
    })
}

/// Lane vector b of D x from u = (P + Q) e / 2 and w = (P - Q) o / 2 (`Halves`; their lane vector k is u(k), w(k)):
/// row i < 4 B is u + w at row i, row 8 B - 1 - i is s (u - w) at row i
#[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
#[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
fn halves_out<S: Simd, const B: usize>(
    s: f64,
    b: usize,
    u: impl Fn(usize) -> V8<S>,
    w: impl Fn(usize) -> V8<S>,
) -> V8<S> {
    if 2 * b + 1 < B {
        return u(b).add(w(b));
    }
    let k = B - 1 - b;
    let mut d = u(k).sub(w(k)).mul(V8::splat(s)).to_array();
    d.reverse();
    if 2 * b + 1 > B {
        return V8::from_array(d);
    }
    // the middle lane vector (B odd): rows to 4 B from u + w, the rest from s (u - w)
    let t = u(b).add(w(b)).to_array();
    V8::from_array(std::array::from_fn(|l| if l < 4 { t[l] } else { d[l] }))
}

/// The wrapped type's product, bitwise; counted as the default product would be (8 B x B `accc` and B `fin`).
impl<L: MatLane> MatLane for Counted<L> {
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn dmat_apply_lane<const B: usize>(d: &DMat<Self::S, B>, b: usize, f: &Fl<Self, B>) -> Self {
        Self::dmat_apply(d, f).0[b]
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn dmat_apply<const B: usize>(d: &DMat<Self::S, B>, f: &Fl<Self, B>) -> Fl<Self, B> {
        crate::dual::count_n(crate::dual::op::ACCC, (8 * B * B) as u64);
        crate::dual::count_n(crate::dual::op::FIN, B as u64);
        Fl(L::dmat_apply(d, &Fl(f.0.map(|x| x.0))).0.map(Counted))
    }
}

/// Solves of a `DDLu` of order 8 B for a field: `solve_lanes` in double-double, `solve_lanes_hi` in plain f64 with
/// the hi parts of the factors (`DDLu::solve_hi`; the lo parts out zero), `solve_lanes_refine`, the double-double
/// solve refined in the field's lane type, `solve_lanes_refine_t`, the same for value and tangent together, and
/// `solve_lanes_jet`, `solve_lanes_jet_refine` and
/// `solve_lanes_jet_refine_od`, a jet's system solved order by order in double-double, quad-double and octo-double.
/// All panic if the order is not 8 B.
pub trait FieldSolve {
    fn solve_lanes<S: Simd, const B: usize>(&self, f: &Fl<DV<S>, B>) -> Fl<DV<S>, B>;
    fn solve_lanes_hi<S: Simd, const B: usize>(&self, f: &Fl<DV<S>, B>) -> Fl<DV<S>, B>;
    /// x with A x = rhs to the precision of the lane type T, by iterative refinement with the residual in that
    /// precision (Wilkinson; Moler, J. ACM 14 (1967) 316, doi:10.1145/321386.321394). This is the LU of A or of a
    /// double-double approximation of it; `resid(x)` returns rhs - A x formed by the caller in T's arithmetic, with
    /// its own A. x starts as the double-double solve of rhs's values (`Lane::val`), and each of the `steps` steps
    /// adds the solve of the residual's values (`Lane::from_vt` with a zero tangent, then `+`). With the LU of A to
    /// double-double, each step multiplies the error by about cond(A) 2^-104, so for quad-double lanes (`QV`) two
    /// steps reach quad-double where cond(A) is below about 10^10. For `QV` this is `DDLu::solve_refine_qd` on the
    /// field's values, bitwise.
    ///
    /// Values only: the solves and corrections carry no tangent, so a lane type with tangents (`Lane::TANGENT`: `Du`,
    /// `Fu`, `Dtn`, `Fun`) panics rather than being given a zero derivative. A jet has tangents too and panics, and
    /// `solve_lanes_jet_refine` refines its orders.
    ///
    /// ```
    /// use multidouble::dd::DD;
    /// use multidouble::field::{FieldSolve, Fl};
    /// use multidouble::linalg::DDLu;
    /// use multidouble::native::QV;
    /// let lu = DDLu::factor(8, 8, (0..64).map(|k| if k % 9 == 0 { 2.0 } else { 0.0 }).collect(), vec![0.0; 64], false)
    ///     .unwrap();
    /// let rhs = Fl::<QV, 1>([QV::splat_f(1.0)]);
    /// let x = lu.solve_lanes_refine(&rhs, 2, |x| rhs - x.muls(DD::from_f64(2.0)));
    /// assert_eq!(x.get(0).to_f64(), 0.5);
    /// ```
    ///
    /// The same with `Du` lanes (a value and a tangent) panics:
    ///
    /// ```should_panic
    /// use multidouble::dd::DD;
    /// use multidouble::dual::Lane;
    /// use multidouble::field::{FieldSolve, Fl};
    /// use multidouble::linalg::DDLu;
    /// use multidouble::native::Du;
    /// let lu = DDLu::factor(8, 8, (0..64).map(|k| if k % 9 == 0 { 2.0 } else { 0.0 }).collect(), vec![0.0; 64], false)
    ///     .unwrap();
    /// let rhs = Fl::<Du, 1>([Du::splat(DD::from_f64(1.0))]);
    /// let x = lu.solve_lanes_refine(&rhs, 2, |x| rhs - x.muls(DD::from_f64(2.0)));
    /// ```
    fn solve_lanes_refine<T: Lane, const B: usize>(
        &self,
        rhs: &Fl<T, B>,
        steps: usize,
        resid: impl FnMut(&Fl<T, B>) -> Fl<T, B>,
    ) -> Fl<T, B>;
    /// `solve_lanes_refine` for a lane type with a tangent (`Du`, `Qu`, `Ou`): the value and the tangent are refined
    /// together. The value solves use `self`, the tangent solves `lu_t`, the LU of the differentiated system's matrix
    /// (`self` again where that is the value system's matrix), and `resid(x)` returns rhs - A x formed by the caller
    /// in T's arithmetic for the value and for the tangent, so that the tangent's residual is that of the
    /// differentiated system (rhs_d - A_d x_v - A x_d, with the caller's A_d). The first solve of a tangent ignores
    /// A_d (its right-hand side is rhs's tangent), so a tangent takes one step more than a value to reach the same
    /// precision. Without a tangent (`Lane::TANGENT` false) it is `solve_lanes_refine`, bitwise. A complex tangent
    /// (`Dc`) is carried by its real part only (`Lane::tan`). A lane with several tangents (`Lane::NTD` > 1: `Dun`,
    /// `Qun`, `Oun`) has each solved as the one tangent of `Ou` is (`Lane::tan_k`, `Lane::from_vt_n`).
    ///
    /// A jet (`Lane::NJ` > 0) panics. `Lane::from_vt` sets only its orders 0 and 1, so the orders past 1 would come
    /// back zero, and `solve_lanes_jet` and `solve_lanes_jet_refine` solve a jet order by order instead.
    fn solve_lanes_refine_t<T: Lane, const B: usize>(
        &self,
        lu_t: &Self,
        rhs: &Fl<T, B>,
        steps: usize,
        resid: impl FnMut(&Fl<T, B>) -> Fl<T, B>,
    ) -> Fl<T, B>
    where
        Self: Sized;
    /// x(h) with A(h) x(h) = rhs(h) for a jet lane (`Lane::NJ` > 0), with A(h) = A_0 + sum_j A_j h^j and this the LU
    /// of A_0. The orders are solved in turn in double-double (`Lane::coef`, `Lane::set_coef`), x_k = A_0^-1 r_k with
    /// r_k = rhs_k - sum_{j=1..k} A_j x_{k-j}. The caller forms the coupling. `couple(j, x, r)` returns r - A_j x,
    /// called for j = 1, ..., k in that order with x = x_{k-j}, so the caller also fixes the order of the operations
    /// and with it the bits. A quad-double jet's coefficients are rounded to double-double here, and
    /// `solve_lanes_jet_refine` keeps them. A lane type without jet coefficients panics.
    ///
    /// ```
    /// use multidouble::dd::DD;
    /// use multidouble::dual::Lane;
    /// use multidouble::field::{FieldSolve, Fl};
    /// use multidouble::linalg::DDLu;
    /// use multidouble::native::Jet;
    /// // (2 + h) x(h) = 1, so x_k = (-1)^k / 2^(k+1)
    /// let lu = DDLu::factor(8, 8, (0..64).map(|k| if k % 9 == 0 { 2.0 } else { 0.0 }).collect(), vec![0.0; 64], false)
    ///     .unwrap();
    /// let kappa = Fl::<Jet<3>, 1>([Jet::var(DD::from_f64(2.0))]);
    /// let rhs = Fl::<Jet<3>, 1>([Jet::splat(DD::ONE)]);
    /// let x = lu.solve_lanes_jet(&rhs, |j, x, r| r - kappa.coef(j) * *x);
    /// assert_eq!([0, 1, 2].map(|k| x.coef(k).get(0).to_f64()), [0.5, -0.25, 0.125]);
    /// ```
    fn solve_lanes_jet<T: Lane, const B: usize>(
        &self,
        rhs: &Fl<T, B>,
        couple: impl FnMut(usize, &Fl<DV<T::S>, B>, Fl<DV<T::S>, B>) -> Fl<DV<T::S>, B>,
    ) -> Fl<T, B>;
    /// `solve_lanes_jet` in quad-double, for a quad-double jet (`crate::jet::QJet`). The coefficients are read and
    /// set in quad-double (`Lane::coef_qd`, `Lane::set_coef_qd`), and `couple(j, x, r)` returns r - A_j x in
    /// quad-double. Each order's solve is `solve_lanes_refine` on `QV` lanes with `steps` steps, its residual
    /// `resid0(r, x)` = r - A_0 x formed by the caller in quad-double with its own A_0 (r the order's right-hand side).
    /// When this is the LU of A_0 to double-double, two steps reach quad-double where cond(A_0) is below about 10^10,
    /// as for `solve_lanes_refine`. A double-double jet's coefficients are rounded back to double-double. A lane type
    /// without jet coefficients panics.
    ///
    /// ```
    /// use multidouble::dd::DD;
    /// use multidouble::dual::Lane;
    /// use multidouble::field::{FieldSolve, Fl};
    /// use multidouble::linalg::DDLu;
    /// use multidouble::native::QJet;
    /// use multidouble::qd::QD;
    /// // (3 + h) x(h) = 1, so x_1 = -1/9, here to quad-double
    /// let lu = DDLu::factor(8, 8, (0..64).map(|k| if k % 9 == 0 { 3.0 } else { 0.0 }).collect(), vec![0.0; 64], false)
    ///     .unwrap();
    /// let kappa = Fl::<QJet<3>, 1>([QJet::var(DD::from_f64(3.0))]);
    /// let rhs = Fl::<QJet<3>, 1>([QJet::splat(DD::ONE)]);
    /// let k0 = kappa.coef_qd(0);
    /// let x = lu.solve_lanes_jet_refine(&rhs, 2, |j, x, r| r - kappa.coef_qd(j) * *x, |r, x| *r - k0 * *x);
    /// let x1 = x.coef_qd(1).get(0);
    /// assert!((x1 + QD::ONE / QD::from_f64(9.0)).to_f64().abs() < 1e-60);
    /// ```
    fn solve_lanes_jet_refine<T: Lane, const B: usize>(
        &self,
        rhs: &Fl<T, B>,
        steps: usize,
        couple: impl FnMut(usize, &Fl<QV<T::S>, B>, Fl<QV<T::S>, B>) -> Fl<QV<T::S>, B>,
        resid0: impl FnMut(&Fl<QV<T::S>, B>, &Fl<QV<T::S>, B>) -> Fl<QV<T::S>, B>,
    ) -> Fl<T, B>;
    /// `solve_lanes_jet_refine` in octo-double, for an octo-double jet (`crate::jet::OJet`). The coefficients are read
    /// and set in octo-double (`Lane::coef_od`, `Lane::set_coef_od`), `couple(j, x, r)` returns r - A_j x in
    /// octo-double, and each order's solve is `solve_lanes_refine` on `OV` lanes with `steps` steps and the residual
    /// `resid0(r, x)` = r - A_0 x formed by the caller in octo-double. Each step multiplies the error by about
    /// cond(A_0) 2^-104, so with the LU of A_0 to double-double four steps reach octo-double where cond(A_0) is below
    /// about 10^6, five where it is below about 10^10: twice the steps of the quad-double solve. A quad-double jet's
    /// coefficients are rounded back to quad-double, a double-double jet's to double-double. A lane type without jet
    /// coefficients panics. Provided in terms of `solve_lanes_refine`, so every implementation has it.
    ///
    /// With the feature `mutate`, `crate::dual::mutate::OJET_REFINE_QD` forms each refinement residual at the iterate
    /// rounded to quad-double, which leaves the solve at quad-double accuracy (the control of its tests).
    ///
    /// ```
    /// use multidouble::dd::DD;
    /// use multidouble::dual::Lane;
    /// use multidouble::field::{FieldSolve, Fl};
    /// use multidouble::linalg::DDLu;
    /// use multidouble::native::OJet;
    /// use multidouble::od::OD;
    /// // (3 + h) x(h) = 1, so x_1 = -1/9, here to octo-double
    /// let lu = DDLu::factor(8, 8, (0..64).map(|k| if k % 9 == 0 { 3.0 } else { 0.0 }).collect(), vec![0.0; 64], false)
    ///     .unwrap();
    /// let kappa = Fl::<OJet<3>, 1>([OJet::var(DD::from_f64(3.0))]);
    /// let rhs = Fl::<OJet<3>, 1>([OJet::splat(DD::ONE)]);
    /// let k0 = kappa.coef_od(0);
    /// let x = lu.solve_lanes_jet_refine_od(&rhs, 4, |j, x, r| r - kappa.coef_od(j) * *x, |r, x| *r - k0 * *x);
    /// let x1 = x.coef_od(1).get(0);
    /// assert!((x1 + OD::ONE / OD::from_f64(9.0)).to_f64().abs() < 1e-120);
    /// ```
    fn solve_lanes_jet_refine_od<T: Lane, const B: usize>(
        &self,
        rhs: &Fl<T, B>,
        steps: usize,
        mut couple: impl FnMut(usize, &Fl<OV<T::S>, B>, Fl<OV<T::S>, B>) -> Fl<OV<T::S>, B>,
        mut resid0: impl FnMut(&Fl<OV<T::S>, B>, &Fl<OV<T::S>, B>) -> Fl<OV<T::S>, B>,
    ) -> Fl<T, B> {
        // run-time, as in solve_lanes_refine
        assert!(
            T::NJ > 0,
            "FieldSolve::solve_lanes_jet_refine_od solves jets: a lane type without jet coefficients has no orders"
        );
        let mut x = Fl::<T, B>::zero();
        let mut xs: Vec<Fl<OV<T::S>, B>> = Vec::with_capacity(T::NJ);
        for k in 0..T::NJ {
            let mut r = rhs.coef_od(k);
            for j in 1..=k {
                r = couple(j, &xs[k - j], r);
            }
            let xk = self.solve_lanes_refine(&r, steps, |y| {
                if mutate::on(mutate::OJET_REFINE_QD) {
                    resid0(&r, &Fl(y.0.map(|v| OV::from_qv(v.to_qv()))))
                } else {
                    resid0(&r, y)
                }
            });
            x.set_coef_od(k, &xk);
            xs.push(xk);
        }
        x
    }
}

impl FieldSolve for DDLu {
    fn solve_lanes<S: Simd, const B: usize>(&self, f: &Fl<DV<S>, B>) -> Fl<DV<S>, B> {
        let m = 8 * B;
        assert_eq!(
            self.n, m,
            "FieldSolve: a DDLu of order {} for a field of {m} values",
            self.n
        );
        let mut h = vec![0.0; m];
        let mut l = vec![0.0; m];
        f.store(&mut h, &mut l);
        let mut b: Vec<DD> = (0..m).map(|i| DD { hi: h[i], lo: l[i] }).collect();
        self.solve(&mut b);
        for i in 0..m {
            h[i] = b[i].hi;
            l[i] = b[i].lo;
        }
        Fl::<DV<S>, B>::load(&h, &l)
    }

    fn solve_lanes_hi<S: Simd, const B: usize>(&self, f: &Fl<DV<S>, B>) -> Fl<DV<S>, B> {
        let m = 8 * B;
        assert_eq!(
            self.n, m,
            "FieldSolve: a DDLu of order {} for a field of {m} values",
            self.n
        );
        let mut h = vec![0.0; m];
        let mut l = vec![0.0; m];
        f.store(&mut h, &mut l);
        self.solve_hi(&mut h);
        l.iter_mut().for_each(|v| *v = 0.0);
        Fl::<DV<S>, B>::load(&h, &l)
    }

    fn solve_lanes_refine<T: Lane, const B: usize>(
        &self,
        rhs: &Fl<T, B>,
        steps: usize,
        mut resid: impl FnMut(&Fl<T, B>) -> Fl<T, B>,
    ) -> Fl<T, B> {
        // a run-time check, not a const block: generic callers (a lane-generic solve that refines only for some
        // lane types) instantiate this for every lane type, so a const assertion would fail their builds
        assert!(
            !T::TANGENT,
            "FieldSolve::solve_lanes_refine refines values only: a lane type with tangents would lose them"
        );
        let z = Fl::<Dv<T>, B>::zero();
        let mut x = Fl::<T, B>::from_vt(&self.solve_lanes(&rhs.val()), &z);
        for _ in 0..steps {
            let r = resid(&x);
            x = x + Fl::<T, B>::from_vt(&self.solve_lanes(&r.val()), &z);
        }
        x
    }

    fn solve_lanes_refine_t<T: Lane, const B: usize>(
        &self,
        lu_t: &Self,
        rhs: &Fl<T, B>,
        steps: usize,
        mut resid: impl FnMut(&Fl<T, B>) -> Fl<T, B>,
    ) -> Fl<T, B> {
        // run-time, as in solve_lanes_refine
        assert!(
            T::NJ == 0,
            "FieldSolve::solve_lanes_refine_t refines one tangent: a jet would lose its orders past 1 (solve_lanes_jet)"
        );
        let z = Fl::<Dv<T>, B>::zero();
        if T::NTD > 1 {
            // each tangent solved as `Ou`'s one is
            let tsolve_n =
                |r: &Fl<T, B>| -> Vec<Fl<Dv<T>, B>> { (0..T::NTD).map(|k| lu_t.solve_lanes(&r.tan_k(k))).collect() };
            let mut x = Fl::<T, B>::from_vt_n(&self.solve_lanes(&rhs.val()), &tsolve_n(rhs));
            for _ in 0..steps {
                let r = resid(&x);
                x = x + Fl::<T, B>::from_vt_n(&self.solve_lanes(&r.val()), &tsolve_n(&r));
            }
            return x;
        }
        let tsolve = |r: &Fl<T, B>| if T::TANGENT { lu_t.solve_lanes(&r.tan()) } else { z };
        let mut x = Fl::<T, B>::from_vt(&self.solve_lanes(&rhs.val()), &tsolve(rhs));
        for _ in 0..steps {
            let r = resid(&x);
            x = x + Fl::<T, B>::from_vt(&self.solve_lanes(&r.val()), &tsolve(&r));
        }
        x
    }

    fn solve_lanes_jet<T: Lane, const B: usize>(
        &self,
        rhs: &Fl<T, B>,
        mut couple: impl FnMut(usize, &Fl<DV<T::S>, B>, Fl<DV<T::S>, B>) -> Fl<DV<T::S>, B>,
    ) -> Fl<T, B> {
        // run-time, as in solve_lanes_refine
        assert!(
            T::NJ > 0,
            "FieldSolve::solve_lanes_jet solves jets: a lane type without jet coefficients has no orders"
        );
        let mut x = Fl::<T, B>::zero();
        let mut xs: Vec<Fl<DV<T::S>, B>> = Vec::with_capacity(T::NJ);
        for k in 0..T::NJ {
            let mut r = rhs.coef(k);
            for j in 1..=k {
                r = couple(j, &xs[k - j], r);
            }
            let xk = self.solve_lanes(&r);
            x.set_coef(k, &xk);
            xs.push(xk);
        }
        x
    }

    fn solve_lanes_jet_refine<T: Lane, const B: usize>(
        &self,
        rhs: &Fl<T, B>,
        steps: usize,
        mut couple: impl FnMut(usize, &Fl<QV<T::S>, B>, Fl<QV<T::S>, B>) -> Fl<QV<T::S>, B>,
        mut resid0: impl FnMut(&Fl<QV<T::S>, B>, &Fl<QV<T::S>, B>) -> Fl<QV<T::S>, B>,
    ) -> Fl<T, B> {
        assert!(
            T::NJ > 0,
            "FieldSolve::solve_lanes_jet_refine solves jets: a lane type without jet coefficients has no orders"
        );
        let mut x = Fl::<T, B>::zero();
        let mut xs: Vec<Fl<QV<T::S>, B>> = Vec::with_capacity(T::NJ);
        for k in 0..T::NJ {
            let mut r = rhs.coef_qd(k);
            for j in 1..=k {
                r = couple(j, &xs[k - j], r);
            }
            let xk = self.solve_lanes_refine(&r, steps, |y| resid0(&r, y));
            x.set_coef_qd(k, &xk);
            xs.push(xk);
        }
        x
    }
}

// ---------------------------------------------------------------------------------------------------------------
// early end of a series for the tangents
// ---------------------------------------------------------------------------------------------------------------

/// Early end of a power series for the tangents of a dual lane type, when they are needed to less precision than the
/// values whose accuracy sets the series' order (the f64 tangents of a Jacobian in f64, or double-double tangents
/// that would otherwise run to the values' order). Call `done(k, &[c_k of each field])` for k = 0, 1, 2, ... in
/// turn, with the coefficients of order k; it returns true once the tangent terms max |c_k| r^k (r the evaluation
/// radius; the maximum over the fields, lanes and tangents given, f64 tangents through `Lane::tan64`, else the hi
/// part of `Lane::tan_k` of each of the `Lane::NTD` tangents (`Lane::tan` where there is none), so a complex tangent
/// (`Dc`) by its real part) of `run` consecutive orders are all at most
/// `tol` times the largest tangent term so far, and k >= kmin. The values are not looked at, so a value lane type
/// never ends early.
pub struct TangentTail {
    rk: f64,
    r: f64,
    big: f64,
    run: usize,
    tol: f64,
    run_len: usize,
    kmin: usize,
}

impl TangentTail {
    pub fn new(r: f64, tol: f64, run: usize, kmin: usize) -> Self {
        TangentTail {
            rk: 1.0,
            r,
            big: 0.0,
            run: 0,
            tol,
            run_len: run,
            kmin,
        }
    }

    /// record the coefficients of order k; true when the series may end after it
    pub fn done<T: Lane, const B: usize>(&mut self, k: usize, f: &[&Fl<T, B>]) -> bool {
        let mut a = 0.0f64;
        for x in f {
            for b in 0..B {
                if T::TAN_F64 {
                    for t in 0..T::NT {
                        a = a.max(x.0[b].tan64(t).abs().hmax());
                    }
                } else {
                    for t in 0..T::NTD.max(1) {
                        a = a.max(x.0[b].tan_k(t).hi.abs().hmax());
                    }
                }
            }
        }
        let t = a * self.rk;
        self.rk *= self.r;
        self.big = self.big.max(t);
        self.run = if t <= self.tol * self.big { self.run + 1 } else { 0 };
        self.big > 0.0 && k >= self.kmin && self.run >= self.run_len
    }
}

#[cfg(test)]
mod sme_tests {
    use super::*;
    use crate::simd::Native;

    struct Rng(u64);
    impl Rng {
        fn next(&mut self) -> u64 {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            self.0
        }
        /// a value with an exponent to +-30, or 0 or -0
        fn val(&mut self) -> f64 {
            match self.next() % 16 {
                0 => 0.0,
                1 => -0.0,
                _ => {
                    let x = (self.next() >> 11) as f64 / (1u64 << 53) as f64 - 0.5;
                    x * 2f64.powi((self.next() % 61) as i32 - 30)
                }
            }
        }
        fn v8(&mut self) -> V8<Native> {
            V8::from_array(std::array::from_fn(|_| self.val()))
        }
    }

    fn dmat<const B: usize>(r: &mut Rng) -> DMat<Native, B> {
        let m = 8 * B;
        let hi: Vec<f64> = (0..m * m).map(|_| r.val()).collect();
        DMat::from_rows(&hi, &vec![0.0; m * m])
    }

    fn field<const N: usize, const B: usize>(r: &mut Rng) -> Fl<Fun<Native, N>, B> {
        Fl(std::array::from_fn(|_| Fun {
            v: r.v8(),
            d: std::array::from_fn(|_| r.v8()),
        }))
    }

    /// D f by `dmat_apply`, formed by SME's outer products wherever they apply: another test may hold SME's seat, so
    /// the product is taken again until SME forms it. Below the threshold, or without SME, SME must not form it.
    fn apply_sme<const N: usize, const B: usize>(
        d: &DMat<Native, B>,
        f: &Fl<Fun<Native, N>, B>,
    ) -> Fl<Fun<Native, N>, B> {
        let nb = if d.uses_halves() { B.div_ceil(2) } else { B };
        let sme = nb >= SME_DMAT_MIN_B && Native::NAME == "neon" && crate::sme::available();
        for _ in 0..100_000 {
            let n = SME_DMAT_PRODUCTS.with(|c| c.get());
            let x = d.apply(f);
            let took = SME_DMAT_PRODUCTS.with(|c| c.get()) > n;
            assert!(sme || !took, "SME formed a product it does not apply to");
            if took == sme {
                return x;
            }
            std::thread::yield_now();
        }
        panic!("SME's seat stayed taken");
    }

    /// the number of entries of `dmat_apply` (SME wherever it applies) whose bits differ from the lanes' fused
    /// multiply-adds; `wrong` perturbs one input of the second
    fn mismatches<const N: usize, const B: usize>(wrong: bool) -> usize {
        let mut r = Rng(0x2545_f491_4f6c_dd1d ^ (N * 1000 + B) as u64);
        let d = dmat::<B>(&mut r);
        let f = field::<N, B>(&mut r);
        let mut g = f;
        if wrong {
            let mut a = g.0[B / 2].d[N - 1].to_array();
            a[3] = a[3] * 3.0 + 1.0;
            g.0[B / 2].d[N - 1] = V8::from_array(a);
        }
        let (x, y) = (apply_sme(&d, &f), Fun::dmat_apply_fma(&d, &g));
        let mut bad = 0;
        for b in 0..B {
            let (xa, ya) = (x.0[b].v.to_array(), y.0[b].v.to_array());
            bad += (0..8).filter(|&l| xa[l].to_bits() != ya[l].to_bits()).count();
            for i in 0..N {
                let (xa, ya) = (x.0[b].d[i].to_array(), y.0[b].d[i].to_array());
                bad += (0..8).filter(|&l| xa[l].to_bits() != ya[l].to_bits()).count();
            }
        }
        bad
    }

    /// the number of entries of the products by a centrosymmetric D's halves (`DMat::use_halves`; SME wherever it
    /// applies) whose bits differ from the halves' products by the lanes' fused multiply-adds; `wrong` perturbs one
    /// input of the second
    fn halves_mismatches<const B: usize>(wrong: bool) -> usize {
        let mut r = Rng(0x9e37_79b9_7f4a_7c15 ^ B as u64);
        let m = 8 * B;
        let mut hi = vec![0.0; m * m];
        for i in 0..m / 2 {
            for j in 0..m {
                let t = r.val();
                hi[i * m + j] = t;
                hi[(m - 1 - i) * m + m - 1 - j] = t;
            }
        }
        let mut d = DMat::<Native, B>::from_rows(&hi, &vec![0.0; m * m]);
        assert_eq!(d.use_halves(), Ok(1.0));
        let f = field::<4, B>(&mut r);
        let mut g = f;
        if wrong {
            let mut a = g.0[B / 2].d[3].to_array();
            a[3] = a[3] * 3.0 + 1.0;
            g.0[B / 2].d[3] = V8::from_array(a);
        }
        let (x, y) = (
            apply_sme(&d, &f),
            Fun::dmat_apply_halves(d.halves.as_ref().unwrap(), &g, false),
        );
        let mut bad = 0;
        for b in 0..B {
            for (xv, yv) in std::iter::once((x.0[b].v, y.0[b].v)).chain(x.0[b].d.into_iter().zip(y.0[b].d)) {
                let (xa, ya) = (xv.to_array(), yv.to_array());
                bad += (0..8).filter(|&l| xa[l].to_bits() != ya[l].to_bits()).count();
            }
        }
        bad
    }

    /// The products by D's halves are the same bits with SME's outer products as with the lanes' fused multiply-adds,
    /// below SME's threshold (halves of 19 blocks) and above it (20, and 21 with the last group of 8 blocks
    /// overlapping).
    #[test]
    fn halves_products_match_the_lanes() {
        assert_eq!(halves_mismatches::<38>(false), 0);
        assert_eq!(halves_mismatches::<40>(false), 0);
        assert_eq!(halves_mismatches::<41>(false), 0);
        assert!(halves_mismatches::<40>(true) > 0, "control: a perturbed input not seen");
    }

    /// The f64 tangent lanes' products are the same bits with SME's outer products as with the lanes' fused
    /// multiply-adds, below SME's threshold, at whole groups of 8 blocks and with the last group overlapping.
    #[test]
    fn fun_products_match_the_lanes() {
        println!("sme: {}", crate::sme::available());
        assert_eq!(mismatches::<4, 4>(false), 0);
        assert_eq!(mismatches::<4, 21>(false), 0);
        assert_eq!(mismatches::<4, 40>(false), 0);
        assert_eq!(mismatches::<1, 48>(false), 0);
        assert_eq!(mismatches::<7, 24>(false), 0);
    }

    /// Control: one input of the reference changed is caught.
    #[test]
    fn control_fun_wrong_input_is_caught() {
        assert!(mismatches::<4, 40>(true) > 0);
    }

    /// microseconds per product of `Fun<4>` (the f64 Jacobian's lanes) on `threads` threads at once, each on its own
    /// field, by `dmat_apply` and by the lanes' fused multiply-adds
    fn time<const B: usize>(threads: usize) -> (f64, f64) {
        let mut r = Rng(7);
        let d = dmat::<B>(&mut r);
        let fs: Vec<_> = (0..threads).map(|_| field::<4, B>(&mut r)).collect();
        let reps = (4_000_000 / (B * B)).max(20);
        let run = |sme: bool| {
            let t0 = std::time::Instant::now();
            std::thread::scope(|s| {
                for f in &fs {
                    let d = &d;
                    s.spawn(move || {
                        let mut x = *f;
                        for _ in 0..reps {
                            let y = if sme { d.apply(&x) } else { Fun::dmat_apply_fma(d, &x) };
                            // keep the values bounded and dependent
                            x.0[0].v = y.0[B - 1].v.mul(V8::splat(2f64.powi(-40)));
                        }
                        std::hint::black_box(x);
                    });
                }
            });
            t0.elapsed().as_secs_f64() * 1e6 / reps as f64
        };
        let (mut a, mut b) = (f64::INFINITY, f64::INFINITY);
        for _ in 0..3 {
            b = b.min(run(false));
            a = a.min(run(true));
        }
        (a, b)
    }

    /// `cargo test --release --lib sme_tests::timing -- --ignored --nocapture`
    #[test]
    #[ignore]
    fn timing() {
        for cap in [1, 2, 3, 4, 8] {
            SME_DMAT_USERS_MAX.store(cap, Ordering::Relaxed);
            for threads in [1, 2, 4, 8] {
                for (m, (a, b)) in [
                    (160, time::<20>(threads)),
                    (192, time::<24>(threads)),
                    (256, time::<32>(threads)),
                    (320, time::<40>(threads)),
                    (384, time::<48>(threads)),
                ] {
                    println!(
                        "SME users at most {cap}, M {m:3}, {threads} threads: dmat_apply {a:7.2} us, fused \
                         multiply-adds {b:7.2} us ({:.2}x)",
                        b / a
                    );
                }
            }
        }
    }
}
