//! The Cauchy sums of a series recurrence whose coefficients are jets formed one jet order at a time, with the terms
//! that are known before the order formed ahead of it.
//!
//! Coefficient k of `sum_i x[i] y[j-i]` has the terms `x[i]_l y[j-i]_(k-l)`, l = 0..=k. The middle ones, 0 < l < k,
//! read only orders below k, which every index has from the passes before. The two edge ones read order k, which the
//! recurrence forms index by index. [`Middles::new`] therefore sums the middle terms of all sums at all indices at
//! once, on threads and as products of series in the index, and [`Middles::sum_at`] adds the edge terms of one sum at
//! one index inside the recurrence. Over the orders of a jet of N coefficients (N - 1)(N - 2) / (N (N + 1)) of the
//! terms are middle ones, 84% at N = 24 and 77% at N = 16.
//!
//! The split is that of relaxed multiplication: J. van der Hoeven, "Relax, but don't be too lazy", J. Symbolic
//! Comput. 34, 479-542 (2002), doi:10.1006/jsco.2002.0562.
use super::{cs_at_cost, cs_at_splits, sums_at_par, Fl, SumAt, CS_AT_PAR_MIN};
use crate::dual::{mutate, Coefs, Lane};
use crate::dv::{DDotAcc, DV};
use crate::ov::{ODotAcc, OV};
use crate::qv::{QDotAcc, QV};
use crate::series::Expansion;
use crate::simd::Simd;
use rayon::prelude::*;

/// One Cauchy sum of a recurrence at every index j, `sum_i (w(i) x[i]) y[j-i]`, for [`Middles::new`]: the terms
/// i = 0..=j that x has, or those the methods leave
pub struct MidSum<'a, T: Lane, const B: usize> {
    x: &'a [Fl<T, B>],
    y: &'a [Fl<T, B>],
    lo: usize,
    skip: usize,
    w: Option<&'a (dyn Fn(usize) -> f64 + Sync)>,
    sq: bool,
}

impl<'a, T: Lane, const B: usize> MidSum<'a, T, B> {
    /// `sum_i x[i] y[j-i]`, i = 0..=j
    pub fn new(x: &'a [Fl<T, B>], y: &'a [Fl<T, B>]) -> Self {
        MidSum {
            x,
            y,
            lo: 0,
            skip: 0,
            w: None,
            sq: false,
        }
    }
    /// `sum_i x[i] x[j-i]`, i = 0..=j, from half its products, to be finished by `SumAt::sq`; `range` and `weighted` do
    /// not apply to it
    pub fn sq(x: &'a [Fl<T, B>]) -> Self {
        MidSum {
            sq: true,
            ..MidSum::new(x, x)
        }
    }
    /// the terms i = lo..=j - skip alone
    pub fn range(self, lo: usize, skip: usize) -> Self {
        debug_assert!(!self.sq, "a square's sum takes no range");
        MidSum { lo, skip, ..self }
    }
    /// each term i weighted by w(i), as `SumAt::weighted`
    pub fn weighted(self, w: &'a (dyn Fn(usize) -> f64 + Sync)) -> Self {
        debug_assert!(!self.sq, "a square's sum takes no weights");
        MidSum { w: Some(w), ..self }
    }
    /// the indices j < n whose terms y has
    fn indices(&self, n: usize) -> usize {
        n.min(self.lo + self.y.len())
    }
    fn shape(&self, n: usize) -> Shape {
        Shape {
            n: self.indices(n),
            lo: self.lo,
            skip: self.skip,
            nx: self.x.len(),
            weighted: self.w.is_some(),
            sq: self.sq,
        }
    }
}

/// what a sum's terms are, to check that `sum_at` is given the sum its middle terms were formed for
struct Shape {
    n: usize,
    lo: usize,
    skip: usize,
    nx: usize,
    weighted: bool,
    sq: bool,
}

impl Shape {
    fn is<T: Lane, const B: usize>(&self, s: &SumAt<'_, T, B>) -> bool {
        if self.sq || s.sq {
            return self.sq && s.sq && s.j < self.n;
        }
        let terms = (s.j + 1).saturating_sub(self.skip).min(self.nx).saturating_sub(self.lo);
        s.j < self.n && self.weighted == s.w.is_some() && s.terms() == terms && (terms == 0 || s.lo == self.lo)
    }
}

/// the open accumulators of the middle terms, n per lane vector and B lane vectors per sum
enum Accs<S: Simd> {
    /// no middle terms: orders 0 and 1, and the lanes without `Lane::coefs`
    None,
    D(Vec<DDotAcc<S>>),
    Q(Vec<QDotAcc<S>>),
    O(Vec<ODotAcc<S>>),
}

/// The middle terms of a recurrence's order-k sums, formed ahead of the order (the module's documentation)
///
/// The sums are those of [`super::cs_range_at`], [`super::cs_w_at`] and [`super::cs_sq_at`] in another order. Each
/// goes through one open accumulator, so it is rounded once, and from `Lane::BLOCK_MIN` indices on the products are
/// `Lane::block_mul`'s, accurate to the lane's precision relative to the sum of the terms' magnitudes. The bits are
/// thus not always the plain sums', but they are the same on every backend and for every number of threads. Orders 0
/// and 1, and every lane but a jet, have no middle terms: `sum_at` is then the plain sum, bit for bit.
///
/// ```
/// use multidouble::dd::DD;
/// use multidouble::dual::Lane;
/// use multidouble::field::{Fl, MidSum, Middles, SumAt};
/// use multidouble::native::OJet;
/// // y' = y^2, y(0) = 1 + h: y = (1 + h) / (1 - (1 + h) x), whose coefficient of x^j is (1 + h)^(j + 1)
/// type F = Fl<OJet<4>, 1>;
/// let n = 20;
/// let y0: F = Fl([OJet::var(DD::ONE)]);
/// let mut y = vec![F::zero(); n + 1];
/// for k in 0..4 {
///     let mid = Middles::new(&[MidSum::sq(&y)], n, k);
///     y[0].copy_at(&y0, k);
///     for j in 0..n {
///         let mut s = F::zero();
///         mid.sum_at(0, SumAt::sq(&mut s, &y, j));
///         let next = s.coef_od(k) / Fl::splat(DD::from_f64((j + 1) as f64));
///         y[j + 1].set_coef_od(k, &next);
///     }
/// }
/// // the coefficient of x^19 h^3 is C(20, 3)
/// assert_eq!(y[19].coef_od(3).get(0).x[0], 1140.0);
/// ```
pub struct Middles<T: Lane, const B: usize> {
    accs: Accs<T::S>,
    shapes: Vec<Shape>,
    n: usize,
    k: usize,
}

/// an expansion lane as a jet's coefficient
trait Coef<S: Simd>: Expansion<S> + Lane<S = S, Acc = <Self as Expansion<S>>::Acc> {
    fn of<T: Lane<S = S>>(x: &T) -> &[Self];
}

macro_rules! coef {
    ($($t:ident, $v:ident;)*) => {$(
        impl<S: Simd> Coef<S> for $t<S> {
            #[inline(always)]
            fn of<T: Lane<S = S>>(x: &T) -> &[Self] {
                match x.coefs() {
                    Coefs::$v(c) => c,
                    _ => unreachable!("one jet type"),
                }
            }
        }
    )*};
}

coef! {
    DV, D;
    QV, Q;
    OV, O;
}

type AccOf<E> = <E as Lane>::Acc;

/// `Lane::block_mul`, or its terms one by one where the lane has no faster product of that length
fn product<S: Simd, E: Coef<S>>(x: &[E], y: &[E], acc: &mut [AccOf<E>]) {
    if x.is_empty() || y.is_empty() {
        return;
    }
    if E::BLOCK_MIN > 0 && x.len().min(y.len()).min(acc.len()) >= E::BLOCK_MIN {
        E::block_mul(x, y, acc);
        return;
    }
    S::vectorize(
        #[inline(always)]
        || {
            for (j, a) in acc.iter_mut().enumerate() {
                for i in j.saturating_sub(y.len() - 1)..x.len().min(j + 1) {
                    E::acc_prod(a, &x[i], &y[j - i]);
                }
            }
        },
    )
}

/// The middle terms of lane vector b of a sum at every index j < acc.len() into acc\[j\], the products of the orders
/// l and k - l in turn; of a square's, half its sum, each two equal products formed once
fn middles_lane<E: Coef<T::S>, T: Lane, const B: usize>(
    s: &MidSum<'_, T, B>,
    b: usize,
    k: usize,
    acc: &mut [AccOf<E>],
) {
    let first = s.lo + s.skip;
    if acc.len() <= first || s.lo >= s.x.len() {
        return;
    }
    let len = acc.len() - first;
    let xs = &s.x[s.lo..s.x.len().min(s.lo + len)];
    let ys = &s.y[s.skip..s.y.len().min(s.skip + len)];
    let (mut p, mut q) = (Vec::with_capacity(xs.len()), Vec::with_capacity(ys.len()));
    let l0 = 1 + mutate::on(mutate::JET_MIDDLE) as usize;
    let l1 = if s.sq { k / 2 + 1 } else { k };
    for l in l0..l1 {
        let single = s.sq && 2 * l == k;
        p.clear();
        p.extend(xs.iter().enumerate().map(|(i, x)| {
            let c = E::of(&x.0[b])[l];
            match s.w.map(|w| w(s.lo + i)) {
                Some(w) if w != 1.0 => c.mulf(w),
                _ if single => c.mul_pwr2(0.5),
                _ => c,
            }
        }));
        q.clear();
        q.extend(ys.iter().map(|y| E::of(&y.0[b])[k - l]));
        product::<T::S, E>(&p, &q, &mut acc[first..]);
    }
}

/// every sum's middle terms, one task of rayon's current pool per lane vector of each sum when they are long enough
fn middles<E: Coef<T::S>, T: Lane, const B: usize>(sums: &[MidSum<'_, T, B>], n: usize, k: usize) -> Vec<AccOf<E>> {
    let mut accs = vec![E::acc_zero(); sums.len() * B * n];
    let one = |(t, acc): (usize, &mut [AccOf<E>])| {
        let s = &sums[t / B];
        middles_lane::<E, T, B>(s, t % B, k, &mut acc[..s.indices(n)]);
    };
    // selected per thread, so a control's mutation keeps to the calling one
    let serial = mutate::on(mutate::JET_MIDDLE);
    if !serial && sums.len() * n * n / 2 * (k - 1) * cs_at_cost::<T>() >= CS_AT_PAR_MIN {
        accs.par_chunks_mut(n).enumerate().for_each(one);
    } else {
        accs.chunks_mut(n).enumerate().for_each(one);
    }
    accs
}

/// Lane vector b of a sum: its middle terms' accumulator and the terms with order k of x or of y. A square is summed
/// by halves and doubled at the end, so that no factor of a product is doubled near the top of the range.
fn edges<E: Coef<T::S>, T: Lane, const B: usize>(s: &SumAt<'_, T, B>, b: usize, k: usize, mid: &AccOf<E>) -> E {
    T::S::vectorize(
        #[inline(always)]
        || {
            let mut acc = *mid;
            let (x, y) = (|i: usize| E::of(&s.x[i].0[b]), |i: usize| E::of(&s.y[i].0[b]));
            if s.sq {
                for i in 0..=s.j {
                    E::acc_prod(&mut acc, &x(i)[0], &x(s.j - i)[k]);
                }
            } else if s.terms() > 0 {
                for i in s.lo..=s.hi {
                    let (xi, yi) = (x(i), y(s.j - i));
                    match s.w {
                        Some(w) => {
                            E::acc_prod(&mut acc, &xi[0].mulf(w(i)), &yi[k]);
                            E::acc_prod(&mut acc, &xi[k].mulf(w(i)), &yi[0]);
                        }
                        None => {
                            E::acc_prod(&mut acc, &xi[0], &yi[k]);
                            E::acc_prod(&mut acc, &xi[k], &yi[0]);
                        }
                    }
                }
            }
            let v = E::acc_fin(&acc);
            if s.sq {
                v.mul_pwr2(2.0)
            } else {
                v
            }
        },
    )
}

/// the sum's lane vectors by `edges`, on threads when it is long enough
fn finish<E: Coef<T::S>, T: Lane, const B: usize>(
    s: &SumAt<'_, T, B>,
    k: usize,
    mids: impl Fn(usize) -> AccOf<E> + Sync,
) -> [E; B] {
    let mut out = [<E as Expansion<T::S>>::acc_fin(&E::acc_zero()); B];
    if cs_at_splits::<T>(s.terms(), 1) {
        out.par_iter_mut()
            .enumerate()
            .for_each(|(b, o)| *o = edges::<E, T, B>(s, b, k, &mids(b)));
    } else {
        for (b, o) in out.iter_mut().enumerate() {
            *o = edges::<E, T, B>(s, b, k, &mids(b));
        }
    }
    out
}

impl<T: Lane, const B: usize> Middles<T, B> {
    /// The middle terms of coefficient k of every sum at the indices j < n, from the orders below k of the series, which
    /// must hold them at every index already. A sum whose y ends before index n - 1 - lo is formed for the indices
    /// that y reaches.
    pub fn new(sums: &[MidSum<'_, T, B>], n: usize, k: usize) -> Self {
        let mut lanes = sums.iter().flat_map(|s| s.x.first()).flat_map(|x| x.0.first());
        let accs = match lanes.next().map(|x| x.coefs()) {
            _ if k < 2 || n == 0 => Accs::None,
            Some(Coefs::D(_)) => Accs::D(middles::<DV<T::S>, T, B>(sums, n, k)),
            Some(Coefs::Q(_)) => Accs::Q(middles::<QV<T::S>, T, B>(sums, n, k)),
            Some(Coefs::O(_)) => Accs::O(middles::<OV<T::S>, T, B>(sums, n, k)),
            Some(Coefs::None) | None => Accs::None,
        };
        Middles {
            accs,
            shapes: sums.iter().map(|s| s.shape(n)).collect(),
            n,
            k,
        }
    }

    /// Coefficient k of sum s of `new`'s at one index into coefficient k of its output, the others unchanged: the
    /// middle terms formed ahead and the terms of order k that `sum`'s series hold now. `sum` must have the terms the
    /// middle ones were formed for, the range of `MidSum::range` at its index (of x's length at most), and panics
    /// otherwise.
    pub fn sum_at(&self, s: usize, sum: SumAt<'_, T, B>) {
        assert!(
            self.shapes[s].is(&sum),
            "Middles::sum_at: sum {s} at index {} has other terms than its middle ones",
            sum.j
        );
        let (k, j, n) = (self.k, sum.j, self.n);
        let at = |b: usize| (s * B + b) * n + j;
        match &self.accs {
            Accs::None => sums_at_par(vec![sum], k),
            Accs::D(a) => {
                let v = finish::<DV<T::S>, T, B>(&sum, k, |b| a[at(b)]);
                sum.out.0.iter_mut().zip(v).for_each(|(o, v)| o.set_coef(k, v));
            }
            Accs::Q(a) => {
                let v = finish::<QV<T::S>, T, B>(&sum, k, |b| a[at(b)]);
                sum.out.0.iter_mut().zip(v).for_each(|(o, v)| o.set_coef_qd(k, v));
            }
            Accs::O(a) => {
                let v = finish::<OV<T::S>, T, B>(&sum, k, |b| a[at(b)]);
                sum.out.0.iter_mut().zip(v).for_each(|(o, v)| o.set_coef_od(k, v));
            }
        }
    }
}
