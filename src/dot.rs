//! Double-double dot products, matrix-vector products and matrix products of (hi, lo) slices, 8 lanes at a time on the
//! best SIMD backend, the same bits on every backend. By default each sum is rounded once to double-double, every
//! product's parts kept, and `dd_matmul` forms its sums by Ozaki scheme II from `OZAKI_MIN` up (`crate::ozaki`). With
//! `fast`, in about 40% of the time, each lane sums its products by `DDotAcc` and the lanes are added in double-double.
//! The Python package's `dd_dot`, `dd_matvec` and `dd_matmul` are these.
use crate::dd::{self, DD};
use crate::dv::{self, DDotAcc, DV};
use crate::ozaki::Dd;
use crate::simd::{self, Kernel, Simd};
use crate::v8::{M8, V8};

/// sum_i x_i y_i for double-double vectors x and y of one length, each as (hi, lo) slices, 8 lanes at a time on the
/// best SIMD backend, the same bits on every backend, barring underflow and overflow. By default every product's
/// parts are kept: the sum is within about 2^-142 sum |x_i y_i| for normalized pairs before its one rounding to
/// double-double, hi the float nearest it and lo the float nearest the rest, ties to even. With fast, in about 40% of
/// the time: each lane sums its products with an error-free sum of their leading parts and the rest in f64, in runs
/// of 8 steps whose sums it adds to a total of three floats by error-free sums but the last, then the 8 lane totals
/// are added in double-double, within about (min(n, 64) / 8 + 13 + n^3 2^-71 / 3) u^2 of sum |x_i y_i|, u^2 =
/// 2^-106, the last term below 1 up to n = 2^24.
///
/// Panics unless the four slices have one length.
pub fn dd_dot(x: (&[f64], &[f64]), y: (&[f64], &[f64]), fast: bool) -> DD {
    let n = x.0.len();
    assert!(
        x.1.len() == n && y.0.len() == n && y.1.len() == n,
        "dd_dot: x and y must have one length in both parts"
    );
    simd::dispatch(DotOf { x, y, fast })
}

/// A v for A (n, m) row-major and v of length m, each as (hi, lo) slices: the (hi, lo) of A v, of length n, the same
/// bits on every backend, barring underflow and overflow. By default each row is `dd_dot`'s sum rounded once to
/// double-double, but summed in its own lane of `ExactRows` (on A^T, v the one row of X), so row i is
/// `dd_matmul(A, B)[i, j]` for B[:, j] = v. With fast, each row is `dd_dot` with fast, within about (min(m, 64) / 8 +
/// 13 + m^3 2^-71 / 3) u^2 of sum_j |a_ij v_j|, u^2 = 2^-106.
///
/// Panics unless A's parts have n m entries each and v's m.
pub fn dd_matvec(n: usize, m: usize, a: (&[f64], &[f64]), v: (&[f64], &[f64]), fast: bool) -> (Vec<f64>, Vec<f64>) {
    let nm = n.checked_mul(m);
    assert!(
        nm == Some(a.0.len()) && nm == Some(a.1.len()) && v.0.len() == m && v.1.len() == m,
        "dd_matvec: A must have n m entries and v m in both parts"
    );
    simd::dispatch(MatVecOf { n, m, a, v, fast })
}

/// A B for A (n, m) and B (m, k) row-major, each as (hi, lo) slices: the (hi, lo) of A B, (n, k) row-major, the same
/// bits on every backend, barring underflow and overflow.
///
/// By default each entry is a sum rounded once to double-double, hi the float nearest it and lo the float nearest the
/// rest. From n, m and k of `OZAKI_MIN` up (and m up to 3872) the sums are Ozaki scheme II's (`crate::ozaki`): each row
/// of A and column of B scaled to integers below 2^186, their products formed exactly from residues modulo 18 primes. A
/// sum then errs by at most about 2^-174.7 sum_l |a_il b_lj| before the rounding; an entry whose bound could be larger
/// (a row or column spanning many binades) or that cancels to exactly zero takes `dd_dot`'s sum instead. Other products
/// take `dd_dot`'s sums, within about 2^-142 sum_l |a_il b_lj| for normalized pairs, by `ExactRows` on B^T and A^T,
/// which gives C^T, so their column j is bitwise `dd_matvec(A, B[:, j])`. The two give the same double-double but where
/// a sum lies within about 2^-142 sum_l |a_il b_lj| of a midpoint of the rounding.
///
/// With fast, each entry is `dd_dot` with fast of a row of A and a column of B, column j bitwise `dd_matvec(A, B[:,
/// j])` with fast, within about (min(m, 64) / 8 + 13 + m^3 2^-71 / 3) u^2 of sum_l |a_il b_lj|, u^2 = 2^-106.
///
/// Panics unless A's parts have n m entries each and B's m k.
pub fn dd_matmul(
    n: usize,
    m: usize,
    k: usize,
    a: (&[f64], &[f64]),
    b: (&[f64], &[f64]),
    fast: bool,
) -> (Vec<f64>, Vec<f64>) {
    let (nm, mk) = (n.checked_mul(m), m.checked_mul(k));
    assert!(
        nm == Some(a.0.len()) && nm == Some(a.1.len()) && mk == Some(b.0.len()) && mk == Some(b.1.len()),
        "dd_matmul: A must have n m entries and B m k in both parts"
    );
    assert!(n.checked_mul(k).is_some(), "dd_matmul: n k overflows");
    let way = if fast { Way::Fast } else { Way::Auto };
    simd::dispatch(MatMulOf { n, m, k, a, b, way })
}

/// The smallest n, m and k whose default products `dd_matmul` forms by Ozaki scheme II
pub const OZAKI_MIN: usize = 128;

/// How `MatMulOf` forms its products: the tests force each way, and break the Ozaki one for their controls.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Way {
    /// `dd_dot` with fast
    Fast,
    /// the default: `Ozaki` without sme where `by_ozaki`, else `Exact`
    Auto,
    /// `dd_dot`'s sums by `ExactRows`
    Exact,
    /// Ozaki scheme II, on SME's outer products where sme and the CPU has them; drop_last zeroes the CRT's last
    /// residue and no_fallback keeps the flagged entries' products
    Ozaki {
        sme: bool,
        drop_last: bool,
        no_fallback: bool,
    },
}

/// whether `Way::Auto` takes Ozaki scheme II for A (n, m) by B (m, k): from `OZAKI_MIN` up, and while a panel of B's
/// columns holds 64 of them (m up to 3872), as forming a row of A's residues again for each panel costs about as much
/// as its products with 24 columns
fn by_ozaki(n: usize, m: usize, k: usize) -> bool {
    n.min(m).min(k) >= OZAKI_MIN && panel(m) >= 64
}

/// the columns of B in a panel of `ozaki_matmul` for an inner dimension m: as many as `PANEL_BYTES` holds of their
/// data and, on SME, their residues once more, 8 at least, in multiples of 8
fn panel(m: usize) -> usize {
    (PANEL_BYTES / (2 * 8 * Dd::u_len(m.next_multiple_of(8))))
        .max(8)
        .next_multiple_of(8)
}

/// `dd_dot` on the backend S
#[derive(Clone, Copy)]
struct DotOf<'a> {
    x: (&'a [f64], &'a [f64]),
    y: (&'a [f64], &'a [f64]),
    fast: bool,
}

impl Kernel for DotOf<'_> {
    type Output = DD;
    #[inline(always)]
    fn run<S: Simd>(self) -> DD {
        let (x, y) = (self.x, self.y);
        if self.fast {
            Dot { x, y }.run::<S>()
        } else {
            ExactDot { x, y }.run::<S>()
        }
    }
}

/// `dd_matvec` on the backend S
#[derive(Clone, Copy)]
struct MatVecOf<'a> {
    n: usize,
    m: usize,
    a: (&'a [f64], &'a [f64]),
    v: (&'a [f64], &'a [f64]),
    fast: bool,
}

impl Kernel for MatVecOf<'_> {
    type Output = (Vec<f64>, Vec<f64>);
    #[inline(always)]
    fn run<S: Simd>(self) -> (Vec<f64>, Vec<f64>) {
        let MatVecOf { n, m, a, v, fast } = self;
        let (mut oh, mut ol) = (vec![0.0; n], vec![0.0; n]);
        if fast {
            MatVec {
                m,
                a,
                v,
                out: (&mut oh, &mut ol),
            }
            .run::<S>();
        } else {
            let (th, tl) = (transposed(a.0, n, m), transposed(a.1, n, m));
            ExactRows {
                m,
                cols: n,
                x: v,
                y: (&th, &tl),
                out: (&mut oh, &mut ol),
            }
            .run::<S>();
        }
        (oh, ol)
    }
}

/// `dd_matmul` on the backend S
#[derive(Clone, Copy)]
struct MatMulOf<'a> {
    n: usize,
    m: usize,
    k: usize,
    a: (&'a [f64], &'a [f64]),
    b: (&'a [f64], &'a [f64]),
    way: Way,
}

impl Kernel for MatMulOf<'_> {
    type Output = (Vec<f64>, Vec<f64>);
    #[inline(always)]
    fn run<S: Simd>(self) -> (Vec<f64>, Vec<f64>) {
        let MatMulOf { n, m, k, a, b, way } = self;
        let (mut oh, mut ol) = (vec![0.0; n * k], vec![0.0; n * k]);
        // B's columns, each contiguous
        let (bth, btl) = (transposed(b.0, m, k), transposed(b.1, m, k));
        let way = match way {
            // Not on SME: on an Apple M5 its products at n = 256 and 512 took 11% to 12% more time than the backend's
            // with the other cores idle, and 16% to 22% less only beside a busy one.
            Way::Auto if by_ozaki(n, m, k) => Way::Ozaki {
                sme: false,
                drop_last: false,
                no_fallback: false,
            },
            Way::Auto => Way::Exact,
            w => w,
        };
        if let Way::Ozaki {
            sme,
            drop_last,
            no_fallback,
        } = way
        {
            let ctl = OzakiCtl {
                sme,
                drop_last,
                no_fallback,
            };
            ozaki_matmul::<S>(n, m, k, a, (&bth, &btl), ctl, (&mut oh, &mut ol));
            (oh, ol)
        } else if way == Way::Fast {
            MatMul {
                m,
                k,
                a,
                bt: (&bth, &btl),
                out: (&mut oh, &mut ol),
            }
            .run::<S>();
            (oh, ol)
        } else {
            // C^T = B^T A^T, row j of it column j of C
            let (ath, atl) = (transposed(a.0, n, m), transposed(a.1, n, m));
            ExactRows {
                m,
                cols: n,
                x: (&bth, &btl),
                y: (&ath, &atl),
                out: (&mut oh, &mut ol),
            }
            .run::<S>();
            (transposed(&oh, k, n), transposed(&ol, k, n))
        }
    }
}

/// The controls of `ozaki_matmul` (`Way::Ozaki`)
#[derive(Clone, Copy)]
struct OzakiCtl {
    sme: bool,
    drop_last: bool,
    no_fallback: bool,
}

/// the memory, in bytes, that a panel of B's columns takes at most in `ozaki_matmul`, beyond 8 columns
const PANEL_BYTES: usize = 64 << 20;

/// A B into out (row-major (n, k)) by Ozaki scheme II in the double-double format (`crate::ozaki::Dd`), from A (n,
/// m) row-major and B's columns bt (row j of B^T column j of B), m <= 2^16. B's columns go in panels (`panel`), each
/// against every 8-row block of A, whose data are formed for each panel; the inner dimension is padded with zeros to
/// a multiple of 8, and the rows past n with zero rows. The flagged entries take `dd_dot`'s sums, each in its own lane
/// of `ExactRows` as the exact product forms it.
#[inline(always)]
fn ozaki_matmul<S: Simd>(
    n: usize,
    m: usize,
    k: usize,
    a: (&[f64], &[f64]),
    bt: (&[f64], &[f64]),
    ctl: OzakiCtl,
    out: (&mut [f64], &mut [f64]),
) {
    assert!(
        m <= <Dd as crate::ozaki::Params<2, 18, 8, 20, 5>>::KCRT,
        "dd_matmul: Ozaki takes m up to 2^16"
    );
    let (mp, panel) = (m.next_multiple_of(8), panel(m));
    let qu = Dd::u_len(mp);
    // the entries of x from i on, zero from end
    let load = |x: &[f64], i: usize, end: usize| -> V8<S> {
        V8::from_array(std::array::from_fn(|r| if i + r < end { x[i + r] } else { 0.0 }))
    };
    // 8-row block rb of A's (hi, lo) at column h, zero past its last row and column
    let block = |rb: usize, o: &mut [f64]| {
        let x = |h: usize| -> [V8<S>; 2] {
            let part = |p: &[f64]| {
                V8::from_array(std::array::from_fn(|r| {
                    let i = 8 * rb + r;
                    if i < n && h < m {
                        p[i * m + h]
                    } else {
                        0.0
                    }
                }))
            };
            [part(a.0), part(a.1)]
        };
        Dd::residues_l::<S>(mp, x, o);
    };
    let mut br = vec![0.0; panel.min(k) * qu];
    let mut flagged = Vec::new();
    for j0 in (0..k).step_by(panel) {
        let w = panel.min(k - j0);
        for (t, c) in br[..w * qu].chunks_exact_mut(qu).enumerate() {
            let row = (j0 + t) * m;
            let x = |blk: usize| [load(bt.0, row + 8 * blk, row + m), load(bt.1, row + 8 * blk, row + m)];
            Dd::residues_u::<S>(mp, x, c);
        }
        let cols: Vec<&[f64]> = br[..w * qu].chunks_exact(qu).collect();
        let put = |t: usize, rb: usize, p: [V8<S>; 2], f: M8<S>| {
            let (h, l, fl, j) = (p[0].to_array(), p[1].to_array(), f.bits(), j0 + t);
            for r in 0..8.min(n - 8 * rb) {
                let i = 8 * rb + r;
                if fl >> r & 1 == 1 && !ctl.no_fallback {
                    flagged.push((i, j));
                } else {
                    (out.0[i * k + j], out.1[i * k + j]) = (h[r], l[r]);
                }
            }
        };
        Dd::all_products::<S>(ctl.sme, mp, n.div_ceil(8), block, &cols, ctl.drop_last, put);
    }
    for (i, j) in flagged {
        let (mut h, mut l) = ([0.0], [0.0]);
        ExactRows {
            m,
            cols: 1,
            x: (&bt.0[j * m..(j + 1) * m], &bt.1[j * m..(j + 1) * m]),
            y: (&a.0[i * m..(i + 1) * m], &a.1[i * m..(i + 1) * m]),
            out: (&mut h, &mut l),
        }
        .run::<S>();
        (out.0[i * k + j], out.1[i * k + j]) = (h[0], l[0]);
    }
}

/// sum_i x_i y_i in double-double: 8 lanes at a time with `DDotAcc` on the backend S (the last
/// block padded with zeros, whose products add nothing), each run of `DOT_RUN` lane steps folded
/// into a `DotTotal` per lane, then the 8 lane totals rounded to double-double and added in
/// double-double in lane order, so the result is bitwise the same on every backend
struct Dot<'a> {
    x: (&'a [f64], &'a [f64]),
    y: (&'a [f64], &'a [f64]),
}

/// Lane steps of `DDotAcc` per run of `dot_on`. Its float64 sum of error terms errs by about the
/// step count times u^2 times the lane's partial sum, so the runs are short and each run's sum
/// goes to the lane's `DotTotal`.
const DOT_RUN: usize = 8;

/// A lane total of `dot_on`, s + eh + el: each run's sum is added to s by an error-free sum whose
/// error goes to eh the same way, and eh's errors go to el in float64. A fold so loses about u^3 of
/// the total where a double-double add would lose u^2.
#[derive(Clone, Copy)]
struct DotTotal<S: Simd> {
    s: V8<S>,
    eh: V8<S>,
    el: V8<S>,
}

impl<S: Simd> DotTotal<S> {
    #[inline(always)]
    fn zero() -> Self {
        DotTotal {
            s: V8::zero(),
            eh: V8::zero(),
            el: V8::zero(),
        }
    }
    /// self + v
    #[inline(always)]
    fn add(&mut self, v: DV<S>) {
        let (s, t) = dv::two_sum(self.s, v.hi);
        let (eh, a) = dv::two_sum(self.eh, t);
        let (eh, b) = dv::two_sum(eh, v.lo);
        *self = DotTotal {
            s,
            eh,
            el: self.el.add(a.add(b)),
        };
    }
    /// s + eh + el rounded to double-double
    #[inline(always)]
    fn finish(self) -> DV<S> {
        let (h, l) = dv::two_sum(self.s, self.eh);
        let (hi, lo) = dv::two_sum(h, l.add(self.el));
        DV { hi, lo }
    }
}

/// elements i..i + 8 of a double-double array, padded with zeros past its end
#[inline(always)]
fn load_block<S: Simd>(x: (&[f64], &[f64]), i: usize) -> DV<S> {
    if i + 8 <= x.0.len() {
        DV::load(&x.0[i..i + 8], &x.1[i..i + 8])
    } else {
        let pad = |a: &[f64]| -> [f64; 8] { std::array::from_fn(|r| a.get(i + r).copied().unwrap_or(0.0)) };
        DV::load(&pad(x.0), &pad(x.1))
    }
}

/// the dot product of `Dot` on the backend S
#[inline(always)]
fn dot_on<S: Simd>(x: (&[f64], &[f64]), y: (&[f64], &[f64])) -> DD {
    let n = x.0.len();
    let mut tot = DotTotal::<S>::zero();
    let mut acc = DDotAcc::<S>::zero();
    for k in 0..n.div_ceil(8) {
        if k % DOT_RUN == 0 && k > 0 {
            tot.add(acc.finish());
            acc = DDotAcc::zero();
        }
        acc = acc.add_prod(load_block(x, 8 * k), load_block(y, 8 * k));
    }
    tot.add(acc.finish());
    let v = tot.finish();
    let mut sum = DD::ZERO;
    for j in 0..8 {
        sum = sum + v.lane(j);
    }
    sum
}

impl Kernel for Dot<'_> {
    type Output = DD;
    #[inline(always)]
    fn run<S: Simd>(self) -> DD {
        dot_on::<S>(self.x, self.y)
    }
}

/// Lane steps of `exact_step` per run, each run's sums then going to an `ExactTotal`. A run's float64 sum of error
/// terms errs by about (2 R^3 + 13 R^2) u^3 of the run's sum of |x_i y_i| for R steps, u = 2^-53: 2^-142.6 here.
const EXACT_RUN: usize = 32;

/// s + m + l + a b, a b's parts on three levels: its leading product to s by an error-free sum whose error goes to
/// m, that product's error and the high parts times the low ones to m the same way, the errors of those and the low
/// parts' product to l in float64. Only l's roundings lose anything.
#[inline(always)]
fn exact_step<S: Simd>(s: V8<S>, m: V8<S>, l: V8<S>, a: DV<S>, b: DV<S>) -> (V8<S>, V8<S>, V8<S>) {
    let (p, e1) = dv::two_prod(a.hi, b.hi);
    let (q2, e2) = dv::two_prod(a.hi, b.lo);
    let (q3, e3) = dv::two_prod(a.lo, b.hi);
    let r = a.lo.fma(b.lo, e2.add(e3));
    let (s, t) = dv::two_sum(s, p);
    let (m, u1) = dv::two_sum(m, t);
    let (m, u2) = dv::two_sum(m, e1);
    let (m, u3) = dv::two_sum(m, q2);
    let (m, u4) = dv::two_sum(m, q3);
    (s, m, l.add(u1.add(u2).add(u3.add(u4)).add(r)))
}

/// A lane total of the exact kernels, t0 + t1 + t2 + t3: a run's s, m and l go to t0, t1 and t2 by error-free sums
/// whose errors go one level down, and t2's to t3 in float64, which so loses about u^4 of the total.
#[derive(Clone, Copy)]
struct ExactTotal<S: Simd> {
    t0: V8<S>,
    t1: V8<S>,
    t2: V8<S>,
    t3: V8<S>,
}

impl<S: Simd> ExactTotal<S> {
    #[inline(always)]
    fn zero() -> Self {
        ExactTotal {
            t0: V8::zero(),
            t1: V8::zero(),
            t2: V8::zero(),
            t3: V8::zero(),
        }
    }
    /// self + s + m + l
    #[inline(always)]
    fn add(&mut self, s: V8<S>, m: V8<S>, l: V8<S>) {
        let (t0, a) = dv::two_sum(self.t0, s);
        let (t1, b) = dv::two_sum(self.t1, a);
        let (t1, c) = dv::two_sum(t1, m);
        let (t2, d) = dv::two_sum(self.t2, b);
        let (t2, e) = dv::two_sum(t2, c);
        let (t2, f) = dv::two_sum(t2, l);
        *self = ExactTotal {
            t0,
            t1,
            t2,
            t3: self.t3.add(d.add(e).add(f)),
        };
    }
    /// each lane's total rounded to double-double by `nearest_dd`
    #[inline(always)]
    fn finish(self) -> [DD; 8] {
        let (a0, a1, a2, a3) = (
            self.t0.to_array(),
            self.t1.to_array(),
            self.t2.to_array(),
            self.t3.to_array(),
        );
        std::array::from_fn(|j| nearest_dd([a0[j], a1[j], a2[j], a3[j]]))
    }
}

/// A sum of floats held exactly, as Shewchuk's expansions hold it (Adaptive precision floating-point arithmetic,
/// Discrete Comput. Geom. 18 (1997) 305): parts that do not overlap, in increasing magnitude, zeros dropped. Its sign
/// is its largest part's.
#[derive(Clone, Copy)]
struct Expansion {
    p: [f64; 8],
    n: usize,
}

impl Expansion {
    const ZERO: Expansion = Expansion { p: [0.0; 8], n: 0 };

    /// self + b, exactly (Shewchuk's GROW-EXPANSION with zero elimination; one part more at most)
    fn add(self, b: f64) -> Expansion {
        let mut out = Expansion::ZERO;
        let mut q = b;
        for &h in &self.p[..self.n] {
            let (s, e) = dd::two_sum(q, h);
            if e != 0.0 {
                out.p[out.n] = e;
                out.n += 1;
            }
            q = s;
        }
        if q != 0.0 {
            out.p[out.n] = q;
            out.n += 1;
        }
        out
    }

    /// -1, 0 or 1
    fn sign(self) -> f64 {
        if self.n == 0 {
            0.0
        } else {
            self.p[self.n - 1].signum()
        }
    }

    /// the float nearest the sum, ties to even: from an estimate refined once, each candidate c is kept when the
    /// sum lies within half the gap to c's neighbor on the sum's side, decided exactly by the sign of 2 (sum - c) -
    /// gap
    fn nearest(self) -> f64 {
        let approx = |e: Expansion| e.p[..e.n].iter().sum::<f64>();
        let c0 = approx(self);
        let mut c = c0 + approx(self.add(-c0));
        // the refined estimate is within one float of the sum, so that this ends in two rounds at most
        for _ in 0..4 {
            let r = self.add(-c);
            let s = r.sign();
            if s == 0.0 {
                break;
            }
            let next = if s > 0.0 { c.next_up() } else { c.next_down() };
            let mut twice = r;
            twice.p.iter_mut().for_each(|x| *x *= 2.0);
            let past = twice.add(c - next).sign() * s;
            if past < 0.0 {
                break;
            }
            if past == 0.0 {
                return if c.to_bits() & 1 == 0 { c } else { next };
            }
            c = next;
        }
        c
    }
}

/// the sum t0 + t1 + t2 + t3 rounded to double-double: hi the float nearest it and lo the float nearest the rest,
/// each with ties to even, from the sum held exactly (`Expansion`). A total that is not finite, or whose hi
/// overflows, gives the plain sum's error-free split.
pub(crate) fn nearest_dd(t: [f64; 4]) -> DD {
    // the usual case, the plain split hi + x with the rest y (and y's rounding, at most 2^-53 of it): kept where
    // |x| + |y| is below half the gap from hi to its nearer neighbor and |y| below half x's, so that hi and x are the
    // nearest
    let (hi, e) = dd::two_sum(t[0], t[1]);
    let (s, e2) = dd::two_sum(t[2], t[3]);
    let (x, e3) = dd::two_sum(e, s);
    let y = e3 + e2;
    // half that gap less 2^-50 of it, which covers the rounding of the tests (0 below the normal range, NaN for a
    // total that is not finite, both failing them)
    let room = |v: f64| (v.next_up() - v).min(v - v.next_down()) * (0.5 - 0.5 / (1u64 << 50) as f64);
    if x.abs() + y.abs() < room(hi) && y.abs() < room(x) {
        return DD { hi, lo: x };
    }
    let plain = || {
        let (h, e) = dd::two_sum(t[0], t[1]);
        let (hi, lo) = dd::two_sum(h, e + (t[2] + t[3]));
        DD { hi, lo }
    };
    if !t.iter().all(|x| x.is_finite()) {
        return plain();
    }
    let v = t.iter().fold(Expansion::ZERO, |v, &x| v.add(x));
    let hi = v.nearest();
    if !hi.is_finite() {
        return plain();
    }
    DD {
        hi,
        lo: v.add(-hi).nearest(),
    }
}

/// the 8 lanes of an `ExactTotal` added in lane order by the same error-free sums, then rounded to double-double by
/// `nearest_dd`
#[inline(always)]
fn exact_lanes<S: Simd>(t: ExactTotal<S>) -> DD {
    let (a0, a1, a2, a3) = (t.t0.to_array(), t.t1.to_array(), t.t2.to_array(), t.t3.to_array());
    let (mut t0, mut t1, mut t2, mut t3) = (0.0, 0.0, 0.0, 0.0);
    for j in 0..8 {
        let (x0, a) = dd::two_sum(t0, a0[j]);
        let (x1, b) = dd::two_sum(t1, a);
        let (x1, c) = dd::two_sum(x1, a1[j]);
        let (x2, d) = dd::two_sum(t2, b);
        let (x2, e) = dd::two_sum(x2, c);
        let (x2, f) = dd::two_sum(x2, a2[j]);
        (t0, t1, t2) = (x0, x1, x2);
        t3 += d + e + f + a3[j];
    }
    nearest_dd([t0, t1, t2, t3])
}

/// sum_i x_i y_i to within about 2^-142 sum |x_i y_i| for normalized pairs, then rounded to double-double: `exact_step`
/// 8 lanes at a time on the backend S (the last block padded with zeros), each run of `EXACT_RUN` lane steps to the
/// lane's `ExactTotal`, the lanes then added in lane order (`exact_lanes`), so bitwise the same on every backend
struct ExactDot<'a> {
    x: (&'a [f64], &'a [f64]),
    y: (&'a [f64], &'a [f64]),
}

impl Kernel for ExactDot<'_> {
    type Output = DD;
    #[inline(always)]
    fn run<S: Simd>(self) -> DD {
        let n = self.x.0.len();
        let mut tot = ExactTotal::<S>::zero();
        let (mut s, mut m, mut l) = (V8::zero(), V8::zero(), V8::zero());
        for k in 0..n.div_ceil(8) {
            if k % EXACT_RUN == 0 && k > 0 {
                tot.add(s, m, l);
                (s, m, l) = (V8::zero(), V8::zero(), V8::zero());
            }
            (s, m, l) = exact_step(s, m, l, load_block(self.x, 8 * k), load_block(self.y, 8 * k));
        }
        tot.add(s, m, l);
        exact_lanes(tot)
    }
}

/// out_rc = sum_k x_rk y_kc for X (rows, m) and Y (m, cols), all row-major, each entry as `ExactDot` sums but in
/// its own lane: 8 columns at a time on the backend S (the last block padded with zeros), x_rk broadcast and row k
/// of Y loaded, each run of `EXACT_RUN` steps to the lanes' `ExactTotal`, each lane then rounded to double-double.
/// An entry so depends only on row r of X and column c of Y, bitwise the same on every backend.
struct ExactRows<'a> {
    m: usize,
    cols: usize,
    x: (&'a [f64], &'a [f64]),
    y: (&'a [f64], &'a [f64]),
    out: (&'a mut [f64], &'a mut [f64]),
}

impl Kernel for ExactRows<'_> {
    type Output = ();
    #[inline(always)]
    fn run<S: Simd>(self) {
        let ExactRows { m, cols, x, y, out } = self;
        let rows = out.0.len().checked_div(cols).unwrap_or(0);
        // a block of columns of Y stays in cache while the rows of X go by
        for c in (0..cols).step_by(8) {
            let w = (cols - c).min(8);
            for r in 0..rows {
                let mut tot = ExactTotal::<S>::zero();
                let (mut s, mut mm, mut l) = (V8::zero(), V8::zero(), V8::zero());
                for k in 0..m {
                    if k % EXACT_RUN == 0 && k > 0 {
                        tot.add(s, mm, l);
                        (s, mm, l) = (V8::zero(), V8::zero(), V8::zero());
                    }
                    let a = DV {
                        hi: V8::splat(x.0[r * m + k]),
                        lo: V8::splat(x.1[r * m + k]),
                    };
                    let row = k * cols + c;
                    let b = load_block((&y.0[row..row + w], &y.1[row..row + w]), 0);
                    (s, mm, l) = exact_step(s, mm, l, a, b);
                }
                tot.add(s, mm, l);
                for (j, d) in tot.finish()[..w].iter().enumerate() {
                    (out.0[r * cols + c + j], out.1[r * cols + c + j]) = (d.hi, d.lo);
                }
            }
        }
    }
}

/// a (rows, cols) row-major array transposed, (cols, rows)
fn transposed(a: &[f64], rows: usize, cols: usize) -> Vec<f64> {
    let mut t = vec![0.0; a.len()];
    for i in 0..rows {
        for j in 0..cols {
            t[j * rows + i] = a[i * cols + j];
        }
    }
    t
}

/// y_i = sum_j a_ij v_j, each row the dot product of `Dot` (A row-major, n rows of m)
struct MatVec<'a> {
    m: usize,
    a: (&'a [f64], &'a [f64]),
    v: (&'a [f64], &'a [f64]),
    out: (&'a mut [f64], &'a mut [f64]),
}

impl Kernel for MatVec<'_> {
    type Output = ();
    #[inline(always)]
    fn run<S: Simd>(self) {
        let m = self.m;
        for i in 0..self.out.0.len() {
            let row = (&self.a.0[i * m..(i + 1) * m], &self.a.1[i * m..(i + 1) * m]);
            let d = dot_on::<S>(row, self.v);
            self.out.0[i] = d.hi;
            self.out.1[i] = d.lo;
        }
    }
}

/// C = A B, each entry the dot product of `Dot` of a row of A (row-major, n rows of m) and a column of B (given as
/// the k columns of m, contiguous); C row-major (n, k)
struct MatMul<'a> {
    m: usize,
    k: usize,
    a: (&'a [f64], &'a [f64]),
    bt: (&'a [f64], &'a [f64]),
    out: (&'a mut [f64], &'a mut [f64]),
}

impl Kernel for MatMul<'_> {
    type Output = ();
    #[inline(always)]
    fn run<S: Simd>(self) {
        let (m, k) = (self.m, self.k);
        let n = self.out.0.len().checked_div(k).unwrap_or(0);
        for i in 0..n {
            let row = (&self.a.0[i * m..(i + 1) * m], &self.a.1[i * m..(i + 1) * m]);
            for j in 0..k {
                let col = (&self.bt.0[j * m..(j + 1) * m], &self.bt.1[j * m..(j + 1) * m]);
                let d = dot_on::<S>(row, col);
                self.out.0[i * k + j] = d.hi;
                self.out.1[i * k + j] = d.lo;
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::exact::Dy;
    use crate::simd::for_each_available;

    /// n random double-doubles, the hi parts spanning 2^+-spread and the lo parts full width
    fn rand_dd(seed: &mut u64, n: usize, spread: i32) -> (Vec<f64>, Vec<f64>) {
        let mut next = || {
            *seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            *seed >> 11
        };
        let (mut hi, mut lo) = (vec![0.0; n], vec![0.0; n]);
        for i in 0..n {
            let u = next() as f64 / (1u64 << 53) as f64 * 2.0 - 1.0;
            let e = (next() % (2 * spread as u64 + 1)) as i32 - spread;
            let h = u * dd::pow2i(e);
            let v = next() as f64 / (1u64 << 53) as f64 * 2.0 - 1.0;
            (hi[i], lo[i]) = dd::two_sum(h, h * v * dd::pow2i(-54));
        }
        (hi, lo)
    }

    /// the exact sum of x_i y_i rounded to double-double: hi the float nearest it, lo the float nearest the rest
    fn floor_dd(x: (&[f64], &[f64]), y: (&[f64], &[f64])) -> DD {
        let s = (0..x.0.len()).fold(Dy::zero(), |s, i| {
            let a = Dy::from_f64(x.0[i]).add(&Dy::from_f64(x.1[i]));
            s.add(&a.mul(&Dy::from_f64(y.0[i]).add(&Dy::from_f64(y.1[i]))))
        });
        let hi = s.to_f64();
        DD {
            hi,
            lo: s.sub(&Dy::from_f64(hi)).to_f64(),
        }
    }

    fn same(a: DD, b: DD) -> bool {
        a.hi.to_bits() == b.hi.to_bits() && a.lo.to_bits() == b.lo.to_bits()
    }

    /// By default `dd_dot` is the exact sum rounded to double-double, on every backend, at lengths that fill part of a
    /// block, a run (32 lane steps) and several. Control: the same check fails the sums with fast, on most lengths.
    #[test]
    fn dot_is_the_exact_sum_rounded_once() {
        let mut seed = 11;
        let mut fast_misses = 0;
        let lens = [1, 7, 8, 9, 100, 255, 256, 257, 600];
        for n in lens {
            let (xh, xl) = rand_dd(&mut seed, n, 20);
            let (yh, yl) = rand_dd(&mut seed, n, 20);
            let want = floor_dd((&xh, &xl), (&yh, &yl));
            let (x, y) = ((&xh[..], &xl[..]), (&yh[..], &yl[..]));
            for (isa, d) in for_each_available(DotOf { x, y, fast: false }) {
                assert!(same(d, want), "{isa} n {n}: {d:?} against {want:?}");
            }
            fast_misses += !same(dd_dot(x, y, true), want) as usize;
        }
        assert!(
            fast_misses > lens.len() / 2,
            "control: the fast sums met the check {fast_misses} times too few"
        );
    }

    /// The bits of one result
    fn bits(h: &[f64], l: &[f64]) -> Vec<u64> {
        h.iter().chain(l).map(|v| v.to_bits()).collect()
    }

    /// `dd_matmul`'s column j is `dd_matvec(A, B[:, j])` bit for bit with fast and by `dd_dot`'s sums (the default
    /// below `OZAKI_MIN`), A (13 x 70) by B (70 x 11) with entries spanning 2^+-20, and every backend gives `dd_matmul`
    /// and `dd_matvec` the same bits. Control: B with one bit flipped changes that column alone, so the comparisons
    /// see a single bit.
    #[test]
    fn matmul_columns_are_matvec_on_every_backend() {
        let (n, m, k) = (13, 70, 11);
        let mut seed = 5;
        let (ah, al) = rand_dd(&mut seed, n * m, 20);
        let (bh, bl) = rand_dd(&mut seed, m * k, 20);
        let a = (&ah[..], &al[..]);
        for fast in [false, true] {
            let runs = for_each_available(MatMulOf {
                n,
                m,
                k,
                a,
                b: (&bh, &bl),
                way: if fast { Way::Fast } else { Way::Exact },
            });
            let (ch, cl) = &runs[0].1;
            for (isa, (h, l)) in &runs {
                assert_eq!(bits(h, l), bits(ch, cl), "{isa} fast {fast}");
            }
            for j in 0..k {
                let vh: Vec<f64> = (0..m).map(|r| bh[r * k + j]).collect();
                let vl: Vec<f64> = (0..m).map(|r| bl[r * k + j]).collect();
                let col = |c: &[f64]| (0..n).map(|i| c[i * k + j]).collect::<Vec<f64>>();
                for (isa, (h, l)) in for_each_available(MatVecOf {
                    n,
                    m,
                    a,
                    v: (&vh, &vl),
                    fast,
                }) {
                    assert_eq!(bits(&h, &l), bits(&col(ch), &col(cl)), "{isa} fast {fast} column {j}");
                }
            }
            let mut flipped = bh.clone();
            flipped[5 * k + 3] = f64::from_bits(flipped[5 * k + 3].to_bits() ^ 1);
            let (fh, fl) = dd_matmul(n, m, k, a, (&flipped, &bl), fast);
            for j in 0..k {
                let col = |c: &[f64]| (0..n).map(|i| c[i * k + j]).collect::<Vec<f64>>();
                let differ = bits(&col(&fh), &col(&fl)) != bits(&col(ch), &col(cl));
                assert_eq!(differ, j == 3, "control: fast {fast} column {j}");
            }
        }
    }

    /// A (n, m) by B (m, k) row-major in the given way, on every backend (and with SME and without, for Ozaki), all
    /// with the same bits; returns those
    fn matmul_all(n: usize, m: usize, k: usize, a: (&[f64], &[f64]), b: (&[f64], &[f64]), way: Way) -> Vec<u64> {
        let mut ways = vec![way];
        if let Way::Ozaki {
            drop_last, no_fallback, ..
        } = way
        {
            ways = [true, false]
                .map(|sme| Way::Ozaki {
                    sme,
                    drop_last,
                    no_fallback,
                })
                .to_vec();
        }
        let mut first: Option<Vec<u64>> = None;
        for w in ways {
            for (isa, (h, l)) in for_each_available(MatMulOf { n, m, k, a, b, way: w }) {
                let v = bits(&h, &l);
                match &first {
                    None => first = Some(v),
                    Some(f) => assert!(f == &v, "{isa} {w:?}"),
                }
            }
        }
        first.unwrap()
    }

    /// the entries of A B that miss the exact sums rounded to double-double, from `matmul_all`'s bits
    fn misses(n: usize, m: usize, k: usize, a: (&[f64], &[f64]), b: (&[f64], &[f64]), got: &[u64]) -> usize {
        let mut miss = 0;
        for i in 0..n {
            for j in 0..k {
                let col: (Vec<f64>, Vec<f64>) = (
                    (0..m).map(|l| b.0[l * k + j]).collect(),
                    (0..m).map(|l| b.1[l * k + j]).collect(),
                );
                let want = floor_dd((&a.0[i * m..(i + 1) * m], &a.1[i * m..(i + 1) * m]), (&col.0, &col.1));
                let (h, l) = (got[i * k + j], got[n * k + i * k + j]);
                miss += (h != want.hi.to_bits() || l != want.lo.to_bits()) as usize;
            }
        }
        miss
    }

    const OZAKI: Way = Way::Ozaki {
        sme: true,
        drop_last: false,
        no_fallback: false,
    };

    /// By Ozaki scheme II, A (21 x 77) by B (77 x 13), entries spanning 2^+-20 and sizes off the multiples of 8 (a
    /// padded row block, inner dimension and column group): every entry is the exact sum rounded to double-double,
    /// the same bits on every backend, with SME and without. Control: the CRT with its last residue zeroed misses
    /// most entries.
    #[test]
    fn ozaki_products_are_the_exact_sums_rounded() {
        let (n, m, k) = (21, 77, 13);
        let mut seed = 21;
        let (ah, al) = rand_dd(&mut seed, n * m, 20);
        let (bh, bl) = rand_dd(&mut seed, m * k, 20);
        let (a, b) = ((&ah[..], &al[..]), (&bh[..], &bl[..]));
        assert_eq!(misses(n, m, k, a, b, &matmul_all(n, m, k, a, b, OZAKI)), 0);
        let broken = Way::Ozaki {
            sme: true,
            drop_last: true,
            no_fallback: false,
        };
        let miss = misses(n, m, k, a, b, &matmul_all(n, m, k, a, b, broken));
        assert!(miss > n * k / 2, "control: {miss} of {} missed", n * k);
    }

    /// In every third row of A the entries past the middle are 2^-100 smaller, and in every column of B those before
    /// it, so that each factor's large entries meet the other's small ones: T_ij exceeds 2^10 S_ij there, and those
    /// entries are flagged and take `dd_dot`'s sums. Every entry is the exact sum rounded, on every backend. Control:
    /// the flagged entries' own products, whose small entries keep 86 of their bits, miss it.
    #[test]
    fn ozaki_flagged_entries_take_the_exact_sums() {
        let (n, m, k) = (16, 40, 9);
        let mut seed = 3;
        let (mut ah, mut al) = rand_dd(&mut seed, n * m, 4);
        let (mut bh, mut bl) = rand_dd(&mut seed, m * k, 4);
        let small = dd::pow2i(-100);
        for i in (0..n).step_by(3) {
            for l in m / 2..m {
                ah[i * m + l] *= small;
                al[i * m + l] *= small;
            }
        }
        for l in 0..m / 2 {
            for j in 0..k {
                bh[l * k + j] *= small;
                bl[l * k + j] *= small;
            }
        }
        let (a, b) = ((&ah[..], &al[..]), (&bh[..], &bl[..]));
        assert_eq!(misses(n, m, k, a, b, &matmul_all(n, m, k, a, b, OZAKI)), 0);
        let kept = Way::Ozaki {
            sme: true,
            drop_last: false,
            no_fallback: true,
        };
        let miss = misses(n, m, k, a, b, &matmul_all(n, m, k, a, b, kept));
        assert!(miss > k, "control: {miss} missed");
    }

    /// Sums whose last term cancels their leading part (a_im = -hi of the rest's exact sum, b_mj = 1), so that they
    /// lie about 2^-53 below sum_l |a_il b_lj|: by Ozaki scheme II, within about 2^-174.7 of that before the rounding,
    /// every entry is the exact sum rounded to double-double, lo included. Control: `dd_dot`'s sums, within about
    /// 2^-142 of it, miss lo in most entries.
    #[test]
    fn ozaki_keeps_lo_where_the_sum_cancels() {
        let (n, m, k) = (8, 33, 1);
        let mut seed = 8;
        let (mut ah, mut al) = rand_dd(&mut seed, n * m, 4);
        let (mut bh, mut bl) = rand_dd(&mut seed, m * k, 4);
        (bh[m - 1], bl[m - 1]) = (1.0, 0.0);
        for i in 0..n {
            let r = i * m;
            let rest = floor_dd((&ah[r..r + m - 1], &al[r..r + m - 1]), (&bh[..m - 1], &bl[..m - 1]));
            (ah[r + m - 1], al[r + m - 1]) = (-rest.hi, 0.0);
        }
        let (a, b) = ((&ah[..], &al[..]), (&bh[..], &bl[..]));
        assert_eq!(misses(n, m, k, a, b, &matmul_all(n, m, k, a, b, OZAKI)), 0);
        let miss = misses(n, m, k, a, b, &matmul_all(n, m, k, a, b, Way::Exact));
        assert!(miss > n / 2, "control: {miss} of {n} missed");
    }

    /// The checks of the slices' lengths
    #[test]
    #[should_panic(expected = "dd_matmul: A must have n m entries and B m k in both parts")]
    fn matmul_checks_the_lengths() {
        let z = [0.0; 6];
        dd_matmul(2, 3, 2, (&z, &z), (&z[..5], &z), false);
    }
}
