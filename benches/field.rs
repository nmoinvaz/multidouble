// field.rs -- Cauchy sums of jet fields, value-returning (`cs`, `cs_range`, `cs_w`) against in place (`cs_into`,
// `cs_range_into`, `cs_w_into`), one thread on the compile-time backend (`native`), and the single sums also split
// over the B lane vectors on rayon's threads (`cs_par`, `cs_w_par`)
//
// The workload is one order, k = 146, of a recursion for the power series of an ODE's solution about a regular
// singular point, on Fl<QJet<24>, 4>: thirteen Cauchy sums of up to 147 terms, a matrix product and the field
// operations that combine them, from the orders below k. A QJet<24> lane vector is 6 KB and its accumulator 7.5 KB,
// which the value-returning sums move once per term. Before timing, the two versions' outputs are checked to be the
// same bits. The single sums at the same k show the gain per sum, for QJet<24>, the double-double Jet<24> and QV.
//
// The order-k sums of a series formed one coefficient at a time, on Fl<OJet<28>, 4> with 40 terms, time the weighted
// `cs_w_at` against the unweighted `cs_at` and against each term's whole jet weighted, which `cs_w_at` did before it
// weighted only the coefficients 0..=k that it reads (`Lane::mulf_upto`), at k = 0, 3, 13 and 27.
//
// The f64 lanes' matrix product (`DMat::apply` on Fun<4>, by chunks of 8 columns) against the loop over the columns it
// replaced, whose accumulators are loaded and stored at every column, at M = 80 and 320 (B = 10, 40), after a check that
// both give the same bits.

// Frames of jet fields, which nightly clippy's large_unopt_stack_frames flags in the unoptimized build. The
// benchmarks run optimized, and stable clippy does not know the lint.
#![allow(unknown_lints, clippy::large_unopt_stack_frames)]

use std::hint::black_box;
use std::time::Duration;

use criterion::{criterion_group, criterion_main, Criterion};
use multidouble::dd::DD;
use multidouble::dual::{Lane, Param};
use multidouble::field::{cs, cs_at, cs_into, cs_par, cs_range, cs_range_into, cs_w, cs_w_at, cs_w_into, cs_w_par, Fl};
use multidouble::native::{DMat, Fun, Jet, OJet, QJet, QV, V8};

const K: usize = 146;
const B: usize = 4;
type T = QJet<24>;
type F = Fl<T, B>;
type P = <T as Lane>::P;

/// xorshift in [-0.5, 0.5)
struct Rng(u64);

impl Rng {
    /// the next value in [-0.5, 0.5)
    fn next(&mut self) -> f64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 11) as f64 / (1u64 << 53) as f64 - 0.5
    }
    /// a field of quad-double jets with every coefficient's four parts random (part q scaled by 2^-53q), plus c at
    /// order 0
    fn qjet_field(&mut self, c: f64) -> F {
        let mut f = F::zero();
        for v in f.0.iter_mut() {
            for (i, x) in v.c.iter_mut().enumerate() {
                for (q, part) in x.c.iter_mut().enumerate() {
                    let s = 2f64.powi(-53 * q as i32);
                    let add = if i == 0 && q == 0 { c } else { 0.0 };
                    let a: [f64; 8] = std::array::from_fn(|_| self.next() * s + add);
                    *part = multidouble::native::V8::from_array(a);
                }
            }
        }
        f
    }
}

/// the series p, m, a, c of orders 0..=K and the sums a^2 and p^2 + m^2, with the recursion's constants
struct Series {
    pp: Vec<F>,
    mm: Vec<F>,
    aa: Vec<F>,
    cc: Vec<F>,
    q2: Vec<F>,
    a2: Vec<F>,
    invc: F,
    omega: T,
    d: DMat<B>,
}

/// the series with every order random, from a fixed seed, and the orders 0 the recursion starts from
fn series() -> Series {
    let mut r = Rng(0x2545_f491_4f6c_dd1d);
    let mut v = || (0..=K).map(|_| r.qjet_field(0.0)).collect::<Vec<F>>();
    let (mut pp, mut mm, mut aa, mut cc, q2, a2) = (v(), v(), v(), v(), v(), v());
    // the orders 0 of the recursion: p and m vanish, a is one, c bounded away from zero
    pp[0] = F::zero();
    mm[0] = F::zero();
    aa[0] = F::splat(DD::ONE);
    cc[0] = r.qjet_field(0.0).mul_pwr2(0.125) + F::splat(DD::from_f64(0.6));
    let invc = F::splat(DD::ONE) / cc[0];
    let m = 8 * B;
    let hi: Vec<f64> = (0..m * m).map(|_| r.next()).collect();
    let lo: Vec<f64> = hi.iter().map(|h| h * 1e-17).collect();
    Series {
        pp,
        mm,
        aa,
        cc,
        q2,
        a2,
        invc,
        omega: T::splat(DD::from_f64(1.8)),
        d: DMat::from_rows(&hi, &lo),
    }
}

/// the recursion's parameter constants at order k
struct Consts {
    n: P,
    n1: P,
    nh: P,
    kf: f64,
}

impl Consts {
    /// the constants at order k, with the dimension n the series variable 1.7 + h
    fn at(k: usize) -> Self {
        let n = P::var(DD::from_f64(1.7));
        Consts {
            n,
            n1: n - P::one(),
            nh: n.mul_f(0.5),
            kf: k as f64,
        }
    }
}

const SIG: f64 = 0.5;

/// order k from the orders below it, every sum value-returning
#[inline(never)]
fn order_value(s: &mut Series, k: usize) {
    let Consts { n, n1, nh, kf } = Consts::at(k);
    s.pp[k] = F::zero();
    s.mm[k] = F::zero();
    s.aa[k] = F::zero();
    s.q2[k] = cs(&s.pp, &s.pp, k) + cs(&s.mm, &s.mm, k);
    s.a2[k] = cs(&s.aa, &s.aa, k);
    let sq = cs(&s.aa, &s.q2, k);
    let t3 = cs(&s.aa, &s.a2, k);
    s.aa[k] = (sq.mulf(0.5) - t3.mulp(n1.mul_f(0.5))).mulp(P::one() / (P::from_f64(kf) + n1));
    s.a2[k] = cs(&s.aa, &s.aa, k);
    s.cc[k] = cs_range(&s.cc, &s.a2, k, 0, k - 1).mulp(n1 * P::from_f64(1.0 / kf));
    let dp = s.d.apply(&s.pp[k - 1]).mul_t(s.omega).mul_pwr2(SIG);
    let dm = s.d.apply(&s.mm[k - 1]).mul_t(s.omega).mul_pwr2(SIG);
    let s1p = cs_w(&s.cc, &s.pp, k, 1, k - 1, |i| (k - i) as f64);
    let s1m = cs_w(&s.cc, &s.mm, k, 1, k - 1, |i| (k - i) as f64);
    let xpx = s.pp[k - 1].mulf(kf - 1.0).mul_pwr2(SIG) - s1p;
    let xmx = s.mm[k - 1].mulf(kf - 1.0).mul_pwr2(SIG) + s1m;
    let xcxp = cs_w(&s.cc, &s.pp, k, 1, k, |j| j as f64);
    let xcxm = cs_w(&s.cc, &s.mm, k, 1, k, |j| j as f64);
    let cp = cs(&s.cc, &s.pp, k);
    let cm = cs(&s.cc, &s.mm, k);
    finish_order(s, k, [dp, dm, xpx, xmx, xcxp, xcxm, cp, cm], n, nh, kf);
}

/// the scratch fields of `order_in_place`
struct Scratch {
    u: F,
    sq: F,
    t3: F,
    s1p: F,
    s1m: F,
    xcxp: F,
    xcxm: F,
    cp: F,
    cm: F,
}

/// order k from the orders below it, every sum in place, the other operations as in `order_value`
#[inline(never)]
fn order_in_place(s: &mut Series, k: usize, w: &mut Scratch) {
    let Consts { n, n1, nh, kf } = Consts::at(k);
    s.pp[k] = F::zero();
    s.mm[k] = F::zero();
    s.aa[k] = F::zero();
    cs_into(&mut s.q2[k], &s.pp, &s.pp, k);
    cs_into(&mut w.u, &s.mm, &s.mm, k);
    s.q2[k] = s.q2[k] + w.u;
    cs_into(&mut s.a2[k], &s.aa, &s.aa, k);
    cs_into(&mut w.sq, &s.aa, &s.q2, k);
    cs_into(&mut w.t3, &s.aa, &s.a2, k);
    s.aa[k] = (w.sq.mulf(0.5) - w.t3.mulp(n1.mul_f(0.5))).mulp(P::one() / (P::from_f64(kf) + n1));
    cs_into(&mut s.a2[k], &s.aa, &s.aa, k);
    let (below, at) = s.cc.split_at_mut(k);
    cs_range_into(&mut at[0], below, &s.a2, k, 0, k - 1);
    s.cc[k] = s.cc[k].mulp(n1 * P::from_f64(1.0 / kf));
    let dp = s.d.apply(&s.pp[k - 1]).mul_t(s.omega).mul_pwr2(SIG);
    let dm = s.d.apply(&s.mm[k - 1]).mul_t(s.omega).mul_pwr2(SIG);
    cs_w_into(&mut w.s1p, &s.cc, &s.pp, k, 1, k - 1, |i| (k - i) as f64);
    cs_w_into(&mut w.s1m, &s.cc, &s.mm, k, 1, k - 1, |i| (k - i) as f64);
    let xpx = s.pp[k - 1].mulf(kf - 1.0).mul_pwr2(SIG) - w.s1p;
    let xmx = s.mm[k - 1].mulf(kf - 1.0).mul_pwr2(SIG) + w.s1m;
    cs_w_into(&mut w.xcxp, &s.cc, &s.pp, k, 1, k, |j| j as f64);
    cs_w_into(&mut w.xcxm, &s.cc, &s.mm, k, 1, k, |j| j as f64);
    cs_into(&mut w.cp, &s.cc, &s.pp, k);
    cs_into(&mut w.cm, &s.cc, &s.mm, k);
    finish_order(s, k, [dp, dm, xpx, xmx, w.xcxp, w.xcxm, w.cp, w.cm], n, nh, kf);
}

/// p and m of order k from the right-hand sides, the same field operations in both versions
#[inline(always)]
fn finish_order(s: &mut Series, k: usize, r: [F; 8], n: P, nh: P, kf: f64) {
    let [dp, dm, xpx, xmx, xcxp, xcxm, cp, cm] = r;
    let cpm = cp + cm;
    let r3 = (((dp + xpx) - xcxp) + cp) - cpm.mulp(nh);
    let r4 = (((dm + xmx) + xcxm) - cm) + cpm.mulp(nh);
    let mu11 = P::from_f64(1.0 - kf) - nh;
    let mu12 = -nh;
    let mu21 = nh;
    let mu22 = P::from_f64(kf - 1.0) + nh;
    let idel = P::one() / (-(P::from_f64(kf - 1.0) * (P::from_f64(kf - 1.0) + n)));
    s.pp[k] = ((r4.mulp(mu12) - r3.mulp(mu22)) * s.invc).mulp(idel).mul_pwr2(SIG);
    s.mm[k] = ((r3.mulp(mu21) - r4.mulp(mu11)) * s.invc).mulp(idel).mul_pwr2(SIG);
}

/// the bits of the order-k outputs
fn bits(s: &Series, k: usize) -> Vec<u64> {
    [&s.pp, &s.mm, &s.aa, &s.cc, &s.q2, &s.a2]
        .iter()
        .flat_map(|v| v[k].0.iter())
        .flat_map(|j| j.c.iter())
        .flat_map(|q| q.c.iter())
        .flat_map(|x| x.to_array().map(f64::to_bits))
        .collect()
}

/// one order, value-returning against in place, after checking that both give the same bits
fn centre(c: &mut Criterion) {
    let (mut sv, mut si) = (series(), series());
    let z = F::zero();
    let mut w = Scratch {
        u: z,
        sq: z,
        t3: z,
        s1p: z,
        s1m: z,
        xcxp: z,
        xcxm: z,
        cp: z,
        cm: z,
    };
    order_value(&mut sv, K);
    order_in_place(&mut si, K, &mut w);
    let (bv, bi) = (bits(&sv, K), bits(&si, K));
    assert!(bv == bi, "the in-place order differs from the value-returning one");
    assert!(
        bv.iter().all(|&b| f64::from_bits(b).is_finite()),
        "the order is not finite"
    );
    let mut g = c.benchmark_group(format!("centre order {K}, QJet<24>, B = {B}"));
    g.sample_size(10).measurement_time(Duration::from_secs(8));
    g.bench_function("value", |bch| bch.iter(|| order_value(black_box(&mut sv), K)));
    g.bench_function("in place", |bch| {
        bch.iter(|| order_in_place(black_box(&mut si), K, &mut w))
    });
    g.finish();
}

/// the bits of every part of every lane vector of a quad-double jet field
fn fl_bits(f: &F) -> Vec<u64> {
    f.0.iter()
        .flat_map(|j| j.c.iter())
        .flat_map(|q| q.c.iter())
        .flat_map(|x| x.to_array().map(f64::to_bits))
        .collect()
}

/// single sums at order K, value-returning against in place and split, for QJet<24>, Jet<24> and QV, after checking
/// that the split QJet<24> sums give the same bits
fn sums(c: &mut Criterion) {
    let s = series();
    let (x, y) = (&s.cc, &s.pp);
    assert!(
        fl_bits(&cs_par(x, y, K)) == fl_bits(&cs(x, y, K)),
        "cs_par differs from cs"
    );
    let wj = |j: usize| j as f64;
    assert!(
        fl_bits(&cs_w_par(x, y, K, 1, K, wj)) == fl_bits(&cs_w(x, y, K, 1, K, wj)),
        "cs_w_par differs from cs_w"
    );
    let mut g = c.benchmark_group(format!("cauchy sum k = {K}, B = {B}"));
    g.sample_size(20).measurement_time(Duration::from_secs(5));
    let mut o = F::zero();
    g.bench_function("QJet<24> cs", |bch| bch.iter(|| cs(black_box(x), black_box(y), K)));
    g.bench_function("QJet<24> cs_into", |bch| {
        bch.iter(|| cs_into(black_box(&mut o), black_box(x), black_box(y), K))
    });
    g.bench_function("QJet<24> cs_w", |bch| {
        bch.iter(|| cs_w(black_box(x), black_box(y), K, 1, K, |j| j as f64))
    });
    g.bench_function("QJet<24> cs_w_into", |bch| {
        bch.iter(|| cs_w_into(black_box(&mut o), black_box(x), black_box(y), K, 1, K, |j| j as f64))
    });
    g.bench_function("QJet<24> cs_par", |bch| {
        bch.iter(|| cs_par(black_box(x), black_box(y), K))
    });
    g.bench_function("QJet<24> cs_w_par", |bch| {
        bch.iter(|| cs_w_par(black_box(x), black_box(y), K, 1, K, |j| j as f64))
    });
    // the same values rounded to double-double jets
    let dj = |v: &[F]| -> Vec<Fl<Jet<24>, B>> {
        v.iter()
            .map(|f| Fl(f.0.map(|q| Jet::from_coeffs(q.c.map(|c| c.to_dv())))))
            .collect()
    };
    let (xd, yd) = (dj(x), dj(y));
    let mut od = Fl::<Jet<24>, B>::zero();
    g.bench_function("Jet<24> cs", |bch| bch.iter(|| cs(black_box(&xd), black_box(&yd), K)));
    g.bench_function("Jet<24> cs_into", |bch| {
        bch.iter(|| cs_into(black_box(&mut od), black_box(&xd), black_box(&yd), K))
    });
    g.bench_function("Jet<24> cs_par", |bch| {
        bch.iter(|| cs_par(black_box(&xd), black_box(&yd), K))
    });
    // and their values as quad-double lanes
    let qv = |v: &[F]| -> Vec<Fl<QV, B>> { v.iter().map(|f| Fl(f.0.map(|q| q.c[0]))).collect() };
    let (xq, yq) = (qv(x), qv(y));
    let mut oq = Fl::<QV, B>::zero();
    g.bench_function("QV cs", |bch| bch.iter(|| cs(black_box(&xq), black_box(&yq), K)));
    g.bench_function("QV cs_into", |bch| {
        bch.iter(|| cs_into(black_box(&mut oq), black_box(&xq), black_box(&yq), K))
    });
    g.finish();
}

/// the order-k sums of 40 terms on Fl<OJet<28>, B>: `cs_at`, `cs_w_at` and each term's whole jet weighted
/// (`Lane::mulf`, as `cs_w_at` before `Lane::mulf_upto`), after checking that the two weightings give the same bits
fn order_k(c: &mut Criterion) {
    type O = OJet<28>;
    const NT: usize = 40;
    let mut r = Rng(0x0dd5);
    // every part of every coefficient random, part q scaled by 2^-53q
    let mut field = || {
        let mut f = Fl::<O, B>::zero();
        for v in f.0.iter_mut() {
            for x in v.c.iter_mut() {
                for (q, part) in x.c.iter_mut().enumerate() {
                    let s = 2f64.powi(-53 * q as i32);
                    *part = V8::from_array(std::array::from_fn(|_| r.next() * s));
                }
            }
        }
        f
    };
    let x: Vec<Fl<O, B>> = (0..NT).map(|_| field()).collect();
    let y: Vec<Fl<O, B>> = (0..NT).map(|_| field()).collect();
    let w = |i: usize| (2 * i + 1) as f64;
    let whole = |o: &mut Fl<O, B>, k: usize| {
        for b in 0..B {
            let mut a = O::acc0();
            for i in 0..NT {
                O::acc_at(&mut a, &x[i].0[b].mulf(w(i)), &y[NT - 1 - i].0[b], k);
            }
            O::fin_at(&a, k, &mut o.0[b]);
        }
    };
    let bits = |f: &Fl<O, B>| -> Vec<u64> {
        f.0.iter()
            .flat_map(|j| j.c.iter())
            .flat_map(|v| v.c.iter())
            .flat_map(|p| p.to_array().map(f64::to_bits))
            .collect()
    };
    let mut g = c.benchmark_group(format!("order-k sums, OJet<28>, {NT} terms, B = {B}"));
    g.sample_size(10).measurement_time(Duration::from_secs(2));
    for k in [0, 3, 13, 27] {
        let (mut o, mut p) = (Fl::<O, B>::zero(), Fl::<O, B>::zero());
        cs_w_at(&mut o, &x, &y, NT - 1, 0, NT - 1, w, k);
        whole(&mut p, k);
        assert!(
            bits(&o) == bits(&p),
            "cs_w_at differs from the whole weighted jets at k = {k}"
        );
        g.bench_function(format!("k = {k} cs_at"), |bch| {
            bch.iter(|| cs_at(black_box(&mut o), black_box(&x), black_box(&y), NT - 1, k))
        });
        g.bench_function(format!("k = {k} cs_w_at"), |bch| {
            bch.iter(|| cs_w_at(black_box(&mut o), black_box(&x), black_box(&y), NT - 1, 0, NT - 1, w, k))
        });
        g.bench_function(format!("k = {k} whole jets weighted"), |bch| {
            bch.iter(|| whole(black_box(&mut o), k))
        });
    }
    g.finish();
}

/// D f on Fun<N> by the loop over the columns, each column's contribution added to every output lane vector's
/// accumulators in turn (the product before the chunks of 8 columns)
fn dmat_columns<const N: usize, const B: usize>(dm: &DMat<B>, f: &Fl<Fun<N>, B>) -> Fl<Fun<N>, B> {
    let mut av = [V8::zero(); B];
    let mut ad = [[V8::zero(); N]; B];
    for jb in 0..B {
        for jl in 0..8 {
            let sv = f.0[jb].v.bcast(jl);
            let sd = f.0[jb].d.map(|x| x.bcast(jl));
            let col64 = &dm.cols64[8 * jb + jl];
            for b in 0..B {
                av[b] = sv.fma(col64[b], av[b]);
                for i in 0..N {
                    ad[b][i] = sd[i].fma(col64[b], ad[b][i]);
                }
            }
        }
    }
    Fl(std::array::from_fn(|b| Fun { v: av[b], d: ad[b] }))
}

fn dmat_f64_at<const B: usize>(c: &mut Criterion) {
    let m = 8 * B;
    let h: Vec<f64> = (0..m * m).map(|i| ((i * 7919) % 1009) as f64 / 1009.0 - 0.5).collect();
    let dm = DMat::<B>::from_rows(&h, &vec![0.0; m * m]);
    let mut f = Fl::<Fun<4>, B>::zero();
    for (b, lane) in f.0.iter_mut().enumerate() {
        let x = |s: usize| V8::from_array(std::array::from_fn(|l| ((8 * b + l) * s % 97) as f64 / 97.0 - 0.5));
        *lane = Fun {
            v: x(13),
            d: [x(17), x(19), x(23), x(29)],
        };
    }
    let bits = |g: &Fl<Fun<4>, B>| -> Vec<u64> {
        g.0.iter()
            .flat_map(|l| std::iter::once(l.v).chain(l.d).flat_map(|v| v.to_array()))
            .map(f64::to_bits)
            .collect()
    };
    assert_eq!(
        bits(&dm.apply(&f)),
        bits(&dmat_columns(&dm, &f)),
        "the chunked product differs from the column loop"
    );
    let mut g = c.benchmark_group(format!("f64 matrix product, Fun<4>, M = {m}"));
    g.sample_size(20).measurement_time(Duration::from_secs(3));
    g.bench_function("chunks of 8 columns", |bch| bch.iter(|| dm.apply(black_box(&f))));
    g.bench_function("column loop", |bch| bch.iter(|| dmat_columns(&dm, black_box(&f))));
    g.finish();
}

fn dmat_f64(c: &mut Criterion) {
    dmat_f64_at::<10>(c);
    dmat_f64_at::<40>(c);
}

/// Write each new order once and use its history in a product. Include the writes in both timings.
fn history<const B: usize>(c: &mut Criterion) {
    use multidouble::field::{cs_lane_into, horner, LaneSeries};
    const N: usize = 36;
    let mut rng = Rng(35);
    let mut series = || {
        (0..N)
            .map(|_| {
                Fl::<Fun<4>, B>(std::array::from_fn(|_| {
                    let mut v = || V8::from_array(std::array::from_fn(|_| rng.next()));
                    Fun {
                        v: v(),
                        d: std::array::from_fn(|_| v()),
                    }
                }))
            })
            .collect::<Vec<_>>()
    };
    let (x, y) = (series(), series());
    let mut a = vec![Fl::<Fun<4>, B>::zero(); N];
    let mut b = a.clone();
    let mut out = a.clone();
    let mut run = |packed: bool| {
        if packed {
            let (mut p, mut q) = (LaneSeries::scratch(&mut a), LaneSeries::scratch(&mut b));
            for k in 0..N {
                for i in 0..B {
                    p[i][k] = Fl([x[k].0[i]]);
                    q[i][k] = Fl([y[k].0[i]]);
                    cs_lane_into(&mut out[k].0[i], 0, &p[i], &q[i], k, 0, k);
                }
            }
        } else {
            for k in 0..N {
                for i in 0..B {
                    a[k].0[i] = x[k].0[i];
                    b[k].0[i] = y[k].0[i];
                    cs_lane_into(&mut out[k].0[i], i, &a, &b, k, 0, k);
                }
            }
        }
        black_box(&out);
    };
    let mut g = c.benchmark_group(format!("history Fun<4> M={}", 8 * B));
    g.sample_size(20)
        .warm_up_time(Duration::from_millis(300))
        .measurement_time(Duration::from_secs(1));
    g.bench_function("strided", |b| b.iter(|| run(false)));
    g.bench_function("packed", |b| b.iter(|| run(true)));
    let h = DD::from_f64(0.25);
    g.bench_function("horner original", |b| {
        b.iter(|| black_box(&x).iter().rev().fold(Fl::zero(), |acc, f| acc.muls(h) + *f))
    });
    g.bench_function("horner", |b| b.iter(|| horner(black_box(&x), h)));
    g.finish();
}

fn histories(c: &mut Criterion) {
    history::<10>(c);
    history::<48>(c);
}

criterion_group!(benches, centre, sums, order_k, dmat_f64, histories);
criterion_main!(benches);
