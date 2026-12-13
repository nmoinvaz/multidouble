//! `Dun<N>` and `Qun<N>`, the double- and quad-double duals with N tangents, against `Du` and `Qu`: generic lane code
//! (sums, products, quotients, the constant, scalar and parameter products, Cauchy sums through the dot accumulators,
//! a constant matrix applied by `MatLane`, Horner sums, and a refined solve with a double-double LU as
//! `FieldSolve::solve_lanes_refine_t` does it) run once on `Dun<4>` or `Qun<4>` gives, for every tangent k, bit for bit
//! the tangent of the same code run on `Du` or `Qu` seeded with tangent k alone, and bit for bit its value. The same
//! holds for `Lane::block_mul` (the squares of the relaxed products) on its own and inside the online recurrences of
//! `Relaxed`, from the lanes' own `BLOCK_MIN` and from side 4, and for those of `Oun<N>` against `Ou` (whose other
//! lane code `tests/oun.rs` checks). Also the `Tangents` and `Lane::NTD` bookkeeping.
//!
//! Controls: tangent k against the one-tangent run of another tangent differs; a relaxed product whose first square is
//! dropped (`RELAXED_MUT_DROP`) no longer recovers the planted solutions and differs from the one-tangent runs.
#![allow(clippy::needless_range_loop)]
mod common;
use common::Rng;
use multidouble::dd::DD;
use multidouble::dual::{Counted, Lane, Param, Tangents};
use multidouble::field::{cs, cs_range, cs_w, horner, DMat, FieldSolve, Fl, MatLane};
use multidouble::linalg::{ld_for, DDLu};
use multidouble::native::{Du, Dun, Ou, Oun, Qu, Qun, DV, OV, QV};
use multidouble::od::OD;
use multidouble::qd::QD;
use multidouble::series::{mullow, Cfg, Expansion, Relaxed, RELAXED_MUT_DROP};
use multidouble::simd::Native;

/// RN(2^e) for an integral e, from its bits (0 below 2^-1074, infinite above 2^1023): the same on every platform,
/// which libm's exp2 need not be
fn exp2i(e: f64) -> f64 {
    assert_eq!(e, e.trunc());
    match e {
        e if e < -1074.0 => 0.0,
        e if e > 1023.0 => f64::INFINITY,
        e if e >= -1022.0 => f64::from_bits(((e as i64 + 1023) as u64) << 52),
        e => f64::from_bits(1u64 << (e as i64 + 1074)),
    }
}

const B: usize = 2;
const M: usize = 8 * B;
const N: usize = 4;
/// terms of the series in the Cauchy sums
const K: usize = 6;

/// A lane type of values and tangents: random inputs of full precision, and the bits of every part
trait Gen: Lane<S = Native> {
    /// eight random values near h (each lane's own random parts, normalized)
    fn rand(r: &mut Rng, h: f64) -> Self;
    fn bits(self) -> Vec<u64>;
}

impl Gen for DV {
    fn rand(r: &mut Rng, h: f64) -> Self {
        let hi: [f64; 8] = std::array::from_fn(|_| h + r.sym());
        let lo: [f64; 8] = std::array::from_fn(|j| hi[j] * 2f64.powi(-54) * r.sym());
        DV::load(&hi, &lo)
    }
    fn bits(self) -> Vec<u64> {
        [self.hi.to_array(), self.lo.to_array()]
            .concat()
            .into_iter()
            .map(f64::to_bits)
            .collect()
    }
}

impl Gen for QV {
    fn rand(r: &mut Rng, h: f64) -> Self {
        QV::from_lanes(&std::array::from_fn(|_| {
            let mut x = [h + r.sym(), 0.0, 0.0, 0.0];
            for i in 1..4 {
                x[i] = x[i - 1] * 2f64.powi(-54) * r.sym();
            }
            QD { x }
        }))
    }
    fn bits(self) -> Vec<u64> {
        self.lanes().iter().flat_map(|q| q.x.map(f64::to_bits)).collect()
    }
}

impl Gen for OV {
    fn rand(r: &mut Rng, h: f64) -> Self {
        OV::from_lanes(&std::array::from_fn(|_| {
            let mut x = [0.0; 8];
            x[0] = h + r.sym();
            for i in 1..8 {
                x[i] = x[i - 1] * 2f64.powi(-54) * r.sym();
            }
            OD { x }
        }))
    }
    fn bits(self) -> Vec<u64> {
        self.lanes().iter().flat_map(|o| o.x.map(f64::to_bits)).collect()
    }
}

fn field<V: Gen>(r: &mut Rng, h: f64) -> Fl<V, B> {
    Fl(std::array::from_fn(|_| V::rand(r, h)))
}

fn bits<V: Gen>(f: &Fl<V, B>) -> Vec<u64> {
    f.0.iter().flat_map(|v| v.bits()).collect()
}

/// a diagonally dominant double-double matrix, row-major, its `DMat` and its LU
fn matrix(r: &mut Rng) -> (DMat<Native, B>, DDLu) {
    let a: Vec<DD> = (0..M * M)
        .map(|k| {
            let d = if k / M == k % M { 4.0 } else { 0.0 };
            DD::new(r.sym() + d, r.sym() * 1e-17)
        })
        .collect();
    let (h, l): (Vec<f64>, Vec<f64>) = a.iter().map(|d| (d.hi, d.lo)).unzip();
    let ld = ld_for(M);
    let (mut ch, mut cl) = (vec![0.0; ld * M], vec![0.0; ld * M]);
    for i in 0..M {
        for j in 0..M {
            ch[j * ld + i] = a[i * M + j].hi;
            cl[j * ld + i] = a[i * M + j].lo;
        }
    }
    (DMat::from_rows(&h, &l), DDLu::factor(M, ld, ch, cl, false).unwrap())
}

/// The generic code: a series built from x and y by a recursion with Cauchy sums, weighted sums, products and
/// quotients, the constant matrix applied to it, a Horner sum, a root, and the refined solve of (omega D + kappa) f =
/// rhs.
fn compute<T: MatLane<S = Native>>(
    x: &Fl<T, B>,
    y: &Fl<T, B>,
    omega: T,
    d: &DMat<Native, B>,
    lu: &DDLu,
) -> Vec<Fl<T, B>> {
    let mut s = vec![*x, *y];
    for k in 2..K {
        let c = cs(&s, &s, k - 1);
        let w = cs_w(&s, &s, k, 1, k - 1, |i| (k - i) as f64);
        let q = (c.muls(DD::from_f64(0.75)) + w.mulf(0.5)) / (s[0] + Fl::splat(DD::from_f64(3.0)));
        let p = q
            .mul_t(omega)
            .mulp(T::P::from_dd(DD::from_f64(1.25)))
            .addp(T::P::from_dd(DD::from_f64(-0.5)))
            .mul_pwr2(0.25);
        s.push(p - s[k - 1].adds(DD::from_f64(0.125)));
    }
    let ds = d.apply(&s[K - 1]).mul_t(omega);
    let h = horner(&s, DD::from_f64(0.3));
    let kappa = s[1] + Fl::splat(DD::from_f64(5.0));
    let rhs = ds + h;
    let f = lu.solve_lanes_refine_t(lu, &rhs, 5, |f| rhs - (d.apply(f).mul_t(omega) + kappa * *f));
    let root = (s[1] * s[1] + Fl::splat(DD::from_f64(1.0))).sqrt();
    vec![s[K - 1], ds, h, f, root]
}

/// Pass, fixed before the first run: for random inputs with four tangents each (on x, y and omega), every output's
/// value and every tangent k of the N-tangent run are bit for bit those of the one-tangent run seeded with tangent
/// k, over the series, the matrix product, the Horner sum, the root and the refined solve (0 of 40 comparisons
/// differ). Control: tangent k against the one-tangent run of tangent k + 1 (mod 4) differs in every output (20).
fn tangents_case<V, W, U>(name: &str, seed: u64)
where
    V: Gen,
    W: MatLane<S = Native> + Tangents<V = V>,
    U: MatLane<S = Native> + Tangents<V = V>,
{
    let mut r = Rng(seed);
    let (d, lu) = matrix(&mut r);
    let (xv, yv) = (field::<V>(&mut r, 0.0), field::<V>(&mut r, 1.5));
    let xt: Vec<Fl<V, B>> = (0..N).map(|_| field(&mut r, 0.0)).collect();
    let yt: Vec<Fl<V, B>> = (0..N).map(|_| field(&mut r, 0.0)).collect();
    let ov = V::rand(&mut r, 2.0);
    let ot: Vec<V> = (0..N).map(|_| V::rand(&mut r, 0.0)).collect();
    let many = compute(
        &Fl::<W, B>::from_tangents(&xv, &xt),
        &Fl::<W, B>::from_tangents(&yv, &yt),
        W::from_tangents(ov, &ot),
        &d,
        &lu,
    );
    let one: Vec<Vec<Fl<U, B>>> = (0..N)
        .map(|k| {
            compute(
                &Fl::<U, B>::from_tangents(&xv, &xt[k..=k]),
                &Fl::<U, B>::from_tangents(&yv, &yt[k..=k]),
                U::from_tangents(ov, &ot[k..=k]),
                &d,
                &lu,
            )
        })
        .collect();
    let (mut differ, mut control) = (0, 0);
    for (o, m) in many.iter().enumerate() {
        for k in 0..N {
            differ += (bits(&m.value()) != bits(&one[k][o].value())) as usize;
            differ += (bits(&m.tangent(k)) != bits(&one[k][o].tangent(0))) as usize;
            control += (bits(&m.tangent(k)) != bits(&one[(k + 1) % N][o].tangent(0))) as usize;
        }
    }
    println!(
        "{name} against the one-tangent lane: {differ} of {} comparisons differ; control {control} of {}",
        many.len() * N * 2,
        many.len() * N
    );
    assert_eq!(
        differ, 0,
        "{name}: a tangent or the value is not the one-tangent lane's"
    );
    assert_eq!(
        control,
        many.len() * N,
        "{name}: the control did not differ in every output"
    );
}

#[test]
fn dun_tangents_are_du_bitwise() {
    tangents_case::<DV, Dun<N>, Du>("Dun<4> against Du", 41);
}

#[test]
fn qun_tangents_are_qu_bitwise() {
    tangents_case::<QV, Qun<N>, Qu>("Qun<4> against Qu", 43);
}

/// a lane's value and tangents, and a projection of one onto a part of it
type Proj<'a, V> = &'a dyn Fn(&(V, Vec<V>)) -> V;

/// `Lane::block_mul` on its own, added into accumulators that already hold a sum: the N-tangent lane's sums, finished,
/// are the one-tangent lane's, for each tangent, at sizes that take the naive, the split and the FFT products, and
/// at 4097 x 4097 terms of one exponent range, whose pair past the FFT tables `mullow` convolves by the NTT.
/// Control: tangent k against the one-tangent sums of tangent k + 1 (mod N) differs at every size. `mullow` on the
/// factors of each of the lane's three products reports NTT or tile pairs exactly at the size that is past the tables,
/// none at the 1100 x 1100 terms below it.
fn block_case<V, W, U>(name: &str, seed: u64)
where
    V: Gen + Expansion<Native>,
    W: Lane<S = Native> + Tangents<V = V>,
    U: Lane<S = Native> + Tangents<V = V>,
{
    let mut r = Rng(seed);
    let lane =
        |r: &mut Rng, h: f64, ht: f64| -> (V, Vec<V>) { (V::rand(r, h), (0..N).map(|_| V::rand(r, ht)).collect()) };
    for (lx, ly, n, tiled) in [
        (8usize, 8usize, 16usize, false),
        (70, 70, 70, false),
        (300, 200, 350, false),
        (1100, 1100, 1100, false),
        (4097, 4097, 8193, true),
    ] {
        if tiled && common::emulated() {
            continue;
        }
        // the tiled case's factors lie in one exponent range (the others' in many), so that `mullow` convolves them
        let hf = if tiled { 2.0 } else { 0.0 };
        let xs: Vec<(V, Vec<V>)> = (0..lx).map(|_| lane(&mut r, hf, hf)).collect();
        let ys: Vec<(V, Vec<V>)> = (0..ly).map(|_| lane(&mut r, hf, hf)).collect();
        let start: Vec<(V, Vec<V>)> = (0..n).map(|_| lane(&mut r, 1.0, 0.0)).collect();
        let mut tiles = [0usize; 3];
        for k in 0..N {
            let part = |f: Proj<V>, g: Proj<V>| {
                let (a, b): (Vec<V>, Vec<V>) = (xs.iter().map(f).collect(), ys.iter().map(g).collect());
                let st = mullow(&a, &b, n, &Cfg::default(), &mut vec![V::acc_zero(); n]);
                st.tiles + st.ntt
            };
            tiles[0] += part(&|p| p.0, &|p| p.0);
            tiles[1] += part(&|p| p.0, &|p| p.1[k]);
            tiles[2] += part(&|p| p.1[k], &|p| p.0);
        }
        println!("{name} block_mul {lx} x {ly} to {n}: NTT or tile pairs of the three products {tiles:?}");
        for t in tiles {
            assert_eq!(
                t > 0,
                tiled,
                "{name} block_mul {lx} x {ly} to {n}: {tiles:?} NTT or tile pairs"
            );
        }
        let got: Vec<W> = {
            let at = |p: &(V, Vec<V>)| W::from_tangents(p.0, &p.1);
            let x: Vec<W> = xs.iter().map(at).collect();
            let y: Vec<W> = ys.iter().map(at).collect();
            let mut acc: Vec<W::Acc> = start.iter().map(|p| W::acc1(W::acc0(), at(p))).collect();
            W::block_mul(&x, &y, &mut acc);
            acc.into_iter().map(W::fin).collect()
        };
        let one = |k: usize| -> Vec<U> {
            let at = |p: &(V, Vec<V>)| U::from_tangents(p.0, &p.1[k..=k]);
            let x: Vec<U> = xs.iter().map(at).collect();
            let y: Vec<U> = ys.iter().map(at).collect();
            let mut acc: Vec<U::Acc> = start.iter().map(|p| U::acc1(U::acc0(), at(p))).collect();
            U::block_mul(&x, &y, &mut acc);
            acc.into_iter().map(U::fin).collect()
        };
        let (mut differ, mut control) = (0, 0);
        for k in 0..N {
            let (same, other) = (one(k), one((k + 1) % N));
            for i in 0..n {
                differ += (got[i].value().bits() != same[i].value().bits()) as usize;
                differ += (got[i].tangent(k).bits() != same[i].tangent(0).bits()) as usize;
            }
            control += got
                .iter()
                .zip(&other)
                .any(|(g, o)| g.tangent(k).bits() != o.tangent(0).bits()) as usize;
        }
        println!(
            "{name} block_mul {lx} x {ly} to {n}: {differ} of {} differ; control {control} of {N}",
            2 * n * N
        );
        assert_eq!(
            differ, 0,
            "{name} block_mul {lx} x {ly} to {n}: not the one-tangent lane's"
        );
        assert_eq!(
            control, N,
            "{name} block_mul {lx} x {ly} to {n}: the control did not differ"
        );
    }
}

#[test]
fn dun_block_mul_is_du_bitwise() {
    block_case::<DV, Dun<N>, Du>("Dun<4>", 7);
}

#[test]
fn qun_block_mul_is_qu_bitwise() {
    block_case::<QV, Qun<N>, Qu>("Qun<4>", 9);
}

#[test]
fn oun_block_mul_is_ou_bitwise() {
    block_case::<OV, Oun<N>, Ou>("Oun<4>", 13);
}

/// The online quotient y = r / a, y_k = r_k - sum_(i=1..=k) a_i y_(k-i), by the relaxed product of a and y with squares
/// from side s0, on random full-precision coefficients with N tangents each, and on N runs of the one-tangent lane
/// (decaying a_i keep the recurrence bounded). Returns the N-tangent run's y and the one-tangent runs'.
fn quotient_runs<V, W, U>(n: usize, s0: usize, mutate: u8, seed: u64) -> (Vec<Fl<W, B>>, Vec<Vec<Fl<U, B>>>)
where
    V: Gen,
    W: Lane<S = Native> + Tangents<V = V>,
    U: Lane<S = Native> + Tangents<V = V>,
{
    let mut r = Rng(seed);
    let mut series = |decay: bool| -> (Vec<Fl<V, B>>, Vec<Vec<Fl<V, B>>>) {
        let v: Vec<Fl<V, B>> = (0..n).map(|i| scaled(field::<V>(&mut r, 0.0), decay, i)).collect();
        let t: Vec<Vec<Fl<V, B>>> = (0..N)
            .map(|_| (0..n).map(|i| scaled(field::<V>(&mut r, 0.0), decay, i)).collect())
            .collect();
        (v, t)
    };
    let ((av, at), (rv, rt)) = (series(true), series(false));
    let solve = |a: &[Fl<W, B>], rhs: &[Fl<W, B>]| -> Vec<Fl<W, B>> {
        let mut p = Relaxed::<W, B>::with_min(n, s0);
        p.mutate = mutate;
        let mut y = vec![Fl::<W, B>::zero(); n];
        for k in 0..n {
            y[k] = if k == 0 { rhs[0] } else { rhs[k] - p.sum(a, &y, k, 1, k) };
            p.step(a, &y, k);
        }
        y
    };
    let solve_u = |a: &[Fl<U, B>], rhs: &[Fl<U, B>]| -> Vec<Fl<U, B>> {
        let mut p = Relaxed::<U, B>::with_min(n, s0);
        let mut y = vec![Fl::<U, B>::zero(); n];
        for k in 0..n {
            y[k] = if k == 0 { rhs[0] } else { rhs[k] - p.sum(a, &y, k, 1, k) };
            p.step(a, &y, k);
        }
        y
    };
    let build_w = |v: &[Fl<V, B>], t: &[Vec<Fl<V, B>>]| -> Vec<Fl<W, B>> {
        (0..n)
            .map(|i| {
                let ts: Vec<Fl<V, B>> = (0..N).map(|k| t[k][i]).collect();
                Fl::<W, B>::from_tangents(&v[i], &ts)
            })
            .collect()
    };
    let build_u = |v: &[Fl<V, B>], t: &[Fl<V, B>]| -> Vec<Fl<U, B>> {
        (0..n).map(|i| Fl::<U, B>::from_tangents(&v[i], &t[i..=i])).collect()
    };
    let many = solve(&build_w(&av, &at), &build_w(&rv, &rt));
    let one = (0..N)
        .map(|k| solve_u(&build_u(&av, &at[k]), &build_u(&rv, &rt[k])))
        .collect();
    (many, one)
}

/// a_i and r_i scaled: the a_i (i >= 1) by 1 / (2 (1 + i)), a_0 = 1; the r_i unscaled
fn scaled<V: Gen>(f: Fl<V, B>, decay: bool, i: usize) -> Fl<V, B> {
    if !decay {
        f
    } else if i == 0 {
        Fl::splat(DD::ONE)
    } else {
        f.mulf(0.5 / (1 + i) as f64)
    }
}

/// Pass: on the online quotient of full-precision series with N tangents, with squares from side s0, the N-tangent
/// run's value and tangent k of every coefficient are bit for bit the one-tangent run's of tangent k. Control: with
/// the first square dropped the N-tangent run differs from the one-tangent runs in the value and, counted for each
/// tangent separately, in every tangent.
fn relaxed_case<V, W, U>(name: &str, n: usize, s0: usize)
where
    V: Gen,
    W: Lane<S = Native> + Tangents<V = V>,
    U: Lane<S = Native> + Tangents<V = V>,
{
    let diff = |many: &[Fl<W, B>], one: &[Vec<Fl<U, B>>]| -> (usize, [usize; N]) {
        let (mut val, mut tan) = (0, [0; N]);
        for i in 0..n {
            for k in 0..N {
                val += (bits(&many[i].value()) != bits(&one[k][i].value())) as usize;
                tan[k] += (bits(&many[i].tangent(k)) != bits(&one[k][i].tangent(0))) as usize;
            }
        }
        (val, tan)
    };
    let (many, one) = quotient_runs::<V, W, U>(n, s0, 0, 23);
    let (val, tan) = diff(&many, &one);
    let (bad, _) = quotient_runs::<V, W, U>(n, s0, RELAXED_MUT_DROP, 23);
    let (cval, ctan) = diff(&bad, &one);
    println!(
        "{name} relaxed quotient, n {n}, squares from {s0}: {val} value, {tan:?} tangent coefficients differ; \
         control {cval}, {ctan:?}"
    );
    assert_eq!(
        (val, tan),
        (0, [0; N]),
        "{name}: the N-tangent product is not the one-tangent lane's"
    );
    assert!(
        cval > 0 && ctan.iter().all(|&c| c > 0),
        "{name}: the dropped-square control did not differ in the value and in every tangent"
    );
}

#[test]
fn dun_relaxed_is_du_bitwise() {
    relaxed_case::<DV, Dun<N>, Du>("Dun<4>", 300, 4);
    if !common::emulated() {
        relaxed_case::<DV, Dun<N>, Du>("Dun<4>", 2100, Du::BLOCK_MIN);
    }
}

#[test]
fn qun_relaxed_is_qu_bitwise() {
    relaxed_case::<QV, Qun<N>, Qu>("Qun<4>", 300, 4);
    relaxed_case::<QV, Qun<N>, Qu>("Qun<4>", 600, Qu::BLOCK_MIN);
}

#[test]
fn oun_relaxed_is_ou_bitwise() {
    relaxed_case::<OV, Oun<N>, Ou>("Oun<4>", 300, 4);
    relaxed_case::<OV, Oun<N>, Ou>("Oun<4>", 300, Ou::BLOCK_MIN);
}

/// Every coefficient of an N-tangent planted solution, value then tangents, bit for bit in octo-double
fn same<T: Lane<S = Native>>(u: &[Fl<T, B>], v: &[Fl<T, B>], n: usize) -> bool {
    let bits = |x: multidouble::native::OV| x.c.map(|p| p.to_array().map(f64::to_bits));
    u.len() == v.len()
        && u.iter()
            .zip(v)
            .all(|(p, q)| (0..B).all(|b| (0..=n).all(|c| bits(p.0[b].coef_od(c)) == bits(q.0[b].coef_od(c)))))
}

/// a field series from per-index point values and N tangents: coefficient i, point p = 8 b + l
fn field_series<T: Lane<S = Native>, const NT: usize>(
    n: usize,
    f: impl Fn(usize, usize, usize) -> DD,
) -> Vec<Fl<T, B>> {
    let load = |c: usize, i: usize| -> Fl<DV, B> {
        let (h, l): (Vec<f64>, Vec<f64>) = (0..8 * B).map(|p| (f(c, i, p).hi, f(c, i, p).lo)).unzip();
        Fl::load(&h, &l)
    };
    (0..n)
        .map(|i| {
            let fs: Vec<Fl<DV, B>> = (0..=NT).map(|c| load(c, i)).collect();
            Fl(std::array::from_fn(|b| {
                let t: Vec<DV> = (1..=NT).map(|c| fs[c].0[b]).collect();
                T::from_vt_n(fs[0].0[b], &t)
            }))
        })
        .collect()
}

/// The planted quotient and square root of the relaxed product's own test (`tests/series.rs`) with NT tangents each:
/// coefficients and tangents are integers in [-1000, 1000] times 2^-floor(i/4), so every sum is exact and the
/// solutions are the planted ones bit for bit. Returns whether both are, in the value and in every tangent.
fn planted<T: Lane<S = Native>, const NT: usize>(n: usize, s0: usize, mutate: u8) -> bool {
    let mut r = Rng(11);
    let tab: Vec<Vec<f64>> = (0..3 * (1 + NT))
        .map(|_| (0..n * 8 * B).map(|_| (r.next_u64() % 2001) as f64 - 1000.0).collect())
        .collect();
    let g = |s: usize, c: usize, i: usize, p: usize| {
        DD::from_f64(tab[s * (1 + NT) + c][i * 8 * B + p] * exp2i(-((i / 4) as f64)))
    };
    let a = field_series::<T, NT>(n, |c, i, p| match (c, i) {
        (0, 0) => DD::ONE,
        (_, 0) => DD::ZERO,
        _ => g(0, c, i, p),
    });
    let y = field_series::<T, NT>(n, |c, i, p| g(1, c, i, p));
    let x = field_series::<T, NT>(n, |c, i, p| match (c, i) {
        (0, 0) => DD::from_f64(0.5),
        (_, 0) => DD::ZERO,
        _ => g(2, c, i, p),
    });
    let ry: Vec<Fl<T, B>> = (0..n).map(|k| cs_range(&a, &y, k, 0, k)).collect();
    let rx: Vec<Fl<T, B>> = (0..n).map(|k| cs_range(&x, &x, k, 0, k)).collect();
    let mut pa = Relaxed::<T, B>::with_min(n, s0);
    let mut px = Relaxed::<T, B>::with_min(n, s0);
    pa.mutate = mutate;
    px.mutate = mutate;
    let mut ys = vec![Fl::<T, B>::zero(); n];
    let mut xs = vec![Fl::<T, B>::zero(); n];
    for k in 0..n {
        ys[k] = if k == 0 {
            ry[0]
        } else {
            ry[k] - pa.sum(&a, &ys, k, 1, k)
        };
        xs[k] = match k {
            0 => x[0],
            1 => rx[1],
            _ => rx[k] - px.sum(&xs, &xs, k, 1, k - 1),
        };
        pa.step(&a, &ys, k);
        px.step(&xs, &xs, k);
    }
    same(&ys, &y, NT) && same(&xs, &x, NT)
}

/// Pass: the planted solutions are recovered in the value and in all three tangents, with squares from side 4 and
/// from the lanes' own `BLOCK_MIN` (n with two sides or more of them). Control: the first square dropped, they are not.
#[test]
fn relaxed_planted_exact_with_tangents() {
    let full = !common::emulated();
    let runs: Vec<(&str, usize, usize, bool, bool)> = vec![
        (
            "Dun<3>",
            300,
            4,
            planted::<Dun<3>, 3>(300, 4, 0),
            planted::<Dun<3>, 3>(300, 4, RELAXED_MUT_DROP),
        ),
        (
            "Qun<3>",
            300,
            4,
            planted::<Qun<3>, 3>(300, 4, 0),
            planted::<Qun<3>, 3>(300, 4, RELAXED_MUT_DROP),
        ),
        (
            "Qun<3>",
            600,
            Qu::BLOCK_MIN,
            planted::<Qun<3>, 3>(600, Qu::BLOCK_MIN, 0),
            planted::<Qun<3>, 3>(600, Qu::BLOCK_MIN, RELAXED_MUT_DROP),
        ),
        (
            "Oun<3>",
            300,
            Ou::BLOCK_MIN,
            planted::<Oun<3>, 3>(300, Ou::BLOCK_MIN, 0),
            planted::<Oun<3>, 3>(300, Ou::BLOCK_MIN, RELAXED_MUT_DROP),
        ),
    ];
    let own = full.then(|| {
        (
            planted::<Dun<3>, 3>(2100, Du::BLOCK_MIN, 0),
            planted::<Dun<3>, 3>(2100, Du::BLOCK_MIN, RELAXED_MUT_DROP),
        )
    });
    for (name, n, s0, ok, ctl) in &runs {
        println!("relaxed planted {name}, n {n}, squares from {s0}: recovered {ok}, control {ctl}");
        assert!(*ok, "{name}: planted solutions not recovered");
        assert!(!*ctl, "{name}: the dropped-square control did not fail");
    }
    if let Some((ok, ctl)) = own {
        println!(
            "relaxed planted Dun<3>, n 2100, squares from {}: recovered {ok}, control {ctl}",
            Du::BLOCK_MIN
        );
        assert!(ok && !ctl, "Dun<3> from its own squares");
    }
}

/// `Lane::NTD`, `BLOCK_MIN`, `tan_k`, `from_vt_n` and `Tangents` on the new lanes: N tangents on `Dun<N>` and
/// `Qun<N>` with the squares of `Du` and `Qu`, and `Oun<N>` with those of `Ou`; `from_vt_n` and `tan_k` round-trip a double-double value and tangents
/// exactly, and `from_tangents`, `value` and `tangent` a value and tangents of the lane's precision, on the one-
/// and the N-tangent lanes alike (tangents past those given are zero).
#[test]
fn tangent_counts_and_round_trips() {
    assert_eq!(
        [
            <Dun<N> as Lane>::NTD,
            <Qun<N> as Lane>::NTD,
            <Dun<1> as Lane>::NTD,
            <Qun<2> as Lane>::NTD
        ],
        [N, N, 1, 2]
    );
    assert_eq!(
        [
            <Dun<N> as Lane>::BLOCK_MIN,
            <Du as Lane>::BLOCK_MIN,
            <Qun<N> as Lane>::BLOCK_MIN,
            <Qu as Lane>::BLOCK_MIN,
            <Oun<N> as Lane>::BLOCK_MIN,
            <Ou as Lane>::BLOCK_MIN
        ],
        [512, 512, 64, 64, 16, 16]
    );
    let mut r = Rng(5);
    let t: Vec<DV> = (0..N).map(|_| DV::rand(&mut r, 0.0)).collect();
    let v = DV::rand(&mut r, 1.0);
    let zero = DV::zero().bits();
    for (name, x, y) in [
        (
            "Dun",
            Dun::<N>::from_vt_n(v, &t[..N - 1]).val(),
            Dun::<N>::from_vt_n(v, &t[..N - 1]).tan_k(N - 1),
        ),
        (
            "Qun",
            Qun::<N>::from_vt_n(v, &t[..N - 1]).val(),
            Qun::<N>::from_vt_n(v, &t[..N - 1]).tan_k(N - 1),
        ),
    ] {
        assert_eq!(x.bits(), v.bits(), "{name}: the value");
        assert_eq!(y.bits(), zero, "{name}: a tangent past those given is zero");
    }
    let (dx, qx) = (Dun::<N>::from_vt_n(v, &t), Qun::<N>::from_vt_n(v, &t));
    for k in 0..N {
        assert_eq!(dx.tan_k(k).bits(), t[k].bits(), "Dun tangent {k}");
        assert_eq!(qx.tan_k(k).bits(), t[k].bits(), "Qun tangent {k}");
    }
    assert_eq!(
        (dx.tan_k(N).bits(), qx.tan_k(N).bits()),
        (zero.clone(), zero.clone()),
        "tangent N is zero"
    );
    let (q, qt): (QV, Vec<QV>) = (QV::rand(&mut r, 1.0), (0..N).map(|_| QV::rand(&mut r, 0.0)).collect());
    let y = Qun::<N>::from_tangents(q, &qt);
    assert!(y.value().bits() == q.bits() && (0..N).all(|k| y.tangent(k).bits() == qt[k].bits()));
    let u = Qu::from_tangents(q, &qt[..1]);
    assert!(u.value().bits() == q.bits() && u.tangent(0).bits() == qt[0].bits());
    let (dv, dt): (DV, Vec<DV>) = (DV::rand(&mut r, 1.0), (0..N).map(|_| DV::rand(&mut r, 0.0)).collect());
    let z = Dun::<N>::from_tangents(dv, &dt);
    assert!(z.value().bits() == dv.bits() && (0..N).all(|k| z.tangent(k).bits() == dt[k].bits()));
    let w = Du::from_tangents(dv, &dt[..1]);
    assert!(w.value().bits() == dv.bits() && w.tangent(0).bits() == dt[0].bits());
    // coef_od: the value, then each tangent
    let od = |x: multidouble::native::OV| x.c.map(|p| p.to_array().map(f64::to_bits));
    assert!(od(y.coef_od(0)) == od(multidouble::native::OV::from_qv(q)));
    assert!((0..N).all(|k| od(y.coef_od(1 + k)) == od(multidouble::native::OV::from_qv(qt[k]))));
    assert!((0..N).all(|k| od(z.coef_od(1 + k)) == od(multidouble::native::OV::from_dv(dt[k]))));
    assert!(od(z.coef_od(N + 1)) == od(multidouble::native::OV::zero()));
    // coef: the value rounded to double-double, then each tangent, as `coef_qd` rounded, at every index, on each lane
    let rd = |x: DV| x.bits();
    for k in 0..=N + 1 {
        let (want_q, want_d) = match k {
            0 => (rd(y.val()), rd(z.val())),
            k if k <= N => (rd(y.tan_k(k - 1)), rd(z.tan_k(k - 1))),
            _ => (zero.clone(), zero.clone()),
        };
        assert_eq!(rd(y.coef(k)), want_q, "Qun coef {k}");
        assert_eq!(rd(y.coef_qd(k).to_dv()), want_q, "Qun coef_qd {k} rounded");
        assert_eq!(rd(z.coef(k)), want_d, "Dun coef {k}");
    }
}

/// `Counted<L>` carries L's tangents (`NTD`, `tan_k`, `from_vt_n` forwarded): the generic code of `tangents_case`,
/// its refined solve included, run on `Counted<L>` gives L's value and every tangent, to the bit. Control: a
/// tangent against the next one (mod N) differs in every output, so a `Counted` that kept one tangent would fail.
fn counted_case<L: MatLane<S = Native>>(name: &str, seed: u64) {
    let mut r = Rng(seed);
    let (d, lu) = matrix(&mut r);
    let (xv, yv) = (field::<DV>(&mut r, 0.0), field::<DV>(&mut r, 1.5));
    let xt: Vec<Fl<DV, B>> = (0..N).map(|_| field(&mut r, 0.0)).collect();
    let yt: Vec<Fl<DV, B>> = (0..N).map(|_| field(&mut r, 0.0)).collect();
    let ov = DV::rand(&mut r, 2.0);
    let ot: Vec<DV> = (0..N).map(|_| DV::rand(&mut r, 0.0)).collect();
    fn run<T: MatLane<S = Native>>(
        (xv, xt): (&Fl<DV, B>, &[Fl<DV, B>]),
        (yv, yt): (&Fl<DV, B>, &[Fl<DV, B>]),
        (ov, ot): (DV, &[DV]),
        (d, lu): (&DMat<Native, B>, &DDLu),
    ) -> Vec<Vec<Vec<u64>>> {
        compute(
            &Fl::<T, B>::from_vt_n(xv, xt),
            &Fl::<T, B>::from_vt_n(yv, yt),
            T::from_vt_n(ov, ot),
            d,
            lu,
        )
        .iter()
        .map(|f| {
            std::iter::once(bits(&f.val()))
                .chain((0..N).map(|k| bits(&f.tan_k(k))))
                .collect()
        })
        .collect()
    }
    let args = ((&xv, &xt[..]), (&yv, &yt[..]), (ov, &ot[..]), (&d, &lu));
    let (own, counted) = (
        run::<L>(args.0, args.1, args.2, args.3),
        run::<Counted<L>>(args.0, args.1, args.2, args.3),
    );
    let same = own.iter().zip(&counted).all(|(a, c)| a == c);
    let control = own
        .iter()
        .map(|o| (0..N).filter(|&k| o[1 + k] != o[1 + (k + 1) % N]).count())
        .sum::<usize>();
    println!(
        "{name}: Counted gives the lane's bits: {same}; control {control} of {}",
        own.len() * N
    );
    assert!(same, "{name}: Counted<L> is not L, bit for bit");
    assert_eq!(
        control,
        own.len() * N,
        "{name}: the control did not differ in every output"
    );
}

#[test]
fn counted_keeps_every_tangent() {
    assert_eq!(
        [
            <Counted<Dun<N>> as Lane>::NTD,
            <Counted<Qun<N>> as Lane>::NTD,
            <Counted<Du> as Lane>::NTD
        ],
        [N, N, 1]
    );
    counted_case::<Dun<N>>("Counted<Dun<4>>", 61);
    counted_case::<Qun<N>>("Counted<Qun<4>>", 62);
}
