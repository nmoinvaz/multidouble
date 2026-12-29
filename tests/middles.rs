//! The order-k sums of a jet recurrence with their middle terms formed ahead (`field::Middles`), against the plain
//! sums (`cs_range_at`, `cs_w_at`, `cs_sq_at`) and against a recurrence whose solution is known, on `Jet`, `QJet` and
//! `OJet`, on every backend.
mod common;
use common::{fnv, Rng};
use multidouble::dd::DD;
use multidouble::dual::{Counted, Lane};
use multidouble::field::{cs_range_at, cs_sq_at, cs_w_at, Fl, MidSum, Middles, SumAt};
use multidouble::jet::{Jet, OJet, QJet};
use multidouble::od::OD;
use multidouble::ov::OV;
use multidouble::simd::{self, Kernel, Simd};

/// lane vectors per field
const B: usize = 2;

type F<T> = Fl<T, B>;
type Series<T> = Vec<F<T>>;

/// f64 parts of T's coefficients
fn parts<T: Lane>() -> i32 {
    if T::VAL_OD {
        8
    } else if T::VAL_QD {
        4
    } else {
        2
    }
}

/// n fields of jets whose coefficients are g()
fn series<T: Lane>(n: usize, mut g: impl FnMut() -> OD) -> Series<T> {
    let mut jet = || {
        let mut x = T::zero();
        for k in 0..T::NJ {
            x.set_coef_od(k, OV::from_lanes(&std::array::from_fn(|_| g())));
        }
        x
    };
    (0..n).map(|_| Fl(std::array::from_fn(|_| jet()))).collect()
}

fn whole(r: &mut Rng) -> OD {
    OD::from_dd(DD::from_f64((r.sym() * 1048576.0).round()))
}

/// in (-1, 1), every part in use
fn full(r: &mut Rng) -> OD {
    let mut x = [r.sym(); 8];
    for i in 1..8 {
        x[i] = x[i - 1] * 2f64.powi(-53) * r.sym();
    }
    OD::new(x)
}

/// coefficient k of every value
fn coefs<T: Lane>(f: &F<T>, k: usize) -> Vec<OD> {
    let c = f.coef_od(k);
    (0..8 * B).map(|i| c.get(i)).collect()
}

fn weight(i: usize) -> f64 {
    (3 * i + 1) as f64
}

/// the forms of a sum: whole, a range, a weighted range, a square, and an x shorter than the indices
const FORMS: [&str; 5] = ["whole", "range", "weighted", "square", "short x"];

/// Coefficient k of each form at each index j < n: (form, terms, by `Middles` from the series of `ahead`, by the plain
/// sum), the edge terms and the plain sums from x and y
fn each_form<T: Lane>(
    [x, y]: [&Series<T>; 2],
    ahead: [&Series<T>; 2],
    n: usize,
    k: usize,
) -> Vec<(usize, usize, Vec<OD>, Vec<OD>)> {
    let short = n / 3;
    let mid = Middles::new(
        &[
            MidSum::new(ahead[0], ahead[1]),
            MidSum::new(ahead[0], ahead[1]).range(1, 2),
            MidSum::new(ahead[0], ahead[1]).range(2, 1).weighted(&weight),
            MidSum::sq(ahead[0]),
            MidSum::new(&ahead[0][..short], ahead[1]),
        ],
        n,
        k,
    );
    let mut out = Vec::new();
    for j in 0..n {
        for form in 0..FORMS.len() {
            let (mut a, mut b) = (F::<T>::zero(), F::<T>::zero());
            let (lo, hi) = match form {
                1 if j >= 3 => (1, j - 2),
                2 if j >= 3 => (2, j - 1),
                1 | 2 => continue,
                4 => (0, j.min(short - 1)),
                _ => (0, j),
            };
            match form {
                2 => {
                    mid.sum_at(2, SumAt::new(&mut a, x, y, j).range(lo, hi).weighted(&weight));
                    cs_w_at(&mut b, x, y, j, lo, hi, weight, k);
                }
                3 => {
                    mid.sum_at(3, SumAt::sq(&mut a, x, j));
                    cs_sq_at(&mut b, x, j, k);
                }
                4 => {
                    mid.sum_at(4, SumAt::new(&mut a, &x[..short], y, j).range(lo, hi));
                    cs_range_at(&mut b, x, y, j, lo, hi, k);
                }
                _ => {
                    mid.sum_at(form, SumAt::new(&mut a, x, y, j).range(lo, hi));
                    cs_range_at(&mut b, x, y, j, lo, hi, k);
                }
            }
            out.push((form, hi + 1 - lo, coefs(&a, k), coefs(&b, k)));
        }
    }
    out
}

/// x with its order-1 coefficient at index 2 moved by d
fn moved<T: Lane>(x: &Series<T>, d: f64) -> Series<T> {
    let mut x = x.clone();
    let c = x[2].coef_od(1) + Fl::splat(DD::from_f64(d));
    x[2].set_coef_od(1, &c);
    x
}

/// The words of the results of T's checks on one backend: the sums of whole numbers must equal the plain sums, those
/// of full-width coefficients agree with them to `terms (k + 1) 2^(6 - 53 parts)` times the largest weight, and each
/// check must fail with one middle coefficient moved
fn sums<T: Lane>(n: usize, seed: u64, name: &str) -> Vec<u64> {
    let mut r = Rng(seed);
    let (xi, yi) = (series::<T>(n, || whole(&mut r)), series::<T>(n, || whole(&mut r)));
    let (xf, yf) = (series::<T>(n, || full(&mut r)), series::<T>(n, || full(&mut r)));
    let (xi1, xf1) = (moved(&xi, 1.0), moved(&xf, 2f64.powi(20 - 53 * parts::<T>())));
    let mut words = Vec::new();
    let mut worst = 0.0f64;
    for k in 0..T::NJ {
        let exact = |ahead: &Series<T>| -> [usize; 5] {
            let mut bad = [0; 5];
            for (form, _, a, b) in each_form([&xi, &yi], [ahead, &yi], n, k) {
                bad[form] += a.iter().zip(&b).filter(|(p, q)| p.x != q.x).count();
            }
            bad
        };
        assert_eq!(exact(&xi), [0; 5], "{name}, order {k}: whole numbers, {FORMS:?}");
        let mut close = |ahead: &Series<T>, keep: bool| -> [usize; 5] {
            let mut bad = [0; 5];
            for (form, terms, a, b) in each_form([&xf, &yf], [ahead, &yf], n, k) {
                let w = if form == 2 { weight(n) } else { 1.0 };
                let tol = (terms * (k + 1)) as f64 * w * 2f64.powi(6 - 53 * parts::<T>());
                for (p, q) in a.iter().zip(&b) {
                    let e = (*p - *q).x[0].abs() / tol;
                    bad[form] += (e.is_nan() || e > 1.0) as usize;
                    if keep {
                        worst = worst.max(e);
                        words.extend(p.x.map(f64::to_bits));
                    }
                }
            }
            bad
        };
        assert_eq!(
            close(&xf, true),
            [0; 5],
            "{name}, order {k}: full-width coefficients, {FORMS:?}"
        );
        if k >= 2 {
            let (e, c) = (exact(&xi1), close(&xf1, false));
            assert!(
                e.iter().chain(&c).all(|&b| b > 0),
                "{name}, order {k}: control, a middle coefficient moved: {e:?} {c:?} values caught, {FORMS:?}"
            );
        }
    }
    println!("{name}: {n} indices, the largest error {worst:.1e} of its bound");
    words
}

/// The recurrence y' = y^2, y(0) = 1/2 + h, solved one jet order at a time with `Middles`
fn recurrence<T: Lane>(n: usize) -> Series<T> {
    let y0: F<T> = Fl([T::var(DD::from_f64(0.5)); B]);
    let mut y = vec![F::<T>::zero(); n + 1];
    for k in 0..T::NJ {
        let mid = Middles::new(&[MidSum::sq(&y)], n, k);
        y[0].copy_at(&y0, k);
        for j in 0..n {
            let mut s = F::<T>::zero();
            mid.sum_at(0, SumAt::sq(&mut s, &y, j));
            s.div_at(&F::<T>::splat(DD::from_f64((j + 1) as f64)), k, &mut y[j + 1]);
        }
    }
    y
}

/// The largest relative error of `recurrence`'s y, in units of 2^(-53 parts), against y_j = (1/2 + h)^(j + 1), infinite
/// where a coefficient is NaN, and y's words
fn misses<T: Lane>(y: &Series<T>) -> (f64, Vec<u64>) {
    let (mut worst, mut words) = (0.0f64, Vec::new());
    for (j, yj) in y.iter().enumerate() {
        // C(j + 1, k) 2^(k - j - 1)
        let mut want = DD::from_f64(2f64.powi(-(j as i32) - 1));
        for k in 0..T::NJ {
            for v in coefs(yj, k) {
                let e = (v - OD::from_dd(want)).x[0].abs();
                let e = if want.hi == 0.0 { e } else { e / want.hi } * 2f64.powi(53 * parts::<T>());
                worst = worst.max(if e.is_nan() { f64::INFINITY } else { e });
                words.extend(v.x.map(f64::to_bits));
            }
            let left = (j + 1).saturating_sub(k);
            want = want.mul_f(2.0 * left as f64) / DD::from_f64((k + 1) as f64);
        }
    }
    (worst, words)
}

/// both checks on one backend, and a hash of every value they formed
#[derive(Clone)]
struct Every;

impl Kernel for Every {
    type Output = [u64; 6];
    #[inline(always)]
    fn run<S: Simd>(self) -> [u64; 6] {
        fn both<T: Lane>(n: usize, seed: u64, name: &str) -> [u64; 2] {
            let s = sums::<T>(n, seed, name);
            let mut y = recurrence::<T>(n);
            let (e, r) = misses(&y);
            println!("{name}: recurrence of {n} steps, the largest error {e:.2} ulp");
            assert!(e <= 16.0 * n as f64, "{name}: the recurrence errs by {e} ulp");
            y[n / 2].set_coef_od(2, &Fl::splat(DD::from_f64(f64::NAN)));
            assert!(
                misses(&y).0 > 16.0 * n as f64,
                "{name}: control, a NaN coefficient passed"
            );
            [fnv(&s), fnv(&r)]
        }
        let (d, q, o) = (
            both::<Jet<S, 5>>(40, 1, "Jet<5>"),
            both::<QJet<S, 5>>(80, 2, "QJet<5>"),
            both::<OJet<S, 6>>(24, 3, "OJet<6>"),
        );
        [d[0], d[1], q[0], q[1], o[0], o[1]]
    }
}

/// Pass, written before the first run: on `Jet<5>`, `QJet<5>` and `OJet<6>`, at every order and index, a whole sum, a
/// range, a weighted range, a square and a sum with a short x equal the plain sums where the coefficients are whole
/// numbers, and agree with them to `terms (k + 1) 2^(6 - 53 parts)` (times the largest weight) where they are of full
/// width. The lengths take `QJet` and `OJet` past `BLOCK_MIN`, so that both ways of forming the products run. The
/// recurrence y' = y^2, y(0) = 1/2 + h, solved order by order, gives (1/2 + h)^(j + 1) to 16 ulp a step. Every value
/// has the same bits on every backend. Controls: one middle coefficient moved, by 1 among the whole numbers and by
/// 2^(20 - 53 parts) among the others, must fail each form of the check at every order from 2; and one coefficient of
/// the recurrence's solution made NaN must fail its bound.
#[test]
fn middles_and_edges_are_the_sums() {
    let ran = std::thread::Builder::new()
        .stack_size(64 << 20)
        .spawn(|| simd::for_each_available(Every))
        .unwrap()
        .join()
        .unwrap_or_else(|e| std::panic::resume_unwind(e));
    assert_eq!(ran.iter().map(|r| r.0).collect::<Vec<_>>(), simd::available());
    for r in &ran {
        assert_eq!(r.1, ran[0].1, "{} against {}", r.0, ran[0].0);
    }
}

type Native = simd::Native;

/// Pass: the values of `OJet<6>` have the same bits on pools of one and of four threads. Control: other inputs give
/// other bits.
#[test]
fn threads_do_not_change_the_bits() {
    let on = |threads: usize, seed: u64| {
        let pool = rayon::ThreadPoolBuilder::new()
            .num_threads(threads)
            .stack_size(16 << 20)
            .build()
            .unwrap();
        pool.install(|| fnv(&sums::<OJet<Native, 6>>(24, seed, "OJet<6>")))
    };
    let one = on(1, 7);
    assert_eq!(one, on(4, 7));
    assert_ne!(one, on(4, 8), "control: other inputs gave the same bits");
}

/// Pass: a lane whose coefficients cannot be borrowed (`Counted`) and orders 0 and 1 take the plain sum bit for bit,
/// each product counted once.
#[test]
fn lanes_without_coefficients_take_the_plain_sum() {
    use multidouble::dual::take_counts;
    type C = Counted<QJet<Native, 4>>;
    let mut r = Rng(11);
    let (x, y) = (series::<C>(12, || full(&mut r)), series::<C>(12, || full(&mut r)));
    for k in 0..4 {
        let (mut a, mut b) = (F::<C>::zero(), F::<C>::zero());
        take_counts();
        cs_range_at(&mut b, &x, &y, 11, 0, 11, k);
        let plain = take_counts();
        Middles::new(&[MidSum::new(&x, &y)], 12, k).sum_at(0, SumAt::new(&mut a, &x, &y, 11));
        assert_eq!(plain, take_counts());
        assert!(plain.iter().any(|&c| c > 0), "the counts compare nothing");
        assert!(coefs(&a, k).iter().zip(&coefs(&b, k)).all(|(p, q)| p.x == q.x));
    }
}

/// Pass, written before the first run: at the index 0, whose one term is a square's middle one, order 2 of
/// (2^1023 + 2^-1022 h^2)^2 and order 3 of (2^1023 h + 2^-1022 h^2)^2 are 4, as the plain sum has them, on every jet:
/// neither the edge terms nor the middle ones overflow where the sum does not. Control: with 1 for 2^-1022 the sum
/// itself overflows and is not finite.
#[test]
fn a_square_at_the_top_of_the_range() {
    fn run<T: Lane>(name: &str) {
        let square = |k: usize, small: f64| {
            let mut x = T::zero();
            let mut set = |i: usize, v: f64| x.set_coef_od(i, OV::from_lanes(&[OD::from_dd(DD::from_f64(v)); 8]));
            set(k - 2, 2f64.powi(1023));
            set(2, small);
            let x: Series<T> = vec![Fl([x; B])];
            let (mut a, mut b) = (F::<T>::zero(), F::<T>::zero());
            Middles::new(&[MidSum::sq(&x)], 1, k).sum_at(0, SumAt::sq(&mut a, &x, 0));
            cs_sq_at(&mut b, &x, 0, k);
            [coefs(&a, k), coefs(&b, k)]
        };
        for k in [2, 3] {
            let small = 2f64.powi(-1022);
            let four = |v: &Vec<OD>| v.iter().all(|c| c.x == OD::from_dd(DD::from_f64(4.0)).x);
            let got = square(k, small);
            assert!(
                got.iter().all(four),
                "{name}, order {k}: {:?}",
                [got[0][0].x[0], got[1][0].x[0]]
            );
            assert!(!square(k, 1.0)[0][0].x[0].is_finite(), "{name}, order {k}: control");
        }
    }
    run::<Jet<Native, 4>>("Jet<4>");
    run::<QJet<Native, 4>>("QJet<4>");
    run::<OJet<Native, 4>>("OJet<4>");
}

/// Pass: fields with no lane vectors form and finish their sums at every order without a panic
#[test]
fn fields_without_lane_vectors_have_empty_sums() {
    let x: Vec<Fl<QJet<Native, 4>, 0>> = vec![Fl([]); 8];
    for k in 0..4 {
        let mid = Middles::new(&[MidSum::new(&x, &x), MidSum::sq(&x)], 8, k);
        for j in 0..8 {
            mid.sum_at(0, SumAt::new(&mut Fl([]), &x, &x, j));
            mid.sum_at(1, SumAt::sq(&mut Fl([]), &x, j));
        }
    }
}

/// `sum_at` refuses a sum with other terms than those formed ahead: another range, a square or a weight not declared,
/// and an index not formed
#[test]
fn a_sum_with_other_terms_is_refused() {
    type T = QJet<Native, 4>;
    let mut r = Rng(13);
    let x = series::<T>(8, || full(&mut r));
    let mid = Middles::new(&[MidSum::new(&x, &x).range(1, 0)], 7, 2);
    let taken = |f: &dyn Fn(&mut F<T>)| {
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| f(&mut F::<T>::zero()))).is_ok()
    };
    assert!(taken(&|o| mid.sum_at(0, SumAt::new(o, &x, &x, 6).range(1, 6))));
    assert!(taken(&|o| mid.sum_at(0, SumAt::new(o, &x, &x, 0).range(1, 0))));
    assert!(!taken(&|o| mid.sum_at(0, SumAt::new(o, &x, &x, 6))));
    assert!(!taken(&|o| mid.sum_at(0, SumAt::new(o, &x, &x, 6).range(1, 5))));
    assert!(!taken(&|o| mid.sum_at(0, SumAt::sq(o, &x, 6))));
    assert!(!taken(
        &|o| mid.sum_at(0, SumAt::new(o, &x, &x, 6).range(1, 6).weighted(&weight))
    ));
    assert!(!taken(&|o| mid.sum_at(0, SumAt::new(o, &x, &x, 7).range(1, 7))));
}

/// Control with the crate's built-in breakage: with the products of order 1 left out of the terms formed ahead
/// (`dual::mutate::JET_MIDDLE`) the recurrence misses its known solution.
#[cfg(feature = "mutate")]
#[test]
fn control_a_middle_order_left_out_is_caught() {
    use multidouble::dual::mutate;
    let n = 24;
    mutate::set(mutate::JET_MIDDLE);
    let bad = misses(&recurrence::<OJet<Native, 6>>(n)).0;
    mutate::set(0);
    let good = misses(&recurrence::<OJet<Native, 6>>(n)).0;
    println!("the largest error: {bad:.1e} ulp without order 1, {good:.2} with it");
    assert!(bad > 1e100 && good <= 16.0 * n as f64);
}

/// Seconds of all orders of four squares' sums at n indices, by the plain sums split over threads and with the middle
/// terms formed ahead, and the change in time; reported, not asserted
#[test]
#[ignore]
fn middles_timing() {
    fn run<T: Lane>(n: usize, name: &str) {
        let mut r = Rng(17);
        let xs: Vec<Series<T>> = (0..4).map(|_| series::<T>(n, || full(&mut r))).collect();
        let time = |f: &dyn Fn()| {
            let t = std::time::Instant::now();
            f();
            t.elapsed().as_secs_f64()
        };
        let plain = || {
            for k in 0..T::NJ {
                for j in 0..n {
                    for x in &xs {
                        let mut out = F::<T>::zero();
                        multidouble::field::cs_at_par(&mut out, x, &xs[0], j, k);
                        std::hint::black_box(&out);
                    }
                }
            }
        };
        let ahead = || {
            for k in 0..T::NJ {
                let sums: Vec<MidSum<T, B>> = xs.iter().map(|x| MidSum::new(x, &xs[0])).collect();
                let mid = Middles::new(&sums, n, k);
                for j in 0..n {
                    for (s, x) in xs.iter().enumerate() {
                        let mut out = F::<T>::zero();
                        mid.sum_at(s, SumAt::new(&mut out, x, &xs[0], j));
                        std::hint::black_box(&out);
                    }
                }
            }
        };
        let (mut a, mut b) = (f64::MAX, f64::MAX);
        for _ in 0..3 {
            a = a.min(time(&plain));
            b = b.min(time(&ahead));
        }
        println!(
            "{name}, {n} indices: plain {a:.4} s, middles ahead {b:.4} s ({:+.1}%)",
            100.0 * (b / a - 1.0)
        );
    }
    for n in [8, 16, 24, 32, 64] {
        run::<OJet<Native, 24>>(n, "OJet<24>");
    }
    for n in [24, 64, 128] {
        run::<QJet<Native, 24>>(n, "QJet<24>");
        run::<Jet<Native, 24>>(n, "Jet<24>");
    }
}
