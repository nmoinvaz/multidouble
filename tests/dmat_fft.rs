//! `DMat::use_fft`: the f64 lanes' products of a circulant or skew-circulant D by FFTs, against D x in
//! double-double, within their stated bound; its refusals; and the control of `dual::mutate::DMAT_FFT`.
mod common;

use common::Rng;
use multidouble::dd::DD;
use multidouble::dual::F8;
use multidouble::field::{DMat, Fl};
use multidouble::native::{Fu, Fun, V8};
use multidouble::simd::Native;

type DV = multidouble::native::DV;

/// D of order m with `D[i][j] = t(i - j)` for i >= j and `s t(i - j + m)` for i < j, as row-major hi / lo arrays,
/// with its first column t
fn circulant(r: &mut Rng, m: usize, s: f64) -> (Vec<f64>, Vec<f64>, Vec<DD>) {
    let t: Vec<DD> = (0..m).map(|_| r.dd(3)).collect();
    let mut d = vec![DD::ZERO; m * m];
    for i in 0..m {
        for j in 0..m {
            d[i * m + j] = if i >= j {
                t[i - j]
            } else if s < 0.0 {
                -t[i + m - j]
            } else {
                t[i + m - j]
            };
        }
    }
    let (h, l) = d.iter().map(|x| (x.hi, x.lo)).unzip();
    (h, l, t)
}

/// ||D||_2 = M max |lambda_k| from t's hi parts, by a direct DFT with libm's sines (a reference outside the code
/// under test), 1e-12 up
fn norm2(t: &[DD], s: f64) -> f64 {
    let m = t.len();
    let pi = std::f64::consts::PI;
    let mut big = 0.0f64;
    for k in 0..m {
        let (mut re, mut im) = (0.0, 0.0);
        for (n, tn) in t.iter().enumerate() {
            let a = pi * n as f64 * (if s < 0.0 { 1.0 } else { 0.0 } - 2.0 * k as f64) / m as f64;
            re += tn.hi * a.cos();
            im += tn.hi * a.sin();
        }
        big = big.max(re.hypot(im));
    }
    big * (1.0 + 1e-12)
}

/// The largest ratio, over the pairs of real parts the FFT form takes together, of `||y - D x||_2` to its bound
/// `(18 log2 M + 16) 2^-53 ||D||_2 ||x||_2`, with D x in double-double: on Fun<4> (pairs v and d0, d1 and d2, d3
/// alone), Fu (v and d) and F8 (v alone). The field's entries are uniform in [-1, 1].
fn fft_err<const B: usize>(seed: u64, s: f64) -> f64 {
    let m = 8 * B;
    let mut r = Rng(seed);
    let (h, l, t) = circulant(&mut r, m, s);
    let dense = DMat::<Native, B>::from_rows(&h, &l);
    let mut fft = dense.clone();
    assert_eq!(fft.use_fft(), Ok(s), "B {B}: the sign");
    assert!(fft.uses_fft());
    let mut vec8 = || V8::from_array(std::array::from_fn(|_| r.sym()));
    let f = Fl(std::array::from_fn(|_| Fun::<4> {
        v: vec8(),
        d: std::array::from_fn(|_| vec8()),
    }));
    let y4 = fft.apply(&f);
    let yu = fft.apply(&Fl(f.0.map(|x| Fu { v: x.v, d: x.d[0] })));
    let y8 = fft.apply(&Fl(f.0.map(|x| F8(x.v))));
    let lanes = |g: &dyn Fn(usize) -> V8| -> Vec<f64> { (0..m).map(|i| g(i / 8).to_array()[i % 8]).collect() };
    let x: Vec<Vec<f64>> = (0..5)
        .map(|c| lanes(&|b| if c == 0 { f.0[b].v } else { f.0[b].d[c - 1] }))
        .collect();
    let exact: Vec<Vec<DD>> = x
        .iter()
        .map(|x| {
            let y = dense.apply_dd(&Fl::<DV, B>::load(x, &vec![0.0; m]));
            (0..m).map(|i| y.get(i)).collect()
        })
        .collect();
    let bound = (18.0 * (m as f64).log2() + 16.0) * 2f64.powi(-53) * norm2(&t, s);
    // the ratio for got (parts a, b) against parts ca, cb of x (cb None: a part alone)
    let ratio = |ga: &[f64], gb: Option<&[f64]>, ca: usize, cb: Option<usize>| {
        let (mut e2, mut x2) = (0.0f64, 0.0f64);
        for i in 0..m {
            let ea = (DD::from_f64(ga[i]) - exact[ca][i]).hi;
            let eb = match (gb, cb) {
                (Some(g), Some(c)) => (DD::from_f64(g[i]) - exact[c][i]).hi,
                _ => 0.0,
            };
            e2 += ea * ea + eb * eb;
            x2 += x[ca][i] * x[ca][i] + cb.map_or(0.0, |c| x[c][i] * x[c][i]);
        }
        e2.sqrt() / (bound * x2.sqrt())
    };
    let g4: Vec<Vec<f64>> = (0..5)
        .map(|c| lanes(&|b| if c == 0 { y4.0[b].v } else { y4.0[b].d[c - 1] }))
        .collect();
    let (gu, gud) = (lanes(&|b| yu.0[b].v), lanes(&|b| yu.0[b].d));
    let g8 = lanes(&|b| y8.0[b].0);
    let r = [
        ratio(&g4[0], Some(&g4[1]), 0, Some(1)),
        ratio(&g4[2], Some(&g4[3]), 2, Some(3)),
        ratio(&g4[4], None, 4, None),
        ratio(&gu, Some(&gud), 0, Some(1)),
        ratio(&g8, None, 0, None),
    ];
    // f64::max would drop a NaN
    assert!(r.iter().all(|x| x.is_finite()), "B {B}: a ratio not finite, {r:?}");
    r.into_iter().fold(0.0, f64::max)
}

/// the largest `fft_err` over both signs and B = 1 to 6, 8, 10, 20, 40 and 48 (M 8 to 384; radices 4, 2, 3 and 5)
fn fft_err_all() -> f64 {
    let mut w = 0.0f64;
    for (k, s) in [-1.0, 1.0].into_iter().enumerate() {
        let seed = 9100 + 10 * k as u64;
        for e in [
            fft_err::<1>(seed, s),
            fft_err::<2>(seed, s),
            fft_err::<3>(seed, s),
            fft_err::<4>(seed, s),
            fft_err::<5>(seed, s),
            fft_err::<6>(seed, s),
            fft_err::<8>(seed, s),
            fft_err::<10>(seed, s),
            fft_err::<20>(seed, s),
            fft_err::<40>(seed, s),
            fft_err::<48>(seed, s),
        ] {
            w = w.max(e);
        }
    }
    w
}

/// The f64 lanes' products by FFTs are within their bound of D x, on circulant and skew-circulant matrices.
#[test]
fn fft_products_within_their_bound() {
    let w = fft_err_all();
    println!("largest error / bound: {w:.3e}");
    assert!(w <= 1.0, "an error of the FFT form's product above its bound");
}

/// Control (feature `mutate`): with the forward 8-point DFT's odd twiddles of the other direction
/// (`dual::mutate::DMAT_FFT`) the same check must fail.
#[cfg(feature = "mutate")]
#[test]
fn control_fft_wrong_twiddles() {
    use multidouble::dual::mutate;
    mutate::set(mutate::DMAT_FFT);
    let w = fft_err_all();
    mutate::set(0);
    println!("control: largest error / bound {w:.3e}");
    assert!(w > 1.0, "control: wrong twiddles not seen");
}

/// `DMat::use_fft` refuses a Toeplitz D that is neither circulant nor skew-circulant (and keeps the dense products,
/// bit for bit), a D off either form by 2^-70 of its largest entry, a D with an infinite or NaN entry, and an order
/// whose B is 0 or has a prime factor above 5; it takes one off by 2^-90.
#[test]
fn fft_refusals() {
    const B: usize = 6;
    let m = 8 * B;
    let mut r = Rng(9200);
    // Toeplitz with an independent upper triangle
    let v: Vec<f64> = (0..2 * m).map(|_| r.sym()).collect();
    let h: Vec<f64> = (0..m * m).map(|k| v[m + k / m - k % m]).collect();
    let dense = DMat::<Native, B>::from_rows(&h, &vec![0.0; m * m]);
    let mut d = dense.clone();
    assert!(matches!(d.use_fft(), Err(e) if e > 1e-3), "a Toeplitz D taken");
    assert!(!d.uses_fft());
    let f = Fl(std::array::from_fn(|_| {
        F8(V8::from_array(std::array::from_fn(|_| r.sym())))
    }));
    let (a, b) = (dense.apply(&f), d.apply(&f));
    for k in 0..B {
        assert_eq!(
            a.0[k].0.to_array().map(f64::to_bits),
            b.0[k].0.to_array().map(f64::to_bits)
        );
    }
    let (h, l, _) = circulant(&mut r, m, -1.0);
    let big = h.iter().fold(0.0f64, |a, x| a.max(x.abs()));
    for (bump, takes) in [(2f64.powi(-70), false), (2f64.powi(-90), true)] {
        let mut lb = l.clone();
        lb[m * m - 1] += bump * big;
        let mut d = DMat::<Native, B>::from_rows(&h, &lb);
        let got = d.use_fft();
        assert_eq!(got.is_ok(), takes, "bump {bump:e}: {got:?}");
        assert_eq!(d.uses_fft(), takes);
    }
    for bad in [f64::INFINITY, f64::NAN] {
        let mut hb = h.clone();
        hb[m + 2] = bad;
        let mut d = DMat::<Native, B>::from_rows(&hb, &l);
        assert_eq!(d.use_fft(), Err(f64::INFINITY), "entry {bad}");
        assert!(!d.uses_fft());
    }
    let mut r7 = Rng(9300);
    let (h, l, _) = circulant(&mut r7, 56, 1.0);
    let mut d = DMat::<Native, 7>::from_rows(&h, &l);
    assert!(matches!(d.use_fft(), Err(e) if e.is_nan()), "B 7 taken");
    assert!(!d.uses_fft());
    let mut d = DMat::<Native, 0>::from_rows(&[], &[]);
    assert!(matches!(d.use_fft(), Err(e) if e.is_nan()), "B 0 taken");
    assert!(!d.uses_fft());
}

/// `DMat::use_fft` takes a skew-circulant D scaled by a power of two to a largest entry at f64::MAX / (2 M) or
/// below, and at M f64::MIN_POSITIVE or above, and refuses it scaled once more past either end, as an infinite
/// defect.
#[test]
fn fft_refuses_a_largest_entry_out_of_range() {
    const B: usize = 6;
    let m = 8 * B;
    let (lo, hi) = (m as f64 * f64::MIN_POSITIVE, f64::MAX / (2 * m) as f64);
    let (h, l, _) = circulant(&mut Rng(9400), m, -1.0);
    let big = h.iter().fold(0.0f64, |a, x| a.max(x.abs()));
    let up = 2f64.powi((hi / big).log2().floor() as i32);
    let down = 2f64.powi((lo / big).log2().ceil() as i32);
    assert!(big * up <= hi && 2.0 * big * up > hi && big * down >= lo && 0.5 * big * down < lo);
    for (c, takes) in [(up, true), (2.0 * up, false), (down, true), (0.5 * down, false)] {
        let (hc, lc): (Vec<f64>, Vec<f64>) = h.iter().zip(&l).map(|(x, y)| (x * c, y * c)).unzip();
        let mut d = DMat::<Native, B>::from_rows(&hc, &lc);
        let got = d.use_fft();
        assert_eq!(got, if takes { Ok(-1.0) } else { Err(f64::INFINITY) }, "scale {c:e}");
        assert_eq!(d.uses_fft(), takes);
    }
}
