//! `HessenbergCLu` against the dense complex LU's pivots and against known solutions of T x = b and T^T x = b.
#![allow(clippy::needless_range_loop)]
mod common;
use common::Rng;
use multidouble::dd::DD;
use multidouble::linalg::{clu_pivots, ld_for, HessenbergCLu, HessenbergControl};

type C = (DD, DD);

fn mul(a: C, b: C) -> C {
    (a.0 * b.0 - a.1 * b.1, a.0 * b.1 + a.1 * b.0)
}

/// nb, nblocks, border
struct Shape(usize, usize, usize);

impl Shape {
    fn n(&self) -> usize {
        self.0 * self.1 + self.2
    }
}

/// a row-major T of the shape's structure: rows of unequal size, and each block's first diagonal entry tiny, so that
/// an elimination without interchanges loses its digits
fn matrix(s: &Shape, seed: u64) -> Vec<C> {
    let (nb, n, m) = (s.0, s.n(), s.0 * s.1);
    let mut r = Rng(seed);
    let mut t = vec![(DD::from_f64(0.0), DD::from_f64(0.0)); n * n];
    for i in 0..n {
        let scale = 2f64.powi((r.next_u64() % 17) as i32 - 8);
        for j in 0..n {
            if i < m && j < m && i / nb > j / nb + 1 {
                continue;
            }
            let v = |r: &mut Rng| DD::new(r.sym() * scale, r.sym() * scale * 1e-17);
            t[i * n + j] = (v(&mut r), v(&mut r));
        }
    }
    for i in (0..m).step_by(nb.max(1)) {
        t[i * n + i] = (DD::from_f64(1e-25), DD::from_f64(0.0));
    }
    t
}

fn factor(s: &Shape, t: &[C], control: HessenbergControl) -> HessenbergCLu {
    let (nb, n) = (s.0, s.n());
    let rows = |g: usize, [rh, rl, ih, il]: [&mut [f64]; 4]| {
        let first = if g < s.1 { g.saturating_sub(1) * nb } else { 0 };
        let count = if g < s.1 { nb } else { s.2 };
        assert_eq!(rh.len(), count * (n - first));
        for q in 0..count {
            for j in first..n {
                let (v, at) = (t[(g * nb + q) * n + j], q * (n - first) + j - first);
                (rh[at], rl[at], ih[at], il[at]) = (v.0.hi, v.0.lo, v.1.hi, v.1.lo);
            }
        }
        Ok(())
    };
    HessenbergCLu::factor_control(s.0, s.1, s.2, rows, true, control).unwrap()
}

fn solve(lu: &HessenbergCLu, b: &[C], transpose: bool) -> Vec<C> {
    let mut p: [Vec<f64>; 4] = [
        b.iter().map(|v| v.0.hi).collect(),
        b.iter().map(|v| v.0.lo).collect(),
        b.iter().map(|v| v.1.hi).collect(),
        b.iter().map(|v| v.1.lo).collect(),
    ];
    let [a, c, d, e] = &mut p;
    lu.solve([a, c, d, e], transpose).unwrap();
    (0..b.len())
        .map(|i| (DD::new(p[0][i], p[1][i]), DD::new(p[2][i], p[3][i])))
        .collect()
}

/// max |x - y| over max |y| for x = solve(T y), or of T^T
fn error(s: &Shape, t: &[C], lu: &HessenbergCLu, transpose: bool) -> f64 {
    let n = s.n();
    let mut r = Rng(7);
    let y: Vec<C> = (0..n).map(|_| (DD::from_f64(r.sym()), DD::from_f64(r.sym()))).collect();
    let mut b = vec![(DD::from_f64(0.0), DD::from_f64(0.0)); n];
    for i in 0..n {
        for j in 0..n {
            let v = if transpose {
                mul(t[j * n + i], y[j])
            } else {
                mul(t[i * n + j], y[j])
            };
            b[i] = (b[i].0 + v.0, b[i].1 + v.1);
        }
    }
    let x = solve(lu, &b, transpose);
    let size = |re: f64, im: f64| re.hypot(im);
    let top = y.iter().map(|v| size(v.0.hi, v.1.hi)).fold(0.0, f64::max);
    x.iter()
        .zip(&y)
        .map(|(x, y)| size((x.0 - y.0).hi, (x.1 - y.1).hi))
        .fold(0.0, |a, e| if e > a || e.is_nan() { e } else { a })
        / top
}

/// |ln det - the dense LU's|, the phases compared mod 2 pi. The reference sums the dense LU's pivots in double-double:
/// `clu_logdet` adds pi to its f64 phase at every swap, which costs it up to 2e-12 here
fn det_error(s: &Shape, t: &[C], lu: &HessenbergCLu) -> f64 {
    let n = s.n();
    let ld = ld_for(n);
    let mut p = [(); 4].map(|_| vec![0.0; ld * n]);
    for i in 0..n {
        for j in 0..n {
            let v = t[i * n + j];
            (p[0][j * ld + i], p[1][j * ld + i], p[2][j * ld + i], p[3][j * ld + i]) = (v.0.hi, v.0.lo, v.1.hi, v.1.lo);
        }
    }
    let [a, b, c, d] = p;
    let piv = clu_pivots(n, ld, a, b, c, d, false).unwrap().1;
    let sum = |x: &[f64]| x.iter().fold(DD::from_f64(0.0), |s, &v| s + DD::from_f64(v));
    let swaps = piv.rows.iter().enumerate().filter(|&(k, &r)| r != k).count();
    let got = lu.logdet();
    let la = (sum(&piv.ln_abs) - DD::from_f64(got.0)).hi;
    let off = sum(&piv.arg) + DD::from_f64(std::f64::consts::PI * (swaps % 2) as f64) - DD::from_f64(got.1);
    let turn = DD::from_f64(2.0 * std::f64::consts::PI);
    let phase = (off - turn * DD::from_f64((off.hi / turn.hi).round())).hi;
    la.hypot(phase)
}

const SHAPES: [Shape; 8] = [
    Shape(6, 1, 0),
    Shape(6, 2, 1),
    Shape(6, 7, 0),
    Shape(6, 7, 1),
    Shape(10, 12, 1),
    Shape(8, 30, 0),
    Shape(3, 4, 2),
    Shape(17, 3, 1),
];

#[test]
fn hessenberg_matches_the_dense_lu() {
    for s in &SHAPES {
        let t = matrix(s, 11);
        let lu = factor(s, &t, HessenbergControl::None);
        let (d, x, xt) = (det_error(s, &t, &lu), error(s, &t, &lu, false), error(s, &t, &lu, true));
        assert!(
            d < 5e-13 && x < 1e-20 && xt < 1e-20,
            "nb {} blocks {} border {}: {d:e} {x:e} {xt:e}",
            s.0,
            s.1,
            s.2
        );
    }
}

#[test]
fn hessenberg_controls_are_caught() {
    for control in [HessenbergControl::SkipUpdate, HessenbergControl::NoPivot] {
        for s in &SHAPES[1..] {
            let t = matrix(s, 11);
            let lu = factor(s, &t, control);
            let (d, x) = (det_error(s, &t, &lu), error(s, &t, &lu, false));
            assert!(
                (d.is_nan() || d >= 5e-13) && (x.is_nan() || x >= 1e-20),
                "{control:?} nb {} blocks {} border {}: {d:e} {x:e}",
                s.0,
                s.1,
                s.2
            );
        }
    }
}

/// pivots whose scale is above and below 1, right-hand sides at both ends of the range
#[test]
fn hessenberg_solves_near_the_range_ends() {
    let s = Shape(1, 1, 0);
    let zero = DD::from_f64(0.0);
    for pivot in [0.625, 1.5, 3.0, 1e-3] {
        let t = vec![(DD::from_f64(pivot), zero)];
        let lu = factor(&s, &t, HessenbergControl::None);
        for rhs in [1.0, 2f64.powi(1023) * pivot.min(1.0), 1.7e308 * pivot.min(1.0), 1e-280] {
            for transpose in [false, true] {
                let x = solve(&lu, &[(DD::from_f64(rhs), zero)], transpose)[0];
                let want = rhs / pivot;
                assert!(
                    (x.0.hi / want - 1.0).abs() < 1e-15 && x.1.hi == 0.0,
                    "{rhs:e} / {pivot}: {:e}",
                    x.0.hi
                );
            }
        }
    }
}

#[test]
fn hessenberg_reports_bad_input() {
    let zero = |_: usize, _: [&mut [f64]; 4]| Ok(());
    assert!(HessenbergCLu::factor(3, 2, 0, zero, true).is_err());
    let fail = |_: usize, _: [&mut [f64]; 4]| Err("no rows".to_string());
    assert_eq!(HessenbergCLu::factor(3, 2, 0, fail, true).err().unwrap(), "no rows");
    let s = Shape(3, 2, 0);
    let t = matrix(&s, 3);
    let lu = factor(&s, &t, HessenbergControl::None);
    let mut short = [(); 4].map(|_| vec![0.0; s.n() - 1]);
    let [a, b, c, d] = &mut short;
    assert!(lu.solve([a, b, c, d], false).is_err());
}

/// the log-determinant's and the solves' bits on two systems; `nudge` flips a low bit of a matrix entry, high enough to
/// move an f64 logarithm, and the last bit of a right-hand side
fn outputs(nudge: bool) -> Vec<Vec<u64>> {
    let flip = |x: f64, bit: u32| {
        if nudge {
            f64::from_bits(x.to_bits() ^ (1 << bit))
        } else {
            x
        }
    };
    let mut out = vec![Vec::new(), Vec::new()];
    for s in [Shape(10, 5, 1), Shape(3, 3, 0)] {
        let mut t = matrix(&s, 5);
        t[1].0.hi = flip(t[1].0.hi, 20);
        let lu = factor(&s, &t, HessenbergControl::None);
        let (la, arg) = lu.logdet();
        out[0].extend([la.to_bits(), arg.to_bits()]);
        let mut r = Rng(9);
        let mut b: Vec<C> = (0..s.n())
            .map(|_| (DD::from_f64(r.sym()), DD::from_f64(r.sym())))
            .collect();
        b[0].0.hi = flip(b[0].0.hi, 0);
        for transpose in [false, true] {
            for v in solve(&lu, &b, transpose) {
                out[1].extend([v.0.hi, v.0.lo, v.1.hi, v.1.lo].map(f64::to_bits));
            }
        }
    }
    out
}

/// every backend gives these bits
#[test]
fn hessenberg_pinned_bits() {
    let names = ["HessenbergCLu logdet", "HessenbergCLu solves"];
    common::assert_pinned(
        &names,
        &outputs(false),
        &outputs(true),
        &[0x1722_0451_f481_8e85, 0x9034_16de_95ac_41b4],
    );
}
