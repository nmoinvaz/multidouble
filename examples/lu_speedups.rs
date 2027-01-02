//! Time to factor a quad-double matrix (or with `od`, an octo-double one) of order n on one thread, by LAPACK's getf2
//! order (`QDLu::factor_unblocked`, `ODLu::factor_unblocked`) and by the blocked order with the trailing products by
//! Ozaki scheme II (`factor_blocked`), on the backend `simd::dispatch` picks. Each row is the least thread CPU time of
//! `RUNS` factorizations of each, the two alternating so that both see the same load (on macOS at the QoS class
//! user-interactive, which keeps the thread on a performance core), with the solve's largest error relative to max
//! |x_i| for each. Prints the run's settings, then one JSON object per n, the input of `scripts/lu_graph.py`:
//!
//! ```sh
//! cargo run --release --example lu_speedups > docs/qd-lu-aarch64.jsonl          # on ARM64
//! cargo run --release --example lu_speedups -- od > docs/od-lu-aarch64.jsonl    # (x86_64 on x86-64)
//! ```

use std::hint::black_box;

use multidouble::linalg::{self, ld_for, ODLu, QDLu};
use multidouble::od::{OdAcc, OD};
use multidouble::qd::{QdAcc, QD};

mod common;
use common::{machine, performance_core, thread_time, utc_date, Rng};

/// the orders timed, per format: each from below the order at which `factor` takes the blocked path
const NS_QD: [usize; 10] = [24, 32, 48, 64, 96, 128, 192, 256, 384, 512];
const NS_OD: [usize; 11] = [16, 24, 32, 48, 64, 96, 128, 192, 256, 384, 512];
const RUNS: usize = 7;

fn random_qd(r: &mut Rng) -> QD {
    QD::new([r.sym(), r.sym() * 1e-17, r.sym() * 1e-34, r.sym() * 1e-51])
}

/// The least thread CPU time of `RUNS` factorizations in getf2's order (`blocked` false) and the blocked one,
/// alternating, each of a fresh copy of the input made before its clock starts, and the error of each's solve.
fn time<I, L>(input: impl Fn() -> I, factor: impl Fn(bool, I) -> L, err: impl Fn(&L) -> f64) -> ([f64; 2], [f64; 2]) {
    let mut best = [f64::INFINITY; 2];
    let mut errs = [0.0; 2];
    for _ in 0..RUNS {
        for (v, slot) in best.iter_mut().enumerate() {
            let c = black_box(input());
            let t = thread_time();
            let lu = factor(v == 1, c);
            *slot = slot.min(thread_time() - t);
            errs[v] = err(black_box(&lu));
        }
    }
    (best, errs)
}

/// the largest |y_i - x_i| / max |x_i|, rejecting a non-finite one (f64::max would pass over a NaN)
fn solve_err(n: usize, d: impl Iterator<Item = f64>, scale: f64) -> f64 {
    d.map(|e| e / scale)
        .inspect(|e| assert!(e.is_finite(), "n = {n}: error {e}"))
        .fold(0.0, f64::max)
}

/// a random quad-double matrix made well conditioned by a diagonal shift, and b = A x for a random x: the timings and
/// errors of `time`
fn run_qd(n: usize) -> ([f64; 2], [f64; 2]) {
    let mut r = Rng(n as u64);
    let ld = ld_for(n);
    let mut c: [Vec<f64>; 4] = std::array::from_fn(|_| vec![0.0; ld * n]);
    for j in 0..n {
        for i in 0..n {
            let mut v = random_qd(&mut r);
            if i == j {
                v = v + QD::from_f64(2.0 + (n as f64).sqrt());
            }
            for (part, x) in c.iter_mut().zip(v.x) {
                part[j * ld + i] = x;
            }
        }
    }
    let at = |i: usize, j: usize| QD {
        x: std::array::from_fn(|q| c[q][j * ld + i]),
    };
    let x: Vec<QD> = (0..n).map(|_| random_qd(&mut r)).collect();
    let b: Vec<QD> = (0..n)
        .map(|i| (0..n).fold(QdAcc::zero(), |a, j| a.add_prod(at(i, j), x[j])).finish())
        .collect();
    let scale = x.iter().map(|v| v.x[0].abs()).fold(0.0, f64::max);
    let factor = |blocked: bool, cc| {
        if blocked {
            QDLu::factor_blocked(n, ld, cc, false)
        } else {
            QDLu::factor_unblocked(n, ld, cc, false)
        }
        .unwrap()
    };
    let err = |lu: &QDLu| {
        let mut y = b.clone();
        lu.solve(&mut y);
        solve_err(n, y.iter().zip(&x).map(|(g, w)| (*g - *w).to_f64().abs()), scale)
    };
    time(|| c.clone(), factor, err)
}

/// `run_qd` in octo-double
fn run_od(n: usize) -> ([f64; 2], [f64; 2]) {
    let mut r = Rng(n as u64);
    let ld = ld_for(n);
    let mut c: [Vec<f64>; 8] = std::array::from_fn(|_| vec![0.0; ld * n]);
    for j in 0..n {
        for i in 0..n {
            let mut v = r.od();
            if i == j {
                v = v + OD::from_f64(2.0 + (n as f64).sqrt());
            }
            for (part, x) in c.iter_mut().zip(v.x) {
                part[j * ld + i] = x;
            }
        }
    }
    let at = |i: usize, j: usize| OD {
        x: std::array::from_fn(|q| c[q][j * ld + i]),
    };
    let x: Vec<OD> = (0..n).map(|_| r.od()).collect();
    let b: Vec<OD> = (0..n)
        .map(|i| (0..n).fold(OdAcc::zero(), |a, j| a.add_prod(at(i, j), x[j])).finish())
        .collect();
    let scale = x.iter().map(|v| v.x[0].abs()).fold(0.0, f64::max);
    let factor = |blocked: bool, cc| {
        if blocked {
            ODLu::factor_blocked(n, ld, cc, false)
        } else {
            ODLu::factor_unblocked(n, ld, cc, false)
        }
        .unwrap()
    };
    let err = |lu: &ODLu| {
        let mut y = b.clone();
        lu.solve(&mut y);
        solve_err(n, y.iter().zip(&x).map(|(g, w)| (*g - *w).to_f64().abs()), scale)
    };
    time(|| c.clone(), factor, err)
}

fn main() {
    performance_core();
    let od = std::env::args().nth(1).as_deref() == Some("od");
    // the run's settings first, for the graph's subtitle and footnote: a commit hash would not survive a rebase merge,
    // so the crate's version and the date name what was measured; the order from which factor takes the blocked path,
    // for the graph's callout
    let blocked_min = if od {
        linalg::OD_BLOCKED_MIN
    } else {
        linalg::QD_BLOCKED_MIN
    };
    println!(
        concat!(
            r#"{{"format": "{}", "isa": "{}", "arch": "{}", "runs": {}, "blocked_min": {}, "#,
            r#""version": "{}", "date": "{}", "machine": "{}"}}"#
        ),
        if od { "od" } else { "qd" },
        multidouble::simd::isa(),
        std::env::consts::ARCH,
        RUNS,
        blocked_min,
        env!("CARGO_PKG_VERSION"),
        utc_date(),
        machine()
    );
    let ns: &[usize] = if od { &NS_OD } else { &NS_QD };
    for &n in ns {
        let (best, errs) = if od { run_od(n) } else { run_qd(n) };
        println!(
            r#"{{"n": {n}, "getf2_ms": {:.4}, "blocked_ms": {:.4}, "getf2_err": {:.2e}, "blocked_err": {:.2e}}}"#,
            best[0] * 1e3,
            best[1] * 1e3,
            errs[0],
            errs[1]
        );
    }
}
