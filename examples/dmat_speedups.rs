//! Time to apply the spectral derivative matrix of order M (a `DMat`) to a quad-double field (or with `od`, an
//! octo-double one) on one thread, by the ordered sums (`DMat::apply_dd`, each row's products accumulated in the format
//! in the order of the columns) and by residues (Ozaki scheme II with the matrix's residues cached, which `DMat::apply`
//! takes from M = 32 to 128 in quad-double and at every order in octo-double, timed here at every order with
//! `DMatControl::Residues`), for one column (`QV`, `OV`) and for the 8 coefficients of a jet (`QJet<8>`, `OJet<8>`), on
//! the backend the build selects. Each row is the least thread CPU time of `RUNS` rounds of applications of each, the
//! two alternating so that both see the same load (on macOS at the QoS class user-interactive, which keeps the thread
//! on a performance core), with the largest difference between the two products relative to S_i = sum_j |d_ij f_j|, the
//! number of entries where they differ, and whether `apply` takes the residues. Prints the run's settings, then one
//! JSON object per order and width, the input of `scripts/dmat_graph.py`:
//!
//! ```sh
//! cargo run --release --example dmat_speedups > docs/qd-dmat-aarch64.jsonl          # on ARM64
//! cargo run --release --example dmat_speedups -- od > docs/od-dmat-aarch64.jsonl    # (x86_64 on x86-64)
//! ```

use std::hint::black_box;

use multidouble::dd::DD;
use multidouble::field::{DMatControl, Fl, MatLane};
use multidouble::native::{DMat, OJet, QJet, OV, QV};
use multidouble::od::OD;
use multidouble::qd::QD;
use multidouble::simd::Native;

mod common;
use common::{machine, performance_core, thread_time, utc_date, Rng};

const RUNS: usize = 7;
/// the jet's coefficients, the columns of the wide rows
const NJ: usize = 8;

/// d/dtheta on M equispaced points of the circle (M even): d_ij = (-1)^(i - j) cot((i - j) pi / M) / 2 for i != j,
/// formed in quad-double and rounded to double-double
fn derivative<const B: usize>() -> DMat<B> {
    let m = 8 * B;
    let entry = |k: usize| -> DD {
        if k == 0 {
            return DD::ZERO;
        }
        let (s, c) = (QD::PI * QD::from_f64(k as f64) / QD::from_f64(m as f64)).sin_cos();
        let v = c / s * QD::from_f64(if k.is_multiple_of(2) { 0.5 } else { -0.5 });
        let hi = v.to_f64();
        DD::new(hi, (v - QD::from_f64(hi)).to_f64())
    };
    let tab: Vec<DD> = (0..m).map(entry).collect();
    let (mut hi, mut lo) = (vec![0.0; m * m], vec![0.0; m * m]);
    for i in 0..m {
        for j in 0..m {
            let e = tab[(i + m - j) % m];
            hi[i * m + j] = e.hi;
            lo[i * m + j] = e.lo;
        }
    }
    DMat::from_rows(&hi, &lo)
}

/// a lane type's columns as octo-double values, for the comparison of the two products
trait Cols: MatLane<S = Native> {
    const NC: usize;
    fn random(r: &mut Rng) -> Self;
    /// lane l of column w
    fn at(&self, w: usize, l: usize) -> OD;
}

impl Cols for QV {
    const NC: usize = 1;
    fn random(r: &mut Rng) -> Self {
        QV::from_lanes(&std::array::from_fn(|_| r.od().to_qd()))
    }
    fn at(&self, _: usize, l: usize) -> OD {
        OD::from_qd(self.lane(l))
    }
}

impl Cols for OV {
    const NC: usize = 1;
    fn random(r: &mut Rng) -> Self {
        OV::from_lanes(&std::array::from_fn(|_| r.od()))
    }
    fn at(&self, _: usize, l: usize) -> OD {
        self.lane(l)
    }
}

impl Cols for QJet<NJ> {
    const NC: usize = NJ;
    fn random(r: &mut Rng) -> Self {
        QJet {
            c: std::array::from_fn(|_| QV::random(r)),
        }
    }
    fn at(&self, w: usize, l: usize) -> OD {
        self.c[w].at(0, l)
    }
}

impl Cols for OJet<NJ> {
    const NC: usize = NJ;
    fn random(r: &mut Rng) -> Self {
        OJet {
            c: std::array::from_fn(|_| OV::random(r)),
        }
    }
    fn at(&self, w: usize, l: usize) -> OD {
        self.c[w].at(0, l)
    }
}

/// One row: the least thread CPU time per application of the ordered sums and of the residues, alternating (a round
/// applies each enough times to take about a millisecond), the largest |residues - ordered| / S_i, the entries whose
/// ordered and residue products differ (an upper bound on the flagged ones, which give the ordered bits), and whether
/// `apply` is the residues.
fn run<T: Cols, const B: usize>(d: &DMat<B>, seed: u64) -> ([f64; 2], f64, usize, bool) {
    let m = 8 * B;
    let mut r = Rng(seed);
    let f = Fl::<T, B>(std::array::from_fn(|_| T::random(&mut r)));
    // the residues of D formed before the clock starts, as a solver applying D many times sees them
    let (want, got) = (d.apply_dd(&f), d.apply_control(&f, DMatControl::Residues));
    let a = d.apply(&f);
    let routed = (0..m).all(|i| (0..T::NC).all(|w| a.0[i / 8].at(w, i % 8) == got.0[i / 8].at(w, i % 8)));
    let reps = (4_000_000 / (m * m * T::NC)).max(1);
    let mut best = [f64::INFINITY; 2];
    for _ in 0..RUNS {
        for (v, slot) in best.iter_mut().enumerate() {
            let t = thread_time();
            for _ in 0..reps {
                if v == 0 {
                    black_box(d.apply_dd(black_box(&f)));
                } else {
                    black_box(d.apply_control(black_box(&f), DMatControl::Residues));
                }
            }
            *slot = slot.min((thread_time() - t) / reps as f64);
        }
    }
    let (mut worst, mut same) = (0.0f64, 0);
    for i in 0..m {
        for w in 0..T::NC {
            let s: f64 = (0..m)
                .map(|j| (d.cols[j].get(i).hi * f.0[j / 8].at(w, j % 8).to_f64()).abs())
                .sum();
            let (a, b) = (got.0[i / 8].at(w, i % 8), want.0[i / 8].at(w, i % 8));
            let e = (a - b).to_f64().abs() / s;
            assert!(
                e.is_finite() && e < 2f64.powi(-200),
                "M = {m}, row {i}, column {w}: {e:e}"
            );
            worst = worst.max(e);
            same += usize::from(a == b);
        }
    }
    (best, worst, m * T::NC - same, routed)
}

fn row<T: Cols, const B: usize>(d: &DMat<B>) {
    let m = 8 * B;
    let (best, worst, differ, routed) = run::<T, B>(d, m as u64 * 31 + T::NC as u64);
    println!(
        r#"{{"m": {m}, "cols": {}, "ordered_us": {:.3}, "residues_us": {:.3}, "diff_log2": {:.1}, "differ": {differ}, "apply_residues": {routed}}}"#,
        T::NC,
        best[0] * 1e6,
        best[1] * 1e6,
        if worst > 0.0 { worst.log2() } else { -1100.0 },
    );
}

fn sizes<const B: usize>(od: bool) {
    let d = derivative::<B>();
    if od {
        row::<OV, B>(&d);
        row::<OJet<NJ>, B>(&d);
    } else {
        row::<QV, B>(&d);
        row::<QJet<NJ>, B>(&d);
    }
}

fn main() {
    performance_core();
    let od = std::env::args().nth(1).as_deref() == Some("od");
    // the run's settings first, for the graph's subtitle and footnote: a commit hash would not survive a rebase merge,
    // so the crate's version and the date name what was measured
    println!(
        r#"{{"format": "{}", "isa": "{}", "arch": "{}", "runs": {RUNS}, "version": "{}", "date": "{}", "machine": "{}"}}"#,
        if od { "od" } else { "qd" },
        <Native as multidouble::simd::Simd>::NAME,
        std::env::consts::ARCH,
        env!("CARGO_PKG_VERSION"),
        utc_date(),
        machine()
    );
    sizes::<1>(od);
    sizes::<2>(od);
    sizes::<4>(od);
    sizes::<10>(od);
    sizes::<20>(od);
    sizes::<40>(od);
}
