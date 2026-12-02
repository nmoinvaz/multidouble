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

const RUNS: usize = 7;
/// the jet's coefficients, the columns of the wide rows
const NJ: usize = 8;

/// splitmix64
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
    /// uniform in [-1, 1)
    fn sym(&mut self) -> f64 {
        (self.next() >> 11) as f64 / (1u64 << 52) as f64 - 1.0
    }
    fn od(&mut self) -> OD {
        OD::new(std::array::from_fn(|q| self.sym() * 10f64.powi(-17 * q as i32)))
    }
}

/// today's UTC date as yyyy-mm-dd, from the days since 1970-01-01 (Hinnant's civil_from_days)
fn utc_date() -> String {
    let secs = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_or(0, |d| d.as_secs());
    let z = (secs / 86400) as i64 + 719468;
    let era = z.div_euclid(146097);
    let doe = z - era * 146097;
    let yoe = (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let d = doy - (153 * mp + 2) / 5 + 1;
    let m = if mp < 10 { mp + 3 } else { mp - 9 };
    let y = yoe + era * 400 + i64::from(m <= 2);
    format!("{y:04}-{m:02}-{d:02}")
}

/// the machine the timings run on, for the graph's footnote: the CPU's name (sysctl on macOS, /proc/cpuinfo on Linux)
/// and the OS, the OS alone where the CPU's name cannot be read
fn machine() -> String {
    let cpu = if cfg!(target_os = "macos") {
        std::process::Command::new("sysctl")
            .args(["-n", "machdep.cpu.brand_string"])
            .output()
            .ok()
            .and_then(|o| String::from_utf8(o.stdout).ok())
    } else {
        std::fs::read_to_string("/proc/cpuinfo").ok().and_then(|s| {
            s.lines()
                .find(|l| l.starts_with("model name"))
                .and_then(|l| l.split_once(':'))
                .map(|(_, v)| v.to_string())
        })
    };
    let os = match std::env::consts::OS {
        "macos" => "macOS",
        "linux" => "Linux",
        "windows" => "Windows",
        other => other,
    };
    // the name goes into a JSON string, so without quotes or backslashes
    match cpu.map(|c| c.trim().replace(['"', '\\'], "")) {
        Some(c) if !c.is_empty() => format!("{c}, {os}"),
        _ => os.to_string(),
    }
}

/// the thread's CPU time in seconds (clock_gettime of CLOCK_THREAD_CPUTIME_ID), so that time other processes take
/// on the core is not counted; wall time on other systems and where timespec is not two 64-bit fields
#[cfg(all(any(target_os = "macos", target_os = "linux"), target_pointer_width = "64"))]
fn now() -> f64 {
    #[repr(C)]
    struct Timespec {
        sec: i64,
        nsec: i64,
    }
    extern "C" {
        fn clock_gettime(clock: i32, t: *mut Timespec) -> i32;
    }
    let clock = if cfg!(target_os = "macos") { 16 } else { 3 };
    let mut t = Timespec { sec: 0, nsec: 0 };
    unsafe { clock_gettime(clock, &mut t) };
    t.sec as f64 + t.nsec as f64 * 1e-9
}

#[cfg(not(all(any(target_os = "macos", target_os = "linux"), target_pointer_width = "64")))]
fn now() -> f64 {
    use std::sync::OnceLock;
    static T0: OnceLock<std::time::Instant> = OnceLock::new();
    T0.get_or_init(std::time::Instant::now).elapsed().as_secs_f64()
}

/// on macOS, the thread's QoS class user-interactive, so that the scheduler keeps it on a performance core
fn performance_core() {
    #[cfg(target_os = "macos")]
    {
        extern "C" {
            fn pthread_set_qos_class_self_np(qos: u32, relpri: i32) -> i32;
        }
        // QOS_CLASS_USER_INTERACTIVE
        unsafe { pthread_set_qos_class_self_np(0x21, 0) };
    }
}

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
            let t = now();
            for _ in 0..reps {
                if v == 0 {
                    black_box(d.apply_dd(black_box(&f)));
                } else {
                    black_box(d.apply_control(black_box(&f), DMatControl::Residues));
                }
            }
            *slot = slot.min((now() - t) / reps as f64);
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
