//! Time to factor a quad-double matrix of order n on one thread, by LAPACK's getf2 order (`QDLu::factor_unblocked`)
//! and by the blocked order with the trailing products by Ozaki scheme II (`QDLu::factor_blocked`), on the backend
//! `simd::dispatch` picks. Each row is the least thread CPU time of `RUNS` factorizations of each, the two alternating
//! so that both see the same load (on macOS at the QoS class user-interactive, which keeps the thread on a performance
//! core), with the solve's largest error relative to max |x_i| for each. Prints the run's settings, then one JSON
//! object per n, the input of `scripts/qd_lu_graph.py`:
//!
//! ```sh
//! cargo run --release --example qd_lu_speedups > docs/qd-lu-aarch64.jsonl   # on ARM64
//! cargo run --release --example qd_lu_speedups > docs/qd-lu-x86_64.jsonl    # on x86-64
//! ```

use std::hint::black_box;

use multidouble::linalg::{ld_for, QDLu};
use multidouble::qd::{QdAcc, QD};

const NS: [usize; 9] = [32, 48, 64, 96, 128, 192, 256, 384, 512];
const RUNS: usize = 7;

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
    fn qd(&mut self) -> QD {
        QD::new(self.sym(), self.sym() * 1e-17, self.sym() * 1e-34, self.sym() * 1e-51)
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

fn main() {
    performance_core();
    // the run's settings first, for the graph's subtitle and footnote: a commit hash would not survive a rebase merge,
    // so the crate's version and the date name what was measured
    println!(
        r#"{{"isa": "{}", "arch": "{}", "runs": {RUNS}, "version": "{}", "date": "{}", "machine": "{}"}}"#,
        multidouble::simd::isa(),
        std::env::consts::ARCH,
        env!("CARGO_PKG_VERSION"),
        utc_date(),
        machine()
    );
    for n in NS {
        // a random matrix made well conditioned by a diagonal shift, and b = A x for a random x
        let mut r = Rng(n as u64);
        let ld = ld_for(n);
        let mut c: [Vec<f64>; 4] = std::array::from_fn(|_| vec![0.0; ld * n]);
        for j in 0..n {
            for i in 0..n {
                let mut v = r.qd();
                if i == j {
                    v = v + QD::from_f64(2.0 + (n as f64).sqrt());
                }
                for (part, x) in c.iter_mut().zip(v.x) {
                    part[j * ld + i] = x;
                }
            }
        }
        let x: Vec<QD> = (0..n).map(|_| r.qd()).collect();
        let b: Vec<QD> = (0..n)
            .map(|i| {
                (0..n)
                    .fold(QdAcc::zero(), |a, j| {
                        a.add_prod(
                            QD {
                                x: std::array::from_fn(|q| c[q][j * ld + i]),
                            },
                            x[j],
                        )
                    })
                    .finish()
            })
            .collect();
        let scale = x.iter().map(|v| v.x[0].abs()).fold(0.0, f64::max);
        let err = |lu: &QDLu| {
            let mut y = b.clone();
            lu.solve(&mut y);
            let e = y.iter().zip(&x).map(|(g, w)| (*g - *w).to_f64().abs() / scale);
            // f64::max would pass over a NaN
            e.inspect(|e| assert!(e.is_finite(), "n = {n}: error {e}"))
                .fold(0.0, f64::max)
        };
        let mut best = [f64::INFINITY; 2];
        let mut errs = [0.0; 2];
        for _ in 0..RUNS {
            for (v, slot) in best.iter_mut().enumerate() {
                let cc = c.clone();
                let t = now();
                let lu = if v == 0 {
                    QDLu::factor_unblocked(n, ld, cc, false)
                } else {
                    QDLu::factor_blocked(n, ld, cc, false)
                }
                .unwrap();
                *slot = slot.min(now() - t);
                errs[v] = err(black_box(&lu));
            }
        }
        println!(
            r#"{{"n": {n}, "getf2_ms": {:.4}, "blocked_ms": {:.4}, "getf2_err": {:.2e}, "blocked_err": {:.2e}}}"#,
            best[0] * 1e3,
            best[1] * 1e3,
            errs[0],
            errs[1]
        );
    }
}
