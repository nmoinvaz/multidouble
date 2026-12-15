//! D f on Fun<4> lanes, dense (`DMat::apply`: the fused multiply-adds, or SME's products where the CPU has them and
//! B >= 20) against D's halves (`DMat::use_halves`), for the odd spectral derivative matrix of order M,
//! D[i][j] = v(i - j) with v(k) = c(k) - c(k - M) and c(k) = (-1)^k cot(k pi / 2M) / 2 (antisymmetric Toeplitz,
//! so skew-centrosymmetric), at M = 48, 160, 320 and 384:
//!
//!     THREADS=4 cargo run --release --example dmat_halves
//!
//! THREADS (default 1) callers form products at once; a batch is one product per caller, 100 batches a round, 11
//! rounds with the two forms alternating. Prints each form's median microseconds per batch, the halves' change in
//! time, and each form's largest error against D f in double-double over the value and tangents, in units of
//! 2^-53 S_i, S_i = sum_j |D[i][j] x_j|.
use multidouble::dd::DD;
use multidouble::field::Fl;
use multidouble::native::{DMat, Fun, DV, V8};
use std::hint::black_box;
use std::sync::Barrier;
use std::time::Instant;

/// the matrix's rows as row-major hi / lo arrays
fn odd_dmat(m: usize) -> (Vec<f64>, Vec<f64>) {
    let c = |k: i64| {
        if k == 0 {
            return DD::ZERO;
        }
        let (s, co) = (DD::TWO_PI * DD::from_f64(k as f64) / DD::from_f64(4.0 * m as f64)).sin_cos();
        let t = co / s * DD::from_f64(0.5);
        if k % 2 == 0 {
            t
        } else {
            -t
        }
    };
    let v: Vec<DD> = (0..m as i64).map(|k| c(k) - c(k - m as i64)).collect();
    let at = |k: i64| if k >= 0 { v[k as usize] } else { -v[(-k) as usize] };
    (0..m * m)
        .map(|x| at((x / m) as i64 - (x % m) as i64))
        .map(|d| (d.hi, d.lo))
        .unzip()
}

fn bench<const B: usize>(threads: usize) {
    let m = 8 * B;
    let (h, l) = odd_dmat(m);
    let dense = DMat::<B>::from_rows(&h, &l);
    let mut halves = dense.clone();
    assert_eq!(halves.use_halves(), Ok(-1.0), "M={m}: D is not skew-centrosymmetric");
    let mut seed = 12345_u64;
    let mut sample = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        (seed as i64 as f64) / (1u64 << 63) as f64
    };
    let mut vector = || V8::from_array(std::array::from_fn(|_| sample()));
    let f = Fl(std::array::from_fn(|_| Fun::<4> {
        v: vector(),
        d: std::array::from_fn(|_| vector()),
    }));
    let mut err = [0.0f64; 2];
    for t in 0..5 {
        let comp = |g: &Fun<4>| if t == 0 { g.v } else { g.d[t - 1] };
        let x: Vec<f64> = (0..m).map(|i| comp(&f.0[i / 8]).to_array()[i % 8]).collect();
        let exact = dense.apply_dd(&Fl::<DV, B>::load(&x, &vec![0.0; m]));
        for (k, d) in [&dense, &halves].into_iter().enumerate() {
            let y = d.apply(&f);
            for i in 0..m {
                let s: f64 = (0..m).map(|j| (h[i * m + j] * x[j]).abs()).sum();
                let e = (DD::from_f64(comp(&y.0[i / 8]).to_array()[i % 8]) - exact.get(i))
                    .hi
                    .abs();
                // f64::max would drop a NaN
                assert!(e.is_finite(), "row {i}'s product not finite");
                err[k] = err[k].max(e / (2f64.powi(-53) * s));
            }
        }
    }
    let mut times: [Vec<f64>; 2] = [Vec::new(), Vec::new()];
    for round in 0..11 {
        for k in 0..2 {
            let form = (k + round) % 2;
            let d = if form == 0 { &dense } else { &halves };
            let run = || {
                for _ in 0..100 {
                    black_box(d.apply(black_box(&f)));
                }
            };
            let (ready, done) = (Barrier::new(threads), Barrier::new(threads));
            std::thread::scope(|scope| {
                for _ in 1..threads {
                    scope.spawn(|| {
                        ready.wait();
                        run();
                        done.wait();
                    });
                }
                ready.wait();
                let start = Instant::now();
                run();
                done.wait();
                times[form].push(start.elapsed().as_secs_f64() * 1e4);
            });
        }
    }
    for t in &mut times {
        t.sort_by(f64::total_cmp);
    }
    println!(
        "M={m} threads={threads} dense {:.3} us halves {:.3} us change {:+.1}% err dense {:.2} halves {:.2}",
        times[0][5],
        times[1][5],
        100.0 * (times[1][5] / times[0][5] - 1.0),
        err[0],
        err[1]
    );
}

fn main() {
    let threads: usize = std::env::var("THREADS").map_or(1, |s| s.parse().expect("THREADS: a count"));
    assert!(threads > 0, "THREADS must be at least 1");
    bench::<6>(threads);
    bench::<20>(threads);
    bench::<40>(threads);
    bench::<48>(threads);
}
