//! D f on Fun<4> lanes, dense (`DMat::apply`: the fused multiply-adds, or SME's products where the CPU has them and
//! B >= 20) against D's diagonals (`DMat::use_diagonals`), for a Toeplitz D at M = 48, 160, 320 and 384:
//!
//!     THREADS=4 cargo run --release --example dmat_diagonals [-- --mutate]
//!
//! THREADS (default 1) callers form products at once; a batch is one product per caller, 100 batches a round, 11
//! rounds with the two forms alternating. Prints each form's median microseconds per batch and dense / diagonals.
//! The two forms' products are compared bit for bit first; --mutate moves one diagonal of the diagonal form's D by an
//! ulp, and that comparison must fail.
use multidouble::field::Fl;
use multidouble::native::{DMat, Fun, V8};
use std::hint::black_box;
use std::sync::Barrier;
use std::time::Instant;

fn bench<const B: usize>(threads: usize, mutate: bool) {
    let m = 8 * B;
    let mut seed = 12345_u64;
    let mut sample = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        (seed as i64 as f64) / (1u64 << 63) as f64
    };
    let diag: Vec<f64> = (0..2 * m - 1).map(|_| sample()).collect();
    let mut rows: Vec<f64> = (0..m * m).map(|x| diag[m - 1 + x / m - x % m]).collect();
    let dense = DMat::<B>::from_rows(&rows, &vec![0.0; m * m]);
    if mutate {
        (1..m).for_each(|i| rows[i * m + i - 1] = rows[i * m + i - 1].next_up());
    }
    let mut by_diag = DMat::<B>::from_rows(&rows, &vec![0.0; m * m]);
    assert!(by_diag.use_diagonals(), "M={m}: D is not Toeplitz");
    let mut vector = || V8::from_array(std::array::from_fn(|_| sample()));
    let f = Fl(std::array::from_fn(|_| Fun::<4> {
        v: vector(),
        d: std::array::from_fn(|_| vector()),
    }));
    for (a, b) in dense.apply(&f).0.iter().zip(by_diag.apply(&f).0) {
        for (x, y) in std::iter::once(a.v).chain(a.d).zip(std::iter::once(b.v).chain(b.d)) {
            assert_eq!(
                x.to_array().map(f64::to_bits),
                y.to_array().map(f64::to_bits),
                "M={m}: the products differ"
            );
        }
    }
    let mut times: [Vec<f64>; 2] = [Vec::new(), Vec::new()];
    for round in 0..11 {
        for k in 0..2 {
            let form = (k + round) % 2;
            let d = if form == 0 { &dense } else { &by_diag };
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
        "M={m} threads={threads} dense {:.3} us diagonals {:.3} us dense/diagonals {:.3}",
        times[0][5],
        times[1][5],
        times[0][5] / times[1][5]
    );
}

fn main() {
    let threads: usize = std::env::var("THREADS").map_or(1, |s| s.parse().expect("THREADS: a count"));
    assert!(threads > 0, "THREADS must be at least 1");
    let mutate = std::env::args().any(|s| s == "--mutate");
    bench::<6>(threads, mutate);
    bench::<20>(threads, mutate);
    bench::<40>(threads, mutate);
    bench::<48>(threads, mutate);
}
