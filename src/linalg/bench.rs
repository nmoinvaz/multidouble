use super::*;
use std::time::Instant;

/// cargo test --release --lib bench_lu -- --ignored --nocapture   (env N, T, REPS, FILE)
#[test]
#[ignore]
fn bench_lu() {
    let n: usize = std::env::var("N").ok().and_then(|v| v.parse().ok()).unwrap_or(1153);
    let t: usize = std::env::var("T").ok().and_then(|v| v.parse().ok()).unwrap_or(1);
    let (n, ld, h, l) = match std::env::var("FILE") {
        Ok(f) => {
            let b = std::fs::read(f).unwrap();
            let v: Vec<f64> = b.chunks(8).map(|c| f64::from_le_bytes(c.try_into().unwrap())).collect();
            let n = v[0] as usize;
            let ld = ld_for(n);
            (n, ld, v[1..1 + ld * n].to_vec(), v[1 + ld * n..1 + 2 * ld * n].to_vec())
        }
        Err(_) => {
            let (ld, h, l) = super::tests::mat_pub(n, 3);
            (n, ld, h, l)
        }
    };
    let reps: usize = std::env::var("REPS").ok().and_then(|v| v.parse().ok()).unwrap_or(3);
    let pool = rayon::ThreadPoolBuilder::new().num_threads(t).build().unwrap();
    let (mut t1, mut t2, mut t3, mut t4) = (1e9f64, 1e9f64, 1e9f64, 1e9f64);
    for _ in 0..reps {
        let t0 = Instant::now();
        let a = pool.install(|| DDLu::factor_unblocked(n, ld, h.clone(), l.clone(), true).unwrap());
        t1 = t1.min(t0.elapsed().as_secs_f64());
        let t0 = Instant::now();
        let b = pool.install(|| DDLu::factor_blocked(n, ld, h.clone(), l.clone(), true).unwrap());
        t2 = t2.min(t0.elapsed().as_secs_f64());
        assert_eq!(a.hi, b.hi);
        assert_eq!(a.lo, b.lo);
        let k = 24;
        let rhs: Vec<f64> = (0..k * n).map(|i| ((i * 7919) % 1000) as f64 / 1000.0 - 0.5).collect();
        let t0 = Instant::now();
        for r in 0..k {
            let mut v: Vec<DD> = (0..n)
                .map(|i| DD {
                    hi: rhs[r * n + i],
                    lo: 0.0,
                })
                .collect();
            b.solve_t(&mut v);
            b.solve(&mut v);
        }
        t3 = t3.min(t0.elapsed().as_secs_f64());
        let t0 = Instant::now();
        let (mut xh, mut xl) = (rhs.clone(), vec![0.0; k * n]);
        pool.install(|| b.solve_many(&mut xh, &mut xl, k, true, true));
        let mut xl2 = vec![0.0; k * n];
        pool.install(|| b.solve_many(&mut xh, &mut xl2, k, false, true));
        t4 = t4.min(t0.elapsed().as_secs_f64());
    }
    {
        println!("n {n} threads {t}: getf2 {t1:.3}s  blocked {t2:.3}s  ({:.2}x)   24 x (solve_t + solve): {t3:.3}s  solve_many: {t4:.4}s ({:.0}x)",
                 t1 / t2, t3 / t4);
    }
}
