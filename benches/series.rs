// series.rs -- the series product `mullow`, one thread, on double-, quad- and octo-double lanes: of two flat series of
// 2^(lg-1) terms (one pair of 2^lg - 1 terms), and of two series decaying by e^-0.02 a term (the D 50000 squares,
// which the planner cuts into blocks); by the NTT (the default route above 2^13 terms) and by the f64 FFT's tiles
// (`MUT_NO_NTT`, the route of release/5.1 0d9c688f)

use criterion::{criterion_group, criterion_main, BenchmarkId, Criterion, Throughput};
use multidouble::native::{DV, OV, QV, V8};
use multidouble::od::OD;
use multidouble::series::{mullow, Cfg, Expansion, MUT_NO_NTT};
use multidouble::simd::Native;
use std::time::Duration;

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
    fn unit(&mut self) -> f64 {
        (self.next() >> 11) as f64 / (1u64 << 53) as f64
    }
}

fn flat<E: Expansion<Native>>(r: &mut Rng, len: usize) -> Vec<E> {
    decaying(r, len, 0.0)
}

fn decaying<E: Expansion<Native>>(r: &mut Rng, len: usize, rate: f64) -> Vec<E> {
    drifting(r, len, rate, 0.0)
}

/// terms of magnitude e^(-rate i) times 2^w, w a random walk of steps up to `step` bits (a block's spread grows as its
/// square root: about 128 bits at 5800 terms for step 1.8, the D 50000 blocks')
fn drifting<E: Expansion<Native>>(r: &mut Rng, len: usize, rate: f64, step: f64) -> Vec<E> {
    let mut w = 0.0;
    (0..len)
        .map(|i| {
            w += step * (2.0 * r.unit() - 1.0);
            let lanes: [OD; 8] = std::array::from_fn(|_| {
                let mut x = [0.0f64; 8];
                x[0] = (if r.next() & 1 == 0 { 1.0 } else { -1.0 })
                    * (1.0 + r.unit())
                    * (r.unit() - 4.0 - rate * i as f64 * std::f64::consts::LOG2_E + w).exp2();
                for j in 1..8 {
                    x[j] = (r.unit() - 0.5) * x[j - 1].abs() * (-52.0f64).exp2();
                }
                OD::new(x)
            });
            let p: Vec<V8> = (0..E::NP)
                .map(|q| V8::from_array(std::array::from_fn(|l| lanes[l].x[q])))
                .collect();
            E::from_parts(&p)
        })
        .collect()
}

fn product<E: Expansion<Native>>(c: &mut Criterion, name: &str, lgs: std::ops::RangeInclusive<usize>) {
    let mut g = c.benchmark_group(format!("mullow {name}"));
    g.sample_size(10)
        .warm_up_time(Duration::from_millis(500))
        .measurement_time(Duration::from_secs(3));
    for lg in lgs {
        let (la, n) = (1usize << (lg - 1), (1usize << lg) - 1);
        let mut r = Rng(0x5eed + lg as u64);
        let (a, b) = (flat::<E>(&mut r, la), flat::<E>(&mut r, la));
        g.throughput(Throughput::Elements(n as u64));
        for (route, mutate) in [("ntt", 0), ("f64", MUT_NO_NTT)] {
            let cfg = Cfg {
                mutate,
                ..Cfg::default()
            };
            g.bench_with_input(BenchmarkId::new(route, 1usize << lg), &lg, |bch, _| {
                let mut acc = vec![E::acc_zero(); n];
                bch.iter(|| {
                    acc.iter_mut().for_each(|x| *x = E::acc_zero());
                    mullow(&a, &b, n, &cfg, &mut acc)
                })
            });
        }
    }
    g.finish();
}

/// the D 50000 squares: sides 2^13 to 2^15 of a series decaying by e^-0.02 a term, to the outputs the decay leaves
fn decayed<E: Expansion<Native>>(c: &mut Criterion, name: &str) {
    let mut g = c.benchmark_group(format!("decayed {name}"));
    g.sample_size(10)
        .warm_up_time(Duration::from_millis(500))
        .measurement_time(Duration::from_secs(3));
    for (side, n) in [(8192usize, 11535usize), (16384, 14000), (32768, 14000)] {
        let mut r = Rng(0xd50000 + side as u64);
        let (a, b) = (decaying::<E>(&mut r, side, 0.02), decaying::<E>(&mut r, side, 0.02));
        g.throughput(Throughput::Elements(n as u64));
        for (route, cfg) in [
            ("ntt", Cfg::default()),
            (
                "f64",
                Cfg {
                    mutate: MUT_NO_NTT,
                    ..Cfg::default()
                },
            ),
        ] {
            g.bench_with_input(BenchmarkId::new(route, side), &side, |bch, _| {
                let mut acc = vec![E::acc_zero(); n];
                bch.iter(|| {
                    acc.iter_mut().for_each(|x| *x = E::acc_zero());
                    mullow(&a, &b, n, &cfg, &mut acc)
                })
            });
        }
    }
    g.finish();
}

/// squares of the D 50000 sizes (ks 27918: side 8192 to 11535 outputs; ks 51000: sides 16384 and 32768 to about 21000)
/// of series whose exponents walk (flat slope, spread growing as the square root of the length)
fn walk<E: Expansion<Native>>(c: &mut Criterion, name: &str) {
    let mut g = c.benchmark_group(format!("walk {name}"));
    g.sample_size(10)
        .warm_up_time(Duration::from_millis(500))
        .measurement_time(Duration::from_secs(3));
    for (side, n) in [(8192usize, 11535usize), (16384, 21000), (32768, 21000)] {
        let mut r = Rng(0xa1c + side as u64);
        let (a, b) = (
            drifting::<E>(&mut r, side, 0.0, 1.8),
            drifting::<E>(&mut r, side, 0.0, 1.8),
        );
        g.throughput(Throughput::Elements(n as u64));
        for (route, cfg) in [
            ("ntt", Cfg::default()),
            (
                "f64",
                Cfg {
                    mutate: MUT_NO_NTT,
                    ..Cfg::default()
                },
            ),
        ] {
            g.bench_with_input(BenchmarkId::new(route, side), &side, |bch, _| {
                let mut acc = vec![E::acc_zero(); n];
                let mut st = Default::default();
                bch.iter(|| {
                    acc.iter_mut().for_each(|x| *x = E::acc_zero());
                    st = mullow(&a, &b, n, &cfg, &mut acc)
                });
                println!("walk {name} {route} {side}: {st:?}");
            });
        }
    }
    g.finish();
}

fn series(c: &mut Criterion) {
    // one thread whatever RAYON_NUM_THREADS says: `mullow` hands the pool's thread count to the NTT
    rayon::ThreadPoolBuilder::new().num_threads(1).build_global().unwrap();
    product::<DV>(c, "dd", 14..=18);
    product::<QV>(c, "qd", 14..=18);
    product::<OV>(c, "od", 14..=17);
    decayed::<DV>(c, "dd");
    decayed::<QV>(c, "qd");
    decayed::<OV>(c, "od");
    walk::<DV>(c, "dd");
    walk::<QV>(c, "qd");
    walk::<OV>(c, "od");
}

criterion_group!(benches, series);
criterion_main!(benches);
