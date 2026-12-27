// big.rs -- `Big<N>` at N = 7, 10 and 13 limbs (448, 640, 832 bits) beside octo-double (424 bits): one product, one
// sum, and one term of a sum of products (an accumulator step over a run of 256 terms, the rounding once at the end),
// on independent operands of one exponent range, one thread

use criterion::{criterion_group, criterion_main, BenchmarkId, Criterion, Throughput};
use multidouble::big::Big;
use multidouble::od::OD;
use multidouble::real::Real;
use std::hint::black_box;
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

const LEN: usize = 256;

fn values<T: Real>(r: &mut Rng) -> Vec<T> {
    (0..LEN)
        .map(|_| {
            let mut x = T::from_f64(1.0 + r.unit());
            let mut s = 1.0 + r.unit();
            for _ in 0..T::PARTS.min(8) {
                x = x + T::from_f64(s * r.unit() * 1e-17).mul_f(1.0);
                s *= 1e-16;
            }
            if r.next() & 1 == 1 {
                -x
            } else {
                x
            }
        })
        .collect()
}

fn bench_type<T: Real>(c: &mut Criterion, name: &str) {
    let mut r = Rng(1);
    let (a, b) = (values::<T>(&mut r), values::<T>(&mut r));
    let mut g = c.benchmark_group("big");
    g.throughput(Throughput::Elements(LEN as u64));
    g.bench_with_input(BenchmarkId::new("mul", name), &(), |bn, _| {
        bn.iter(|| {
            let mut s = T::ZERO;
            for i in 0..LEN {
                s = black_box(a[i] * b[i]);
            }
            s
        })
    });
    g.bench_with_input(BenchmarkId::new("add", name), &(), |bn, _| {
        bn.iter(|| {
            let mut s = T::ZERO;
            for i in 0..LEN {
                s = black_box(a[i] + b[i]);
            }
            s
        })
    });
    g.bench_with_input(BenchmarkId::new("acc_term", name), &(), |bn, _| {
        bn.iter(|| {
            let mut acc = T::acc_zero();
            for i in 0..LEN {
                acc = T::acc_add_prod(acc, a[i], b[i]);
            }
            T::acc_finish(acc)
        })
    });
    g.finish();
}

fn benches(c: &mut Criterion) {
    bench_type::<OD>(c, "od");
    bench_type::<Big<7>>(c, "big7");
    bench_type::<Big<10>>(c, "big10");
    bench_type::<Big<13>>(c, "big13");
}

criterion_group! {
    name = group;
    config = Criterion::default().warm_up_time(Duration::from_millis(500)).measurement_time(Duration::from_secs(2)).sample_size(20);
    targets = benches
}
criterion_main!(group);
