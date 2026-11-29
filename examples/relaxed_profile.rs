//! The time and plan of one square of a relaxed product (`series::mullow` on octo-double lanes) for series whose
//! coefficients fall as 2^(-alpha i) and 2^(-beta j) (per lane, plus noise; alpha and beta in bits per index, small
//! enough that no coefficient underflows), at the place of a square of side s in a
//! product of ks coefficients: x = a[m s + 1 ..], y = b[s + 1 ..] and the transpose.
//!
//! ```text
//! cargo run --release --example relaxed_profile [-- --max 4096]
//! ```
use multidouble::native::OV;
use multidouble::od::OD;
use multidouble::series::{mullow, Cfg, Expansion, Stats};
use multidouble::simd::Native;
use std::time::Instant;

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
        (self.next() >> 11) as f64 * (1.0 / (1u64 << 53) as f64)
    }
    fn od(&mut self, e: f64) -> OD {
        let mut x = [0.0f64; 8];
        x[0] = if self.next() & 1 == 0 { 1.0 } else { -1.0 } * (1.0 + self.unit()) * e.floor().exp2();
        for j in 1..8 {
            x[j] = (self.unit() - 0.5) * x[j - 1].abs() * (-52.0f64).exp2();
        }
        OD::new(x)
    }
}

/// the series' log2 magnitude at index i on lane l: -rate (1 + 0.05 l) i, plus noise of half-width sigma
struct Profile {
    rate: f64,
    sigma: f64,
}

fn slice(r: &mut Rng, p: &Profile, from: usize, len: usize) -> Vec<OV> {
    (0..len)
        .map(|k| {
            let i = (from + k) as f64;
            let lanes: [OD; 8] = std::array::from_fn(|l| {
                let e = -p.rate * (1.0 + 0.05 * l as f64) * i + p.sigma * 2.0 * (r.unit() - 0.5);
                r.od(e)
            });
            OV::from_lanes(&lanes)
        })
        .collect()
}

fn run(name: &str, pa: &Profile, pb: &Profile, s: usize, m: usize, transposed: bool, seed: u64) {
    let mut r = Rng(seed);
    let (i0, j0) = if transposed {
        (s + 1, m * s + 1)
    } else {
        (m * s + 1, s + 1)
    };
    let x = slice(&mut r, pa, i0, s);
    let y = slice(&mut r, pb, j0, s);
    let n = 2 * s - 1;
    let zeros = x
        .iter()
        .chain(&y)
        .filter(|v| v.part(0).to_array().contains(&0.0))
        .count();
    assert_eq!(
        zeros, 0,
        "{name}: {zeros} coefficients with a zero lane (a profile below 2^-1022)"
    );
    let mut acc = vec![<OV as Expansion<Native>>::acc_zero(); n];
    let t = Instant::now();
    let st: Stats = mullow(&x, &y, n, &Cfg::default(), &mut acc);
    let dt = t.elapsed().as_secs_f64();
    println!(
        "{name:<28} s {s:>5} m {m} {} {:>8.3} s {:>7.1} ns/term pairs {:>6} direct {:>6} blocks {:?} digits {}",
        if transposed { "T" } else { " " },
        dt,
        dt * 1e9 / (s * s) as f64,
        st.pairs,
        st.direct,
        st.blocks,
        st.digits
    );
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let max: usize = args
        .iter()
        .position(|a| a == "--max")
        .and_then(|i| args.get(i + 1))
        .and_then(|v| v.parse().ok())
        .unwrap_or(4096);
    // rates in bits per index; the largest index, 4 max, times 0.02 (1 + 0.05 7) stays above 2^-1022
    let case = |name, ra, rb, sigma| (name, Profile { rate: ra, sigma }, Profile { rate: rb, sigma });
    let cases: Vec<(&str, Profile, Profile)> = vec![
        case("flat, rate 0", 0.0, 0.0, 1.0),
        case("same rate 0.02", 0.02, 0.02, 1.0),
        case("rates 0.02 / 0.007", 0.02, 0.007, 1.0),
        case("rates 0.007 / 0.02", 0.007, 0.02, 1.0),
        case("rates 0.001 / 0.0002", 0.001, 0.0002, 1.0),
        case("rates 0.02 / 0.007, noise 6", 0.02, 0.007, 6.0),
    ];
    let min: usize = args
        .iter()
        .position(|a| a == "--min")
        .and_then(|i| args.get(i + 1))
        .and_then(|v| v.parse().ok())
        .unwrap_or(256);
    let mut s = min;
    while s <= max {
        for (name, pa, pb) in &cases {
            for &tr in &[false, true] {
                run(name, pa, pb, s, 3, tr, 7);
            }
        }
        s *= 2;
    }
}
