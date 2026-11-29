//! `DV::sqrt` against `DD::sqrt`, bit for bit in every lane.
//!
//! ```text
//! cargo test --release --test lanes_sqrt
//! ```
#![allow(clippy::needless_range_loop)]
mod common;
use common::Rng;
use multidouble::dd::DD;
use multidouble::dv::DV;
use multidouble::simd::{self, Kernel, Simd};

fn same(a: DD, b: DD) -> bool {
    a.hi.to_bits() == b.hi.to_bits() && a.lo.to_bits() == b.lo.to_bits()
}

/// the special values of `DD::sqrt`'s first branch, each with lo = 0
const SPECIAL: [f64; 7] = [
    0.0,
    -0.0,
    -1.0,
    -f64::MIN_POSITIVE,
    f64::INFINITY,
    f64::NEG_INFINITY,
    f64::NAN,
];

/// Inputs of `DV::sqrt`, 8 per vector: normal values over the whole range with full low parts, values below 2^-968
/// (`DD::sqrt`'s scaled branch, subnormals among them), the special values and the bounds of the branches, in mixed
/// vectors and every eighth vector of one kind
fn dv_inputs() -> Vec<[DD; 8]> {
    let mut r = Rng(0x5eed_5a27);
    let kind = |r: &mut Rng, k: u64| -> DD {
        match k {
            0 => r.dd(1000).abs(),
            1 => {
                // below 2^-968, down to the subnormals
                let e = -969 - (r.next_u64() % 106) as i32;
                let hi = (1.0 + r.unit()) * 2f64.powi(e);
                DD::new(hi, if e > -1000 { r.sym() * hi * 2f64.powi(-53) } else { 0.0 })
            }
            2 => DD::from_f64(SPECIAL[(r.next_u64() % SPECIAL.len() as u64) as usize]),
            3 => {
                let edges = [
                    f64::from_bits((1023 - 968) << 52),
                    f64::from_bits((1023 - 968) << 52).next_down(),
                    f64::from_bits(1),
                    f64::MIN_POSITIVE,
                    f64::MAX,
                    1.0,
                    4.0,
                ];
                DD::from_f64(edges[(r.next_u64() % edges.len() as u64) as usize])
            }
            _ => {
                let x = r.dd(4).abs();
                x * x
            }
        }
    };
    (0..4000)
        .map(|i| {
            let one = (i % 8 == 0).then_some((i / 8) as u64 % 5);
            std::array::from_fn(|_| {
                let k = one.unwrap_or_else(|| r.next_u64() % 5);
                kind(&mut r, k)
            })
        })
        .collect()
}

fn dv_of<S: Simd>(x: &[DD; 8]) -> DV<S> {
    let (h, l): (Vec<f64>, Vec<f64>) = x.iter().map(|d| (d.hi, d.lo)).unzip();
    DV::load(&h, &l)
}

/// `DD::sqrt`'s formula without its branches, a wrong root for the control: no scaling below 2^-968, no special case
fn unbranched<S: Simd>(x: DV<S>) -> DV<S> {
    let sh = x.hi.sqrt();
    let rho1 = sh.neg().fma(sh, x.hi);
    let sl = x.lo.add(rho1).div(sh.add(sh));
    let s = sh.add(sl);
    DV {
        hi: s,
        lo: sl.sub(s.sub(sh)),
    }
}

/// per backend, the count of lanes whose `DV::sqrt` differs from `DD::sqrt` (bit for bit, NaNs as NaNs), and the
/// count for the unbranched formula
#[derive(Clone)]
struct DvVsDd(Vec<[DD; 8]>);

impl Kernel for DvVsDd {
    type Output = (usize, usize);
    fn run<S: Simd>(self) -> (usize, usize) {
        let mut bad = (0, 0);
        let differs = |a: DD, b: DD| !(same(a, b) || (a.hi.is_nan() && b.hi.is_nan()));
        for x in &self.0 {
            let v = dv_of::<S>(x);
            let (s, u) = (v.sqrt(), unbranched(v));
            for j in 0..8 {
                let want = x[j].sqrt();
                bad.0 += differs(s.lane(j), want) as usize;
                bad.1 += differs(u.lane(j), want) as usize;
            }
        }
        bad
    }
}

/// Pass, written before the first run: on every backend this CPU has, every lane of `DV::sqrt` is bitwise
/// `DD::sqrt` of its value (NaN where it is NaN), over 32000 lanes that mix normal values with full low parts,
/// values below 2^-968 and the special values. The control: the same formula without `DD::sqrt`'s scaling and
/// special cases differs on some lanes, so the inputs reach both branches.
#[test]
fn dv_sqrt_is_dd_sqrt_on_every_lane() {
    let xs = dv_inputs();
    for (name, (bad, control)) in simd::for_each_available(DvVsDd(xs)) {
        println!("{name}: {bad} lanes differ, the unbranched formula {control}");
        assert_eq!(bad, 0, "{name}");
        assert!(control > 0, "{name}: control did not fire");
    }
}
