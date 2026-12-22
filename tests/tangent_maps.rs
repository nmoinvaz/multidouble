//! The multi-tangent lanes (`Dun`, `Qun`, `Oun`) against their one-tangent lanes (`Du`, `Qu`, `Ou`): each tangent of a
//! product, quotient, negation and scaling has the one-tangent lane's bits for that tangent alone.
//!
//! Pass, written before the first run: for N = 3 and 64 random operand pairs, every tangent k of `x op y` has the bits
//! of `(x.v, x.d[k]) op (y.v, y.d[k])`'s tangent, and every value part has its value's bits. The control: comparing
//! tangent k with the one-tangent result for tangent k + 1 must differ, so the comparison can see a mixed-up tangent.
mod common;
use common::Rng;
use multidouble::dd::DD;
use multidouble::dual::{Du, Dun, Lane, Ou, Oun, Qu, Qun};
use multidouble::dv::DV;
use multidouble::simd::Native;

const N: usize = 3;
const PAIRS: usize = 64;

fn dv(r: &mut Rng) -> DV<Native> {
    let x: [DD; 8] = std::array::from_fn(|_| r.dd(2));
    let (hi, lo): (Vec<f64>, Vec<f64>) = x.iter().map(|d| (d.hi, d.lo)).unzip();
    DV::load(&hi, &lo)
}

fn words<T>(x: &T) -> Vec<u64> {
    let n = std::mem::size_of_val(x) / 8;
    unsafe { std::slice::from_raw_parts(x as *const T as *const u64, n) }.to_vec()
}

macro_rules! check {
    ($name:ident, $one:ident, $many:ident) => {
        fn $name(seed: u64) -> (usize, usize) {
            let mut r = Rng(seed);
            // operands with every part in use: products of three random lanes, then split into tangents
            let lane = |r: &mut Rng| {
                let mut one = || <$many<Native, N>>::from_vt_n(dv(r), &[dv(r), dv(r), dv(r)]);
                one() * one() * one()
            };
            let (mut n, mut caught) = (0, 0);
            for _ in 0..PAIRS {
                let (x, y) = (lane(&mut r), lane(&mut r));
                let (c, s) = (dv(&mut r), 0.375);
                let one = |a: &$many<Native, N>, k: usize| $one { v: a.v, d: a.d[k] };
                let ops: [(&str, $many<Native, N>, Box<dyn Fn(usize) -> $one<Native>>); 6] = [
                    ("mul", x * y, Box::new(|k| one(&x, k) * one(&y, k))),
                    ("div", x / y, Box::new(|k| one(&x, k) / one(&y, k))),
                    ("neg", -x, Box::new(|k| -one(&x, k))),
                    ("mulc", x.mulc(c), Box::new(|k| one(&x, k).mulc(c))),
                    ("mulf", x.mulf(s), Box::new(|k| one(&x, k).mulf(s))),
                    (
                        "mul_pwr2",
                        x.mul_pwr2(0.25),
                        Box::new(|k| one(&x, k).mul_pwr2(0.25)),
                    ),
                ];
                for (op, got, want) in &ops {
                    for k in 0..N {
                        let w = want(k);
                        assert_eq!(words(&got.v), words(&w.v), "{} {op} value", stringify!($many));
                        assert_eq!(
                            words(&got.d[k]),
                            words(&w.d),
                            "{} {op} tangent {k}",
                            stringify!($many)
                        );
                        n += 1;
                        if words(&got.d[k]) != words(&want((k + 1) % N).d) {
                            caught += 1;
                        }
                    }
                }
            }
            (n, caught)
        }
    };
}
check!(dun, Du, Dun);
check!(qun, Qu, Qun);
check!(oun, Ou, Oun);

#[test]
fn each_tangent_has_the_one_tangent_bits() {
    for (name, f) in [("Dun", dun as fn(u64) -> _), ("Qun", qun), ("Oun", oun)] {
        let (n, c) = f(7);
        println!("{name}<{N}>: {n} tangents, control fired {c} times");
        assert!(c > 0, "{name}: control did not fire");
    }
}
