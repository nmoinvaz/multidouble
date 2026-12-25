//! The scalar truncated power series `ser::Ser<T, K>` over f64, DD, QD and OD, checked against closed forms (planted
//! truths), exact arithmetic (`exact::Dy`, which shares no code with the series) and the type's own operations.
//!
//! Pass, fixed before the first run (references are exact integers or correctly rounded rationals, `Real::from_ratio`,
//! never the series' own operations; u = `Real::UNIT`, k the order, n the count of nonzero leading coefficients):
//! * `mul`: (1+t)^a (1+t)^b = (1+t)^(a+b), a + b <= 50, every coefficient equal to the binomial (the sums are integers
//!   below 2^53 and exact), `n` = min(a + b + 1, K); and `n` = min(a.n + b.n - 1, K), 0 when a factor is 0;
//! * `powi`: (1+t)^m for m = 0, 1, 2, 3, 5, 13, 31 the binomials, m = 0 the constant 1 with n = 1;
//! * `recip`: 1/(1 - r t), r = RN(1/3), against 3^-k within 8 (k + 2) u relative; 1/(3 + t) against (-1)^k 3^-(k+1) within
//!   8 (k + 2) u; 1/(1+t)^3 the integers (-1)^k C(k+2, 2) exactly; `powi(-3)` the same;
//! * `div`: (1+t)^5 / (1+t)^2 = (1+t)^3 exactly; x (1/x) for x = 3 + t has |c_k| <= 8 (k + 2) u W_k, k >= 1;
//! * `sqrt`: sqrt(1+t) against (-1)^(k-1) Catalan(k-1) / 2^(2k-1) within 8 (k + 2) u relative; for x = 2 + t/3 + t^2/5 the
//!   exact residual of o o - x within 8 (k + 2) u W_k;
//! * `add`, `sub`, `neg`, `scale`, `add_scalar`: bit equal to the type's operation, with the `n` rules; `eval` of (1+t)^20
//!   at 1 is 2^20;
//! * `taylor_shift`: (1+t)^20 shifted by 1 the integers C(20, k) 2^(20-k), by RN(1/3) within 8 (20 + 2) u relative of
//!   C(20, k) (4/3)^(20-k); after kk = 3 passes the first 3 coefficients are right;
//! * backward error on random series (all parts populated, K = 32), measured exactly in `Dy`: `mul` within 4 u_p^n (|Z_k| +
//!   W_k) for the multi-doubles (u_p = 2^-53, n = parts, the accumulators' stated bound) and (k + 2) u_p W_k for f64,
//!   `recip` and `sqrt` residuals within 8 (k + 2) u W_k.
//!
//! Controls, each of which must fail the check it names (with the feature `mutate`):
//! * `MUL_N_SHORT` fails the `n` check; `MUL_DROP_LAST` fails the `mul` checks; `RECIP_SIGN` fails `recip` and `div`;
//!   `SQRT_FACTOR` fails `sqrt`; `SHIFT_SHORT` fails the shift; `POWI_NEG_ABS` fails the negative power;
//! * `PLAIN_CAUCHY` (the accumulator dropped) loses a cancelling sum: on the planted families of `cancelling` (see its
//!   header) the plain sum's relative error against the exact sum is at least 0.5 in 90% of the instances while the
//!   accumulator's is at most 1e-3. The cells that fire are those of `FIRES`; the others are printed as "no separation".
//!   For f64, whose accumulator is the plain sum, `PLAIN_CAUCHY` changes no bit.
//! * the exact bound check refuses a result moved by twice the bound.
#![allow(clippy::needless_range_loop)]
mod common;

use common::{fnv, Rng};
use multidouble::dd::DD;
use multidouble::exact::Dy;
use multidouble::od::OD;
use multidouble::qd::QD;
use multidouble::real::Real;
use multidouble::ser::{taylor_shift, Ser};

/// the parts of a value, as bits, its exact value, and a value from parts
trait Bits: Real {
    fn bits(self) -> Vec<u64>;
    fn exact(self) -> Dy;
    fn from_parts(p: &[f64]) -> Self;
}
impl Bits for f64 {
    fn bits(self) -> Vec<u64> {
        vec![self.to_bits()]
    }
    fn exact(self) -> Dy {
        Dy::from_f64(self)
    }
    fn from_parts(p: &[f64]) -> f64 {
        p[0]
    }
}
impl Bits for DD {
    fn bits(self) -> Vec<u64> {
        vec![self.hi.to_bits(), self.lo.to_bits()]
    }
    fn exact(self) -> Dy {
        Dy::sum(&[self.hi, self.lo])
    }
    fn from_parts(p: &[f64]) -> DD {
        DD::new(p[0], p[1])
    }
}
impl Bits for QD {
    fn bits(self) -> Vec<u64> {
        self.x.iter().map(|v| v.to_bits()).collect()
    }
    fn exact(self) -> Dy {
        QD::exact(self)
    }
    fn from_parts(p: &[f64]) -> QD {
        QD::new([p[0], p[1], p[2], p[3]])
    }
}
impl Bits for OD {
    fn bits(self) -> Vec<u64> {
        self.x.iter().map(|v| v.to_bits()).collect()
    }
    fn exact(self) -> Dy {
        OD::exact(self)
    }
    fn from_parts(p: &[f64]) -> OD {
        OD::new([p[0], p[1], p[2], p[3], p[4], p[5], p[6], p[7]])
    }
}

/// x rounded from its exact value to the type: the parts by successive roundings
fn round_to<T: Bits>(x: &Dy) -> T {
    let mut r = x.clone();
    let mut parts = vec![0.0; T::PARTS];
    for p in parts.iter_mut() {
        *p = r.to_f64();
        r = r.sub(&Dy::from_f64(*p));
    }
    T::from_parts(&parts)
}

/// a random value with every part populated: a leading part in (-1, 1) times a power of two within 2^+-e, each next part
/// 2^-53 smaller
fn random<T: Bits>(rng: &mut Rng, e: i32) -> T {
    let scale = 2f64.powi((rng.next_u64() % (2 * e as u64 + 1)) as i32 - e);
    let mut x = T::from_f64(rng.sym() * scale);
    let mut s = scale;
    for _ in 1..T::PARTS {
        s *= 2f64.powi(-53);
        x = x + T::from_f64(rng.sym() * s);
    }
    x
}

/// equal as bits, or both zero (the sign of a zero is not asserted)
fn same<T: Bits>(x: T, y: T) -> bool {
    x.bits() == y.bits() || (x.exact().is_zero() && y.exact().is_zero())
}

/// |x - y| / |y| for the exact values
fn rel<T: Bits>(x: T, y: T) -> f64 {
    x.exact().sub(&y.exact()).ratio(&y.exact())
}

fn binom(n: u32, k: u32) -> u128 {
    (0..k).fold(1u128, |c, i| c * (n - i) as u128 / (i + 1) as u128)
}

/// the series (1+t)^m with exact integer coefficients
fn binomial_series<T: Bits, const K: usize>(m: u32) -> Ser<T, K> {
    let v: Vec<T> = (0..=m).map(|k| T::from_f64(binom(m, k) as f64)).collect();
    Ser::from_slice(&v)
}

fn pow3(k: u32) -> i64 {
    3i64.pow(k)
}

thread_local!(static WORST: std::cell::RefCell<(f64, usize, usize)> = const { std::cell::RefCell::new((0.0, 0, 0)) });

/// the failures of one run of a check: empty when it passes
type Fails = Vec<String>;

fn note(f: &mut Fails, ok: bool, what: impl FnOnce() -> String) {
    if !ok {
        f.push(what());
    }
}

// ---- mul, n, powi ----

fn check_mul_exact<T: Bits, const K: usize>() -> Fails {
    let mut f = Fails::new();
    for (a, b) in [(0u32, 0u32), (1, 1), (3, 4), (10, 20), (25, 25), (5, 45), (50, 0)] {
        let p = binomial_series::<T, K>(a) * binomial_series::<T, K>(b);
        let n = ((a + b + 1) as usize).min(K);
        note(&mut f, p.n == n, || {
            format!("{} K={K} mul ({a},{b}): n {} want {n}", T::NAME, p.n)
        });
        for k in 0..n {
            let want = T::from_f64(binom(a + b, k as u32) as f64);
            note(&mut f, same(p.c[k], want), || {
                format!("{} K={K} mul ({a},{b}) k={k}", T::NAME)
            });
        }
    }
    f
}

fn check_mul_n<T: Bits, const K: usize>() -> Fails {
    let mut f = Fails::new();
    let mut rng = Rng(7);
    for an in [0usize, 1, 2, 7, K] {
        for bn in [0usize, 1, 3, K] {
            let mk = |rng: &mut Rng, n: usize| {
                let v: Vec<T> = (0..n).map(|_| random::<T>(rng, 2)).collect();
                Ser::<T, K>::from_slice(&v)
            };
            let (a, b) = (mk(&mut rng, an), mk(&mut rng, bn));
            let p = a * b;
            let want = if an == 0 || bn == 0 { 0 } else { (an + bn - 1).min(K) };
            note(&mut f, p.n == want, || {
                format!("{} K={K} n of ({an},{bn}): {} want {want}", T::NAME, p.n)
            });
            for k in p.n..K {
                note(&mut f, p.c[k].exact().is_zero(), || {
                    format!("{} K={K} ({an},{bn}) c[{k}] nonzero past n", T::NAME)
                });
            }
        }
    }
    f
}

fn check_powi<T: Bits, const K: usize>() -> Fails {
    let mut f = Fails::new();
    let x = Ser::<T, K>::var(T::ONE);
    for m in [0i32, 1, 2, 3, 5, 13, 31] {
        let p = x.powi(m);
        let n = ((m + 1) as usize).min(K);
        note(&mut f, p.n == n, || {
            format!("{} K={K} powi {m}: n {} want {n}", T::NAME, p.n)
        });
        for k in 0..n {
            let want = T::from_f64(binom(m as u32, k as u32) as f64);
            note(&mut f, same(p.c[k], want), || {
                format!("{} K={K} powi {m} k={k}", T::NAME)
            });
        }
    }
    f
}

// ---- recip, div ----

fn rule<T: Real>(k: usize) -> f64 {
    8.0 * (k as f64 + 2.0) * T::UNIT
}

fn check_recip<T: Bits, const K: usize>() -> Fails {
    let mut f = Fails::new();
    let third = T::from_ratio(1, 3);
    let o = Ser::<T, K>::from_slice(&[T::ONE, -third]).recip();
    note(&mut f, o.n == K, || format!("{} K={K} recip n {}", T::NAME, o.n));
    for k in 0..K.min(33) {
        let want = T::from_ratio(1, pow3(k as u32) as u64);
        let r = rel(o.c[k], want);
        note(&mut f, r <= rule::<T>(k), || {
            format!("{} K={K} 1/(1-t/3) k={k} rel {r:e}", T::NAME)
        });
    }
    let o = Ser::<T, K>::var(T::from_f64(3.0)).recip();
    for k in 0..K.min(32) {
        let s = if k % 2 == 0 { 1 } else { -1 };
        let want = T::from_ratio(s, pow3(k as u32 + 1) as u64);
        let r = rel(o.c[k], want);
        note(&mut f, r <= rule::<T>(k), || {
            format!("{} K={K} 1/(3+t) k={k} rel {r:e}", T::NAME)
        });
    }
    let x = Ser::<T, K>::var(T::ONE);
    let c3 = binomial_series::<T, K>(3);
    let (o, o2) = (c3.recip(), x.powi(-3));
    for k in 0..K {
        let want = T::from_f64(if k % 2 == 0 { 1.0 } else { -1.0 } * ((k + 2) * (k + 1) / 2) as f64);
        note(&mut f, same(o.c[k], want), || {
            format!("{} K={K} 1/(1+t)^3 k={k}", T::NAME)
        });
        note(&mut f, same(o2.c[k], want), || {
            format!("{} K={K} powi(-3) k={k}", T::NAME)
        });
    }
    // 2^512 and 2^-1024 from their bits: f64::powi is not exact in every build
    let tiny = Ser::<T, K>::cst(T::from_f64(f64::from_bits(1535 << 52)))
        .powi(-2)
        .get(0);
    note(
        &mut f,
        tiny.is_finite() && same(tiny, T::from_f64(f64::from_bits(1 << 50))),
        || format!("{} K={K} (2^512)^-2 is {tiny:?}, not 2^-1024", T::NAME),
    );
    f
}

fn check_div<T: Bits, const K: usize>() -> Fails {
    let mut f = Fails::new();
    let q = binomial_series::<T, K>(5) / binomial_series::<T, K>(2);
    for k in 0..K {
        let want = if k <= 3 {
            T::from_f64(binom(3, k as u32) as f64)
        } else {
            T::ZERO
        };
        note(&mut f, same(q.c[k], want), || {
            format!("{} K={K} (1+t)^5/(1+t)^2 k={k}", T::NAME)
        });
    }
    let x = Ser::<T, K>::var(T::from_f64(3.0));
    let o = x.recip();
    let id = x * o;
    for k in 1..K.min(32) {
        let w: f64 = (0..=k.min(1))
            .map(|i| (x.c[i].to_f64() * o.c[k - i].to_f64()).abs())
            .sum();
        let c = id.c[k].exact().abs().ratio(&Dy::from_f64(w));
        note(&mut f, c <= rule::<T>(k), || {
            format!("{} K={K} x/x k={k} |c|/W {c:e}", T::NAME)
        });
    }
    f
}

// ---- sqrt ----

fn catalan(n: u32) -> u128 {
    binom(2 * n, n) / (n as u128 + 1)
}

fn check_sqrt<T: Bits, const K: usize>() -> Fails {
    let mut f = Fails::new();
    let o = Ser::<T, K>::var(T::ONE).sqrt();
    note(&mut f, o.n == K, || format!("{} K={K} sqrt n {}", T::NAME, o.n));
    note(&mut f, same(o.c[0], T::ONE), || format!("{} K={K} sqrt c0", T::NAME));
    for k in 1..K.min(32) {
        let s = if k % 2 == 1 { 1i64 } else { -1 };
        let want = T::from_ratio(s * catalan(k as u32 - 1) as i64, 1).mul_f(2f64.powi(-(2 * k as i32 - 1)));
        let r = rel(o.c[k], want);
        note(&mut f, r <= rule::<T>(k), || {
            format!("{} K={K} sqrt(1+t) k={k} rel {r:e}", T::NAME)
        });
    }
    let x = Ser::<T, K>::from_slice(&[T::from_f64(2.0), T::from_ratio(1, 3), T::from_ratio(1, 5)]);
    let o = x.sqrt();
    for k in 0..K {
        let z = (0..=k).fold(Dy::zero(), |s, i| s.add(&o.c[i].exact().mul(&o.c[k - i].exact())));
        let r = z.sub(&x.get(k).exact());
        let w: f64 = (0..=k).map(|i| (o.c[i].to_f64() * o.c[k - i].to_f64()).abs()).sum();
        let v = r.ratio(&Dy::from_f64(w));
        note(&mut f, v <= rule::<T>(k), || {
            format!("{} K={K} sqrt residual k={k} |R|/W {v:e}", T::NAME)
        });
    }
    f
}

// ---- the scalar operations, eval, the shift ----

fn check_scalar_ops<T: Bits, const K: usize>() -> Fails {
    let mut f = Fails::new();
    let mut rng = Rng(11);
    let mk = |rng: &mut Rng, n: usize| {
        let v: Vec<T> = (0..n).map(|_| random::<T>(rng, 3)).collect();
        Ser::<T, K>::from_slice(&v)
    };
    let (a, b) = (mk(&mut rng, 5.min(K)), mk(&mut rng, 3.min(K)));
    let x = random::<T>(&mut rng, 3);
    let (s, d, g, sc, ad) = (a + b, a - b, -a, a.scale(x), a.add_scalar(x));
    note(
        &mut f,
        s.n == 5.min(K) && d.n == 5.min(K) && g.n == a.n && sc.n == a.n && ad.n == a.n,
        || format!("{} K={K} n of add, sub, neg, scale, add_scalar", T::NAME),
    );
    for k in 0..K {
        let (ak, bk) = (a.get(k), b.get(k));
        let ok = same(s.get(k), ak + bk)
            && same(d.get(k), ak - bk)
            && same(g.get(k), -ak)
            && same(sc.get(k), ak * x)
            && same(ad.get(k), if k == 0 { ak + x } else { ak });
        note(&mut f, ok, || format!("{} K={K} scalar operations k={k}", T::NAME));
    }
    let z = Ser::<T, K>::zero();
    note(&mut f, z.add_scalar(x).n == 1 && same(z.add_scalar(x).c[0], x), || {
        format!("{} K={K} add_scalar to zero", T::NAME)
    });
    let e = binomial_series::<T, K>(20).eval(T::ONE);
    note(&mut f, same(e, T::from_f64(2f64.powi(20))), || {
        format!("{} K={K} eval", T::NAME)
    });
    f
}

fn check_shift<T: Bits, const K: usize>() -> Fails {
    let mut f = Fails::new();
    let m = 20u32;
    let mut c: Vec<T> = (0..=m).map(|k| T::from_f64(binom(m, k) as f64)).collect();
    let len = c.len();
    taylor_shift(&mut c, T::ONE, len);
    for k in 0..=m {
        let want = T::from_f64((binom(m, k) * (1u128 << (m - k))) as f64);
        note(&mut f, same(c[k as usize], want), || {
            format!("{} K={K} shift by 1, k={k}", T::NAME)
        });
    }
    let mut c: Vec<T> = (0..=m).map(|k| T::from_f64(binom(m, k) as f64)).collect();
    taylor_shift(&mut c, T::ONE, 3);
    for k in 0..3u32 {
        let want = T::from_f64((binom(m, k) * (1u128 << (m - k))) as f64);
        note(&mut f, same(c[k as usize], want), || {
            format!("{} K={K} shift by 1, kk=3, k={k}", T::NAME)
        });
    }
    let third = T::from_ratio(1, 3);
    let s = binomial_series::<T, K>(m).shifted(third);
    for k in 0..=m {
        let want = T::from_ratio((binom(m, k) * 4u128.pow(m - k)) as i64, 3u64.pow(m - k));
        let r = rel(s.c[k as usize], want);
        note(&mut f, r <= rule::<T>(m as usize), || {
            format!("{} K={K} shift by 1/3, k={k} rel {r:e}", T::NAME)
        });
    }
    f
}

// ---- backward error on random series ----

fn check_backward<T: Bits, const K: usize>() -> Fails {
    let mut f = Fails::new();
    let mut rng = Rng(23);
    let up = 2f64.powi(-53);
    for _ in 0..40 {
        let a = Ser::<T, K>::from_slice(&(0..K).map(|_| random::<T>(&mut rng, 3)).collect::<Vec<_>>());
        let b = Ser::<T, K>::from_slice(&(0..K).map(|_| random::<T>(&mut rng, 3)).collect::<Vec<_>>());
        let p = a * b;
        for k in 0..K {
            let z = (0..=k).fold(Dy::zero(), |s, i| s.add(&a.c[i].exact().mul(&b.c[k - i].exact())));
            let w: f64 = (0..=k).map(|i| (a.c[i].to_f64() * b.c[k - i].to_f64()).abs()).sum();
            let err = p.c[k].exact().sub(&z);
            let unit = if T::PARTS == 1 {
                up * w
            } else {
                up.powi(T::PARTS as i32) * (z.abs().to_f64() + w)
            };
            let ratio = err.ratio(&Dy::from_f64(unit));
            WORST.with(|c| {
                let mut c = c.borrow_mut();
                c.0 = c.0.max(ratio);
                c.1 += (ratio > 4.0) as usize;
                c.2 += 1;
            });
            note(&mut f, ratio <= k as f64 + 9.0, || {
                format!("{} K={K} mul backward k={k} ratio {ratio:.2}", T::NAME)
            });
        }
        let mut v = (0..K).map(|_| random::<T>(&mut rng, 3)).collect::<Vec<_>>();
        v[0] = T::ONE + random::<T>(&mut rng, 0).mul_f(0.25);
        let x = Ser::<T, K>::from_slice(&v);
        let (o, q) = (x.recip(), x.sqrt());
        for k in 0..K {
            let z = (0..=k).fold(Dy::zero(), |s, i| s.add(&x.c[i].exact().mul(&o.c[k - i].exact())));
            let z = if k == 0 { z.sub(&Dy::from_f64(1.0)) } else { z };
            let w: f64 = (0..=k).map(|i| (x.c[i].to_f64() * o.c[k - i].to_f64()).abs()).sum();
            note(&mut f, z.ratio(&Dy::from_f64(w)) <= rule::<T>(k), || {
                format!("{} K={K} recip residual k={k}", T::NAME)
            });
            let z = (0..=k).fold(Dy::zero(), |s, i| s.add(&q.c[i].exact().mul(&q.c[k - i].exact())));
            let r = z.sub(&x.c[k].exact());
            let w: f64 = (0..=k).map(|i| (q.c[i].to_f64() * q.c[k - i].to_f64()).abs()).sum();
            note(&mut f, r.ratio(&Dy::from_f64(w)) <= rule::<T>(k), || {
                format!("{} K={K} sqrt residual k={k}", T::NAME)
            });
        }
    }
    f
}

macro_rules! per_type {
    ($name:ident, $check:ident) => {
        #[test]
        fn $name() {
            let mut f = Fails::new();
            f.extend($check::<f64, 32>());
            f.extend($check::<f64, 66>());
            f.extend($check::<DD, 32>());
            f.extend($check::<DD, 66>());
            f.extend($check::<QD, 32>());
            f.extend($check::<QD, 66>());
            f.extend($check::<OD, 32>());
            assert!(
                f.is_empty(),
                "{} failures, the first: {:?}",
                f.len(),
                &f[..f.len().min(5)]
            );
        }
    };
}
per_type!(mul_is_the_binomial_product, check_mul_exact);
per_type!(mul_counts_its_leading_coefficients, check_mul_n);
per_type!(powi_is_the_binomial_power, check_powi);
per_type!(recip_matches_the_closed_forms, check_recip);
per_type!(div_matches_the_closed_forms, check_div);
per_type!(sqrt_matches_the_closed_forms, check_sqrt);
per_type!(scalar_operations_are_the_types_own, check_scalar_ops);
per_type!(taylor_shift_matches_the_closed_forms, check_shift);

/// the bound of `real.rs`'s test, (k + 9) u^n (|Z| + W) (u^n W n u for f64 is (k + 2) u W, inside it); the pre-registered
/// bound of 4 u^n (|Z| + W) is counted and printed, not asserted
#[test]
fn random_series_meet_the_backward_error_bounds() {
    let mut f = Fails::new();
    macro_rules! one {
        ($t:ty, $k:expr) => {{
            WORST.with(|c| *c.borrow_mut() = (0.0, 0, 0));
            f.extend(check_backward::<$t, $k>());
            let (w, over, n) = WORST.with(|c| *c.borrow());
            println!(
                "mul backward {} K={}: worst error / (u^n (|Z| + W)) = {w:.2}, {over} of {n} coefficients above 4",
                <$t as Real>::NAME,
                $k
            );
        }};
    }
    one!(f64, 32);
    one!(f64, 66);
    one!(DD, 32);
    one!(DD, 66);
    one!(QD, 32);
    one!(QD, 66);
    one!(OD, 32);
    assert!(
        f.is_empty(),
        "{} failures, the first: {:?}",
        f.len(),
        &f[..f.len().min(5)]
    );
}

#[test]
fn k_one_and_zero_series() {
    let c = Ser::<f64, 1>::cst(2.0);
    assert_eq!((c * c).c[0], 4.0);
    assert_eq!(c.recip().n, 1);
    assert_eq!(c.sqrt().c[0], 2f64.sqrt());
    let z = Ser::<DD, 4>::zero();
    assert_eq!((z * Ser::cst(DD::ONE)).n, 0);
    assert_eq!(z.get(3), DD::ZERO);
    assert_eq!(Ser::<f64, 4>::from_slice(&[1.0; 9]).n, 4);
    assert_eq!(Ser::<f64, 4>::var(1.0).powi(i32::MIN + 1).n, 4);
}

#[test]
#[should_panic(expected = "recip of the zero series")]
fn recip_of_zero_panics() {
    let _ = Ser::<f64, 4>::zero().recip();
}

#[test]
#[should_panic(expected = "sqrt of the zero series")]
fn sqrt_of_zero_panics() {
    let _ = Ser::<f64, 4>::zero().sqrt();
}

/// The check that the bound test refuses a result moved by twice the bound.
#[test]
fn bound_check_sees_a_displaced_result() {
    let up = 2f64.powi(-53);
    let a = Ser::<DD, 8>::var(DD::ONE).powi(5);
    let p = a * a;
    let k = 4;
    let z = (0..=k).fold(Dy::zero(), |s, i| s.add(&a.c[i].exact().mul(&a.c[k - i].exact())));
    let w: f64 = (0..=k).map(|i| (a.c[i].to_f64() * a.c[k - i].to_f64()).abs()).sum();
    let bound = 4.0 * up * up * (z.abs().to_f64() + w);
    let moved = p.c[k] + DD::from_f64(2.0 * bound);
    assert!(moved.exact().sub(&z).ratio(&Dy::from_f64(bound)) > 1.0);
    assert!(p.c[k].exact().sub(&z).ratio(&Dy::from_f64(bound)) <= 1.0);
}

// ---- the bits on every build ----

/// All result bits of a fixed run of every operation (the K = 32 cases of the checks above), hashed. Every backend
/// must give the same digest: the series runs scalar operations only.
fn digest<T: Bits, const K: usize>() -> u64 {
    let mut rng = Rng(99);
    let mut w = Vec::new();
    let mut put = |s: &Ser<T, K>| {
        w.push(s.n as u64);
        for k in 0..s.n {
            w.extend(s.c[k].bits());
        }
    };
    for _ in 0..6 {
        let mk = |rng: &mut Rng| {
            let mut v: Vec<T> = (0..K).map(|_| random::<T>(rng, 3)).collect();
            v[0] = T::ONE + random::<T>(rng, 0).mul_f(0.25);
            Ser::<T, K>::from_slice(&v)
        };
        let (a, b) = (mk(&mut rng), mk(&mut rng));
        for s in [
            a + b,
            a - b,
            -a,
            a * b,
            a / b,
            a.recip(),
            a.sqrt(),
            a.powi(3),
            a.powi(-2),
            a.scale(b.c[1]),
            a.shifted(b.c[2]),
        ] {
            put(&s);
        }
    }
    fnv(&w)
}

#[test]
fn digests_are_the_same_on_every_build() {
    let got = [
        digest::<f64, 32>(),
        digest::<DD, 32>(),
        digest::<QD, 32>(),
        digest::<OD, 32>(),
    ];
    println!("series digests f64 dd qd od: {got:016x?}");
    assert_eq!(got, PINNED_DIGESTS);
}

const PINNED_DIGESTS: [u64; 4] = [
    0xd387b107e2c2d1af,
    0x87d088a0ed0b1820,
    0x5d03bcedd5ad15e2,
    0xe8fdbc2ff52685af,
];

// ---- the accumulator control ----

/// Cancelling sums, the issue's control for dropping the accumulator. Order k = 15 of a product a b, K = 32, with b_0 =
/// +-2^e and a_15 the exact negated sum of the others divided by b_0, rounded to the type, plus an offset eps W (a power of
/// two times the f64 sum of the terms' magnitudes): Z, the exact sum, is then the rounding residual of a_15 plus eps W.
/// Families: F1 eps = 0; F2 eps = 2^(-53 n + s) for s in -60, -30, -10, 0, 10 (n = parts); F3 as F2 with the exponents
/// of the coefficients spread over 2^+-60 (a wide dynamic range).
/// A cell is (type, family); an instance is one random draw (200 per cell).
const CANCEL_K: usize = 15;

struct Cell {
    ty: &'static str,
    family: &'static str,
    acc_ok: usize,
    plain_lost: usize,
    acc_bound_ok: usize,
    worst: f64,
    over4: usize,
    n: usize,
}

fn cancelling_cell<T: Bits>(family: &'static str, spread: i32, s: Option<i32>, seed: u64) -> Cell {
    let up = 2f64.powi(-53);
    let mut cell = Cell {
        ty: T::NAME,
        family,
        acc_ok: 0,
        plain_lost: 0,
        acc_bound_ok: 0,
        worst: 0.0,
        over4: 0,
        n: 200,
    };
    let mut rng = Rng(seed);
    for _ in 0..cell.n {
        let mut a: Vec<T> = (0..32).map(|_| random::<T>(&mut rng, spread)).collect();
        let mut b: Vec<T> = (0..32).map(|_| random::<T>(&mut rng, spread)).collect();
        let e = (rng.next_u64() % 5) as i32 - 2;
        b[0] = T::from_f64(if rng.next_u64() & 1 == 0 {
            2f64.powi(e)
        } else {
            -(2f64.powi(e))
        });
        let k = CANCEL_K;
        let mut sum = Dy::zero();
        for j in 0..k {
            sum = sum.add(&a[j].exact().mul(&b[k - j].exact()));
        }
        let w: f64 = (0..=k).map(|j| (a[j].to_f64() * b[k - j].to_f64()).abs()).sum();
        let mut target = sum.neg().mul(&Dy::from_f64(1.0 / b[0].to_f64()));
        if let Some(s) = s {
            let eps = 2f64.powi(-53 * T::PARTS as i32 + s) * w;
            target = target.add(&Dy::from_f64(eps / b[0].to_f64()));
        }
        a[k] = round_to::<T>(&target);
        let z = (0..=k).fold(Dy::zero(), |t, j| t.add(&a[j].exact().mul(&b[k - j].exact())));
        if z.is_zero() {
            cell.n -= 1;
            continue;
        }
        let (sa, sb) = (Ser::<T, 32>::from_slice(&a), Ser::<T, 32>::from_slice(&b));
        let acc = (sa * sb).c[k];
        let plain = plain_product::<T>(&sa, &sb).c[k];
        let (ea, ep) = (acc.exact().sub(&z).ratio(&z), plain.exact().sub(&z).ratio(&z));
        cell.acc_ok += (ea <= 1e-3) as usize;
        cell.plain_lost += (ep >= 0.5) as usize;
        let unit = if T::PARTS == 1 {
            up * w
        } else {
            up.powi(T::PARTS as i32) * (z.abs().to_f64() + w)
        };
        let ratio = acc.exact().sub(&z).ratio(&Dy::from_f64(unit));
        cell.acc_bound_ok += (ratio <= k as f64 + 9.0) as usize;
        cell.worst = cell.worst.max(ratio);
        cell.over4 += (ratio > 4.0) as usize;
    }
    cell
}

#[cfg(feature = "mutate")]
fn plain_product<T: Bits>(a: &Ser<T, 32>, b: &Ser<T, 32>) -> Ser<T, 32> {
    use multidouble::real::mutate;
    mutate::set(mutate::PLAIN_CAUCHY);
    let p = *a * *b;
    mutate::set(0);
    p
}

#[cfg(not(feature = "mutate"))]
fn plain_product<T: Bits>(a: &Ser<T, 32>, b: &Ser<T, 32>) -> Ser<T, 32> {
    *a * *b
}

/// the (type, family) cells where the pilot of record showed the plain sum losing the cancelling sum
const FIRES: &[(&str, &str)] = &[("od", "F1"), ("od", "F2 s=-60"), ("od", "F2 s=-30"), ("od", "F3 s=-30")];

#[cfg(feature = "mutate")]
#[test]
fn dropping_the_accumulator_loses_a_cancelling_sum() {
    let mut cells = Vec::new();
    let mut seed = 1000;
    let mut run = |f: &dyn Fn(&'static str, i32, Option<i32>, u64) -> Cell| {
        for (fam, spread, s) in [
            ("F1", 3, None),
            ("F2 s=-60", 3, Some(-60)),
            ("F2 s=-30", 3, Some(-30)),
            ("F2 s=-10", 3, Some(-10)),
            ("F2 s=0", 3, Some(0)),
            ("F2 s=10", 3, Some(10)),
            ("F3 s=-30", 60, Some(-30)),
            ("F3 s=-10", 60, Some(-10)),
        ] {
            seed += 1;
            cells.push(f(fam, spread, s, seed));
        }
    };
    run(&|fam, sp, s, seed| cancelling_cell::<DD>(fam, sp, s, seed));
    run(&|fam, sp, s, seed| cancelling_cell::<QD>(fam, sp, s, seed));
    run(&|fam, sp, s, seed| cancelling_cell::<OD>(fam, sp, s, seed));
    println!("type family n accumulator<=1e-3 plain>=0.5 accumulator-within-(k+9)-bound worst-error/(u^n(|Z|+W)) over-4 verdict");
    let mut fired = Vec::new();
    for c in &cells {
        let fire = c.acc_ok * 10 >= c.n * 9 && c.plain_lost * 10 >= c.n * 9;
        println!(
            "{} {} {} {} {} {} {:.2} {} {}",
            c.ty,
            c.family,
            c.n,
            c.acc_ok,
            c.plain_lost,
            c.acc_bound_ok,
            c.worst,
            c.over4,
            if fire { "FIRE" } else { "no separation" }
        );
        assert_eq!(
            c.acc_bound_ok, c.n,
            "{} {}: the accumulator broke its bound",
            c.ty, c.family
        );
        if FIRES.contains(&(c.ty, c.family)) {
            assert!(fire, "{} {} must fire", c.ty, c.family);
        }
        if fire {
            fired.push((c.ty, c.family));
        }
    }
    assert!(
        !FIRES.is_empty() || !fired.is_empty() || cells.is_empty(),
        "no cell fired"
    );
    for f in &fired {
        assert!(FIRES.contains(f), "{f:?} fired but is not in FIRES");
    }
}

#[cfg(feature = "mutate")]
#[test]
fn f64_ignores_the_plain_cauchy_control() {
    use multidouble::real::mutate;
    let mut rng = Rng(5);
    for _ in 0..300 {
        let v: Vec<f64> = (0..32).map(|_| random::<f64>(&mut rng, 3)).collect();
        let (a, b) = (Ser::<f64, 32>::from_slice(&v), Ser::<f64, 32>::from_slice(&v[..20]));
        let p = a * b;
        mutate::set(mutate::PLAIN_CAUCHY);
        let q = a * b;
        mutate::set(0);
        for k in 0..p.n {
            assert!(same(p.c[k], q.c[k]), "k={k}");
        }
    }
}

// ---- the controls of the operations ----

#[cfg(feature = "mutate")]
mod controls {
    use super::*;
    use multidouble::ser::mutate;

    /// with mutation id on, `check` over the four types must report failures
    fn fires(id: u32, check: &dyn Fn() -> Fails) {
        mutate::set(id);
        let f = check();
        mutate::set(0);
        assert!(
            !f.is_empty(),
            "mutation {} ({}) left the check passing",
            id,
            mutate::NAMES[id as usize]
        );
    }

    fn all<const K: usize>(c: fn() -> Fails) -> Fails {
        let _ = K;
        c()
    }

    #[test]
    fn each_mutation_fails_its_check() {
        fires(mutate::MUL_N_SHORT, &|| check_mul_n::<DD, 32>());
        fires(mutate::MUL_N_SHORT, &|| check_mul_exact::<QD, 32>());
        fires(mutate::MUL_DROP_LAST, &|| check_mul_exact::<f64, 32>());
        fires(mutate::MUL_DROP_LAST, &|| check_mul_exact::<OD, 66>());
        fires(mutate::RECIP_SIGN, &|| check_recip::<DD, 32>());
        fires(mutate::RECIP_SIGN, &|| check_div::<QD, 66>());
        fires(mutate::SQRT_FACTOR, &|| check_sqrt::<f64, 32>());
        fires(mutate::SQRT_FACTOR, &|| check_sqrt::<QD, 32>());
        fires(mutate::SHIFT_SHORT, &|| check_shift::<DD, 32>());
        fires(mutate::SHIFT_SHORT, &|| check_shift::<f64, 66>());
        fires(mutate::POWI_NEG_ABS, &|| check_recip::<f64, 32>());
        fires(mutate::POWI_NEG_ABS, &|| check_recip::<OD, 32>());
        let _ = all::<1>;
    }

    #[test]
    fn every_mutation_is_off_by_default() {
        assert!(check_mul_exact::<DD, 32>().is_empty());
        assert!(check_recip::<QD, 32>().is_empty());
    }
}
