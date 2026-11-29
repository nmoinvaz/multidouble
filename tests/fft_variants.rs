//! The exact long convolutions of benches/fft_variants against the integer reference, each check with a control that
//! feeds it a wrong result.
#![allow(dead_code, clippy::needless_range_loop, clippy::manual_is_multiple_of)]

#[path = "../benches/fft_variants/common.rs"]
mod common;
#[path = "../benches/fft_variants/fft.rs"]
mod fft;
#[path = "../benches/fft_variants/ntt32.rs"]
mod ntt32;
#[path = "../benches/fft_variants/ntt64.rs"]
mod ntt64;
#[path = "../benches/fft_variants/ops.rs"]
mod ops;

use common::*;
use multidouble::native::{DV, OV, QV};

type Out = Vec<[i64; LN]>;

fn digits2<E: Make>(prec: Prec, p: &Plan, kind: Kind) -> (Vec<multidouble::native::V8>, Vec<multidouble::native::V8>) {
    let a = operand::<E>(p.la, prec, kind, 11);
    let b = operand::<E>(p.lb, prec, kind, 12);
    let (mut da, mut db) = (Vec::new(), Vec::new());
    digits_of(&a, p.t, p.b, p.la, &mut da);
    digits_of(&b, p.t, p.b, p.lb, &mut db);
    (da, db)
}

fn run(e: &mut dyn Engine, p: &Plan, da: &[multidouble::native::V8], db: &[multidouble::native::V8]) -> (Out, f64) {
    let mut out = Vec::new();
    let fr = e.conv(p, da, db, &mut out, &mut Stages::default());
    (out, fr)
}

fn engines() -> Vec<Box<dyn Engine>> {
    vec![
        Box::new(fft::Float::new(12)),
        Box::new(ntt32::Ntt32::new(2)),
        Box::new(ntt32::Ntt32::new(3)),
        Box::new(ntt64::Ntt64::new()),
    ]
}

/// every engine at one digit width equals the reference at the sampled terms and the engines equal each other at all
fn agree<E: Make>(prec: Prec, lg: usize, b: i32, kind: Kind) {
    let n = 1usize << (lg - 1);
    let mut first: Option<(String, Out)> = None;
    for mut e in engines() {
        // the same digits for all: the float engine's even t decides
        let p = plan(prec, b, n, n, true, false);
        let (da, db) = digits2::<E>(prec, &p, kind);
        assert!(e.feasible(&p), "{} b {b} lg {lg}", e.name());
        let (out, fr) = run(e.as_mut(), &p, &da, &db);
        assert!(fr < 0.25, "{} frac {fr}", e.name());
        let ks = sample_ks(p.lc, 24);
        assert_eq!(
            mismatches(&out, &da, &db, &p, &ks),
            0,
            "{} {} lg {lg} b {b}",
            prec.name(),
            e.name()
        );
        // the control: a weight off by one is seen
        let mut bad = out.clone();
        bad[ks[2] * p.nq + p.nq / 2][3] += 1;
        assert_eq!(mismatches(&bad, &da, &db, &p, &ks), 1, "control {}", e.name());
        match &first {
            None => first = Some((e.name(), out)),
            Some((n0, o0)) => assert!(o0 == &out, "{n0} and {} differ", e.name()),
        }
    }
}

#[test]
fn agree_dd() {
    for lg in [4, 7, 10] {
        agree::<DV>(Prec::Dd, lg, 12, Kind::Random);
        agree::<DV>(Prec::Dd, lg, 12, Kind::Full);
    }
}

#[test]
fn agree_qd() {
    for lg in [5, 9] {
        agree::<QV>(Prec::Qd, lg, 12, Kind::Random);
        agree::<QV>(Prec::Qd, lg, 12, Kind::Full);
    }
}

#[test]
fn agree_od() {
    for lg in [6, 8] {
        agree::<OV>(Prec::Od, lg, 12, Kind::Random);
        agree::<OV>(Prec::Od, lg, 12, Kind::Full);
    }
}

/// every digit at its balanced maximum 2^(b-1): the weights reach their bound
fn planted(p: &Plan) -> (Vec<multidouble::native::V8>, Vec<multidouble::native::V8>) {
    let d = multidouble::native::V8::splat((1i64 << (p.b - 1)) as f64);
    (vec![d; p.la * p.t], vec![d; p.lb * p.t])
}

/// the NTTs at the widest digits their range allows, on operands that reach the bound; one bit wider they wrap
#[test]
fn ntt_widest() {
    for (prec, lg) in [(Prec::Dd, 13usize), (Prec::Qd, 12), (Prec::Od, 11)] {
        let n = 1usize << (lg - 1);
        let mut es: Vec<Box<dyn Engine>> = vec![
            Box::new(ntt32::Ntt32::new(2)),
            Box::new(ntt32::Ntt32::new(3)),
            Box::new(ntt64::Ntt64::new()),
        ];
        for e in es.iter_mut() {
            let b = (8..=40)
                .rev()
                .find(|&b| e.feasible(&plan(prec, b, n, n, false, false)))
                .unwrap();
            let p = plan(prec, b, n, n, false, false);
            let (da, db) = planted(&p);
            let (out, _) = run(e.as_mut(), &p, &da, &db);
            let ks = sample_ks(p.lc, 16);
            assert_eq!(
                mismatches(&out, &da, &db, &p, &ks),
                0,
                "{} {} b {b}",
                prec.name(),
                e.name()
            );
            // wider digits leave the range (the three-prime engine's weights are cut at i64, so it wraps later)
            assert!(
                !e.feasible(&plan(prec, b + 1, n, n, false, false)),
                "{} b {}",
                e.name(),
                b + 1
            );
            let wrapped = (b + 1..=(b + 4).min(30)).any(|b1| {
                let p1 = plan(prec, b1, n, n, false, false);
                let (da, db) = planted(&p1);
                let (out, _) = run(e.as_mut(), &p1, &da, &db);
                mismatches(&out, &da, &db, &p1, &sample_ks(p1.lc, 16)) > 0
            });
            assert!(wrapped, "control {} b {}", e.name(), b + 1);
        }
    }
}

/// the float engine at a digit width past its accuracy: the weights are wrong, and the largest distance from an integer
/// says so
#[test]
fn float_too_wide() {
    let (prec, lg) = (Prec::Dd, 12usize);
    let n = 1usize << (lg - 1);
    let mut e = fft::Float::new(26);
    let p = plan(prec, 26, n, n, true, false);
    let (da, db) = digits2::<DV>(prec, &p, Kind::Full);
    let (out, fr) = run(&mut e, &p, &da, &db);
    let ks = sample_ks(p.lc, 16);
    assert!(fr > 0.25 || mismatches(&out, &da, &db, &p, &ks) > 0, "frac {fr}");
}

/// the CRT's centered residue and the reference for a sum near the range's ends
#[test]
fn crt_range() {
    let pr: Vec<_> = ntt32::PRIMES[..2].iter().map(|&p| ntt32::Prime::new(p)).collect();
    let m = pr[0].p as i128 * pr[1].p as i128;
    for v in [0i128, 1, -1, 12345678901234, -12345678901234, m / 2 - 1, -(m / 2) + 1] {
        let x: Vec<u32> = pr.iter().map(|p| v.rem_euclid(p.p as i128) as u32).collect();
        assert_eq!(ntt32::crt_test(&x, &pr) as i128, v);
    }
}

/// the row operations against u128 arithmetic at the edges of [0, p) and random values, and a control that a wrong row
/// is seen
#[test]
fn lane_ops() {
    for pi in 0..3 {
        let pr = ntt32::Prime::new(ntt32::PRIMES[pi]);
        let p = pr.p as u64;
        let edge = [0u32, 1, 2, pr.p / 2, pr.p / 2 + 1, pr.p - 2, pr.p - 1, 1 << 31];
        let mut rng = Rng(77);
        let mut vals: Vec<u32> = edge.iter().map(|&v| v % pr.p).collect();
        vals.extend((0..64).map(|_| (rng.next() % p) as u32));
        let check = |got: &[u32; 8], want: &[u64; 8]| got.iter().zip(want).all(|(&g, &w)| g as u64 == w);
        for &x in &vals {
            let a: [u32; 8] = std::array::from_fn(|l| vals[(l * 7 + x as usize) % vals.len()]);
            let b: [u32; 8] = std::array::from_fn(|l| vals[(l * 5 + 3) % vals.len()]);
            let w = ntt32::mont(x as u64, &pr);
            let sum: [u64; 8] = std::array::from_fn(|l| (a[l] as u64 + b[l] as u64) % p);
            let dif: [u64; 8] = std::array::from_fn(|l| (a[l] as u64 + p - b[l] as u64) % p);
            // mulw by mont(x) is a x mod p
            let prd: [u64; 8] = std::array::from_fn(|l| a[l] as u64 * x as u64 % p);
            assert!(check(&ntt32::lane::add(&a, &b, pr.p), &sum), "add p {p}");
            assert!(check(&ntt32::lane::sub(&a, &b, pr.p), &dif), "sub p {p}");
            assert!(check(&ntt32::lane::mulw(&a, w, pr.p), &prd), "mulw p {p}");
            let mut bad = ntt32::lane::mulw(&a, w, pr.p);
            bad[3] = bad[3].wrapping_add(1);
            assert!(!check(&bad, &prd), "control");
        }
    }
}

/// the sums of products and the two-prime CRT against u128 arithmetic, at the extremes of the residues and random
/// ones, each with a control
#[test]
fn lane_dot_crt() {
    let pr = [ntt32::PRIMES[0], ntt32::PRIMES[1]].map(ntt32::Prime::new);
    for p in pr {
        let pp = p.p as u128;
        let k = ntt32::Dot::new(&p);
        // 2^-32 mod p
        let inv32 = {
            let (mut r, mut b, mut e) = (1u128, (1u128 << 32) % pp, pp - 2);
            while e > 0 {
                if e & 1 == 1 {
                    r = r * b % pp;
                }
                b = b * b % pp;
                e >>= 1;
            }
            r
        };
        let mut rng = Rng(5);
        for case in 0..40usize {
            let t = 1 + case % 9;
            let mk = |rng: &mut Rng, rows: usize| -> Vec<[u32; 8]> {
                (0..rows)
                    .map(|_| {
                        std::array::from_fn(|_| match case % 4 {
                            0 => p.p - 1,
                            1 => 0,
                            _ => (rng.next() % p.p as u64) as u32,
                        })
                    })
                    .collect()
            };
            let (x, y) = (mk(&mut rng, t), mk(&mut rng, t));
            let yl: Vec<[u32; 8]> = y.iter().map(|r| r.map(|v| v & 0xffff)).collect();
            let yh: Vec<[u32; 8]> = y.iter().map(|r| r.map(|v| v >> 16)).collect();
            let q = t - 1;
            let got = ntt32::lane::dot(&x, &yl, &yh, 0, q, q, &k);
            let want: [u32; 8] = std::array::from_fn(|l| {
                let s: u128 = (0..=q).map(|r| x[r][l] as u128 * y[q - r][l] as u128 % pp).sum();
                (s % pp * inv32 % pp) as u32
            });
            assert_eq!(got, want, "dot p {} case {case}", p.p);
            let mut bad = got;
            bad[5] ^= 1;
            assert_ne!(bad, want, "control");
        }
    }
    let c = ntt32::Crt2::new(&pr);
    let m = c.m as i128;
    let mut rng = Rng(9);
    let mut vs: Vec<i128> = vec![0, 1, -1, m / 2, -(m / 2), m / 2 - 1, -(m / 2) + 1, 1 << 40, -(1 << 40)];
    vs.extend((0..64).map(|_| (rng.next() as i128 % m) - m / 2));
    for chunk in vs.chunks(8) {
        let mut v = [0i128; 8];
        v[..chunk.len()].copy_from_slice(chunk);
        let x0: [u32; 8] = std::array::from_fn(|l| v[l].rem_euclid(pr[0].p as i128) as u32);
        let x1: [u32; 8] = std::array::from_fn(|l| v[l].rem_euclid(pr[1].p as i128) as u32);
        let got = ntt32::lane::crt2(&x0, &x1, &c);
        let want: [i64; 8] = std::array::from_fn(|l| v[l] as i64);
        assert_eq!(got, want);
        let mut bad = got;
        bad[2] += 1;
        assert_ne!(bad, want, "control");
    }
}

/// a series block like the dumps': lane l of coefficient i is a random octo-double of exponent in [0, 24) times
/// 2^(-s_l (start + i)), and the frame its largest scaled exponent (series.rs's `blocks`)
fn synthetic(n: usize, start: [i64; 2]) -> ops::Ops {
    let s: [i32; LN] = std::array::from_fn(|l| l as i32);
    let mut rng = Rng(21);
    let mut x = [Vec::new(), Vec::new()];
    let mut frame = [[i32::MIN; LN]; 2];
    for w in 0..2 {
        x[w] = vec![0.0; n * 8 * LN];
        for i in 0..n {
            for ln in 0..LN {
                let d = (rng.next() % 24) as i32;
                let od = rng.od(d);
                let idx = start[w] as i32 + i as i32;
                for p in 0..8 {
                    x[w][(i * 8 + p) * LN + ln] = od.x[p] * pow2(-s[ln] * idx);
                }
                frame[w][ln] = frame[w][ln].max(expo(x[w][i * 8 * LN + ln]) + s[ln] * idx);
            }
        }
    }
    ops::Ops {
        n,
        np: 8,
        prec: 424,
        spread: 32,
        start,
        o: start[0] + start[1],
        s,
        frame,
        x,
    }
}

/// the operand file survives its bytes, and a damaged file is refused
#[test]
fn ops_file_round_trip() {
    let o = synthetic(16, [100, 200]);
    let b = o.to_bytes();
    let p = ops::Ops::parse(&b).unwrap();
    assert!(p.n == o.n && p.np == 8 && p.prec == 424 && p.spread == 32 && p.start == o.start && p.o == o.o);
    assert!(p.s == o.s && p.frame == o.frame && p.x == o.x);
    // the controls
    let mut bad = b.clone();
    bad[0] ^= 1;
    assert!(ops::Ops::parse(&bad).is_err());
    assert!(ops::Ops::parse(&b[..b.len() - 8]).is_err());
    let mut bad = b.clone();
    let at = b.len() - 100;
    bad[at] ^= 0x10;
    assert!(ops::Ops::parse(&bad).unwrap().x != o.x);
}

/// each coefficient's digits hold its value times its own 2^k; with one k for the block they do not
#[test]
fn ops_digits() {
    let (prec, b, n) = (Prec::Dd, 24, 32);
    let o = synthetic(n, [100, 200]);
    let p = plan(prec, b, n, n, false, false);
    let held = |a: &Operand<DV>| -> Vec<(f64, f64)> {
        let mut d = Vec::new();
        digits_of(a, p.t, p.b, n, &mut d);
        let mut out = Vec::new();
        for i in 0..n {
            for ln in 0..LN {
                let v: f64 = (0..p.t)
                    .map(|r| d[i * p.t + r].to_array()[ln] * pow2(b * r as i32))
                    .sum();
                let k = a.ks.get(i).unwrap_or(&a.k)[ln];
                out.push((v, scalbn(o.x[0][i * 8 * LN + ln], k)));
            }
        }
        out
    };
    let mut a = o.operand::<DV>(0, n, prec);
    let agree = |h: &[(f64, f64)]| h.iter().all(|&(v, w)| (v - w).abs() <= 1e-9 * w.abs());
    assert!(agree(&held(&a)));
    // the control: the first coefficient's scale on all of them
    let k0 = a.ks[0];
    a.ks.iter_mut().for_each(|k| *k = k0);
    assert!(!agree(&held(&a)));
}

/// a frame that is not the block's largest scaled exponent is caught
#[test]
fn ops_frame_control() {
    let mut o = synthetic(16, [100, 200]);
    assert!(std::panic::catch_unwind(|| o.operand::<DV>(0, 16, Prec::Dd)).is_ok());
    o.frame[0][3] -= 4;
    assert!(std::panic::catch_unwind(|| o.operand::<DV>(0, 16, Prec::Dd)).is_err());
}
