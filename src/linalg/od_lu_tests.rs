use super::odlu::resid_mixed;
use super::qdlu::{resid_od, zero_rows};
use super::*;
use crate::od::OD;
use crate::simd::{self, Kernel};

/// ODLu on one backend, in getf2's order or the blocked one: the bits of the factors (with the parallel trailing
/// update), the pivots, and the solutions of A x = b and A^T x = b
#[derive(Clone)]
struct OdOnBackend {
    n: usize,
    ld: usize,
    c: [Vec<f64>; 8],
    b: Vec<OD>,
    blocked: bool,
}

impl Kernel for OdOnBackend {
    type Output = Vec<u64>;
    /// the bits of the factors, pivots and solutions on the backend S
    #[inline(always)]
    fn run<S: Simd>(self) -> Vec<u64> {
        let lu = if self.blocked {
            ODLu::factor_blocked_on::<S>(self.n, self.ld, self.c, true, OdLuControl::None)
        } else {
            ODLu::factor_on::<S>(self.n, self.ld, self.c, true, OdLuControl::None)
        }
        .unwrap();
        let (mut x, mut y) = (self.b.clone(), self.b);
        lu.solve_on::<S>(&mut x);
        lu.solve_t(&mut y);
        let bits = |v: &[f64]| v.iter().map(|f| f.to_bits()).collect::<Vec<u64>>();
        let parts = |v: &[OD]| -> Vec<u64> { v.iter().flat_map(|q| q.x.map(f64::to_bits)).collect() };
        let perm: Vec<u64> = lu.perm.iter().map(|&p| p as u64).collect();
        [bits(&lu.c.concat()), perm, parts(&x), parts(&y)].concat()
    }
}

/// An octo-double matrix of order n with all eight parts in use, zero outside the 8 x 8 blocks at most band blocks
/// from the diagonal; its leading dimension, and a b with zeros and negative zeros
fn od_case(n: usize, band: usize) -> (usize, [Vec<f64>; 8], Vec<OD>) {
    let ld = ld_for(n);
    let mut s = 0x9e37_79b9_7f4a_7c15u64;
    let mut next = move || {
        s ^= s << 13;
        s ^= s >> 7;
        s ^= s << 17;
        (s >> 11) as f64 / (1u64 << 53) as f64 - 0.5
    };
    let mut c: [Vec<f64>; 8] = std::array::from_fn(|_| vec![0.0; ld * n]);
    for j in 0..n {
        for i in 0..n {
            if (i / 8).abs_diff(j / 8) > band {
                continue;
            }
            let mut x = [0.0; 8];
            x[0] = next() + if i == j { 3.0 } else { 0.0 };
            for q in 1..8 {
                x[q] = x[q - 1] * next() * 2f64.powi(-52);
            }
            let v = OD::new(x);
            for q in 0..8 {
                c[q][j * ld + i] = v.x[q];
            }
        }
    }
    let b: Vec<OD> = (0..n)
        .map(|i| match i % 5 {
            0 => OD::ZERO,
            3 => OD::from_f64(-0.0),
            _ => OD::new(std::array::from_fn(|q| next() * 2f64.powi(-53 * q as i32))),
        })
        .collect();
    (ld, c, b)
}

/// The octo-double LU's factors (with the parallel trailing update), pivots and solutions of A x = b and A^T x = b
/// are bitwise the same on every backend this CPU runs, in getf2's order and the blocked one, on a block-sparse
/// matrix (skipped zero updates) with all eight parts in use and a b with zeros and negative zeros, and in the
/// blocked order also with rows and columns scaled by 2^+-40 (entries that take the octo-double updates) and, on
/// NEON with SME, on a dense matrix of order `SME_MIN_N` or more, whose trailing sums are SME's outer products.
/// Control: one flipped low bit is caught by the same comparison.
#[test]
fn od_lu_every_backend_gives_the_same_bits() {
    let n = 61;
    let (ld, c, b) = od_case(n, 1);
    let mut scaled = c.clone();
    for j in 0..n {
        for i in 0..n {
            let e = ((i * 7 + j * 3) % 5) as i32 * 20 - 40;
            for part in scaled.iter_mut() {
                part[j * ld + i] *= 2f64.powi(e);
            }
        }
    }
    let mut runs = vec![
        (n, ld, c.clone(), b.clone(), false),
        (n, ld, c, b.clone(), true),
        (n, ld, scaled, b, true),
    ];
    if crate::sme::available() {
        let n = SME_MIN_N + 5;
        let (ld, c, b) = od_case(n, usize::MAX);
        runs.push((n, ld, c, b, true));
    }
    let mut ran = Vec::new();
    for (n, ld, c, b, blocked) in runs {
        ran = simd::for_each_available(OdOnBackend { n, ld, c, b, blocked });
        let (first, want) = (ran[0].0, &ran[0].1);
        for (name, got) in &ran[1..] {
            let differ = want.iter().zip(got).filter(|(a, b)| a != b).count();
            assert_eq!(differ, 0, "{name} against {first}, n {n}, blocked {blocked}");
        }
    }
    let want = &ran[0].1;
    let mut wrong = want.clone();
    let m = want.len() / 2;
    wrong[m] ^= 1;
    assert_eq!(want.iter().zip(&wrong).filter(|(a, b)| a != b).count(), 1);
    println!(
        "ODLu bitwise the same on {:?}",
        ran.iter().map(|r| r.0).collect::<Vec<_>>()
    );
}

/// `resid_mixed` of A and b, and `resid_od` of their quad-double leading parts, on one backend
#[derive(Clone)]
struct ResidOnBackend {
    ld: usize,
    a: [Vec<f64>; 8],
    b: Vec<OD>,
    x: Vec<OD>,
}

impl Kernel for ResidOnBackend {
    type Output = [Vec<QD>; 2];
    #[inline(always)]
    fn run<S: Simd>(self) -> [Vec<QD>; 2] {
        let n = self.b.len();
        let a4: [Vec<f64>; 4] = std::array::from_fn(|q| self.a[q].clone());
        let b4: Vec<QD> = self.b.iter().map(|v| v.to_qd()).collect();
        let (mut m, mut o) = (vec![QD::ZERO; n], vec![QD::ZERO; n]);
        resid_mixed::<S>(self.ld, &self.a, &self.b, &self.x, &mut m);
        resid_od::<S>(self.ld, &a4, &b4, &self.x, &mut o);
        [m, o]
    }
}

/// b_i - sum_k a_ik x_k for every row on the scalar `OdAcc`, b first and then every column in order, except the
/// 8 rows of column k from row 8 r where drop is (r, k)
fn resid_every_column(
    b: impl Fn(usize) -> OD,
    a: impl Fn(usize, usize) -> OD,
    x: &[OD],
    drop: Option<(usize, usize)>,
) -> Vec<QD> {
    (0..x.len())
        .map(|i| {
            (0..x.len())
                .filter(|&k| drop != Some((i / 8, k)))
                .fold(crate::od::OdAcc::zero().add(b(i)), |acc, k| {
                    acc.add_prod(a(i, k), -x[k])
                })
                .finish()
                .to_qd()
        })
        .collect()
}

/// The refinement residuals skip 8 rows of a column that are zero. Pass: on every backend, `resid_mixed` and
/// `resid_od` of a banded A (zero 8-row blocks off the band, and rows 16..24 zero in every column) with b holding
/// zeros and -0 and x of both signs give the bits of the sums over every column on `OdAcc`. Control: the sums with
/// one nonzero 8-row block left out differ.
#[test]
fn resid_skips_zero_rows_bitwise() {
    let n = 45;
    let (ld, mut a, b) = od_case(n, 1);
    for part in a.iter_mut() {
        for k in 0..n {
            part[k * ld + 16..k * ld + 24].fill(0.0);
        }
    }
    let x: Vec<OD> = (0..n)
        .map(|k| {
            let v = b[(7 * k + 3) % n] + OD::from_f64(0.5);
            if k % 2 == 0 {
                v
            } else {
                -v
            }
        })
        .collect();
    let mut skipped = 0;
    for i in (0..n).step_by(8) {
        skipped += (0..n).filter(|&k| zero_rows(&a[0][k * ld + i..k * ld + i + 8])).count();
    }
    assert!(skipped > n, "only {skipped} zero blocks");
    let a8 = |i: usize, k: usize| OD {
        x: std::array::from_fn(|q| a[q][k * ld + i]),
    };
    let a4 = |i: usize, k: usize| {
        OD::from_qd(QD {
            x: std::array::from_fn(|q| a[q][k * ld + i]),
        })
    };
    let want = [
        resid_every_column(|i| b[i], a8, &x, None),
        resid_every_column(|i| OD::from_qd(b[i].to_qd()), a4, &x, None),
    ];
    let bits = |v: &[QD]| v.iter().flat_map(|q| q.x.map(f64::to_bits)).collect::<Vec<u64>>();
    let ran = simd::for_each_available(ResidOnBackend {
        ld,
        a: a.clone(),
        b: b.clone(),
        x: x.clone(),
    });
    for (name, got) in &ran {
        for (f, (g, w)) in ["resid_mixed", "resid_od"].iter().zip(got.iter().zip(&want)) {
            let differ = bits(g).iter().zip(&bits(w)).filter(|(p, q)| p != q).count();
            assert_eq!(differ, 0, "{f} on {name}: {differ} of {} words differ", 4 * n);
        }
    }
    let wrong = resid_every_column(|i| b[i], a8, &x, Some((0, 0)));
    assert_ne!(
        bits(&wrong),
        bits(&want[0]),
        "control: a nonzero block left out went unseen"
    );
    println!(
        "{skipped} zero blocks skipped, the sums' bits on {:?}",
        ran.iter().map(|r| r.0).collect::<Vec<_>>()
    );
}
