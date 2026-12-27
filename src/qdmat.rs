//! The product of two quad-double matrices, 8 lanes at a time on the best SIMD backend, the same bits on every
//! backend. From an inner dimension and row and column counts of [`OZAKI_MIN`] up its sums are formed by Ozaki scheme
//! II (`crate::ozaki`), as the LUs' trailing products are; other products add quad-double products on [`QDotAcc`].
//! The Python package's `qd_matmul` is this.
use crate::ozaki::{Params, Qd, KLONG};
use crate::qv::{QDotAcc, QV};
use crate::simd::{self, Kernel, Simd};
use crate::v8::{M8, V8};

/// The smallest n, m and k whose products `qd_matmul` forms by Ozaki scheme II
pub const OZAKI_MIN: usize = 16;

/// The memory, in bytes, that the residues of a panel of B's columns take at most, beyond 8 columns
const PANEL_BYTES: usize = 32 << 20;

/// The columns of B in a panel for an inner dimension m: as many as `PANEL_BYTES` holds, in multiples of 8
fn panel(m: usize) -> usize {
    (PANEL_BYTES / (8 * Qd::u_len(m.next_multiple_of(8))))
        .max(8)
        .next_multiple_of(8)
}

/// The four parts of a matrix, each row-major
type Parts<'a> = [&'a [f64]; 4];

/// A B in quad-double for A (n, m) and B (m, k), each as four row-major part slices, the parts of an entry normalized
/// as a quad-double keeps them. Returns the four parts of A B, (n, k), the same bits on every backend, barring
/// underflow and overflow. From n, m and k of [`OZAKI_MIN`] up, and m up to 512, the sums come by Ozaki scheme II:
/// entry (i, j) errs by about 2^-205.8 sum_l |a_il b_lj| at most (`crate::ozaki`; tested, not proved). Other products
/// are sums on [`QDotAcc`], the bits of `add_prod` over l and `finish`.
///
/// Panics unless the slices of A have n m entries and those of B m k.
pub fn qd_matmul(n: usize, m: usize, k: usize, a: [&[f64]; 4], b: [&[f64]; 4]) -> [Vec<f64>; 4] {
    let (nm, mk) = (n.checked_mul(m), m.checked_mul(k));
    assert!(
        a.iter().all(|p| nm == Some(p.len())) && b.iter().all(|p| mk == Some(p.len())),
        "qd_matmul: A must have n m entries and B m k in all four parts"
    );
    assert!(n.checked_mul(k).is_some(), "qd_matmul: n k overflows");
    let way = if n.min(m).min(k) >= OZAKI_MIN && m <= KLONG {
        OZAKI
    } else {
        Way::Sums
    };
    simd::dispatch(MatMulOf { n, m, k, a, b, way })
}

/// How `MatMulOf` forms its products: the tests force each way, and break the Ozaki one for their controls.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Way {
    /// sums of quad-double products on `QDotAcc`
    Sums,
    /// Ozaki scheme II; drop_last zeroes the CRT's last residue and no_fallback keeps the flagged entries' products
    Ozaki { drop_last: bool, no_fallback: bool },
}

const OZAKI: Way = Way::Ozaki {
    drop_last: false,
    no_fallback: false,
};

/// `qd_matmul` on the backend S
#[derive(Clone, Copy)]
struct MatMulOf<'a> {
    n: usize,
    m: usize,
    k: usize,
    a: Parts<'a>,
    b: Parts<'a>,
    way: Way,
}

/// Entry x[at] and the 7 after it, zero from end on
#[inline(always)]
fn load<S: Simd>(x: &[f64], at: usize, end: usize) -> V8<S> {
    if at + 8 <= end {
        return V8::load(&x[at..at + 8]);
    }
    let mut v = [0.0; 8];
    v[..end - at].copy_from_slice(&x[at..end]);
    V8::from_array(v)
}

impl MatMulOf<'_> {
    /// The entries (i, j0) .. (i, j0 + 7) of A B, zero past the last column, on `QDotAcc`
    #[inline(always)]
    fn sums<S: Simd>(&self, i: usize, j0: usize) -> [[f64; 8]; 4] {
        let (m, k, a, b) = (self.m, self.k, self.a, self.b);
        let mut acc = QDotAcc::<S>::zero();
        for l in 0..m {
            let at = i * m + l;
            let x = QV {
                c: [
                    V8::splat(a[0][at]),
                    V8::splat(a[1][at]),
                    V8::splat(a[2][at]),
                    V8::splat(a[3][at]),
                ],
            };
            let (s, e) = (l * k + j0, (l + 1) * k);
            let y = QV {
                c: [load(b[0], s, e), load(b[1], s, e), load(b[2], s, e), load(b[3], s, e)],
            };
            acc.add_prod_mut(&x, &y);
        }
        let c = acc.finish().c;
        [c[0].to_array(), c[1].to_array(), c[2].to_array(), c[3].to_array()]
    }

    /// A B by Ozaki scheme II into out. B's columns go in panels, each against every 8-row block of A, whose residues
    /// are formed once for each panel; the inner dimension is padded with zeros to a multiple of 8, and the rows past
    /// n with zero rows. The flagged entries take `sums`.
    #[inline(always)]
    fn ozaki<S: Simd>(&self, drop_last: bool, no_fallback: bool, out: &mut [Vec<f64>; 4]) {
        let (n, m, k, a, b) = (self.n, self.m, self.k, self.a, self.b);
        assert!(
            m <= <Qd as Params<4, 18, 10, 19, 5>>::KCRT,
            "qd_matmul: Ozaki takes m up to 512"
        );
        let mp = m.next_multiple_of(8);
        let qu = Qd::u_len(mp);
        let panel = panel(m).min(k);
        // 8-row block rb of A at column h, and rows 8 blk .. 8 blk + 7 of B's column j, zero past the last ones
        let block = |rb: usize, o: &mut [f64]| {
            let x = |h: usize| -> [V8<S>; 4] {
                let mut v = [[0.0; 8]; 4];
                if h < m {
                    for q in 0..4 {
                        for r in 0..8.min(n - 8 * rb) {
                            v[q][r] = a[q][(8 * rb + r) * m + h];
                        }
                    }
                }
                [
                    V8::from_array(v[0]),
                    V8::from_array(v[1]),
                    V8::from_array(v[2]),
                    V8::from_array(v[3]),
                ]
            };
            Qd::residues_l::<S>(mp, x, o);
        };
        let mut br = vec![0.0; panel * qu];
        let mut flagged = Vec::new();
        for j0 in (0..k).step_by(panel) {
            let w = panel.min(k - j0);
            for (t, c) in br[..w * qu].chunks_exact_mut(qu).enumerate() {
                let x = |blk: usize| -> [V8<S>; 4] {
                    let mut v = [[0.0; 8]; 4];
                    for q in 0..4 {
                        for r in 0..8.min(m - 8 * blk) {
                            v[q][r] = b[q][(8 * blk + r) * k + j0 + t];
                        }
                    }
                    [
                        V8::from_array(v[0]),
                        V8::from_array(v[1]),
                        V8::from_array(v[2]),
                        V8::from_array(v[3]),
                    ]
                };
                Qd::residues_u::<S>(mp, x, c);
            }
            let cols: Vec<&[f64]> = br[..w * qu].chunks_exact(qu).collect();
            let put = |t: usize, rb: usize, p: [V8<S>; 4], f: M8<S>| {
                let v = [p[0].to_array(), p[1].to_array(), p[2].to_array(), p[3].to_array()];
                let (bits, j) = (f.bits(), j0 + t);
                for r in 0..8.min(n - 8 * rb) {
                    let i = 8 * rb + r;
                    if bits >> r & 1 == 1 && !no_fallback {
                        flagged.push((i, j));
                        continue;
                    }
                    for q in 0..4 {
                        out[q][i * k + j] = v[q][r];
                    }
                }
            };
            Qd::all_products::<S>(mp, n.div_ceil(8), block, &cols, drop_last, put);
        }
        // the flagged entries of one row and 8 columns come from the same sums
        flagged.sort_unstable();
        let mut last = (usize::MAX, usize::MAX);
        let mut v = [[0.0; 8]; 4];
        for (i, j) in flagged {
            if last != (i, j / 8) {
                last = (i, j / 8);
                v = self.sums::<S>(i, j / 8 * 8);
            }
            for q in 0..4 {
                out[q][i * k + j] = v[q][j % 8];
            }
        }
    }
}

impl Kernel for MatMulOf<'_> {
    type Output = [Vec<f64>; 4];
    #[inline(always)]
    fn run<S: Simd>(self) -> [Vec<f64>; 4] {
        let (n, k) = (self.n, self.k);
        let mut out: [Vec<f64>; 4] = [vec![0.0; n * k], vec![0.0; n * k], vec![0.0; n * k], vec![0.0; n * k]];
        if let Way::Ozaki { drop_last, no_fallback } = self.way {
            self.ozaki::<S>(drop_last, no_fallback, &mut out);
            return out;
        }
        for i in 0..n {
            for j0 in (0..k).step_by(8) {
                let v = self.sums::<S>(i, j0);
                let w = 8.min(k - j0);
                for q in 0..4 {
                    out[q][i * k + j0..i * k + j0 + w].copy_from_slice(&v[q][..w]);
                }
            }
        }
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::dd::pow2i;
    use crate::exact::Dy;
    use crate::qd::QD;
    use crate::simd::for_each_available;

    type Mat = [Vec<f64>; 4];

    /// n random quad-doubles, the leading parts spanning 2^+-spread and the others full width
    fn rand_qd(seed: &mut u64, n: usize, spread: i32) -> Mat {
        let mut next = || {
            *seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            *seed >> 11
        };
        let mut out: Mat = std::array::from_fn(|_| vec![0.0; n]);
        for i in 0..n {
            let e = (next() % (2 * spread as u64 + 1)) as i32 - spread;
            let mut x = [0.0; 4];
            for (q, v) in x.iter_mut().enumerate() {
                let u = next() as f64 / (1u64 << 53) as f64 * 2.0 - 1.0;
                *v = u * pow2i(e - 54 * q as i32);
            }
            let x = QD::from_sum(x).x;
            for q in 0..4 {
                out[q][i] = x[q];
            }
        }
        out
    }

    fn parts(x: &Mat) -> Parts<'_> {
        [&x[0], &x[1], &x[2], &x[3]]
    }

    fn at(x: &Mat, i: usize) -> Dy {
        Dy::sum(&[x[0][i], x[1][i], x[2][i], x[3][i]])
    }

    fn bits(x: &Mat) -> Vec<u64> {
        x.iter().flatten().map(|v| v.to_bits()).collect()
    }

    /// A B in the given way on every backend, all with the same bits
    fn all(n: usize, m: usize, k: usize, a: &Mat, b: &Mat, way: Way) -> Mat {
        let mut runs = for_each_available(MatMulOf {
            n,
            m,
            k,
            a: parts(a),
            b: parts(b),
            way,
        });
        for (isa, r) in &runs {
            assert!(bits(r) == bits(&runs[0].1), "{isa} {way:?}");
        }
        runs.swap_remove(0).1
    }

    /// the entries of c that err by more than 2^-203 sum_l |a_il b_lj|, against exact arithmetic
    fn misses(n: usize, m: usize, k: usize, a: &Mat, b: &Mat, c: &Mat) -> usize {
        let mut miss = 0;
        for i in 0..n {
            for j in 0..k {
                let (mut sum, mut size) = (Dy::zero(), Dy::zero());
                for l in 0..m {
                    let p = at(a, i * m + l).mul(&at(b, l * k + j));
                    sum = sum.add(&p);
                    size = size.add(&p.abs());
                }
                let err = at(c, i * k + j).sub(&sum).abs();
                miss += (err.cmp_abs(&size.ldexp(-203)) == std::cmp::Ordering::Greater) as usize;
            }
        }
        miss
    }

    /// A (21 x 45) by B (45 x 19), entries spanning 2^+-20 and sizes off the multiples of 8: both ways err by at most
    /// 2^-203 sum_l |a_il b_lj| in every entry, the same bits on every backend. Controls: the CRT with its last
    /// residue zeroed misses that in most entries, and A without its last parts in all of them.
    #[test]
    fn products_are_within_the_bound() {
        let (n, m, k) = (21, 45, 19);
        let mut seed = 5;
        let (a, b) = (rand_qd(&mut seed, n * m, 20), rand_qd(&mut seed, m * k, 20));
        for way in [OZAKI, Way::Sums] {
            assert_eq!(misses(n, m, k, &a, &b, &all(n, m, k, &a, &b, way)), 0, "{way:?}");
            let mut cut = a.clone();
            cut[3].fill(0.0);
            let miss = misses(n, m, k, &a, &b, &all(n, m, k, &cut, &b, way));
            assert_eq!(miss, n * k, "control: {way:?}");
        }
        let broken = Way::Ozaki {
            drop_last: true,
            no_fallback: false,
        };
        let miss = misses(n, m, k, &a, &b, &all(n, m, k, &a, &b, broken));
        assert!(miss > n * k / 2, "control: {miss} of {} missed", n * k);
    }

    /// In every third row of A the entries past the middle are 2^-100 smaller, and in B the rows before it, so that
    /// those rows' entries are flagged and take the sums on `QDotAcc`: every entry is within the bound. Control: the
    /// flagged entries' own products miss it.
    #[test]
    fn flagged_entries_take_the_sums() {
        let (n, m, k) = (16, 40, 17);
        let mut seed = 3;
        let (mut a, mut b) = (rand_qd(&mut seed, n * m, 4), rand_qd(&mut seed, m * k, 4));
        for q in 0..4 {
            for i in (0..n).step_by(3) {
                a[q][i * m + m / 2..(i + 1) * m]
                    .iter_mut()
                    .for_each(|x| *x *= pow2i(-100));
            }
            b[q][..m / 2 * k].iter_mut().for_each(|x| *x *= pow2i(-100));
        }
        let (c, s) = (all(n, m, k, &a, &b, OZAKI), all(n, m, k, &a, &b, Way::Sums));
        assert_eq!(misses(n, m, k, &a, &b, &c), 0);
        for q in 0..4 {
            assert_eq!(c[q][..k], s[q][..k]);
        }
        let kept = Way::Ozaki {
            drop_last: false,
            no_fallback: true,
        };
        let miss = misses(n, m, k, &a, &b, &all(n, m, k, &a, &b, kept));
        assert!(miss > k, "control: {miss} missed");
    }

    /// A column in the second panel is that column's own product, and one bit of B flipped there changes that column of
    /// A B alone. With an inner dimension above 512, which takes the sums, products by unit vectors give A's columns.
    #[test]
    fn panels_and_long_sums() {
        let (n, m) = (17, 40);
        let (k, last) = (panel(m) + 20, panel(m) + 10);
        let mut seed = 8;
        let (a, b) = (rand_qd(&mut seed, n * m, 4), rand_qd(&mut seed, m * k, 4));
        let c = qd_matmul(n, m, k, parts(&a), parts(&b));
        let col: Mat = std::array::from_fn(|q| (0..m).map(|l| b[q][l * k + last]).collect());
        let one = all(n, m, 1, &a, &col, OZAKI);
        assert!((0..n).all(|i| (0..4).all(|q| one[q][i] == c[q][i * k + last])));
        let mut f = b.clone();
        f[0][5 * k + last] = f64::from_bits(f[0][5 * k + last].to_bits() ^ 1);
        let d = qd_matmul(n, m, k, parts(&a), parts(&f));
        let changed: Vec<usize> = (0..n * k).filter(|&i| (0..4).any(|q| c[q][i] != d[q][i])).collect();
        assert!(!changed.is_empty() && changed.iter().all(|i| i % k == last));

        let (n, m) = (16, 530);
        let a = rand_qd(&mut seed, n * m, 4);
        let mut e: Mat = std::array::from_fn(|_| vec![0.0; m * 16]);
        for j in 0..16 {
            e[0][(j * 35) * 16 + j] = 1.0;
        }
        let c = qd_matmul(n, m, 16, parts(&a), parts(&e));
        for i in 0..n {
            for j in 0..16 {
                assert!((0..4).all(|q| c[q][i * 16 + j] == a[q][i * m + j * 35]), "{i} {j}");
            }
        }
    }

    /// Empty dimensions give zeros or nothing
    #[test]
    fn empty_products() {
        let z: [&[f64]; 4] = [&[]; 4];
        assert_eq!(qd_matmul(3, 0, 2, z, z), std::array::from_fn(|_| vec![0.0; 6]));
        assert!(qd_matmul(0, 0, 2, z, z).iter().all(|p| p.is_empty()));
    }

    #[test]
    #[should_panic(expected = "qd_matmul: A must have n m entries and B m k in all four parts")]
    fn checks_the_lengths() {
        let z = [0.0; 6];
        qd_matmul(2, 3, 2, [&z, &z, &z, &z], [&z, &z, &z, &z[..5]]);
    }
}
