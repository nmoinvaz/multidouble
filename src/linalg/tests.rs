use super::ddlu::gram_on;
use super::f64lu::lu_rect_f64_on;
use super::staircase::f64dd;
use super::*;
use crate::simd::{self, Kernel};

/// deterministic pseudo-random normalized DD matrix, column-major, leading dimension ld_for(n), padding zero
pub fn mat_pub(n: usize, seed: u64) -> (usize, Vec<f64>, Vec<f64>) {
    mat(n, seed)
}

fn mat(n: usize, seed: u64) -> (usize, Vec<f64>, Vec<f64>) {
    let ld = ld_for(n);
    let mut s = seed;
    let mut rnd = || {
        s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        ((s >> 11) as f64) / ((1u64 << 53) as f64) - 0.5
    };
    let mut h = vec![0.0; ld * n];
    let mut l = vec![0.0; ld * n];
    for c in 0..n {
        for r in 0..n {
            let a = rnd() + if r == c { 0.3 } else { 0.0 };
            let b = a * 1e-17 * rnd();
            let (x, y) = two_sum(a, b);
            h[c * ld + r] = x;
            l[c * ld + r] = y;
        }
    }
    (ld, h, l)
}

/// block-sparse like the multiple-shooting Jacobian: blocks of size bs on the diagonal and the first block
/// superdiagonal, a dense last column and row
fn sparse(n: usize, bs: usize, seed: u64) -> (usize, Vec<f64>, Vec<f64>) {
    let (ld, mut h, mut l) = mat(n, seed);
    for c in 0..n {
        for r in 0..n {
            let (br, bc) = (r / bs, c / bs);
            if !(br == bc || bc == br + 1 || c == n - 1 || r == n - 1) {
                h[c * ld + r] = 0.0;
                l[c * ld + r] = 0.0;
            }
        }
    }
    (ld, h, l)
}

/// equal as numbers (signed zeros may differ); returns the number of entries whose bits differ
fn same(a: &[f64], b: &[f64], what: &str) -> usize {
    assert_eq!(a.len(), b.len());
    let mut d = 0;
    for (i, (x, y)) in a.iter().zip(b).enumerate() {
        assert!(x == y, "{what}: entry {i}: {x:e} vs {y:e}");
        d += (x.to_bits() != y.to_bits()) as usize;
    }
    d
}

#[test]
#[allow(clippy::type_complexity)]
fn blocked_lu_matches_getf2() {
    let cases: Vec<(usize, Vec<f64>, Vec<f64>, usize, &str)> =
        [(96, 1), (97, 2), (130, 3), (200, 4), (257, 5), (333, 6)]
            .iter()
            .map(|&(n, s)| {
                let (ld, h, l) = mat(n, s);
                (n, h, l, ld, "dense")
            })
            .chain([(161, 7, 20), (300, 8, 37), (453, 9, 56)].iter().map(|&(n, s, bs)| {
                let (ld, h, l) = sparse(n, bs, s);
                (n, h, l, ld, "sparse")
            }))
            .collect();
    for (n, h, l, ld, kind) in cases {
        let a = DDLu::factor_unblocked(n, ld, h.clone(), l.clone(), false).unwrap();
        for par in [false, true] {
            let b = DDLu::factor_blocked(n, ld, h.clone(), l.clone(), par).unwrap();
            assert_eq!(a.perm, b.perm, "perm n={n}");
            let d = same(&a.hi, &b.hi, "hi") + same(&a.lo, &b.lo, "lo");
            eprintln!("{kind} n={n} par={par}: equal; {d} zero entries differ in sign");
        }
    }
}

/// the f64 LU (factor_f64) of an f64 matrix: the dd solve with its factors agrees with the dd LU's solution to
/// f64 accuracy; a perturbed factorization (one pivot scaled by 1 + 1e-6) must fail the check
#[test]
fn f64_lu_solves() {
    let check = |n: usize, h: &Vec<f64>, ld: usize, mutate: bool| -> f64 {
        let mut lu = DDLu::factor_f64(n, ld, h.clone(), true).unwrap();
        if mutate {
            let i = ld * (n / 2) + n / 2;
            lu.hi[i] *= 1.0 + 1e-6;
        }
        let dd = DDLu::factor(n, ld, h.clone(), vec![0.0; h.len()], false).unwrap();
        let mut x: Vec<DD> = (0..n).map(|i| DD::from_f64(((i * 37) % 11) as f64 - 5.0)).collect();
        let mut y = x.clone();
        lu.solve(&mut x);
        dd.solve(&mut y);
        let xm = y.iter().map(|v| v.hi.abs()).fold(0.0, f64::max);
        x.iter().zip(&y).map(|(a, b)| (a.hi - b.hi).abs()).fold(0.0, f64::max) / xm
    };
    for (n, sp) in [(90, false), (157, false), (300, true), (453, true)] {
        let (ld, h, _) = if sp { sparse(n, 37, 11) } else { mat(n, 12) };
        let d = check(n, &h, ld, false);
        let dm = check(n, &h, ld, true);
        eprintln!("n {n} sparse {sp}: f64 LU vs dd LU solution {d:.1e}; with a perturbed pivot {dm:.1e}");
        assert!(d < 1e-10, "f64 LU solve differs by {d:e}");
        assert!(dm > 1e-8, "the perturbed factorization is not detected ({dm:e})");
    }
}

#[test]
fn solve_many_is_bitwise_solve() {
    for sp in [false, true] {
        let n = 157;
        let (ld, h, l) = if sp { sparse(n, 20, 9) } else { mat(n, 9) };
        let lu = DDLu::factor(n, ld, h, l, false).unwrap();
        let k = 13;
        let mut s = 7u64;
        let mut bh = vec![0.0; k * n];
        for v in bh.iter_mut() {
            s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            *v = ((s >> 11) as f64) / ((1u64 << 53) as f64) - 0.5;
        }
        bh[3 * n + 5] = 0.0; // a zero entry exercises the skipped update in solve
        let bl = vec![0.0; k * n];
        for transpose in [false, true] {
            for par in [false, true] {
                let (mut xh, mut xl) = (bh.clone(), bl.clone());
                lu.solve_many(&mut xh, &mut xl, k, transpose, par);
                for r in 0..k {
                    let mut b: Vec<DD> = (0..n)
                        .map(|i| DD {
                            hi: bh[r * n + i],
                            lo: bl[r * n + i],
                        })
                        .collect();
                    if transpose {
                        lu.solve_t(&mut b);
                    } else {
                        lu.solve(&mut b);
                    }
                    for i in 0..n {
                        assert_eq!(
                            b[i].hi.to_bits(),
                            xh[r * n + i].to_bits(),
                            "rhs {r} row {i} t={transpose}"
                        );
                        assert_eq!(
                            b[i].lo.to_bits(),
                            xl[r * n + i].to_bits(),
                            "rhs {r} row {i} t={transpose}"
                        );
                    }
                }
            }
        }
    }
}

/// lu_rect_f64 with every column pivoted (nr = ncol = np) is factor_f64: the same pivots, and the same factors
/// except possibly in the sign of zero entries (see lu_rect_f64)
#[test]
fn rect_lu_square_is_factor_f64() {
    for (n, sp) in [(37, false), (96, false), (157, true), (300, true)] {
        let (ld, h, _) = if sp { sparse(n, 20, 21) } else { mat(n, 22) };
        let f = DDLu::factor_f64(n, ld, h.clone(), false).unwrap();
        for par in [false, true] {
            let mut a = h.clone();
            let mut perm = vec![0usize; n];
            lu_rect_f64(n, n, n, ld, &mut a, &mut perm, par).unwrap();
            assert_eq!(perm, f.perm, "perm n={n}");
            let d = same(&f.hi, &a, "factors");
            eprintln!("n {n} sparse {sp} par {par}: equal to factor_f64; {d} zero entries differ in sign");
        }
    }
}

/// max |P A - L U| / max |A| over the nr x ncol matrix, with L U for the rectangular factorization: L = (unit L11;
/// L21) on the first np columns, U = (U11 U12) on the first np rows, and the Schur complement S added in rows
/// np..nr of the columns np.. (the products in double-double, so the check measures the factorization's error only)
#[allow(clippy::too_many_arguments)]
fn rect_residual(nr: usize, ncol: usize, np: usize, ld: usize, a0: &[f64], f: &[f64], perm: &[usize]) -> f64 {
    let mut pa = a0.to_vec();
    for k in 0..np {
        if perm[k] != k {
            for j in 0..ncol {
                pa.swap(j * ld + k, j * ld + perm[k]);
            }
        }
    }
    let (mut err, mut amax) = (0.0f64, 0.0f64);
    for j in 0..ncol {
        for i in 0..nr {
            let mut s = DD::ZERO;
            for k in 0..np.min(i + 1).min(if j < np { j + 1 } else { np }) {
                let l = if k == i { 1.0 } else { f[k * ld + i] };
                s = dd_axpy(s, DD::from_f64(l), DD::from_f64(f[j * ld + k]));
            }
            if i >= np && j >= np {
                s = s + DD::from_f64(f[j * ld + i]);
            }
            err = err.max((s - DD::from_f64(pa[j * ld + i])).to_f64().abs());
            amax = amax.max(pa[j * ld + i].abs());
        }
    }
    err / amax
}

/// lu_rect_f64 on rectangular matrices (np below, at and off multiples of 8 and of the panel width; tall without
/// trailing columns; dense and block sparse): P A = L U + S to f64 rounding. Control: one multiplier off by a
/// relative 1e-6 must fail the check.
#[test]
fn rect_lu_factors() {
    for (nr, ncol, np, bs) in [
        (40, 60, 24, 0),
        (100, 130, 37, 0),
        (77, 77, 50, 0),
        (64, 64, 64, 0),
        (90, 40, 40, 0),
        (161, 200, 70, 20),
        (200, 233, 96, 30),
    ] {
        let ld = ld_for(nr);
        let n = nr.max(ncol);
        let (sld, h, _) = if bs > 0 { sparse(n, bs, 31) } else { mat(n, 32) };
        let mut a0 = vec![0.0; ld * ncol];
        for j in 0..ncol {
            for i in 0..nr {
                a0[j * ld + i] = h[j * sld + i];
            }
        }
        for par in [false, true] {
            let mut f = a0.clone();
            let mut perm = vec![0usize; np];
            lu_rect_f64(nr, ncol, np, ld, &mut f, &mut perm, par).unwrap();
            let e = rect_residual(nr, ncol, np, ld, &a0, &f, &perm);
            let mut g = f.clone();
            // the largest multiplier (below the diagonal of the pivoted columns; sparse ones are mostly zero)
            let m = (0..np)
                .flat_map(|c| (c + 1..nr).map(move |i| c * ld + i))
                .max_by(|&x, &y| f[x].abs().total_cmp(&f[y].abs()))
                .unwrap();
            g[m] *= 1.0 + 1e-6;
            let em = rect_residual(nr, ncol, np, ld, &a0, &g, &perm);
            eprintln!(
                "nr {nr} ncol {ncol} np {np} sparse {} par {par}: residual {e:.1e}; control {em:.1e}",
                bs > 0
            );
            assert!(e < 1e-13, "P A - L U - S = {e:e}");
            assert!(em > 1e-12, "the perturbed multiplier is not detected ({em:e})");
        }
    }
}

/// everything `linalg` dispatches, on one backend, its results flattened
#[derive(Clone)]
struct OnBackend {
    n: usize,
    ld: usize,
    h: Vec<f64>,
    l: Vec<f64>,
}

impl Kernel for OnBackend {
    type Output = Vec<f64>;
    #[inline(always)]
    fn run<S: Simd>(self) -> Vec<f64> {
        let (n, ld, k) = (self.n, self.ld, 11);
        let u = DDLu::factor_unblocked_on::<S>(n, ld, self.h.clone(), self.l.clone(), true, DdLuControl::None).unwrap();
        let b = DDLu::factor_blocked_on::<S>(n, ld, self.h.clone(), self.l.clone(), true, DdLuControl::None).unwrap();
        let f = DDLu::factor_f64_on::<S>(n, ld, self.h.clone(), true).unwrap();
        let (mut xh, mut xl) = (self.h[..k * n].to_vec(), self.l[..k * n].to_vec());
        b.solve_many_on::<S>(&mut xh, &mut xl, k, false, true);
        let (gh, gl, g) = gram_on::<S>(n, ld, &self.h, &self.l, &self.h[..ld], &self.l[..ld]);
        let g: Vec<f64> = g.iter().flat_map(|d| [d.hi, d.lo]).collect();
        // rectangular: the first 70 columns pivoted (not a multiple of 8), the rest updated
        let (mut r, mut perm) = (self.h.clone(), vec![0usize; 70]);
        lu_rect_f64_on::<S>(n, n, 70, ld, &mut r, &mut perm, true).unwrap();
        let perm: Vec<f64> = perm.iter().map(|&p| p as f64).collect();
        // the single right-hand-side solves, with zeros and negative zeros in b
        let rhs = |n: usize| -> Vec<DD> {
            (0..n)
                .map(|i| match i % 5 {
                    0 => DD::ZERO,
                    3 => DD { hi: -0.0, lo: 0.0 },
                    _ => DD {
                        hi: self.h[i * 3 % self.h.len()],
                        lo: self.l[i * 7 % self.l.len()],
                    },
                })
                .collect()
        };
        let parts = |x: &[DD]| -> Vec<f64> { x.iter().flat_map(|d| [d.hi, d.lo]).collect() };
        let mut x1 = rhs(n);
        u.solve_on::<S>(&mut x1);
        let mut x2 = rhs(n);
        f.solve_on::<S>(&mut x2);
        let mut x3: Vec<f64> = rhs(n).iter().map(|d| d.hi).collect();
        f.solve_hi_on::<S>(&mut x3);
        // the staircase solves, single and 8 lanes at a time
        let st = stair(4, 3);
        let sn = st.n;
        let mut y1 = rhs(sn);
        st.solve_on::<S>(&mut y1);
        let kk = 11;
        let bb: Vec<DD> = (0..kk).flat_map(|_| rhs(sn)).collect();
        let mut ys = Vec::new();
        for t in [false, true] {
            let mut bh: Vec<f64> = bb.iter().map(|d| d.hi).collect();
            let mut bl: Vec<f64> = bb.iter().map(|d| d.lo).collect();
            st.solve_many_on::<S>(&mut bh, &mut bl, kk, t, true);
            ys.push(bh);
            ys.push(bl);
        }
        [
            u.hi,
            u.lo,
            b.hi,
            b.lo,
            f.hi,
            xh,
            xl,
            gh,
            gl,
            g,
            r,
            perm,
            parts(&x1),
            parts(&x2),
            x3,
            parts(&y1),
            ys.concat(),
        ]
        .concat()
    }
}

/// QDLu on one backend, in getf2's order or the blocked one: the factors (with the parallel trailing update) and
/// pivots, and the solutions of A x = b and A^T x = b
#[derive(Clone)]
struct QdOnBackend {
    n: usize,
    ld: usize,
    c: [Vec<f64>; 4],
    b: Vec<QD>,
    blocked: bool,
}

impl Kernel for QdOnBackend {
    type Output = Vec<f64>;
    #[inline(always)]
    fn run<S: Simd>(self) -> Vec<f64> {
        let lu = if self.blocked {
            QDLu::factor_blocked_on::<S>(self.n, self.ld, self.c, true, QdLuControl::None)
        } else {
            QDLu::factor_on::<S>(self.n, self.ld, self.c, true, QdLuControl::None)
        }
        .unwrap();
        let (mut x, mut y) = (self.b.clone(), self.b);
        lu.solve_on::<S>(&mut x);
        lu.solve_t(&mut y);
        let parts = |v: &[QD]| -> Vec<f64> { v.iter().flat_map(|q| q.x).collect() };
        let perm: Vec<f64> = lu.perm.iter().map(|&p| p as f64).collect();
        [lu.c.concat(), perm, parts(&x), parts(&y)].concat()
    }
}

/// a staircase LU with column groups a, b (k of them), a (b = 2 a), each row block filled with deterministic
/// pseudo-random entries
fn stair(a: usize, k: usize) -> StaircaseLu {
    let b = 2 * a;
    let n = 2 * a + k * b + 1;
    let mut groups = vec![ColumnGroup {
        param: false,
        zoff: 0,
        zlen: a,
    }];
    for t in 1..=k + 1 {
        groups.push(ColumnGroup {
            param: true,
            zoff: a + (t - 1) * b,
            zlen: if t == k + 1 { a } else { b },
        });
    }
    let rblocks: Vec<(usize, usize)> = (0..=k).map(|blk| (blk * b, b)).collect();
    let gs = groups.clone();
    let fill = |s: usize, w: &mut [f64], wld: usize, r0: usize| -> Result<(), String> {
        let ncol = gs[s].len() + gs[s + 1].len();
        let x = |i: usize, c: usize| (((s * 131 + i * 31 + c * 17) % 97) as f64 - 48.0) / 48.0;
        for c in 0..ncol {
            for i in 0..b {
                w[c * wld + r0 + i] = x(i, c);
            }
            if s == 0 && c < gs[0].len() {
                w[c * wld + r0 - 1] = x(99, c) + 0.7;
            }
        }
        Ok(())
    };
    StaircaseLu::factor(n, groups, &rblocks, n - 1, n - 1, fill, false).unwrap()
}

// The scalar loops the lane code replaced, as references: each lane version must give their bits.

fn pivot_ref(col: &[f64], k: usize, n: usize) -> (usize, f64) {
    let (mut p, mut best) = (k, col[k].abs());
    for i in k + 1..n {
        let v = col[i].abs();
        if v > best {
            best = v;
            p = i;
        }
    }
    (p, best)
}

fn solve_ref(lu: &DDLu, b: &mut [DD]) {
    let n = lu.n;
    for k in 0..n {
        let p = lu.perm[k];
        if p != k {
            b.swap(k, p);
        }
    }
    for k in 0..n {
        let nt = -b[k];
        if nt.hi == 0.0 {
            continue;
        }
        for i in k + 1..n {
            b[i] = dd_axpy(b[i], lu.at(i, k), nt);
        }
    }
    for k in (0..n).rev() {
        b[k] = b[k] / lu.at(k, k);
        let nt = -b[k];
        for i in 0..k {
            b[i] = dd_axpy(b[i], lu.at(i, k), nt);
        }
    }
}

fn refine_ref(lu: &DDLu, b: &[QD], steps: usize, mut resid: impl FnMut(&[QD], &mut [QD])) -> Vec<QD> {
    let mut d: Vec<DD> = b.iter().map(|v| v.to_dd()).collect();
    solve_ref(lu, &mut d);
    let mut x: Vec<QD> = d.iter().map(|&v| QD::from_dd(v)).collect();
    let mut r = vec![QD::ZERO; lu.n];
    for _ in 0..steps {
        resid(&x, &mut r);
        for (di, ri) in d.iter_mut().zip(&r) {
            *di = ri.to_dd();
        }
        solve_ref(lu, &mut d);
        for (xi, di) in x.iter_mut().zip(&d) {
            *xi = *xi + QD::from_dd(*di);
        }
    }
    x
}

fn solve_hi_ref(lu: &DDLu, b: &mut [f64]) {
    let (n, ld) = (lu.n, lu.ld);
    for k in 0..n {
        let p = lu.perm[k];
        if p != k {
            b.swap(k, p);
        }
    }
    for k in 0..n {
        let nt = -b[k];
        if nt == 0.0 {
            continue;
        }
        for i in k + 1..n {
            b[i] = lu.hi[k * ld + i].mul_add(nt, b[i]);
        }
    }
    for k in (0..n).rev() {
        b[k] /= lu.hi[k * ld + k];
        let nt = -b[k];
        for i in 0..k {
            b[i] = lu.hi[k * ld + i].mul_add(nt, b[i]);
        }
    }
}

fn stair_solve_ref(lu: &StaircaseLu, b: &mut [DD]) {
    let ns = lu.steps.len();
    let mut carry: Vec<DD> = Vec::new();
    let mut ys: Vec<Vec<DD>> = Vec::new();
    for (s, st) in lu.steps.iter().enumerate() {
        let mut v = carry;
        if s + 1 < ns {
            if s == 0 {
                v.extend(lu.irows0.iter().map(|&i| b[i]));
            } else {
                v.resize(v.len() + lu.irows0.len(), DD::ZERO);
            }
            v.extend_from_slice(&b[st.roff..st.roff + st.rlen]);
        }
        for k in 0..st.np {
            let p = st.perm[k];
            if p != k {
                v.swap(k, p);
            }
        }
        for k in 0..st.np {
            let nt = -v[k];
            if nt.hi == 0.0 {
                continue;
            }
            for i in k + 1..st.nr {
                v[i] = dd_axpy(v[i], f64dd(StaircaseLu::lu(st, i, k)), nt);
            }
        }
        carry = v.split_off(st.np);
        ys.push(v);
    }
    let mut xr: Vec<DD> = Vec::new();
    let mut xs: Vec<Vec<DD>> = vec![Vec::new(); ns];
    for s in (0..ns).rev() {
        let st = &lu.steps[s];
        let mut y = std::mem::take(&mut ys[s]);
        for j in (0..st.nrc).rev() {
            let nt = -xr[j];
            if nt.hi == 0.0 {
                continue;
            }
            for i in 0..st.np {
                y[i] = dd_axpy(y[i], f64dd(st.u12[j * st.ldu + i]), nt);
            }
        }
        for k in (0..st.np).rev() {
            y[k] = y[k] / f64dd(StaircaseLu::lu(st, k, k));
            let nt = -y[k];
            for i in 0..k {
                y[i] = dd_axpy(y[i], f64dd(StaircaseLu::lu(st, i, k)), nt);
            }
        }
        xr = y.clone();
        xs[s] = y;
    }
    for (s, g) in lu.groups.iter().enumerate() {
        let o = g.len_for(lu.iparams.len()) - g.zlen;
        b[g.zoff..g.zoff + g.zlen].copy_from_slice(&xs[s][o..o + g.zlen]);
        if s == lu.gparam {
            for (j, &i) in lu.iparams.iter().enumerate() {
                b[i] = xs[s][j];
            }
        }
    }
}

#[derive(Clone)]
struct LanesMatchScalar;

impl Kernel for LanesMatchScalar {
    type Output = ();
    #[inline(always)]
    fn run<S: Simd>(self) {
        let mut r = 0x9e37_79b9_7f4a_7c15u64;
        let mut next = move || {
            r ^= r << 13;
            r ^= r >> 7;
            r ^= r << 17;
            r
        };
        // pivot search: random magnitudes with ties, signed zeros, infinities and NaNs, every k and n
        let pick = |x: u64| match x % 9 {
            0 => 0.0,
            1 => -0.0,
            2 => 1.0,
            3 => -1.0,
            4 => f64::NAN,
            5 => f64::INFINITY,
            _ => ((x >> 8) % 1000) as f64 / 100.0 - 5.0,
        };
        let mut ties = 0;
        for _ in 0..3000 {
            let n = 1 + (next() % 40) as usize;
            let k = (next() % n as u64) as usize;
            let col: Vec<f64> = (0..ld_for(n)).map(|_| pick(next())).collect();
            let (p, b) = pivot_search::<S>(&col, k, n);
            let (q, c) = pivot_ref(&col, k, n);
            assert!(
                p == q && b.to_bits() == c.to_bits(),
                "{}: pivot {p} {b} vs {q} {c}",
                S::NAME
            );
            // the last row with the largest value, which the lanes must not pick
            ties += (k..n).rev().find(|&i| col[i].abs() == c).is_some_and(|i| i != q) as usize;
        }
        assert!(
            ties > 100,
            "control: too few ties ({ties}) to tell the first maximum from the last"
        );
        // axpy_rows and fma_rows against the scalar loops, every range in 0..40
        for _ in 0..2000 {
            let len = 40;
            let (lo, hi) = {
                let a = (next() % 41) as usize;
                let b = (next() % 41) as usize;
                (a.min(b), a.max(b))
            };
            // finite values, with negative zeros
            let v = |x: u64| {
                let y = if x.is_multiple_of(7) { -0.0 } else { pick(x) };
                if y.is_finite() {
                    y
                } else {
                    2.5
                }
            };
            let bh: Vec<f64> = (0..len).map(|_| v(next())).collect();
            let bl: Vec<f64> = bh.iter().map(|x| x * 1e-17).collect();
            let lh: Vec<f64> = (0..len).map(|_| v(next())).collect();
            let ll: Vec<f64> = lh.iter().map(|x| x * -1e-17).collect();
            let nt = DD::new(v(next()), 0.0);
            let (mut gh, mut gl) = (bh.clone(), bl.clone());
            axpy_rows::<S>(&mut gh, &mut gl, &lh, Some(&ll), lo, hi, nt);
            let mut g1 = bh.clone();
            fma_rows::<S>(&mut g1, &lh, lo, hi, nt.hi);
            for i in 0..len {
                let (w, w1) = if i >= lo && i < hi {
                    (
                        dd_axpy(DD { hi: bh[i], lo: bl[i] }, DD { hi: lh[i], lo: ll[i] }, nt),
                        lh[i].mul_add(nt.hi, bh[i]),
                    )
                } else {
                    (DD { hi: bh[i], lo: bl[i] }, bh[i])
                };
                assert!(
                    gh[i].to_bits() == w.hi.to_bits() && gl[i].to_bits() == w.lo.to_bits(),
                    "{}: axpy_rows {lo}..{hi} row {i}",
                    S::NAME
                );
                assert_eq!(
                    g1[i].to_bits(),
                    w1.to_bits(),
                    "{}: fma_rows {lo}..{hi} row {i}",
                    S::NAME
                );
            }
        }
        // the solves
        for (n, seed) in [(1usize, 1u64), (7, 2), (8, 3), (9, 4), (33, 5), (100, 6)] {
            let (ld, mut h, mut l) = mat(n, seed);
            for i in (0..ld * n).step_by(5) {
                (h[i], l[i]) = if i % 2 == 0 { (0.0, 0.0) } else { (-0.0, 0.0) };
            }
            for j in 0..n {
                h[j * ld + j] += 4.0;
            }
            let lu = DDLu::factor_unblocked_on::<S>(n, ld, h, l, false, DdLuControl::None).unwrap();
            let b: Vec<DD> = (0..n)
                .map(|i| match i % 4 {
                    0 => DD::ZERO,
                    1 => DD { hi: -0.0, lo: 0.0 },
                    _ => DD::new(lu.hi[i] + 0.5, 1e-18),
                })
                .collect();
            let (mut x, mut y) = (b.clone(), b.clone());
            lu.solve_on::<S>(&mut x);
            solve_ref(&lu, &mut y);
            for i in 0..n {
                assert!(
                    x[i].hi.to_bits() == y[i].hi.to_bits() && x[i].lo.to_bits() == y[i].lo.to_bits(),
                    "{}: solve n {n} row {i}",
                    S::NAME
                );
            }
            // the refinement to quad-double, with a residual that is not the true one (any function will do)
            let bq: Vec<QD> = b.iter().map(|&v| QD::from_dd(v).add_f(1e-20)).collect();
            let resid = |x: &[QD], r: &mut [QD]| {
                for i in 0..x.len() {
                    r[i] = bq[i] - x[i].mul_f(0.75);
                }
            };
            let x = lu.solve_refine_qd_on::<S>(&bq, 3, resid);
            let y = refine_ref(&lu, &bq, 3, resid);
            for i in 0..n {
                assert!(
                    x[i].x
                        .iter()
                        .zip(y[i].x.iter())
                        .all(|(p, q)| p.to_bits() == q.to_bits()),
                    "{}: solve_refine_qd n {n} row {i}",
                    S::NAME
                );
            }
            let mut x: Vec<f64> = b.iter().map(|d| d.hi).collect();
            let mut y = x.clone();
            lu.solve_hi_on::<S>(&mut x);
            solve_hi_ref(&lu, &mut y);
            assert_eq!(bits_differ(&x, &y), 0, "{}: solve_hi n {n}", S::NAME);
        }
        for (a, k) in [(2usize, 1usize), (4, 3), (5, 6)] {
            let st = stair(a, k);
            let n = st.n;
            let b: Vec<DD> = (0..n)
                .map(|i| match i % 4 {
                    0 => DD::ZERO,
                    1 => DD { hi: -0.0, lo: 0.0 },
                    _ => DD::new((i % 13) as f64 - 6.0, 1e-18),
                })
                .collect();
            let (mut x, mut y) = (b.clone(), b.clone());
            st.solve_on::<S>(&mut x);
            stair_solve_ref(&st, &mut y);
            for i in 0..n {
                assert!(
                    x[i].hi.to_bits() == y[i].hi.to_bits() && x[i].lo.to_bits() == y[i].lo.to_bits(),
                    "{}: staircase solve a {a} k {k} row {i}",
                    S::NAME
                );
            }
        }
    }
}

/// The lane code (pivot search, row updates, the single solves, the quad-double refinement) gives the scalar loops'
/// bits on every backend.
/// Control: the pivot inputs have ties, so a search that took the last maximum would fail.
#[test]
fn lane_code_matches_the_scalar_loops() {
    simd::for_each_available(LanesMatchScalar);
}

/// Control for the solve references: a solve whose update rounds the product to f64 first differs from them.
#[test]
fn control_rounded_update_differs() {
    let (n, seed) = (20, 9);
    let (ld, h, l) = mat(n, seed);
    let lu = DDLu::factor(n, ld, h, l, false).unwrap();
    let b: Vec<DD> = (0..n).map(|i| DD::new(i as f64 - 9.5, 1e-18)).collect();
    let mut y = b.clone();
    solve_ref(&lu, &mut y);
    let mut z = b.clone();
    for k in 0..n {
        let p = lu.perm[k];
        if p != k {
            z.swap(k, p);
        }
    }
    for k in 0..n {
        let nt = -z[k];
        for i in k + 1..n {
            z[i] = z[i] + DD::from_f64(lu.at(i, k).hi * nt.hi);
        }
    }
    for k in (0..n).rev() {
        z[k] = z[k] / lu.at(k, k);
        let nt = -z[k];
        for i in 0..k {
            z[i] = z[i] + DD::from_f64(lu.at(i, k).hi * nt.hi);
        }
    }
    assert!((0..n).any(|i| z[i].hi.to_bits() != y[i].hi.to_bits() || z[i].lo.to_bits() != y[i].lo.to_bits()));
}

fn bits_differ(a: &[f64], b: &[f64]) -> usize {
    assert_eq!(a.len(), b.len());
    a.iter().zip(b).filter(|(x, y)| x.to_bits() != y.to_bits()).count()
}

/// Scalar lane sums check both halves of the Gram matrix, including the last partial block.
#[test]
fn gram_matches_scalar_lanes() {
    check_gram_lanes(35, mat(35, 341));
    let (ld, mut h, mut l) = sparse(129, 8, 341);
    h[72 * ld + 1] = -0.0;
    l[72 * ld + 1] = 1e-17;
    check_gram_lanes(129, (ld, h, l));
}

fn check_gram_lanes(n: usize, (ld, h, l): (usize, Vec<f64>, Vec<f64>)) {
    use crate::dd::DdAcc;

    let at = |c: usize, i: usize| DD {
        hi: h[c * ld + i],
        lo: l[c * ld + i],
    };
    let (gh, mut gl, _) = gram(n, ld, &h, &l, &h[..n], &l[..n]);
    let (mut wh, mut wl) = (vec![0.0; ld * n], vec![0.0; ld * n]);
    for c in 0..n {
        for r in 0..=c {
            let mut lanes = [DdAcc::zero(); 8];
            for i in 0..ld {
                lanes[i % 8] = lanes[i % 8].add_prod(at(r, i), at(c, i));
            }
            let s = lanes.into_iter().fold(DD::ZERO, |s, lane| s + lane.finish());
            for k in [c * ld + r, r * ld + c] {
                wh[k] = s.hi;
                wl[k] = s.lo;
            }
        }
    }
    assert_eq!(bits_differ(&gh, &wh) + bits_differ(&gl, &wl), 0);
    // Drop a mirrored low part in the last block.
    gl[(n - 2) * ld + n - 1] = 0.0;
    assert_eq!(bits_differ(&gl, &wl), 1);
}

#[test]
fn gram_keeps_zero_times_infinity() {
    let n = 32;
    let mut h = vec![0.0; n * n];
    let l = vec![0.0; n * n];
    h[0] = f64::INFINITY;
    let (gh, _, _) = gram(n, n, &h, &l, &l, &l);
    assert!(gh[n].is_nan());
    assert!(gh[1].is_nan());
    assert_eq!(gh[n + 1], 0.0);
}

/// The factors, the solutions (dense and staircase, one and many right-hand sides) and the Gram matrix are bitwise
/// the same on every backend this CPU runs.
#[test]
fn every_backend_gives_the_same_bits() {
    let n = 157;
    let (ld, h, l) = sparse(n, 20, 5);
    let ran = simd::for_each_available(OnBackend { n, ld, h, l });
    let (first, want) = (ran[0].0, &ran[0].1);
    for (name, got) in &ran[1..] {
        assert_eq!(bits_differ(want, got), 0, "{name} against {first}");
    }
    // control: one flipped low bit is caught by the same comparison
    let mut wrong = want.clone();
    let m = want.len() / 2;
    wrong[m] = f64::from_bits(wrong[m].to_bits() ^ 1);
    assert_eq!(bits_differ(want, &wrong), 1);
    println!(
        "linalg bitwise the same on {:?}",
        ran.iter().map(|r| r.0).collect::<Vec<_>>()
    );
}

/// QdOnBackend's results on every backend this CPU runs, compared bit for bit with the first's, for the matrix of
/// parts h and l with two more parts and a b with zeros and negative zeros; the backends' names. Control: one
/// flipped low bit is caught by the same comparison.
fn qd_every_backend(n: usize, ld: usize, h: &[f64], l: &[f64], blocked: bool) -> Vec<&'static str> {
    let mut c: [Vec<f64>; 4] = std::array::from_fn(|_| vec![0.0; ld * n]);
    for k in 0..ld * n {
        let v = QD::new([h[k], l[k], l[k] * 3.1e-17, h[k] * 7.3e-49]);
        for (q, part) in c.iter_mut().enumerate() {
            part[k] = v.x[q];
        }
    }
    let b: Vec<QD> = (0..n)
        .map(|i| match i % 5 {
            0 => QD::ZERO,
            3 => QD::from_f64(-0.0),
            _ => QD::new([h[i * 3], l[i * 7], h[i] * 2.9e-42, 0.0]),
        })
        .collect();
    let ran = simd::for_each_available(QdOnBackend { n, ld, c, b, blocked });
    let (first, want) = (ran[0].0, &ran[0].1);
    for (name, got) in &ran[1..] {
        assert_eq!(bits_differ(want, got), 0, "{name} against {first}, n {n}");
    }
    let mut wrong = want.clone();
    let m = want.len() / 2;
    wrong[m] = f64::from_bits(wrong[m].to_bits() ^ 1);
    assert_eq!(bits_differ(want, &wrong), 1);
    ran.iter().map(|r| r.0).collect()
}

/// The quad-double LU's factors (with the parallel trailing update), pivots and solutions of A x = b and A^T x = b
/// are bitwise the same on every backend this CPU runs, on the block-sparse matrix (skipped zero updates).
#[test]
fn qd_lu_every_backend_gives_the_same_bits() {
    let n = 157;
    let (ld, h, l) = sparse(n, 20, 5);
    let ran = qd_every_backend(n, ld, &h, &l, false);
    println!("QDLu bitwise the same on {ran:?}");
}

/// The same in the blocked order, whose trailing products are Ozaki scheme II's: on the block-sparse matrix, whose
/// column chunks have from one to eight nonzero columns of U12, and on a dense one; on NEON with SME also on a
/// block-sparse matrix of order `SME_MIN_N` or more, whose trailing sums are SME's outer products.
#[test]
fn qd_lu_blocked_every_backend_gives_the_same_bits() {
    let n = 157;
    let (ld, h, l) = sparse(n, 20, 5);
    qd_every_backend(n, ld, &h, &l, true);
    if crate::sme::available() {
        let n = SME_MIN_N + 9;
        let (ld, h, l) = sparse(n, 20, 5);
        qd_every_backend(n, ld, &h, &l, true);
    }
    let n = 130;
    let (ld, h, l) = mat(n, 9);
    let ran = qd_every_backend(n, ld, &h, &l, true);
    println!("QDLu blocked bitwise the same on {ran:?}");
}
