//! Staircase (almost block diagonal) systems with global parameters.
//!
//! The Newton system of multiple shooting (or collocation) for a boundary-value problem with one unknown parameter,
//! factored without forming the dense matrix. The unknowns z (n of them) are column groups g_0..g_S, contiguous ranges
//! of z, and one parameter z[iparam]; the rows are row blocks r_0..r_{S-1}, contiguous ranges of rows, and one more row
//! row0. P parameters (`factor_params`) work the same way with P of everything: P row0s, P copies in each group and P
//! link rows per step; P = 1 is the one-parameter system, bit for bit. Row block s depends on g_s, g_{s+1} and the parameter; row0 on g_0 only (a normalization or phase condition).
//! The parameter enters every row block, so the factorization works on an augmented system with one copy p_s of it in
//! each group from g_1 on (ColumnGroup::param) and link rows p_{s-1} - p_s = 0. Row block s then touches g_s and g_{s+1}
//! only, and Gaussian elimination with partial pivoting runs in steps: step s factors the columns of g_s, its pivot
//! candidates being the rows left over from step s - 1 (zero outside g_s), the extra row (row0 at s = 0, the link row
//! after) and row block s, and passes the rows it does not pivot on, now holding the Schur complement on g_{s+1}, to
//! step s + 1; the last step is a square LU on g_S. This is partial pivoting on the augmented matrix in this row and
//! column order (rows below a step never hold the step's columns), so it has that algorithm's stability, and the fill
//! stays inside the steps (the almost-block-diagonal solvers of de Boor and Weiss, ACM TOMS 6 (1980) 80,
//! doi:10.1145/355873.355880, and Diaz, Fairweather and Keast, ACM TOMS 9 (1983) 358, doi:10.1145/356044.356053, factor
//! the same structure with alternate row and column pivoting). Stored per step: L and U11 (rows x pivot columns) and U12
//! (pivot rows x next group), f64; each step is `lu_rect_f64` (with `factor_params_dd`, double-double factors by
//! `lu_rect_dd`, which `solve` takes).
//!
//! The solves are in double-double with the f64 factors, as DDLu's solves with an f64 factorization. With E the copy of
//! the parameter into every p_s and S the selection of the non-link rows, J = S J_aug E, so J^-1 = P J_aug^-1 S^T and
//! J^-T = S J_aug^-T P^T for any P with P E = I; P reads the parameter from its first copy.

use super::{axpy8, axpy_rows, dd_axpy, ld_for, lu_rect_dd, lu_rect_f64, sel_dv};
use crate::dd::DD;
use crate::dv::DV;
use crate::simd::{self, Kernel, Simd};
use crate::v8::V8;
use rayon::prelude::*;
/// A column group of a `StaircaseLu`'s augmented system: a copy of each parameter first if `param` (in the order of
/// the parameters' indices), then the unknowns z[zoff..zoff + zlen].
#[derive(Clone, Copy, Debug)]
pub struct ColumnGroup {
    pub param: bool,
    pub zoff: usize,
    pub zlen: usize,
}

impl ColumnGroup {
    /// the group's columns with one parameter
    pub fn len(&self) -> usize {
        self.len_for(1)
    }
    /// the group's columns with np parameters
    pub fn len_for(&self, np: usize) -> usize {
        self.zlen + if self.param { np } else { 0 }
    }
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
}

/// One elimination step: rows 0..nc carried from the previous step, rows nc..nc + P the extra rows (the row0s or the
/// link rows; none in the last step), rows nc + P..nr the residual rows roff..roff + rlen; np pivot columns (this step's group), nrc right columns (the next).
pub(super) struct Step {
    nc: usize,
    pub(super) nr: usize,
    pub(super) np: usize,
    pub(super) nrc: usize,
    ld: usize,
    /// ld x np, column-major: U11 on and above the diagonal, the multipliers of L below (rows up to nr)
    l: Vec<f64>,
    /// np x nrc, column-major with leading dimension ldu = ld_for(np) (zero below row np): U12
    pub(super) u12: Vec<f64>,
    pub(super) ldu: usize,
    /// the low parts of l and u12 of a double-double factorization (`factor_params_dd`); empty for f64 factors
    pub(super) ll: Vec<f64>,
    pub(super) u12l: Vec<f64>,
    pub(super) perm: Vec<usize>,
    pub(super) roff: usize,
    pub(super) rlen: usize,
}

/// The factors of a staircase system (see `StaircaseLu::factor`).
pub struct StaircaseLu {
    /// size of the original system (z)
    pub n: usize,
    pub(super) groups: Vec<ColumnGroup>,
    pub(super) steps: Vec<Step>,
    /// index of the group whose parameter copies are read as the parameters, and the parameters' indices in z
    pub(super) gparam: usize,
    pub(super) iparams: Vec<usize>,
    /// the row0s' indices in the original rows
    pub(super) irows0: Vec<usize>,
    /// seconds spent in fill (building the blocks) and in the factorization
    pub t_fill: f64,
    pub t_factor: f64,
}

/// Deliberate breakage of `StaircaseLu::factor_control`, for checks that must be able to fail: `Pivot` scales one
/// pivot of the middle step by 1 + 1e-6; `Link` replaces the link rows by p_s = 0 (the copies are no longer tied to
/// the parameter); `Lo` (`factor_params_dd` only) zeroes the low parts of the factors.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StaircaseControl {
    None,
    Pivot,
    Link,
    /// double-double factors only: the low parts of the factors are dropped after the factorization
    Lo,
}

#[inline(always)]
pub(super) fn f64dd(x: f64) -> DD {
    DD { hi: x, lo: 0.0 }
}

impl StaircaseLu {
    /// Build and factor, with one parameter (`factor_params` with P = 1). groups: g_0..g_S (g_0 without a parameter
    /// copy); `rblocks[s]` (s < S): the rows (offset, count) of row block s; irow0: row0's index; iparam: the
    /// parameter's index in z. fill(s, w, ld, r0) writes row
    /// block s into rows r0..r0 + rlen of the step's ld x (np + nrc) column-major array w (columns: g_s, then
    /// g_{s+1}, each with its parameter copy first if it has one; the parameter's column of row block s is g_{s+1}'s
    /// copy), and for s = 0 also row0 at row r0 - 1; the array is zero elsewhere. The link rows are written here.
    /// Steps are factored in order, each in parallel over column chunks when par. A layout whose column groups with
    /// the parameter, or row blocks with row0, do not cover 0..n exactly once is an error.
    pub fn factor<F>(
        n: usize,
        groups: Vec<ColumnGroup>,
        rblocks: &[(usize, usize)],
        irow0: usize,
        iparam: usize,
        fill: F,
        par: bool,
    ) -> Result<StaircaseLu, String>
    where
        F: FnMut(usize, &mut [f64], usize, usize) -> Result<(), String>,
    {
        Self::factor_params(
            n,
            groups,
            rblocks,
            &[irow0],
            &[iparam],
            fill,
            par,
            StaircaseControl::None,
        )
    }

    /// `factor` with a deliberate breakage (`StaircaseControl`), for checks that must be able to fail.
    #[allow(clippy::too_many_arguments)]
    pub fn factor_control<F>(
        n: usize,
        groups: Vec<ColumnGroup>,
        rblocks: &[(usize, usize)],
        irow0: usize,
        iparam: usize,
        fill: F,
        par: bool,
        control: StaircaseControl,
    ) -> Result<StaircaseLu, String>
    where
        F: FnMut(usize, &mut [f64], usize, usize) -> Result<(), String>,
    {
        Self::factor_params(n, groups, rblocks, &[irow0], &[iparam], fill, par, control)
    }

    /// `factor_control` with P parameters: irows0 the P row0s' indices, iparams the P parameters' indices in z (P >= 1,
    /// the same P for both). Each group with `param` holds a copy of every parameter first, in the order of iparams;
    /// fill writes the row0s at rows r0 - P..r0 for s = 0, in the order of irows0, and the parameters' columns of row
    /// block s are g_{s+1}'s copies. Step s > 0 has P link rows, one per parameter. With P = 1 the factors and the
    /// solves are bitwise `factor_control`'s.
    #[allow(clippy::too_many_arguments)]
    pub fn factor_params<F>(
        n: usize,
        groups: Vec<ColumnGroup>,
        rblocks: &[(usize, usize)],
        irows0: &[usize],
        iparams: &[usize],
        mut fill: F,
        par: bool,
        control: StaircaseControl,
    ) -> Result<StaircaseLu, String>
    where
        F: FnMut(usize, &mut [f64], usize, usize) -> Result<(), String>,
    {
        if control == StaircaseControl::Lo {
            return Err("staircase LU: the Lo control is for double-double factors".into());
        }
        Self::factor_core(
            n,
            groups,
            rblocks,
            irows0,
            iparams,
            |s, w, _wl, ld, r0| fill(s, w, ld, r0),
            par,
            control,
            false,
        )
    }

    /// `factor_params` in double-double: the blocks are double-double, with fill(s, w, wl, ld, r0) writing the high
    /// parts into w and the low parts into wl (both ld x (np + nrc), zero elsewhere, the link rows already written),
    /// and the steps are factored by `lu_rect_dd`. `solve` then solves with the double-double factors; `solve_t` and
    /// `solve_many` are for f64 factors only.
    #[allow(clippy::too_many_arguments)]
    pub fn factor_params_dd<F>(
        n: usize,
        groups: Vec<ColumnGroup>,
        rblocks: &[(usize, usize)],
        irows0: &[usize],
        iparams: &[usize],
        fill: F,
        par: bool,
        control: StaircaseControl,
    ) -> Result<StaircaseLu, String>
    where
        F: FnMut(usize, &mut [f64], &mut [f64], usize, usize) -> Result<(), String>,
    {
        Self::factor_core(n, groups, rblocks, irows0, iparams, fill, par, control, true)
    }

    #[allow(clippy::too_many_arguments)]
    fn factor_core<F>(
        n: usize,
        groups: Vec<ColumnGroup>,
        rblocks: &[(usize, usize)],
        irows0: &[usize],
        iparams: &[usize],
        mut fill: F,
        par: bool,
        control: StaircaseControl,
        dd: bool,
    ) -> Result<StaircaseLu, String>
    where
        F: FnMut(usize, &mut [f64], &mut [f64], usize, usize) -> Result<(), String>,
    {
        let ns = groups.len();
        let npar = iparams.len();
        if ns < 2 || rblocks.len() != ns - 1 || groups[0].param || npar == 0 || irows0.len() != npar {
            return Err("staircase LU: bad layout".into());
        }
        let gparam = groups
            .iter()
            .position(|g| g.param)
            .ok_or("staircase LU: no parameter copy")?;
        // the column groups with the parameter, and the row blocks with row0, must each cover 0..n exactly once
        let cols = groups
            .iter()
            .map(|g| (g.zoff, g.zlen))
            .chain(iparams.iter().map(|&i| (i, 1)));
        let rows = rblocks.iter().copied().chain(irows0.iter().map(|&i| (i, 1)));
        for (what, parts) in [
            ("column groups and the parameter", cols.collect::<Vec<_>>()),
            ("row blocks and row0", rows.collect()),
        ] {
            let mut seen = vec![false; n];
            for (off, len) in parts {
                if off.checked_add(len).is_none_or(|e| e > n) {
                    return Err(format!("staircase LU: {what}: [{off}, {off} + {len}) outside 0..{n}"));
                }
                if seen[off..off + len].iter().any(|&x| x) {
                    return Err(format!("staircase LU: {what} overlap in [{off}, {off} + {len})"));
                }
                seen[off..off + len].fill(true);
            }
            if let Some(i) = seen.iter().position(|&x| !x) {
                return Err(format!("staircase LU: {what} leave index {i} uncovered"));
            }
        }
        let mut steps: Vec<Step> = Vec::with_capacity(ns);
        // carried rows: (count, column-major nc x np of the coming step, leading dimension nc)
        let mut carry: Vec<f64> = Vec::new();
        let mut carry_l: Vec<f64> = Vec::new();
        let mut nc = 0usize;
        let (mut t_fill, mut t_factor) = (0.0f64, 0.0f64);
        for s in 0..ns {
            let np = groups[s].len_for(npar);
            let nrc = if s + 1 < ns { groups[s + 1].len_for(npar) } else { 0 };
            let (roff, rlen) = if s + 1 < ns { rblocks[s] } else { (0, 0) };
            let nnew = if s + 1 < ns { npar + rlen } else { 0 };
            let nr = nc + nnew;
            if nr < np {
                return Err(format!("staircase LU: step {s} has {nr} rows for {np} pivots"));
            }
            if s + 1 == ns && nr != np {
                return Err(format!("staircase LU: last step not square ({nr} x {np})"));
            }
            let ld = ld_for(nr);
            let ncol = np + nrc;
            let mut w = vec![0.0f64; ld * ncol];
            let mut wl = vec![0.0f64; if dd { ld * ncol } else { 0 }];
            for c in 0..np {
                w[c * ld..c * ld + nc].copy_from_slice(&carry[c * nc..(c + 1) * nc]);
                if dd {
                    wl[c * ld..c * ld + nc].copy_from_slice(&carry_l[c * nc..(c + 1) * nc]);
                }
            }
            if s + 1 < ns {
                if s > 0 {
                    // link rows p_{s-1} - p_s = 0, one per parameter (both groups start with their parameter copies)
                    if !(groups[s].param && groups[s + 1].param) {
                        return Err("staircase LU: a link row needs parameter copies on both sides".into());
                    }
                    for j in 0..npar {
                        if control != StaircaseControl::Link {
                            w[j * ld + nc + j] = 1.0;
                        }
                        w[(np + j) * ld + nc + j] = -1.0;
                    }
                }
                let t = std::time::Instant::now();
                fill(s, &mut w, &mut wl, ld, nc + npar)?;
                t_fill += t.elapsed().as_secs_f64();
            }
            let mut perm = vec![0usize; np];
            let t = std::time::Instant::now();
            if dd {
                lu_rect_dd(nr, ncol, np, ld, &mut w, &mut wl, &mut perm, par)?;
            } else {
                lu_rect_f64(nr, ncol, np, ld, &mut w, &mut perm, par)?;
            }
            t_factor += t.elapsed().as_secs_f64();
            if control == StaircaseControl::Pivot && s == ns / 2 {
                let k = np / 2;
                w[k * ld + k] *= 1.0 + 1e-6;
                if dd {
                    wl[k * ld + k] *= 1.0 + 1e-6;
                }
            }
            // U12 (rows 0..np of the right columns) and the next carry (rows np..nr of the right columns)
            let ldu = ld_for(np);
            let mut u12 = vec![0.0f64; ldu * nrc];
            let mut u12l = vec![0.0f64; if dd { ldu * nrc } else { 0 }];
            let nc2 = nr - np;
            let mut carry2 = vec![0.0f64; nc2 * nrc];
            let mut carry2_l = vec![0.0f64; if dd { nc2 * nrc } else { 0 }];
            for c in 0..nrc {
                let col = &w[(np + c) * ld..(np + c) * ld + nr];
                u12[c * ldu..c * ldu + np].copy_from_slice(&col[..np]);
                carry2[c * nc2..(c + 1) * nc2].copy_from_slice(&col[np..nr]);
                if dd {
                    let col = &wl[(np + c) * ld..(np + c) * ld + nr];
                    u12l[c * ldu..c * ldu + np].copy_from_slice(&col[..np]);
                    carry2_l[c * nc2..(c + 1) * nc2].copy_from_slice(&col[np..nr]);
                }
            }
            w.truncate(ld * np);
            w.shrink_to_fit();
            wl.truncate(if dd { ld * np } else { 0 });
            wl.shrink_to_fit();
            if control == StaircaseControl::Lo {
                wl.fill(0.0);
                u12l.fill(0.0);
            }
            steps.push(Step {
                nc,
                nr,
                np,
                nrc,
                ld,
                l: w,
                u12,
                ldu,
                ll: wl,
                u12l,
                perm,
                roff,
                rlen,
            });
            carry = carry2;
            carry_l = carry2_l;
            nc = nc2;
        }
        Ok(StaircaseLu {
            n,
            groups,
            steps,
            gparam,
            iparams: iparams.to_vec(),
            irows0: irows0.to_vec(),
            t_fill,
            t_factor,
        })
    }

    /// whether the factors carry low parts (`factor_params_dd`)
    pub fn is_dd(&self) -> bool {
        self.steps.iter().any(|s| !s.ll.is_empty())
    }

    /// bytes held by the factors
    pub fn bytes(&self) -> usize {
        self.steps
            .iter()
            .map(|s| 8 * (s.l.len() + s.u12.len() + s.ll.len() + s.u12l.len()) + 8 * s.perm.len())
            .sum()
    }

    #[inline(always)]
    pub(super) fn lu(st: &Step, i: usize, k: usize) -> f64 {
        st.l[k * st.ld + i]
    }

    /// entry (i, k) of the step's l with its low part (zero for f64 factors)
    #[inline(always)]
    fn lu_dd(st: &Step, i: usize, k: usize) -> DD {
        DD {
            hi: st.l[k * st.ld + i],
            lo: st.ll.get(k * st.ld + i).copied().unwrap_or(0.0),
        }
    }

    /// the low parts of column k of l (None for f64 factors)
    #[inline(always)]
    fn l_lo(st: &Step, k: usize) -> Option<&[f64]> {
        (!st.ll.is_empty()).then(|| &st.ll[k * st.ld..(k + 1) * st.ld])
    }

    /// the low parts of column j of u12 (None for f64 factors)
    #[inline(always)]
    fn u_lo(st: &Step, j: usize) -> Option<&[f64]> {
        (!st.u12l.is_empty()).then(|| &st.u12l[j * st.ldu..(j + 1) * st.ldu])
    }

    /// min and max |u_kk| over all steps
    pub fn pivot_range(&self) -> (f64, f64) {
        let mut lo = f64::INFINITY;
        let mut hi = 0.0f64;
        for st in &self.steps {
            for k in 0..st.np {
                let v = Self::lu(st, k, k).abs();
                lo = lo.min(v);
                hi = hi.max(v);
            }
        }
        (lo, hi)
    }

    /// Solve J x = b in place (b: n values in the original row order in, the unknowns z out). Each column's update
    /// runs 8 rows at a time on the backend `simd::dispatch` picks, every entry with the operations and order of the
    /// scalar loops.
    pub fn solve(&self, b: &mut [DD]) {
        simd::dispatch(StairSolve { lu: self, b })
    }

    pub(super) fn solve_on<S: Simd>(&self, b: &mut [DD]) {
        S::vectorize(
            #[inline(always)]
            move || {
                assert_eq!(b.len(), self.n);
                let ns = self.steps.len();
                let mut carry: Vec<DD> = Vec::new();
                let mut ys: Vec<Vec<DD>> = Vec::with_capacity(ns);
                for (s, st) in self.steps.iter().enumerate() {
                    let mut v = carry;
                    if s + 1 < ns {
                        if s == 0 {
                            v.extend(self.irows0.iter().map(|&i| b[i]));
                        } else {
                            v.resize(v.len() + self.irows0.len(), DD::ZERO);
                        }
                        v.extend_from_slice(&b[st.roff..st.roff + st.rlen]);
                    }
                    debug_assert_eq!(v.len(), st.nr);
                    for k in 0..st.np {
                        let p = st.perm[k];
                        if p != k {
                            v.swap(k, p);
                        }
                    }
                    let (mut vh, mut vl) = split(&v, st.ld);
                    for k in 0..st.np {
                        let nt = -DD { hi: vh[k], lo: vl[k] };
                        if nt.hi == 0.0 {
                            continue;
                        }
                        let col = &st.l[k * st.ld..(k + 1) * st.ld];
                        axpy_rows::<S>(&mut vh, &mut vl, col, Self::l_lo(st, k), k + 1, st.nr, nt);
                    }
                    join(&mut v, &vh, &vl);
                    carry = v.split_off(st.np);
                    ys.push(v);
                }
                let mut xr: Vec<DD> = Vec::new();
                let mut xs: Vec<Vec<DD>> = vec![Vec::new(); ns];
                for s in (0..ns).rev() {
                    let st = &self.steps[s];
                    let mut y = std::mem::take(&mut ys[s]);
                    let (mut yh, mut yl) = split(&y, st.ldu);
                    for j in (0..st.nrc).rev() {
                        let nt = -xr[j];
                        if nt.hi == 0.0 {
                            continue;
                        }
                        let col = &st.u12[j * st.ldu..(j + 1) * st.ldu];
                        axpy_rows::<S>(&mut yh, &mut yl, col, Self::u_lo(st, j), 0, st.np, nt);
                    }
                    for k in (0..st.np).rev() {
                        let q = DD { hi: yh[k], lo: yl[k] } / Self::lu_dd(st, k, k);
                        (yh[k], yl[k]) = (q.hi, q.lo);
                        let col = &st.l[k * st.ld..(k + 1) * st.ld];
                        axpy_rows::<S>(&mut yh, &mut yl, col, Self::l_lo(st, k), 0, k, -q);
                    }
                    join(&mut y, &yh, &yl);
                    xr = y.clone();
                    xs[s] = y;
                }
                for (s, g) in self.groups.iter().enumerate() {
                    let o = g.len_for(self.iparams.len()) - g.zlen;
                    b[g.zoff..g.zoff + g.zlen].copy_from_slice(&xs[s][o..o + g.zlen]);
                    if s == self.gparam {
                        for (j, &i) in self.iparams.iter().enumerate() {
                            b[i] = xs[s][j];
                        }
                    }
                }
            },
        )
    }

    /// Solve J^T y = b in place (b: n values indexed by the unknowns in, by the residual rows out).
    pub fn solve_t(&self, b: &mut [DD]) {
        assert_eq!(b.len(), self.n);
        assert!(!self.is_dd(), "solve_t: double-double factors are for `solve` only");
        let ns = self.steps.len();
        // U^T w = P^T-placed b, forward over the groups
        let mut ws: Vec<Vec<DD>> = Vec::with_capacity(ns);
        for (s, g) in self.groups.iter().enumerate() {
            let st = &self.steps[s];
            let mut v: Vec<DD> = Vec::with_capacity(st.np);
            if g.param {
                v.extend(
                    self.iparams
                        .iter()
                        .map(|&i| if s == self.gparam { b[i] } else { DD::ZERO }),
                );
            }
            v.extend_from_slice(&b[g.zoff..g.zoff + g.zlen]);
            if s > 0 {
                let sp = &self.steps[s - 1];
                let wp = &ws[s - 1];
                for c in 0..st.np {
                    let mut acc = v[c];
                    let col = &sp.u12[c * sp.ldu..c * sp.ldu + sp.np];
                    for i in 0..sp.np {
                        acc = dd_axpy(acc, f64dd(col[i]), -wp[i]);
                    }
                    v[c] = acc;
                }
            }
            for k in 0..st.np {
                let mut acc = v[k];
                let col = &st.l[k * st.ld..k * st.ld + k];
                for i in 0..k {
                    acc = dd_axpy(acc, f64dd(col[i]), -v[i]);
                }
                v[k] = acc / f64dd(Self::lu(st, k, k));
            }
            ws.push(v);
        }
        // L^T and P^T, backward over the steps; each step's leading entries are the adjoint of the rows it carried in
        let mut adj: Vec<DD> = Vec::new();
        let mut out = vec![DD::ZERO; self.n];
        for s in (0..ns).rev() {
            let st = &self.steps[s];
            let mut v = std::mem::take(&mut ws[s]);
            v.extend_from_slice(&adj);
            debug_assert_eq!(v.len(), st.nr);
            for k in (0..st.np).rev() {
                let mut acc = v[k];
                let col = &st.l[k * st.ld..k * st.ld + st.nr];
                for i in k + 1..st.nr {
                    acc = dd_axpy(acc, f64dd(col[i]), -v[i]);
                }
                v[k] = acc;
            }
            for k in (0..st.np).rev() {
                let p = st.perm[k];
                if p != k {
                    v.swap(k, p);
                }
            }
            if s + 1 < ns {
                if s == 0 {
                    for (j, &i) in self.irows0.iter().enumerate() {
                        out[i] = v[st.nc + j];
                    }
                }
                let e = st.nc + self.irows0.len();
                out[st.roff..st.roff + st.rlen].copy_from_slice(&v[e..st.nr]);
            }
            v.truncate(st.nc);
            adj = v;
        }
        b.copy_from_slice(&out);
    }

    /// Several right-hand sides, row-major (nrhs, n) as (hi, lo), in place; each row bitwise as solve / solve_t
    /// gives it. Eight right-hand sides share each lane vector (`solve_dv`, `solve_t_dv`), and the groups of eight run
    /// in parallel when par.
    pub fn solve_many(&self, bh: &mut [f64], bl: &mut [f64], nrhs: usize, transpose: bool, par: bool) {
        assert!(!self.is_dd(), "solve_many: double-double factors are for `solve` only");
        simd::dispatch(StairSolveMany {
            lu: self,
            bh,
            bl,
            nrhs,
            transpose,
            par,
        })
    }

    pub(super) fn solve_many_on<S: Simd>(
        &self,
        bh: &mut [f64],
        bl: &mut [f64],
        nrhs: usize,
        transpose: bool,
        par: bool,
    ) {
        S::vectorize(
            #[inline(always)]
            move || {
                let n = self.n;
                assert!(bh.len() >= nrhs * n && bl.len() >= nrhs * n);
                let ng = nrhs.div_ceil(8);
                let (bh0, bl0): (&[f64], &[f64]) = (bh, bl);
                let group = |g: usize| -> Vec<DV<S>> {
                    S::vectorize(
                        #[inline(always)]
                        || {
                            let live = (nrhs - 8 * g).min(8);
                            let mut v = vec![DV::<S>::zero(); n];
                            let mut h = [0.0f64; 8];
                            let mut l = [0.0f64; 8];
                            for (i, vi) in v.iter_mut().enumerate() {
                                for r in 0..live {
                                    h[r] = bh0[(8 * g + r) * n + i];
                                    l[r] = bl0[(8 * g + r) * n + i];
                                }
                                *vi = DV {
                                    hi: V8::from_array(h),
                                    lo: V8::from_array(l),
                                };
                            }
                            if transpose {
                                self.solve_t_dv(&mut v);
                            } else {
                                self.solve_dv(&mut v);
                            }
                            v
                        },
                    )
                };
                let out: Vec<Vec<DV<S>>> = if par && ng > 1 {
                    (0..ng).into_par_iter().map(group).collect()
                } else {
                    (0..ng).map(group).collect()
                };
                for (g, v) in out.iter().enumerate() {
                    let live = (nrhs - 8 * g).min(8);
                    for (i, vi) in v.iter().enumerate() {
                        let (h, l) = (vi.hi.to_array(), vi.lo.to_array());
                        for r in 0..live {
                            bh[(8 * g + r) * n + i] = h[r];
                            bl[(8 * g + r) * n + i] = l[r];
                        }
                    }
                }
            },
        )
    }

    /// `solve` lane by lane: each lane a right-hand side (padding lanes hold zeros and stay zero). The scalar solve
    /// skips a column whose -y_k has a zero leading part; here those lanes keep their values.
    fn solve_dv<S: Simd>(&self, b: &mut [DV<S>]) {
        S::vectorize(
            #[inline(always)]
            move || {
                let ns = self.steps.len();
                let z = V8::<S>::zero();
                let l8 = |x: f64| DV::<S> {
                    hi: V8::splat(x),
                    lo: z,
                };
                let mut carry: Vec<DV<S>> = Vec::new();
                let mut ys: Vec<Vec<DV<S>>> = Vec::with_capacity(ns);
                for (s, st) in self.steps.iter().enumerate() {
                    let mut v = carry;
                    if s + 1 < ns {
                        if s == 0 {
                            v.extend(self.irows0.iter().map(|&i| b[i]));
                        } else {
                            v.resize(v.len() + self.irows0.len(), DV::zero());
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
                        let m = nt.hi.eq(z).not();
                        if m.bits() == 0 {
                            continue;
                        }
                        let col = &st.l[k * st.ld..k * st.ld + st.nr];
                        for i in k + 1..st.nr {
                            v[i] = sel_dv(m, axpy8(v[i], l8(col[i]), nt), v[i]);
                        }
                    }
                    carry = v.split_off(st.np);
                    ys.push(v);
                }
                let mut xr: Vec<DV<S>> = Vec::new();
                let mut xs: Vec<Vec<DV<S>>> = vec![Vec::new(); ns];
                for s in (0..ns).rev() {
                    let st = &self.steps[s];
                    let mut y = std::mem::take(&mut ys[s]);
                    for j in (0..st.nrc).rev() {
                        let nt = -xr[j];
                        let m = nt.hi.eq(z).not();
                        if m.bits() == 0 {
                            continue;
                        }
                        let col = &st.u12[j * st.ldu..j * st.ldu + st.np];
                        for i in 0..st.np {
                            y[i] = sel_dv(m, axpy8(y[i], l8(col[i]), nt), y[i]);
                        }
                    }
                    for k in (0..st.np).rev() {
                        y[k] = y[k] / l8(Self::lu(st, k, k));
                        let nt = -y[k];
                        let col = &st.l[k * st.ld..k * st.ld + k];
                        for i in 0..k {
                            y[i] = axpy8(y[i], l8(col[i]), nt);
                        }
                    }
                    xr = y.clone();
                    xs[s] = y;
                }
                for (s, g) in self.groups.iter().enumerate() {
                    let o = g.len_for(self.iparams.len()) - g.zlen;
                    b[g.zoff..g.zoff + g.zlen].copy_from_slice(&xs[s][o..o + g.zlen]);
                    if s == self.gparam {
                        for (j, &i) in self.iparams.iter().enumerate() {
                            b[i] = xs[s][j];
                        }
                    }
                }
            },
        )
    }

    /// `solve_t` lane by lane.
    fn solve_t_dv<S: Simd>(&self, b: &mut [DV<S>]) {
        S::vectorize(
            #[inline(always)]
            move || {
                let ns = self.steps.len();
                let z = V8::<S>::zero();
                let l8 = |x: f64| DV::<S> {
                    hi: V8::splat(x),
                    lo: z,
                };
                let mut ws: Vec<Vec<DV<S>>> = Vec::with_capacity(ns);
                for (s, g) in self.groups.iter().enumerate() {
                    let st = &self.steps[s];
                    let mut v: Vec<DV<S>> = Vec::with_capacity(st.np);
                    if g.param {
                        v.extend(
                            self.iparams
                                .iter()
                                .map(|&i| if s == self.gparam { b[i] } else { DV::zero() }),
                        );
                    }
                    v.extend_from_slice(&b[g.zoff..g.zoff + g.zlen]);
                    if s > 0 {
                        let sp = &self.steps[s - 1];
                        let nw: Vec<DV<S>> = ws[s - 1].iter().map(|&w| -w).collect();
                        for c in 0..st.np {
                            let mut acc = v[c];
                            let col = &sp.u12[c * sp.ldu..c * sp.ldu + sp.np];
                            for i in 0..sp.np {
                                acc = axpy8(acc, l8(col[i]), nw[i]);
                            }
                            v[c] = acc;
                        }
                    }
                    for k in 0..st.np {
                        let mut acc = v[k];
                        let col = &st.l[k * st.ld..k * st.ld + k];
                        for i in 0..k {
                            acc = axpy8(acc, l8(col[i]), -v[i]);
                        }
                        v[k] = acc / l8(Self::lu(st, k, k));
                    }
                    ws.push(v);
                }
                let mut adj: Vec<DV<S>> = Vec::new();
                let mut out = vec![DV::<S>::zero(); self.n];
                for s in (0..ns).rev() {
                    let st = &self.steps[s];
                    let mut v = std::mem::take(&mut ws[s]);
                    v.extend_from_slice(&adj);
                    for k in (0..st.np).rev() {
                        let mut acc = v[k];
                        let col = &st.l[k * st.ld..k * st.ld + st.nr];
                        for i in k + 1..st.nr {
                            acc = axpy8(acc, l8(col[i]), -v[i]);
                        }
                        v[k] = acc;
                    }
                    for k in (0..st.np).rev() {
                        let p = st.perm[k];
                        if p != k {
                            v.swap(k, p);
                        }
                    }
                    if s + 1 < ns {
                        if s == 0 {
                            for (j, &i) in self.irows0.iter().enumerate() {
                                out[i] = v[st.nc + j];
                            }
                        }
                        let e = st.nc + self.irows0.len();
                        out[st.roff..st.roff + st.rlen].copy_from_slice(&v[e..st.nr]);
                    }
                    v.truncate(st.nc);
                    adj = v;
                }
                b.copy_from_slice(&out);
            },
        )
    }
}

/// x's parts as two arrays of len (at least x.len(), zero after)
#[inline(always)]
fn split(x: &[DD], len: usize) -> (Vec<f64>, Vec<f64>) {
    let (mut h, mut l) = (vec![0.0f64; len], vec![0.0f64; len]);
    for (i, v) in x.iter().enumerate() {
        h[i] = v.hi;
        l[i] = v.lo;
    }
    (h, l)
}

/// x from the arrays h and l
#[inline(always)]
fn join(x: &mut [DD], h: &[f64], l: &[f64]) {
    for (i, v) in x.iter_mut().enumerate() {
        *v = DD { hi: h[i], lo: l[i] };
    }
}

struct StairSolve<'a> {
    lu: &'a StaircaseLu,
    b: &'a mut [DD],
}

impl Kernel for StairSolve<'_> {
    type Output = ();
    #[inline(always)]
    fn run<S: Simd>(self) {
        self.lu.solve_on::<S>(self.b)
    }
}

struct StairSolveMany<'a> {
    lu: &'a StaircaseLu,
    bh: &'a mut [f64],
    bl: &'a mut [f64],
    nrhs: usize,
    transpose: bool,
    par: bool,
}

impl Kernel for StairSolveMany<'_> {
    type Output = ();
    #[inline(always)]
    fn run<S: Simd>(self) {
        self.lu
            .solve_many_on::<S>(self.bh, self.bl, self.nrhs, self.transpose, self.par)
    }
}
