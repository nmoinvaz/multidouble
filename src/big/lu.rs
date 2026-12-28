//! Dense LU factorization of a [`Big<N>`] matrix with partial pivoting, its solves, and the sums of products that it
//! and [`Big::matvec_par`] share.
//!
//! The factorization is Crout's, left-looking. At step k each candidate of column k and each entry of row k of U is
//! one sum of products, the matrix entry minus the products of the factors found so far, accumulated and rounded once
//! as in [`Big::dot`]; the entries of L are those candidates divided by the pivot. The pivot is the candidate of
//! largest magnitude, compared by exponent and limbs, the first one on a tie. The entries of one step depend only on
//! earlier steps, so they can run in parallel, each with the operations of the serial run: the factors and the
//! solutions have the same bits at any number of threads.
use super::{mutate, sum_prods, Big};
use rayon::prelude::*;

/// a step with fewer limb products than this runs on the calling thread (on four threads, n from 8 to 128 and N from
/// 9 to 15 ran no slower than serial with it; at half of it n = 8 ran 32% slower)
const PAR_WORK: usize = 1 << 11;
/// the fewest limb products one parallel task takes
const PAR_GRAIN: usize = 1 << 9;

/// the fewest entries of `len` products each that one parallel task takes
pub(super) fn grain<const N: usize>(len: usize) -> usize {
    (PAR_GRAIN / ((len + 2) * N * N)).max(1)
}

/// whether `count` entries of `len` products each are worth spreading over threads
pub(super) fn worth_threads<const N: usize>(count: usize, len: usize) -> bool {
    count * (len + 2) * N * N >= PAR_WORK
}

/// base + shift + sum_j a[j] b[j], rounded once; `split` (the control `PAR_SPLIT_DOT`) rounds one part per thread of
/// the current pool and adds the parts
pub(super) fn terms<const N: usize>(
    base: Option<&Big<N>>,
    shift: Option<&Big<N>>,
    a: &[Big<N>],
    b: &[Big<N>],
    split: bool,
) -> Big<N> {
    // the pool's size is read only when splitting: outside a pool, reading it starts rayon's global pool
    let parts = if split { rayon::current_num_threads() } else { 1 };
    if parts > 1 && a.len() > 1 {
        let size = a.len().div_ceil(parts);
        let first = terms(base, shift, &[], &[], false);
        return a
            .chunks(size)
            .zip(b.chunks(size))
            .fold(first, |s, (x, y)| s + terms(None, None, x, y, false));
    }
    let (one, zero) = (Big::<N>::ONE, Big::<N>::ZERO);
    let extra = [base.unwrap_or(&zero), shift.unwrap_or(&zero)];
    sum_prods(a.len() + 2, |j| {
        if j < 2 {
            (extra[j], &one)
        } else {
            (&a[j - 2], &b[j - 2])
        }
    })
}

/// f(i, item) for every item, in parallel when asked and when `len`-product entries make the work worth it
fn each<const N: usize, T: Send>(items: &mut [T], par: bool, len: usize, f: impl Fn(usize, &mut T) + Sync) {
    if par && worth_threads::<N>(items.len(), len) {
        items
            .par_iter_mut()
            .enumerate()
            .with_min_len(grain::<N>(len))
            .for_each(|(i, t)| f(i, t));
    } else {
        items.iter_mut().enumerate().for_each(|(i, t)| f(i, t));
    }
}

/// `each` over the rows of length n of a row-major block
fn each_row<const N: usize>(
    rows: &mut [Big<N>],
    n: usize,
    par: bool,
    len: usize,
    f: impl Fn(usize, &mut [Big<N>]) + Sync,
) {
    if par && worth_threads::<N>(rows.len() / n, len) {
        rows.par_chunks_mut(n)
            .enumerate()
            .with_min_len(grain::<N>(len))
            .for_each(|(i, r)| f(i, r));
    } else {
        rows.chunks_mut(n).enumerate().for_each(|(i, r)| f(i, r));
    }
}

/// |x| > |y|, by exponent and limbs, or as f64 magnitudes under the control `LU_PIVOT_F64`
fn bigger<const N: usize>(x: &Big<N>, y: &Big<N>, f64_mag: bool) -> bool {
    if f64_mag {
        x.to_f64().abs() > y.to_f64().abs()
    } else {
        x.abs() > y.abs()
    }
}

/// The factorization P A = L U of a square [`Big<N>`] matrix with partial pivoting (see the module documentation of
/// `big::lu`), and its solves.
///
/// ```
/// use multidouble::big::{Big, BigLu};
///
/// // 2x + y = 3, x + 3y = 4
/// let a: Vec<Big<4>> = [2.0, 1.0, 1.0, 3.0].iter().map(|&v| Big::from_f64(v)).collect();
/// let lu = BigLu::factor(&a, 2, false).unwrap();
/// let mut x = vec![Big::from_f64(3.0), Big::from_f64(4.0)];
/// lu.solve(&mut x);
/// assert_eq!(x, [Big::ONE, Big::ONE]);
/// ```
#[derive(Clone, Debug, PartialEq)]
pub struct BigLu<const N: usize> {
    n: usize,
    perm: Vec<usize>,
    /// -L below the diagonal, row-major
    nl: Vec<Big<N>>,
    /// -U above the diagonal, row-major
    nu: Vec<Big<N>>,
    /// the diagonal of U
    piv: Vec<Big<N>>,
}

impl<const N: usize> BigLu<N> {
    /// Factor the row-major n × n matrix a. par: compute the entries of each step in parallel on rayon's current pool
    /// where they are many enough, with the bits of the serial run.
    ///
    /// # Errors
    ///
    /// When a column has no nonzero candidate for its pivot: the matrix is singular.
    ///
    /// # Panics
    ///
    /// Unless a has n² entries.
    pub fn factor(a: &[Big<N>], n: usize, par: bool) -> Result<Self, String> {
        Self::factor_on(a, None, n, par)
    }

    /// Factor a + diag(d), each diagonal entry's sum taken exactly into its first sum of products, so it is rounded
    /// once with it.
    ///
    /// # Errors
    ///
    /// As [`BigLu::factor`].
    ///
    /// # Panics
    ///
    /// Unless a has n² entries and d has n.
    pub fn factor_shifted(a: &[Big<N>], d: &[Big<N>], n: usize, par: bool) -> Result<Self, String> {
        assert_eq!(d.len(), n, "BigLu: the shift must have n entries");
        Self::factor_on(a, Some(d), n, par)
    }

    fn factor_on(a: &[Big<N>], d: Option<&[Big<N>]>, n: usize, par: bool) -> Result<Self, String> {
        assert_eq!(a.len(), n * n, "BigLu: the matrix must have n^2 entries");
        if let Some(d) = d.filter(|_| mutate::on(mutate::LU_SHIFT_ROUNDED)) {
            let mut s = a.to_vec();
            for (i, &di) in d.iter().enumerate() {
                s[i * n + i] = s[i * n + i] + di;
            }
            return Self::factor_on(&s, None, n, par);
        }
        // the controls are thread-local, so they are read here, on the calling thread
        let pivot_f64 = mutate::on(mutate::LU_PIVOT_F64);
        let no_singular = mutate::on(mutate::LU_NO_SINGULAR);
        let split = par && mutate::on(mutate::PAR_SPLIT_DOT);
        let zero = Big::<N>::ZERO;
        let mut perm: Vec<usize> = (0..n).collect();
        let mut nl = vec![zero; n * n];
        // U by columns: ut[j n + i] = U_ij
        let mut ut = vec![zero; n * n];
        let mut cand = vec![zero; n];
        let shift = |r: usize, c: usize| d.filter(|_| r == c).map(|d| &d[c]);
        for k in 0..n {
            let (colk, perm_now, nl_now) = (&ut[k * n..k * n + k], &perm, &nl);
            each::<N, _>(&mut cand[k..], par, k, |idx, c| {
                let (i, r) = (k + idx, perm_now[k + idx]);
                *c = terms(Some(&a[r * n + k]), shift(r, k), &nl_now[i * n..i * n + k], colk, split);
            });
            let mut p = k;
            for i in k + 1..n {
                if bigger(&cand[i], &cand[p], pivot_f64) {
                    p = i;
                }
            }
            if cand[p].is_zero() && !no_singular {
                return Err(format!("singular pivot at column {k}"));
            }
            if p != k {
                perm.swap(k, p);
                cand.swap(k, p);
                let (top, bot) = nl.split_at_mut(p * n);
                top[k * n..k * n + k].swap_with_slice(&mut bot[..k]);
            }
            let pk = cand[k];
            ut[k * n + k] = pk;
            let below = &cand[k + 1..];
            each_row(&mut nl[(k + 1) * n..], n, par, 0, |i, row| row[k] = -(below[i] / pk));
            let (nlk, r) = (&nl[k * n..k * n + k], perm[k]);
            each_row(&mut ut[(k + 1) * n..], n, par, k, |idx, col| {
                let j = k + 1 + idx;
                let v = terms(Some(&a[r * n + j]), shift(r, j), nlk, &col[..k], split);
                col[k] = v;
            });
        }
        let mut nu = vec![zero; n * n];
        let mut piv = vec![zero; n];
        for j in 0..n {
            for i in 0..j {
                nu[i * n + j] = -ut[j * n + i];
            }
            piv[j] = ut[j * n + j];
        }
        Ok(BigLu { n, perm, nl, nu, piv })
    }

    /// the order n of the matrix
    pub fn n(&self) -> usize {
        self.n
    }

    /// the row swaps: row i of L U is row `perm[i]` of the matrix
    pub fn perm(&self) -> &[usize] {
        &self.perm
    }

    /// the pivots, the diagonal of U
    pub fn pivots(&self) -> &[Big<N>] {
        &self.piv
    }

    /// Solve A x = b in place: L y = P b, then U x = y. Each y_i, and each x_i before its division by the pivot, is
    /// one sum of products rounded once.
    ///
    /// # Panics
    ///
    /// Unless b has n entries.
    pub fn solve(&self, b: &mut [Big<N>]) {
        self.solve_on(b, mutate::on(mutate::LU_SOLVE_NO_PERM));
    }

    /// Solve for nrhs right sides at once, b row-major (nrhs × n), each row a right side, in place; par: the rows in
    /// parallel on rayon's current pool. Every row has the bits of [`BigLu::solve`].
    ///
    /// # Panics
    ///
    /// Unless b has nrhs·n entries.
    pub fn solve_many(&self, b: &mut [Big<N>], nrhs: usize, par: bool) {
        assert_eq!(
            b.len(),
            nrhs * self.n,
            "BigLu: the right sides must have nrhs·n entries"
        );
        if self.n == 0 {
            return;
        }
        let skip = mutate::on(mutate::LU_SOLVE_NO_PERM);
        if par {
            b.par_chunks_mut(self.n).for_each(|r| self.solve_on(r, skip));
        } else {
            b.chunks_mut(self.n).for_each(|r| self.solve_on(r, skip));
        }
    }

    fn solve_on(&self, b: &mut [Big<N>], skip_perm: bool) {
        let n = self.n;
        assert_eq!(b.len(), n, "BigLu: the right side must have n entries");
        let mut y: Vec<Big<N>> = if skip_perm {
            b.to_vec()
        } else {
            self.perm.iter().map(|&r| b[r]).collect()
        };
        for i in 0..n {
            y[i] = terms(Some(&y[i]), None, &self.nl[i * n..i * n + i], &y[..i], false);
        }
        for i in (0..n).rev() {
            y[i] = terms(
                Some(&y[i]),
                None,
                &self.nu[i * n + i + 1..(i + 1) * n],
                &y[i + 1..],
                false,
            ) / self.piv[i];
        }
        b.copy_from_slice(&y);
    }
}
