//! Block upper Hessenberg systems with dense borders, in complex double-double.
//!
//! T is of order n = m + border, m = nb nblocks. Its leading m x m part is zero below its first block subdiagonal
//! (blocks of nb), and its last `border` rows and columns are dense.
//!
//! The columns of block b have nonzeros only in the rows left over from the blocks before, the rows of block b + 1 and
//! the border rows. Gaussian elimination with partial pivoting therefore holds only 2 nb + border rows at a time and
//! costs of order nblocks^2 nb^3. Its pivots are those of a dense LU of T: in each column, the entry of largest
//! |Re| + |Im|.

use super::ln_f64;
use crate::dd::{pow2_near, pow2i, DD};
use crate::dv::{DDotAcc, DV};
use crate::real::{atan2, hypot};
use crate::simd::{self, Kernel, Simd};
use std::f64::consts::PI;

#[derive(Clone, Copy)]
struct Cdd {
    re: DD,
    im: DD,
}

impl Cdd {
    const ZERO: Cdd = Cdd {
        re: DD::ZERO,
        im: DD::ZERO,
    };

    #[inline(always)]
    fn mul(self, b: Cdd) -> Cdd {
        Cdd {
            re: self.re * b.re - self.im * b.im,
            im: self.re * b.im + self.im * b.re,
        }
    }

    #[inline(always)]
    fn sub(self, b: Cdd) -> Cdd {
        Cdd {
            re: self.re - b.re,
            im: self.im - b.im,
        }
    }
}

/// 1 / u, kept as a power-of-two scale s and conj(s u) / |s u|^2, so that neither |u|^2 nor the quotient overflows
#[derive(Clone, Copy)]
struct Recip {
    s: f64,
    v: Cdd,
}

impl Recip {
    #[inline(always)]
    fn new(u: Cdd) -> Recip {
        let mag = hypot(u.re.hi, u.im.hi);
        let s = 1.0 / pow2_near(mag.clamp(f64::MIN_POSITIVE, pow2i(1022)));
        let (r, i) = (u.re.mul_pwr2(s), u.im.mul_pwr2(s));
        let den = r * r + i * i;
        let v = Cdd {
            re: r / den,
            im: -(i / den),
        };
        Recip { s, v }
    }

    /// a / u, finite whenever the quotient is: s multiplies a first, or the product where it could overflow a
    #[inline(always)]
    fn times(self, a: Cdd) -> Cdd {
        let scale = |z: Cdd| Cdd {
            re: z.re.mul_pwr2(self.s),
            im: z.im.mul_pwr2(self.s),
        };
        if self.s > 1.0 && a.re.hi.abs().max(a.im.hi.abs()) >= 1.0 {
            scale(a.mul(self.v))
        } else {
            scale(a).mul(self.v)
        }
    }
}

/// A row is its four parts one after the other, `st` entries each: Re hi, Re lo, Im hi, Im lo.
#[inline(always)]
fn get(row: &[f64], st: usize, j: usize) -> Cdd {
    Cdd {
        re: DD {
            hi: row[j],
            lo: row[st + j],
        },
        im: DD {
            hi: row[2 * st + j],
            lo: row[3 * st + j],
        },
    }
}

#[inline(always)]
fn put(row: &mut [f64], st: usize, j: usize, v: Cdd) {
    row[j] = v.re.hi;
    row[st + j] = v.re.lo;
    row[2 * st + j] = v.im.hi;
    row[3 * st + j] = v.im.lo;
}

/// y[lo..hi] -= sum_k l[i][k] x[k][lo..hi] for every row i of y, l row-major with x.len() entries a row. The columns
/// go eight at a time, x's eight packed first so that the sums over k read one contiguous block; each sum is rounded
/// once at the end.
#[inline(always)]
fn update<S: Simd>(
    y: &mut [Vec<f64>],
    x: &[Vec<f64>],
    l: &[Cdd],
    st: usize,
    lo: usize,
    hi: usize,
    pack: &mut Vec<f64>,
) {
    let nk = x.len();
    assert_eq!(l.len(), y.len() * nk);

    let mut c = lo;
    while c < hi {
        let w = (hi - c).min(8);
        pack.clear();
        for xk in x {
            for part in 0..4 {
                pack.extend_from_slice(&xk[part * st + c..part * st + c + 8]);
            }
        }

        for (i, row) in y.iter_mut().enumerate() {
            let part = |p: usize| &row[p * st + c..p * st + c + 8];
            let mut re = DDotAcc::<S>::zero().add(DV::load(part(0), part(1)));
            let mut im = DDotAcc::<S>::zero().add(DV::load(part(2), part(3)));
            for (k, a) in l[i * nk..(i + 1) * nk].iter().enumerate() {
                let p = &pack[32 * k..32 * k + 32];
                let xr = DV::<S>::load(&p[0..8], &p[8..16]);
                let xi = DV::<S>::load(&p[16..24], &p[24..32]);
                let (lr, li, nr) = (DV::splat(-a.re), DV::splat(-a.im), DV::splat(a.im));
                re = re.add_prod(lr, xr).add_prod(nr, xi);
                im = im.add_prod(lr, xi).add_prod(li, xr);
            }

            let [mut rh, mut rl, mut ih, mut il] = [[0.0f64; 8]; 4];
            re.finish().store(&mut rh, &mut rl);
            im.finish().store(&mut ih, &mut il);
            row[c..c + w].copy_from_slice(&rh[..w]);
            row[st + c..st + c + w].copy_from_slice(&rl[..w]);
            row[2 * st + c..2 * st + c + w].copy_from_slice(&ih[..w]);
            row[3 * st + c..3 * st + c + w].copy_from_slice(&il[..w]);
        }
        c += 8;
    }
}

/// Deliberate breakage of `HessenbergCLu::factor_control`, for checks that must be able to fail: `SkipUpdate` leaves
/// the rows below the pivot rows out of the update of block nblocks / 2, and `NoPivot` makes no interchanges.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HessenbergControl {
    None,
    SkipUpdate,
    NoPivot,
}

struct Step {
    /// the rows of T at this step, in pivoted order: the first `w` are its pivot rows
    ids: Vec<usize>,
    /// the first pivot column and the number of them
    c0: usize,
    w: usize,
    /// ids.len() x w multipliers, row-major
    l: Vec<Cdd>,
    /// w x (n - c0), row-major
    u: Vec<Cdd>,
}

/// The LU of a block upper Hessenberg matrix with dense borders (see the module doc).
pub struct HessenbergCLu {
    n: usize,
    /// empty when the factors were not kept
    steps: Vec<Step>,
    keep: bool,
    ln_abs: f64,
    arg: f64,
}

/// `rows(g, [rh, rl, ih, il])` writes block row g of T into four row-major arrays, zeroed before the call
type Rows<'a> = dyn FnMut(usize, [&mut [f64]; 4]) -> Result<(), String> + 'a;

struct Factor<'a, 'b> {
    nb: usize,
    nblocks: usize,
    border: usize,
    rows: &'a mut Rows<'b>,
    keep: bool,
    control: HessenbergControl,
}

/// The rows of T held during the elimination, and the buffers that its steps reuse. In the steps, c0 is the first
/// pivot column and w the number of them. The first w active rows become the pivot rows.
#[derive(Default)]
struct Held {
    n: usize,
    st: usize,
    act: Vec<Vec<f64>>,
    /// the active rows' places in T
    ids: Vec<usize>,
    /// rows no longer needed, for their memory
    idle: Vec<Vec<f64>>,
    block: Vec<f64>,
    mults: Vec<Cdd>,
    pack: Vec<f64>,
}

impl Held {
    fn new(n: usize) -> Held {
        Held {
            n,
            st: n.div_ceil(8) * 8 + 8,
            ..Default::default()
        }
    }

    /// the row from j on whose entry in column col has the largest |Re| + |Im|
    #[inline(always)]
    fn pivot_row(&self, j: usize, col: usize) -> usize {
        let (mut p, mut best) = (j, -1.0f64);
        for (i, row) in self.act.iter().enumerate().skip(j) {
            let v = row[col].abs() + row[2 * self.st + col].abs();
            if v > best {
                best = v;
                p = i;
            }
        }
        p
    }

    /// factor the pivot columns in all rows, leaving the multipliers below the diagonal
    #[inline(always)]
    fn factor_columns<S: Simd>(&mut self, c0: usize, w: usize, interchange: bool) -> Result<(), String> {
        let st = self.st;
        for j in 0..w {
            let col = c0 + j;
            let p = if interchange { self.pivot_row(j, col) } else { j };
            self.act.swap(j, p);
            self.ids.swap(j, p);

            let u = get(&self.act[j], st, col);
            let mag = hypot(u.re.hi, u.im.hi);
            if !(mag > 0.0 && mag.is_finite() && u.re.lo.is_finite() && u.im.lo.is_finite()) {
                return Err(format!("singular or non-finite pivot at column {col} ({mag})"));
            }

            let rec = Recip::new(u);
            self.mults.clear();
            for row in self.act.iter_mut().skip(j + 1) {
                let t = rec.times(get(row, st, col));
                put(row, st, col, t);
                self.mults.push(t);
            }
            let (head, tail) = self.act.split_at_mut(j + 1);
            update::<S>(tail, &head[j..], &self.mults, st, col + 1, c0 + w, &mut self.pack);
        }
        Ok(())
    }

    /// bring the pivot rows up to date right of the pivot columns
    #[inline(always)]
    fn update_pivot_rows<S: Simd>(&mut self, c0: usize, w: usize) {
        let st = self.st;
        for i in 1..w {
            self.mults.clear();
            self.mults.extend((0..i).map(|k| get(&self.act[i], st, c0 + k)));
            let (head, tail) = self.act.split_at_mut(i);
            update::<S>(&mut tail[..1], head, &self.mults, st, c0 + w, self.n, &mut self.pack);
        }
    }

    /// bring the other rows up to date right of the pivot columns
    #[inline(always)]
    fn update_rows_below<S: Simd>(&mut self, c0: usize, w: usize) {
        if self.act.len() <= w {
            return;
        }
        let st = self.st;
        self.mults.clear();
        for row in self.act.iter().skip(w) {
            self.mults.extend((0..w).map(|k| get(row, st, c0 + k)));
        }
        let (head, tail) = self.act.split_at_mut(w);
        update::<S>(tail, head, &self.mults, st, c0 + w, self.n, &mut self.pack);
    }

    /// a copy of this step's factors
    fn step(&self, c0: usize, w: usize) -> Step {
        let st = self.st;
        let mut l = vec![Cdd::ZERO; self.act.len() * w];
        for (i, row) in self.act.iter().enumerate() {
            for k in 0..i.min(w) {
                l[i * w + k] = get(row, st, c0 + k);
            }
        }
        let u = self.act[..w]
            .iter()
            .flat_map(|row| (c0..self.n).map(move |j| get(row, st, j)))
            .collect();

        Step {
            ids: self.ids.clone(),
            c0,
            w,
            l,
            u,
        }
    }

    fn drop_pivot_rows(&mut self, w: usize) {
        self.idle.extend(self.act.drain(..w));
        self.ids.drain(..w);
    }
}

/// whether the permutation is odd, from the lengths of its cycles
fn is_odd(order: &[usize]) -> bool {
    let mut seen = vec![false; order.len()];
    let mut odd = false;
    for i in 0..order.len() {
        let (mut j, mut len) = (i, 0usize);
        while !seen[j] {
            seen[j] = true;
            j = order[j];
            len += 1;
        }
        odd ^= len > 0 && len & 1 == 0;
    }
    odd
}

impl Factor<'_, '_> {
    /// append block row g (g = nblocks: the border rows) to the held rows
    fn take(&mut self, g: usize, h: &mut Held) -> Result<(), String> {
        let n = h.n;
        let (count, first) = if g < self.nblocks {
            (self.nb, g.saturating_sub(1) * self.nb)
        } else {
            (self.border, 0)
        };
        let width = n - first;

        h.block.clear();
        h.block.resize(4 * count * width, 0.0);
        let (rh, rest) = h.block.split_at_mut(count * width);
        let (rl, rest) = rest.split_at_mut(count * width);
        let (ih, il) = rest.split_at_mut(count * width);
        (self.rows)(g, [rh, rl, ih, il])?;

        for q in 0..count {
            let mut row = h.idle.pop().unwrap_or_default();
            row.clear();
            row.resize(4 * h.st, 0.0);
            for part in 0..4 {
                let from = (part * count + q) * width;
                row[part * h.st + first..part * h.st + n].copy_from_slice(&h.block[from..from + width]);
            }
            h.act.push(row);
            h.ids.push(g * self.nb + q);
        }
        Ok(())
    }
}

impl Kernel for Factor<'_, '_> {
    type Output = Result<HessenbergCLu, String>;

    #[inline(always)]
    fn run<S: Simd>(mut self) -> Self::Output {
        let (nb, nblocks, border) = (self.nb, self.nblocks, self.border);
        let m = nb.checked_mul(nblocks).ok_or("HessenbergCLu: matrix too large")?;
        let n = m.checked_add(border).ok_or("HessenbergCLu: matrix too large")?;

        let mut h = Held::new(n);
        if nblocks > 0 {
            self.take(0, &mut h)?;
        }
        if border > 0 {
            self.take(nblocks, &mut h)?;
        }

        let mut out = HessenbergCLu {
            n,
            steps: Vec::new(),
            keep: self.keep,
            ln_abs: 0.0,
            arg: 0.0,
        };
        let mut order = vec![0usize; n];
        let steps = if nb == 0 { 0 } else { nblocks } + usize::from(border > 0);
        for b in 0..steps {
            let (c0, w) = if b < nblocks && nb > 0 {
                (b * nb, nb)
            } else {
                (m, border)
            };
            if b + 1 < nblocks && nb > 0 {
                self.take(b + 1, &mut h)?;
            }

            h.factor_columns::<S>(c0, w, self.control != HessenbergControl::NoPivot)?;
            h.update_pivot_rows::<S>(c0, w);
            if !(self.control == HessenbergControl::SkipUpdate && b == nblocks / 2) {
                h.update_rows_below::<S>(c0, w);
            }

            for j in 0..w {
                let u = get(&h.act[j], h.st, c0 + j);
                let (re, im) = (u.re.hi + u.re.lo, u.im.hi + u.im.lo);
                out.ln_abs += ln_f64(hypot(re, im));
                out.arg += atan2(im, re);
            }
            order[c0..c0 + w].copy_from_slice(&h.ids[..w]);
            if self.keep {
                out.steps.push(h.step(c0, w));
            }
            h.drop_pivot_rows(w);
        }

        if is_odd(&order) {
            out.arg += PI;
        }
        out.arg = out.arg.rem_euclid(2.0 * PI);
        if out.arg > PI {
            out.arg -= 2.0 * PI;
        }
        Ok(out)
    }
}

struct Solve<'a> {
    lu: &'a HessenbergCLu,
    y: Vec<Cdd>,
    transpose: bool,
}

impl Solve<'_> {
    /// x with T x = y: L first, in the order of the elimination, then U from the last step back
    #[inline(always)]
    fn solve(mut self) -> Vec<Cdd> {
        let (n, steps, y) = (self.lu.n, &self.lu.steps, &mut self.y);
        let mut out = vec![Cdd::ZERO; n];
        let mut v = Vec::new();
        for s in steps {
            let w = s.w;
            v.clear();
            v.extend(s.ids.iter().map(|&i| y[i]));
            for i in 1..v.len() {
                for k in 0..i.min(w) {
                    v[i] = v[i].sub(s.l[i * w + k].mul(v[k]));
                }
            }
            out[s.c0..s.c0 + w].copy_from_slice(&v[..w]);
            for (&i, &vi) in s.ids.iter().zip(&v).skip(w) {
                y[i] = vi;
            }
        }

        let mut x = vec![Cdd::ZERO; n];
        for s in steps.iter().rev() {
            let width = n - s.c0;
            for j in (0..s.w).rev() {
                let row = &s.u[j * width..(j + 1) * width];
                let mut a = out[s.c0 + j];
                for (&u, &xc) in row[j + 1..].iter().zip(&x[s.c0 + j + 1..]) {
                    a = a.sub(u.mul(xc));
                }
                x[s.c0 + j] = Recip::new(row[j]).times(a);
            }
        }
        x
    }

    /// x with T^T x = y: U^T first, in the order of the elimination, then L^T from the last step back
    #[inline(always)]
    fn solve_transposed(mut self) -> Vec<Cdd> {
        let (n, steps, y) = (self.lu.n, &self.lu.steps, &mut self.y);
        let mut out = vec![Cdd::ZERO; n];
        for s in steps {
            let width = n - s.c0;
            for j in 0..s.w {
                let row = &s.u[j * width..(j + 1) * width];
                let t = Recip::new(row[j]).times(y[s.c0 + j]);
                out[s.c0 + j] = t;
                for (yc, &u) in y[s.c0 + j + 1..].iter_mut().zip(&row[j + 1..]) {
                    *yc = yc.sub(u.mul(t));
                }
            }
        }

        let mut x = vec![Cdd::ZERO; n];
        let mut v = Vec::new();
        for s in steps.iter().rev() {
            let w = s.w;
            v.clear();
            v.extend_from_slice(&out[s.c0..s.c0 + w]);
            v.extend(s.ids[w..].iter().map(|&i| x[i]));
            for k in (0..w).rev() {
                for i in k + 1..v.len() {
                    v[k] = v[k].sub(s.l[i * w + k].mul(v[i]));
                }
            }
            for (&i, &vi) in s.ids.iter().zip(&v) {
                x[i] = vi;
            }
        }
        x
    }
}

impl Kernel for Solve<'_> {
    type Output = Vec<Cdd>;

    #[inline(always)]
    fn run<S: Simd>(self) -> Self::Output {
        if self.transpose {
            self.solve_transposed()
        } else {
            self.solve()
        }
    }
}

impl HessenbergCLu {
    /// Factor T of order n = nb nblocks + border (see the module doc).
    ///
    /// `rows(g, [rh, rl, ih, il])` writes block row g into four zeroed row-major arrays, the parts Re hi, Re lo, Im hi
    /// and Im lo:
    /// - for g < nblocks, nb rows by the columns (max(g, 1) - 1) nb .. n
    /// - for g = nblocks, asked for when border > 0, the border rows by all n columns
    ///
    /// It is called once a block row, in order, but for the border's, which comes right after block row 0.
    ///
    /// `keep` holds the factors for `solve`. Without them the memory is that of 2 nb + border rows.
    ///
    /// An error of `rows`, or a column without a finite nonzero pivot, is returned.
    pub fn factor<F>(nb: usize, nblocks: usize, border: usize, rows: F, keep: bool) -> Result<HessenbergCLu, String>
    where
        F: FnMut(usize, [&mut [f64]; 4]) -> Result<(), String>,
    {
        Self::factor_control(nb, nblocks, border, rows, keep, HessenbergControl::None)
    }

    /// `factor` with the breakage `control` selects (`HessenbergControl`)
    pub fn factor_control<F>(
        nb: usize,
        nblocks: usize,
        border: usize,
        mut rows: F,
        keep: bool,
        control: HessenbergControl,
    ) -> Result<HessenbergCLu, String>
    where
        F: FnMut(usize, [&mut [f64]; 4]) -> Result<(), String>,
    {
        simd::dispatch(Factor {
            nb,
            nblocks,
            border,
            rows: &mut rows,
            keep,
            control,
        })
    }

    /// the order n of T
    pub fn n(&self) -> usize {
        self.n
    }

    /// (ln|det T|, arg det T in (-pi, pi]): the f64 sums of ln|u| and arg u over the pivots rounded to f64, in
    /// elimination order, plus pi for an odd row order
    pub fn logdet(&self) -> (f64, f64) {
        (self.ln_abs, self.arg)
    }

    /// Replace b, its parts Re hi, Re lo, Im hi and Im lo of length n, by x with T x = b, or T^T x = b (no
    /// conjugation) when transpose. An error if the factors were not kept or a part has another length.
    pub fn solve(&self, b: [&mut [f64]; 4], transpose: bool) -> Result<(), String> {
        if !self.keep {
            return Err("HessenbergCLu: factored without keep".into());
        }
        let [rh, rl, ih, il] = b;
        if [rh.len(), rl.len(), ih.len(), il.len()] != [self.n; 4] {
            return Err(format!("HessenbergCLu: b must have {} entries a part", self.n));
        }
        let y = (0..self.n)
            .map(|i| Cdd {
                re: DD { hi: rh[i], lo: rl[i] },
                im: DD { hi: ih[i], lo: il[i] },
            })
            .collect();
        let x = simd::dispatch(Solve { lu: self, y, transpose });
        for (i, v) in x.into_iter().enumerate() {
            rh[i] = v.re.hi;
            rl[i] = v.re.lo;
            ih[i] = v.im.hi;
            il[i] = v.im.lo;
        }
        Ok(())
    }
}
