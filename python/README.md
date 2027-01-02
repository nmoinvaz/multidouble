# multidouble for Python

Double-double arithmetic on numpy arrays, backed by the Rust crate [multidouble](https://github.com/nmoinvaz/multidouble).
A double-double array is a pair of float64 arrays `(hi, lo)` whose elementwise sum `hi + lo` carries about 32
significant digits.

```python
import numpy as np
import multidouble as md

ah, al = np.array([1.0, 2.0]), np.zeros(2)
bh, bl = np.array([3.0, 3.0]), np.zeros(2)
qh, ql = md.div(ah, al, bh, bl)          # 1/3 and 2/3 to about 32 digits
xh, xl = md.dd_solve(np.eye(2) * 2, np.zeros((2, 2)), qh, ql)
print(md.isa())                           # the SIMD backend in use, detected at run time
```

The same with `DDArray`, which holds both parts and has numpy's operators:

```python
a = md.DDArray([[2.0, 1.0], [1.0, 3.0]])
b = a / 3                                 # broadcasts with arrays and numbers
x = b.solve(md.DDArray([1.0, 2.0]))
print((b @ x - [1.0, 2.0]).hi)            # zero to about 32 digits
```

- `DDArray(hi, lo=None)`: an array of double-double numbers of any shape, the exact sums of two float64 arrays. `+`,
  `-`, `*`, `/`, `@`, comparisons, slices, `.T`, `reshape`, `sum(axis)`, `cumsum(axis)`, `cumprod(axis)`,
  `cummax(axis)`, `solve(b)`, `exp()`, `log()`, `sin()`, `cos()`, `sinh()`, `cosh()`, `DDArray.maximum(a, b)`,
  `DDArray.concatenate(arrays, axis)` and `DDArray.eye(n)`. `@` takes their default mode, and `a.matmul(b, fast=True)`
  the faster one. Only `to_float64()` and `float` round: numpy's own functions raise `TypeError` on a `DDArray`, as do
  operands with digits that float64 does not hold.
- `add`, `sub`, `mul`, `div(ah, al, bh, bl)`: elementwise, any length, 8 lanes at a time on the best SIMD backend the
  CPU has (AVX-512, AVX2, SSE2, NEON or plain), bitwise the same results on every backend; `dd_op(op, ...)` with op 0
  add, 1 mul, 2 div, 3 sub.
- `fast_div(ah, al, bh, bl)`: elementwise division by two quotients where `div` takes three, in about a quarter of
  the time. Within 15 2^-106 + 56 2^-159 relative for normalized pairs (|lo| at most half an ulp of hi, as every
  result here is), a finite nonzero divisor and no underflow or overflow.
- `dd_dot(xh, xl, yh, yl, fast=False)`: a dot product in double-double, 8 lanes at a time, barring underflow and
  overflow; returns (hi, lo) as floats. By default it keeps every product's parts and rounds the sum, to within
  about 2^-142 sum |x_i y_i| for normalized pairs, once to double-double: hi the float nearest it, lo the float
  nearest the rest. Next to a tie, `hi + lo` can then round to hi's neighbor: `DDArray` normalizes such a pair. With
  `fast=True`, in about 40% of the time, the lanes and then their sums in double-double:
  random terms err by at most about (min(n, 64) / 8 + 13 + n^3 2^-71 / 3) 2^-106 of sum |x_i y_i|, the last term below
  1 up to n = 2^24. Chosen terms err by more, such as 31 2^-106 for 64 terms.
- `dd_matvec(Ah, Al, vh, vl, fast=False)`: A v in double-double, A as (n, m) row-major hi and lo arrays, each row
  of the result a `dd_dot` with the same `fast`.
- `dd_matmul(Ah, Al, Bh, Bl, fast=False)`: A B in double-double, A as (n, m) and B as (m, k) hi and lo arrays. By
  default each entry is its sum rounded once to double-double, as `dd_dot` rounds. From n, m and k of 128 up (and m up
  to 3872) the sums come by Ozaki scheme II, within about 2^-174.7 sum_l |a_il b_lj| before the rounding: at n = 512 in
  about two thirds of the time of `dd_dot`'s sums on an M5. Other products take `dd_dot`'s sums, column j bitwise
  `dd_matvec(A, B[:, j])`. The two give the same entries except within about 2^-142 sum_l |a_il b_lj| of a midpoint of
  the rounding. With `fast=True` each entry is a `dd_dot` with `fast=True`, column j bitwise `dd_matvec(A, B[:, j],
  fast=True)`, in about 65% of the default's time at n = 256 on an M5.
- `dd_dot_bound(n, fast=False)`, `dd_matvec_bound(m, fast=False)`, `dd_matmul_bound(n, m, k, fast=False)`: proved bounds
  on these errors, as a float c, rounded up, with |computed - exact| <= c sum |x_i y_i| in each entry. They hold barring
  underflow and overflow, for parts with |lo| <= 2^-53 |hi|, as normalized pairs and these functions' results have. By
  default c is 2^-106 (1 + 2^-37). With `fast=True` it grows from 6 2^-106 at one term to 86 2^-106 at 64, and stays at or
  below 88 2^-106 up to 2^24. They raise `ValueError` past the lengths that the proofs cover. The proofs are checked
  by Lean 4, in `paper/lean/ExpansionBounds` of the repository (`FastDotBound.lean`, `ExactDotBound.lean`, and
  `OzakiDDRound.lean` for the default `dd_matmul` from n, m and k of 128 up, proved in steps).
- `qd_matmul(a0, a1, a2, a3, b0, b1, b2, b3)`: A B in quad-double, A as four (n, m) and B as four (m, k) part arrays,
  the parts of an entry normalized. From n, m and k of 16 up (and m up to 512) the sums come by Ozaki scheme II, within
  about 2^-205.8 sum_l |a_il b_lj|. It and `dd_matmul` release the GIL, so products on several Python threads run at
  the same time.
- `dd_horner(ch, cl, a)`: sum_k c_k a^k by Horner's rule in double-double at a float a, the coefficients c_0, ..., c_N
  as sequences of N + 1 hi and lo arrays of one length n or as (N + 1, n) arrays, each step `dd_add(c_k, dd_scale(p,
  a))` bit for bit, 8 values at a time; returns the (hi, lo) arrays of the n sums. Float64 powers a**k would carry
  about 2^-53 of each term unless a is a power of two.
- `dd_solve(Ah, Al, bh, bl, max_steps=10)`: x with A x = b by LU with partial pivoting, A as (n, n) row-major hi and lo
  arrays, refined with b - A x in quad-double as `dd_inv` refines each column: x is A^-1 b rounded to double-double
  after two steps at cond(A) = 10^3 or 10^17, where the LU alone (`max_steps=0`) errs by about cond(A) 2^-104.
  `DDLu(Ah, Al, par=False)` factors A once (each entry the exact sum of its two parts), and `DDLu.factor_f64(a)` factors
  a float64 matrix in f64 (lo = 0), the preconditioner of a mixed-precision solve. Their `solve(bh, bl,
  transpose=False, par=False)` solves A x = b (or A^T x = b) in double-double for b of shape (n,) or (n, k), k
  right-hand sides eight to a lane vector, each column bitwise its own solve. With the factors of `DDLu(Ah, Al)`,
  normalized parts and `transpose=False` it gives the bits of `dd_solve` with `max_steps=0`. Both raise `ValueError`
  for a singular A and for entries that are not finite.
- `qd_solve(a0, a1, a2, a3, b0, b1, b2, b3, max_steps=10)`: x with A x = b by LU with partial pivoting in quad-double,
  A as four (n, n) part arrays and b as four part arrays of shape (n,) or (n, k) (k right-hand sides), each entry the
  exact sum of its parts in any order; returns the four parts of x, of b's shape. With `max_steps=10` (the default)
  each column is refined with b - A x in octo-double, to x rounded to quad-double after two steps at cond(A) = 10^31,
  where the LU alone (`max_steps=0`) errs by about cond(A) 2^-209. `QDLu(a0, a1, a2, a3)` factors A once, and its
  `solve(b0, b1, b2, b3, transpose=False)` gives the bits of `qd_solve` with `max_steps=0` (or solves A^T x = b)
  without factoring again. Both raise `ValueError` for a singular A and for entries that are not finite.
- `dd_logdet(Ah, Al, par=False, control="none")`, `qd_logdet(a0, a1, a2, a3, par=False, control="none")`: the sign and ln|det A| of a real square
  matrix by the LU of `dd_solve` or `qd_solve`, returned with the smallest and largest pivot magnitude as four floats
  `(sign, logabsdet, min_pivot, max_pivot)`. A float64 matrix `a` is `(a, zeros)` or `(a, zeros, zeros, zeros)`. The
  factors are those of a matrix within about n 2^-106 |L| |U| of A (n 2^-209 in quad-double), so the sign is that of
  det A unless A is that close to a singular matrix, against n 2^-53 |L| |U| for numpy's float64 `slogdet`. ln|det A|
  is a float64 sum of the ln|u_kk|. `par=True` updates the trailing columns on rayon's threads (`RAYON_NUM_THREADS`
  sets how many), with the same bits. `control` breaks the LU for tests' controls: `"no_pivot"` (no row interchanges),
  `"no_swap_sign"` (the sign without its flip per interchange) and, for `qd_logdet`, `"update_dd"` (every trailing
  update rounded to double-double). Both raise `ValueError` for a singular A (an exactly zero pivot), for entries that
  are not finite and for an unknown control.
- `HessenbergCLu(rows, nb, nblocks, border=0, keep=True, control="none")`: the LU with partial pivoting of a complex
  double-double matrix of order nb nblocks + border, zero below its first block subdiagonal (blocks of nb) apart from
  its last `border` rows and columns. `rows(g)` returns block row g as four 2-D float64 arrays (Re hi, Re lo, Im hi,
  Im lo): for g < nblocks, nb rows by the columns (max(g, 1) - 1) nb to n; for g = nblocks, asked for when
  `border > 0`, the border rows by all n columns. Only 2 nb + border rows are held while factoring. `.logdet()` gives
  `(ln|det|, arg det)`, and with `keep` `.solve(brh, brl, bih, bil, transpose=False)` the four parts of x. `control`
  breaks the elimination for tests' controls: `"skip_update"` or `"no_pivot"`. Raises `ValueError` for a block row of
  another shape, a singular or non-finite pivot and an unknown control.
- `ruiz_pow2(a, iters=40)`: integer row and column scalings r, c by Ruiz's iteration in the max norm, powers of two
  chosen without libm (np.frexp), so that diag(2^r) A diag(2^c) has max norm in [1/2, 2) in every nonzero row and
  column; `scale_pow2(r, c, *parts)` applies them to every part of a matrix exactly (raising `ValueError` where an
  entry would overflow or lose bits). Before `dd_logdet` or `qd_logdet` of the scaled matrix S,
  ln|det A| = ln|det S| - (sum r + sum c) ln 2.
- `qd_add_dd(z0, z1, z2, z3, dh, dl)`: a quad-double array (four float64 arrays, each element the exact sum of its
  parts in any order) plus a double-double one, elementwise in quad-double; returns the four parts of the sum.
- `qd_axpy(a, x0, x1, x2, x3, y0, y1, y2, y3)`: y + a x for quad-double arrays x and y (normalized parts) and a
  float a, elementwise in quad-double; returns the four parts.
- `qd_add`, `qd_sub`, `qd_mul`, `qd_div(a0, a1, a2, a3, b0, b1, b2, b3)`: elementwise quad-double operations, each
  element's four parts in any order (renormalized first), 8 elements at a time on the best SIMD backend and bitwise
  the same per element on every backend; `qd_op(op, ...)` with op 0 add, 1 mul, 2 div, 3 sub. Multiply and divide
  are the crate's `accurate_mul` and `accurate_div`, within 8 u⁴ and 16 u⁴ where the default `*` and `/` take 16 u⁴
  and 32 u⁴. Each returns the four normalized parts.
- `od_solve(a0, ..., a7, b0, ..., b7)`: x with A x = b by LU with partial pivoting in octo-double (eight parts,
  about 126 digits), A as eight (n, n) part arrays and b as eight of shape (n,) or (n, k), each entry the exact sum of
  its parts in any order; returns the eight parts of x, to about cond(A) 2^-418. `ODLu(a0, ..., a7)` keeps the factors for several solves, `solve(b0, ..., b7,
  transpose=False)`.
- `od_solve_mixed(a0, ..., a7, b0, ..., b7, max_steps=10)`: x with A x = b in octo-double, A and b as `od_solve` takes
  them, by a quad-double LU of A refined in octo-double. A well-conditioned solve takes two steps and about a third of
  `od_solve`'s time, and errs less: about 10^-131 against 10^-129. It gives `od_solve`'s x instead, at about a third
  more time, where A is singular once rounded to quad-double, where the first correction is not finite or the second
  does not contract, or where, from the second step on, the last two corrections predict x still above `od_solve`'s
  accuracy after `max_steps` (on the tests' systems, from cond(A) of about 10^60). So `max_steps=1` falls back only on
  a first correction that is not finite, and `max_steps=0` gives the quad-double LU's x wherever that LU factors.
  After two steps, a correction that does not contract ends the refinement and keeps x. Once a column of b falls back,
  the columns after it take `od_solve`'s solve at once. Each column's refinement costs about 1.8 times a solve with
  `od_solve`'s factors, so past about 15 right-hand sides `od_solve` takes less time. `ODMixedLu(a0, ..., a7)` keeps
  the factors for several solves, `solve(b0, ..., b7, transpose=False, max_steps=10)`; a column of A^T x = b costs
  about what `ODLu`'s does.
- `od_add_dd(z0, ..., z7, dh, dl)`: an octo-double array (eight float64 arrays, each element the exact sum of its
  parts in any order) plus a double-double one, elementwise in octo-double; returns the eight parts of the sum.
- `od_axpy(a, x0, ..., x7, y0, ..., y7)`: y + a x for octo-double arrays x and y (normalized parts) and a float a,
  elementwise in octo-double; returns the eight parts.
- `dd_inv(a, max_steps=10)`: A^-1 by the LU of `dd_solve`, refined with I - A X in quad-double; a is a float64 array
  or a `(hi, lo)` tuple. Each step multiplies the error by about cond(A) 2^-104, so the result is A^-1 rounded to
  double-double after two or three steps at cond(A) = 10^17 and after about ln 2^-104 / ln(cond(A) 2^-104) steps in
  general, nine at 10^28. Returns `InvResult(x, steps, converged, correction)`, x a `(hi, lo)` pair; `converged` is
  false where `max_steps` ran out first.
- `dd_lstsq(a, b, cov=True, max_steps=10)`: the least-squares solution by Householder QR in double-double, refined on
  the augmented system with quad-double residuals (Björck), and with `cov` (A^T A)^-1 by column from the same refined
  solve, the matrix a standard error needs. Returns `LstsqResult(x, resid, r, cov, steps, converged, correction)`, the
  arrays as `(hi, lo)` pairs; R is as factored, its diagonal of either sign.
- `dd_eigh(a, max_sweeps=60)`: the eigenvalues (ascending) and eigenvectors (columns, each with its largest entry
  positive) of the symmetric matrix of a's lower triangle, by cyclic Jacobi in double-double, each eigenvalue the
  quad-double Rayleigh quotient of its eigenvector, so that small eigenvalues keep their relative accuracy. Returns
  `EighResult(w, v, sweeps, converged)`.
- `dd_inv`, `dd_lstsq` and `dd_eigh` run serially in one fixed order, so they give the same bits on every machine and
  backend. A tuple argument is always a `(hi, lo)` pair, so pass a matrix as a list or an array, not as a tuple of
  rows. Each takes `control`, a deliberate breakage for tests' controls (`"resid_dd"`, `"tau_sign"`, `"skip_pair"`).
  Each raises `ValueError` for a wrong shape, an entry that is not finite or a result that overflows; `dd_inv` also for
  a singular A and `dd_lstsq` for dependent columns, while `dd_eigh` returns the eigensystem of a singular matrix.
- The array arguments of the functions above may be any arrays or sequences of real numbers, strided, in Fortran order
  or of another numeric dtype. Each is converted to a C-contiguous float64 array (`np.ascontiguousarray`), and one that
  is already so is passed on without a copy. Complex, string, `None` and masked inputs raise `TypeError`.
- In numpy (plain float64 expressions): `two_sum`, `two_prod` (Dekker), `dd_add`, `dd_scale` (times an f64),
  `dd_axpy` (y + a x), `dd_norm` (max |hi + lo|).
- From and to mpmath numbers (needs mpmath): `parts_from_mp(v, n)`, the n part arrays of the greedy expansion, each
  part the float64 nearest to what the parts before leave, the remainders formed exactly whatever the working
  precision; `dd_from_mp`, `qd_from_mp` and `od_from_mp` with 2, 4 and 8 parts; `mp_from_parts(*parts)`, their exact
  sums.
- `gcr(apply, precond, bh, bl)`: x with A x = b in double-double by right-preconditioned GMRES in its GCR form, given
  `apply(uh, ul)`, the product A u in double-double, and `precond(rh, rl)`, an approximate solve such as an f64 LU of
  A: the refinement of a mixed-precision solve to double-double accuracy (`coef="f64"` keeps the coefficients in
  float64, which is cheaper and stalls near float64 accuracy, enough inside a Newton iteration).

## Elementary functions

`exp()`, `log()`, `sin()`, `cos()`, `sinh()` and `cosh()` of a `DDArray` work elementwise on any shape, 8 numbers at a
time, and give the bits of the Rust crate's functions on every backend:

```python
x = md.DDArray([0.5, 1e-10]) / 3
print((x.sinh() / x - 1).hi)              # 4.636e-03 and 1.852e-22, near x^2/6: sinh keeps its digits near 0
```

Each result is within c 2^-106 |f(x)| + e of the exact f(x):

| Function | Range of x | c | e | Outside the range | Proof |
|---|---|---|---|---|---|
| `exp` | -745.2 to 709.78 | 5.465 | 2^-1073 | 0 below, inf above | Proposition 44 of the paper, checked by Lean 4 (`DDSpec.lean`) |
| `log` | every positive finite x | 15.351 | 2^-1071 | -inf at 0, NaN below | as `exp` |
| `sin`, `cos` | hi from -2^52 to 2^52 | 7.85 | 2^-1163 | NaN | Theorem 35 of the paper, checked by Lean 4 (`DDTrig2.lean`), barring underflow inside |
| `sinh` | -710.47 to 710.47 | 9.83 | 0 | inf of x's sign | the crate's `src/explog/hyperbolic.rs`, checked by Lean 4 (`DDHyp2.lean`) |
| `cosh` | -710.47 to 710.47 | 8.96 | 0 | inf | as `sinh` |

- All the bounds are proved. Those of `sinh` and `cosh`, from `exp`'s and the published bounds of the double-double
  operations, are not in [the paper](https://github.com/nmoinvaz/multidouble/blob/main/paper/expansion-error-bounds.pdf).
  The Lean files are in `paper/lean/ExpansionBounds` of the repository.
- `exp` has full precision down to x = -672. Below, its low part falls under float64's range and the term e is the
  larger one: at x = -700 about 63 bits are left, and at -745 none.
- `sin` and `cos` keep the bound next to the multiples of pi, and `sinh` and `log` next to their zeros.
- `sinh(-x)` is `-sinh(x)` and `cosh(-x)` is `cosh(x)` to the last bit.
- NaN gives NaN, and an infinite x gives NaN for `sin` and `cos`. No warning is given.

## Build and test

Needs a Rust toolchain (1.89 or later).

```sh
pip install ./python                    # from the repository root, builds with maturin
pip install pytest mpmath && pytest python/tests
```

The tests compare every operation with exact rational arithmetic (`fractions.Fraction`) or with mpmath at more digits
than the result holds, and contain controls that feed the same checks a wrong result.
