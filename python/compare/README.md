# Comparison with other Python libraries

`compare.py` times multidouble against other Python libraries of extended precision and measures each one's error. It
is not part of the package or of CI.

## Run

From the repository root:

```sh
pip install "./python[compare]"
python python/compare/compare.py > results.md
```

This builds multidouble from source, which needs a Rust toolchain, 1.89 or later (see
[Build and test](../README.md#build-and-test)).

The `compare` extra installs mpmath, python-flint, gmpy2, flamp, xprec and numpy-quaddtype. xprec builds from source
and needs a C compiler. numpy-quaddtype 1.1 needs Python 3.12 and numpy 2.5.3 or later. python-flint is required, as
it gives the reference values. Any other library that does not import is listed as skipped.

With numpy 2.5, importing xprec 1.4.7 makes a later `import numpy.ma` fail in `np.finfo(ddouble)`, so the script
imports `numpy.ma` before xprec.

| Option | Default | Effect |
|---|---|---|
| `--sections` | all | `elementwise`, `dot`, `matmul`, `solve`, `horner`, comma-separated |
| `--repeat` | 5 | runs per measurement at least, unless they would pass `--max-seconds`; the minimum is reported |
| `--min-seconds` | 0.5 | time per measurement at least, in runs, unless they would pass `--max-seconds` |
| `--max-seconds` | 60 | no further run once the fastest so far says it would pass this (the first always runs); skip a size extrapolated to take longer |
| `--quick` | off | small sizes, for a smoke test |

A full run takes about 8 minutes on the machine below, most of it in the solves.

## Method

- Inputs: one seed for all libraries. Each value is exact at the precision compared: a multiple of a power of two with
  106 bits for double-double, 212 for quad-double and 424 for octo-double. numpy float64 gets the leading part only, and
  numpy longdouble the value rounded to its significand (53 bits on the M5), so their errors include the inputs'
  rounding. The elementwise quad-double inputs are renormalized first, untimed, as quad-double arithmetic returns its
  results, each part at most half an ulp of the one before.
- Precision: mpmath, gmpy2, flamp and python-flint run at 106, 212 or 424 bits. xprec is double-double.
  numpy-quaddtype is IEEE binary128, 113 bits.
- Time: the minimum over at least 5 runs and 0.5 s, on one thread: `VECLIB_MAXIMUM_THREADS=1` and the like for BLAS,
  `set_num_threads(1)` for numpy-quaddtype's QuadBLAS. No run is added once the fastest so far says it would take the
  measurement past `--max-seconds`, so a slow call runs fewer times; the first always runs. The multidouble functions
  timed here are serial. Converting the inputs to each library's format is not timed.
- Error: against python-flint's Arb at 1024 bits. Elementwise: max |x - ref| / |ref| over the first 4096 elements.
  Dot product: |s - ref| / |ref|. Matrix and vector results: max |x - ref| / max |ref|. The dot product, matrix
  multiply and solves also give the floor: the error of the exact result rounded to the result's parts, each the float
  nearest the rest.
- Controls: in each section the multidouble result rounded to float64 must measure an error above 2^-60, and every
  reference must have a relative radius below 2^-500, or the script exits.
- A time in parentheses is extrapolated from the largest measured size as n^3. It is not measured, as it would take
  longer than `--max-seconds`.

What each row runs:

| Row | Call |
|---|---|
| multidouble solve, 106 and 212 bits | `dd_solve`, `qd_solve`: the LU, then refinement with each residual in quad-double or octo-double, at most 10 steps (the default) |
| multidouble LU alone | `dd_solve`, `qd_solve` with `max_steps=0`: the LU's solution, unrefined; at 424 bits `od_solve`, the octo-double LU |
| multidouble solve, 424 bits | `od_solve_mixed`: a quad-double LU of A rounded to quad-double, then refinement with each residual in octo-double, at most 10 steps (the default) |
| multidouble fast_div | `fast_div`: double-double division by two quotients, where `div` takes three |
| multidouble dot, matmul | `dd_dot`, `dd_matmul`: every product's parts kept and the sum rounded once to double-double (the default); `dd_matmul` with n, m and k of at least 128 and m at most 3872 forms its sums by Ozaki scheme II, within about 2^-174.7 of the products' magnitudes summed, before the rounding; an entry whose bound could be larger, or that cancels to exactly zero, takes `dd_dot`'s sum instead |
| multidouble fast dot, matmul | `dd_dot`, `dd_matmul` with `fast=True`: each product's low parts summed in float64, the lanes' sums added in double-double |
| mpmath, gmpy2, python-flint elementwise | numpy object arrays of their scalars, 10^5 elements instead of 10^6 |
| xprec dot, matmul | `np.dot`, `np.matmul` on `ddouble` arrays |
| numpy-quaddtype dot | `np.matmul` of two vectors; `np.dot` raises for this dtype |
| mpmath fdot | `mpmath.fdot`: exact products, summed and rounded once |
| gmpy2 fsum of products | `gmpy2.fsum(x * y)` on object arrays, the products rounded, the sum correctly rounded |
| python-flint arb_mat | `arb_mat` products, (1, n) by (n, 1) for the dot product |
| gmpy2 object matmul | `np.matmul` on object arrays of `mpfr`, as flamp does |
| xprec QR | `xprec.linalg.qr`, Q^T b from its reflectors and a back substitution; xprec has no solve |
| mpmath lu_solve | `mpmath.lu_solve`, which works at `mp.prec + 10` bits and returns x with those 10 guard bits, unrounded |
| flamp lu_solve | `flamp.lu_solve` on object arrays of `mpfr` |
| python-flint approx | `arb_mat.solve(algorithm="approx")`: floating point, no error bound |
| python-flint certified | `arb_mat.solve()`: ball arithmetic, with an error bound |
| numpy polyval | `np.polynomial.polynomial.polyval(a, C)`, a column of C per polynomial |
| xprec, numpy-quaddtype Horner | `p = p * a + c[k]` on whole arrays |

## Results

Measured on 2026-12-10 with multidouble 7.2.0, every section in one run, at 1-minute load averages of 2.0 to 2.3;
the loads are given below each section's tables. An earlier session saw the libraries driven element by element from
Python vary by up to 24% between runs at load 3 to 4. So compare libraries within a section, and read a difference under
10% between compiled routines, or under 25% for those driven from Python, as a tie.

### Environment

| Item | Value |
|---|---|
| CPU | Apple M5 (arm64) |
| OS | macOS-27.0.1-arm64-arm-64bit-Mach-O |
| Python | 3.14.7 |
| multidouble backend | neon |
| multidouble | 7.2.0 |
| numpy | 2.5.5 |
| xprec | 1.4.7 |
| numpy-quaddtype | 1.1.0 |
| mpmath | 1.4.1 |
| gmpy2 | 2.3.2 |
| python-flint | 0.9.0 |
| flamp | 1.0.1 |
| mpmath backend | gmpy |
| numpy longdouble | 53-bit significand, 64-bit storage |
| Load average at start | 2.1 3.3 6.0 |

One thread for every library. Each time is the minimum over at least 5 runs and 0.5 s, but no run is added once the
fastest so far says it would take the measurement past 60 s; the first always runs.

### Elementwise add, mul and div

| Library | Bits | n | add ns | mul ns | div ns | add err | mul err | div err |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| multidouble | 106 | 1e6 | 0.592 | 0.392 | 2.57 | 1.4e-32 | 2.8e-32 | 1.8e-32 |
| multidouble fast_div | 106 | 1e6 |  |  | 0.669 |  |  | 5.3e-32 |
| numpy float64 | 53 | 1e6 | 0.191 | 0.191 | 0.191 | 6.7e-14 | 2.3e-16 | 2.5e-16 |
| numpy longdouble | 53 | 1e6 | 0.236 | 0.236 | 0.241 | 6.7e-14 | 2.3e-16 | 2.5e-16 |
| xprec ddouble | 106 | 1e6 | 1.16 | 0.467 | 0.853 | 1.4e-32 | 2.9e-32 | 5.3e-32 |
| numpy-quaddtype | 113 | 1e6 | 8.59 | 7.91 | 16.3 | 9.3e-35 | 9.5e-35 | 9.4e-35 |
| mpmath | 106 | 1e5 | 435 | 349 | 492 | 1.2e-32 | 1.2e-32 | 1.2e-32 |
| gmpy2 | 106 | 1e5 | 41.1 | 31.5 | 49.3 | 1.2e-32 | 1.2e-32 | 1.2e-32 |
| python-flint arb | 106 | 1e5 | 33.9 | 15.7 | 43.2 | 2.3e-32 | 2.4e-32 | 2.4e-32 |
| multidouble QD | 212 | 1e6 | 7.23 | 10 | 48.3 | 1.9e-65 | 1.9e-65 | 3.1e-65 |
| mpmath | 212 | 1e5 | 428 | 348 | 528 | 1.5e-64 | 1.5e-64 | 1.5e-64 |
| gmpy2 | 212 | 1e5 | 49.8 | 45.3 | 78.7 | 1.5e-64 | 1.5e-64 | 1.5e-64 |
| python-flint arb | 212 | 1e5 | 43.3 | 27.8 | 70.1 | 2.8e-64 | 3.0e-64 | 3.0e-64 |

Time per element. Error: max |x - ref| / |ref| over the first 4096 elements. Control: multidouble div rounded to float64
measures 1.1e-16. Control: multidouble QD div rounded to float64 measures 1.1e-16.

Load average (1, 5, 15 min) before this section: 2.1 3.3 6.0; after: 2.0 3.2 5.9.

### Dot product, n = 1e6

| Library | Bits | ns per element | ms | error |
|---|--:|--:|--:|--:|
| multidouble | 106 | 1.39 | 1.39 | 1.5e-34 |
| multidouble fast | 106 | 0.497 | 0.497 | 5.9e-32 |
| numpy float64 | 53 | 0.0389 | 0.0389 | 1.5e-15 |
| xprec ddouble | 106 | 5.6 | 5.6 | 7.9e-32 |
| numpy-quaddtype | 113 | 14.3 | 14.3 | 7.2e-33 |
| mpmath fdot | 106 | 217 | 217 | 3.8e-33 |
| gmpy2 fsum of products | 106 | 56.6 | 56.6 | 3.8e-33 |
| python-flint arb_mat | 106 | 5.59 | 5.59 | 1.2e-32 |

Error: |s - ref| / |ref|. The sum's condition number sum |x_i y_i| / |sum x_i y_i| is 2500. Floor: the exact sum rounded
to double-double, each part the float nearest the rest, errs 1.5e-34; multidouble's sum is that rounding, and
multidouble fast's is not. Control: multidouble's dot rounded to float64 measures 2.8e-17.

Load average (1, 5, 15 min) before this section: 2.0 3.2 5.9; after: 2.0 3.1 5.9.

### Matrix multiply

| Library | Bits | 64 ms | 128 ms | 256 ms | 64 err | 128 err | 256 err |
|---|--:|--:|--:|--:|--:|--:|--:|
| multidouble | 106 | 0.387 | 2.94 | 19.8 | 4.7e-33 | 3.5e-33 | 4.4e-33 |
| multidouble fast | 106 | 0.308 | 1.81 | 11.5 | 1.9e-32 | 1.9e-32 | 2.2e-32 |
| numpy float64 | 53 | 0.00221 | 0.0101 | 0.0789 | 5.2e-16 | 7.0e-16 | 1.2e-15 |
| xprec ddouble | 106 | 1.26 | 10.9 | 91.2 | 4.4e-32 | 7.3e-32 | 8.2e-32 |
| numpy-quaddtype | 113 | 3.73 | 29.9 | 238 | 3.8e-34 | 6.3e-34 | 5.3e-34 |
| mpmath matrix | 106 | 85.1 | 706 | 5,840 | 1.0e-32 | 7.0e-33 | 8.9e-33 |
| gmpy2 object matmul | 106 | 13.8 | 122 | 1,002 | 5.4e-32 | 9.1e-32 | 1.4e-31 |
| python-flint arb_mat | 106 | 0.524 | 3.52 | 24.7 | 1.3e-32 | 1.4e-32 | 1.8e-32 |

Error: max |C - ref| / max |ref|. A time in parentheses is extrapolated from the largest measured size as n^3, not
measured, as it would pass 60 s. Floor: A B rounded to double-double entrywise, each part the float nearest the rest,
errs 4.7e-33 at n = 64, 3.5e-33 at n = 128, 4.4e-33 at n = 256; multidouble's product is that rounding in every entry,
and multidouble fast's in 467 of 4096 entries at n = 64, 1875 of 16384 entries at n = 128, 7418 of 65536 entries at n =
256. Control: multidouble at n = 256 rounded to float64 measures 7.9e-17.

Load average (1, 5, 15 min) before this section: 2.0 3.1 5.9; after: 2.2 3.0 5.7.

### Linear solve

Random normal A and b; cond(A) in the 2-norm: 465 at n = 100, 876 at n = 200, 1028 at n = 500.

#### 106 bits

| Library | Bits | 100 ms | 200 ms | 500 ms | 100 err | 200 err | 500 err |
|---|--:|--:|--:|--:|--:|--:|--:|
| multidouble | 106 | 0.385 | 2.22 | 29.1 | 1.7e-33 | 3.0e-33 | 2.3e-33 |
| multidouble LU alone | 106 | 0.275 | 1.81 | 26.4 | 1.2e-30 | 1.3e-30 | 4.1e-30 |
| numpy float64 | 53 | 0.0384 | 0.115 | 0.953 | 2.0e-14 | 3.4e-14 | 6.2e-14 |
| xprec QR | 106 | 2.5 | 18.3 | 281 | 8.0e-31 | 9.4e-31 | 1.9e-30 |
| mpmath lu_solve | 106 | 615 | 4,809 | (75,147) | 3.3e-33 | 1.4e-33 |  |
| flamp lu_solve | 106 | 80.2 | 610 | 9,663 | 8.1e-31 | 5.0e-30 | 6.4e-30 |
| python-flint approx | 106 | 2.41 | 16.1 | 142 | 1.2e-30 | 2.4e-30 | 1.1e-30 |
| python-flint certified | 106 | 11.4 | 75.1 | 761 | 4.8e-32 | 6.3e-32 | 9.0e-32 |

Floor: A^-1 b rounded to 2 parts, each the float nearest the rest, errs 1.7e-33 at n = 100, 3.0e-33 at n = 200, 2.3e-33
at n = 500; multidouble's x is that rounding in every entry, and the LU alone in 0 of 500 at n = 500. mpmath's lu_solve
keeps its guard bits: its x carries up to 116 significand bits at 106. Rounded to 106 bits it errs 6.6e-33 at n = 100,
7.2e-33 at n = 200. Control: multidouble at n = 500 rounded to float64 measures 6.4e-17.

#### 212 bits

| Library | Bits | 100 ms | 200 ms | 500 ms | 100 err | 200 err | 500 err |
|---|--:|--:|--:|--:|--:|--:|--:|
| multidouble | 212 | 3.88 | 18.5 | 168 | 4.6e-66 | 5.2e-66 | 8.0e-66 |
| multidouble LU alone | 212 | 2.6 | 13.7 | 138 | 2.9e-63 | 1.6e-63 | 1.5e-62 |
| mpmath lu_solve | 212 | 623 | 4,871 | (76,117) | 8.2e-66 | 2.7e-65 |  |
| flamp lu_solve | 212 | 87.1 | 673 | 10,639 | 1.1e-62 | 7.8e-62 | 6.6e-62 |
| python-flint approx | 212 | 5.33 | 30.7 | 276 | 4.8e-63 | 9.7e-63 | 1.6e-62 |
| python-flint certified | 212 | 25.4 | 152 | 1,462 | 5.3e-64 | 1.1e-63 | 8.5e-64 |

Floor: A^-1 b rounded to 4 parts, each the float nearest the rest, errs 4.6e-66 at n = 100, 5.2e-66 at n = 200, 8.0e-66
at n = 500; multidouble's x is that rounding in every entry, and the LU alone in 0 of 500 at n = 500. mpmath's lu_solve
keeps its guard bits: its x carries up to 222 significand bits at 212. Rounded to 212 bits it errs 4.8e-65 at n = 100,
9.8e-65 at n = 200. Control: multidouble at n = 500 rounded to float64 measures 6.4e-17.

#### 424 bits

| Library | Bits | 100 ms | 200 ms | 500 ms | 100 err | 200 err | 500 err |
|---|--:|--:|--:|--:|--:|--:|--:|
| multidouble | 424 | 4.12 | 19.5 | 176 | 3.0e-131 | 1.6e-131 | 2.5e-131 |
| multidouble LU alone | 424 | 12.1 | 56.9 | 558 | 1.4e-129 | 3.1e-129 | 4.8e-129 |
| mpmath lu_solve | 424 | 632 | 4,955 | (77,416) | 3.2e-129 | 3.1e-129 |  |
| flamp lu_solve | 424 | 92.5 | 715 | 11,357 | 3.3e-126 | 6.0e-126 | 1.5e-125 |
| python-flint approx | 424 | 7.79 | 47.6 | 480 | 2.5e-126 | 1.4e-126 | 2.8e-126 |
| python-flint certified | 424 | 39.3 | 251 | 2,650 | 5.9e-128 | 8.7e-128 | 1.5e-127 |

Floor: A^-1 b rounded to 8 parts, each the float nearest the rest, errs 3.0e-131 at n = 100, 1.6e-131 at n = 200,
2.5e-131 at n = 500; multidouble's x is that rounding in every entry but 6 of 500 at n = 500, whose relative error is at
most 1.1e-133, and the LU alone in 0 of 500 at n = 500. mpmath's lu_solve keeps its guard bits: its x carries up to 434
significand bits at 424. Rounded to 424 bits it errs 9.9e-129 at n = 100, 1.4e-128 at n = 200. Control: multidouble at n
= 500 rounded to float64 measures 6.4e-17.

Error: max |x - ref| / max |ref|. A time in parentheses is extrapolated from the largest measured size as n^3, not
measured, as it would pass 60 s.

Load average (1, 5, 15 min) before this section: 2.2 3.0 5.7; after: 2.3 2.5 4.5.

### Horner, degree 15 at a = 0.7

| Library | Bits | polynomials | ns per polynomial | error |
|---|--:|--:|--:|--:|
| multidouble dd_horner | 106 | 1e5 | 13.9 | 1.5e-32 |
| numpy polyval | 53 | 1e5 | 5.03 | 1.8e-16 |
| xprec ddouble | 106 | 1e5 | 22.8 | 1.7e-32 |
| numpy-quaddtype | 113 | 1e5 | 250 | 1.5e-34 |
| mpmath polyval | 106 | 1e4 | 15,975 | 2.0e-32 |

Each of n polynomials with its own coefficients, all at one float a. Error: max |p - ref| / max |ref| over the first
10000. Control: multidouble rounded to float64 measures 9.6e-17.

Load average (1, 5, 15 min) before this section: 2.3 2.5 4.5; after: 2.3 2.5 4.5.

### What the numbers show

At 106 and 212 bits multidouble is the fastest extended-precision library here at every operation but double-double
division. xprec divides in 67% less time than multidouble's `div`, at three times its error. multidouble's `fast_div`
matches that error in 22% less time than xprec's.

Its solves refine by default. That costs 10% to 49% more time than the LU alone and returns, in every entry, the exact
solution rounded to double-double or quad-double: the floor of the format. mpmath's `lu_solve`, the most accurate of the
rest, returns x with the 10 guard bits it works with. As returned it errs 1.9 times more than multidouble at 106 bits
and n = 100, and 2.1 times less at n = 200. Rounded to the precision asked for, it errs 2.4 to 3.9 times more at 106
bits and 10 to 19 times more at 212. At 106 bits they take 80% to 86% less time than python-flint's unverified solve
with 480 to 800 times less error, and 96% to 97% less than its certified one with 21 to 39 times less. At 212 bits,
refined in octo-double, they take 27% to 40% less time than the unverified solve with 1000 to 2000 times less error.

The 424-bit solve factors in quad-double and refines in octo-double. With no wider format to keep x in, it adds each
correction in octo-double, and x is still the exact solution rounded to octo-double in all but 6 of the 800 entries.
Those six, all at n = 500, have relative errors of at most 1.1e-133, 20,000 times below 2^-424. It takes 66% to 68% less
time than the octo-double LU alone with 47 to 190 times less error, which puts it 100 to 190 times below mpmath's
`lu_solve`. It takes 47% to 63% less time than python-flint's unverified solve with 83,000 to 112,000 times less error,
and 90% to 93% less than its certified one with 2,000 to 6,000 times less.

Its dot product keeps every product's parts and rounds the sum once. Its matrix multiply does the same below n = 128,
and from there forms its sums by Ozaki scheme II before rounding them once; an entry that cancels to zero, or whose
error bound could be larger, takes the dot product's sum. Both give the floor of double-double in every entry. The dot
product takes 75% less time than python-flint's or xprec's, with 80 and 530 times less error. mpmath's `fdot` also
rounds once, to 106 bits, in 160 times the time. The matrix multiply takes 16% to 26% less time than python-flint's and
69% to 78% less than xprec's, with 3 to 4 and 9 to 21 times less error. With `fast=True` the dot product and the matrix
multiply at n = 256 take 64% and 42% less time, at errors of 5.9e-32 and 2.2e-32. Horner takes 39% less time than
xprec's at the same error.

Quad-double elementwise add, multiply and divide take 83%, 64% and 31% less time than python-flint's scalar loop, with
10 to 16 times less error.
