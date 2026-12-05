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

A full run takes about 7 minutes on the machine below, most of it in the solves.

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
  Dot product: |s - ref| / |ref|. Matrix and vector results: max |x - ref| / max |ref|.
- Controls: in each section the multidouble result rounded to float64 must measure an error above 2^-60, and every
  reference must have a relative radius below 2^-500, or the script exits.
- A time in parentheses is extrapolated from the largest measured size as n^3. It is not measured, as it would take
  longer than `--max-seconds`.

What each row runs:

| Row | Call |
|---|---|
| mpmath, gmpy2, python-flint elementwise | numpy object arrays of their scalars, 10^5 elements instead of 10^6 |
| xprec dot, matmul | `np.dot`, `np.matmul` on `ddouble` arrays |
| numpy-quaddtype dot | `np.matmul` of two vectors; `np.dot` raises for this dtype |
| mpmath fdot | `mpmath.fdot`: exact products, summed and rounded once |
| gmpy2 fsum of products | `gmpy2.fsum(x * y)` on object arrays, the products rounded, the sum correctly rounded |
| python-flint arb_mat | `arb_mat` products, (1, n) by (n, 1) for the dot product |
| gmpy2 object matmul | `np.matmul` on object arrays of `mpfr`, as flamp does |
| xprec QR | `xprec.linalg.qr`, Q^T b from its reflectors and a back substitution; xprec has no solve |
| mpmath lu_solve | `mpmath.lu_solve`, which works at `mp.prec + 10` bits |
| flamp lu_solve | `flamp.lu_solve` on object arrays of `mpfr` |
| python-flint approx | `arb_mat.solve(algorithm="approx")`: floating point, no error bound |
| python-flint certified | `arb_mat.solve()`: ball arithmetic, with an error bound |
| numpy polyval | `np.polynomial.polynomial.polyval(a, C)`, a column of C per polynomial |
| xprec, numpy-quaddtype Horner | `p = p * a + c[k]` on whole arrays |

## Results

Measured on 2026-12-05 at 1-minute load averages from 3 to 4, given below each section's tables. An earlier run at that
load gave the same errors, the same times within 1% for multidouble, numpy, xprec and python-flint's matrix routines,
and times up to 24% shorter for the libraries driven element by element from Python. In a run at load 4.5, Horner took
69% to 95% longer for every library alike. So compare libraries within a section, and read a difference under 40% as a
tie.

### Environment

| Item | Value |
|---|---|
| CPU | Apple M5 (arm64) |
| OS | macOS-27.0.1-arm64-arm-64bit-Mach-O |
| Python | 3.14.7 |
| multidouble backend | neon |
| multidouble | 6.9.0 |
| numpy | 2.5.5 |
| xprec | 1.4.7 |
| numpy-quaddtype | 1.1.0 |
| mpmath | 1.4.1 |
| gmpy2 | 2.3.2 |
| python-flint | 0.9.0 |
| flamp | 1.0.1 |
| mpmath backend | gmpy |
| numpy longdouble | 53-bit significand, 64-bit storage |
| Load average at start | 3.8 20.5 22.7 |

One thread for every library. Each time is the minimum over at least 5 runs and 0.5 s, but no run is added once the
fastest so far says it would take the measurement past 60 s; the first always runs.

### Elementwise add, mul and div

| Library | Bits | n | add ns | mul ns | div ns | add err | mul err | div err |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| multidouble | 106 | 1e6 | 0.698 | 0.499 | 2.66 | 1.4e-32 | 2.8e-32 | 1.8e-32 |
| numpy float64 | 53 | 1e6 | 0.191 | 0.191 | 0.191 | 6.7e-14 | 2.3e-16 | 2.5e-16 |
| numpy longdouble | 53 | 1e6 | 0.236 | 0.236 | 0.242 | 6.7e-14 | 2.3e-16 | 2.5e-16 |
| xprec ddouble | 106 | 1e6 | 1.16 | 0.467 | 0.853 | 1.4e-32 | 2.9e-32 | 5.3e-32 |
| numpy-quaddtype | 113 | 1e6 | 8.54 | 7.93 | 16.3 | 9.3e-35 | 9.5e-35 | 9.4e-35 |
| mpmath | 106 | 1e5 | 498 | 416 | 584 | 1.2e-32 | 1.2e-32 | 1.2e-32 |
| gmpy2 | 106 | 1e5 | 39.8 | 40.1 | 50.7 | 1.2e-32 | 1.2e-32 | 1.2e-32 |
| python-flint arb | 106 | 1e5 | 31.5 | 19.4 | 47.3 | 2.3e-32 | 2.4e-32 | 2.4e-32 |
| multidouble QD | 212 | 1e6 | 25.9 | 26.4 | 53.5 | 1.9e-65 | 3.2e-64 | 1.2e-63 |
| mpmath | 212 | 1e5 | 402 | 418 | 572 | 1.5e-64 | 1.5e-64 | 1.5e-64 |
| gmpy2 | 212 | 1e5 | 50.1 | 55.1 | 79.8 | 1.5e-64 | 1.5e-64 | 1.5e-64 |
| python-flint arb | 212 | 1e5 | 48.1 | 31.1 | 69.5 | 2.8e-64 | 3.0e-64 | 3.0e-64 |

Time per element. Error: max |x - ref| / |ref| over the first 4096 elements. Control: multidouble div rounded to float64
measures 1.1e-16. Control: multidouble QD div rounded to float64 measures 1.1e-16.

Load average (1, 5, 15 min) before this section: 3.8 20.5 22.7; after: 3.9 19.2 22.2.

### Dot product, n = 1e6

| Library | Bits | ns per element | ms | error |
|---|--:|--:|--:|--:|
| multidouble | 106 | 0.395 | 0.395 | 3.7e-28 |
| numpy float64 | 53 | 0.0289 | 0.0289 | 1.5e-15 |
| xprec ddouble | 106 | 5.66 | 5.66 | 7.9e-32 |
| numpy-quaddtype | 113 | 14.2 | 14.2 | 7.2e-33 |
| mpmath fdot | 106 | 253 | 253 | 3.8e-33 |
| gmpy2 fsum of products | 106 | 62.7 | 62.7 | 3.8e-33 |
| python-flint arb_mat | 106 | 5.65 | 5.65 | 1.2e-32 |

Error: |s - ref| / |ref|. The sum's condition number sum |x_i y_i| / |sum x_i y_i| is 2500. Control: multidouble's dot
rounded to float64 measures 2.8e-17.

Load average (1, 5, 15 min) before this section: 3.9 19.2 22.2; after: 3.5 18.6 21.9.

### Matrix multiply

| Library | Bits | 64 ms | 128 ms | 256 ms | 64 err | 128 err | 256 err |
|---|--:|--:|--:|--:|--:|--:|--:|
| multidouble | 106 | 0.275 | 1.54 | 9.45 | 1.9e-32 | 3.7e-32 | 6.2e-32 |
| numpy float64 | 53 | 0.00225 | 0.0102 | 0.0759 | 5.2e-16 | 7.0e-16 | 1.2e-15 |
| xprec ddouble | 106 | 1.3 | 11.1 | 92.1 | 4.4e-32 | 7.3e-32 | 8.2e-32 |
| numpy-quaddtype | 113 | 3.72 | 29.8 | 238 | 3.8e-34 | 6.3e-34 | 5.3e-34 |
| mpmath matrix | 106 | 86.9 | 777 | 6,651 | 1.0e-32 | 7.0e-33 | 8.9e-33 |
| gmpy2 object matmul | 106 | 14.2 | 127 | 1,180 | 5.4e-32 | 9.1e-32 | 1.4e-31 |
| python-flint arb_mat | 106 | 0.528 | 3.54 | 25.4 | 1.3e-32 | 1.4e-32 | 1.8e-32 |

Error: max |C - ref| / max |ref|. A time in parentheses is extrapolated from the largest measured size as n^3, not
measured, as it would pass 60 s. Control: multidouble at n = 256 rounded to float64 measures 7.9e-17.

Load average (1, 5, 15 min) before this section: 3.5 18.6 21.9; after: 3.1 16.0 20.7.

### Linear solve

Random normal A and b; cond(A) in the 2-norm: 465 at n = 100, 876 at n = 200, 1028 at n = 500.

#### 106 bits

| Library | Bits | 100 ms | 200 ms | 500 ms | 100 err | 200 err | 500 err |
|---|--:|--:|--:|--:|--:|--:|--:|
| multidouble | 106 | 0.265 | 1.92 | 26.1 | 1.2e-30 | 1.3e-30 | 4.1e-30 |
| numpy float64 | 53 | 0.038 | 0.125 | 0.934 | 2.0e-14 | 3.4e-14 | 6.2e-14 |
| xprec QR | 106 | 2.51 | 20.4 | 282 | 8.0e-31 | 9.4e-31 | 1.9e-30 |
| mpmath lu_solve | 106 | 705 | 5,574 | (87,097) | 3.3e-33 | 1.4e-33 |  |
| flamp lu_solve | 106 | 97.2 | 757 | 12,036 | 8.1e-31 | 5.0e-30 | 6.4e-30 |
| python-flint approx | 106 | 2.62 | 16.1 | 146 | 1.2e-30 | 2.4e-30 | 1.1e-30 |
| python-flint certified | 106 | 12.8 | 76.8 | 784 | 4.8e-32 | 6.3e-32 | 9.0e-32 |

Control: multidouble at n = 500 rounded to float64 measures 6.4e-17.

#### 212 bits

| Library | Bits | 100 ms | 200 ms | 500 ms | 100 err | 200 err | 500 err |
|---|--:|--:|--:|--:|--:|--:|--:|
| multidouble | 212 | 3 | 14.3 | 135 | 6.3e-63 | 5.4e-63 | 1.5e-62 |
| mpmath lu_solve | 212 | 686 | 5,592 | (87,370) | 8.2e-66 | 2.7e-65 |  |
| flamp lu_solve | 212 | 100 | 780 | 13,180 | 1.1e-62 | 7.8e-62 | 6.6e-62 |
| python-flint approx | 212 | 5.42 | 33.3 | 309 | 4.8e-63 | 9.7e-63 | 1.6e-62 |
| python-flint certified | 212 | 26 | 155 | 1,617 | 5.3e-64 | 1.1e-63 | 8.5e-64 |

Control: multidouble at n = 500 rounded to float64 measures 6.4e-17.

#### 424 bits

| Library | Bits | 100 ms | 200 ms | 500 ms | 100 err | 200 err | 500 err |
|---|--:|--:|--:|--:|--:|--:|--:|
| multidouble | 424 | 15.5 | 67.7 | 556 | 2.5e-129 | 1.9e-129 | 4.8e-129 |
| mpmath lu_solve | 424 | 723 | 5,794 | (90,527) | 3.2e-129 | 3.1e-129 |  |
| flamp lu_solve | 424 | 103 | 824 | 13,739 | 3.3e-126 | 6.0e-126 | 1.5e-125 |
| python-flint approx | 424 | 8 | 49.3 | 504 | 2.5e-126 | 1.4e-126 | 2.8e-126 |
| python-flint certified | 424 | 42.2 | 273 | 2,750 | 5.9e-128 | 8.7e-128 | 1.5e-127 |

Control: multidouble at n = 500 rounded to float64 measures 6.4e-17.

Error: max |x - ref| / max |ref|. A time in parentheses is extrapolated from the largest measured size as n^3, not
measured, as it would pass 60 s.

Load average (1, 5, 15 min) before this section: 3.1 16.0 20.7; after: 3.5 7.8 15.2.

### Horner, degree 15 at a = 0.7

| Library | Bits | polynomials | ns per polynomial | error |
|---|--:|--:|--:|--:|
| multidouble dd_horner | 106 | 1e5 | 20.4 | 1.5e-32 |
| numpy polyval | 53 | 1e5 | 5.1 | 1.8e-16 |
| xprec ddouble | 106 | 1e5 | 22.8 | 1.7e-32 |
| numpy-quaddtype | 113 | 1e5 | 254 | 1.5e-34 |
| mpmath polyval | 106 | 1e4 | 17,637 | 2.0e-32 |

Each of n polynomials with its own coefficients, all at one float a. Error: max |p - ref| / max |ref| over the first
10000. Control: multidouble rounded to float64 measures 9.6e-17.

Load average (1, 5, 15 min) before this section: 3.5 7.8 15.2; after: 3.4 7.7 15.1.

### What the numbers show

multidouble is the fastest double-double library here at matrix multiply and the 106-bit solve. At n = 256 its matmul
takes 63% less time than python-flint's and 90% less than xprec's. Its solve takes 82% to 90% less time than
python-flint's unverified one, and 89% to 91% less than xprec's QR.

It loses to xprec at elementwise division, taking 212% more time for a third of the error. In quad-double elementwise
ops it takes 15% to 46% less time than python-flint's scalar loop, the smaller two within the noise. At 424 bits its
solve takes 10% to 94% more time than python-flint's unverified one, while being 500 to 1000 times more accurate.

Its dot product takes 93% less time than python-flint's but is bounded by sum |x_i y_i| rather than by the sum, so at
condition number 2500 its error is 3.7e-28 where the other extended-precision libraries stay below 1e-31.
