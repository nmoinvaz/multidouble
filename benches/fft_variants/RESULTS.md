# Exact long convolutions for the relaxed products (nmoinvaz/choptuik-large-d#1120)

A measurement of three exact ways to form the long products of S's Moebius horizon series (D 50000 to 100000, transform
lengths 2^13 to 2^17, double-double, quad-double and octo-double coefficients cut into wide digits). Nothing here is built
into `series.rs`; the winner is for #1119 to take.

![ns per output term against transform length](fft_variants.svg)

## Recommendation

Use the NTT with two 32-bit primes and Garner CRT (`ntt32x2`) on x86, for all three precisions and every length from
2^13 to 2^17. At double-double 2^13 it ties the measured <1/4 float (2% slower) and beats the proved float by 20%.

On NEON it pays only from 2^15, and then by 4 to 12% against the proved-width float; at 2^13 and 2^14 it ties it (3%
faster to 10% slower). If the float's measured widths are accepted, the float stays 4 to 30% faster on NEON at every
length. Do not use the 64-bit NTT or a third 32-bit prime.

| engine | x86 (win2, AVX2+FMA) | ARM (Mac M5, NEON) |
|---|---|---|
| `ntt32x2` against the proved-width float | 20 to 46% faster at every length and precision | 2^13 to 2^14: 3% faster to 10% slower; 2^15 to 2^17: 4 to 12% faster |
| `ntt32x2` against the float at measured <1/4 | 5 to 34% faster; 2% slower at dd 2^13 | 4 to 30% slower |
| `ntt64` against `ntt32x2` | 1.6 to 1.9 times slower | 1.4 to 1.7 times slower |
| `ntt32x3` against `ntt32x2` | 1.6 to 1.8 times slower, same digit width | not run |

The NTT needs no width rule: `ntt32x2` is exact for any digits at its width, with no rounding check and no `direct`
fallback. The float's width is a choice among three rules (proved, measured <1/8, measured <1/4) that has not been made;
it waits for Nathan. On x86 `ntt32x2` beats the proved width by a wide margin whichever is chosen, and beats the
measured <1/4 width too from 2^14 (dd) and 2^13 (qd, od).

## Method

- One thread; the variants share the digit stage in front and the recovery of the product's parts behind. Each variant
  forms the weights of one block pair of 2^(lg-1) + 2^(lg-1) terms, transform length 2^lg, 8 lanes = 8 independent
  series. A term is one output index, so ns per term divides the whole pipeline time by `la + lb - 1`.
- The plan is `t = ceil((prec + h + 7) / b)` digits per coefficient, `W = b t - 2`, h the spread (32 for the matrix,
  128 for the real operands and `s128`).
- Float widths follow t53's rule (`notes/RELAXED_RANGE.md` section 7.3 of choptuik-large-d), lg 13..17:

| rule | lg 13 | 14 | 15 | 16 | 17 |
|---|---|---|---|---|---|
| proved (B < 3/4, all data) | 13 | 13 | 12 | 11 | 11 |
| measured worst case < 1/8 | 15 | 15 | 14 | 13 | 13 |
| measured worst case < 1/4 | 16 | 15 | 15 | 14 | 13 |

- The NTT widths are the widest the i64 weight range allows (`2 max|C_q| < M`): b 24 at 2^13 falling to 21 or 22 at
  2^17 for two 32-bit primes (M about 2^63.3), one more bit for the 64-bit prime. A third 32-bit prime does not widen
  them, because the range is capped by the i64 weights, not by M.
- Medians of 7 to 15 runs per row, CPU-time CV recorded; rows above 3% CV are starred in the tables. win2: 2 passes,
  lowest CV per row. Mac: 6 passes, lowest median per row (below).
- Operands: the matrix, `worst` and `s128` rows use synthetic operands (`random`: uniform digits; `worst`: every digit at
  full magnitude, one sign). The `r0` and `r1` rows use real D 50000 operands (`I1119-dh610/ops_ks27918` pairs 0 and 1,
  blocks of 5792 and 5879 terms, spread 128, so only lg 13 and 14).
- Exactness: each row compares the weights of 5 sampled output terms (40 on real rows), all `nq` weights in 8 lanes,
  with the naive i128 sum of the digit products, and checks that no carry is left past the digits. Across both machines
  that is 14880 sampled terms in 1632 rows and no mismatch, no carry left.

## Machines

| | win2 | Mac |
|---|---|---|
| CPU | Core Ultra 7 265K, AVX2+FMA | Apple M5, NEON |
| build | rustc 1.96.0, fat LTO, `+avx2,+fma` | rustc 1.94.0, fat LTO, default target |
| core | quietest P-core, pinned (`ProcessorAffinity`), Normal priority | one thread at nice 19 |
| load while timing | 1.7 to 2.3 busy logical processors of 24 | load average 10 to 112 on 10 cores, median 39 |
| timer | wall (= CPU) | thread CPU time |
| matrix | 2 passes of 15 runs, lowest CV | 6 passes of 7 to 15 runs, lowest median |

The Mac is shared and was busy throughout. A row's median moves by about 20% from one pass to the next (largest 63%)
while the CV inside a pass stays near 3%, so one pass is no reliable level. The Mac numbers are the lowest median per row
over six passes, the best estimate of the undisturbed cost; `c12345-random.csv` (lowest CV per row, 13 rows above 3%)
is the cross-check. Treat Mac differences under about 10% as ties. On win2 the two passes differ by a median of 1% and at most 9%.

## Results

ns per output term, spread 32, synthetic operands. `fastest exact` means the fastest of the proved-width float,
`ntt32x2` and `ntt64`; `fastest measured-width` also admits the floats at measured widths.


### win2, double-double: ns per output term (digit width b, CV above 3% starred)

| lg | float proved | float measured <1/8 | float measured <1/4 | ntt32x2 | ntt64 | fastest exact | fastest measured-width |
|---|---|---|---|---|---|---|---|
| 13 | 1379 (b 13) | 1159 (b 15) | 1081 (b 16) | 1106 (b 24) | 1907 (b 25) | ntt32x2 | float measured <1/4 |
| 14 | 1621 (b 13) | 1357 (b 15) | 1357 (b 15) | 1234 (b 24) | 2238 (b 24) | ntt32x2 | ntt32x2 |
| 15 | 2504 (b 12) | 2022 (b 14) | 1798 (b 15) | 1364 (b 23) | 2357 (b 24) | ntt32x2 | ntt32x2 |
| 16 | 2794 (b 11) | 2485 (b 13) | 2314 (b 14) | 1557 (b 23) | 2724 (b 23) | ntt32x2 | ntt32x2 |
| 17 | 3171 (b 11) | 2684 (b 13) | 2684 (b 13) | 1780 (b 22) | 2883 (b 23) | ntt32x2 | ntt32x2 |

### win2, quad-double: ns per output term (digit width b, CV above 3% starred)

| lg | float proved | float measured <1/8 | float measured <1/4 | ntt32x2 | ntt64 | fastest exact | fastest measured-width |
|---|---|---|---|---|---|---|---|
| 13 | 2488 (b 13) | 2176 (b 15) | 1931 (b 16) | 1818 (b 24) | 3429 (b 24) | ntt32x2 | ntt32x2 |
| 14 | 2760 (b 13) | 2388 (b 15) | 2388 (b 15) | 2082 (b 23) | 3810 (b 24) | ntt32x2 | ntt32x2 |
| 15 | 3852 (b 12) | 3182 (b 14) | 3101 (b 15) | 2244 (b 23) | 4001 (b 23) | ntt32x2 | ntt32x2 |
| 16 | 4652 (b 11) | 3930 (b 13) | 3588 (b 14) | 2609 (b 22) | 4260 (b 23) | ntt32x2 | ntt32x2 |
| 17 | 5000 (b 11) | 4181 (b 13) | 4181 (b 13) | 2860 (b 22) | 4922 (b 22) | ntt32x2 | ntt32x2 |

### win2, octo-double: ns per output term (digit width b, CV above 3% starred)

| lg | float proved | float measured <1/8 | float measured <1/4 | ntt32x2 | ntt64 | fastest exact | fastest measured-width |
|---|---|---|---|---|---|---|---|
| 13 | 4929 (b 13) | 4286 (b 15) | 3934 (b 16) | 3746 (b 23) | 6898 (b 24) | ntt32x2 | ntt32x2 |
| 14 | 5316 (b 13) | 4703 (b 15) | 4703 (b 15) | 4128 (b 23) | 7704 (b 23) | ntt32x2 | ntt32x2 |
| 15 | 7235 (b 12) | 6156 (b 14) | 5779 (b 15) | 4576 (b 22) | 8117 (b 23) | ntt32x2 | ntt32x2 |
| 16 | 8832 (b 11) | 7119 (b 13) | 6745 (b 14) | 4931 (b 22) | 9030 (b 22) | ntt32x2 | ntt32x2 |
| 17 | 9337 (b 11) | 7685 (b 13) | 7685 (b 13) | 5869 (b 21) | 9877 (b 22) | ntt32x2 | ntt32x2 |

### mac, double-double: ns per output term (digit width b, CV above 3% starred)

| lg | float proved | float measured <1/8 | float measured <1/4 | ntt32x2 | ntt64 | fastest exact | fastest measured-width |
|---|---|---|---|---|---|---|---|
| 13 | 3562 (b 13)* | 3046 (b 15)* | 2869 (b 16)* | 3502 (b 24)* | 5001 (b 25)* | ntt32x2 | float measured <1/4 |
| 14 | 3830 (b 13) | 3375 (b 15)* | 3375 (b 15)* | 3938 (b 24)* | 6185 (b 24) | float proved | float measured <1/8 |
| 15 | 4661 (b 12) | 3854 (b 14) | 3498 (b 15)* | 4091 (b 23)* | 6294 (b 24) | ntt32x2 | float measured <1/4 |
| 16 | 5087 (b 11) | 4493 (b 13)* | 4131 (b 14)* | 4694 (b 23) | 7229 (b 23)* | ntt32x2 | float measured <1/4 |
| 17 | 5410 (b 11) | 4676 (b 13) | 4676 (b 13) | 4882 (b 22) | 7690 (b 23) | ntt32x2 | float measured <1/8 |

### mac, quad-double: ns per output term (digit width b, CV above 3% starred)

| lg | float proved | float measured <1/8 | float measured <1/4 | ntt32x2 | ntt64 | fastest exact | fastest measured-width |
|---|---|---|---|---|---|---|---|
| 13 | 5958 (b 13)* | 5157 (b 15) | 4773 (b 16)* | 5752 (b 24) | 9034 (b 24) | ntt32x2 | float measured <1/4 |
| 14 | 6037 (b 13) | 5380 (b 15) | 5380 (b 15) | 6303 (b 23) | 9412 (b 24) | float proved | float measured <1/8 |
| 15 | 6984 (b 12)* | 5723 (b 14) | 5343 (b 15) | 6636 (b 23) | 10266 (b 23)* | ntt32x2 | float measured <1/4 |
| 16 | 8477 (b 11) | 7133 (b 13) | 6340 (b 14)* | 7914 (b 22) | 11577 (b 23) | ntt32x2 | float measured <1/4 |
| 17 | 8476 (b 11) | 7017 (b 13) | 7017 (b 13) | 7692 (b 22)* | 11602 (b 22)* | ntt32x2 | float measured <1/8 |

### mac, octo-double: ns per output term (digit width b, CV above 3% starred)

| lg | float proved | float measured <1/8 | float measured <1/4 | ntt32x2 | ntt64 | fastest exact | fastest measured-width |
|---|---|---|---|---|---|---|---|
| 13 | 10910 (b 13) | 9298 (b 15) | 8605 (b 16)* | 11188 (b 23) | 16984 (b 24) | float proved | float measured <1/4 |
| 14 | 10196 (b 13)* | 10080 (b 15) | 10080 (b 15) | 11219 (b 23) | 18933 (b 23)* | float proved | float measured <1/8 |
| 15 | 13330 (b 12)* | 10821 (b 14)* | 10582 (b 15) | 12774 (b 22) | 19129 (b 23) | ntt32x2 | float measured <1/4 |
| 16 | 15483 (b 11) | 12914 (b 13) | 11932 (b 14) | 13559 (b 22) | 22872 (b 22) | ntt32x2 | float measured <1/4 |
| 17 | 16217 (b 11)* | 12170 (b 13) | 12170 (b 13) | 14590 (b 21) | 23454 (b 22) | ntt32x2 | float measured <1/8 |

`ntt32x2` against the proved-width float, and against the float at the measured <1/4 width, in percent (negative is
faster):

| precision | lg | win2 vs proved | win2 vs <1/4 | Mac vs proved | Mac vs <1/4 |
|---|---|---|---|---|---|
| dd | 13 | -20 | +2 | -2 | +22 |
| dd | 14 | -24 | -9 | +3 | +17 |
| dd | 15 | -46 | -24 | -12 | +17 |
| dd | 16 | -44 | -33 | -8 | +14 |
| dd | 17 | -44 | -34 | -10 | +4 |
| qd | 13 | -27 | -6 | -3 | +21 |
| qd | 14 | -25 | -13 | +4 | +17 |
| qd | 15 | -42 | -28 | -5 | +24 |
| qd | 16 | -44 | -27 | -7 | +25 |
| qd | 17 | -43 | -32 | -9 | +10 |
| od | 13 | -24 | -5 | +3 | +30 |
| od | 14 | -22 | -12 | +10 | +11 |
| od | 15 | -37 | -21 | -4 | +21 |
| od | 16 | -44 | -27 | -12 | +14 |
| od | 17 | -37 | -24 | -10 | +20 |

The graph is `fft_variants.svg` (`graph.py`; its numbers are in `I1120-mac/fft_variants_table.csv` of the raw-data repo).

## Real operands

D 50000 pairs, spread 128, lg 13 and 14, ns per output term, pair 0 / pair 1. The float columns are at spread 128, so
their digit counts are larger than in the matrix.

| machine | precision | lg | `ntt32x2` | float 13 | float 15 | float 16 |
|---|---|---|---|---|---|---|
| win2 | dd | 13 | 2009 / 2056 | 2807 / 2836 | 2374 / 2437 | 2091 / 2120 |
| win2 | dd | 14 | 2880 / 2891 | 3882 / 3916 | 3350 / 3379 | 3000 / 3033 |
| win2 | qd | 13 | 2833 / 2852 | 4080 / 4087 | 3461 / 3460 | 3150 / 3176 |
| win2 | qd | 14 | 4254 / 4149 | 5552 / 5527 | 4743 / 4717 | 4356 / 4320 |
| win2 | od | 13 | 4924 / 5043 | 6697 / 6691 | 5650 / 5594 | 5212 / 5215 |
| win2 | od | 14 | 7097 / 7055 | 9038 / 8956 | 7645 / 7538 | 7005 / 6963 |
| Mac | dd | 13 | 6360 / 6623 | 6345 / 6584 | 5504 / 5959 | 5054 / 5058 |
| Mac | dd | 14 | 8753 / 9076 | 8060 / 8620 | 7239 / 7705 | 6481 / 6875 |
| Mac | od | 13 | 14784 / 14337 | 14818 / 14550 | 12463 / 12465 | 11759 / 11616 |
| Mac | od | 14 | 20549 / 19479 | 20328 / 18660 | 17176 / 15886 | 15227 / 15225 |

On win2 `ntt32x2` is 21 to 31% faster than float 13, 6 to 18% faster than float 15, and 10% faster to 1% slower than
float 16 (at lg 14 float 16 is beyond the measured range). On the Mac it is 7% faster to 9% slower than float 13, and
float 15 and 16 are 10 to 39% faster. The Mac rows are noisy (13 of 48 rows on pair 0 and 27 of 48 on pair 1 are above
3% CV, load 44 to 101), so only within-run ratios mean anything there; real rows cost more per term than the matrix
because of the spread, and the Mac's also because of the load. Every float result was within 0.0004 (win2) or 0.0003
(Mac) of an integer on these operands, far under 1/4. The qd rows of the Mac are in `I1120-mac/r0-random.csv` and
`r1-random.csv`.

## Worst case

Digits at full magnitude with one sign, octo-double, 3 runs: the float's largest distance of a result from an integer,
win2 / Mac (the `direct` fallback triggers at 1/4).

| width | lg 13 | lg 14 | lg 15 | lg 16 | lg 17 |
|---|---|---|---|---|---|
| float 16 | 0.039 / 0.047 | 0.094 / 0.094 | 0.250 / 0.250 | 0.500 / 0.500 | 0.500 / 0.500 |
| float 15 | 0.012 / 0.012 | 0.031 / 0.031 | 0.062 / 0.062 | 0.125 / 0.125 | 0.250 / 0.250 |
| float 14 | 0.003 / 0.003 | 0.009 / 0.009 | 0.023 / 0.020 | 0.039 / 0.039 | 0.078 / 0.070 |
| float 13 | 0.001 / 0.001 | 0.002 / 0.002 | 0.005 / 0.005 | 0.012 / 0.012 | 0.020 / 0.020 |
| float 12 | 0.0002 / 0.0002 | 0.0007 / 0.0006 | 0.0015 / 0.0015 | 0.003 / 0.003 | 0.006 / 0.006 |
| float 11 | 0.0001 / 0.0001 | 0.0002 / 0.0002 | 0.0005 / 0.0005 | 0.001 / 0.001 | 0.002 / 0.002 |
| `ntt32x2`, `ntt64` | exact | exact | exact | exact | exact |

Float 16 at lg 15 sits on the 1/4 threshold and at lg 16 and 17 reaches 1/2, where a rounding can go wrong. Float 15 at
lg 17 sits on 1/4. Every width the rule above allows stays under its bound (the <1/8 widths under 0.125, the <1/4 widths under 0.25).
All rows matched the reference on their sampled terms, also those at 0.5, where a rounding can go either way; the
margin in the table is the evidence, not the match.

## Spread 128

The same matrix at spread 128 (`s128-random.csv`, 7 runs), synthetic operands. Digit counts rise (`ntt32x2` octo-double
at lg 13: t 21 to 25; double-double: 7 to 11), so every variant costs more per term: the median ratio to the spread-32
matrix is 1.6 (win2) and 1.5 (Mac), range 1.2 to 2.1. The ranking is the same: on win2 `ntt32x2` is 22 to 44% faster than
the proved float at every length and precision; on the Mac it is 0 to 12% faster, except 6% slower at dd lg 14. t53's
float widths are for h = 32, so at h = 128 the floats have more digits (and a larger error) than their labels say; the
float columns above are the same widths with more digits.

## Stage split

Octo-double, ns per output term, win2 / Mac, the proved float (width 12 at lg 15, 11 at lg 17), `ntt32x2`, `ntt64`.

| lg | variant | b | t | digits | forward | pointwise | inverse | post | recover | total |
|---|---|---|---|---|---|---|---|---|---|---|
| 15 | float | 12 | 40 | 534 / 864 | 2504 / 3670 | 1869 / 3699 | 1024 / 1845 | 401 / 636 | 903 / 2548 | 7235 / 13331 |
| 15 | `ntt32x2` | 22 | 22 | 306 / 508 | 1676 / 4920 | 885 / 2377 | 872 / 2724 | 199 / 476 | 634 / 1712 | 4576 / 12774 |
| 15 | `ntt64` | 23 | 21 | 308 / 500 | 3212 / 7073 | 2411 / 5392 | 1335 / 3668 | 222 / 915 | 624 / 1666 | 8117 / 19129 |
| 17 | float | 11 | 44 | 579 / 900 | 3514 / 5201 | 2111 / 4427 | 1644 / 2523 | 448 / 592 | 1038 / 2643 | 9337 / 16217 |
| 17 | `ntt32x2` | 21 | 23 | 329 / 532 | 2215 / 5719 | 974 / 2715 | 1237 / 3326 | 426 / 492 | 653 / 1757 | 5869 / 14590 |
| 17 | `ntt64` | 22 | 22 | 310 / 512 | 4003 / 8894 | 2917 / 6384 | 1711 / 4971 | 283 / 1132 | 638 / 1725 | 9877 / 23454 |

The NTT cuts the digit count from t 40 to 22, which lowers the digit, pointwise and recovery stages on both machines.
On x86 its forward and inverse transforms also cost less than the float's. On NEON they cost more, the forward
transform 34% and the inverse 48% at 2^15, and that is what leaves it level with the float there. The NEON butterfly in
`ntt32::lane` has not been tuned, and no tuning follow-up was measured; it is the first place to look for a Mac gain.

Peeling the zero-row stage out of `ntt32x2`'s forward loop (`617bfb7`) took about 17 to 21% off its x86 totals.
`MICRO=lg` times the butterflies and the digit conversion on their own.

## What integrating `ntt32x2` into `series.rs` would take

On `perf/relaxed-range` (commit 60960f9) the transform enters through `pair`; the other relaxed-product code is
unchanged.

| stage in `pair` | float FFT now | with `ntt32x2` |
|---|---|---|
| `digits` / `load` | f64 digits at `DB = 16`, two digit sequences per complex slab, `t / 2` slabs | i32 digits at `b` (21 to 24), `t` slabs per prime, 2 primes |
| `fft_dif`, `ifft_dit` | complex `C8<S>` radix-2 | Montgomery `u32` x 8 lanes, 32 x 32 to 64 |
| `unpack3`, `unpack2`, `conv` | real/imag split of the paired spectra, f64 FMA | per-frequency dot product over digit rows, lazy `u64` sums, one reduction |
| inverse, `rnd`, 1/4 check | rounding distance, fallback `direct` when it reaches 1/4 | Garner CRT to a centered `i64`; no check, no fallback |
| carry | f64 `rnd(v * IR16)`, exact below 2^52 | `i64` carry at `b` (weights reach 2^62) |

Outside the transform:

- `DB`, `R16`, `IR16` and `W = DB t - 2` become plan fields (`b`, `W = b t - 2`), and `plan` and `digits` take `b`.
- A `u32` x 8 vector type goes next to `V8` in every backend (portable, SSE2, AVX2, AVX-512, NEON), each bitwise equal
  to the scalar form, with the project's controls. The bench has portable, AVX2 and NEON versions in `ntt32::lane`;
  it has no SSE2 or AVX-512 one.
- `tables(m)` gains twiddles mod p, and `LMAX_LOG2` grows from 13 to 17 (both primes have 2^28 or more in `p - 1`).
  The tile (`TILE = 2^(LMAX_LOG2 - 1)`) and `T_MAX = 60` constants need review with it.
- The float path stays for short products if it wins there; `plan` would pick by length, precision and backend. On
  x86 the NTT already wins at 2^13, so a threshold is only needed on NEON.
- The residues and integer digits are formed without branches (`2c93ee5`); `series.rs` would need the same.

## Caveats

- The final width rule for the float is not decided. If measured <1/4 widths are accepted on the Mac, the float stays
  4 to 30% faster there; on x86 `ntt32x2` still wins from 2^14.
- Mac rows: noisy, load 10 to 112; the best-of-6 levels are the best available estimate, not a measurement of quiet
  hardware. Differences under about 10% are not resolved.
- Some runs used builds from before the branch's history was tidied; they differ from `60041ac` only in `T_MAX` (96
  against 160) and in the real-operand arm of `sweep`. `fft.rs`, `ntt32.rs` and `ntt64.rs` are identical, so the timed
  code is that of `60041ac`.
- Real rows time the first 2^(lg-1) coefficients of each block at lg 13 and the whole blocks (5792 and 5879 terms) at lg 14.
- Nothing here covers AVX-512 (`-C target-cpu=native`) or the SSE2 build's speed; the tests pass on both AVX2 and SSE2.

## Reproduce

```
cargo bench --bench fft_variants -- --machine NAME --reps 15            # the matrix
cargo bench --bench fft_variants -- --kind worst --reps 3               # worst case
cargo bench --bench fft_variants -- --ops pair0.bin --lens 13,14 --check 40
cargo bench --bench fft_variants -- --spread 128 --reps 7
python3 benches/fft_variants/merge.py [--by ns] OUT.csv RUN1.csv RUN2.csv
python3 benches/fft_variants/summary.py win2=WIN2.csv mac=MAC.csv
python3 benches/fft_variants/graph.py OUT.svg win2=WIN2.csv Mac=MAC.csv
cargo test --release --test fft_variants
```

Raw logs: `I1120-win2/` and `I1120-mac/` of nmoinvaz/choptuik-large-d-raw (`I1119-dh610/ops_ks27918/` for the real operands).
