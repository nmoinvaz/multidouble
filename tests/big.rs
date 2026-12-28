//! `big::Big<N>`, the binary floating-point number of N 64-bit limbs, against exact arithmetic (`exact::Dy`, which
//! shares no code with the algorithms).
//!
//! Pass, fixed before the first run, for N = 2, 3, 4, 7, 8, 10, 13, 14, 15, 17 and 19:
//! * `+`, `-`, `*` (also for N = 5, 6, 9, 11, 12, 16 and 18, so that the product of every N runs): bit for bit the exact
//!   result rounded to nearest even (`Big::from_dy`), on random significands with random exponents and sign, with runs
//!   of all-ones and all-zero limbs (carries over all limbs), exponent gaps of 0, 1, 2, 63, 64, 65, 64 N - 1, 64 N,
//!   64 N + 1, 64 N + 64, 64 N + 130 and 10^5 bits, massive cancellation (operands that differ in the low limbs only),
//!   and exact ties;
//! * `/`: the quotient is the correctly rounded one: the exact quotient lies within half an ulp of it, checked by
//!   multiplying back with exact arithmetic; the exact quotients of integers are exact;
//! * `sqrt`: the root is correctly rounded: the radicand lies between the squares of the midpoints on either side;
//! * `dot` and `cauchy`: bit for bit the exact sum of the products rounded once, on terms of equal scale and of
//!   exponents spread over 300 bits, and within the stated bound `ulp / 2 + k u` on sums that cancel;
//! * conversions: f64 (every f64 including subnormals, to and from), double-, quad- and octo-double, other widths, the
//!   decimal round trip of 100-digit decimals at N = 8, and the known digits of e, pi, ln 2, sqrt 2 and e^(1/2);
//! * `exp`, `ln`: within 2^8 ulp of the same function at two more limbs, `exp (ln x) = x` within 2^10 ulp; `ln 2` at
//!   N = 19 within 2^4 ulp of 18 atanh(1/26) - 2 atanh(1/4801) + 8 atanh(1/8749);
//! * the `Real` constants, and `Ser` over `Big<8>`: the series of exp(t) has the coefficients 1 / k!;
//! * `BigLu`, for N = 2, 4, 8, 15 and 17: planted integer solutions within 2^24 n u, residuals within 8 n u of the size of
//!   A x and b, entries near 2^2000 and 2^-2000 (beyond f64's range) whose pivot needs a row swap, singular matrices
//!   reported at their zero pivot, a diagonal shift added exactly, and the same bits as the serial run on one thread
//!   and on four, for the factors, the solves and `Big::matvec_par`.
//!
//! Controls (feature `mutate`), each of which must fail the arithmetic suite: a dropped carry in the product, the low
//! partial products dropped, a tie rounded up, no sticky bit in the sum, the accumulator's low limbs dropped, a carry
//! dropped in the accumulator, a rounded k ln 2 in `exp`, pivots compared as f64, a zero pivot unreported, a solve
//! without the row swaps, parallel sums split per thread, and the shifted diagonal rounded first. Also the check of a
//! number one ulp off fails.
mod common;
use common::Rng;
use multidouble::big::{Big, BigAcc, BigLu};
use multidouble::exact::Dy;
use multidouble::od::OD;
use multidouble::qd::QD;
use multidouble::real::Real;
use multidouble::ser::Ser;
use std::cmp::Ordering;

fn rnd<const N: usize>(r: &mut Rng, emax: i64) -> Big<N> {
    let mut l = [0u64; N];
    for x in l.iter_mut() {
        *x = match r.next_u64() % 8 {
            0 => 0,
            1 => u64::MAX,
            2 => 1,
            3 => 1 << 63,
            _ => r.next_u64(),
        };
    }
    l[N - 1] |= 1 << 63;
    let e = (r.next_u64() % (2 * emax as u64 + 1)) as i64 - emax;
    let neg = r.next_u64() & 1 == 1;
    Big::from_limbs(neg, &l, e - 64 * N as i64)
}

fn dcmp(a: &Dy, b: &Dy) -> Ordering {
    let d = a.sub(b);
    if d.is_zero() {
        Ordering::Equal
    } else if d.neg {
        Ordering::Less
    } else {
        Ordering::Greater
    }
}

fn eq<const N: usize>(what: &str, got: Big<N>, want: Big<N>) -> Result<(), String> {
    if got == want {
        Ok(())
    } else {
        Err(format!("N={N} {what}: got {got:?}, want {want:?}"))
    }
}

/// half the ulp above and below c, exactly
fn mids<const N: usize>(c: Big<N>) -> (Dy, Dy) {
    let u = Dy::from_f64(1.0).ldexp(c.exponent() - 64 * N as i64);
    let half = u.ldexp(-1);
    let below = if c.limbs().iter().take(N - 1).all(|&x| x == 0) && c.limbs()[N - 1] == 1 << 63 {
        half.ldexp(-1)
    } else {
        half.clone()
    };
    let v = c.to_dy();
    (v.sub(&below), v.add(&half))
}

fn arith<const N: usize>(seed: u64, count: usize) -> Result<(), String> {
    let mut r = Rng(seed);
    let bits = 64 * N as i64;
    let gaps = [
        0,
        1,
        2,
        63,
        64,
        65,
        bits - 1,
        bits,
        bits + 1,
        bits + 64,
        bits + 130,
        100_000,
    ];
    for it in 0..count {
        let a: Big<N> = rnd(&mut r, 300);
        let g = gaps[it % gaps.len()];
        let mut b: Big<N> = rnd(&mut r, 5).abs();
        // put b g bits below a
        b = b.ldexp(a.exponent() - b.exponent() - g);
        if r.next_u64() & 1 == 1 {
            b = -b;
        }
        let (da, db) = (a.to_dy(), b.to_dy());
        eq("add", a + b, Big::from_dy(&da.add(&db)))?;
        eq("sub", a - b, Big::from_dy(&da.sub(&db)))?;
        eq("mul", a * b, Big::from_dy(&da.mul(&db)))?;
        // cancellation: the same number with the low limbs changed
        let mut l = *a.limbs();
        for x in l.iter_mut().take((1 + it % N.max(2)).min(N - 1)) {
            *x = r.next_u64();
        }
        let c = Big::<N>::from_limbs(a.is_negative(), &l, a.exponent() - bits);
        eq("cancel sub", a - c, Big::from_dy(&da.sub(&c.to_dy())))?;
        eq("cancel add", a + (-c), Big::from_dy(&da.sub(&c.to_dy())))?;
        // quotient
        if !b.is_zero() {
            let q = a / b;
            let (lo, hi) = mids(q.abs());
            let bb = db.abs();
            let (sl, sh) = (lo.mul(&bb), hi.mul(&bb));
            let aa = da.abs();
            if dcmp(&sl, &aa) == Ordering::Greater || dcmp(&aa, &sh) == Ordering::Greater {
                return Err(format!("N={N} div: {a:?} / {b:?} = {q:?} is not the nearest"));
            }
            if q.is_negative() != (a.is_negative() != b.is_negative()) {
                return Err(format!("N={N} div sign"));
            }
        }
        // square root
        let p = a.abs();
        let s = p.sqrt();
        let (lo, hi) = mids(s);
        let dp = p.to_dy();
        if dcmp(&lo.mul(&lo), &dp) == Ordering::Greater || dcmp(&dp, &hi.mul(&hi)) == Ordering::Greater {
            return Err(format!("N={N} sqrt of {p:?} = {s:?} is not the nearest"));
        }
    }
    // ties: (1 + 2^-i)(1 + 2^-j) with i + j = 64 N is a tie; the sum 1 + 2^-64N too
    let one = Big::<N>::ONE;
    let mut tie_even = 0;
    for i in 1..bits - 1 {
        let j = bits - i;
        if j >= bits - 1 {
            continue;
        }
        let a = one + Big::<N>::pow2(-i);
        let b = one + Big::<N>::pow2(-j);
        eq("tie mul", a * b, Big::from_dy(&a.to_dy().mul(&b.to_dy())))?;
        tie_even += 1;
    }
    if tie_even == 0 {
        return Err("no ties".into());
    }
    let s = one + Big::<N>::pow2(-bits);
    eq("tie add", s, one)?;
    let s = (one + Big::<N>::pow2(-(bits - 1))) + Big::<N>::pow2(-bits);
    eq(
        "tie add odd",
        s,
        one + Big::<N>::pow2(-(bits - 1)) + Big::<N>::pow2(-(bits - 1)),
    )?;
    // exact integers
    for (p, q, w) in [(6, 3, 2), (1, 2, 0), (100, 10, 10)] {
        if q * w == p {
            eq(
                "int div",
                Big::<N>::from_u64(p) / Big::<N>::from_u64(q),
                Big::from_u64(w),
            )?;
        }
    }
    eq("sqrt 4", Big::<N>::from_u64(4).sqrt(), Big::from_u64(2))?;
    eq("sqrt 1/4", Big::<N>::pow2(-2).sqrt(), Big::pow2(-1))?;
    Ok(())
}

fn sums<const N: usize>(seed: u64, count: usize) -> Result<(), String> {
    let mut r = Rng(seed);
    let bits = 64 * N as i64;
    for it in 0..count {
        let k = 1 + (r.next_u64() % 40) as usize;
        let spread = if it % 2 == 0 { 1 } else { 300 };
        let a: Vec<Big<N>> = (0..=k).map(|_| rnd(&mut r, spread)).collect();
        let b: Vec<Big<N>> = (0..=k).map(|_| rnd(&mut r, spread)).collect();
        let mut s = Dy::zero();
        let mut e = i64::MIN;
        for j in 0..=k {
            s = s.add(&a[j].to_dy().mul(&b[k - j].to_dy()));
            e = e.max(a[j].exponent() + b[k - j].exponent());
        }
        let got = Big::cauchy(&a, &b, k);
        let want = Big::from_dy(&s);
        // exact unless the sum cancels below the window's unit: the stated bound
        let diff = got.to_dy().sub(&s);
        let u = Dy::from_f64(1.0).ldexp(e - 2 * bits - 64);
        let ulp = Dy::from_f64(1.0).ldexp(got.exponent() - bits);
        let bound = ulp.ldexp(-1).add(&u.mul(&Dy::from_f64((k + 1) as f64)));
        if dcmp(&diff.abs(), &bound) == Ordering::Greater {
            return Err(format!("N={N} cauchy outside its bound at k={k}"));
        }
        if it % 2 == 0 {
            eq("cauchy", got, want)?;
        }
        let d = Big::dot(&a[..=k], &b[..=k]);
        let mut s2 = Dy::zero();
        for j in 0..=k {
            s2 = s2.add(&a[j].to_dy().mul(&b[j].to_dy()));
        }
        if it % 2 == 0 {
            eq("dot", d, Big::from_dy(&s2))?;
        }
        // streaming accumulator, the same bound
        let mut acc = BigAcc::<N>::new();
        for j in 0..=k {
            acc.add_prod(&a[j], &b[j]);
        }
        let diff = acc.finish().to_dy().sub(&s2);
        let ulp = Dy::from_f64(1.0).ldexp(acc.finish().exponent() - bits);
        let big_e = (0..=k).map(|j| a[j].exponent() + b[j].exponent()).max().unwrap();
        let u = Dy::from_f64(1.0).ldexp(big_e - 2 * bits - 64);
        let bound = ulp.ldexp(-1).add(&u.mul(&Dy::from_f64(2.0 * (k + 1) as f64)));
        if dcmp(&diff.abs(), &bound) == Ordering::Greater {
            return Err(format!("N={N} streaming accumulator outside its bound at k={k}"));
        }
    }
    // cancelling sums: x - x and x + (-x) over products, and a sum that cancels to the last limbs
    let mut r = Rng(seed ^ 77);
    let x: Big<N> = rnd(&mut r, 3);
    let y: Big<N> = rnd(&mut r, 3);
    let a = [x, -x, y];
    let b = [y, y, Big::ONE];
    eq("cancel dot", Big::dot(&a, &b), y)?;
    // all-ones significands, which carry through every column of a product, among zeros and both signs: 9 to 20
    // terms, so the eight-at-a-time products run full and partial batches
    let ones = Big::<N>::ONE - Big::pow2(-bits);
    for n in [9, 16, 20] {
        let a: Vec<Big<N>> = (0..n)
            .map(|j| match j % 5 {
                0 => ones,
                1 => -ones.ldexp(3),
                2 => Big::ZERO,
                3 => rnd(&mut r, 2),
                _ => ones.ldexp(-70),
            })
            .collect();
        let b: Vec<Big<N>> = (0..n)
            .map(|j| if j % 3 == 0 { ones } else { -ones.ldexp(-1) })
            .collect();
        let mut s = Dy::zero();
        for j in 0..n {
            s = s.add(&a[j].to_dy().mul(&b[j].to_dy()));
        }
        eq("all-ones dot", Big::dot(&a, &b), Big::from_dy(&s))?;
    }
    eq("empty dot", Big::<N>::dot(&[], &[]), Big::ZERO)?;
    eq("zero dot", Big::dot(&[Big::ZERO], &[x]), Big::ZERO)?;
    // matvec
    let m: Vec<Big<N>> = (0..6).map(|_| rnd(&mut r, 20)).collect();
    let v: Vec<Big<N>> = (0..3).map(|_| rnd(&mut r, 20)).collect();
    let mut yv = vec![Big::ZERO; 2];
    Big::matvec(&m, 2, 3, &v, &mut yv);
    for i in 0..2 {
        eq("matvec", yv[i], Big::dot(&m[3 * i..3 * i + 3], &v))?;
    }
    Ok(())
}

fn suite<const N: usize>(seed: u64) -> Result<(), String> {
    arith::<N>(seed, 240)?;
    sums::<N>(seed + 1, 120)
}

/// exp over |x| up to 2^50, against a type two limbs wider
fn exps<const N: usize, const M: usize>(seed: u64) -> Result<(), String> {
    let mut r = Rng(seed);
    for e in -8..50 {
        let x = Big::<N>::from_f64(r.sym()).ldexp(e);
        let wide: Big<M> = x.resize();
        let (got, want) = (x.exp(), wide.exp().resize::<N>());
        let shift = -want.exponent();
        let off = ulps(got.ldexp(shift), want.ldexp(shift));
        if off > 256.0 {
            return Err(format!("exp at |x| < 2^{e}, N = {N}: {off:e} ulp"));
        }
    }
    Ok(())
}

/// a nonzero integer of at most `bits` bits, with a random sign
fn small_int(r: &mut Rng, bits: u32) -> f64 {
    let v = ((r.next_u64() >> (64 - bits)) | 1) as f64;
    if r.next_u64() & 1 == 1 {
        -v
    } else {
        v
    }
}

/// a / b as f64, for messages
fn ratio(a: &Dy, b: &Dy) -> f64 {
    if a.is_zero() {
        return 0.0;
    }
    let (f, k) = a.abs().approx().unwrap();
    let (g, l) = b.abs().approx().unwrap();
    f / g * 2f64.powi((k - l) as i32)
}

/// The exact residual b - (a + diag(d)) x within c u (max_i sum_j |a_ij x_j| + max_i |b_i|), u = 2^-64N.
fn residual<const N: usize>(
    what: &str,
    a: &[Big<N>],
    d: Option<&[Big<N>]>,
    x: &[Big<N>],
    b: &[Big<N>],
    c: f64,
) -> Result<(), String> {
    let n = x.len();
    let zero = Dy::from_f64(0.0);
    let (mut worst, mut sa, mut sb) = (zero.clone(), zero.clone(), zero.clone());
    for i in 0..n {
        let mut r = b[i].to_dy();
        let mut s = zero.clone();
        for j in 0..n {
            let mut aij = a[i * n + j].to_dy();
            if let (Some(d), true) = (d, i == j) {
                aij = aij.add(&d[i].to_dy());
            }
            let p = aij.mul(&x[j].to_dy());
            r = r.sub(&p);
            s = s.add(&p.abs());
        }
        for (m, v) in [(&mut worst, r), (&mut sa, s), (&mut sb, b[i].to_dy())] {
            if v.cmp_abs(m) == Ordering::Greater {
                *m = v.abs();
            }
        }
    }
    let bound = sa.add(&sb).mul(&Dy::from_f64(c)).ldexp(-64 * N as i64);
    if worst.cmp_abs(&bound) == Ordering::Greater {
        Err(format!(
            "N={N} n={n} {what}: residual {:.3e} times the bound",
            ratio(&worst, &bound)
        ))
    } else {
        Ok(())
    }
}

/// max_j |x_j - want_j| within c u max_j |want_j|
fn near<const N: usize>(what: &str, x: &[Big<N>], want: &[Big<N>], c: f64) -> Result<(), String> {
    let zero = Dy::from_f64(0.0);
    let (mut err, mut size) = (zero.clone(), zero);
    for (xi, wi) in x.iter().zip(want) {
        let e = xi.to_dy().sub(&wi.to_dy());
        if e.cmp_abs(&err) == Ordering::Greater {
            err = e.abs();
        }
        if wi.to_dy().cmp_abs(&size) == Ordering::Greater {
            size = wi.to_dy().abs();
        }
    }
    let bound = size.mul(&Dy::from_f64(c)).ldexp(-64 * N as i64);
    if err.cmp_abs(&bound) == Ordering::Greater {
        Err(format!(
            "N={N} n={} {what}: error {:.3e} times the bound",
            x.len(),
            ratio(&err, &bound)
        ))
    } else {
        Ok(())
    }
}

fn factor<const N: usize>(what: &str, a: &[Big<N>], n: usize) -> Result<BigLu<N>, String> {
    BigLu::factor(a, n, false).map_err(|e| format!("N={N} n={n} {what}: {e}"))
}

/// A singular matrix is reported at the column of its zero pivot.
fn lu_singular<const N: usize>(seed: u64) -> Result<(), String> {
    let mut r = Rng(seed);
    let n = 5;
    // the zero pivot comes last, where no division would fail if it went unreported
    let mut a: Vec<Big<N>> = (0..n * n).map(|_| rnd(&mut r, 4)).collect();
    for i in 0..n {
        a[i * n + n - 1] = Big::ZERO;
    }
    let rank1: Vec<Big<N>> = [1.0, 2.0, 3.0, 2.0, 4.0, 6.0, 4.0, 8.0, 12.0]
        .map(Big::from_f64)
        .to_vec();
    for (what, a, n, col) in [("zero last column", &a, n, n - 1), ("rank one", &rank1, 3, 1)] {
        match BigLu::factor(a, n, false) {
            Err(e) if e == format!("singular pivot at column {col}") => {}
            Err(e) => return Err(format!("N={N} {what}: {e}")),
            Ok(_) => return Err(format!("N={N} {what}: factored")),
        }
    }
    Ok(())
}

/// Planted solutions and residuals: integer systems whose right sides are exact, and full-width ones.
fn lu_planted<const N: usize>(seed: u64) -> Result<(), String> {
    let mut r = Rng(seed);
    for n in [1usize, 2, 3, 5, 8, 13, 24] {
        let c = 8.0 * n as f64;
        let a: Vec<Big<N>> = (0..n * n).map(|_| Big::from_f64(small_int(&mut r, 20))).collect();
        let want: Vec<Big<N>> = (0..n).map(|_| Big::from_f64(small_int(&mut r, 20))).collect();
        let mut b = vec![Big::ZERO; n];
        Big::matvec(&a, n, n, &want, &mut b);
        let mut x = b.clone();
        factor("planted", &a, n)?.solve(&mut x);
        near("planted", &x, &want, (1u64 << 24) as f64 * n as f64)?;
        residual("planted", &a, None, &x, &b, c)?;

        let a: Vec<Big<N>> = (0..n * n).map(|_| rnd(&mut r, 4)).collect();
        let b: Vec<Big<N>> = (0..3 * n).map(|_| rnd(&mut r, 4)).collect();
        let lu = factor("full width", &a, n)?;
        let mut many = b.clone();
        lu.solve_many(&mut many, 3, false);
        for (k, row) in many.chunks(n).enumerate() {
            let mut x = b[k * n..(k + 1) * n].to_vec();
            lu.solve(&mut x);
            if x != row {
                return Err(format!("N={N} n={n}: solve_many differs from solve in right side {k}"));
            }
            residual("full width", &a, None, &x, &b[k * n..(k + 1) * n], c)?;
        }
    }
    Ok(())
}

/// Pivots that only an exact comparison finds: every entry beyond the range of f64, above it or below it, the first
/// one 64 N + 64 bits smaller than the rest. Run for N up to 8, where that one is still beyond f64's range.
fn lu_swaps<const N: usize>(seed: u64) -> Result<(), String> {
    let mut r = Rng(seed);
    let gap = 64 * N as i64 + 64;
    for e in [2000i64, -2000] {
        for n in [2usize, 3, 6] {
            let mut a: Vec<Big<N>> = (0..n * n)
                .map(|_| Big::from_f64(small_int(&mut r, 20)).ldexp(e))
                .collect();
            a[0] = a[0].ldexp(-gap);
            assert!(a
                .iter()
                .all(|v| v.to_f64().abs() == if e > 0 { f64::INFINITY } else { 0.0 }));
            let want: Vec<Big<N>> = (0..n).map(|_| Big::from_f64(small_int(&mut r, 20))).collect();
            let mut b = vec![Big::ZERO; n];
            Big::matvec(&a, n, n, &want, &mut b);
            let mut x = b.clone();
            let what = format!("entries near 2^{e}");
            factor(&what, &a, n)?.solve(&mut x);
            near(&what, &x, &want, (1u64 << 24) as f64 * n as f64)?;
            residual(&what, &a, None, &x, &b, 8.0 * n as f64)?;
        }
    }
    Ok(())
}

/// (a + diag(d)) x = b, the shift added exactly: [[1, 1], [1, 1]] + diag(0, eps) with eps below half an ulp of 1
/// is singular once rounded, and has the pivots 1 and eps exactly.
fn lu_shifted<const N: usize>(seed: u64) -> Result<(), String> {
    let one = Big::<N>::ONE;
    let eps = one.ldexp(-64 * N as i64 - 20);
    let lu = BigLu::factor_shifted(&[one; 4], &[Big::ZERO, eps], 2, false)
        .map_err(|e| format!("N={N} shift below the ulp: {e}"))?;
    let mut x = [Big::ZERO, eps];
    lu.solve(&mut x);
    if lu.pivots() != [one, eps] || x != [-one, one] {
        return Err(format!("N={N} shift below the ulp: pivots {:?}, x {x:?}", lu.pivots()));
    }
    let mut r = Rng(seed);
    for n in [3usize, 13] {
        let a: Vec<Big<N>> = (0..n * n).map(|_| rnd(&mut r, 4)).collect();
        let d: Vec<Big<N>> = (0..n).map(|_| rnd(&mut r, 4)).collect();
        let b: Vec<Big<N>> = (0..n).map(|_| rnd(&mut r, 4)).collect();
        let mut x = b.clone();
        BigLu::factor_shifted(&a, &d, n, false)
            .map_err(|e| format!("N={N} n={n} shifted: {e}"))?
            .solve(&mut x);
        residual("shifted", &a, Some(&d), &x, &b, 8.0 * n as f64)?;
    }
    Ok(())
}

/// f on a pool of `threads` threads, with this thread's mutation selected on the thread that runs it
fn in_pool<T: Send>(threads: usize, f: impl FnOnce() -> T + Send) -> T {
    let pool = rayon::ThreadPoolBuilder::new().num_threads(threads).build().unwrap();
    #[cfg(feature = "mutate")]
    let f = {
        use multidouble::big::mutate;
        let id = mutate::get();
        move || {
            mutate::set(id);
            let out = f();
            mutate::set(0);
            out
        }
    };
    pool.install(f)
}

/// The parallel factorization, solves and product have the serial bits on one thread and on four.
fn lu_threads<const N: usize>(seed: u64) -> Result<(), String> {
    let mut r = Rng(seed);
    let n = 24;
    let a: Vec<Big<N>> = (0..n * n).map(|_| rnd(&mut r, 4)).collect();
    let b: Vec<Big<N>> = (0..3 * n).map(|_| rnd(&mut r, 4)).collect();
    let run = |par: bool| {
        let lu = BigLu::factor(&a, n, par);
        let mut x = b.clone();
        if let Ok(lu) = &lu {
            lu.solve_many(&mut x, 3, par);
        }
        let mut y = vec![Big::ZERO; n];
        if par {
            Big::matvec_par(&a, n, n, &b[..n], &mut y);
        } else {
            Big::matvec(&a, n, n, &b[..n], &mut y);
        }
        (lu, x, y)
    };
    let serial = run(false);
    serial.0.as_ref().map_err(|e| format!("N={N} threads: {e}"))?;
    for threads in [1, 4] {
        if in_pool(threads, || run(true)) != serial {
            return Err(format!(
                "N={N}: the parallel run on {threads} threads differs from the serial one"
            ));
        }
    }
    let mut y = vec![Big::<N>::ONE; 2];
    Big::matvec_par(&[], 2, 0, &[], &mut y);
    eq("matvec_par with no columns", y[1], Big::ZERO)
}

fn lu_suite<const N: usize>(seed: u64) -> Result<(), String> {
    lu_singular::<N>(seed)?;
    lu_planted::<N>(seed + 1)?;
    lu_shifted::<N>(seed + 2)?;
    lu_threads::<N>(seed + 3)
}

fn all(seed: u64) -> Result<(), String> {
    exps::<2, 4>(seed)?;
    exps::<8, 10>(seed)?;
    exps::<13, 15>(seed)?;
    exps::<17, 19>(seed)?;
    suite::<2>(seed)?;
    suite::<3>(seed)?;
    suite::<4>(seed)?;
    suite::<7>(seed)?;
    suite::<8>(seed)?;
    suite::<10>(seed)?;
    suite::<13>(seed)?;
    suite::<14>(seed)?;
    suite::<15>(seed)?;
    suite::<17>(seed)?;
    suite::<19>(seed)?;
    // every N has its own unrolled product
    arith::<5>(seed, 240)?;
    arith::<6>(seed, 240)?;
    arith::<9>(seed, 240)?;
    arith::<11>(seed, 240)?;
    arith::<12>(seed, 240)?;
    arith::<16>(seed, 240)?;
    arith::<18>(seed, 240)?;
    lu_swaps::<2>(seed)?;
    lu_swaps::<4>(seed)?;
    lu_swaps::<8>(seed)?;
    lu_suite::<2>(seed)?;
    lu_suite::<4>(seed)?;
    lu_suite::<8>(seed)?;
    lu_suite::<15>(seed)?;
    lu_suite::<17>(seed)
}

/// atanh(1/n) by its series
fn atanh_inv(n: i64) -> Big<19> {
    let (n, mut s) = (Big::<19>::from_i64(n), Big::<19>::ZERO);
    let mut t = Big::<19>::ONE / n;
    for j in 0..600 {
        s = s + t / Big::from_i64(2 * j + 1);
        t = t / (n * n);
    }
    s
}

#[test]
fn ln2_against_atanh() {
    let k = Big::<19>::from_i64;
    let s = k(18) * atanh_inv(26) - k(2) * atanh_inv(4801) + k(8) * atanh_inv(8749);
    let d = (k(2).ln() - s).abs();
    assert!(
        d < Big::pow2(4 - 64 * 19),
        "off by {:e} ulp",
        (d * Big::pow2(64 * 19)).to_f64()
    );
}

#[test]
fn arithmetic_is_exact_and_correctly_rounded() {
    all(0x5eed).unwrap();
}

#[test]
fn f64_conversions() {
    let mut r = Rng(11);
    let mut xs = vec![
        0.0,
        1.0,
        -1.0,
        0.5,
        5e-324,
        -5e-324,
        f64::MIN_POSITIVE,
        2.225_073_858_507_201e-308,
        f64::MAX,
        1e300,
    ];
    for _ in 0..4000 {
        let b = r.next_u64();
        let x = f64::from_bits(b);
        if x.is_finite() {
            xs.push(x);
        }
    }
    for x in xs {
        let v = Big::<8>::from_f64(x);
        assert_eq!(
            v.to_f64().to_bits(),
            x.to_bits().max(if x == 0.0 { 0 } else { x.to_bits() }),
            "{x}"
        );
        assert_eq!(v.to_dy().to_f64(), x);
    }
    // rounding of a longer number to f64: ties to even, subnormals, overflow
    let mut r = Rng(12);
    for _ in 0..3000 {
        let a: Big<8> = rnd(&mut r, 1100);
        assert_eq!(a.to_f64(), a.to_dy().to_f64(), "{a:?}");
    }
    assert_eq!(Big::<8>::pow2(1024).to_f64(), f64::INFINITY);
    assert_eq!((-Big::<8>::pow2(1100)).to_f64(), f64::NEG_INFINITY);
    assert_eq!(Big::<8>::pow2(-1100).to_f64(), 0.0);
}

#[test]
fn multi_double_conversions() {
    let mut r = Rng(13);
    for _ in 0..300 {
        let x = Big::<8>::from_f64(r.sym() * 1e5)
            + Big::<8>::from_f64(r.sym() * 1e-12)
            + Big::<8>::from_f64(r.sym() * 1e-30)
            + Big::<8>::from_f64(r.sym() * 1e-50);
        let q = x.to_qd();
        assert_eq!(Big::<8>::from_qd(q).to_qd(), q);
        let o = x.to_od();
        assert_eq!(Big::<8>::from_od(o), x, "od holds 424 bits, x has few");
        let d = x.to_dd();
        assert_eq!(Big::<8>::from_dd(d).to_dd(), d);
        // widths
        let w: Big<10> = x.resize();
        assert_eq!(w.resize::<8>(), x);
        let n: Big<3> = x.resize();
        assert_eq!(n, Big::<3>::from_dy(&x.to_dy()));
    }
    let q = QD::new([1.0, 1e-17, 1e-34, 1e-51]);
    assert_eq!(Big::<8>::from_qd(q).to_qd(), q);
    // the exact sum lies just above a tie at 128 bits: rounding the parts one by one would lose the last of them
    let q = QD::new([1.0, 2f64.powi(-128), 2f64.powi(-256), 0.0]);
    let up = Big::<2>::ONE + Big::pow2(-127);
    assert_eq!(Big::<2>::from_qd(q), up);
    assert_eq!(Big::<2>::from_od(OD::from_qd(q)), up);
    let o = OD::from_f64(1.0) / OD::from_f64(3.0);
    assert_eq!(Big::<8>::from_od(o).to_od(), o);
}

const E: &str = "2.71828182845904523536028747135266249775724709369995957496696762772407663035354759457138217852516642742746639193200305992181741359662904357290033429526059563073813232862794349076323382988075319525101901157383418793070215408914993488416750924476146066808226480016847741185374234544243710753907774499207";
const PI: &str = "3.14159265358979323846264338327950288419716939937510582097494459230781640628620899862803482534211706798214808651328230664709384460955058223172535940812848111745028410270193852110555964462294895493038196442881097566593344612847564823378678316527120190914564856692346034861045432664821339360726024914127";
const LN2: &str = "0.69314718055994530941723212145817656807550013436025525412068000949339362196969471560586332699641868754200148102057068573368552023575813055703267075163507596193072757082837143519030703862389167347112335011536449795523912047517268157493206515552473413952588295045300709532636664265410423915781495204374";
const SQRT2: &str = "1.41421356237309504880168872420969807856967187537694807317667973799073247846210703885038753432764157273501384623091229702492483605585073721264412149709993583141322266592750559275579995050115278206057147010955997160597027453459686201472851741864088919860955232923048430871432145083976260362799525140799";
const SQRT_E: &str = "1.64872127070012814684865078781416357165377610071014801157507931164066102119421560863277652005636664300286663775630779700467116697521960915984097145249005979692942265909840391471994846465948924489686890533641846572084106665685980008892498121171228737521497219551197160903409111561979986983996064265509";

fn ulps<const N: usize>(a: Big<N>, b: Big<N>) -> f64 {
    let d = a.to_dy().sub(&b.to_dy());
    if d.is_zero() {
        return 0.0;
    }
    let u = Dy::from_f64(1.0).ldexp(b.exponent() - 64 * N as i64);
    // d / u as f64: both are dyadic
    let q = d.abs();
    let (f, k) = q.approx().unwrap();
    let (g, l) = u.approx().unwrap();
    f / g * 2f64.powi((k - l) as i32)
}

fn known<const N: usize>() {
    let digits = (64.0 * N as f64 * std::f64::consts::LOG10_2) as usize - 2;
    for (s, name) in [(E, "e"), (PI, "pi"), (LN2, "ln2"), (SQRT2, "sqrt2"), (SQRT_E, "sqrt e")] {
        let v = Big::<N>::parse(s).unwrap();
        let back = v.to_sci(digits);
        let want: String = s
            .chars()
            .filter(char::is_ascii_digit)
            .skip_while(|&c| c == '0')
            .collect();
        let got: String = back
            .split('e')
            .next()
            .unwrap()
            .chars()
            .filter(char::is_ascii_digit)
            .collect();
        assert!(want.starts_with(&got[..digits - 2]), "{name} N={N}: {back}");
    }
    let e = Big::<N>::parse(E).unwrap();
    let pi = Big::<N>::parse(PI).unwrap();
    let s2 = Big::<N>::parse(SQRT2).unwrap();
    let l2 = Big::<N>::parse(LN2).unwrap();
    let se = Big::<N>::parse(SQRT_E).unwrap();
    assert!(ulps(Big::<N>::from_u64(2).sqrt(), s2) == 0.0, "sqrt 2 N={N}");
    let half = Big::<N>::from_f64(0.5);
    let x = half.exp();
    assert!(ulps(x, se) <= 256.0, "exp(1/2) N={N}: {}", ulps(x, se));
    let x = Big::<N>::ONE.exp();
    assert!(ulps(x, e) <= 256.0, "exp(1) N={N}: {}", ulps(x, e));
    let x = Big::<N>::from_u64(2).ln();
    assert!(ulps(x, l2) <= 512.0, "ln 2 N={N}: {}", ulps(x, l2));
    let x = e.ln();
    assert!(
        (x - Big::ONE).abs().to_f64() < 1e-3 * 2f64.powi(-(64 * N as i32) + 20),
        "ln e N={N}"
    );
    let _ = pi;
}

#[test]
fn known_digits() {
    known::<2>();
    known::<8>();
    known::<10>();
    known::<13>();
    known::<15>();
}

#[test]
fn decimal_round_trip() {
    let mut r = Rng(21);
    for _ in 0..200 {
        let d = 1 + (r.next_u64() % 9) as usize;
        let mut s = format!("{}", d);
        for _ in 0..99 {
            s.push((b'0' + (r.next_u64() % 10) as u8) as char);
        }
        let e = (r.next_u64() % 2000) as i64 - 1000;
        let t = format!("{}.{}e{}", &s[..1], &s[1..], e);
        let v = Big::<8>::parse(&t).unwrap();
        let back = v.to_sci(100);
        assert_eq!(
            back,
            format!(
                "{}.{}e{}{:02}",
                &s[..1],
                &s[1..],
                if e < 0 { '-' } else { '+' },
                e.abs()
            ),
            "{t}"
        );
    }
    assert_eq!(Big::<8>::parse("0.125").unwrap(), Big::pow2(-3));
    assert_eq!(Big::<8>::parse(" -2.5e3 ").unwrap(), Big::from_f64(-2500.0));
    assert!(Big::<8>::parse("x").is_err());
    assert!(Big::<8>::parse("").is_err());
    assert!(Big::<8>::parse("1e99999999").is_err());
    assert_eq!(Big::<8>::parse("0").unwrap(), Big::ZERO);
    assert_eq!(Big::<8>::ZERO.to_sci(5), "0.0000e+00");
    assert_eq!(Big::<8>::from_f64(1.5e-5).to_sci(5), "1.5000e-05");
    assert_eq!(Big::<8>::from_f64(-1.5e-5).to_sci(5), "-1.5000e-05");
}

fn exp_err<const N: usize, const M: usize>(r: &mut Rng) -> (f64, f64) {
    let (mut we, mut wl) = (0f64, 0f64);
    for _ in 0..40 {
        let x = Big::<N>::from_f64(r.sym() * 50.0);
        let wide: Big<M> = x.resize();
        let want: Big<N> = wide.exp().resize();
        we = we.max(ulps(x.exp(), want));
        let p = Big::<N>::from_f64(r.unit() * 100.0 + 1e-3);
        let wide: Big<M> = p.resize();
        let l: Big<N> = wide.ln().resize();
        let lu = ulps(p.ln(), l) * l.abs().to_f64().clamp(1e-300, 1.0);
        wl = wl.max(lu);
    }
    (we, wl)
}

#[test]
fn exp_and_ln() {
    let mut r = Rng(31);
    let (e8, l8) = exp_err::<8, 10>(&mut r);
    let (e13, l13) = exp_err::<13, 15>(&mut r);
    assert!(e8 <= 256.0 && e13 <= 256.0, "exp errors {e8} {e13} ulp");
    assert!(l8 <= 512.0 && l13 <= 512.0, "ln errors {l8} {l13} ulp");
    for _ in 0..40 {
        let x = Big::<10>::from_f64(r.unit() * 1e6 + 1e-6).ldexp((r.next_u64() % 400) as i64 - 200);
        let y = x.ln().exp();
        assert!(ulps(y, x) <= 1024.0 * x.ln().abs().to_f64().max(1.0), "exp(ln x)");
    }
    let (a, b) = (Big::<10>::from_f64(0.3), Big::<10>::from_f64(-1.7));
    assert!(ulps(a.exp() * b.exp(), (a + b).exp()) <= 1024.0);
}

#[test]
fn empty_and_zero_sums() {
    let z = [Big::<2>::ZERO; 3];
    assert_eq!(Big::<2>::dot(&[], &[]), Big::ZERO);
    assert_eq!(Big::dot(&z, &[Big::ONE; 3]), Big::ZERO);
}

#[test]
fn exp_of_tiny_arguments() {
    for x in [Big::<2>::pow2(-(1i64 << 61)), Big::pow2(-200), Big::pow2(-130)] {
        assert_eq!(x.exp(), Big::ONE);
        assert_eq!((-x).exp(), Big::ONE);
    }
    let up = Big::<2>::pow2(-127);
    assert_eq!(up.exp(), Big::ONE + up);
}

#[test]
#[should_panic(expected = "argument out of range")]
fn exp_refuses_a_large_argument() {
    let _ = Big::<2>::pow2(50).exp();
}

#[test]
#[should_panic(expected = "exponent out of range")]
fn to_sci_refuses_a_huge_exponent() {
    let _ = Big::<2>::pow2(1_000_000_000_000).to_sci(5);
}

#[test]
fn real_trait() {
    assert_eq!(<Big<8> as Real>::NAME, "big");
    assert_eq!(<Big<8> as Real>::ROUNDOFF, 2f64.powi(-512));
    assert_eq!(<Big<8> as Real>::UNIT, 2f64.powi(-511));
    assert_eq!(<Big<8> as Real>::ZERO.to_f64(), 0.0);
    assert_eq!(<Big<8> as Real>::ONE.to_f64(), 1.0);
    assert_eq!(<Big<8> as Real>::recip_int(3), Big::<8>::ONE / Big::from_u64(3));
    assert_eq!(
        <Big<8> as Real>::from_ratio(-7, 3),
        Big::<8>::from_i64(-7) / Big::from_u64(3)
    );
    let third = Big::<8>::ONE / Big::from_f64(3.0);
    assert!(ulps(third * Big::from_f64(3.0), Big::ONE) <= 1.0);
    let mut r = Rng(5);
    let a: Vec<Big<8>> = (0..9).map(|_| rnd(&mut r, 4)).collect();
    let b: Vec<Big<8>> = (0..9).map(|_| rnd(&mut r, 4)).collect();
    assert_eq!(<Big<8> as Real>::cauchy(&a, &b, 8), Big::cauchy(&a, &b, 8));
    // exp(t) as a series has the coefficients 1/k!
    let one = Ser::<Big<8>, 20>::var(Big::ZERO);
    let _ = one;
    let mut e = Ser::<Big<8>, 20>::cst(Big::ONE);
    let t = Ser::<Big<8>, 20>::var(Big::ZERO);
    let mut term = Ser::<Big<8>, 20>::cst(Big::ONE);
    for k in 1..20 {
        term = (term * t) * Ser::cst(<Big<8> as Real>::recip_int(k));
        e = e + term;
    }
    let mut f = Big::<8>::ONE;
    for k in 0..20u64 {
        if k > 0 {
            f = f * Big::from_u64(k);
        }
        assert!(ulps(e.get(k as usize), Big::ONE / f) <= 4.0, "coefficient {k}");
    }
}

#[test]
fn an_ulp_off_is_seen() {
    let mut r = Rng(3);
    let a: Big<8> = rnd(&mut r, 10);
    let b: Big<8> = rnd(&mut r, 10);
    let c = a * b;
    let off = c + c.ldexp(-512);
    assert!(eq("x", off, c).is_err());
}

#[cfg(feature = "mutate")]
#[test]
fn controls_fail() {
    use multidouble::big::mutate;
    for id in (1..=mutate::N).filter(|&id| mutate::reached(id)) {
        mutate::set(id);
        let bad = all(0x5eed).is_err();
        mutate::set(0);
        assert!(bad, "mutation {id} ({}) not seen", mutate::NAMES[id as usize]);
    }
    assert!(all(0x5eed).is_ok());
}
