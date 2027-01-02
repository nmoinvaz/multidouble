//! Proved bounds on the errors of the products of [`crate::dot`]; [`dd_dot_bound`] says what they ask for.
/// 2^-106
const U2: f64 = 1.0 / (1u128 << 106) as f64;

/// A proved bound on the error of [`super::dd_dot`] on n terms, for computations that need more than an estimate: a
/// number c, rounded up, with |computed - exact| <= c sum_i |x_i y_i|, where x_i y_i are the exact products of the
/// terms' values hi + lo. None past n = 2^24, where nothing is proved.
///
/// By default c is 2^-106 (1 + 2^-37). With `fast` it is 6, 9, 15, 27, 35, 48 and 86 times 2^-106 at 1, 2, 4, 8, 16,
/// 32 and 64 terms, each with a 2^31st of it for roundings, and at most 88 times.
///
/// **What it asks for.** No underflow or overflow, and terms whose parts meet |lo| <= 2^-53 |hi|. Every normalized
/// pair does, and so does every result of these products. Whoever forms the sum of the sizes in floating point must
/// round it up.
///
/// **Where the proofs stand.** In `paper/lean/ExpansionBounds` of the repository, checked by Lean 4, and as
/// propositions in the paper beside it:
///
/// - `FastDotBound.lean`, theorem `fastDot_53_gen`, for `fast`;
/// - `ExactDotBound.lean`, theorems `exactDot_53` and `exactRow_53`, for the default sums;
/// - `OzakiDDRound.lean`, theorem `ozaki_dd`, for the default matrix products by Ozaki scheme II. It takes the scaled
///   entries and their residues as hypotheses, which theorems of `OzakiDD.lean` give: no single theorem runs from the
///   matrices to the result.
///
/// They model the algorithms step for step with an unbounded range of exponents. The loops over rows and columns and
/// the equality of a SIMD lane with the scalar code are not part of them. The tests in `src/dot/model.rs` compare the
/// code with the definitions of the proofs bit for bit, loops and lanes included, on every backend.
pub fn dd_dot_bound(n: usize, fast: bool) -> Option<f64> {
    if n > 1 << 24 {
        return None;
    }
    Some(match fast {
        _ if n == 0 => 0.0,
        true => fast_sum(n),
        false => ONCE,
    })
}

/// [`dd_dot_bound`] for each entry of [`super::dd_matvec`], A with m columns, under the same conditions: for m up to
/// 2^21 by default and up to 2^24 with `fast`
pub fn dd_matvec_bound(m: usize, fast: bool) -> Option<f64> {
    if fast || m <= 1 << 21 {
        dd_dot_bound(m, fast)
    } else {
        None
    }
}

/// [`dd_matvec_bound`] for each entry of [`super::dd_matmul`], A (n, m) by B (m, k), under the same conditions, also
/// where Ozaki scheme II forms the default products. n and k do not change it.
pub fn dd_matmul_bound(n: usize, m: usize, k: usize, fast: bool) -> Option<f64> {
    // Ozaki scheme II loses 9/8 (1 + 2^-10) 2^-175 before the rounding, less than the ordered sums' 2^-143
    let _ = (n, k);
    dd_matvec_bound(m, fast)
}

/// a sum rounded once to double-double, 2^-106, and the 2^-143 that it loses before
const ONCE: f64 = U2 * (1.0 + 1.0 / (1u64 << 37) as f64);

/// (1 + 2^-32) (C_R + F_K + 3 (L - 1)) 2^-106 for R steps in a run, K runs and L lanes in use, 1 <= n <= 2^24
fn fast_sum(n: usize) -> f64 {
    let (r, k, l) = (n.div_ceil(8).min(8), n.div_ceil(64), n.min(8));
    let run = if r == 1 { 6 } else { (r + 2) * (r + 5) / 2 };
    let fold = if k == 1 {
        0.0
    } else {
        1.0 + (k as u64 + 4).pow(3) as f64 / 3.0 * (f64::EPSILON / 2.0)
    };
    // 2^-31 where the theorem has 2^-32 covers the few roundings here
    ((run + 3 * (l - 1)) as f64 + fold) * (1.0 + 1.0 / (1u64 << 31) as f64) * U2
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::dot::{by_ozaki, dd_dot, dd_matmul, dd_matvec, OZAKI_MIN};
    use crate::exact::Dy;

    /// |computed - exact| over sum |x y| of a sum's hi and lo, in units of 2^-106
    fn error(x: (&[f64], &[f64]), y: (&[f64], &[f64]), got: (f64, f64)) -> f64 {
        let pair = |v: (&[f64], &[f64]), i: usize| Dy::from_f64(v.0[i]).add(&Dy::from_f64(v.1[i]));
        let terms = (0..x.0.len()).map(|i| pair(x, i).mul(&pair(y, i)));
        let (sum, size) = terms.fold((Dy::zero(), 0.0), |(s, a), t| (s.add(&t), a + t.to_f64().abs()));
        let miss = sum.sub(&Dy::from_f64(got.0)).sub(&Dy::from_f64(got.1));
        miss.to_f64().abs() / size / U2
    }

    /// 64 normalized terms, all but every eighth of them zero, whose roundings in one lane of the fast sums add up
    fn hard() -> [Vec<f64>; 4] {
        let x = [
            1.000046504108158,
            1.0941375490288104e-16,
            1.0250396628361277e-16,
            8.001795130631114e-17,
            1.076889776073136e-16,
            1.0663888324488766e-16,
            8.084859946496744e-17,
            7.403649729568528e-17,
        ];
        let mut v: [Vec<f64>; 4] = std::array::from_fn(|_| vec![0.0; 64]);
        for (k, x) in x.into_iter().enumerate() {
            (v[0][8 * k], v[2][8 * k]) = (x, 1.0);
        }
        (v[1][0], v[2][0], v[3][0]) = (1.1102230246004987e-16, 1.0000000000003448, 1.103358214170112e-16);
        v
    }

    /// Pass: the products of `hard` with fast err by 30.8 to 31 2^-106, and by default a sum next to a midpoint of its
    /// rounding by 0.49 to 0.5 2^-106, both within the bounds. Controls: a tenth of either bound does not hold, nor
    /// does the 21 2^-106 that random terms suggest for the fast sums.
    #[test]
    fn planted_sums_come_near_the_bounds() {
        let [xh, xl, yh, yl] = hard();
        let (x, y) = ((&xh[..], &xl[..]), (&yh[..], &yl[..]));
        let v = dd_dot(x, y, true);
        let (mh, ml) = dd_matmul(1, 64, 1, x, y, true);
        let (vh, vl) = dd_matvec(1, 64, x, y, true);
        let c = dd_dot_bound(64, true).unwrap() / U2;
        for got in [(v.hi, v.lo), (mh[0], ml[0]), (vh[0], vl[0])] {
            let e = error(x, y, got);
            assert!(30.8 < e && e < 31.0 && e <= c, "{e}");
            assert!(e > c / 10.0 && e > 21.0);
        }
        // 1 + (2^-53 - 2^-106) + almost half a unit of the last place of that
        let u = f64::EPSILON / 2.0;
        let (h, one, l) = ([1.0, u - u * u, u * u * 0.499], [1.0; 3], [0.0; 3]);
        let d = dd_dot((&h, &l), (&one, &l), false);
        let (e, c) = (
            error((&h, &l), (&one, &l), (d.hi, d.lo)),
            dd_dot_bound(3, false).unwrap() / U2,
        );
        assert!(0.49 < e && e <= 0.5 && e <= c, "{e}");
        assert!(e > c / 10.0);
    }

    /// Pass: in a default product by Ozaki scheme II, rows that sum to a number next to a midpoint of its rounding err
    /// by 0.49 to 0.5 2^-106, within the bound. Control: a tenth of it does not hold.
    #[test]
    fn a_planted_product_by_ozaki_comes_near_the_bound() {
        let (n, u) = (OZAKI_MIN, f64::EPSILON / 2.0);
        assert!(by_ozaki(n, n, n));
        let (mut a, b, zero) = (vec![0.0; n * n], vec![1.0; n * n], vec![0.0; n * n]);
        for row in a.chunks_exact_mut(n) {
            (row[0], row[1], row[2]) = (1.0, u - u * u, u * u * 0.499);
        }
        let (h, l) = dd_matmul(n, n, n, (&a, &zero), (&b, &zero), false);
        let c = dd_matmul_bound(n, n, n, false).unwrap() / U2;
        for i in [0, n * n / 2, n * n - 1] {
            let e = error((&a[..n], &zero[..n]), (&b[..n], &zero[..n]), (h[i], l[i]));
            assert!(0.49 < e && e <= 0.5 && e <= c && e > c / 10.0, "{e}");
        }
    }

    /// Pass: at every length tried the fast bound is at least the theorem's rational, in units of 2^-106 / (3 2^53),
    /// and at most 2^-30 of it above. Control: the same without the factor for its roundings is below some of them.
    #[test]
    fn the_fast_bound_is_the_theorem_rounded_up() {
        let mut low = 0;
        for n in (1usize..=200).chain((8..=24).flat_map(|e| [(1 << e) - 1, 1 << e])) {
            let (r, k, l) = (n.div_ceil(8).min(8) as u128, n.div_ceil(64) as u128, n.min(8) as u128);
            let run = if r == 1 { 6 } else { (r + 2) * (r + 5) / 2 } + 3 * (l - 1);
            let fold = if k == 1 { 0 } else { (3 << 53) + (k + 4).pow(3) };
            // times 2^32 + 1 for the factor 1 + 2^-32, below 2^98
            let want = (run * (3 << 53) + fold) * ((1 << 32) + 1);
            let of = |c: f64| (c / U2 * (1u64 << 32) as f64) * (3u64 << 53) as f64;
            let got = of(dd_dot_bound(n, true).unwrap());
            assert!(got as u128 >= want && got <= want as f64 * (1.0 + 1e-9), "{n}");
            low += usize::from((of(fast_sum(n) / (1.0 + 1.0 / (1u64 << 31) as f64)) as u128) < want);
            assert!(got <= of(88.0 * U2));
        }
        assert!(low > 0);
    }

    /// Pass: no bound past the lengths of the theorems
    #[test]
    fn no_bound_where_none_is_proved() {
        for fast in [false, true] {
            assert!(dd_dot_bound(1 << 24, fast).is_some() && dd_dot_bound((1 << 24) + 1, fast).is_none());
            assert_eq!(dd_dot_bound(0, fast), Some(0.0));
        }
        assert!(dd_matvec_bound(1 << 21, false).is_some() && dd_matvec_bound((1 << 21) + 1, false).is_none());
        assert_eq!(dd_matvec_bound(1 << 24, true), dd_dot_bound(1 << 24, true));
        assert_eq!(dd_matmul_bound(1, 1 << 21, 1, false), Some(ONCE));
        assert_eq!(dd_matmul_bound(1, (1 << 21) + 1, 1, false), None);
    }
}
