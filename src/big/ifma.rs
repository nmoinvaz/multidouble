//! The limb products of a sum of products eight at a time, one pair per lane, with AVX-512 IFMA: the significands
//! split into 52-bit limbs, every partial product's low and high 52 bits added into its column (at most 2 L terms
//! below 2^52 a column, no overflow for L <= 24), one carry pass, and the 52-bit limbs joined back into 64-bit words.
//! Each product is the exact integer, as [`super::mul_limbs`] gives it.
use super::{MAX_N, TMP};
use std::arch::x86_64::*;

/// the smallest N whose sums take their products from here
pub(super) const MIN_N: usize = 4;

/// 52-bit limbs of the largest significand
const LMAX: usize = (64 * MAX_N).div_ceil(52);

const M52: i64 = (1 << 52) - 1;

/// whether this CPU runs [`products`]
pub(super) fn available() -> bool {
    std::arch::is_x86_feature_detected!("avx512f") && std::arch::is_x86_feature_detected!("avx512ifma")
}

#[target_feature(enable = "avx512f")]
#[inline]
fn ld(x: &[u64; 8]) -> __m512i {
    // SAFETY: x is 64 readable bytes; the load has no alignment requirement
    unsafe { _mm512_loadu_si512(x.as_ptr() as *const _) }
}

#[target_feature(enable = "avx512f")]
#[inline]
fn st(x: __m512i) -> [u64; 8] {
    let mut o = [0u64; 8];
    // SAFETY: o is 64 writable bytes; the store has no alignment requirement
    unsafe { _mm512_storeu_si512(o.as_mut_ptr() as *mut _, x) };
    o
}

/// the 52-bit limbs of the eight significands x[.][k], low first
#[target_feature(enable = "avx512f")]
#[inline]
fn to52<const N: usize>(x: &[[u64; 8]; N]) -> [__m512i; LMAX] {
    let m = _mm512_set1_epi64(M52);
    let mut v = [_mm512_setzero_si512(); LMAX];
    for (i, vi) in v.iter_mut().enumerate().take((64 * N).div_ceil(52)) {
        let (q, r) = (52 * i / 64, (52 * i % 64) as i64);
        let mut y = _mm512_srlv_epi64(ld(&x[q]), _mm512_set1_epi64(r));
        if r > 12 && q + 1 < N {
            y = _mm512_or_si512(y, _mm512_sllv_epi64(ld(&x[q + 1]), _mm512_set1_epi64(64 - r)));
        }
        *vi = _mm512_and_si512(y, m);
    }
    v
}

/// out[w][k] = word w of a[k] b[k], for the significands a[i][k] and b[i][k] (limb i of pair k), w < 2N. `drop_carry`
/// drops the carry out of one 52-bit column, the control `mutate::IFMA_DROP_CARRY`.
#[target_feature(enable = "avx512f,avx512ifma")]
pub(super) fn products<const N: usize>(
    a: &[[u64; 8]; N],
    b: &[[u64; 8]; N],
    out: &mut [[u64; 8]; TMP],
    drop_carry: bool,
) {
    let l = (64 * N).div_ceil(52);
    let (av, bv) = (to52::<N>(a), to52::<N>(b));
    let mut acc = [_mm512_setzero_si512(); 2 * LMAX + 2];
    for i in 0..l {
        for j in 0..l {
            acc[i + j] = _mm512_madd52lo_epu64(acc[i + j], av[i], bv[j]);
            acc[i + j + 1] = _mm512_madd52hi_epu64(acc[i + j + 1], av[i], bv[j]);
        }
    }
    let m = _mm512_set1_epi64(M52);
    let mut c = _mm512_setzero_si512();
    for (k, x) in acc.iter_mut().enumerate().take(2 * l) {
        let t = _mm512_add_epi64(*x, c);
        *x = _mm512_and_si512(t, m);
        c = if drop_carry && k == l {
            _mm512_setzero_si512()
        } else {
            _mm512_srli_epi64::<52>(t)
        };
    }
    // word w is bits 64 w to 64 w + 63: from limb k = 64 w / 52 up, at most three limbs
    for (w, o) in out.iter_mut().enumerate().take(2 * N) {
        let (k, r) = (64 * w / 52, (64 * w % 52) as i64);
        let mut x = _mm512_srlv_epi64(acc[k], _mm512_set1_epi64(r));
        x = _mm512_or_si512(x, _mm512_sllv_epi64(acc[k + 1], _mm512_set1_epi64(52 - r)));
        if r > 40 {
            x = _mm512_or_si512(x, _mm512_sllv_epi64(acc[k + 2], _mm512_set1_epi64(104 - r)));
        }
        *o = st(x);
    }
}
