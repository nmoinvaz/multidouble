//! Fingerprints of results across the public API, for the bit-identity workflow (`.github/workflows/bitid.yml`). Each
//! item is a fixed computation whose outputs' bits are hashed by SHA-256, so every machine and build must print the same
//! hashes. Items on the lane types run on every backend this CPU has, which must give the same bits before the hash is
//! taken. The inputs come from an integer generator (splitmix64), the same on every machine. The items hash what the
//! crate forms in its own arithmetic: a value from the platform's libm, whose last bit Rust leaves to the platform,
//! would make the hashes differ. The f64 FFT's products are rounded to integers and do not show a twiddle that is one
//! ulp off, so its twiddle tables and the transform's largest distance from an integer are hashed themselves, apart
//! from the products' bits, with the log-determinants' ln and the complex log-determinant's pivots.
//!
//! `cargo run --release --example fingerprint -- [--perturb ITEM] [--plant twiddle|clu] [OUT]` writes the JSON to OUT,
//! or prints it. `--perturb ITEM` flips the lowest bit of ITEM's first output word before the hash, `--plant twiddle`
//! puts one twiddle of the f64 FFT one ulp off in the library and `--plant clu` every pivot's ln|u| of the complex
//! log-determinant: the controls of the workflow's comparison, never set otherwise.
#![allow(clippy::needless_range_loop)]
use multidouble::dd::DD;
use multidouble::dense::{self, DdMat, EighControl, InvControl, QrControl};
use multidouble::dv::DV;
use multidouble::field::Fl;
use multidouble::jet::{Jet, OJet, QJet};
use multidouble::linalg::{clu_pivots_control, ld_for, CluControl, DDLu, ODLu, QDLu};
use multidouble::od::OD;
use multidouble::ov::OV;
use multidouble::qd::QD;
use multidouble::qv::QV;
use multidouble::series::{self, Cfg, Expansion, Relaxed, MUT_FFT_TWIDDLE};
use multidouble::simd::{self, Kernel, Simd};
use multidouble::v8::V8;
use std::collections::BTreeMap;

// ------------------------------------------------------------------------------------------------------------------
// SHA-256 (FIPS 180-4), so that the example needs no dependency
// ------------------------------------------------------------------------------------------------------------------

const K256: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5, 0xd807aa98,
    0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786,
    0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8,
    0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13,
    0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819,
    0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a,
    0x5b9cca4f, 0x682e6ff3, 0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7,
    0xc67178f2,
];

/// the SHA-256 digest of bytes, as lowercase hex
fn sha256(bytes: &[u8]) -> String {
    let mut h: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
    ];
    let mut msg = bytes.to_vec();
    msg.push(0x80);
    while msg.len() % 64 != 56 {
        msg.push(0);
    }
    msg.extend_from_slice(&((bytes.len() as u64) * 8).to_be_bytes());
    for block in msg.chunks(64) {
        let mut w = [0u32; 64];
        for t in 0..16 {
            w[t] = u32::from_be_bytes(block[4 * t..4 * t + 4].try_into().unwrap());
        }
        for t in 16..64 {
            let s0 = w[t - 15].rotate_right(7) ^ w[t - 15].rotate_right(18) ^ (w[t - 15] >> 3);
            let s1 = w[t - 2].rotate_right(17) ^ w[t - 2].rotate_right(19) ^ (w[t - 2] >> 10);
            w[t] = w[t - 16].wrapping_add(s0).wrapping_add(w[t - 7]).wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = h;
        for t in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ (!e & g);
            let t1 = hh
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(K256[t])
                .wrapping_add(w[t]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t2 = s0.wrapping_add(maj);
            (hh, g, f, e, d, c, b, a) = (g, f, e, d.wrapping_add(t1), c, b, a, t1.wrapping_add(t2));
        }
        for (x, y) in h.iter_mut().zip([a, b, c, d, e, f, g, hh]) {
            *x = x.wrapping_add(y);
        }
    }
    h.iter().map(|x| format!("{x:08x}")).collect()
}

// ------------------------------------------------------------------------------------------------------------------
// inputs
// ------------------------------------------------------------------------------------------------------------------

/// splitmix64: the same numbers on every machine
struct Rng(u64);

impl Rng {
    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
    /// uniform in [-1, 1), a multiple of 2^-52
    fn sym(&mut self) -> f64 {
        ((self.next_u64() >> 11) as f64) * 2f64.powi(-52) - 1.0
    }
    fn dd(&mut self) -> DD {
        DD::new(self.sym(), self.sym() * 2f64.powi(-55))
    }
    fn qd(&mut self) -> QD {
        let x0 = self.sym();
        QD::new(
            x0,
            self.sym() * 2f64.powi(-55),
            self.sym() * 2f64.powi(-110),
            self.sym() * 2f64.powi(-165),
        )
    }
    fn od(&mut self) -> OD {
        let p: [f64; 8] = std::array::from_fn(|k| self.sym() * 2f64.powi(-55 * k as i32));
        OD::new(p)
    }
}

/// the outputs of an item, as words
#[derive(Default)]
struct Words(Vec<u64>);

impl Words {
    fn f(&mut self, x: f64) {
        self.0.push(x.to_bits());
    }
    fn dd(&mut self, x: DD) {
        self.f(x.hi);
        self.f(x.lo);
    }
    fn qd(&mut self, x: QD) {
        x.x.iter().for_each(|&v| self.f(v));
    }
    fn od(&mut self, x: OD) {
        x.x.iter().for_each(|&v| self.f(v));
    }
    fn v8<S: Simd>(&mut self, v: V8<S>) {
        v.to_array().iter().for_each(|&x| self.f(x));
    }
    fn dv<S: Simd>(&mut self, v: DV<S>) {
        self.v8(v.hi);
        self.v8(v.lo);
    }
    fn qv<S: Simd>(&mut self, v: QV<S>) {
        v.c.iter().for_each(|&x| self.v8(x));
    }
    fn ov<S: Simd>(&mut self, v: OV<S>) {
        v.c.iter().for_each(|&x| self.v8(x));
    }
    fn mat(&mut self, m: &DdMat) {
        m.hi.iter().chain(&m.lo).for_each(|&x| self.f(x));
    }
}

// ------------------------------------------------------------------------------------------------------------------
// scalar items
// ------------------------------------------------------------------------------------------------------------------

/// add, subtract, multiply, divide and the square root of 64 random pairs, then exp, ln, sin, cos and tan of 64 values
/// over [-20, 20] (ln of their magnitudes), and of one large argument for the trigonometric reduction
fn scalar_items(out: &mut BTreeMap<String, Vec<u64>>) {
    let mut r = Rng(1);
    let mut w = Words::default();
    for _ in 0..64 {
        let (a, b) = (r.dd(), r.dd());
        [a + b, a - b, a * b, a / b, a.abs().sqrt()]
            .iter()
            .for_each(|&v| w.dd(v));
    }
    out.insert("dd.arith".into(), w.0);
    let mut w = Words::default();
    for _ in 0..64 {
        let x = r.dd().mul_f(20.0);
        [x.exp(), x.abs().ln(), x.sin(), x.cos(), x.tan()]
            .iter()
            .for_each(|&v| w.dd(v));
    }
    let big = DD::new(1e6, 0.123);
    [big.sin(), big.cos(), big.tan()].iter().for_each(|&v| w.dd(v));
    out.insert("dd.elementary".into(), w.0);

    let mut w = Words::default();
    for _ in 0..64 {
        let (a, b) = (r.qd(), r.qd());
        [a + b, a - b, a * b, a / b, a.abs().sqrt()]
            .iter()
            .for_each(|&v| w.qd(v));
    }
    out.insert("qd.arith".into(), w.0);
    let mut w = Words::default();
    for _ in 0..32 {
        let x = r.qd().mul_f(20.0);
        [x.exp(), x.abs().ln(), x.sin(), x.cos(), x.tan()]
            .iter()
            .for_each(|&v| w.qd(v));
    }
    out.insert("qd.elementary".into(), w.0);

    let mut w = Words::default();
    for _ in 0..32 {
        let (a, b) = (r.od(), r.od());
        [a + b, a - b, a * b, a / b, a.abs().sqrt()]
            .iter()
            .for_each(|&v| w.od(v));
    }
    out.insert("od.arith".into(), w.0);
    let mut w = Words::default();
    for _ in 0..16 {
        let x = r.od() * OD::from_f64(20.0);
        [x.exp(), x.abs().ln(), x.sin(), x.cos(), x.tan()]
            .iter()
            .for_each(|&v| w.od(v));
    }
    out.insert("od.elementary".into(), w.0);
}

/// the LU solves (A x = b and A^T x = b), the determinant's sign and the pivot range of random matrices, below and above
/// the blocked LU's order, in double-, quad- and octo-double, each through `simd::dispatch`'s backend
fn linalg_items(out: &mut BTreeMap<String, Vec<u64>>, clu: CluControl) {
    let mut r = Rng(2);
    let mut w = Words::default();
    for n in [37, 120] {
        let ld = ld_for(n);
        let (mut hi, mut lo) = (vec![0.0; ld * n], vec![0.0; ld * n]);
        for j in 0..n {
            for i in 0..n {
                let v = r.dd();
                (hi[j * ld + i], lo[j * ld + i]) = (v.hi, v.lo);
            }
        }
        let lu = DDLu::factor(n, ld, hi, lo, false).unwrap();
        let b: Vec<DD> = (0..n).map(|_| r.dd()).collect();
        let (mut x, mut y) = (b.clone(), b);
        lu.solve(&mut x);
        lu.solve_t(&mut y);
        x.iter().chain(&y).for_each(|&v| w.dd(v));
        // the sign and the pivots' range; ln|det| is hashed by "linalg.logdet"
        let (sign, _) = lu.logdet();
        let (pmin, pmax) = lu.pivot_range();
        [sign, pmin, pmax].iter().for_each(|&v| w.f(v));
    }
    out.insert("linalg.dd_lu".into(), w.0);
    let mut w = Words::default();
    for n in [21, 70] {
        let ld = ld_for(n);
        let mut c: [Vec<f64>; 4] = std::array::from_fn(|_| vec![0.0; ld * n]);
        for j in 0..n {
            for i in 0..n {
                let v = r.qd();
                for k in 0..4 {
                    c[k][j * ld + i] = v.x[k];
                }
            }
        }
        let lu = QDLu::factor(n, ld, c, false).unwrap();
        let mut x: Vec<QD> = (0..n).map(|_| r.qd()).collect();
        lu.solve(&mut x);
        x.iter().for_each(|&v| w.qd(v));
        // the sign and the pivots' range; ln|det| is hashed by "linalg.logdet"
        let (sign, _) = lu.logdet();
        let (pmin, pmax) = lu.pivot_range();
        [sign, pmin, pmax].iter().for_each(|&v| w.f(v));
    }
    out.insert("linalg.qd_lu".into(), w.0);
    let mut w = Words::default();
    for n in [13, 45] {
        let ld = ld_for(n);
        let mut c: [Vec<f64>; 8] = std::array::from_fn(|_| vec![0.0; ld * n]);
        for j in 0..n {
            for i in 0..n {
                let v = r.od();
                for k in 0..8 {
                    c[k][j * ld + i] = v.x[k];
                }
            }
        }
        let lu = ODLu::factor(n, ld, c, false).unwrap();
        let mut x: Vec<OD> = (0..n).map(|_| r.od()).collect();
        lu.solve(&mut x);
        x.iter().for_each(|&v| w.od(v));
    }
    out.insert("linalg.od_lu".into(), w.0);
    logdet_items(out);
    clu_one_pivot_item(out, clu);
    clu_items(out, clu);
}

/// ln|det| of 1 x 1 matrices in double- and quad-double, which is one pivot's f64 ln, over values of every size and
/// next to 1
fn logdet_items(out: &mut BTreeMap<String, Vec<u64>>) {
    let mut r = Rng(7);
    let mut xs: Vec<f64> = vec![
        1.0,
        2.0,
        0.5,
        10.0,
        std::f64::consts::E,
        2f64.powi(-1022),
        2f64.powi(1023),
        f64::MAX,
    ];
    xs.extend((0..600).map(|_| (1.0 + r.sym().abs()) * 2f64.powi((r.next_u64() % 121) as i32 - 60)));
    xs.extend((0..300).map(|_| 1.0 + ((r.next_u64() >> 40) as f64 - 2f64.powi(23)) * 2f64.powi(-52)));
    xs.extend((0..100).map(|_| (1.0 + r.sym().abs()) * 2f64.powi((r.next_u64() % 2000) as i32 - 1000)));
    let mut w = Words::default();
    for x in xs {
        let ld = ld_for(1);
        let col = |v: f64| {
            let mut c = vec![0.0; ld];
            c[0] = v;
            c
        };
        let lu = DDLu::factor(1, ld, col(x), col(0.0), false).unwrap();
        let (sign, ln) = lu.logdet();
        [sign, ln].iter().for_each(|&v| w.f(v));
        let lu = QDLu::factor(1, ld, [col(x), col(0.0), col(0.0), col(0.0)], false).unwrap();
        let (sign, ln) = lu.logdet();
        [sign, ln].iter().for_each(|&v| w.f(v));
    }
    out.insert("linalg.logdet".into(), w.0);
}

/// `clu_pivots` of one pivot, which is the modulus, the logarithm of the modulus and the phase of one complex value, the
/// phase also as it stands before it is reduced to (-pi, pi]: the values of every size and phase, with the zeros of
/// either part signed, and the modulus next to 1. The phase of a value with a zero imaginary part is read from the sum
/// of its two parts, so the third number is the imaginary lo part
fn clu_one_pivot_item(out: &mut BTreeMap<String, Vec<u64>>, control: CluControl) {
    let mut r = Rng(11);
    let mut zs: Vec<(f64, f64, f64)> = vec![
        (1.0, 0.0, 0.0),
        (-1.0, 0.0, 0.0),
        (-1.0, -0.0, 0.0),
        (-1.0, 0.0, -0.0),
        (-1.0, -0.0, -0.0),
        (0.0, 1.0, 0.0),
        (-0.0, -1.0, 0.0),
        (3.0, 4.0, 0.0),
        (5.0, 12.0, 0.0),
        (-8.0, 15.0, 0.0),
        (7.0, -24.0, 0.0),
        (f64::MAX / 2.0, f64::MAX / 4.0, 0.0),
        (2f64.powi(-1022), 0.0, 0.0),
    ];
    zs.extend((0..1500).map(|_| {
        let (e, f) = ((r.next_u64() % 121) as i32 - 60, (r.next_u64() % 121) as i32 - 60);
        let a = (1.0 + r.sym().abs()) * 2f64.powi(e) * r.sym().signum();
        let b = (1.0 + r.sym().abs()) * 2f64.powi(f) * r.sym().signum();
        (a, b, 0.0)
    }));
    // the modulus within 2^-29 of 1, where ln is small and the rounding of the modulus shows
    zs.extend((0..300).map(|_| {
        let m = 1.0 + ((r.next_u64() >> 40) as f64 - 2f64.powi(23)) * 2f64.powi(-52);
        let t = r.sym();
        let d = 1.0 + t * t;
        ((1.0 - t * t) / d * m, 2.0 * t / d * m, 0.0)
    }));
    let mut w = Words::default();
    for (x, y, yl) in zs {
        let ld = ld_for(1);
        let col = |v: f64| {
            let mut c = vec![0.0; ld];
            c[0] = v;
            c
        };
        let ((la, arg, pmin, pmax), p) =
            clu_pivots_control(1, ld, col(x), col(0.0), col(y), col(yl), false, control).unwrap();
        [la, arg, pmin, pmax, p.ln_abs[0], p.arg[0]]
            .iter()
            .for_each(|&v| w.f(v));
    }
    out.insert("linalg.clu_one_pivot".into(), w.0);
}

/// `clu_pivots` of complex matrices: ln|det|, arg det and the pivot range, and every pivot's ln|u|, phase and row, of
/// random matrices and of matrices whose columns hold a value and its conjugate (equal moduli, which tie in the pivot
/// search), below and above the blocked elimination's order
fn clu_items(out: &mut BTreeMap<String, Vec<u64>>, control: CluControl) {
    let mut r = Rng(12);
    let mut w = Words::default();
    for (n, tied) in [(2, false), (5, true), (37, false), (37, true), (120, false)] {
        let ld = ld_for(n);
        let mut c: [Vec<f64>; 4] = std::array::from_fn(|_| vec![0.0; ld * n]);
        for j in 0..n {
            for i in 0..n {
                let (a, b) = (r.dd(), r.dd());
                let k = j * ld + i;
                // an odd row of a tied matrix is the conjugate of the row above
                (c[0][k], c[1][k], c[2][k], c[3][k]) = if tied && i % 2 == 1 {
                    (c[0][k - 1], c[1][k - 1], -c[2][k - 1], -c[3][k - 1])
                } else {
                    (a.hi, a.lo, b.hi, b.lo)
                };
            }
        }
        let [rh, rl, ih, il] = c;
        let ((la, arg, pmin, pmax), p) = clu_pivots_control(n, ld, rh, rl, ih, il, false, control).unwrap();
        [la, arg, pmin, pmax].iter().for_each(|&v| w.f(v));
        p.ln_abs.iter().chain(&p.arg).for_each(|&v| w.f(v));
        p.rows.iter().for_each(|&v| w.0.push(v as u64));
    }
    out.insert("linalg.clu_pivots".into(), w.0);
}

// ------------------------------------------------------------------------------------------------------------------
// lane items, each run on every backend
// ------------------------------------------------------------------------------------------------------------------

/// the item's words on the backend S
trait Item: Clone {
    fn words<S: Simd>(&self) -> Vec<u64>;
}

#[derive(Clone)]
struct OnBackend<I: Item>(I);

impl<I: Item> Kernel for OnBackend<I> {
    type Output = Vec<u64>;
    fn run<S: Simd>(self) -> Vec<u64> {
        self.0.words::<S>()
    }
}

/// the item's words on every backend this CPU has, which must agree
fn every_backend<I: Item>(name: &str, item: I) -> Vec<u64> {
    let runs = simd::for_each_available(OnBackend(item));
    for (b, w) in &runs[1..] {
        assert!(*w == runs[0].1, "{name}: backend {b} differs from {}", runs[0].0);
    }
    runs.into_iter().next().unwrap().1
}

/// the lanes' arithmetic and elementary functions: DV, QV and OV
#[derive(Clone)]
struct Lanes;

impl Item for Lanes {
    fn words<S: Simd>(&self) -> Vec<u64> {
        let mut r = Rng(3);
        let mut w = Words::default();
        for _ in 0..8 {
            let a = DV::<S>::load(&std::array::from_fn::<f64, 8, _>(|_| r.sym()), &[0.0; 8]);
            let b = DV::<S>::load(&std::array::from_fn::<f64, 8, _>(|_| r.sym()), &[0.0; 8]);
            let x = a.mul_f(20.0);
            for v in [
                a + b,
                a - b,
                a * b,
                a / b,
                (a * a).sqrt(),
                x.exp(),
                (x * x).ln(),
                x.sin(),
                x.cos(),
            ] {
                w.dv(v);
            }
            let (qa, qb) = (QV::<S>::from_dv(a) + QV::from_dv(b * b), QV::<S>::from_dv(b));
            for v in [
                qa + qb,
                qa * qb,
                qa / qb,
                (qa * qa).sqrt(),
                qa.exp(),
                (qa * qa).ln(),
                qa.sin(),
            ] {
                w.qv(v);
            }
            let (oa, ob) = (OV::<S>::from_qv(qa), OV::<S>::from_qv(qb));
            for v in [
                oa + ob,
                oa * ob,
                oa / ob,
                (oa * oa).sqrt(),
                oa.exp(),
                (oa * oa).ln(),
                oa.sin(),
            ] {
                w.ov(v);
            }
        }
        w.0
    }
}

/// `dense::inv`, `dense::lstsq` (with (A^T A)^-1) and `dense::eigh` on random matrices and a Hilbert matrix
#[derive(Clone)]
struct Dense;

impl Item for Dense {
    fn words<S: Simd>(&self) -> Vec<u64> {
        let mut r = Rng(4);
        let mut w = Words::default();
        let hilbert = DdMat::from_fn(12, 12, |i, j| DD::from_f64(1.0 / (i + j + 1) as f64));
        let a = DdMat::from_fn(15, 15, |_, _| r.dd());
        for m in [&hilbert, &a] {
            let x = dense::inv_on::<S>(m, dense::MAX_STEPS, InvControl::None).unwrap();
            w.mat(&x.x);
            w.0.extend([x.steps as u64, x.converged as u64]);
            let e = dense::eigh_on::<S>(m, dense::MAX_SWEEPS, EighControl::None).unwrap();
            e.w.iter().for_each(|&v| w.dd(v));
            w.mat(&e.v);
            w.0.extend([e.sweeps as u64, e.converged as u64]);
        }
        let a = DdMat::from_fn(30, 9, |_, _| r.dd());
        let b: Vec<DD> = (0..30).map(|_| r.dd()).collect();
        let l = dense::lstsq_on::<S>(&a, &b, true, dense::MAX_STEPS, QrControl::None).unwrap();
        l.x.iter().chain(&l.resid).for_each(|&v| w.dd(v));
        w.mat(&l.r);
        w.mat(l.cov.as_ref().unwrap());
        w.0.extend([l.steps as u64, l.converged as u64]);
        w.0
    }
}

/// a lane vector of 8 random values of the expansion E, from its parts
fn random_exp<S: Simd, E: Expansion<S>>(r: &mut Rng, parts: usize, scale: f64) -> E {
    let p: Vec<V8<S>> = (0..parts)
        .map(|k| V8::from_array(std::array::from_fn(|_| r.sym() * scale * 2f64.powi(-55 * k as i32))))
        .collect();
    E::from_parts(&p)
}

/// the truncated products of `series::mullow` in double-, quad- and octo-double, of series long enough for its block
/// products, with coefficients falling as 2^-k
#[derive(Clone)]
struct Mullow;

impl Mullow {
    fn one<S: Simd, E: Expansion<S>>(r: &mut Rng, parts: usize, n: usize, w: &mut Words, put: impl Fn(&mut Words, &E)) {
        let a: Vec<E> = (0..n)
            .map(|k| random_exp(r, parts, 0.5f64.powi(k as i32 % 60)))
            .collect();
        let b: Vec<E> = (0..n)
            .map(|k| random_exp(r, parts, 0.5f64.powi(k as i32 % 60)))
            .collect();
        let mut acc = vec![E::acc_zero(); n];
        let _ = series::mullow(&a, &b, n, &Cfg::default(), &mut acc);
        acc.iter().for_each(|c| put(w, &E::acc_fin(c)));
    }
}

impl Item for Mullow {
    fn words<S: Simd>(&self) -> Vec<u64> {
        let mut r = Rng(5);
        let mut w = Words::default();
        Self::one::<S, DV<S>>(&mut r, 2, 300, &mut w, |w, v| w.dv(*v));
        Self::one::<S, QV<S>>(&mut r, 4, 200, &mut w, |w, v| w.qv(*v));
        Self::one::<S, OV<S>>(&mut r, 8, 100, &mut w, |w, v| w.ov(*v));
        w.0
    }
}

/// the relaxed product c = x y of `series::Relaxed`, with squares from side 4, in double- and quad-double
#[derive(Clone)]
struct RelaxedItem;

impl RelaxedItem {
    fn one<T: multidouble::dual::Lane>(r: &mut Rng, n: usize, w: &mut Words, put: impl Fn(&mut Words, &T)) {
        let field = |r: &mut Rng, k: usize| {
            let v: Fl<T, 2> = Fl(std::array::from_fn(|_| {
                T::cst(DV::load(
                    &std::array::from_fn::<f64, 8, _>(|_| r.sym() * 0.5f64.powi(k as i32 % 40)),
                    &[0.0; 8],
                ))
            }));
            v
        };
        let x: Vec<Fl<T, 2>> = (0..n).map(|k| field(r, k)).collect();
        let y: Vec<Fl<T, 2>> = (0..n).map(|k| field(r, k)).collect();
        let mut p = Relaxed::<T, 2>::with_min(n, 4);
        for k in 0..n {
            let c = p.sum(&x, &y, k, 0, k);
            c.0.iter().for_each(|v| put(w, v));
            p.step(&x, &y, k);
        }
    }
}

impl Item for RelaxedItem {
    fn words<S: Simd>(&self) -> Vec<u64> {
        let mut r = Rng(6);
        let mut w = Words::default();
        Self::one::<DV<S>>(&mut r, 48, &mut w, |w, v| w.dv(*v));
        Self::one::<QV<S>>(&mut r, 32, &mut w, |w, v| w.qv(*v));
        w.0
    }
}

/// what of the products of flat series of 200, 1500 and 4096 terms, whose block pairs take the f64 FFT, an item hashes
#[derive(Clone, Copy)]
enum Part {
    /// the products' bits and each one's route, which the twiddles do not enter: the transform's values are rounded to
    /// integers
    Bits,
    /// the largest distance of an inverse transform's value from an integer, which the twiddles enter
    Margin,
}

#[derive(Clone)]
struct FftProducts(Cfg, Part);

impl FftProducts {
    fn one<S: Simd, E: Expansion<S>>(
        cfg: &Cfg,
        part: Part,
        r: &mut Rng,
        parts: usize,
        n: usize,
        w: &mut Words,
        put: impl Fn(&mut Words, &E),
    ) {
        let a: Vec<E> = (0..n).map(|_| random_exp(r, parts, 1.0)).collect();
        let b: Vec<E> = (0..n).map(|_| random_exp(r, parts, 1.0)).collect();
        let mut acc = vec![E::acc_zero(); n];
        let st = series::mullow(&a, &b, n, cfg, &mut acc);
        // the route the item is for: block pairs by the f64 FFT alone, none past its 1/4 check
        assert!(
            st.pairs > 0 && st.direct == 0 && st.tiles == 0 && st.ntt == 0 && st.fallback == 0,
            "fft products of {n} terms: {st:?}"
        );
        match part {
            Part::Bits => {
                acc.iter().for_each(|c| put(w, &E::acc_fin(c)));
                [st.pairs, st.digits].iter().for_each(|&v| w.f(v as f64));
            }
            Part::Margin => w.f(st.max_frac),
        }
    }
}

impl Item for FftProducts {
    fn words<S: Simd>(&self) -> Vec<u64> {
        let mut r = Rng(8);
        let mut w = Words::default();
        for n in [200, 1500, 4096] {
            Self::one::<S, DV<S>>(&self.0, self.1, &mut r, 2, n, &mut w, |w, v| w.dv(*v));
            Self::one::<S, QV<S>>(&self.0, self.1, &mut r, 4, n, &mut w, |w, v| w.qv(*v));
            Self::one::<S, OV<S>>(&self.0, self.1, &mut r, 8, n, &mut w, |w, v| w.ov(*v));
        }
        w.0
    }
}

/// the f64 FFT's twiddle tables of every length, as the crate forms them
fn fft_twiddle_item(out: &mut BTreeMap<String, Vec<u64>>, cfg: &Cfg) {
    let mut w = Words::default();
    for m in 0..=13 {
        for &(c, s) in series::fft_twiddles(m, cfg) {
            w.f(c);
            w.f(s);
        }
    }
    out.insert("series.fft_twiddles".into(), w.0);
}

/// jets in double-, quad- and octo-double: (x^2 + 1) / x, sqrt, exp and ln of the series variable at 8 points
#[derive(Clone)]
struct Jets;

impl Item for Jets {
    fn words<S: Simd>(&self) -> Vec<u64> {
        use multidouble::dual::Lane;
        let mut r = Rng(7);
        let mut w = Words::default();
        let c: [DD; 8] = std::array::from_fn(|_| DD::from_f64(1.5) + r.dd());
        let x = Jet::<S, 12>::var_lanes(&c);
        for j in [(x * x + Jet::splat(DD::ONE)) / x, x.sqrt(), x.exp(), x.ln()] {
            j.c.iter().for_each(|&v| w.dv(v));
        }
        let cq: [QD; 8] = std::array::from_fn(|j| QD::from_dd(c[j]) + r.qd().mul_f(1e-20));
        let x = QJet::<S, 10>::var_lanes(&cq);
        for j in [(x * x + QJet::splat(DD::ONE)) / x, x.sqrt(), x.exp(), x.ln()] {
            j.c.iter().for_each(|&v| w.qv(v));
        }
        let co: [OD; 8] = std::array::from_fn(|j| OD::from_qd(cq[j]));
        let x = OJet::<S, 8>::var_lanes(&co);
        for j in [(x * x + OJet::splat(DD::ONE)) / x, x.sqrt(), x.exp(), x.ln()] {
            j.c.iter().for_each(|&v| w.ov(v));
        }
        w.0
    }
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let mut perturb = None;
    let mut plant = None;
    let mut path = None;
    let mut i = 0;
    while i < args.len() {
        if args[i] == "--perturb" {
            perturb = Some(args.get(i + 1).expect("--perturb needs an item").clone());
            i += 2;
        } else if args[i] == "--plant" {
            plant = Some(args.get(i + 1).expect("--plant needs a control").clone());
            i += 2;
        } else {
            path = Some(args[i].clone());
            i += 1;
        }
    }
    assert_eq!(
        sha256(b"abc"),
        "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad",
        "sha256 fails its test vector"
    );

    // the library-level control: one twiddle of the f64 FFT one ulp off, which no product's bits show
    let mut clu = CluControl::None;
    let cfg = match plant.as_deref() {
        None => Cfg::default(),
        Some("twiddle") => Cfg {
            mutate: MUT_FFT_TWIDDLE,
            ..Cfg::default()
        },
        // every pivot's ln|u| of the complex log-determinant one ulp up
        Some("clu") => {
            clu = CluControl::LnUlp;
            Cfg::default()
        }
        Some(p) => panic!("--plant: no control {p}"),
    };
    let mut items: BTreeMap<String, Vec<u64>> = BTreeMap::new();
    scalar_items(&mut items);
    linalg_items(&mut items, clu);
    fft_twiddle_item(&mut items, &cfg);
    items.insert("lanes.arith_elementary".into(), every_backend("lanes", Lanes));
    items.insert("dense.inv_lstsq_eigh".into(), every_backend("dense", Dense));
    items.insert("series.mullow".into(), every_backend("mullow", Mullow));
    items.insert("series.relaxed".into(), every_backend("relaxed", RelaxedItem));
    items.insert(
        "series.fft_products".into(),
        every_backend("fft products", FftProducts(cfg, Part::Bits)),
    );
    items.insert(
        "series.fft_max_frac".into(),
        every_backend("fft margin", FftProducts(cfg, Part::Margin)),
    );
    items.insert("jet.dd_qd_od".into(), every_backend("jets", Jets));

    // x86 and ARM give NaNs different bits, so no output may be one
    for (k, w) in &items {
        assert!(w.iter().all(|&x| !f64::from_bits(x).is_nan()), "{k}: a NaN output");
    }
    if let Some(p) = &perturb {
        let w = items.get_mut(p).unwrap_or_else(|| panic!("--perturb: no item {p}"));
        w[0] ^= 1;
    }
    let mut json = String::from("{\n");
    json += &format!("  \"isa\": \"{}\",\n", simd::isa());
    json += &format!("  \"backends\": \"{}\",\n", simd::available().join(","));
    json += &format!(
        "  \"target\": \"{}-{}\",\n",
        std::env::consts::ARCH,
        std::env::consts::OS
    );
    json += &format!("  \"perturbed\": \"{}\",\n", perturb.as_deref().unwrap_or(""));
    json += &format!("  \"planted\": \"{}\",\n", plant.as_deref().unwrap_or(""));
    json += "  \"items\": {\n";
    let lines: Vec<String> = items
        .iter()
        .map(|(k, w)| {
            let bytes: Vec<u8> = w.iter().flat_map(|x| x.to_le_bytes()).collect();
            format!("    \"{k}\": \"{}\"", sha256(&bytes))
        })
        .collect();
    json += &lines.join(",\n");
    json += "\n  }\n}\n";
    match path {
        Some(p) => std::fs::write(&p, &json).unwrap_or_else(|e| panic!("{p}: {e}")),
        None => print!("{json}"),
    }
}
