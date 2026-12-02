//! The constant matrix's products on the quad- and octo-double lanes by residues (`DMat::apply`, Ozaki scheme II in
//! f64): the error against the exact products relative to S_i = sum_j |d_ij f_j|, the flagged entries' ordered sums
//! (`DMat::apply_dd`), each column of a lane its own product, the same bits on every backend and pinned bits, and the
//! orders the residues leave to the ordered sums. Each accuracy check has a control (`DMatControl`).
mod common;
use common::Rng;
use multidouble::dd::DD;
use multidouble::exact::Dy;
use multidouble::field::{DMat, DMatControl, Fl, MatLane};
use multidouble::jet::{OJet, QJet};
use multidouble::od::OD;
use multidouble::ov::OV;
use multidouble::qd::QD;
use multidouble::qv::QV;
use multidouble::simd::{for_each_available, Kernel, Native, Simd};

type N = Native;

/// d/dtheta on M = 8 B equispaced points (M even): d_ij = (-1)^(i - j) cot((i - j) pi / M) / 2, formed in quad-double
/// and rounded to double-double, row-major
fn derivative(m: usize) -> Vec<DD> {
    let tab: Vec<DD> = (0..m)
        .map(|k| {
            if k == 0 {
                return DD::ZERO;
            }
            let (s, c) = (QD::PI * QD::from_f64(k as f64) / QD::from_f64(m as f64)).sin_cos();
            let v = c / s * QD::from_f64(if k % 2 == 0 { 0.5 } else { -0.5 });
            DD::new(v.x[0], (v - QD::from_f64(v.x[0])).to_f64())
        })
        .collect();
    (0..m * m).map(|k| tab[(k / m + m - k % m) % m]).collect()
}

/// a random matrix whose rows lie at 2^-40 to 2^40 and whose entries span 2^0 to 2^-20 within a row, row-major
fn graded(r: &mut Rng, m: usize) -> Vec<DD> {
    let rows: Vec<i32> = (0..m).map(|_| (r.next_u64() % 81) as i32 - 40).collect();
    (0..m * m)
        .map(|k| {
            let x = r.dd(10);
            let e = rows[k / m] - (r.next_u64() % 21) as i32;
            DD::new(x.hi * 2f64.powi(e - 10), x.lo * 2f64.powi(e - 10))
        })
        .collect()
}

fn dmat<S: Simd, const B: usize>(a: &[DD]) -> DMat<S, B> {
    let (h, l): (Vec<f64>, Vec<f64>) = a.iter().map(|d| (d.hi, d.lo)).unzip();
    DMat::from_rows(&h, &l)
}

/// an entry of 2^e times [1, 2) with eight random parts, each of all 53 bits
fn full(r: &mut Rng, e: i32) -> OD {
    OD::new(std::array::from_fn(|q| {
        let s = 2f64.powi(e - 53 * q as i32);
        if q == 0 {
            (1.0 + r.unit()) * s * if r.unit() < 0.5 { 1.0 } else { -1.0 }
        } else {
            r.sym() * s / 2.0
        }
    }))
}

/// A column's entries: 0 random with exponents to +-30, 1 a pulse exp(-((theta - pi) / 0.1)^2) on the circle, whose
/// tails reach 2^-1000 and whose rows' T_i / S_i exceed 2^10, 2 entries at 2^-100 on the first half and 2^0 on the
/// rest (T_i / S_i near 2^100 where `split`'s rows meet the small half), 3 zeros.
fn column(r: &mut Rng, m: usize, kind: usize) -> Vec<OD> {
    (0..m)
        .map(|j| match kind {
            0 => {
                let e = (r.next_u64() % 61) as i32 - 30;
                full(r, e)
            }
            1 => {
                let t = (2.0 * std::f64::consts::PI * j as f64 / m as f64 - std::f64::consts::PI) / 0.1;
                // the crate's exp, not the platform's, so that the pinned bits hold on every OS
                let x = DD::from_f64(-t * t).exp().hi.max(2f64.powi(-1000));
                full(r, 0).mul_f(x)
            }
            2 => full(r, if j < m / 2 { -100 } else { 0 }),
            _ => OD::ZERO,
        })
        .collect()
}

/// a matrix whose rows are 1 on the first half of the columns and 2^-150 on the rest, which column kind 2 meets at
/// its small half
fn split(m: usize) -> Vec<DD> {
    (0..m * m)
        .map(|k| DD::from_f64(if k % m < m / 2 { 1.0 } else { 2f64.powi(-150) }))
        .collect()
}

/// the format of a lane vector of one column (`QV`, `OV`), for the checks against exact sums
trait Col<S: Simd>: MatLane<S = S> {
    const P: usize;
    /// a lane vector of the given entries (each rounded to the format)
    fn from_od(x: &[OD]) -> Self;
    fn at(&self, l: usize) -> OD;
    fn bits(&self) -> Vec<u64>;
}

impl<S: Simd> Col<S> for QV<S> {
    const P: usize = 4;
    fn from_od(x: &[OD]) -> Self {
        QV::from_lanes(&std::array::from_fn(|l| x[l].to_qd()))
    }
    fn at(&self, l: usize) -> OD {
        OD::from_qd(self.lane(l))
    }
    fn bits(&self) -> Vec<u64> {
        self.c.iter().flat_map(|v| v.to_array().map(f64::to_bits)).collect()
    }
}

impl<S: Simd> Col<S> for OV<S> {
    const P: usize = 8;
    fn from_od(x: &[OD]) -> Self {
        OV::from_lanes(&std::array::from_fn(|l| x[l]))
    }
    fn at(&self, l: usize) -> OD {
        self.lane(l)
    }
    fn bits(&self) -> Vec<u64> {
        self.c.iter().flat_map(|v| v.to_array().map(f64::to_bits)).collect()
    }
}

fn field<S: Simd, T: Col<S>, const B: usize>(x: &[OD]) -> Fl<T, B> {
    Fl(std::array::from_fn(|b| T::from_od(&x[8 * b..8 * b + 8])))
}

/// bitwise equality of two entries, a NaN matching any NaN
fn same(a: OD, b: OD) -> bool {
    a.x.iter()
        .zip(&b.x)
        .all(|(p, q)| p.to_bits() == q.to_bits() || (p.is_nan() && q.is_nan()))
}

/// The worst error of D f by residues over the unflagged entries, in units of S_i, against the exact sums; the number
/// of flagged entries (those whose product by residues without the fallback differs), each of which must be the ordered
/// sums' bits; and the number of entries whose exact S_i exceeds the f64 range, where the bound says nothing and the
/// entry must be the ordered sums' bits. A non-finite entry with a finite S_i counts as an infinite error. ctl:
/// `DMatControl::Residues`, the products by residues with their fallback at every order (`apply` where it takes them),
/// or a control that breaks them (DropModulus, NoFallback).
fn worst<T: Col<N>, const B: usize>(a: &[DD], x: &[OD], ctl: DMatControl) -> (f64, usize, usize) {
    let m = 8 * B;
    let d = dmat::<N, B>(a);
    let f = field::<N, T, B>(x);
    let xr: Vec<OD> = (0..m).map(|j| f.0[j / 8].at(j % 8)).collect();
    let (got, raw, ord) = (
        d.apply_control(&f, ctl),
        d.apply_control(&f, DMatControl::NoFallback),
        d.apply_dd(&f),
    );
    let (mut w, mut flagged, mut over) = (0.0f64, 0, 0);
    for i in 0..m {
        let (g, o) = (got.0[i / 8].at(i % 8), ord.0[i / 8].at(i % 8));
        let (mut s, mut mag) = (Dy::zero(), Dy::zero());
        for j in 0..m {
            let t = Dy::sum(&[a[i * m + j].hi, a[i * m + j].lo]).mul(&xr[j].exact());
            mag = mag.add(&t.abs());
            s = s.add(&t);
        }
        // S_i beyond f64: T_i and S_i overflow, so the entry is flagged
        if mag.to_f64().is_infinite() {
            assert!(
                ctl != DMatControl::Residues || same(g, o),
                "row {i}: {g:?} against {o:?}"
            );
            over += 1;
            continue;
        }
        if !g.x[0].is_finite() {
            w = f64::INFINITY;
            continue;
        }
        if ctl == DMatControl::Residues && !same(g, raw.0[i / 8].at(i % 8)) {
            assert!(same(g, o), "row {i}: a flagged entry is not the ordered sums");
            flagged += 1;
            continue;
        }
        if mag.is_zero() {
            assert!(g.x.iter().all(|&p| p == 0.0), "row {i}: {g:?} for a zero sum");
            continue;
        }
        w = w.max(g.exact().sub(&s).abs().ratio(&mag));
    }
    (w, flagged, over)
}

/// D f by residues against the exact sums at M = 80 and 320 (sums reduced 2 and 9 times; quad-double's `apply` takes
/// the ordered sums at 320, so the residues are taken under `DMatControl::Residues` throughout), on the derivative
/// matrix and on graded random rows, with random, pulse, split and zero columns: the unflagged entries err by less than
/// `bound` S_i, the flagged ones are the ordered sums' bits, and some entries of the pulse and of the split column are
/// flagged. Controls: the CRT with its last residue zeroed errs by more than S_i, and the split column without the
/// fallback misses the bound.
fn within_bound<T: Col<N>>(bound: f64) {
    let mut r = Rng(201 + T::P as u64);
    let mut cases = 0;
    for kind in 0..4 {
        let (a80, x80) = (derivative(80), column(&mut r, 80, kind));
        let (w, n, _) = worst::<T, 10>(&a80, &x80, DMatControl::Residues);
        let ag = graded(&mut r, 80);
        let (wg, ng, _) = worst::<T, 10>(&ag, &x80, DMatControl::Residues);
        let (a320, x320) = (derivative(320), column(&mut r, 320, kind));
        let (wl, nl, _) = worst::<T, 40>(&a320, &x320, DMatControl::Residues);
        println!(
            "P = {}, column kind {kind}: worst {:.1} / {:.1} / {:.1} bits below S_i, flagged {n} / {ng} / {nl}",
            T::P,
            -w.log2(),
            -wg.log2(),
            -wl.log2()
        );
        assert!(
            w < bound && wg < bound && wl < bound,
            "kind {kind}: {w:e} {wg:e} {wl:e}"
        );
        if kind == 1 {
            assert!(n + nl > 0, "the pulse flags no entry");
        }
        cases += 1;
    }
    let (as_, xs) = (split(80), column(&mut r, 80, 2));
    let (w, n, _) = worst::<T, 10>(&as_, &xs, DMatControl::Residues);
    assert!(w < bound && n > 0, "split: {w:e}, {n} flagged");
    let (wn, _, _) = worst::<T, 10>(&as_, &xs, DMatControl::NoFallback);
    assert!(
        wn > bound,
        "control: without the fallback the split column passes ({wn:e})"
    );
    let (a, x) = (derivative(80), column(&mut r, 80, 0));
    let (wd, _, _) = worst::<T, 10>(&a, &x, DMatControl::DropModulus);
    assert!(wd > 1.0, "control: the CRT without its last residue passes ({wd:e})");
    println!("{cases} kinds; controls: no fallback {wn:.1e}, last residue dropped {wd:.1e} S_i");
}

/// On quad-double lanes the unflagged entries err by less than 2^-205 S_i (the ordered sums by about 2^-209 S_i).
#[test]
fn qd_residue_products_are_within_their_bound() {
    within_bound::<QV<N>>(2f64.powi(-205));
}

/// On octo-double lanes the unflagged entries err by less than 2^-423 S_i, most of it the rounding to the format (the
/// ordered sums by about 2^-418 S_i).
#[test]
fn od_residue_products_are_within_their_bound() {
    within_bound::<OV<N>>(2f64.powi(-423));
}

/// the columns of a lane, as fields of one column each
trait Cols<S: Simd>: MatLane<S = S> {
    type C: Col<S>;
    const NC: usize;
    fn from_cols<const B: usize>(c: &[Fl<Self::C, B>]) -> Fl<Self, B>;
    fn col<const B: usize>(f: &Fl<Self, B>, w: usize) -> Fl<Self::C, B>;
}

macro_rules! cols {
    ($t:ty, $c:ty, $nc:expr, |$v:ident| $make:expr, |$x:ident, $w:ident| $get:expr) => {
        impl<S: Simd> Cols<S> for $t {
            type C = $c;
            const NC: usize = $nc;
            fn from_cols<const B: usize>(c: &[Fl<$c, B>]) -> Fl<Self, B> {
                Fl(std::array::from_fn(|b| {
                    let $v = |w: usize| c[w].0[b];
                    $make
                }))
            }
            fn col<const B: usize>(f: &Fl<Self, B>, $w: usize) -> Fl<$c, B> {
                Fl(std::array::from_fn(|b| {
                    let $x = &f.0[b];
                    $get
                }))
            }
        }
    };
}
use multidouble::dual::{Ou, Oun, Qu, Qun};
cols!(Qu<S>, QV<S>, 2, |v| Qu { v: v(0), d: v(1) }, |x, w| if w == 0 {
    x.v
} else {
    x.d
});
cols!(Qun<S, 3>, QV<S>, 4, |v| Qun { v: v(0), d: std::array::from_fn(|k| v(k + 1)) }, |x, w| if w == 0 {
    x.v
} else {
    x.d[w - 1]
});
cols!(QJet<S, 5>, QV<S>, 5, |v| QJet { c: std::array::from_fn(v) }, |x, w| x.c[w]);
cols!(Ou<S>, OV<S>, 2, |v| Ou { v: v(0), d: v(1) }, |x, w| if w == 0 {
    x.v
} else {
    x.d
});
cols!(Oun<S, 2>, OV<S>, 3, |v| Oun { v: v(0), d: std::array::from_fn(|k| v(k + 1)) }, |x, w| if w == 0 {
    x.v
} else {
    x.d[w - 1]
});
cols!(OJet<S, 3>, OV<S>, 3, |v| OJet { c: std::array::from_fn(v) }, |x, w| x.c[w]);

/// Whether every column of T's product (and of `apply_lane`'s) is bitwise the one-column product of its own entries
/// (columns of every kind, so that some are flagged), and whether the control differs: column w against the product
/// of column w + 1.
fn columns_case<T: Cols<N>, const B: usize>(r: &mut Rng, a: &[DD]) -> (bool, bool) {
    let m = 8 * B;
    let d = dmat::<N, B>(a);
    let c: Vec<Fl<T::C, B>> = (0..T::NC).map(|w| field::<N, T::C, B>(&column(r, m, w % 3))).collect();
    let f = T::from_cols(&c);
    let p = d.apply(&f);
    let lanes: Vec<T> = (0..B).map(|b| d.apply_lane(b, &f)).collect();
    let bits = |x: &Fl<T::C, B>| -> Vec<u64> { x.0.iter().flat_map(|v| v.bits()).collect() };
    let one: Vec<Vec<u64>> = c.iter().map(|x| bits(&d.apply(x))).collect();
    let ok = (0..T::NC).all(|w| {
        let pl = Fl::<T, B>(std::array::from_fn(|b| lanes[b]));
        bits(&T::col(&p, w)) == one[w] && bits(&T::col(&pl, w)) == one[w]
    });
    let differs = (0..T::NC).all(|w| bits(&T::col(&p, w)) != one[(w + 1) % T::NC]);
    (ok, differs)
}

/// On Qu, Qun<3>, QJet<5>, Ou, Oun<2> and OJet<3> each column of D f (value, tangents, coefficients) and of
/// `apply_lane` is bitwise the product of that column alone on `QV` or `OV`, at M = 80, with random, pulse and split
/// columns (some entries flagged). Control: a column against its neighbor's product differs.
#[test]
fn each_column_is_its_own_product() {
    let mut r = Rng(211);
    let a = derivative(80);
    let all = [
        columns_case::<Qu<N>, 10>(&mut r, &a),
        columns_case::<Qun<N, 3>, 10>(&mut r, &a),
        columns_case::<QJet<N, 5>, 10>(&mut r, &a),
        columns_case::<Ou<N>, 10>(&mut r, &a),
        columns_case::<Oun<N, 2>, 10>(&mut r, &a),
        columns_case::<OJet<N, 3>, 10>(&mut r, &a),
    ];
    println!("(columns equal, control differs) for Qu Qun<3> QJet<5> Ou Oun<2> OJet<3>: {all:?}");
    assert!(all.iter().all(|&(ok, _)| ok), "a column is not its own product");
    assert!(
        all.iter().all(|&(_, d)| d),
        "control: a column matches its neighbor's product"
    );
}

/// D f on one backend for the pinned bits: QV, OV and QJet<5> at M = 80 on the derivative matrix and on graded rows,
/// with random, pulse and split columns; nudge moves the first entry of f by one ulp of its leading part
#[derive(Clone)]
struct Bits {
    nudge: bool,
}

impl Kernel for Bits {
    type Output = Vec<Vec<u64>>;
    fn run<S: Simd>(self) -> Vec<Vec<u64>> {
        const B: usize = 10;
        let mut r = Rng(223);
        let mut out = vec![Vec::new(); 3];
        for a in [derivative(80), graded(&mut r, 80)] {
            let d = dmat::<S, B>(&a);
            for kind in 0..3 {
                let mut x = column(&mut r, 80, kind);
                if self.nudge {
                    x[0].x[0] = x[0].x[0].next_up();
                }
                let fq = field::<S, QV<S>, B>(&x);
                out[0].extend(d.apply(&fq).0.iter().flat_map(|v| v.bits()));
                let fo = field::<S, OV<S>, B>(&x);
                out[1].extend(d.apply(&fo).0.iter().flat_map(|v| v.bits()));
                let c: Vec<Fl<QV<S>, B>> = (0..5)
                    .map(|w| {
                        let mut y = column(&mut r, 80, w % 3);
                        if self.nudge {
                            y[0].x[0] = y[0].x[0].next_up();
                        }
                        field::<S, QV<S>, B>(&y)
                    })
                    .collect();
                let j = <QJet<S, 5> as Cols<S>>::from_cols(&c);
                out[2].extend(d.apply(&j).0.iter().flat_map(|v| v.c.iter().flat_map(|q| q.bits())));
            }
        }
        out
    }
}

/// The products by residues are the same bits on every backend this CPU has, and pinned (hashes recorded on NEON;
/// CI checks them on x86-64 with SSE2, AVX2 and AVX-512 and on the portable backend). Control (`assert_pinned`'s):
/// one ulp of one input changes each hash.
#[test]
fn residue_products_are_the_same_bits_everywhere() {
    let runs = for_each_available(Bits { nudge: false });
    for (name, w) in &runs[1..] {
        assert!(*w == runs[0].1, "{name} differs from {}", runs[0].0);
    }
    println!("backends: {:?}", runs.iter().map(|(n, _)| *n).collect::<Vec<_>>());
    let nudged = multidouble::simd::dispatch(Bits { nudge: true });
    common::assert_pinned(
        &["QV", "OV", "QJet<5>"],
        &runs[0].1,
        &nudged,
        &[0x8632_2771_452c_cd0d, 0xf6cc_fe96_accf_be43, 0xb3e9_22bf_80e9_6203],
    );
}

/// `apply` takes the ordered sums outside the orders where the residues are faster, bit for bit: quad-double below
/// M = 32 and above 128, octo-double above 512 (the CRT's moduli hold 512 terms), and so does `DMatControl::Residues`
/// above 512. Controls: the residues' bits differ from the ordered sums' at M = 32 and 128 on QV and at 512 on OV, at
/// M = 24 and 136 on OV, and under `DMatControl::Residues` at M = 24, 136 and 512 on QV.
#[test]
fn orders_outside_the_residues_take_the_ordered_sums() {
    /// whether D f is the ordered sums' bits, under ctl
    fn ordered<T: Col<N>, const B: usize>(r: &mut Rng, ctl: DMatControl) -> bool {
        let m = 8 * B;
        let d = dmat::<N, B>(&derivative(m));
        let f = field::<N, T, B>(&column(r, m, 0));
        let (p, o) = (d.apply_control(&f, ctl), d.apply_dd(&f));
        (0..B).all(|b| p.0[b].bits() == o.0[b].bits())
    }
    let (none, res) = (DMatControl::None, DMatControl::Residues);
    let mut r = Rng(227);
    common::big_stack(move || {
        let r = &mut r;
        assert!(ordered::<QV<N>, 3>(r, none), "M = 24 is not the ordered sums on QV");
        assert!(ordered::<QV<N>, 17>(r, none), "M = 136 is not the ordered sums on QV");
        assert!(
            ordered::<QV<N>, 65>(r, none) && ordered::<OV<N>, 65>(r, none) && ordered::<QV<N>, 65>(r, res),
            "M = 520 is not the ordered sums"
        );
        let residues = [
            ("M = 32 on QV", !ordered::<QV<N>, 4>(r, none)),
            ("M = 128 on QV", !ordered::<QV<N>, 16>(r, none)),
            ("M = 512 on OV", !ordered::<OV<N>, 64>(r, none)),
            ("M = 24 on OV", !ordered::<OV<N>, 3>(r, none)),
            ("M = 136 on OV", !ordered::<OV<N>, 17>(r, none)),
            ("M = 24 on QV, Residues", !ordered::<QV<N>, 3>(r, res)),
            ("M = 136 on QV, Residues", !ordered::<QV<N>, 17>(r, res)),
            ("M = 512 on QV, Residues", !ordered::<QV<N>, 64>(r, res)),
        ];
        for (what, differs) in residues {
            assert!(differs, "control: {what} gives the ordered sums' bits");
        }
    });
}

/// Non-finite and extreme entries: a NaN or an infinity in f makes every T_i non-finite, so every entry takes the
/// ordered sums (a NaN matching any NaN), and one in D does so for its row, the other rows unchanged; a zero field and
/// a zero matrix give zeros; entries near 2^±500 are within the bound or, where S_i overflows, the ordered sums.
/// Controls: the products of the field, or of D, without its bad entry differ from the ordered sums.
#[test]
fn non_finite_and_extreme_entries() {
    const B: usize = 10;
    let m = 8 * B;
    let mut r = Rng(229);
    let a = derivative(m);
    let d = dmat::<N, B>(&a);
    for bad in [f64::NAN, f64::INFINITY, f64::NEG_INFINITY] {
        let mut x = column(&mut r, m, 0);
        x[17] = OD::from_f64(bad);
        let f = field::<N, QV<N>, B>(&x);
        let (p, o) = (d.apply(&f), d.apply_dd(&f));
        for i in 0..m {
            assert!(same(p.0[i / 8].at(i % 8), o.0[i / 8].at(i % 8)), "{bad}: row {i}");
        }
        let fo = field::<N, OV<N>, B>(&x);
        let (p, o) = (d.apply(&fo), d.apply_dd(&fo));
        for i in 0..m {
            assert!(same(p.0[i / 8].at(i % 8), o.0[i / 8].at(i % 8)), "{bad}: row {i} (OV)");
        }
        // control: the products of the field without its bad entry, in place of the ordered sums, are told apart
        let mut y = x.clone();
        y[17] = OD::ZERO;
        let (wrong, o) = (d.apply(&field::<N, QV<N>, B>(&y)), d.apply_dd(&f));
        assert!(
            (0..m).any(|i| !same(wrong.0[i / 8].at(i % 8), o.0[i / 8].at(i % 8))),
            "control: {bad}: a finite field's products pass for the ordered sums"
        );
        // the same in D, at row 3: D's residues there are NaN (accepted under debug assertions too), T_3 is not finite
        // and row 3 takes the ordered sums; the other rows are the bits of D with that entry zeroed
        let mut ab = a.clone();
        ab[3 * m + 17] = DD::from_f64(bad);
        let mut az = a.clone();
        az[3 * m + 17] = DD::ZERO;
        let (db, dz) = (dmat::<N, B>(&ab), dmat::<N, B>(&az));
        let x = column(&mut r, m, 0);
        let (f, fo) = (field::<N, QV<N>, B>(&x), field::<N, OV<N>, B>(&x));
        let (p, o, z) = (db.apply(&f), db.apply_dd(&f), dz.apply(&f));
        let (po, oo, zo) = (db.apply(&fo), db.apply_dd(&fo), dz.apply(&fo));
        for i in 0..m {
            let (want, wanto) = if i == 3 {
                (o.0[0].at(3), oo.0[0].at(3))
            } else {
                (z.0[i / 8].at(i % 8), zo.0[i / 8].at(i % 8))
            };
            assert!(same(p.0[i / 8].at(i % 8), want), "D {bad}: row {i}");
            assert!(same(po.0[i / 8].at(i % 8), wanto), "D {bad}: row {i} (OV)");
        }
        // control: row 3 of D with the entry zeroed, in place of the ordered sums, is told apart
        assert!(
            !same(z.0[0].at(3), o.0[0].at(3)) && !same(zo.0[0].at(3), oo.0[0].at(3)),
            "control: D {bad}: a finite matrix's row passes for the ordered sums"
        );
    }
    let z = field::<N, QV<N>, B>(&column(&mut r, m, 3));
    assert!(d
        .apply(&z)
        .0
        .iter()
        .all(|v| v.c.iter().all(|p| p.to_array() == [0.0; 8])));
    let zero = dmat::<N, B>(&vec![DD::ZERO; m * m]);
    let f = field::<N, OV<N>, B>(&column(&mut r, m, 0));
    assert!(zero
        .apply(&f)
        .0
        .iter()
        .all(|v| v.c.iter().all(|p| p.to_array() == [0.0; 8])));
    // 2^500 entries against 2^500 and 2^-500 columns: some sums overflow, the others reach about 2^0
    let big: Vec<DD> = a
        .iter()
        .map(|e| DD::new(e.hi * 2f64.powi(500), e.lo * 2f64.powi(500)))
        .collect();
    let mut overflowed = 0;
    for s in [500, -500] {
        let x: Vec<OD> = column(&mut r, m, 0).iter().map(|v| v.mul_pwr2(2f64.powi(s))).collect();
        let (w, _, over) = worst::<QV<N>, B>(&big, &x, DMatControl::Residues);
        assert!(w < 2f64.powi(-205), "2^500 D, 2^{s} f: {w:e}");
        overflowed += over;
    }
    assert!(overflowed > 0, "no S_i overflowed");
}

/// A product by residues that is exactly zero with S_i > 0 lost every term to cancellation or to the scaling, so the
/// entry takes the ordered sums: on a constant column, the derivative matrix made exactly antisymmetric (d_i,i+k =
/// -d_i,i-k, whose pairs cancel in the exact sums) with 2^-500 at k = M / 2, below the row's scale, gives zeros by
/// residues where T_i / S_i is about 11, and `apply` is `apply_dd` bit for bit there, on QV and OV at M = 80.
/// Control: without the fallback those entries are zero where the ordered sums are not.
#[test]
fn zero_products_take_the_ordered_sums() {
    const B: usize = 10;
    let m = 8 * B;
    let a = derivative(m);
    let tab: Vec<DD> = (0..m)
        .map(|k| match k {
            _ if k == m / 2 => DD::from_f64(2f64.powi(-500)),
            _ if k > m / 2 => DD::new(-a[m - k].hi, -a[m - k].lo),
            _ => a[k],
        })
        .collect();
    let a: Vec<DD> = (0..m * m).map(|k| tab[(k / m + m - k % m) % m]).collect();
    fn case<T: Col<N>>(a: &[DD]) -> (usize, usize) {
        let d = dmat::<N, B>(a);
        let f = field::<N, T, B>(&vec![OD::from_f64(1.5); 80]);
        let (p, raw, o) = (
            d.apply(&f),
            d.apply_control(&f, DMatControl::NoFallback),
            d.apply_dd(&f),
        );
        let (mut zeros, mut differ) = (0, 0);
        for i in 0..80 {
            let (p, raw, o) = (p.0[i / 8].at(i % 8), raw.0[i / 8].at(i % 8), o.0[i / 8].at(i % 8));
            if raw.x[0] == 0.0 {
                zeros += 1;
                assert!(same(p, o), "row {i}: not the ordered sums");
                differ += usize::from(!same(raw, o));
            }
        }
        (zeros, differ)
    }
    let (q, o) = (case::<QV<N>>(&a), case::<OV<N>>(&a));
    println!("(zero products, of which the ordered sums differ) QV {q:?} OV {o:?}");
    assert!(q.0 > 0 && o.0 > 0, "no product by residues is zero");
    assert!(q.1 > 0 && o.1 > 0, "control: the zero products are the ordered sums");
}
