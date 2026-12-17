//! Fields (`field::Fl`): Cauchy products, Horner evaluation and constant-matrix products against scalar references,
//! in double-double (to its rounding, against quad-double sums), in the f64 lanes (bitwise the scalar fused
//! multiply-add chains in index order) and in quad-double; the counting lane's matrix product; and the field solves,
//! with the refinement of the double-double solve in the lane type (to quad-double for `QV`), and the order-by-order
//! solves of jets (bit for bit the loops they replace, and against planted solutions formed in exact arithmetic).
//! Each accuracy check has a control fed a wrong result.
#![allow(clippy::needless_range_loop)]
mod common;
use common::Rng;
use multidouble::dd::DD;
use multidouble::dual::{op, take_counts, Counted, Lane};
use multidouble::exact::Dy;
use multidouble::field::{cs, cs_range, cs_w, horner, DMat, FieldSolve, Fl, MatLane, TangentTail};
use multidouble::linalg::{ld_for, DDLu};
use multidouble::native::{Dc, Dtn, Du, Dun, Fu, Fun, Jet, Oun, QJet, Qu, Qun, F8, QV, V8};
use multidouble::qd::QD;
use multidouble::simd::Native;

type DV = multidouble::native::DV;
const B: usize = 2;
const M: usize = 8 * B;

fn field(r: &mut Rng, scale: f64) -> (Fl<DV, B>, Vec<DD>) {
    let v: Vec<DD> = (0..M)
        .map(|_| DD::new(scale * r.sym(), scale * r.sym() * 1e-17))
        .collect();
    let (h, l): (Vec<f64>, Vec<f64>) = v.iter().map(|d| (d.hi, d.lo)).unzip();
    (Fl::load(&h, &l), v)
}

fn q(d: DD) -> QD {
    QD::from_dd(d)
}

/// Cauchy products in double-double against quad-double sums of the same terms: within 2^-100 of sum |x_j y_{k-j}|
/// (w_j |x_j y_{k-j}| for cs_w). Control: the reference with y shifted by one order must miss that bound.
#[test]
fn cauchy_products_to_double_double() {
    let mut r = Rng(51);
    let n = 12;
    let (xs, xv): (Vec<Fl<DV, B>>, Vec<Vec<DD>>) = (0..n).map(|_| field(&mut r, 1.0)).unzip();
    let (ys, yv): (Vec<Fl<DV, B>>, Vec<Vec<DD>>) = (0..n).map(|_| field(&mut r, 1.0)).unzip();
    let w = |j: usize| (j + 1) as f64;
    let (mut worst, mut ctl) = (0.0f64, f64::INFINITY);
    for k in 0..n {
        let (lo, hi) = (k / 3, k - k / 4);
        let got = [
            cs(&xs, &ys, k),
            cs_range(&xs, &ys, k, lo, hi),
            cs_w(&xs, &ys, k, lo, hi, w),
        ];
        for i in 0..M {
            for (case, g) in got.iter().enumerate() {
                let (a, b, wt): (usize, usize, bool) = match case {
                    0 => (0, k, false),
                    1 => (lo, hi, false),
                    _ => (lo, hi, true),
                };
                let (mut s, mut size, mut sc) = (QD::ZERO, 0.0f64, QD::ZERO);
                for j in a..=b {
                    let f = if wt { w(j) } else { 1.0 };
                    let t = q(xv[j][i]).mul_f(f) * q(yv[k - j][i]);
                    s = s + t;
                    size += t.to_f64().abs();
                    if k > j {
                        sc = sc + q(xv[j][i]).mul_f(f) * q(yv[k - j - 1][i]);
                    }
                }
                let gi = q(g.get(i));
                worst = worst.max((gi - s).to_f64().abs() / size);
                if size > 0.0 {
                    ctl = ctl.min((gi - sc).to_f64().abs() / size);
                }
            }
        }
    }
    let bound = 2f64.powi(-100);
    println!(
        "Cauchy products: worst error {:.2e} of sum |terms| (bound {bound:.1e}); control (shifted) {ctl:.1e}",
        worst
    );
    assert!(worst <= bound, "{worst:e}");
    assert!(ctl > bound, "control: the shifted reference agrees ({ctl:e})");
}

/// In the f64 lanes a Cauchy product is the fused multiply-add chain in index order, bitwise (F8, and Fun<2>'s value
/// and tangents); Horner in double-double is the scalar Horner bitwise.
#[test]
fn f64_lanes_and_horner_are_the_scalar_chains() {
    let mut r = Rng(52);
    let n = 9;
    let xs: Vec<Fl<DV, B>> = (0..n).map(|_| field(&mut r, 1.0).0).collect();
    let ys: Vec<Fl<DV, B>> = (0..n).map(|_| field(&mut r, 1.0).0).collect();
    let f8 = |x: &Fl<DV, B>| Fl::<F8, B>::from_vt(x, &Fl::zero());
    let (x8, y8): (Vec<_>, Vec<_>) = (xs.iter().map(f8).collect(), ys.iter().map(f8).collect());
    for k in 0..n {
        let c = cs(&x8, &y8, k);
        let cw = cs_w(&x8, &y8, k, 0, k, |j| (2 * j + 1) as f64);
        for i in 0..M {
            let (mut a, mut aw) = (0.0f64, 0.0f64);
            for j in 0..=k {
                let (xj, yj) = (xs[j].get(i).hi, ys[k - j].get(i).hi);
                a = xj.mul_add(yj, a);
                aw = (xj * (2 * j + 1) as f64).mul_add(yj, aw);
            }
            assert_eq!(
                c.0[i / 8].0.to_array()[i % 8].to_bits(),
                a.to_bits(),
                "F8 cs k {k} i {i}"
            );
            assert_eq!(
                cw.0[i / 8].0.to_array()[i % 8].to_bits(),
                aw.to_bits(),
                "F8 cs_w k {k} i {i}"
            );
        }
    }
    let h = DD::new(0.3, 1e-18);
    let hv = horner(&xs, h);
    for i in 0..M {
        let mut s = DD::ZERO;
        for k in (0..n).rev() {
            s = s * h + xs[k].get(i);
        }
        let g = hv.get(i);
        assert!(
            g.hi.to_bits() == s.hi.to_bits() && g.lo.to_bits() == s.lo.to_bits(),
            "Horner i {i}"
        );
    }
}

fn matrix(r: &mut Rng) -> (DMat<Native, B>, Vec<DD>) {
    let a: Vec<DD> = (0..M * M).map(|_| DD::new(r.sym(), r.sym() * 1e-17)).collect();
    let (h, l): (Vec<f64>, Vec<f64>) = a.iter().map(|d| (d.hi, d.lo)).unzip();
    (DMat::from_rows(&h, &l), a)
}

/// `DMat::apply_lane` is lane vector b of `DMat::apply`, bit for bit, on the lanes that take the default product
/// (DV, QV, OV, Du) and on those with their own (F8, Fu, Dtn, Fun, through the whole product); the other lane's
/// product, the control, differs.
fn apply_lane_case<T: Lane<S = Native> + MatLane>(r: &mut Rng) -> (bool, bool) {
    let (d, _) = matrix(r);
    let (fv, _) = field(r, 1.0);
    let (ft, _) = field(r, 1.0);
    let f = Fl::<T, B>::from_vt(&fv, &ft);
    let bits = |x: &T| -> Vec<[u64; 8]> {
        (0..2)
            .flat_map(|c| x.coef_od(c).c.map(|p| p.to_array().map(f64::to_bits)))
            .collect()
    };
    let want = d.apply(&f);
    let ok = (0..B).all(|b| bits(&d.apply_lane(b, &f)) == bits(&want.0[b]));
    let differs = (0..B).any(|b| bits(&d.apply_lane((b + 1) % B, &f)) != bits(&want.0[b]));
    (ok, differs)
}

#[test]
fn apply_lane_is_apply() {
    use multidouble::native::OV;
    let mut r = Rng(77);
    let all = [
        apply_lane_case::<DV>(&mut r),
        apply_lane_case::<QV>(&mut r),
        apply_lane_case::<OV>(&mut r),
        apply_lane_case::<Du>(&mut r),
    ];
    println!("apply_lane, (equal, control differs) for DV QV OV Du: {all:?}");
    assert!(
        all.iter().all(|&(ok, _)| ok),
        "apply_lane is not lane vector b of apply"
    );
    assert!(all.iter().all(|&(_, d)| d), "the other-lane control did not differ");
}

/// D f for every lane type: double-double (DV, and Du's value and tangent) within 2^-100 of sum |D_ij f_j| of the
/// quad-double product (control: D transposed misses it); quad-double (QV) within 2^-200; the f64 lanes bitwise the
/// scalar fma chains over the columns' hi parts in column order (F8, Fu, Fun<2>, and Dtn<2>'s tangents, whose value is
/// DV's product bitwise); Counted<DV> bitwise DV's, counted as 8 B x B accc and B finish.
#[test]
fn matrix_products() {
    let mut r = Rng(53);
    let (d, a) = matrix(&mut r);
    let (f, fv) = field(&mut r, 1.0);
    let (t, tv) = field(&mut r, 1.0);
    let exact = |i: usize, v: &[DD], tr: bool| -> (QD, f64) {
        let mut s = QD::ZERO;
        let mut size = 0.0f64;
        for j in 0..M {
            let e = if tr { a[j * M + i] } else { a[i * M + j] };
            let p = q(e) * q(v[j]);
            s = s + p;
            size += p.to_f64().abs();
        }
        (s, size)
    };
    let dv = d.apply(&f);
    let du = d.apply(&Fl::<multidouble::native::Du, B>::from_vt(&f, &t));
    let (mut worst, mut ctl) = (0.0f64, f64::INFINITY);
    for i in 0..M {
        let (s, size) = exact(i, &fv, false);
        let (st, sizet) = exact(i, &tv, false);
        let (sx, _) = exact(i, &fv, true);
        worst = worst.max((q(dv.get(i)) - s).to_f64().abs() / size);
        worst = worst.max((q(du.val().get(i)) - s).to_f64().abs() / size);
        worst = worst.max((q(du.tan().get(i)) - st).to_f64().abs() / sizet);
        ctl = ctl.min((q(dv.get(i)) - sx).to_f64().abs() / size);
    }
    println!("D f in double-double: worst {worst:.2e} of sum |terms|; control (transposed) {ctl:.1e}");
    assert!(worst <= 2f64.powi(-100), "{worst:e}");
    assert!(
        ctl > 2f64.powi(-100),
        "control: the transposed product agrees ({ctl:e})"
    );
    // quad-double
    let fq = Fl::<QV, B>::from_vt(&f, &Fl::zero());
    let dq = d.apply(&fq);
    let mut wq = 0.0f64;
    for i in 0..M {
        let (s, size) = exact(i, &fv, false);
        wq = wq.max((dq.0[i / 8].lane(i % 8) - s).to_f64().abs() / size);
    }
    println!("D f in quad-double: worst {wq:.2e} of sum |terms|");
    assert!(wq <= 2f64.powi(-200), "{wq:e}");
    // the f64 lanes: scalar fma chains over the columns' hi parts
    let chain = |v: &[f64], i: usize| -> f64 {
        let mut s = 0.0f64;
        for j in 0..M {
            s = v[j].mul_add(a[i * M + j].hi, s);
        }
        s
    };
    let (fh, th): (Vec<f64>, Vec<f64>) = (fv.iter().map(|x| x.hi).collect(), tv.iter().map(|x| x.hi).collect());
    let lane = |v: multidouble::native::V8, i: usize| v.to_array()[i % 8].to_bits();
    let r8 = d.apply(&Fl::<F8, B>::from_vt(&f, &Fl::zero()));
    let ru = d.apply(&Fl::<Fu, B>::from_vt(&f, &t));
    let mut fun = Fl::<Fun<2>, B>::from_vt(&f, &Fl::zero());
    let mut dtn = Fl::<Dtn<2>, B>::from_vt(&f, &Fl::zero());
    for b in 0..B {
        for k in 0..2 {
            let tk = if k == 0 {
                t.0[b].hi
            } else {
                f.0[b].hi.mul(multidouble::native::V8::splat(0.5))
            };
            fun.0[b].set_tan64(k, tk);
            dtn.0[b].set_tan64(k, tk);
        }
    }
    let (rn, rt) = (d.apply(&fun), d.apply(&dtn));
    for i in 0..M {
        let (cf, ct) = (chain(&fh, i).to_bits(), chain(&th, i).to_bits());
        let half: Vec<f64> = fh.iter().map(|x| x * 0.5).collect();
        let ch = chain(&half, i).to_bits();
        assert_eq!(lane(r8.0[i / 8].0, i), cf, "F8 i {i}");
        assert_eq!((lane(ru.0[i / 8].v, i), lane(ru.0[i / 8].d, i)), (cf, ct), "Fu i {i}");
        assert_eq!(
            (
                lane(rn.0[i / 8].v, i),
                lane(rn.0[i / 8].d[0], i),
                lane(rn.0[i / 8].d[1], i)
            ),
            (cf, ct, ch),
            "Fun i {i}"
        );
        assert_eq!(
            (lane(rt.0[i / 8].d[0], i), lane(rt.0[i / 8].d[1], i)),
            (ct, ch),
            "Dtn tangents i {i}"
        );
        let (v, w) = (rt.0[i / 8].v.lane(i % 8), dv.get(i));
        assert!(
            v.hi.to_bits() == w.hi.to_bits() && v.lo.to_bits() == w.lo.to_bits(),
            "Dtn value i {i}"
        );
    }
    // the counting lane
    let fc = Fl(f.0.map(Counted));
    take_counts();
    let dc = d.apply(&fc);
    let n = take_counts();
    for i in 0..M {
        let (x, y) = (dc.0[i / 8].0.lane(i % 8), dv.get(i));
        assert!(
            x.hi.to_bits() == y.hi.to_bits() && x.lo.to_bits() == y.lo.to_bits(),
            "Counted i {i}"
        );
    }
    // the default product (apply_dd) run through Counted's own per-operation counts must count the same
    take_counts();
    let dd = d.apply_dd(&fc);
    let nd = take_counts();
    assert_eq!(
        n, nd,
        "Counted::dmat_apply against the default product on counting lanes"
    );
    for i in 0..M {
        let (x, y) = (dd.0[i / 8].0.lane(i % 8), dv.get(i));
        assert!(
            x.hi.to_bits() == y.hi.to_bits() && x.lo.to_bits() == y.lo.to_bits(),
            "apply_dd i {i}"
        );
    }
    assert_eq!(n[op::ACCC], (8 * B * B) as u64);
    assert_eq!(n[op::FIN], B as u64);
    assert_eq!(n.iter().sum::<u64>(), (8 * B * B + B) as u64);
    let _ = <Counted<DV> as MatLane>::dmat_apply::<B>;
}

/// An entry of the kind `edge` for the chunked products' checks: 0 random double-doubles (exponents to +-30), 1
/// signed zeros (a third of the entries +0 or -0, low parts too), 2 random (the tangents are then zero), 3 extreme
/// magnitudes (2^+-500, so products and sums overflow and underflow), 4 NaN and infinities among random entries
fn edge_dd(r: &mut Rng, edge: usize) -> DD {
    let x = r.dd(30);
    match edge {
        1 if r.unit() < 1.0 / 3.0 => DD::new(
            if r.unit() < 0.5 { 0.0 } else { -0.0 },
            if r.unit() < 0.5 { 0.0 } else { -0.0 },
        ),
        3 => DD::new(x.hi * 2f64.powi(if r.unit() < 0.5 { 500 } else { -500 }), 0.0),
        4 => match (r.unit() * 8.0) as usize {
            0 => DD::new(f64::NAN, 0.0),
            1 => DD::new(f64::INFINITY, 0.0),
            2 => DD::new(f64::NEG_INFINITY, 0.0),
            _ => x,
        },
        _ => x,
    }
}

/// bitwise equality, a NaN matching any NaN (x86 and ARM give NaNs different bits)
fn same_bits(a: f64, b: f64) -> bool {
    a.to_bits() == b.to_bits() || (a.is_nan() && b.is_nan())
}

/// D f on the f64 lanes at M = 8 B against the scalar fused multiply-add chains over the columns' hi parts in column
/// order (and `Dtn`'s value against DV's product, `DMat::apply_dd`), every component of every lane type: the number
/// of entries that differ, and the number compared
fn chunked_products<const B: usize>(seed: u64, edge: usize) -> (usize, usize) {
    let m = 8 * B;
    let mut r = Rng(seed);
    let a: Vec<DD> = (0..m * m).map(|_| edge_dd(&mut r, edge)).collect();
    let (ah, al): (Vec<f64>, Vec<f64>) = a.iter().map(|d| (d.hi, d.lo)).unzip();
    let d = DMat::<Native, B>::from_rows(&ah, &al);
    let comp = |r: &mut Rng| -> Vec<DD> { (0..m).map(|_| edge_dd(r, edge)).collect() };
    let load = |v: &[DD]| -> Fl<DV, B> {
        let (h, l): (Vec<f64>, Vec<f64>) = v.iter().map(|x| (x.hi, x.lo)).unzip();
        Fl::load(&h, &l)
    };
    // value and eight tangents (zero for edge 2)
    let fv = comp(&mut r);
    let tv: Vec<Vec<DD>> = (0..8)
        .map(|_| {
            if edge == 2 {
                vec![DD::new(0.0, 0.0); m]
            } else {
                comp(&mut r)
            }
        })
        .collect();
    let chain = |v: &[DD], i: usize| -> f64 {
        let mut s = 0.0f64;
        for j in 0..m {
            s = v[j].hi.mul_add(ah[i * m + j], s);
        }
        s
    };
    let want_v: Vec<f64> = (0..m).map(|i| chain(&fv, i)).collect();
    let want_t: Vec<Vec<f64>> = tv.iter().map(|t| (0..m).map(|i| chain(t, i)).collect()).collect();
    let dv = d.apply(&load(&fv));
    let (f, t) = (load(&fv), load(&tv[0]));
    let mut nd = 0;
    let mut nt = 0;
    let mut cmp = |got: f64, want: f64| {
        nt += 1;
        nd += !same_bits(got, want) as usize;
    };
    let lane = |v: multidouble::native::V8, i: usize| v.to_array()[i % 8];
    let r8 = d.apply(&Fl::<F8, B>::from_vt(&f, &Fl::zero()));
    let ru = d.apply(&Fl::<Fu, B>::from_vt(&f, &t));
    for i in 0..m {
        cmp(lane(r8.0[i / 8].0, i), want_v[i]);
        cmp(lane(ru.0[i / 8].v, i), want_v[i]);
        cmp(lane(ru.0[i / 8].d, i), want_t[0][i]);
    }
    fn tangents<T: Lane<S = Native>, const B: usize>(f: &Fl<DV, B>, tv: &[Vec<DD>]) -> Fl<T, B> {
        let mut x = Fl::<T, B>::from_vt(f, &Fl::zero());
        for k in 0..T::NT {
            let (h, l): (Vec<f64>, Vec<f64>) = tv[k].iter().map(|x| (x.hi, x.lo)).unzip();
            let tk = Fl::<T, B>::from_vt(f, &Fl::<DV, B>::load(&h, &l)).tan64(0);
            x.set_tan64(k, &tk);
        }
        x
    }
    macro_rules! check_n {
        ($t:ty) => {{
            let x = d.apply(&tangents::<$t, B>(&f, &tv));
            for i in 0..m {
                for k in 0..<$t as Lane>::NT {
                    cmp(lane(x.0[i / 8].tan64(k), i), want_t[k][i]);
                }
            }
            x
        }};
    }
    for x in [check_n!(Fun<1>).0.map(|l| l.v), check_n!(Fun<2>).0.map(|l| l.v)] {
        for i in 0..m {
            cmp(lane(x[i / 8], i), want_v[i]);
        }
    }
    let x4 = check_n!(Fun<4>);
    let x8 = check_n!(Fun<8>);
    for i in 0..m {
        cmp(lane(x4.0[i / 8].v, i), want_v[i]);
        cmp(lane(x8.0[i / 8].v, i), want_v[i]);
    }
    let y1 = check_n!(Dtn<1>);
    let y4 = check_n!(Dtn<4>);
    for i in 0..m {
        let w = dv.get(i);
        for y in [y1.0[i / 8].v.lane(i % 8), y4.0[i / 8].v.lane(i % 8)] {
            cmp(y.hi, w.hi);
            cmp(y.lo, w.lo);
        }
    }
    (nd, nt)
}

/// every edge kind with three seeds at M = 8, 16, 24, 48, 168 and 192
fn chunked_all() -> (usize, usize) {
    let (mut nd, mut nt) = (0, 0);
    for edge in 0..5 {
        for s in 0..3u64 {
            let seed = 71 + 10 * edge as u64 + s;
            for (d, t) in [
                chunked_products::<1>(seed, edge),
                chunked_products::<2>(seed, edge),
                chunked_products::<3>(seed, edge),
                chunked_products::<6>(seed, edge),
                chunked_products::<21>(seed, edge),
                chunked_products::<24>(seed, edge),
            ] {
                nd += d;
                nt += t;
            }
        }
    }
    (nd, nt)
}

/// The f64 lanes' matrix products, formed by chunks of 8 columns, are bit for bit the scalar fused multiply-add chains
/// over the columns in column order (`Dtn`'s value `DMat::apply_dd`'s on DV), for F8, Fu, Fun<1>, Fun<2>, Fun<4>,
/// Fun<8>, Dtn<1> and Dtn<4> at M = 8, 16, 24, 48, 168 and 192 (the last two by SME's outer products where the CPU
/// has them and no other test holds them, 168 with its last group of 8 blocks overlapping), on random entries, signed
/// zeros, zero tangents, extreme magnitudes and NaN or infinite entries (a NaN matching any NaN). The crate's
/// `sme_tests` check that SME formed its products.
#[test]
fn f64_matrix_products_are_the_column_chains() {
    let (nd, nt) = chunked_all();
    println!("f64 lanes' D f against the column chains: {nd} of {nt} entries differ");
    assert_eq!(nd, 0);
}

/// An empty matrix (B = 0) applied to an empty field gives an empty field for every f64 lane type: there is no last
/// lane vector for the `DMAT_CHUNK` control to move.
#[test]
fn f64_matrix_products_of_an_empty_matrix_are_empty() {
    let d = DMat::<Native, 0>::from_rows(&[], &[]);
    assert!(d.apply(&Fl::<F8, 0>::zero()).0.is_empty());
    assert!(d.apply(&Fl::<Fu, 0>::zero()).0.is_empty());
    assert!(d.apply(&Fl::<Fun<4>, 0>::zero()).0.is_empty());
    assert!(d.apply(&Fl::<Dtn<4>, 0>::zero()).0.is_empty());
}

/// Control (feature `mutate`): with the last lane vector's value one ulp off (`dual::mutate::DMAT_CHUNK`) the same
/// check must find differences.
#[cfg(feature = "mutate")]
#[test]
fn f64_matrix_products_control_one_ulp() {
    use multidouble::dual::mutate;
    mutate::set(mutate::DMAT_CHUNK);
    let (nd, nt) = chunked_all();
    mutate::set(0);
    println!("control: {nd} of {nt} entries differ");
    assert!(nd > 0, "control: one ulp of the product not seen");
}

/// The field solves are DDLu's solves of the stored vector, bitwise
#[test]
fn field_solves_are_the_lu_solves() {
    let mut r = Rng(54);
    let ld = ld_for(M);
    let (mut h, mut l) = (vec![0.0; ld * M], vec![0.0; ld * M]);
    for j in 0..M {
        for i in 0..M {
            let v = DD::new(r.sym() + if i == j { 4.0 } else { 0.0 }, r.sym() * 1e-17);
            h[j * ld + i] = v.hi;
            l[j * ld + i] = v.lo;
        }
    }
    let lu = DDLu::factor(M, ld, h, l, false).unwrap();
    let (f, fv) = field(&mut r, 1.0);
    let x = lu.solve_lanes(&f);
    let mut b = fv.clone();
    lu.solve(&mut b);
    let mut bh: Vec<f64> = fv.iter().map(|v| v.hi).collect();
    lu.solve_hi(&mut bh);
    let xh = lu.solve_lanes_hi(&f);
    for i in 0..M {
        let g = x.get(i);
        assert!(
            g.hi.to_bits() == b[i].hi.to_bits() && g.lo.to_bits() == b[i].lo.to_bits(),
            "solve_lanes i {i}"
        );
        assert!(
            xh.get(i).hi.to_bits() == bh[i].to_bits() && xh.get(i).lo == 0.0,
            "solve_lanes_hi i {i}"
        );
    }
}

/// A DDLu whose order is not 8 B is refused by both field solves (smaller: the rest of the field would pass through
/// unsolved; larger: an index past the end)
fn lu_of_order(n: usize) -> DDLu {
    let ld = ld_for(n);
    let mut h = vec![0.0; ld * n];
    for i in 0..n {
        h[i * ld + i] = 2.0;
    }
    DDLu::factor(n, ld, h, vec![0.0; ld * n], false).unwrap()
}

#[test]
#[should_panic(expected = "FieldSolve: a DDLu of order 8 for a field of 16 values")]
fn field_solve_refuses_a_smaller_lu() {
    let (f, _) = field(&mut Rng(3), 1.0);
    lu_of_order(M - 8).solve_lanes(&f);
}

#[test]
#[should_panic(expected = "FieldSolve: a DDLu of order 24 for a field of 16 values")]
fn field_solve_hi_refuses_a_larger_lu() {
    let (f, _) = field(&mut Rng(3), 1.0);
    lu_of_order(M + 8).solve_lanes_hi(&f);
}

/// a quad-double field from 8 B values
fn qfield(v: &[QD]) -> Fl<QV, B> {
    Fl(std::array::from_fn(|b| {
        QV::from_lanes(v[8 * b..8 * b + 8].try_into().unwrap())
    }))
}

/// the 8 B values of a quad-double field
fn qvalues(f: &Fl<QV, B>) -> Vec<QD> {
    f.0.iter().flat_map(|v| v.lanes()).collect()
}

/// A x0 = b: A a diagonally dominant double-double matrix (as the constant matrix for the quad-double residual and
/// as its LU for the solves), x0 a random quad-double field (four parts), b = A x0 formed exactly (dyadic arithmetic)
/// and rounded to quad-double
fn qd_system(r: &mut Rng) -> (DMat<Native, B>, DDLu, Vec<QD>, Vec<QD>) {
    let a: Vec<DD> = (0..M * M)
        .map(|k| DD::new(r.sym() + if k / M == k % M { 4.0 } else { 0.0 }, r.sym() * 1e-17))
        .collect();
    let (h, l): (Vec<f64>, Vec<f64>) = a.iter().map(|d| (d.hi, d.lo)).unzip();
    let ld = ld_for(M);
    let (mut ch, mut cl) = (vec![0.0; ld * M], vec![0.0; ld * M]);
    for i in 0..M {
        for j in 0..M {
            ch[j * ld + i] = h[i * M + j];
            cl[j * ld + i] = l[i * M + j];
        }
    }
    let lu = DDLu::factor(M, ld, ch, cl, false).unwrap();
    let x0: Vec<QD> = (0..M)
        .map(|_| {
            let v = r.sym();
            QD::new([
                v,
                v * 2f64.powi(-53) * r.sym(),
                v * 2f64.powi(-106) * r.sym(),
                v * 2f64.powi(-159) * r.sym(),
            ])
        })
        .collect();
    let b: Vec<QD> = (0..M)
        .map(|i| {
            let mut s = Dy::zero();
            for j in 0..M {
                let aij = Dy::from_f64(h[i * M + j]).add(&Dy::from_f64(l[i * M + j]));
                s = s.add(&aij.mul(&x0[j].exact()));
            }
            QD { x: s.greedy4() }
        })
        .collect();
    (DMat::from_rows(&h, &l), lu, x0, b)
}

/// max |x_i - y_i| / max |y_i|, in quad-double
fn qd_err(x: &[QD], y: &[QD]) -> f64 {
    let ym = y.iter().map(|v| v.x[0].abs()).fold(0.0, f64::max);
    x.iter()
        .zip(y)
        .map(|(a, b)| (*a - *b).to_f64().abs())
        .fold(0.0, f64::max)
        / ym
}

/// The field refinement in quad-double lanes is DDLu::solve_refine_qd on the field's values, bitwise (both with the
/// same residual function), for 0 to 3 steps; with no steps it is the double-double field solve of the values, in
/// QV and in DV lanes alike.
#[test]
fn field_refine_is_solve_refine_qd() {
    let mut r = Rng(61);
    let (d, lu, _, b) = qd_system(&mut r);
    let bq = qfield(&b);
    let resid = |x: &Fl<QV, B>| bq - d.apply(x);
    for steps in 0..4 {
        let x = qvalues(&lu.solve_lanes_refine(&bq, steps, resid));
        let y = lu.solve_refine_qd(&b, steps, |x, out| out.copy_from_slice(&qvalues(&resid(&qfield(x)))));
        for i in 0..M {
            assert!(
                x[i].x
                    .iter()
                    .zip(y[i].x.iter())
                    .all(|(p, q)| p.to_bits() == q.to_bits()),
                "steps {steps} i {i}: {:?} vs {:?}",
                x[i],
                y[i]
            );
        }
    }
    let plain = lu.solve_lanes(&bq.val());
    let x0 = lu.solve_lanes_refine(&bq, 0, |_| unreachable!());
    let (f, _) = field(&mut r, 1.0);
    let xd = lu.solve_lanes_refine(&f, 0, |_| unreachable!());
    let fd = lu.solve_lanes(&f);
    for i in 0..M {
        let (p, q) = (x0.0[i / 8].lane(i % 8), plain.get(i));
        assert!(p.x[0].to_bits() == q.hi.to_bits() && p.x[1].to_bits() == q.lo.to_bits() && p.x[2] == 0.0);
        assert!(xd.get(i).hi.to_bits() == fd.get(i).hi.to_bits() && xd.get(i).lo.to_bits() == fd.get(i).lo.to_bits());
    }
}

/// A x = b to quad-double by the field refinement: two steps give x0 back within 1e-60 of max |x0| (about 1e-64 seen;
/// b's rounding to quad-double and A's condition number allow about 1e-62), and three the same. Controls: without
/// refinement the solve misses by more than 1e-40 (double-double accuracy, about 1e-32 seen); with a residual off by
/// 1e-40 relative (A scaled by 1 + 1e-40 in it) the refinement converges to the wrong system and misses 1e-60.
#[test]
fn field_refine_reaches_quad_double() {
    let mut r = Rng(62);
    for _ in 0..4 {
        let (d, lu, x0, b) = qd_system(&mut r);
        let bq = qfield(&b);
        let resid = |x: &Fl<QV, B>| bq - d.apply(x);
        let e2 = qd_err(&qvalues(&lu.solve_lanes_refine(&bq, 2, resid)), &x0);
        let e3 = qd_err(&qvalues(&lu.solve_lanes_refine(&bq, 3, resid)), &x0);
        assert!(
            e2 <= 1e-60 && e3 <= 1e-60,
            "refined: {e2:e} (2 steps), {e3:e} (3 steps)"
        );
        let e0 = qd_err(&qvalues(&lu.solve_lanes_refine(&bq, 0, resid)), &x0);
        assert!(e0 > 1e-40, "control: the unrefined solve is within 1e-40 ({e0:e})");
        let s = QV::splat(QD::from_f64(1.0).add_f(1e-40));
        let wrong = |x: &Fl<QV, B>| bq - Fl(d.apply(x).0.map(|v| v * s));
        let ew = qd_err(&qvalues(&lu.solve_lanes_refine(&bq, 3, wrong)), &x0);
        assert!(ew > 1e-60, "control: a residual off by 1e-40 passes ({ew:e})");
    }
}

#[test]
#[should_panic(expected = "FieldSolve: a DDLu of order 8 for a field of 16 values")]
fn field_refine_refuses_a_smaller_lu() {
    let f = qfield(&[QD::from_f64(1.0); M]);
    lu_of_order(M - 8).solve_lanes_refine(&f, 2, |x| *x);
}

/// A quad-double field's four parts' arrays go in and out unchanged (`Fl::<QV, B>::load_parts_qd` and `store_parts_qd`:
/// not renormalized, so parts that overlap stay as they are), value j at lane j % 8 of vector j / 8 as `QV::from_lanes`
/// places them; `get` reads them back, and `Fl::load_parts_qd` with its type inferred from its use compiles (one
/// `load_parts_qd` among the field types). Control: the test parts overlap, so a load that renormalized would move them.
#[test]
fn qd_field_load_store_get() {
    let mut r = Rng(63);
    // overlapping parts (each about 2^-20 of the one before, far above half its ulp)
    let c: [Vec<f64>; 4] = std::array::from_fn(|k| (0..M).map(|_| r.sym() * 2f64.powi(-20 * k as i32)).collect());
    let f = Fl::<QV, B>::load_parts_qd(c.each_ref().map(|p| p.as_slice()));
    let mut out: [Vec<f64>; 4] = std::array::from_fn(|_| vec![0.0; M]);
    f.store_parts_qd(out.each_mut().map(|p| p.as_mut_slice()));
    for k in 0..4 {
        assert!(
            c[k].iter().zip(&out[k]).all(|(a, b)| a.to_bits() == b.to_bits()),
            "part {k}"
        );
    }
    let lanes: Vec<QD> = (0..M)
        .map(|j| QD {
            x: std::array::from_fn(|k| c[k][j]),
        })
        .collect();
    let g = qfield(&lanes);
    for j in 0..M {
        let (q, v) = (f.get(j), g.0[j / 8].lane(j % 8));
        assert!(
            (0..4).all(|k| q.x[k].to_bits() == c[k][j].to_bits() && v.x[k].to_bits() == c[k][j].to_bits()),
            "value {j}"
        );
    }
    let renorm = QD::new([c[0][0], c[1][0], c[2][0], c[3][0]]);
    assert!(
        (0..4).any(|k| renorm.x[k].to_bits() != c[k][0].to_bits()),
        "control: the parts do not overlap"
    );
    // the type inferred from the use, as hp's qsolve calls it: one load_parts_qd on a field type only
    let inferred: Fl<QV, B> = Fl::load_parts_qd(c.each_ref().map(|p| p.as_slice()));
    assert!((0..M).all(|j| inferred.get(j).x == f.get(j).x), "the inferred load");
}

/// The refinement is for values only: a lane type with tangents (Du here) is refused, not given a zero derivative
#[test]
#[should_panic(expected = "FieldSolve::solve_lanes_refine refines values only")]
fn field_refine_refuses_tangent_lanes() {
    let lu = lu_of_order(M);
    let rhs = Fl::<multidouble::native::Du, B>([multidouble::native::Du::splat(DD::from_f64(1.0)); B]);
    lu.solve_lanes_refine(&rhs, 1, |x| rhs - *x);
}

/// A jet is a lane type with tangents, so the refinement refuses it as well
#[test]
#[should_panic(expected = "FieldSolve::solve_lanes_refine refines values only")]
fn field_refine_refuses_a_jet() {
    let lu = lu_of_order(M);
    let rhs = Fl::<QJet<3>, B>([QJet::<3>::splat(DD::ONE); B]);
    lu.solve_lanes_refine(&rhs, 1, |x| rhs - *x);
}

/// The refinement with a tangent refuses a double-double jet, whose orders past 1 it would return as zero
/// (`Lane::from_vt` sets orders 0 and 1 only)
#[test]
#[should_panic(expected = "FieldSolve::solve_lanes_refine_t refines one tangent: a jet would lose its orders past 1")]
fn field_refine_t_refuses_a_jet() {
    let lu = lu_of_order(M);
    let rhs = Fl::<Jet<3>, B>([Jet::<3>::splat(DD::ONE); B]);
    lu.solve_lanes_refine_t(&lu, &rhs, 1, |x| rhs - *x);
}

/// and a quad-double jet likewise
#[test]
#[should_panic(expected = "FieldSolve::solve_lanes_refine_t refines one tangent: a jet would lose its orders past 1")]
fn field_refine_t_refuses_a_quad_double_jet() {
    let lu = lu_of_order(M);
    let rhs = Fl::<QJet<3>, B>([QJet::<3>::splat(DD::ONE); B]);
    lu.solve_lanes_refine_t(&lu, &rhs, 2, |x| rhs - *x);
}

// ---------------------------------------------------------------------------------------------------------------
// tan64, the complex-tangent fields, the refinement with a tangent, and the early end of a series
// ---------------------------------------------------------------------------------------------------------------

/// `Fl::tan64(k)` is lane by lane the lanes' `tan64(k)`, bit for bit, as an `F8` field
#[test]
fn field_tan64_is_the_lanes_tangent() {
    let mut r = Rng(71);
    let (v, _) = field(&mut r, 1.0);
    let mut f = Fl::<Fun<2>, B>::from_vt(&v, &Fl::zero());
    for b in 0..B {
        for k in 0..2 {
            let a: [f64; 8] = std::array::from_fn(|_| r.sym());
            f.0[b].set_tan64(k, multidouble::v8::V8::load(&a));
        }
    }
    for k in 0..2 {
        let t: Fl<F8, B> = f.tan64(k);
        for b in 0..B {
            assert_eq!(
                t.0[b].0.to_array().map(f64::to_bits),
                f.0[b].tan64(k).to_array().map(f64::to_bits)
            );
        }
    }
    assert_ne!(
        f.tan64(0).0[0].0.to_array(),
        f.tan64(1).0[0].0.to_array(),
        "control: the two tangents agree"
    );
}

/// the bits of a field of any lane type: coefficients 0 and 1 (value and tangent) and a jet's others in quad-double
/// (`Lane::coef_qd`, exact), and the f64 tangents
fn lane_bits<T: Lane<S = Native>>(f: &Fl<T, B>) -> Vec<u64> {
    let mut w: Vec<u64> = (0..T::NJ.max(2))
        .flat_map(|k| qvalues(&f.coef_qd(k)).into_iter().flat_map(|q| q.x.map(f64::to_bits)))
        .collect();
    for k in 0..T::NT {
        w.extend(f.tan64(k).0.iter().flat_map(|t| t.0.to_array().map(f64::to_bits)));
    }
    w
}

/// an f64 field of 8 B random values
fn f8_field(r: &mut Rng) -> Fl<F8, B> {
    Fl(std::array::from_fn(|_| {
        multidouble::dual::F8(multidouble::v8::V8::from_array(std::array::from_fn(|_| r.sym())))
    }))
}

/// `Fl::set_tan64` is the lane-by-lane `Lane::set_tan64` loop it replaces (hp's psolve writes a solved f64 tangent
/// so, `out.0[b].set_tan64(k, fd.0[b].hi)`) bit for bit, on `Fu`, `Dtn<3>` and `Fun<2>`, and `tan64` reads back what
/// it set, with the value and the other tangents unchanged. Control: the loop on the next tangent is caught.
#[test]
fn field_set_tan64_is_the_lane_loop() {
    fn check<T: Lane<S = Native>>(r: &mut Rng) {
        let (v, _) = field(r, 1.0);
        let (d, _) = field(r, 1.0);
        let mut f = Fl::<T, B>::from_vt(&v, &d);
        for k in 0..T::NT {
            let t = f8_field(r);
            let (before, mut g) = (f, f);
            for b in 0..B {
                g.0[b].set_tan64(k, t.0[b].0);
            }
            f.set_tan64(k, &t);
            assert_eq!(lane_bits(&f), lane_bits(&g), "the lane loop, tangent {k}");
            let back: Vec<u64> = f
                .tan64(k)
                .0
                .iter()
                .flat_map(|x| x.0.to_array().map(f64::to_bits))
                .collect();
            let want: Vec<u64> = t.0.iter().flat_map(|x| x.0.to_array().map(f64::to_bits)).collect();
            assert_eq!(back, want, "tan64 after set_tan64, tangent {k}");
            for o in (0..T::NT).filter(|&o| o != k) {
                assert_eq!(lane_bits(&f.tan64(o)), lane_bits(&before.tan64(o)), "tangent {o} moved");
            }
            assert_eq!(lane_bits(&f.val()), lane_bits(&before.val()), "the value moved");
            if k + 1 < T::NT {
                let mut wrong = before;
                for b in 0..B {
                    wrong.0[b].set_tan64(k + 1, t.0[b].0);
                }
                assert_ne!(lane_bits(&f), lane_bits(&wrong), "control: the next tangent");
            }
        }
    }
    let mut r = Rng(75);
    check::<Fu>(&mut r);
    check::<Dtn<3>>(&mut r);
    check::<Fun<2>>(&mut r);
}

#[test]
#[should_panic(expected = "Fl::set_tan64: f64 tangent 0 of a lane type with 0 f64 tangents")]
fn field_set_tan64_refuses_a_double_double_tangent() {
    let mut f = Fl::<Du, B>::zero();
    f.set_tan64(0, &Fl::zero());
}

/// `Fu`'s own `set_tan64` ignores k, so the field's check is what refuses its tangent 1
#[test]
#[should_panic(expected = "Fl::set_tan64: f64 tangent 1 of a lane type with 1 f64 tangents")]
fn field_set_tan64_refuses_a_tangent_past_the_last() {
    let mut f = Fl::<Fu, B>::zero();
    f.set_tan64(1, &Fl::zero());
}

/// The unit seeds are hp's hand-built ones bit for bit: `unit_tangent(v, j)` is `from_vt(v, t)` with t loaded with a
/// one at value j (hp's model::jac_column), on every lane type with a tangent; `set_tan64(k, &unit(j))` on a field
/// from `from_vt(v, 0)` is the lane vector's `set_tan64` with e_{j % 8} (hp's jac_columns_n), for three tangents at
/// once; `from_vt_qd(v, &unit(j))` is the `Qu` field built from the quad-double values with the one at value j
/// (hp's qsolve::jac_column_q), and gives its values and tangents back (`coef_qd`). `unit(j)` reads one at j and zero
/// elsewhere. Control: a seed one value off is caught.
#[test]
fn field_unit_seeds_are_the_hand_built_ones() {
    fn seed<T: Lane<S = Native>>(v: &Fl<DV, B>, j: usize) -> Fl<T, B> {
        let mut th = vec![0.0; M];
        let tl = vec![0.0; M];
        th[j] = 1.0;
        Fl::<T, B>::from_vt(v, &Fl::load(&th, &tl))
    }
    fn check<T: Lane<S = Native>>(v: &Fl<DV, B>) {
        for j in [0, 5, 8, M - 1] {
            assert_eq!(
                lane_bits(&Fl::<T, B>::unit_tangent(v, j)),
                lane_bits(&seed::<T>(v, j)),
                "value {j}"
            );
        }
        assert_ne!(
            lane_bits(&Fl::<T, B>::unit_tangent(v, 3)),
            lane_bits(&seed::<T>(v, 4)),
            "control"
        );
    }
    let mut r = Rng(76);
    let (v, _) = field(&mut r, 1.0);
    check::<Du>(&v);
    check::<Dc>(&v);
    check::<Qu>(&v);
    check::<Fu>(&v);
    check::<Dtn<2>>(&v);
    check::<Fun<3>>(&v);
    check::<Jet<4>>(&v);
    check::<QJet<4>>(&v);
    assert!((0..M).all(|i| Fl::<Dc, B>::unit_tangent(&v, 5).tan_im().get(i) == DD::ZERO));
    for j in 0..M {
        let (e, q) = (Fl::<DV, B>::unit(j), Fl::<QV, B>::unit(j));
        for i in 0..M {
            let one: f64 = if i == j { 1.0 } else { 0.0 };
            assert!(e.get(i).hi.to_bits() == one.to_bits() && e.get(i).lo.to_bits() == 0);
            assert!(q.get(i).x[0].to_bits() == one.to_bits() && q.get(i).x[1..].iter().all(|p| p.to_bits() == 0));
        }
    }
    // three f64 tangents seeded on three values
    let tasks = [(0, 2), (1, 9), (2, M - 1)];
    let mut f = Fl::<Dtn<3>, B>::from_vt(&v, &Fl::zero());
    let mut g = f;
    for &(k, j) in &tasks {
        let mut e = [0.0; 8];
        e[j % 8] = 1.0;
        g.0[j / 8].set_tan64(k, multidouble::v8::V8::from_array(e));
        f.set_tan64(k, &Fl::<F8, B>::unit(j));
    }
    assert_eq!(lane_bits(&f), lane_bits(&g));
    let mut wrong = Fl::<Dtn<3>, B>::from_vt(&v, &Fl::zero());
    wrong.set_tan64(1, &Fl::<F8, B>::unit(10));
    assert_ne!(lane_bits(&f), lane_bits(&wrong), "control");
    // a quad-double Jacobian seed
    let vq: Vec<QD> = (0..M).map(|_| jet_coef(&mut r, 0.0, 1.0, true)).collect();
    let tq: Vec<QD> = (0..M).map(|_| jet_coef(&mut r, 0.0, 1.0, true)).collect();
    let (fv, ft) = (qfield(&vq), qfield(&tq));
    let both = Fl::<Qu, B>::from_vt_qd(&fv, &ft);
    assert!(same_qd(&qvalues(&both.coef_qd(0)), &vq) && same_qd(&qvalues(&both.coef_qd(1)), &tq));
    assert!(!same_qd(&qvalues(&both.coef_qd(1)), &vq), "control");
    for j in [0, 9] {
        let mut hand = [Qu::zero(); B];
        for bb in 0..B {
            hand[bb].v = fv.0[bb];
        }
        let mut e = [QD::ZERO; 8];
        e[j % 8] = QD::ONE;
        hand[j / 8].d = QV::from_lanes(&e);
        let s = Fl::<Qu, B>::from_vt_qd(&fv, &Fl::<QV, B>::unit(j));
        assert_eq!(lane_bits(&s), lane_bits(&Fl(hand)), "Qu seed on value {j}");
    }
}

#[test]
#[should_panic(expected = "Fl::unit_tangent: a lane type without a tangent")]
fn field_unit_tangent_refuses_a_value_lane() {
    Fl::<QV, B>::unit_tangent(&Fl::zero(), 0);
}

#[test]
#[should_panic(expected = "Fl::unit: value 16 of a field of 16 values")]
fn field_unit_refuses_a_value_past_the_field() {
    Fl::<DV, B>::unit(M);
}

/// a `Dc` field from its three parts gives them back bit for bit, and `from_vt` sets the imaginary part to zero
#[test]
fn dc_field_parts_round_trip() {
    let mut r = Rng(72);
    let (v, _) = field(&mut r, 1.0);
    let (re, _) = field(&mut r, 1.0);
    let (im, _) = field(&mut r, 1.0);
    let f = Fl::<Dc, B>::from_vri(&v, &re, &im);
    let same = |a: &Fl<DV, B>, b: &Fl<DV, B>| {
        (0..M).all(|i| a.get(i).hi.to_bits() == b.get(i).hi.to_bits() && a.get(i).lo.to_bits() == b.get(i).lo.to_bits())
    };
    assert!(same(&f.val(), &v) && same(&f.tan_re(), &re) && same(&f.tan_im(), &im) && same(&f.tan(), &re));
    assert!(!same(&f.tan_im(), &re), "control");
    let g = Fl::<Dc, B>::from_vt(&v, &re);
    assert!(same(&g.tan_re(), &re) && same(&g.tan_im(), &Fl::zero()));
}

fn qu_field(v: &Fl<QV, B>, d: &Fl<QV, B>) -> Fl<Qu, B> {
    Fl(std::array::from_fn(|b| Qu { v: v.0[b], d: d.0[b] }))
}

fn qu_val(f: &Fl<Qu, B>) -> Vec<QD> {
    qvalues(&Fl(f.0.map(|q| q.v)))
}

fn qu_tan(f: &Fl<Qu, B>) -> Vec<QD> {
    qvalues(&Fl(f.0.map(|q| q.d)))
}

fn same_qd(x: &[QD], y: &[QD]) -> bool {
    x.iter()
        .zip(y)
        .all(|(a, b)| a.x.iter().zip(b.x.iter()).all(|(p, q)| p.to_bits() == q.to_bits()))
}

/// With the tangent system the value system's (A_d = 0, lu_t the same LU), `solve_lanes_refine_t` on `Qu` is
/// `solve_lanes_refine` on the value and on the tangent separately, bit for bit, for 0 to 3 steps; without a tangent
/// (`QV`) it is `solve_lanes_refine` bit for bit. Control: the tangent against the value's refinement must differ.
#[test]
fn field_refine_t_is_refine_on_value_and_tangent() {
    let mut r = Rng(73);
    let (d, lu, x0, b) = qd_system(&mut r);
    let (bq, tq) = (qfield(&b), qfield(&x0));
    let rhs = qu_field(&bq, &tq);
    for steps in 0..4 {
        let x = lu.solve_lanes_refine_t(&lu, &rhs, steps, |x: &Fl<Qu, B>| rhs - d.apply(x));
        let xv = lu.solve_lanes_refine(&bq, steps, |x: &Fl<QV, B>| bq - d.apply(x));
        let xt = lu.solve_lanes_refine(&tq, steps, |x: &Fl<QV, B>| tq - d.apply(x));
        assert!(same_qd(&qu_val(&x), &qvalues(&xv)), "value, {steps} steps");
        assert!(same_qd(&qu_tan(&x), &qvalues(&xt)), "tangent, {steps} steps");
        assert!(!same_qd(&qu_tan(&x), &qvalues(&xv)), "control, {steps} steps");
        let y = lu.solve_lanes_refine_t(&lu, &bq, steps, |x: &Fl<QV, B>| bq - d.apply(x));
        assert!(same_qd(&qvalues(&y), &qvalues(&xv)), "QV, {steps} steps");
    }
}

/// A(t) x(t) = b with A(t) = A + t E: the tangent of x is -A^-1 E x. With `Qu` lanes whose residual carries E x_v
/// on the tangent, three refinement steps give the tangent to 1e-58 of the reference (two quad-double refinements:
/// x, then -A^-1 E x), the value to 1e-60 as `solve_lanes_refine` does. Controls: one step leaves the tangent above
/// 1e-40 (the first tangent solve ignores E); a residual with E scaled by 1 + 1e-30 converges to the wrong tangent.
#[test]
fn field_refine_t_reaches_quad_double_with_a_matrix_tangent() {
    let mut r = Rng(74);
    let (d, lu, _, b) = qd_system(&mut r);
    let (e, _) = matrix(&mut r);
    let bq = qfield(&b);
    let xv = lu.solve_lanes_refine(&bq, 3, |x: &Fl<QV, B>| bq - d.apply(x));
    let ex = -e.apply(&xv);
    let t_ref = lu.solve_lanes_refine(&ex, 3, |x: &Fl<QV, B>| ex - d.apply(x));
    let rhs = qu_field(&bq, &Fl::<QV, B>::zero());
    let resid = |scale: QD| {
        let (e, d, rhs) = (&e, &d, &rhs);
        move |x: &Fl<Qu, B>| {
            let ev = e.apply(&Fl::<QV, B>(x.0.map(|q| q.v)));
            let s = QV::splat(scale);
            *rhs - d.apply(x)
                - Fl(std::array::from_fn(|k| Qu {
                    v: QV::zero(),
                    d: ev.0[k] * s,
                }))
        }
    };
    let x3 = lu.solve_lanes_refine_t(&lu, &rhs, 3, resid(QD::ONE));
    let (ev, et) = (
        qd_err(&qu_val(&x3), &qvalues(&xv)),
        qd_err(&qu_tan(&x3), &qvalues(&t_ref)),
    );
    assert!(ev <= 1e-60 && et <= 1e-58, "value {ev:e}, tangent {et:e}");
    let x1 = lu.solve_lanes_refine_t(&lu, &rhs, 1, resid(QD::ONE));
    let e1 = qd_err(&qu_tan(&x1), &qvalues(&t_ref));
    assert!(e1 > 1e-40, "control: one step gives the tangent to {e1:e}");
    let xw = lu.solve_lanes_refine_t(&lu, &rhs, 3, resid(QD::from_f64(1.0).add_f(1e-30)));
    let ew = qd_err(&qu_tan(&xw), &qvalues(&t_ref));
    assert!(ew > 1e-58, "control: E scaled by 1 + 1e-30 passes ({ew:e})");
}

/// the order after which `TangentTail` ends a series whose tangent terms are 0.75 (r s)^k (s = 2) on two fields: the
/// first k with run orders in a row of (r s)^k <= tol, and at least kmin; None if never within 60 orders
fn tail_order<T: Lane>(mk: impl Fn(f64) -> Fl<T, B>, r: f64, tol: f64, run: usize, kmin: usize) -> Option<usize> {
    let mut tail = TangentTail::new(r, tol, run, kmin);
    (0..60).find(|&k| {
        let (f, g) = (mk(0.75 * 2f64.powi(k as i32)), mk(0.5 * 2f64.powi(k as i32)));
        tail.done(k, &[&f, &g])
    })
}

/// value 1, tangent t (every lane, the last f64 tangent where the lane has them)
fn with_tangent<T: Lane>(t: f64) -> Fl<T, B> {
    let mut f = Fl::<T, B>::from_vt(&Fl::splat(DD::ONE), &Fl::splat(DD::from_f64(t)));
    if T::TAN_F64 {
        for b in 0..B {
            f.0[b].set_tan64(T::NT - 1, multidouble::v8::V8::splat(t));
        }
    }
    f
}

/// Terms 0.75 2^-k (r = 1/4), tol 2^-10, run 3: the run starts at k = 10 and the series ends after k = 12, on the
/// double-double tangents (`Du`), the f64 tangents (`Fu`, `Dtn<2>`, `Fun<2>`) and the quad-double ones (`Qu`); kmin 20
/// moves the end to k = 20. Controls: a value lane type (`DV`) never ends; r = 1/2 (constant terms) never ends;
/// tol 0 never ends; a tangent seeded 2^20 larger on the last order breaks the run (the series ends 3 orders later).
#[test]
fn tangent_tail_ends_after_the_predicted_order() {
    let (r, tol) = (0.25, 2f64.powi(-10));
    assert_eq!(tail_order(with_tangent::<Du>, r, tol, 3, 2), Some(12));
    assert_eq!(tail_order(with_tangent::<Fu>, r, tol, 3, 2), Some(12));
    assert_eq!(tail_order(with_tangent::<Dtn<2>>, r, tol, 3, 2), Some(12));
    assert_eq!(tail_order(with_tangent::<Fun<2>>, r, tol, 3, 2), Some(12));
    assert_eq!(tail_order(with_tangent::<Qu>, r, tol, 3, 2), Some(12));
    assert_eq!(tail_order(with_tangent::<Du>, r, tol, 3, 20), Some(20));
    assert_eq!(tail_order(with_tangent::<Du>, r, tol, 1, 2), Some(10));
    assert_eq!(tail_order(with_tangent::<DV>, r, tol, 3, 2), None, "control: values");
    assert_eq!(
        tail_order(with_tangent::<Du>, 0.5, tol, 3, 2),
        None,
        "control: constant terms"
    );
    assert_eq!(tail_order(with_tangent::<Du>, r, 0.0, 3, 2), None, "control: tol 0");
    let mut tail = TangentTail::new(r, tol, 3, 2);
    let mut end = None;
    for k in 0..60 {
        let f = with_tangent::<Du>(0.75 * 2f64.powi(k as i32) * if k == 12 { 2f64.powi(20) } else { 1.0 });
        if tail.done(k, &[&f]) {
            end = Some(k);
            break;
        }
    }
    assert_eq!(
        end,
        Some(15),
        "control: a large term at k = 12 does not restart the run"
    );
}

/// the order after which `TangentTail` (r 1, tol 0.1, run 1, kmin 0) ends a series whose tangent pair at order k is
/// `ts[k]`, on a lane with that many tangents (a lane with one reads the first of each pair); None if it never ends
fn tail_pairs<T: Lane<S = Native>>(ts: &[[f64; 2]]) -> Option<usize> {
    let mut tail = TangentTail::new(1.0, 0.1, 1, 0);
    ts.iter().enumerate().find_map(|(k, t)| {
        let t: Vec<Fl<multidouble::native::DV, B>> = t.iter().map(|&x| Fl::splat(DD::from_f64(x))).collect();
        let f = Fl::<T, B>::from_vt_n(&Fl::splat(DD::ONE), &t[..T::NTD.max(1)]);
        tail.done(k, &[&f]).then_some(k)
    })
}

/// A lane with several tangents ends a series only when all of them are small. Tangent pairs (1, 0), (0, 1), (0, 0):
/// the end is after order 2 on `Dun<2>`, `Qun<2>` and `Oun<2>`, not after order 1 (where tangent 1 is still 1).
/// Controls: the pairs (1, 0), (0, 0) end after order 1 on the same lanes; `Du`, which carries the first tangent
/// only, does end after order 1 on the first set of pairs.
#[test]
fn tangent_tail_reads_every_tangent() {
    let (live, dead) = (
        [[1.0, 0.0], [0.0, 1.0], [0.0, 0.0]],
        [[1.0, 0.0], [0.0, 0.0], [0.0, 0.0]],
    );
    assert_eq!(tail_pairs::<Dun<2>>(&live), Some(2), "Dun<2>");
    assert_eq!(tail_pairs::<Qun<2>>(&live), Some(2), "Qun<2>");
    assert_eq!(tail_pairs::<Oun<2>>(&live), Some(2), "Oun<2>");
    assert_eq!(tail_pairs::<Dun<2>>(&dead), Some(1), "control: Dun<2>");
    assert_eq!(tail_pairs::<Qun<2>>(&dead), Some(1), "control: Qun<2>");
    assert_eq!(tail_pairs::<Oun<2>>(&dead), Some(1), "control: Oun<2>");
    assert_eq!(tail_pairs::<Du>(&live), Some(1), "control: Du reads one tangent");
}

// ---------------------------------------------------------------------------------------------------------------
// the order-by-order jet solves
// ---------------------------------------------------------------------------------------------------------------

/// A jet system (omega(h) D + diag kappa(h)) x(h) = rhs(h), the form of a regular-horizon series' systems: D a
/// constant matrix with entries below 0.05, omega(h) a series constant over the values with omega_0 in [1, 2), and
/// kappa(h) a field with kappa_0 in [2, 3), so that A_0 = omega_0 D + diag kappa_0 is diagonally dominant. The
/// coefficients are quad-doubles with all four parts in use, or double-doubles. `lu` is the LU of A_0 rounded to
/// double-double.
struct JetSystem {
    d: DMat<Native, B>,
    /// D by rows
    dd: Vec<DD>,
    omega: Vec<QD>,
    kappa: Vec<Vec<QD>>,
    lu: DDLu,
}

/// c + w u (u uniform in [-1, 1)) with all four parts in use, or rounded to double-double
fn jet_coef(r: &mut Rng, c: f64, w: f64, qd: bool) -> QD {
    let h = c + w * r.sym();
    let a = h.abs();
    let q = QD::from_dd(DD::new(h, r.sym() * a * 2f64.powi(-53)))
        .add_dd(DD::new(r.sym() * a * 2f64.powi(-106), r.sym() * a * 2f64.powi(-159)));
    if qd {
        q
    } else {
        QD::from_dd(q.to_dd())
    }
}

/// n coefficients of a field, each value in [-1, 1)
fn jet_coefs(r: &mut Rng, n: usize, qd: bool) -> Vec<Vec<QD>> {
    (0..n)
        .map(|_| (0..M).map(|_| jet_coef(r, 0.0, 1.0, qd)).collect())
        .collect()
}

fn jet_system(r: &mut Rng, n: usize, qd: bool) -> JetSystem {
    let dd: Vec<DD> = (0..M * M)
        .map(|_| DD::new(0.05 * r.sym(), 0.05 * r.sym() * 1e-17))
        .collect();
    let (h, l): (Vec<f64>, Vec<f64>) = dd.iter().map(|d| (d.hi, d.lo)).unzip();
    let omega: Vec<QD> = (0..n)
        .map(|k| {
            if k == 0 {
                jet_coef(r, 1.5, 0.5, qd)
            } else {
                jet_coef(r, 0.0, 1.0, qd)
            }
        })
        .collect();
    let kappa: Vec<Vec<QD>> = (0..n)
        .map(|k| {
            (0..M)
                .map(|_| {
                    if k == 0 {
                        jet_coef(r, 2.5, 0.5, qd)
                    } else {
                        jet_coef(r, 0.0, 1.0, qd)
                    }
                })
                .collect()
        })
        .collect();
    let ld = ld_for(M);
    let (mut ch, mut cl) = (vec![0.0; ld * M], vec![0.0; ld * M]);
    for i in 0..M {
        for j in 0..M {
            let mut a = omega[0].to_dd() * dd[i * M + j];
            if i == j {
                a = a + kappa[0][i].to_dd();
            }
            ch[j * ld + i] = a.hi;
            cl[j * ld + i] = a.lo;
        }
    }
    let lu = DDLu::factor(M, ld, ch, cl, false).unwrap();
    JetSystem {
        d: DMat::from_rows(&h, &l),
        dd,
        omega,
        kappa,
        lu,
    }
}

/// a jet constant over the values (`Lane::set_coef_qd`, so rounded to double-double on `Jet`)
fn jet_scalar<T: Lane<S = Native>>(c: &[QD]) -> T {
    let mut t = T::zero();
    for (k, &q) in c.iter().enumerate() {
        t.set_coef_qd(k, QV::splat(q));
    }
    t
}

/// a jet field with the values c[k] as its coefficient k
fn jet_field<T: Lane<S = Native>>(c: &[Vec<QD>]) -> Fl<T, B> {
    let mut f = Fl::<T, B>::zero();
    for (k, v) in c.iter().enumerate() {
        f.set_coef_qd(k, &qfield(v));
    }
    f
}

/// the bits of every coefficient in quad-double (exact for `Jet`), order by order
fn jet_bits<T: Lane<S = Native>>(f: &Fl<T, B>) -> Vec<u64> {
    (0..T::NJ)
        .flat_map(|k| qvalues(&f.coef_qd(k)).into_iter().flat_map(|q| q.x.map(f64::to_bits)))
        .collect()
}

fn dv_bits(f: &Fl<DV, B>) -> Vec<u64> {
    (0..M)
        .flat_map(|i| [f.get(i).hi.to_bits(), f.get(i).lo.to_bits()])
        .collect()
}

/// FNV-1a
fn fold_bits(h: u64, w: &[u64]) -> u64 {
    w.iter().fold(h, |h, &w| (h ^ w).wrapping_mul(0x0000_0100_0000_01b3))
}

/// psolve's double-double jet branch (choptuik-large-d, hp/src/model.rs, multidouble 2.0.0), the code
/// `solve_lanes_jet` is to replace bit for bit
fn psolve_jet<T: Lane<S = Native>>(
    d: &DMat<Native, B>,
    lu: &DDLu,
    kappa: &Fl<T, B>,
    rhs: &Fl<T, B>,
    omega: T,
) -> Fl<T, B> {
    let mut f = Fl::<T, B>::zero();
    let mut fs: Vec<Fl<DV, B>> = Vec::with_capacity(T::NJ);
    for k in 0..T::NJ {
        let mut r = rhs.coef(k);
        for j in 1..=k {
            let dfv = d.apply::<DV>(&fs[k - j]);
            let od = Fl::<DV, B>([omega.coef(j); B]);
            r = (r - dfv * od) - kappa.coef(j) * fs[k - j];
        }
        let fk = lu.solve_lanes(&r);
        f.set_coef(k, &fk);
        fs.push(fk);
    }
    f
}

/// psolve's quad-double jet branch, likewise for `solve_lanes_jet_refine`
fn psolve_qjet<T: Lane<S = Native>>(
    d: &DMat<Native, B>,
    lu: &DDLu,
    kappa: &Fl<T, B>,
    rhs: &Fl<T, B>,
    omega: T,
    steps: usize,
) -> Fl<T, B> {
    let om: Vec<QV> = (0..T::NJ).map(|j| omega.coef_qd(j)).collect();
    let k0 = kappa.coef_qd(0);
    let mut f = Fl::<T, B>::zero();
    let mut fs: Vec<Fl<QV, B>> = Vec::with_capacity(T::NJ);
    for k in 0..T::NJ {
        let mut r = rhs.coef_qd(k);
        for j in 1..=k {
            r = (r - d.apply(&fs[k - j]).mul_t(om[j])) - kappa.coef_qd(j) * fs[k - j];
        }
        let fk = lu.solve_lanes_refine(&r, steps, |x| r - (d.apply(x).mul_t(om[0]) + k0 * *x));
        f.set_coef_qd(k, &fk);
        fs.push(fk);
    }
    f
}

/// `solve_lanes_jet` with psolve's coupling
fn solve_dd<T: Lane<S = Native>>(s: &JetSystem, kappa: &Fl<T, B>, rhs: &Fl<T, B>, omega: T) -> Fl<T, B> {
    s.lu.solve_lanes_jet(rhs, |j, x, r| {
        (r - s.d.apply::<DV>(x) * Fl([omega.coef(j); B])) - kappa.coef(j) * *x
    })
}

/// `solve_lanes_jet_refine` with psolve's coupling and residual
fn solve_qd<T: Lane<S = Native>>(s: &JetSystem, kappa: &Fl<T, B>, rhs: &Fl<T, B>, omega: T, steps: usize) -> Fl<T, B> {
    let om: Vec<QV> = (0..T::NJ).map(|j| omega.coef_qd(j)).collect();
    let k0 = kappa.coef_qd(0);
    s.lu.solve_lanes_jet_refine(
        rhs,
        steps,
        |j, x, r| (r - s.d.apply(x).mul_t(om[j])) - kappa.coef_qd(j) * *x,
        |r, x| *r - (s.d.apply(x).mul_t(om[0]) + k0 * *x),
    )
}

/// One random system of N orders through both solves and both of psolve's loops, bit for bit, the outputs folded
/// into h. Returns whether the coupling reassociated, r - (omega_j D x + kappa_j x), changed a bit (double-double,
/// quad-double).
fn psolve_case<const N: usize>(r: &mut Rng, h: &mut [u64; 2]) -> [bool; 2] {
    let s = jet_system(r, N, false);
    let (kappa, omega) = (jet_field::<Jet<N>>(&s.kappa), jet_scalar::<Jet<N>>(&s.omega));
    let c = jet_coefs(r, N, false);
    let rhs = jet_field::<Jet<N>>(&c);
    let x = solve_dd(&s, &kappa, &rhs, omega);
    assert_eq!(
        jet_bits(&x),
        jet_bits(&psolve_jet(&s.d, &s.lu, &kappa, &rhs, omega)),
        "Jet<{N}>"
    );
    h[0] = fold_bits(h[0], &jet_bits(&x));
    // a quad-double jet of the same double-double data is solved in double-double alike
    let (kq, oq) = (jet_field::<QJet<N>>(&s.kappa), jet_scalar::<QJet<N>>(&s.omega));
    assert_eq!(
        jet_bits(&solve_dd(&s, &kq, &jet_field::<QJet<N>>(&c), oq)),
        jet_bits(&x),
        "QJet<{N}> in dd"
    );
    let re = s.lu.solve_lanes_jet(&rhs, |j, x, r| {
        r - (s.d.apply::<DV>(x) * Fl([omega.coef(j); B]) + kappa.coef(j) * *x)
    });
    let moved_dd = jet_bits(&re) != jet_bits(&x);
    let s = jet_system(r, N, true);
    let (kappa, omega) = (jet_field::<QJet<N>>(&s.kappa), jet_scalar::<QJet<N>>(&s.omega));
    let rhs = jet_field::<QJet<N>>(&jet_coefs(r, N, true));
    for steps in [0, 2, 3] {
        let x = solve_qd(&s, &kappa, &rhs, omega, steps);
        let want = psolve_qjet(&s.d, &s.lu, &kappa, &rhs, omega, steps);
        assert_eq!(jet_bits(&x), jet_bits(&want), "QJet<{N}>, {steps} steps");
        h[1] = fold_bits(h[1], &jet_bits(&x));
    }
    let om: Vec<QV> = (0..N).map(|j| omega.coef_qd(j)).collect();
    let k0 = kappa.coef_qd(0);
    let re = s.lu.solve_lanes_jet_refine(
        &rhs,
        2,
        |j, x, r| r - (s.d.apply(x).mul_t(om[j]) + kappa.coef_qd(j) * *x),
        |r, x| *r - (s.d.apply(x).mul_t(om[0]) + k0 * *x),
    );
    [
        moved_dd,
        jet_bits(&re) != jet_bits(&solve_qd(&s, &kappa, &rhs, omega, 2)),
    ]
}

/// The jet solves with psolve's coupling are psolve's own jet loops (choptuik-large-d's hp/src/model.rs, written out
/// above) bit for bit, on `Jet<N>` and on `QJet<N>` with 0, 2 and 3 refinement steps, N = 2, 5 and 8, so that hp can
/// call them without a change in its results; a quad-double jet in `solve_lanes_jet` is the double-double one on its
/// rounded coefficients. The outputs' bits are pinned (hashes recorded with the first implementation and again with
/// 9.0.0's double-double divide; every backend gives these bits). Control: the coupling reassociated, r - (omega_j D x
/// + kappa_j x), changes the bits.
#[test]
fn jet_solves_are_the_psolve_loops_bitwise() {
    let mut r = Rng(81);
    let mut h = [0xcbf2_9ce4_8422_2325u64; 2];
    let mut moved = [false; 2];
    for _ in 0..3 {
        for (i, m) in [
            psolve_case::<2>(&mut r, &mut h),
            psolve_case::<5>(&mut r, &mut h),
            psolve_case::<8>(&mut r, &mut h),
        ]
        .concat()
        .into_iter()
        .enumerate()
        {
            moved[i % 2] |= m;
        }
    }
    let want: [u64; 2] = [0xd857_d5cb_dc21_f6f3, 0x21fd_8ce2_4646_81af];
    assert!(
        h == want,
        "pinned: {:#018x} {:#018x}, want {:#018x} {:#018x}",
        h[0],
        h[1],
        want[0],
        want[1]
    );
    assert!(
        moved == [true, true],
        "control: a reassociated coupling gives the same bits ({moved:?})"
    );
}

/// a planted solution x(h) and rhs(h) = A(h) x(h) formed exactly (dyadic arithmetic) and rounded to quad-double, or
/// to double-double, sum_{j=0..k} (omega_j D + diag kappa_j) x_{k-j} at order k
fn jet_planted(r: &mut Rng, s: &JetSystem, n: usize, qd: bool) -> (Vec<Vec<QD>>, Vec<Vec<QD>>) {
    let x = jet_coefs(r, n, qd);
    let rhs = (0..n)
        .map(|k| {
            (0..M)
                .map(|i| {
                    let mut acc = Dy::zero();
                    for j in 0..=k {
                        let xs = &x[k - j];
                        let mut dx = Dy::zero();
                        for l in 0..M {
                            let dil = Dy::from_f64(s.dd[i * M + l].hi).add(&Dy::from_f64(s.dd[i * M + l].lo));
                            dx = dx.add(&dil.mul(&xs[l].exact()));
                        }
                        acc = acc.add(&s.omega[j].exact().mul(&dx));
                        acc = acc.add(&s.kappa[j][i].exact().mul(&xs[i].exact()));
                    }
                    let g = acc.greedy4();
                    if qd {
                        QD { x: g }
                    } else {
                        QD::from_dd(DD::new(g[0], g[1]))
                    }
                })
                .collect()
        })
        .collect();
    (x, rhs)
}

/// worst over the orders of max_i |x_k,i - planted_k,i| / max_i |planted_k,i|
fn jet_err<T: Lane<S = Native>>(f: &Fl<T, B>, planted: &[Vec<QD>]) -> f64 {
    (0..T::NJ)
        .map(|k| qd_err(&qvalues(&f.coef_qd(k)), &planted[k]))
        .fold(0.0, f64::max)
}

/// Planted solutions of jet systems against the solves with psolve's coupling: `Jet<8>` within 1e-29 of the
/// planted coefficients (double-double rounding of the right-hand side and the solves, carried through the orders;
/// 5e-32 seen), also through the refined solve, and `QJet<8>` with two refinement steps within 1e-60 (1e-64 seen).
/// Controls: the coupling with its sign flipped, r + A_j x, and the coupling without its last term, j = k skipped,
/// miss the double-double bound; no refinement (steps 0) misses the quad-double bound, and so does the quad-double
/// jet through the double-double solve.
#[test]
fn jet_solves_reach_the_planted_solution() {
    let mut r = Rng(82);
    let (mut worst_dd, mut worst_qd) = (0.0f64, 0.0f64);
    for _ in 0..3 {
        let s = jet_system(&mut r, 8, false);
        let (x0, c) = jet_planted(&mut r, &s, 8, false);
        let (kappa, omega, rhs) = (
            jet_field::<Jet<8>>(&s.kappa),
            jet_scalar::<Jet<8>>(&s.omega),
            jet_field::<Jet<8>>(&c),
        );
        let e = jet_err(&solve_dd(&s, &kappa, &rhs, omega), &x0);
        assert!(e <= 1e-29, "Jet<8>: {e:e}");
        worst_dd = worst_dd.max(e);
        let flip = s.lu.solve_lanes_jet(&rhs, |j, x, r| {
            (r + s.d.apply::<DV>(x) * Fl([omega.coef(j); B])) + kappa.coef(j) * *x
        });
        let e = jet_err(&flip, &x0);
        assert!(e > 1e-29, "control: the coupling's sign flipped passes ({e:e})");
        // per order k the calls are j = 1, ..., k, so the last skips A_k x_0
        let mut calls = 0;
        let skip = s.lu.solve_lanes_jet(&rhs, |j, x, r| {
            calls += 1;
            if j > 1 && calls % j == 0 {
                return r;
            }
            (r - s.d.apply::<DV>(x) * Fl([omega.coef(j); B])) - kappa.coef(j) * *x
        });
        let e = jet_err(&skip, &x0);
        assert!(e > 1e-29, "control: the coupling without its last term passes ({e:e})");
        // a double-double jet through the refined solve, its coefficients rounded back to double-double
        let e = jet_err(&solve_qd(&s, &kappa, &rhs, omega, 2), &x0);
        assert!(e <= 1e-29, "Jet<8> refined: {e:e}");

        let s = jet_system(&mut r, 8, true);
        let (x0, c) = jet_planted(&mut r, &s, 8, true);
        let (kappa, omega, rhs) = (
            jet_field::<QJet<8>>(&s.kappa),
            jet_scalar::<QJet<8>>(&s.omega),
            jet_field::<QJet<8>>(&c),
        );
        let e = jet_err(&solve_qd(&s, &kappa, &rhs, omega, 2), &x0);
        assert!(e <= 1e-60, "QJet<8>: {e:e}");
        worst_qd = worst_qd.max(e);
        let e0 = jet_err(&solve_qd(&s, &kappa, &rhs, omega, 0), &x0);
        assert!(e0 > 1e-60, "control: the unrefined solve passes ({e0:e})");
        let ed = jet_err(&solve_dd(&s, &kappa, &rhs, omega), &x0);
        assert!(ed > 1e-60, "control: the double-double solve passes ({ed:e})");
    }
    println!("worst error: Jet<8> {worst_dd:.1e}, QJet<8> {worst_qd:.1e}");
}

/// `solve_lanes_jet` on `Jet<2>` is the solve of a system with a tangent on `Du` lanes, value x_v = A_0^-1 r_v and
/// tangent x_d = A_0^-1 (r_d - omega_d D x_v - kappa_d x_v), bit for bit. Control: the jet's coupling with the sign
/// of omega_1 D x flipped differs.
#[test]
fn jet_solve_of_order_one_is_the_dual_solve() {
    let mut r = Rng(83);
    for _ in 0..3 {
        let s = jet_system(&mut r, 2, false);
        let c = jet_coefs(&mut r, 2, false);
        let (kappa, omega, rhs) = (
            jet_field::<Jet<2>>(&s.kappa),
            jet_scalar::<Jet<2>>(&s.omega),
            jet_field::<Jet<2>>(&c),
        );
        let x = solve_dd(&s, &kappa, &rhs, omega);
        let kd = Fl::<Du, B>::from_vt(&kappa.coef(0), &kappa.coef(1));
        let od = Du::from_vt(omega.coef(0), omega.coef(1));
        let rd = Fl::<Du, B>::from_vt(&rhs.coef(0), &rhs.coef(1));
        let fv = s.lu.solve_lanes(&rd.val());
        let rt = (rd.tan() - s.d.apply::<DV>(&fv) * Fl([od.tan(); B])) - kd.tan() * fv;
        let fd = s.lu.solve_lanes(&rt);
        assert_eq!(dv_bits(&x.coef(0)), dv_bits(&fv));
        assert_eq!(dv_bits(&x.coef(1)), dv_bits(&fd));
        let flip = s.lu.solve_lanes_jet(&rhs, |j, x, r| {
            (r + s.d.apply::<DV>(x) * Fl([omega.coef(j); B])) - kappa.coef(j) * *x
        });
        assert_ne!(dv_bits(&flip.coef(1)), dv_bits(&fd), "control");
    }
}

/// The jet solves refuse a lane type without jet coefficients
#[test]
#[should_panic(expected = "FieldSolve::solve_lanes_jet solves jets")]
fn jet_solve_refuses_a_dual_lane() {
    let lu = lu_of_order(M);
    let rhs = Fl::<Du, B>([Du::splat(DD::ONE); B]);
    lu.solve_lanes_jet(&rhs, |_, _, r| r);
}

#[test]
#[should_panic(expected = "FieldSolve::solve_lanes_jet_refine solves jets")]
fn jet_solve_refine_refuses_a_value_lane() {
    let lu = lu_of_order(M);
    let rhs = qfield(&[QD::ONE; M]);
    lu.solve_lanes_jet_refine(&rhs, 2, |_, _, r| r, |r, _| *r);
}

/// `Fl::from_fn` puts f(j) in lane j, as `get(j)` reads it and as `load` from the parts of the 8 B values does.
/// Control: the lanes of the reversed function differ from them.
#[test]
fn from_fn_puts_f_of_j_in_lane_j() {
    let f = |j: usize| DD::new(j as f64 + 0.5, (j as f64 + 1.0) * 2f64.powi(-60));
    let x = Fl::<DV, B>::from_fn(f);
    let v: Vec<DD> = (0..M).map(f).collect();
    let (hi, lo) = multidouble::dd::split(&v);
    let y = Fl::<DV, B>::load(&hi, &lo);
    for j in 0..M {
        assert_eq!((x.get(j).hi, x.get(j).lo), (v[j].hi, v[j].lo), "lane {j}");
        assert_eq!((y.get(j).hi, y.get(j).lo), (v[j].hi, v[j].lo), "lane {j} by load");
    }
    // control
    let r = Fl::<DV, B>::from_fn(|j| f(M - 1 - j));
    assert!((0..M).any(|j| r.get(j).hi != v[j].hi));
}

/// The number of entries of D f on Fun<N> lanes that differ between a Toeplitz D's dense products (the fused
/// multiply-adds, or SME's where the CPU has them and B >= 20) and its products by diagonals
/// (`DMat::use_diagonals`); with `moved`, the diagonal form's D has its diagonal i - j = 1 one ulp up, a Toeplitz D
/// other than the dense one.
fn diagonal_mismatches<const B: usize, const N: usize>(seed: u64, moved: bool) -> usize {
    use multidouble::native::V8;
    let m = 8 * B;
    let mut r = Rng(seed);
    let diag: Vec<f64> = (0..2 * m - 1).map(|_| r.sym()).collect();
    let hi: Vec<f64> = (0..m * m).map(|x| diag[m - 1 + x / m - x % m]).collect();
    let lo: Vec<f64> = (0..m * m).map(|_| r.sym() * 1e-17).collect();
    let dense = DMat::<Native, B>::from_rows(&hi, &lo);
    let mut hi2 = hi.clone();
    if moved {
        for i in 1..m {
            hi2[i * m + i - 1] = hi2[i * m + i - 1].next_up();
        }
    }
    let mut by_diag = DMat::<Native, B>::from_rows(&hi2, &lo);
    assert!(by_diag.use_diagonals() && by_diag.uses_diagonals() && !dense.uses_diagonals());
    let mut vector = || V8::from_array(std::array::from_fn(|_| r.sym()));
    let f: Fl<Fun<N>, B> = Fl(std::array::from_fn(|_| Fun {
        v: vector(),
        d: std::array::from_fn(|_| vector()),
    }));
    let (want, got) = (dense.apply(&f), by_diag.apply(&f));
    let bits = |x: &Fun<N>| -> Vec<u64> {
        std::iter::once(x.v)
            .chain(x.d)
            .flat_map(|v| v.to_array().map(f64::to_bits))
            .collect()
    };
    (0..B)
        .map(|b| {
            bits(&want.0[b])
                .iter()
                .zip(bits(&got.0[b]))
                .filter(|(a, c)| **a != *c)
                .count()
        })
        .sum()
}

/// `DMat::use_diagonals` on a Toeplitz D gives the dense products bit for bit on Fun<1>, Fun<4> and Fun<8> lanes at
/// B 1, 6 and 20, and a D that is not Toeplitz is refused and keeps its dense products.
#[test]
fn dmat_diagonals_match_the_dense_products() {
    let bad = diagonal_mismatches::<1, 1>(71, false)
        + diagonal_mismatches::<1, 4>(72, false)
        + diagonal_mismatches::<6, 4>(73, false)
        + diagonal_mismatches::<6, 8>(74, false)
        + diagonal_mismatches::<20, 4>(75, false);
    assert_eq!(bad, 0);
    let mut r = Rng(76);
    let h: Vec<f64> = (0..48 * 48).map(|_| r.sym()).collect();
    let mut d = DMat::<Native, 6>::from_rows(&h, &vec![0.0; 48 * 48]);
    assert!(!d.use_diagonals() && !d.uses_diagonals());
}

/// Control: the diagonal form of a D with one diagonal moved by an ulp gives other products.
#[test]
fn control_dmat_diagonals_moved_diagonal_is_caught() {
    assert!(diagonal_mismatches::<6, 4>(73, true) > 0);
}

/// A D of order 8 B with D[8 B - 1 - i][8 B - 1 - j] = s D[i][j], as row-major hi / lo arrays: random double-double
/// top rows mirrored into the bottom ones, or with `toeplitz` D[i][j] = v(i - j) with v(-k) = s v(k) (and v(0) = 0
/// where s = -1), symmetric or antisymmetric
fn mirrored(r: &mut Rng, m: usize, s: f64, toeplitz: bool) -> (Vec<f64>, Vec<f64>) {
    let mut d = vec![DD::ZERO; m * m];
    if toeplitz {
        let v: Vec<DD> = (0..m)
            .map(|k| if k == 0 && s < 0.0 { DD::ZERO } else { r.dd(3) })
            .collect();
        for i in 0..m {
            for j in 0..m {
                d[i * m + j] = if i >= j {
                    v[i - j]
                } else if s < 0.0 {
                    -v[j - i]
                } else {
                    v[j - i]
                };
            }
        }
    } else {
        for i in 0..m / 2 {
            for j in 0..m {
                let t = r.dd(3);
                d[i * m + j] = t;
                d[(m - 1 - i) * m + m - 1 - j] = if s < 0.0 { -t } else { t };
            }
        }
    }
    d.iter().map(|x| (x.hi, x.lo)).unzip()
}

/// The largest error of the f64 lanes' D f by D's halves (`DMat::use_halves`, on Fun<4>) relative to its bound
/// (4 B + 4) 2^-53 S_i, against D f in double-double, and the same for the dense product against its bound
/// (8 B + 2) 2^-53 sum_j |D[i][j] x_j|; with F8's and Fu's products by the halves checked against Fun<4>'s value and
/// first tangent, bit for bit. The field's entries span 2^-20 to 2^20, and its lane vector 0 is its mirror's
/// negative plus a part in 2^-30 (e of nearly 0 against o) in the value and its mirror in the first tangent.
fn halves_err<const B: usize>(seed: u64, s: f64, toeplitz: bool) -> (f64, f64) {
    let m = 8 * B;
    let mut r = Rng(seed);
    let (h, l) = mirrored(&mut r, m, s, toeplitz);
    let dense = DMat::<Native, B>::from_rows(&h, &l);
    let mut halves = dense.clone();
    assert_eq!(halves.use_halves(), Ok(s), "B {B}: the sign of the mirror");
    assert!(halves.uses_halves());
    let mut vec8 = || {
        V8::from_array(std::array::from_fn(|_| {
            r.sym() * 2f64.powi((r.next_u64() % 41) as i32 - 20)
        }))
    };
    let mut f = Fl(std::array::from_fn(|_| Fun::<4> {
        v: vec8(),
        d: std::array::from_fn(|_| vec8()),
    }));
    let mut lanes = f.0.map(|x| x.v.to_array());
    let mut tan = f.0.map(|x| x.d[0].to_array());
    for jl in 0..8 {
        let k = m - 1 - jl;
        lanes[0][jl] = -lanes[k / 8][k % 8] * (1.0 + 2f64.powi(-30));
        tan[0][jl] = tan[k / 8][k % 8];
    }
    for b in 0..B {
        f.0[b].v = V8::from_array(lanes[b]);
        f.0[b].d[0] = V8::from_array(tan[b]);
    }
    let (y, yd) = (halves.apply(&f), dense.apply(&f));
    let y8 = halves.apply(&Fl(f.0.map(|x| multidouble::dual::F8(x.v))));
    let yu = halves.apply(&Fl(f.0.map(|x| Fu { v: x.v, d: x.d[0] })));
    for b in 0..B {
        assert_eq!(
            y8.0[b].0.to_array().map(f64::to_bits),
            y.0[b].v.to_array().map(f64::to_bits),
            "B {B}: F8"
        );
        assert_eq!(
            yu.0[b].v.to_array().map(f64::to_bits),
            y.0[b].v.to_array().map(f64::to_bits),
            "B {B}: Fu v"
        );
        assert_eq!(
            yu.0[b].d.to_array().map(f64::to_bits),
            y.0[b].d[0].to_array().map(f64::to_bits),
            "B {B}: Fu d"
        );
    }
    let d = |i: usize, j: usize| DD::new(h[i * m + j], l[i * m + j]);
    let (mut worst, mut worst_dense) = (0.0f64, 0.0f64);
    for t in 0..5 {
        let comp = |g: &Fun<4>| if t == 0 { g.v } else { g.d[t - 1] };
        let x: Vec<f64> = (0..m).map(|i| comp(&f.0[i / 8]).to_array()[i % 8]).collect();
        let exact = dense.apply_dd(&Fl::<DV, B>::load(&x, &vec![0.0; m]));
        for i in 0..m {
            let k = i.min(m - 1 - i);
            let si: f64 = (0..m / 2)
                .map(|j| (d(k, j).hi.abs() + d(k, m - 1 - j).hi.abs()) * (x[j].abs() + x[m - 1 - j].abs()))
                .sum();
            let sd: f64 = (0..m).map(|j| (d(i, j).hi * x[j]).abs()).sum();
            let err = |g: &Fl<Fun<4>, B>| {
                (DD::from_f64(comp(&g.0[i / 8]).to_array()[i % 8]) - exact.get(i))
                    .hi
                    .abs()
            };
            let (e, ed) = (err(&y), err(&yd));
            // f64::max would drop a NaN
            assert!(e.is_finite() && ed.is_finite(), "B {B}: row {i}'s product not finite");
            worst = worst.max(e / ((4 * B + 4) as f64 * 2f64.powi(-53) * si * (1.0 + 1e-12)));
            worst_dense = worst_dense.max(ed / ((8 * B + 2) as f64 * 2f64.powi(-53) * sd * (1.0 + 1e-12)));
        }
    }
    (worst, worst_dense)
}

/// the largest `halves_err` over both signs, random and Toeplitz matrices and B = 1, 2, 3, 5, 6 and 40 (the halves by
/// SME's outer products where the CPU has them)
fn halves_err_all() -> (f64, f64) {
    let mut w = (0.0f64, 0.0f64);
    for (k, &s) in [-1.0, 1.0].iter().enumerate() {
        for toeplitz in [false, true] {
            let seed = 7000 + 10 * k as u64 + u64::from(toeplitz);
            for e in [
                halves_err::<1>(seed, s, toeplitz),
                halves_err::<2>(seed, s, toeplitz),
                halves_err::<3>(seed, s, toeplitz),
                halves_err::<5>(seed, s, toeplitz),
                halves_err::<6>(seed, s, toeplitz),
                halves_err::<40>(seed, s, toeplitz),
            ] {
                w = (w.0.max(e.0), w.1.max(e.1));
            }
        }
    }
    w
}

/// The f64 lanes' products by D's halves (`DMat::use_halves`) are within their bound of D f, on centrosymmetric and
/// skew-centrosymmetric matrices, Toeplitz or not, at even and odd B.
#[test]
fn halves_products_within_their_bound() {
    let (h, d) = halves_err_all();
    println!("largest error / bound: halves {h:.3e}, dense {d:.3e}");
    assert!(h <= 1.0, "an error of the halves' product above its bound");
}

/// Control (feature `mutate`): with each lane vector's mirror taken with its lanes not reversed
/// (`dual::mutate::DMAT_HALVES`) the same check must fail.
#[cfg(feature = "mutate")]
#[test]
fn halves_products_control_mirror_not_reversed() {
    use multidouble::dual::mutate;
    mutate::set(mutate::DMAT_HALVES);
    let (h, _) = halves_err_all();
    mutate::set(0);
    println!("control: largest error / bound {h:.3e}");
    assert!(h > 1.0, "control: a wrong mirror not seen");
}

/// `DMat::use_halves` refuses a matrix mirrored to a defect of 2^-70 of its largest entry, and keeps the dense
/// products, bit for bit; it takes one mirrored to 2^-90.
#[test]
fn halves_refuse_an_unmirrored_matrix() {
    let mut r = Rng(7100);
    let (h, l) = mirrored(&mut r, M, -1.0, false);
    let big = h.iter().fold(0.0f64, |a, x| a.max(x.abs()));
    for (bump, takes) in [(2f64.powi(-70), false), (2f64.powi(-90), true)] {
        let mut lb = l.clone();
        lb[M * M - 1] += bump * big;
        let dense = DMat::<Native, B>::from_rows(&h, &lb);
        let mut d = dense.clone();
        let got = d.use_halves();
        assert_eq!(got.is_ok(), takes, "bump {bump:e}: {got:?}");
        assert_eq!(d.uses_halves(), takes);
        if let Err(def) = got {
            assert!(def > 2f64.powi(-80) && def < 2f64.powi(-69), "defect {def:e}");
            let f = Fl(std::array::from_fn(|_| Fun::<4> {
                v: V8::from_array(std::array::from_fn(|_| r.sym())),
                d: std::array::from_fn(|_| V8::from_array(std::array::from_fn(|_| r.sym()))),
            }));
            let (a, b) = (dense.apply(&f), d.apply(&f));
            for k in 0..B {
                assert_eq!(
                    a.0[k].v.to_array().map(f64::to_bits),
                    b.0[k].v.to_array().map(f64::to_bits)
                );
            }
        }
    }
}

/// `DMat::use_halves` refuses a mirrored matrix with one infinite or NaN entry, which its defect's maxima would not
/// see, as an infinite defect; it takes the same matrix without that entry.
#[test]
fn halves_refuse_a_non_finite_entry() {
    let mut r = Rng(7200);
    let (h, l) = mirrored(&mut r, M, -1.0, false);
    assert_eq!(
        DMat::<Native, B>::from_rows(&h, &l).use_halves(),
        Ok(-1.0),
        "control: the matrix is mirrored"
    );
    for bad in [f64::INFINITY, f64::NAN] {
        let mut hb = h.clone();
        hb[M + 2] = bad;
        let mut d = DMat::<Native, B>::from_rows(&hb, &l);
        assert_eq!(d.use_halves(), Err(f64::INFINITY), "entry {bad}");
        assert!(!d.uses_halves());
    }
}

/// `DMat::use_halves` takes a mirrored matrix scaled by a power of two to a largest entry at most f64::MAX / 2, and
/// refuses it scaled once more, past that, as an infinite defect.
#[test]
fn halves_refuse_an_entry_above_half_of_f64_max() {
    let mut r = Rng(7300);
    let (h, l) = mirrored(&mut r, M, -1.0, false);
    let big = h.iter().fold(0.0f64, |a, x| a.max(x.abs()));
    let c = 2f64.powi((f64::MAX / 2.0 / big).log2().floor() as i32);
    assert!(big * c <= f64::MAX / 2.0 && 2.0 * big * c > f64::MAX / 2.0);
    for (c, takes) in [(c, true), (2.0 * c, false)] {
        let (hc, lc): (Vec<f64>, Vec<f64>) = h.iter().zip(&l).map(|(x, y)| (x * c, y * c)).unzip();
        let mut d = DMat::<Native, B>::from_rows(&hc, &lc);
        let got = d.use_halves();
        assert_eq!(got, if takes { Ok(-1.0) } else { Err(f64::INFINITY) }, "scale {c:e}");
        assert_eq!(d.uses_halves(), takes);
    }
}

/// `DMat::use_halves` refuses c I with c = 2^-1074, whose half-sums c would halve to zero, as an infinite defect, and
/// takes c = 2^-1021, whose halves are exact.
#[test]
fn halves_refuse_a_half_sum_below_twice_f64_min_positive() {
    for (c, takes) in [(2f64.powi(-1021), true), (f64::from_bits(1), false)] {
        let h: Vec<f64> = (0..M * M).map(|k| if k % (M + 1) == 0 { c } else { 0.0 }).collect();
        let mut d = DMat::<Native, B>::from_rows(&h, &vec![0.0; M * M]);
        let got = d.use_halves();
        assert_eq!(got, if takes { Ok(1.0) } else { Err(f64::INFINITY) }, "c {c:e}");
        assert_eq!(d.uses_halves(), takes);
    }
}

#[test]
fn horner_at_matches_the_full_jet() {
    use multidouble::field::horner_at;
    use multidouble::native::OJet;

    fn check<T: Lane<S = Native>>() {
        let mut r = Rng(73);
        let s: Vec<_> = (0..9)
            .map(|_| {
                let mut f = Fl::<T, B>::zero();
                for j in 0..T::NJ {
                    let (v, _) = field(&mut r, 1.0);
                    f.set_coef(j, &v);
                }
                f
            })
            .collect();
        let h = DD::new(0.3, 1e-18);
        for terms in [&s[..0], &s[..1], &s[..]] {
            let full = horner(terms, h);
            for j in 0..T::NJ {
                let mut out = s[1];
                horner_at(&mut out, terms, h, j);
                for k in 0..T::NJ {
                    let want = if k == j { &full } else { &s[1] };
                    for i in 0..M {
                        let bits = |v: &Fl<T, B>| v.coef_od(k).get(i).x.map(f64::to_bits);
                        assert_eq!(bits(&out), bits(want));
                    }
                }
            }
        }
    }
    check::<Jet<3>>();
    check::<QJet<3>>();
    check::<OJet<3>>();
}

#[test]
fn horner_at_across_large_double_double_fields() {
    let mut r = Rng(19);
    let terms: Vec<_> = (0..17)
        .map(|_| {
            let mut f = Fl::<Jet<3>, 8>::zero();
            for lane in &mut f.0 {
                let mut v = [0.0; 8];
                v.fill_with(|| r.sym());
                lane.set_coef(1, Fl::<DV, 1>::load(&v, &[0.0; 8]).0[0]);
            }
            f
        })
        .collect();
    let h = DD::new(0.7, 1e-20);
    let expected = horner(&terms, h).coef(1);
    let mut out = Fl::zero();
    multidouble::field::horner_at(&mut out, &terms, h, 1);
    let got = out.coef(1);
    for i in 0..64 {
        assert_eq!(got.get(i).hi.to_bits(), expected.get(i).hi.to_bits());
        assert_eq!(got.get(i).lo.to_bits(), expected.get(i).lo.to_bits());
    }
}

/// Fill each order once, then read both directions of its history through the ordinary sums.
/// A swapped pair of vectors must change the results.
#[test]
fn lane_series_matches_field_products() {
    use multidouble::field::{cs_sq, LaneSeries};
    const N: usize = 13;
    let mut rng = Rng(813);
    let mut series = || {
        (0..N)
            .map(|_| {
                let mut f = Fl::<Fun<4>, B>::from_vt(&field(&mut rng, 1.0).0, &Fl::zero());
                for i in 0..4 {
                    f.set_tan64(i, &f8_field(&mut rng));
                }
                f
            })
            .collect::<Vec<_>>()
    };
    let (x, y) = (series(), series());
    let mut store = vec![Fl::<Fun<4>, B>::zero(); N];
    let mut other = store.clone();
    let mut a = LaneSeries::scratch(&mut store);
    let mut b = LaneSeries::scratch(&mut other);
    for k in 0..N {
        for i in 0..B {
            a[i][k] = Fl([x[k].0[i]]);
            b[i][k] = Fl([y[k].0[i]]);
        }
        let product = |swap: usize| Fl(std::array::from_fn(|i| cs_range(&a[i], &b[i ^ swap], k, k / 3, k).0[0]));
        let want = lane_bits(&cs_range(&x, &y, k, k / 3, k));
        assert_eq!(lane_bits(&product(0)), want);
        assert_ne!(lane_bits(&product(1)), want);
        let square = Fl(std::array::from_fn(|i| cs_sq(&a[i], k).0[0]));
        assert_eq!(lane_bits(&square), lane_bits(&cs_sq(&x, k)));
    }
    // Reopening the scratch space must preserve the histories, including the last vector.
    let a = LaneSeries::scratch(&mut store);
    for k in 0..N {
        let f = Fl(std::array::from_fn(|i| a[i][k].0[0]));
        assert_eq!(lane_bits(&f), lane_bits(&x[k]));
    }
}

/// Compare every value and tangent with the whole-field recurrence, including an empty series.
/// Dropping a nonzero coefficient must change the answer.
#[test]
fn horner_wide_f64_lanes() {
    const WIDTH: usize = 10;
    let mut rng = Rng(225);
    let s: Vec<Fl<Fun<4>, WIDTH>> = (0..36)
        .map(|_| {
            Fl(std::array::from_fn(|_| {
                let mut v = || V8::from_array(std::array::from_fn(|_| rng.sym()));
                Fun {
                    v: v(),
                    d: std::array::from_fn(|_| v()),
                }
            }))
        })
        .collect();
    let h = DD::new(0.7, 1e-18);
    let bits = |f: Fl<Fun<4>, WIDTH>| {
        f.0.into_iter()
            .flat_map(|v| std::iter::once(v.v).chain(v.d))
            .flat_map(|v| v.to_array().map(f64::to_bits))
            .collect::<Vec<_>>()
    };
    for n in [0, 1, 35, 36] {
        let want = s[..n].iter().rev().fold(Fl::zero(), |a, f| a.muls(h) + *f);
        assert_eq!(bits(horner(&s[..n], h)), bits(want));
        if n > 0 {
            assert_ne!(bits(horner(&s[1..n], h)), bits(want));
        }
    }
}
