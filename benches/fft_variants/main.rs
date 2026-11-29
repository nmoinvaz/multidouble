//! Exact long convolutions for the relaxed products (nmoinvaz/choptuik-large-d#1120): the float FFT at the digit widths
//! its error allows, NTT with two (or three) 32-bit primes and CRT, and NTT with the 64-bit prime 2^64 - 2^32 + 1, on
//! one thread. Each variant forms the weights of one block pair of 2^(lg-1) + 2^(lg-1) terms (transform length 2^lg)
//! from its digits; the digit stage in front and the recovery of the product's parts behind are the same code for all.
//!
//! ```text
//! cargo bench --bench fft_variants -- --machine NAME [--lens 13,14,15,16,17] [--precs dd,qd,od] \
//!     [--variants float16,..,float11,ntt32x2,ntt32x3,ntt64] [--reps 7] [--kind random|full|worst] [--check 4] \
//!     [--spread 32] [--ops FILE]
//! ```
//! Build with RUSTFLAGS="-C target-cpu=native" (AVX-512), "-C target-feature=+avx2,+fma" or the default (NEON on
//! aarch64). Prints one CSV row per run (header first).
#![allow(clippy::needless_range_loop, clippy::manual_is_multiple_of)]

mod common;
mod fft;
mod ntt32;
mod ntt64;
mod ops;

use common::*;
use multidouble::native::{DV, OV, QV};
use std::io::Write;

/// the variants of the command line: engine and the digit width (0: the widest the range allows)
struct Spec {
    name: String,
    b: i32,
}

fn engine(spec: &Spec) -> Box<dyn Engine> {
    let n = spec.name.as_str();
    if let Some(b) = n.strip_prefix("float") {
        Box::new(fft::Float::new(b.parse().unwrap()))
    } else if n == "ntt32x2" {
        Box::new(ntt32::Ntt32::new(2))
    } else if n == "ntt32x3" {
        Box::new(ntt32::Ntt32::new(3))
    } else if n == "ntt64" {
        Box::new(ntt64::Ntt64::new())
    } else {
        panic!("variant {n}")
    }
}

fn parse_spec(s: &str) -> Spec {
    match s.split_once('@') {
        Some((n, b)) => Spec {
            name: n.to_string(),
            b: b.parse().unwrap(),
        },
        None => Spec {
            name: s.to_string(),
            b: s.strip_prefix("float").map_or(0, |b| b.parse().unwrap()),
        },
    }
}

/// The widest digit width the float FFT keeps exact at transform length 2^lg (libm twiddles), from
/// choptuik-large-d notes/RELAXED_RANGE.md section 7.3: proved (B < 3/4, all data), measured worst case under 1/8 and
/// under 1/4 (full-magnitude digits, aligned signs). Index lg - 12.
const PROVED: [i32; 6] = [14, 13, 13, 12, 11, 11];
const MEAS18: [i32; 6] = [16, 15, 15, 14, 13, 13];
const MEAS14: [i32; 6] = [16, 16, 15, 15, 14, 13];

fn class(lg: usize, b: i32) -> &'static str {
    let i = lg.clamp(12, 17) - 12;
    if b <= PROVED[i] {
        "proved"
    } else if b <= MEAS18[i] {
        "meas18"
    } else if b <= MEAS14[i] {
        "meas14"
    } else {
        "outside"
    }
}

/// the one-minute load average from `uptime`
fn load1() -> String {
    let o = std::process::Command::new("uptime").output().ok();
    let s = o
        .map(|o| String::from_utf8_lossy(&o.stdout).to_string())
        .unwrap_or_default();
    let tail = s.split("load average").nth(1).unwrap_or("");
    let tail = tail.trim_start_matches(|c: char| !c.is_ascii_digit());
    tail.split([' ', ',']).next().unwrap_or("").to_string()
}

struct Row {
    cpu_ns: Vec<f64>,
    wall_ns: Vec<f64>,
    st: [Vec<f64>; 6],
    frac: f64,
    mism: usize,
    checked: usize,
    carry_ok: bool,
    sum: u64,
}

#[allow(clippy::too_many_arguments)]
fn run<E: Make>(
    eng: &mut dyn Engine,
    a: &Operand<E>,
    bb: &Operand<E>,
    pl: &Plan,
    prec: Prec,
    reps: usize,
    check: usize,
    kind: Kind,
) -> Row {
    let (mut da, mut db) = (Vec::new(), Vec::new());
    let (mut out, mut parts) = (Vec::new(), Vec::new());
    let mut row = Row {
        cpu_ns: vec![],
        wall_ns: vec![],
        st: Default::default(),
        frac: 0.0,
        mism: 0,
        checked: 0,
        carry_ok: true,
        sum: 0,
    };
    let terms = pl.lc as f64;
    for rep in 0..=reps {
        let (c0, w0) = (cpu(), wall());
        if kind == Kind::Worst {
            let d = multidouble::native::V8::splat((1i64 << (pl.b - 1)) as f64);
            da.clear();
            da.resize(pl.la * pl.t, d);
            db.clear();
            db.resize(pl.lb * pl.t, d);
        } else {
            digits_of(a, pl.t, pl.b, pl.la, &mut da);
            digits_of(bb, pl.t, pl.b, pl.lb, &mut db);
        }
        let c1 = cpu();
        let mut st = Stages::default();
        let fr = eng.conv(pl, &da, &db, &mut out, &mut st);
        let c2 = cpu();
        let (sum, ok) = recover(&out, pl, prec.np(), &mut parts);
        let (c3, w3) = (cpu(), wall());
        std::hint::black_box(&parts);
        if rep == 0 {
            continue; // the first run touches the buffers
        }
        let ns = |s: f64| s * 1e9 / terms;
        row.cpu_ns.push(ns(c3 - c0));
        row.wall_ns.push(ns(w3 - w0));
        for (v, x) in row
            .st
            .iter_mut()
            .zip([c1 - c0, st.fwd, st.pw, st.inv, st.post, c3 - c2])
        {
            v.push(ns(x));
        }
        row.frac = row.frac.max(fr);
        row.carry_ok &= ok;
        row.sum = sum;
    }
    if check > 0 {
        let ks = sample_ks(pl.lc, check);
        row.checked = ks.len();
        row.mism = mismatches(&out, &da, &db, pl, &ks);
    }
    row
}

fn header() -> &'static str {
    "machine,prec,variant,b,lg,t,q0,nq,reps,ns_cpu,cv_cpu,ns_wall,cv_wall,ns_digits,ns_fwd,ns_pointwise,ns_inv,ns_post,ns_recover,\
     max_frac,class,checked_terms,mismatches,carry_ok,load1"
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let get = |k: &str, d: &str| -> String {
        args.iter()
            .position(|a| a == k)
            .map(|i| args[i + 1].clone())
            .unwrap_or_else(|| d.to_string())
    };
    let machine = get("--machine", "unknown");
    let lens: Vec<usize> = get("--lens", "13,14,15,16,17")
        .split(',')
        .map(|s| s.parse().unwrap())
        .collect();
    let precs: Vec<Prec> = get("--precs", "dd,qd,od")
        .split(',')
        .map(|s| Prec::parse(s).unwrap())
        .collect();
    let specs: Vec<Spec> = get(
        "--variants",
        "float16,float15,float14,float13,float12,float11,ntt32x2,ntt64",
    )
    .split(',')
    .map(parse_spec)
    .collect();
    let reps: usize = get("--reps", "7").parse().unwrap();
    let check: usize = get("--check", "4").parse().unwrap();
    let kind = match get("--kind", "random").as_str() {
        "random" => Kind::Random,
        "full" => Kind::Full,
        "worst" => Kind::Worst,
        k => panic!("--kind {k}"),
    };
    let full = get("--weights", "truncated") == "all";
    // real operands (ops_to_flat.py's file): the blocks' spread is the file's unless given
    let ops = match get("--ops", "").as_str() {
        "" => None,
        path => Some(ops::Ops::parse(&std::fs::read(path).expect("--ops file")).expect("--ops file")),
    };
    if let Some(o) = &ops {
        set_spread(o.spread);
        eprintln!(
            "ops: n {} np {} prec {} spread {} start {:?} o {} s {:?}",
            o.n, o.np, o.prec, o.spread, o.start, o.o, o.s
        );
    }
    if let Ok(h) = get("--spread", "").parse() {
        set_spread(h);
    }
    // the load to record where `uptime` is not available
    let load = get("--load", "");

    if let Ok(m) = std::env::var("MICRO") {
        ntt32::micro(m.parse().unwrap());
        return;
    }
    println!("{}", header());
    for &prec in &precs {
        for &lg in &lens {
            match prec {
                Prec::Dd => sweep::<DV>(&machine, prec, lg, &specs, reps, check, kind, full, &load, ops.as_ref()),
                Prec::Qd => sweep::<QV>(&machine, prec, lg, &specs, reps, check, kind, full, &load, ops.as_ref()),
                Prec::Od => sweep::<OV>(&machine, prec, lg, &specs, reps, check, kind, full, &load, ops.as_ref()),
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn sweep<E: Make>(
    machine: &str,
    prec: Prec,
    lg: usize,
    specs: &[Spec],
    reps: usize,
    check: usize,
    kind: Kind,
    full: bool,
    load_arg: &str,
    ops: Option<&ops::Ops>,
) {
    let half = 1usize << (lg - 1);
    // real operands: the first 2^(lg-1) coefficients of each block, or the whole blocks where their product's
    // transform is 2^lg long (the blocks of a square are shorter than a power of two)
    let (la, lb) = match ops {
        Some(o) if half <= o.n => (half, half),
        Some(o) if (2 * o.n - 1).next_power_of_two() == 1 << lg => (o.n, o.n),
        Some(o) => {
            eprintln!("{} lg {lg}: the operands hold {} coefficients", prec.name(), o.n);
            return;
        }
        None => (half, half),
    };
    let (a, b) = match ops {
        Some(o) => (o.operand::<E>(0, la, prec), o.operand::<E>(1, lb, prec)),
        None => (
            operand::<E>(la, prec, kind, 0x1120_0001),
            operand::<E>(lb, prec, kind, 0x1120_0002),
        ),
    };
    for spec in specs {
        let mut eng = engine(spec);
        // the digit width: given, or the widest the engine's range allows
        let pl = if spec.b > 0 {
            plan(prec, spec.b, la, lb, eng.even(), full)
        } else {
            let Some(p) = (8..=40)
                .rev()
                .map(|b| plan(prec, b, la, lb, eng.even(), full))
                .find(|p| eng.feasible(p))
            else {
                eprintln!("{} {} lg {}: no feasible width", prec.name(), spec.name, lg);
                continue;
            };
            p
        };
        let is_float = spec.name.starts_with("float");
        if !eng.feasible(&pl) {
            eprintln!("{} {} b {} lg {}: out of range", prec.name(), spec.name, pl.b, lg);
            continue;
        }
        let l0 = match load1() {
            l if l.is_empty() => load_arg.to_string(),
            l => l,
        };
        let r = run::<E>(eng.as_mut(), &a, &b, &pl, prec, reps, check, kind);
        let (mc, cc) = med_cv(&r.cpu_ns);
        let (mw, cw) = med_cv(&r.wall_ns);
        let sm: Vec<f64> = r.st.iter().map(|v| med_cv(v).0).collect();
        let cls = if is_float { class(lg, pl.b) } else { "exact" };
        let name = if is_float { spec.name.clone() } else { eng.name() };
        println!(
            "{machine},{},{name},{},{lg},{},{},{},{reps},{mc:.1},{cc:.4},{mw:.1},{cw:.4},{:.1},{:.1},{:.1},{:.1},{:.1},{:.1},{:.4},{cls},{},{},{},{l0}",
            prec.name(),
            pl.b,
            pl.t,
            pl.q0,
            pl.nq,
            sm[0],
            sm[1],
            sm[2],
            sm[3],
            sm[4],
            sm[5],
            r.frac,
            r.checked,
            r.mism,
            r.carry_ok as u8,
        );
        std::io::stdout().flush().ok();
    }
}
