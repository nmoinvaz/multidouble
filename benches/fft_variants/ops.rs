//! Operands dumped from a series run (the D 50000 horizon series at ks 27918): the flat file `ops_to_flat.py` writes
//! from the npz. Little endian: the magic `I1120OPS`; i64 version (1), n, np, prec (bits), spread, start_x, start_y, o;
//! i32 s[8], frame_x[8], frame_y[8]; then f64 x[n][np][8] and y[n][np][8] (coefficient, part, lane).
#![allow(dead_code)]

use crate::common::*;
use multidouble::od::OD;

pub const MAGIC: &[u8; 8] = b"I1120OPS";

pub struct Ops {
    pub n: usize,
    pub np: usize,
    pub prec: i64,
    pub spread: i32,
    pub start: [i64; 2],
    pub o: i64,
    pub s: [i32; LN],
    pub frame: [[i32; LN]; 2],
    pub x: [Vec<f64>; 2],
}

fn rd_i64(b: &[u8], at: usize) -> i64 {
    i64::from_le_bytes(b[at..at + 8].try_into().unwrap())
}

fn rd_i32s(b: &[u8], at: usize) -> [i32; LN] {
    std::array::from_fn(|i| i32::from_le_bytes(b[at + 4 * i..at + 4 * i + 4].try_into().unwrap()))
}

impl Ops {
    pub fn parse(b: &[u8]) -> Result<Ops, String> {
        const HEAD: usize = 8 + 8 * 8 + 3 * 4 * LN;
        if b.len() < HEAD || &b[..8] != MAGIC {
            return Err("not an I1120 operand file".into());
        }
        let h: Vec<i64> = (0..8).map(|i| rd_i64(b, 8 + 8 * i)).collect();
        if h[0] != 1 {
            return Err(format!("version {}", h[0]));
        }
        let (n, np) = (h[1] as usize, h[2] as usize);
        let at = 8 + 8 * 8;
        let (s, fx, fy) = (rd_i32s(b, at), rd_i32s(b, at + 4 * LN), rd_i32s(b, at + 8 * LN));
        let m = n * np * LN;
        if b.len() != HEAD + 2 * 8 * m {
            return Err(format!("{} bytes, want {} for n {n} np {np}", b.len(), HEAD + 16 * m));
        }
        let f = |k: usize| -> Vec<f64> {
            (0..m)
                .map(|i| f64::from_le_bytes(b[HEAD + 8 * (k * m + i)..][..8].try_into().unwrap()))
                .collect()
        };
        Ok(Ops {
            n,
            np,
            prec: h[3],
            spread: h[4] as i32,
            start: [h[5], h[6]],
            o: h[7],
            s,
            frame: [fx, fy],
            x: [f(0), f(1)],
        })
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut b = MAGIC.to_vec();
        for v in [
            1,
            self.n as i64,
            self.np as i64,
            self.prec,
            self.spread as i64,
            self.start[0],
            self.start[1],
            self.o,
        ] {
            b.extend(v.to_le_bytes());
        }
        for a in [&self.s, &self.frame[0], &self.frame[1]] {
            b.extend(a.iter().flat_map(|v| v.to_le_bytes()));
        }
        for x in &self.x {
            b.extend(x.iter().flat_map(|v| v.to_le_bytes()));
        }
        b
    }

    /// the first `len` coefficients of operand `which` (0: x, 1: y) as series.rs's `load` scales them: lane l of
    /// coefficient i by 2^k, k = s (start + i) + W0 - 1 - frame, so the block's largest scaled exponent lands at W0 - 1
    /// (a zero lane is not scaled). Panics when a scaled coefficient is not below 2^W0.
    pub fn operand<E: Make>(&self, which: usize, len: usize, prec: Prec) -> Operand<E> {
        assert!(len <= self.n, "{len} coefficients of {}", self.n);
        let w = w0(prec);
        let (mut x, mut ks) = (Vec::with_capacity(len), Vec::with_capacity(len));
        for i in 0..len {
            let at = i * self.np * LN;
            let v: [OD; 8] = std::array::from_fn(|ln| {
                OD::new(std::array::from_fn(|p| {
                    if p < self.np {
                        self.x[which][at + p * LN + ln]
                    } else {
                        0.0
                    }
                }))
            });
            let k: [i32; LN] = std::array::from_fn(|ln| {
                if self.x[which][at + ln] == 0.0 {
                    0
                } else {
                    self.s[ln] * (self.start[which] + i as i64) as i32 + w - 1 - self.frame[which][ln]
                }
            });
            for ln in 0..LN {
                let top = scalbn(self.x[which][at + ln], k[ln]).abs();
                assert!(
                    top < pow2(w - 1),
                    "coefficient {i} lane {ln}: {top:e} is not below 2^{}",
                    w - 1
                );
            }
            x.push(E::make(&v));
            ks.push(k);
        }
        Operand { x, k: [w - 1; LN], ks }
    }
}
