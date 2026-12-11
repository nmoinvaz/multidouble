//! The residue products of Ozaki scheme II ([`crate::ozaki`]) as outer products on the Scalable Matrix Extension
//! (SME) with its double-precision outer products (F64F64), on Apple M4 and later and other Armv9-A cores with a
//! 512-bit streaming vector length.
//!
//! For each modulus k, an 8-row block of the first factor and 8 columns of the second give the 8 x 8 sums
//! sum_h a_k[h] b_k[h]^T, each FMOPA one rank-one update of a ZA tile (eight tiles of 8 x 8 doubles, eight moduli at
//! once, then the last Q mod 8: 2 of quad-double's 18, 4 of octo-double's 36). The residues are integers of at most
//! 2^24 in magnitude and K <= 32, so every partial sum is an integer below 2^53 and exact: the sums are those of the
//! fused multiply-adds of the other backends, bit for bit, whatever the order or the fusion.
//!
//! In the LUs the gain is smaller than the kernel's (8 rows, 8 columns and 18 moduli in 0.43 us against 2.6 us on
//! NEON, on Apple M5): the SME unit's stores reach the core's loads about 0.4 us later. So the LUs call it only from
//! order 256 up (`linalg::SME_MIN_N`).
//!
//! Rust has no SME intrinsics, so the kernel is one `asm!` block: streaming mode and ZA are switched on and off
//! inside it, and no call or NEON instruction runs between. Entering streaming mode zeroes the vector and predicate
//! registers, so all are clobbered, the callee-saved d8-d15 included. The kernel zeroes ZA without a lazy save, so a
//! caller's dormant ZA (TPIDR2_EL0 set) leaves the sums to NEON. The features are read from the OS (sysctl on
//! macOS, the auxiliary vector on Linux), as `is_aarch64_feature_detected!("sme")` is not stable, and the streaming
//! vector length from RDSVL.

/// the length of a factor's residues for Q moduli in the layout of `crate::ozaki::Fmt::residues_l`: [k][h][8]
pub(crate) const fn len<const Q: usize>(kk: usize) -> usize {
    Q * kk * 8
}

/// Whether this thread runs the kernel: SME with F64F64 (detected once), a 512-bit streaming vector length (Linux sets
/// it per thread with PR_SME_SET_VL) and ZA not left dormant by a caller for a lazy save (AAPCS64), the last two read
/// on every call.
pub(crate) fn available() -> bool {
    imp::available()
}

/// out[(k * 8 + t) * 8 + r] = sum_(h < kk) a[(k * kk + h) * 8 + r] b[(k * kk + h) * 8 + t] for the Q moduli k, a's 8
/// rows r against b's 8 columns t: the sums of `crate::ozaki::Fmt::products` for one 8-row block and 8 columns. Every
/// value of a and b must be an integer with sums exact as described above. Panics unless `available()`.
pub(crate) fn sums<const Q: usize>(kk: usize, a: &[f64], b: &[f64], out: &mut [f64]) {
    const { assert!(Q >= 8 && (Q % 8 == 2 || Q % 8 == 4)) };
    assert!((1..=crate::ozaki::KMAX).contains(&kk) && a.len() >= len::<Q>(kk) && b.len() >= len::<Q>(kk));
    assert!(out.len() >= Q * 64);
    imp::sums(kk, a, b, &mut out[..Q * 64], Q / 8, Q % 8);
}

/// out[(b * 8 + t) * 8 + r] = the sum over the columns j of d[j * 8 nb + 8 b + r] ft[j * 8 + t], for the nb >= 8
/// blocks b of 8 rows and the k <= 8 vectors t (columns t >= k of out are zero): a matrix of order 8 nb stored by
/// columns times k vectors stored by rows (`field::DMat`'s products on the f64 lanes). Each sum is fused
/// multiply-adds of the columns in order from 0, as the NEON loops form them, so it has their bits. Panics unless
/// `available()`.
pub(crate) fn dmat(nb: usize, d: &[f64], ft: &[f64], out: &mut [f64], k: usize) {
    let m = 8 * nb;
    assert!(nb >= 8 && (1..=8).contains(&k) && d.len() >= m * m && ft.len() >= m * 8 && out.len() >= nb * 64);
    imp::dmat(m, d, ft, out, k, nb / 8);
    if !nb.is_multiple_of(8) {
        // the last 8 blocks once more, the first of them recomputed with the same bits
        let b0 = nb - 8;
        imp::dmat(m, &d[8 * b0..], ft, &mut out[64 * b0..], k, 1);
    }
}

#[cfg(not(target_arch = "aarch64"))]
mod imp {
    pub fn available() -> bool {
        false
    }
    pub fn sums(_: usize, _: &[f64], _: &[f64], _: &mut [f64], _: usize, _: usize) {
        unreachable!("SME outer products on a target without them")
    }
    pub fn dmat(_: usize, _: &[f64], _: &[f64], _: &mut [f64], _: usize, _: usize) {
        unreachable!("SME outer products on a target without them")
    }
}

#[cfg(target_arch = "aarch64")]
mod imp {
    use std::arch::asm;
    use std::sync::atomic::{AtomicU8, Ordering};

    /// 0 until the first call, then 1 without SME F64F64 and 2 with it
    static STATE: AtomicU8 = AtomicU8::new(0);

    pub fn available() -> bool {
        let feat = match STATE.load(Ordering::Relaxed) {
            0 => {
                let on = f64f64();
                STATE.store(1 + on as u8, Ordering::Relaxed);
                on
            }
            s => s == 2,
        };
        feat && svl_bytes() == 64 && tpidr2() == 0
    }

    /// TPIDR2_EL0: under AAPCS64 nonzero exactly while this thread's ZA holds a caller's state, dormant for a lazy save
    /// that the kernel's `zero {za}` and `smstop` would discard
    fn tpidr2() -> u64 {
        let v: u64;
        // SAFETY: called only once f64f64() has found SME, which gives EL0 access to TPIDR2_EL0
        unsafe {
            asm!(
                ".arch_extension sme",
                "mrs {v}, tpidr2_el0",
                v = out(reg) v,
                options(nomem, nostack, preserves_flags)
            )
        };
        v
    }

    #[cfg(target_os = "macos")]
    fn f64f64() -> bool {
        extern "C" {
            fn sysctlbyname(
                name: *const std::ffi::c_char,
                oldp: *mut std::ffi::c_void,
                oldlenp: *mut usize,
                newp: *mut std::ffi::c_void,
                newlen: usize,
            ) -> i32;
        }
        let (mut v, mut n) = (0i32, std::mem::size_of::<i32>());
        // SAFETY: a NUL-terminated name and an i32 out-value with its length
        let r = unsafe {
            sysctlbyname(
                c"hw.optional.arm.FEAT_SME_F64F64".as_ptr(),
                (&mut v as *mut i32).cast(),
                &mut n,
                std::ptr::null_mut(),
                0,
            )
        };
        r == 0 && v == 1
    }

    #[cfg(any(target_os = "linux", target_os = "android"))]
    fn f64f64() -> bool {
        extern "C" {
            fn getauxval(t: std::ffi::c_ulong) -> std::ffi::c_ulong;
        }
        // AT_HWCAP2; HWCAP2_SME and HWCAP2_SME_F64F64 (arch/arm64/include/uapi/asm/hwcap.h)
        const AT_HWCAP2: std::ffi::c_ulong = 26;
        const WANT: u64 = 1 << 23 | 1 << 25;
        // SAFETY: getauxval reads the process's auxiliary vector and returns 0 for an absent entry
        let caps = unsafe { getauxval(AT_HWCAP2) } as u64;
        caps & WANT == WANT
    }

    #[cfg(not(any(target_os = "macos", target_os = "linux", target_os = "android")))]
    fn f64f64() -> bool {
        false
    }

    /// the streaming vector length in bytes (RDSVL runs outside streaming mode where SME is implemented)
    fn svl_bytes() -> u64 {
        let n: u64;
        // SAFETY: called only once f64f64() has found SME
        unsafe {
            asm!(
                ".arch_extension sme",
                "rdsvl {n}, #1",
                n = out(reg) n,
                options(nomem, nostack, preserves_flags)
            )
        };
        n
    }

    /// one pass over the moduli of a group (a and b at its first, the offsets of the others in o1..o7), the
    /// accumulation of tile s from the loads of modulus s
    macro_rules! pass8 {
        () => {
            concat!(
                "ld1d {{z0.d}}, p0/z, [{a}]\n",
                "ld1d {{z8.d}}, p0/z, [{b}]\n",
                "ld1d {{z1.d}}, p0/z, [{a}, {o1}, lsl #3]\n",
                "ld1d {{z9.d}}, p0/z, [{b}, {o1}, lsl #3]\n",
                "ld1d {{z2.d}}, p0/z, [{a}, {o2}, lsl #3]\n",
                "ld1d {{z10.d}}, p0/z, [{b}, {o2}, lsl #3]\n",
                "ld1d {{z3.d}}, p0/z, [{a}, {o3}, lsl #3]\n",
                "ld1d {{z11.d}}, p0/z, [{b}, {o3}, lsl #3]\n",
                "ld1d {{z4.d}}, p0/z, [{a}, {o4}, lsl #3]\n",
                "ld1d {{z12.d}}, p0/z, [{b}, {o4}, lsl #3]\n",
                "ld1d {{z5.d}}, p0/z, [{a}, {o5}, lsl #3]\n",
                "ld1d {{z13.d}}, p0/z, [{b}, {o5}, lsl #3]\n",
                "ld1d {{z6.d}}, p0/z, [{a}, {o6}, lsl #3]\n",
                "ld1d {{z14.d}}, p0/z, [{b}, {o6}, lsl #3]\n",
                "ld1d {{z7.d}}, p0/z, [{a}, {o7}, lsl #3]\n",
                "ld1d {{z15.d}}, p0/z, [{b}, {o7}, lsl #3]\n",
                "fmopa za0.d, p0/m, p0/m, z0.d, z8.d\n",
                "fmopa za1.d, p0/m, p0/m, z1.d, z9.d\n",
                "fmopa za2.d, p0/m, p0/m, z2.d, z10.d\n",
                "fmopa za3.d, p0/m, p0/m, z3.d, z11.d\n",
                "fmopa za4.d, p0/m, p0/m, z4.d, z12.d\n",
                "fmopa za5.d, p0/m, p0/m, z5.d, z13.d\n",
                "fmopa za6.d, p0/m, p0/m, z6.d, z14.d\n",
                "fmopa za7.d, p0/m, p0/m, z7.d, z15.d\n",
            )
        };
    }

    /// column t of tile s (its vertical slice, the 8 rows) to out at (s * 8 + t) * 8, for t = w12; {t} scratch
    macro_rules! store8 {
        () => {
            concat!(
                "st1d {{za0v.d[w12, 0]}}, p0, [{out}]\n",
                "add {t}, {out}, #512\n",
                "st1d {{za1v.d[w12, 0]}}, p0, [{t}]\n",
                "add {t}, {t}, #512\n",
                "st1d {{za2v.d[w12, 0]}}, p0, [{t}]\n",
                "add {t}, {t}, #512\n",
                "st1d {{za3v.d[w12, 0]}}, p0, [{t}]\n",
                "add {t}, {t}, #512\n",
                "st1d {{za4v.d[w12, 0]}}, p0, [{t}]\n",
                "add {t}, {t}, #512\n",
                "st1d {{za5v.d[w12, 0]}}, p0, [{t}]\n",
                "add {t}, {t}, #512\n",
                "st1d {{za6v.d[w12, 0]}}, p0, [{t}]\n",
                "add {t}, {t}, #512\n",
                "st1d {{za7v.d[w12, 0]}}, p0, [{t}]\n",
            )
        };
    }

    /// the sums of `super::sums`: groups passes of eight moduli, then the last tail (2 or 4)
    pub fn sums(kk: usize, a: &[f64], b: &[f64], out: &mut [f64], groups: usize, tail: usize) {
        assert!(available(), "SME outer products on a CPU without them");
        let q = 8 * groups + tail;
        assert!(groups >= 1 && (tail == 2 || tail == 4) && a.len() >= q * kk * 8 && b.len() >= q * kk * 8);
        assert!(out.len() >= q * 64);
        // the offset of modulus s of a group from its first, in f64
        let o = |s: usize| s * kk * 8;
        // SAFETY: SME with F64F64 and a 512-bit vector length (`available`); every load lies in a[..q kk 8] and
        // b[..q kk 8] (moduli k < q, rows h < kk, 8 values each) and every store in out[..q 64]; streaming mode and ZA
        // are entered and left within the block, whose vector, predicate and flag registers are clobbered.
        unsafe {
            asm!(
                ".arch_extension sme",
                ".arch_extension sme-f64f64",
                "smstart",
                "ptrue p0.d",
                // passes of eight moduli
                "2:",
                "zero {{za}}",
                "mov {h}, {kk}",
                "3:",
                pass8!(),
                "add {a}, {a}, #64",
                "add {b}, {b}, #64",
                "subs {h}, {h}, #1",
                "b.ne 3b",
                "mov w12, #0",
                "4:",
                store8!(),
                "add {out}, {out}, #64",
                "add w12, w12, #1",
                "cmp w12, #8",
                "b.ne 4b",
                // a and b to the next group (they moved by one modulus), out by the seven tiles it did not move
                "add {a}, {a}, {o7}, lsl #3",
                "add {b}, {b}, {o7}, lsl #3",
                "add {out}, {out}, #3584",
                "subs {g}, {g}, #1",
                "b.ne 2b",
                // the last moduli, 2 or 4
                "zero {{za}}",
                "mov {h}, {kk}",
                "cmp {tail}, #4",
                "b.eq 7f",
                "5:",
                "ld1d {{z0.d}}, p0/z, [{a}]",
                "ld1d {{z8.d}}, p0/z, [{b}]",
                "ld1d {{z1.d}}, p0/z, [{a}, {o1}, lsl #3]",
                "ld1d {{z9.d}}, p0/z, [{b}, {o1}, lsl #3]",
                "fmopa za0.d, p0/m, p0/m, z0.d, z8.d",
                "fmopa za1.d, p0/m, p0/m, z1.d, z9.d",
                "add {a}, {a}, #64",
                "add {b}, {b}, #64",
                "subs {h}, {h}, #1",
                "b.ne 5b",
                "mov w12, #0",
                "6:",
                "st1d {{za0v.d[w12, 0]}}, p0, [{out}]",
                "add {t}, {out}, #512",
                "st1d {{za1v.d[w12, 0]}}, p0, [{t}]",
                "add {out}, {out}, #64",
                "add w12, w12, #1",
                "cmp w12, #8",
                "b.ne 6b",
                "b 10f",
                "7:",
                "ld1d {{z0.d}}, p0/z, [{a}]",
                "ld1d {{z8.d}}, p0/z, [{b}]",
                "ld1d {{z1.d}}, p0/z, [{a}, {o1}, lsl #3]",
                "ld1d {{z9.d}}, p0/z, [{b}, {o1}, lsl #3]",
                "ld1d {{z2.d}}, p0/z, [{a}, {o2}, lsl #3]",
                "ld1d {{z10.d}}, p0/z, [{b}, {o2}, lsl #3]",
                "ld1d {{z3.d}}, p0/z, [{a}, {o3}, lsl #3]",
                "ld1d {{z11.d}}, p0/z, [{b}, {o3}, lsl #3]",
                "fmopa za0.d, p0/m, p0/m, z0.d, z8.d",
                "fmopa za1.d, p0/m, p0/m, z1.d, z9.d",
                "fmopa za2.d, p0/m, p0/m, z2.d, z10.d",
                "fmopa za3.d, p0/m, p0/m, z3.d, z11.d",
                "add {a}, {a}, #64",
                "add {b}, {b}, #64",
                "subs {h}, {h}, #1",
                "b.ne 7b",
                "mov w12, #0",
                "8:",
                "st1d {{za0v.d[w12, 0]}}, p0, [{out}]",
                "add {t}, {out}, #512",
                "st1d {{za1v.d[w12, 0]}}, p0, [{t}]",
                "add {t}, {t}, #512",
                "st1d {{za2v.d[w12, 0]}}, p0, [{t}]",
                "add {t}, {t}, #512",
                "st1d {{za3v.d[w12, 0]}}, p0, [{t}]",
                "add {out}, {out}, #64",
                "add w12, w12, #1",
                "cmp w12, #8",
                "b.ne 8b",
                "10:",
                "smstop",
                kk = in(reg) kk,
                a = inout(reg) a.as_ptr() => _,
                b = inout(reg) b.as_ptr() => _,
                out = inout(reg) out.as_mut_ptr() => _,
                o1 = in(reg) o(1),
                o2 = in(reg) o(2),
                o3 = in(reg) o(3),
                o4 = in(reg) o(4),
                o5 = in(reg) o(5),
                o6 = in(reg) o(6),
                o7 = in(reg) o(7),
                g = inout(reg) groups => _,
                tail = in(reg) tail,
                h = out(reg) _,
                t = out(reg) _,
                out("w12") _,
                out("p0") _, out("p1") _, out("p2") _, out("p3") _, out("p4") _, out("p5") _, out("p6") _,
                out("p7") _, out("p8") _, out("p9") _, out("p10") _, out("p11") _, out("p12") _, out("p13") _,
                out("p14") _, out("p15") _, out("ffr") _,
                out("v0") _, out("v1") _, out("v2") _, out("v3") _, out("v4") _, out("v5") _, out("v6") _,
                out("v7") _, out("v8") _, out("v9") _, out("v10") _, out("v11") _, out("v12") _, out("v13") _,
                out("v14") _, out("v15") _, out("v16") _, out("v17") _, out("v18") _, out("v19") _, out("v20") _,
                out("v21") _, out("v22") _, out("v23") _, out("v24") _, out("v25") _, out("v26") _, out("v27") _,
                out("v28") _, out("v29") _, out("v30") _, out("v31") _,
                options(nostack),
            );
        }
    }

    /// `super::dmat` for g groups of 8 row blocks from the start of d and out: tile s holds block s of the group, its
    /// column t vector t's sums
    pub fn dmat(m: usize, d: &[f64], ft: &[f64], out: &mut [f64], k: usize, g: usize) {
        assert!(available(), "SME outer products on a CPU without them");
        assert!(g >= 1 && (1..=8).contains(&k) && ft.len() >= m * 8 && out.len() >= g * 512);
        assert!(d.len() >= (m - 1) * m + g * 64);
        // SAFETY: SME with F64F64 and a 512-bit vector length (`available`); the loads of group q and column j lie in
        // d[j m + 64 q ..][..64] (j < m, q < g) and ft[8 j..][..8], every store in out[512 q..][..512]; streaming mode
        // and ZA are entered and left within the block, whose vector, predicate and flag registers are clobbered.
        unsafe {
            asm!(
                ".arch_extension sme",
                ".arch_extension sme-f64f64",
                "smstart",
                "ptrue p0.d",
                // the first k columns of each tile
                "whilelo p1.d, xzr, {k}",
                "2:",
                "zero {{za}}",
                "mov {j}, {m}",
                "mov {pa}, {a}",
                "mov {pf}, {f}",
                "3:",
                "ld1d {{z8.d}}, p1/z, [{pf}]",
                "ld1d {{z0.d}}, p0/z, [{pa}]",
                "ld1d {{z1.d}}, p0/z, [{pa}, #1, mul vl]",
                "ld1d {{z2.d}}, p0/z, [{pa}, #2, mul vl]",
                "ld1d {{z3.d}}, p0/z, [{pa}, #3, mul vl]",
                "ld1d {{z4.d}}, p0/z, [{pa}, #4, mul vl]",
                "ld1d {{z5.d}}, p0/z, [{pa}, #5, mul vl]",
                "ld1d {{z6.d}}, p0/z, [{pa}, #6, mul vl]",
                "ld1d {{z7.d}}, p0/z, [{pa}, #7, mul vl]",
                "fmopa za0.d, p0/m, p1/m, z0.d, z8.d",
                "fmopa za1.d, p0/m, p1/m, z1.d, z8.d",
                "fmopa za2.d, p0/m, p1/m, z2.d, z8.d",
                "fmopa za3.d, p0/m, p1/m, z3.d, z8.d",
                "fmopa za4.d, p0/m, p1/m, z4.d, z8.d",
                "fmopa za5.d, p0/m, p1/m, z5.d, z8.d",
                "fmopa za6.d, p0/m, p1/m, z6.d, z8.d",
                "fmopa za7.d, p0/m, p1/m, z7.d, z8.d",
                "add {pa}, {pa}, {cs}",
                "add {pf}, {pf}, #64",
                "subs {j}, {j}, #1",
                "b.ne 3b",
                "mov w12, #0",
                "mov {out}, {o}",
                "4:",
                store8!(),
                "add {out}, {out}, #64",
                "add w12, w12, #1",
                "cmp w12, #8",
                "b.ne 4b",
                // the next 64 rows, the next 8 blocks of out
                "add {a}, {a}, #512",
                "add {o}, {o}, #4096",
                "subs {g}, {g}, #1",
                "b.ne 2b",
                "smstop",
                m = in(reg) m,
                cs = in(reg) m * 8,
                k = in(reg) k,
                a = inout(reg) d.as_ptr() => _,
                f = in(reg) ft.as_ptr(),
                o = inout(reg) out.as_mut_ptr() => _,
                g = inout(reg) g => _,
                j = out(reg) _,
                pa = out(reg) _,
                pf = out(reg) _,
                out = out(reg) _,
                t = out(reg) _,
                out("w12") _,
                out("p0") _, out("p1") _, out("p2") _, out("p3") _, out("p4") _, out("p5") _, out("p6") _,
                out("p7") _, out("p8") _, out("p9") _, out("p10") _, out("p11") _, out("p12") _, out("p13") _,
                out("p14") _, out("p15") _, out("ffr") _,
                out("v0") _, out("v1") _, out("v2") _, out("v3") _, out("v4") _, out("v5") _, out("v6") _,
                out("v7") _, out("v8") _, out("v9") _, out("v10") _, out("v11") _, out("v12") _, out("v13") _,
                out("v14") _, out("v15") _, out("v16") _, out("v17") _, out("v18") _, out("v19") _, out("v20") _,
                out("v21") _, out("v22") _, out("v23") _, out("v24") _, out("v25") _, out("v26") _, out("v27") _,
                out("v28") _, out("v29") _, out("v30") _, out("v31") _,
                options(nostack),
            );
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    struct Rng(u64);
    impl Rng {
        fn next(&mut self) -> u64 {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            self.0
        }
        /// a balanced residue, |r| <= 2^24 - 6 (`crate::ozaki`): an edge value (the largest magnitudes, 0, -0) or a
        /// random one
        fn residue(&mut self) -> f64 {
            const M: i64 = (1 << 24) - 6;
            match self.next() % 8 {
                0 => M as f64,
                1 => -M as f64,
                2 => 0.0,
                3 => -0.0,
                _ => ((self.next() % (2 * M as u64 + 1)) as i64 - M) as f64,
            }
        }
    }

    /// the sums in f64 fused multiply-adds, h in order, as the other backends form them
    fn reference<const Q: usize>(kk: usize, a: &[f64], b: &[f64]) -> Vec<f64> {
        let mut out = vec![0.0; Q * 64];
        for k in 0..Q {
            for t in 0..8 {
                for r in 0..8 {
                    let mut s = 0.0f64;
                    for h in 0..kk {
                        let i = (k * kk + h) * 8;
                        s = a[i + r].mul_add(b[i + t], s);
                    }
                    out[(k * 8 + t) * 8 + r] = s;
                }
            }
        }
        out
    }

    /// the number of sums for Q moduli that differ from the reference's bits, on cases of every kk; `wrong` perturbs
    /// one input
    fn mismatches<const Q: usize>(wrong: bool) -> usize {
        let mut rng = Rng(0x2545_f491_4f6c_dd1d);
        let mut bad = 0;
        for case in 0..200 {
            let kk = 1 + case % crate::ozaki::KMAX;
            let a: Vec<f64> = (0..len::<Q>(kk)).map(|_| rng.residue()).collect();
            let mut b: Vec<f64> = (0..len::<Q>(kk)).map(|_| rng.residue()).collect();
            let want = reference::<Q>(kk, &a, &b);
            if wrong {
                let i = (rng.next() as usize) % len::<Q>(kk);
                b[i] = if b[i] == 0.0 { 1.0 } else { b[i] - b[i].signum() };
            }
            let mut out = vec![f64::NAN; Q * 64];
            sums::<Q>(kk, &a, &b, &mut out);
            bad += out
                .iter()
                .zip(&want)
                .filter(|(x, y)| x.to_bits() != y.to_bits())
                .count();
        }
        bad
    }

    /// The SME sums are bitwise those of the fused multiply-adds, at the largest residues and every kk, for the
    /// moduli of quad-double (18: a tail of 2) and of octo-double (36: a tail of 4).
    #[test]
    fn sums_match_fused_multiply_adds() {
        if !available() {
            println!("sme: not on this CPU, skipped");
            return;
        }
        assert_eq!(mismatches::<18>(false), 0);
        assert_eq!(mismatches::<36>(false), 0);
        println!("sme: sums bitwise the same as the fused multiply-adds");
    }

    /// Control: one residue off by one is caught by the same comparison.
    #[test]
    fn control_wrong_residue_is_caught() {
        if !available() {
            println!("sme: not on this CPU, skipped");
            return;
        }
        assert!(mismatches::<18>(true) > 0);
        assert!(mismatches::<36>(true) > 0);
    }

    impl Rng {
        /// an entry of the f64 products: an edge value (0, -0, the smallest subnormal, a subnormal, the largest
        /// finite, an infinity) or a random one with an exponent to +-60
        fn entry(&mut self) -> f64 {
            let s = if self.next().is_multiple_of(2) { 1.0 } else { -1.0 };
            match self.next() % 16 {
                0 => 0.0,
                1 => -0.0,
                2 => s * f64::from_bits(1),
                3 => s * f64::from_bits(self.next() >> 12),
                4 => s * f64::MAX,
                5 if self.next().is_multiple_of(8) => s * f64::INFINITY,
                _ => {
                    let x = (self.next() >> 11) as f64 / (1u64 << 53) as f64;
                    s * (0.5 + x) * 2f64.powi((self.next() % 121) as i32 - 60)
                }
            }
        }
    }

    /// `dmat`'s sums in f64 fused multiply-adds, the columns in order j (reversed: the control's wrong order)
    fn dmat_reference(nb: usize, d: &[f64], ft: &[f64], k: usize, reversed: bool) -> Vec<f64> {
        let m = 8 * nb;
        let mut out = vec![0.0; nb * 64];
        for i in 0..m {
            for t in 0..k {
                let mut s = 0.0f64;
                for jj in 0..m {
                    let j = if reversed { m - 1 - jj } else { jj };
                    s = d[j * m + i].mul_add(ft[j * 8 + t], s);
                }
                out[(i / 8 * 8 + t) * 8 + i % 8] = s;
            }
        }
        out
    }

    /// the number of `dmat`'s sums whose bits differ from the reference's, on matrices of 8 to 21 blocks (whole
    /// groups of 8 and the last group's overlap) and every k
    fn dmat_mismatches(reversed: bool) -> usize {
        let mut rng = Rng(0x9e37_79b9_7f4a_7c15);
        let mut bad = 0;
        for nb in [8, 9, 13, 16, 21] {
            let m = 8 * nb;
            for k in 1..=8 {
                let d: Vec<f64> = (0..m * m).map(|_| rng.entry()).collect();
                let ft: Vec<f64> = (0..m * 8)
                    .map(|x| if x % 8 < k { rng.entry() } else { f64::NAN })
                    .collect();
                let want = dmat_reference(nb, &d, &ft, k, reversed);
                let mut out = vec![f64::NAN; nb * 64];
                dmat(nb, &d, &ft, &mut out, k);
                bad += (0..nb * 64)
                    .filter(|&x| x / 8 % 8 < k && out[x].to_bits() != want[x].to_bits())
                    .count();
                // the columns past k are zero
                bad += (0..nb * 64)
                    .filter(|&x| x / 8 % 8 >= k && out[x].to_bits() != 0)
                    .count();
            }
        }
        bad
    }

    /// `dmat`'s sums are bitwise those of the fused multiply-adds in column order, with zeros, subnormals, the
    /// largest values and infinities (their overflows and invalid sums included), the columns past k untouched by
    /// the NaNs there.
    #[test]
    fn dmat_matches_fused_multiply_adds() {
        if !available() {
            println!("sme: not on this CPU, skipped");
            return;
        }
        assert_eq!(dmat_mismatches(false), 0);
    }

    /// Control: the same comparison against the columns summed in the reverse order finds differences.
    #[test]
    fn control_dmat_wrong_order_is_caught() {
        if !available() {
            println!("sme: not on this CPU, skipped");
            return;
        }
        assert!(dmat_mismatches(true) > 0);
    }

    /// A caller's ZA left dormant for a lazy save (AAPCS64), across a call into the crate
    #[cfg(all(target_arch = "aarch64", not(feature = "portable")))]
    mod dormant {
        use super::*;
        use std::arch::asm;

        /// ZA at a 512-bit streaming vector length: 64 slices of 64 bytes
        const ZA_BYTES: usize = 64 * 64;

        /// The caller's side before the call: ZA on and loaded from za, then left dormant, TPIDR2_EL0 at block, the
        /// TPIDR2 block of a save buffer of 64 slices
        unsafe fn enter(za: &[u8; ZA_BYTES], block: &mut [u64; 2], save: &mut [u8; ZA_BYTES]) {
            *block = [save.as_mut_ptr() as u64, 64];
            asm!(
                ".arch_extension sme",
                "smstart za",
                "mov w12, #0",
                "2:",
                "ldr za[w12, 0], [{p}]",
                "add {p}, {p}, #64",
                "add w12, w12, #1",
                "cmp w12, #64",
                "b.ne 2b",
                "msr tpidr2_el0, {b}",
                p = inout(reg) za.as_ptr() => _,
                b = in(reg) block.as_mut_ptr(),
                out("w12") _,
                options(nostack),
            );
        }

        /// The caller's side after the call: ZA on again (zero if the callee turned it off), reloaded from save if the
        /// callee committed the lazy save (TPIDR2_EL0 cleared), and stored to out; then TPIDR2_EL0 cleared and ZA off
        unsafe fn leave(save: &[u8; ZA_BYTES], out: &mut [u8; ZA_BYTES]) {
            asm!(
                ".arch_extension sme",
                "smstart za",
                "mrs {t}, tpidr2_el0",
                "cbnz {t}, 3f",
                "mov w12, #0",
                "2:",
                "ldr za[w12, 0], [{s}]",
                "add {s}, {s}, #64",
                "add w12, w12, #1",
                "cmp w12, #64",
                "b.ne 2b",
                "3:",
                "mov w12, #0",
                "4:",
                "str za[w12, 0], [{o}]",
                "add {o}, {o}, #64",
                "add w12, w12, #1",
                "cmp w12, #64",
                "b.ne 4b",
                "msr tpidr2_el0, xzr",
                "smstop za",
                s = inout(reg) save.as_ptr() => _,
                o = inout(reg) out.as_mut_ptr() => _,
                t = out(reg) _,
                out("w12") _,
                options(nostack),
            );
        }

        /// A caller's dormant ZA survives a serial blocked LU of an order that takes the kernel: `available()` is
        /// false while ZA is dormant, so the LU forms its sums on NEON and leaves ZA as it was. Control: one changed
        /// byte is caught by the same comparison.
        #[test]
        fn dormant_za_survives_the_lu() {
            if !available() {
                println!("sme: not on this CPU, skipped");
                return;
            }
            let n = crate::linalg::SME_MIN_N + 8;
            let ld = crate::linalg::ld_for(n);
            let mut rng = Rng(0x9e37_79b9_7f4a_7c15);
            let mut c: [Vec<f64>; 4] = std::array::from_fn(|_| vec![0.0; ld * n]);
            for j in 0..n {
                for i in 0..n {
                    let v = (rng.next() >> 11) as f64 * 2f64.powi(-53) - 0.5;
                    for (q, part) in c.iter_mut().enumerate() {
                        part[j * ld + i] = v * 1e-17f64.powi(q as i32);
                    }
                }
            }
            let za: [u8; ZA_BYTES] = std::array::from_fn(|i| (i * 7 + 3) as u8);
            let (mut block, mut save, mut out) = ([0u64; 2], [0u8; ZA_BYTES], [0u8; ZA_BYTES]);
            // SAFETY: SME with a 512-bit vector length (`available`); ZA is dormant only from enter to leave, across
            // code that uses ZA only through this module, and block and save outlive it
            unsafe { enter(&za, &mut block, &mut save) };
            let during = available();
            let lu = crate::linalg::QDLu::factor_blocked(n, ld, c, false);
            // SAFETY: as above
            unsafe { leave(&save, &mut out) };
            let differ = |want: &[u8; ZA_BYTES]| want.iter().zip(&out).filter(|(a, b)| a != b).count();
            assert_eq!(differ(&za), 0, "the caller's ZA lost");
            assert!(!during && lu.is_ok());
            let mut wrong = za;
            wrong[ZA_BYTES / 2] ^= 1;
            assert_eq!(differ(&wrong), 1);
            println!("sme: dormant ZA kept across the LU");
        }
    }
}
