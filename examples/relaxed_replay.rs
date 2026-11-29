//! Replays the squares of a relaxed product dumped by an instrumented run (MD_SERIES_DUMP): octo-double series with
//! the dumped leading exponents and random mantissas through `series::mullow`, to print the plan (pairs, direct pairs,
//! blocks, digits) and the time. A dump file: seven u32 (na, nb, n, product, i0, j0, lane vector), then the
//! leading exponents of a (na x 8 i32, i32::MIN for a zero) and of b.
//!
//! ```text
//! cargo run --release --example relaxed_replay -- DUMP.bin...
//! ```
use multidouble::native::OV;
use multidouble::od::OD;
use multidouble::series::{mullow, Cfg, Expansion};
use multidouble::simd::Native;
use std::time::Instant;

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
    fn unit(&mut self) -> f64 {
        (self.next() >> 11) as f64 * (1.0 / (1u64 << 53) as f64)
    }
    /// an octo-double with leading exponent e (|x| in [2^(e-1), 2^e)), random sign, all parts in use
    fn od(&mut self, e: i32) -> OD {
        let mut x = [0.0f64; 8];
        x[0] = if self.next() & 1 == 0 { 1.0 } else { -1.0 } * (1.0 + self.unit()) * (e as f64 - 1.0).exp2();
        for j in 1..8 {
            x[j] = (self.unit() - 0.5) * x[j - 1].abs() * (-52.0f64).exp2();
        }
        OD::new(x)
    }
}

fn u32s(b: &[u8], i: usize) -> u32 {
    u32::from_le_bytes(b[4 * i..4 * i + 4].try_into().unwrap())
}

fn series(r: &mut Rng, b: &[u8], from: usize, len: usize) -> Vec<OV> {
    (0..len)
        .map(|i| {
            let lanes: [OD; 8] = std::array::from_fn(|l| {
                let at = from + 8 * i + l;
                let e = i32::from_le_bytes(b[4 * at..4 * at + 4].try_into().unwrap());
                if e == i32::MIN {
                    OD::ZERO
                } else {
                    r.od(e)
                }
            });
            OV::from_lanes(&lanes)
        })
        .collect()
}

fn main() {
    for path in std::env::args().skip(1) {
        let b = std::fs::read(&path).expect("dump file");
        let (na, nb, n) = (u32s(&b, 0) as usize, u32s(&b, 1) as usize, u32s(&b, 2) as usize);
        let (prod, i0, j0, lv) = (u32s(&b, 3), u32s(&b, 4), u32s(&b, 5), u32s(&b, 6));
        let mut r = Rng(1);
        let x = series(&mut r, &b, 7, na);
        let y = series(&mut r, &b, 7 + 8 * na, nb);
        let mut acc = vec![<OV as Expansion<Native>>::acc_zero(); n];
        let t = Instant::now();
        let st = mullow(&x, &y, n, &Cfg::default(), &mut acc);
        let dt = t.elapsed().as_secs_f64();
        println!(
            "{} prod {prod} i0 {i0} j0 {j0} lane {lv}: na {na} nb {nb} n {n}: {dt:.3} s pairs {} direct {} blocks {:?} digits {}",
            std::path::Path::new(&path).file_name().unwrap().to_string_lossy(),
            st.pairs,
            st.direct,
            st.blocks,
            st.digits
        );
    }
}
