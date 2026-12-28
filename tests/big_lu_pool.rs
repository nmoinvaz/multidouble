//! A serial `BigLu` leaves rayon's global pool alone, so that the program can still configure it. A test binary of its
//! own, since any other test could start the pool first.
use multidouble::big::{Big, BigLu};

#[test]
fn serial_lu_leaves_the_global_pool_alone() {
    let a: Vec<Big<4>> = [2.0, 1.0, 1.0, 3.0].iter().map(|&v| Big::from_f64(v)).collect();
    let lu = BigLu::factor(&a, 2, false).unwrap();
    let mut x = vec![Big::from_f64(3.0), Big::from_f64(4.0)];
    lu.solve(&mut x);
    let mut many = x.repeat(2);
    lu.solve_many(&mut many, 2, false);
    BigLu::factor_shifted(&a, &[Big::ONE, Big::ONE], 2, false)
        .unwrap()
        .solve(&mut x);
    let built = rayon::ThreadPoolBuilder::new().num_threads(2).build_global();
    assert!(built.is_ok(), "the serial LU started rayon's global pool");
}
