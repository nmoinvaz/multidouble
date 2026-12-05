- Every SIMD backend must give bitwise the same results as the scalar types: run `cargo test --release` with the
  portable feature, the default build (SSE2 on x86), `-C target-feature=+avx2,+fma` and, on a CPU that has it,
  `-C target-cpu=native` (AVX-512). The NEON backend's body (`src/v8_neon.rs`) is also checked on x86 against the
  intrinsic model in `src/v8.rs` (`neon_check`).
- Every check must be able to fail: new accuracy checks come with a control that feeds them a wrong result.
- `cargo fmt` (max width 120) and `cargo clippy --all-targets --features mutate -- -D warnings` on each backend (and
  once with `--features portable,mutate`) before committing. `--all-features` would include `portable` and lint only
  the plain-array backend.

## Inlining across backends

An SSE2 build (x86 without `-C target-feature=+avx2`) picks AVX2 or AVX-512 at run time. A lane function runs with
their instructions only where it is compiled inside the backend's `Simd::vectorize`, so helpers carry
`#[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]` (and `inline` otherwise).
That attribute forces every backend's copy, SSE2 and portable included, into each caller: a helper that several
operations call, or one operation calls more than once, is copied into each, and the compile time grows far faster
than the code (the `powr` lanes once took 14 minutes to compile for x86).

- Route such a helper's body through a `Simd` method, as an `#[inline(always)] move ||` closure:
  - `Simd::hot`: on AVX2 and AVX-512 a function of its own with the backend's features, compiled once per backend;
    left to the compiler elsewhere. The default for a large helper (`powr`'s lane helpers, trig's `sin_cos_r` and
    `reduce_lanes`) and for an operation's whole kernel (sin, cos, tan, sin_cos, exp and ln). The helper itself
    becomes `#[inline]`.
  - `Simd::shared`: inlined on AVX2 and AVX-512, left to the compiler elsewhere, for a helper whose call out of line
    costs speed (`explog`'s `expm1_red`: `hot` made the quad-double exp 20% slower on AVX2). The helper keeps the
    `cfg_attr` pair, so that it still reaches the caller's target features.
  - `Simd::outline`: as `hot` on AVX2 and AVX-512, never inlined elsewhere (the octo-double steps).
  - A helper generic over a trait that also covers the scalars reaches these through a trait method that runs f
    inline on a scalar (`trig::Ext::hot`, `explog::Prec::hot` and `shared`, `od::Limb::outline`).
- Plain `#[inline]` without the wrapper is wrong for a lane helper: on the AVX2 backend of an SSE2 build its body
  compiles without AVX2, and its lane operations become calls (the double-double `powr` ran 2.6 times slower).
- The wrapped body sits 8 columns deeper, past what `cargo fmt` wraps in comments: rewrap them to 120.

Measure both sides of such a change:

- Compile time: `cargo test --release --no-run --timings --target x86_64-apple-darwin` is an SSE2 build; the same
  with `RUSTFLAGS="-C target-feature=+avx2,+fma"` forces no helper and is the control. Compare each binary's
  duration in `UNIT_DATA` of `target/cargo-timings/cargo-timing.html`. Examples build with the tests.
- Where the code went: build with `RUSTFLAGS="-C symbol-mangling-version=v0"`, which keeps the generic arguments in
  the symbols, and list the largest functions with `bloaty -d symbols`.
- i686 (the Windows x86 job): `cargo test --release --target i686-pc-windows-msvc --no-run` with
  `RUSTFLAGS="-C linker=/usr/bin/true"`, criterion and the benches taken out of `Cargo.toml` (criterion's `alloca`
  needs a C cross compiler).
- Speed: on an x86 CPU with AVX2, an SSE2 build timing each operation per backend through
  `simd::for_each_available` with a `Kernel`. Alternate the builds within one session: sessions differ by about 10%.
  Keep the timed code in `Kernel::run` itself (a macro, not a helper function or closure): a helper compiles without
  the backend's features and times calls to its lane operations (AVX2 then ran six times slower than SSE2).
