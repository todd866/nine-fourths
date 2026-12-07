# State formation cross-check

Verified with Rust stable and NumPy 2.4.1 on arm64 macOS. All five focused
tests, formatting, and Clippy with `-D warnings` passed. The repository
workspace already supplied the JSON dependencies and lockfile versions.

## NumPy results

The cross-check drives the Rust JSON CLI. It reimplements the right-hand
side and RK4 stages in NumPy and differentiates the NumPy vector field
with a complex step to construct the full Jacobian. It computes the
spectrum with `numpy.linalg.eigvals` and matches all three eigenvalues
without assuming their order. For warning statistics, it diagonalizes
the planar Jacobian and solves the discrete stationary covariance linear
system, independently of the Rust impulse sum.

| Quantity | Coverage | Maximum absolute difference |
| --- | ---: | ---: |
| RK4 trajectory stocks | 60,030 values over 10 traces to t=40 | 1.108e−12 |
| Equilibrium stocks | 66 values at 22 tightnesses | 1.110e−16 |
| Jacobian eigenvalues | 66 values at 22 tightnesses | 1.665e−16 |
| Warning linear return time | 12 stable foci | 1.821e−10 |
| Warning stationary lag-1 autocorrelation | 12 stable foci | 6.661e−15 |
| Warning stationary variance | 12 stable foci | 2.973e−19 |

All stability labels agreed, including the zero invasion eigenvalue and
the imaginary Hopf pair. The trace root agreed with `5/3` within
`2e−14`. The same-step trajectory comparison uses absolute tolerance
`2e−12` and the equilibrium and spectrum checks use `2e−14`.
Stationary warning statistics use relative tolerance `5e−12`.

An independent NumPy RK4 trajectory at step `0.001` supplies an
endpoint reference at `t = 12`. Halving the Rust step from
`0.08 → 0.04 → 0.02` reduces maximum stock error by factors near
the fourth-order prediction of 16.

| τ | First halving | Second halving |
| ---: | ---: | ---: |
| 1.5 | 16.74 | 16.38 |
| 2.5 | 16.88 | 16.44 |
| 4.0 | 18.77 | 17.31 |

## Sweep step refinement

The complete Rust sweep was repeated with step `0.01`. All nine mature
cycles and all depletion crossings were recovered. The maximum changes
below meet the `2e−4` absolute tolerance applied by the cross-check.
Peak stocks and cycle amplitudes use extrema on the sampled grid.

| Quantity | Maximum absolute change |
| --- | ---: |
| Monument at t=2 | 2.935e−08 |
| Finite-window peak monument | 4.480e−05 |
| Long-run monument mean | 1.704e−07 |
| Long-run draw mean | 2.004e−07 |
| First depletion time | 1.578e−05 |
| Cycle period | 1.655e−05 |
| Cycle amplitude across all stocks | 4.783e−05 |
| Cycle minima and maxima across all stocks | 4.782e−05 |

## Rerun from the repository root

```sh
cargo fmt --manifest-path rust/Cargo.toml -p state-formation -- --check
cargo clippy --manifest-path rust/Cargo.toml --offline --locked -p state-formation --all-targets -- -D warnings
cargo test --manifest-path rust/Cargo.toml --offline --locked -p state-formation
cargo build --manifest-path rust/Cargo.toml --offline --locked --release -p state-formation
python3 rust/state-formation/scripts/cross_check.py rust/target/release/state-formation

rust/target/release/state-formation sweep
rust/target/release/state-formation sweep 2
rust/target/release/state-formation warnings 20261207
rust/target/release/state-formation trace 1.7 0.02 2000
```

Use a Python interpreter with NumPy available. The focused tests took about
8 seconds after compilation, and each release sweep and warning run
took about a second or less.
