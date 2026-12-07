# Rust and NumPy cross-check

The NumPy implementation forms the dense softmax Jacobians
\(\operatorname{diag}(p)-pp^\top\) and multiplies them by the tangent. It
stores both payoff matrices by outcome \((i,j)\) and transposes Bob's
matrix for his update. The Rust core stores each player's own action on
rows and applies the softmax Jacobian without forming it.

NumPy 2.4.1 generated fixtures with seed `20261207`. The check evaluated
32 successive states at each of five parameter settings for each of
\(N=2,3,7,50,200\). It covers zero and full memory loss, zero and positive
intensity, both correlation endpoints, large logit offsets and saturated
policies. Both implementations received the same NumPy state and unit
tangent at each step, so the errors measure one update. The Rust tests
independently check the renormalized exponent against an analytic
matching-pennies contraction with \(\lambda=\log(0.5)\).

| Quantity | Scalar checks | Max absolute error | Max relative error, nonzero reference | Max relative error, \(\lvert\mathrm{ref}\rvert\ge10^{-12}\) |
|---|---:|---:|---:|---:|
| Choice probabilities | 83,840 | \(8.327\times10^{-17}\) | \(2.429\times10^{-15}\) | \(2.429\times10^{-15}\) |
| Updated centered logits | 83,840 | \(1.110\times10^{-15}\) | \(4.259\times10^{-11}\) | \(4.259\times10^{-11}\) |
| Updated centered tangent | 83,840 | \(4.580\times10^{-16}\) | \(1.235\times10^{1}\) | \(1.201\times10^{-4}\) |

All 251,520 comparisons passed the combined tolerance
\(\lvert\mathrm{err}\rvert\le 5\times10^{-12}+5\times10^{-12}\lvert\mathrm{ref}\rvert\).
Relative error divides by the absolute NumPy reference. The tangent
can approach zero when the policies saturate and memory is fully
forgotten. Dividing by a tiny component amplifies rounding differences.

The resolution ladder check independently rebuilt both players' history
tables from regenerated action draws at fixed points with \(N=7,14\).
NumPy QR factorization recovered the same sequence of projection
subspaces from the seeded Gaussian rows. The 304 score comparisons
agreed to \(1.111\times10^{-15}\) maximum absolute error with a tolerance
of \(5\times10^{-13}\). Context coverage matched exactly.

For the zero-sum replicator flow, a NumPy fourth-order Runge–Kutta
reference integrated the coupled equations directly in probability
coordinates at step 0.0025. The Rust symplectic solver used step 0.025.
Across four initial conditions at each tie payoff \(0,0.25,0.5\), 51
sample times through time 10 and both players, the 3,672 policy values
agreed to \(3.716\times10^{-9}\) maximum absolute error with a tolerance
of \(5\times10^{-8}\).

For the reversible metatime unitary propagator, NumPy reconstructed the
dense symmetric generator \(H\) from the emitted frequencies and
couplings across \(D\in\{3,8,16,32\}\), seeds 0 and 7, and durations
2.37 and 7.5, and evaluated \(\exp(-i s H)\psi(0)\) via exact
eigendecomposition (`np.linalg.eigh`). Across the 472 complex state
entries, the Rust fourth-order symmetric Yoshida splitting agreed to
\(3.592\times10^{-6}\) at step \(h=0.05\) and \(2.252\times10^{-7}\) at
\(h=0.025\), with minimum error reduction ratio 15.906 upon halving
\(h\) (theoretical 16). Hamiltonian energy agreed to
\(4.441\times10^{-16}\), linear spectral moments to
\(1.554\times10^{-15}\), and the butterfly orthogonal mixer round-trip
\(Q^\top Q v\) to \(8.882\times10^{-16}\). For the nonlinear
Gross–Pitaevskii option (\(\kappa=0.5, D=8, T=3.0\)), the Rust
propagator at \(h=0.025\) agreed with a NumPy RK4 reference at
\(h=0.001\) to \(1.811\times10^{-7}\).

From the repository root, with NumPy available in the selected Python:

~~~sh
cargo build --manifest-path rust/Cargo.toml -p highd-games --release --offline
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 \
  python3 -B rust/highd-games/cross_check.py rust/target/release/highd-games
~~~
