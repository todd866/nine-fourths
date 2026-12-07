# Python and NumPy cross-check for games

Reproduce with `scripts/check-all.sh` from this crate. The script compares the
Rust `games` CLI against an independent Python implementation using exact
`fractions.Fraction` arithmetic for rational theorems (2x2 Nash equilibria,
zero-sum minimax saddle points, discrete replicator steps, exact potential
games, RPS parameters, exit caps, enclosure gains, and seasonal switching) and
NumPy (`@`, `np.log`, RK4 integration) for KL divergence, Baum–Eagon bounds,
and continuous replicator trajectories.

All 1966 scalar comparisons passed. The maximum absolute error was
`6.939e-17` and the maximum relative error was `7.992e-15`.
Floating-point comparisons require absolute error at most
`1e-12 × max(1, |reference|)`. Relative error uses `|reference|` and excludes
zero references; for reference magnitudes at least `1e-12`, the maximum
relative error was `7.992e-15`. All rational outputs, regime
classifications, best-response flags, and pure Nash equilibrium checks agreed
exactly.

| Quantity | Comparisons | Max absolute error | Max relative error |
|---|---:|---:|---:|
| 2x2 Nash equilibria | 60 | 0.000e+00 | 0.000e+00 |
| Zero-sum minimax | 28 | 0.000e+00 | 0.000e+00 |
| Mixed payoff evaluation | 6 | 0.000e+00 | 0.000e+00 |
| Discrete replicator steps | 24 | 0.000e+00 | 0.000e+00 |
| Baum-Eagon KL bounds | 8 | 0.000e+00 | 0.000e+00 |
| ESS trajectory states | 78 | 0.000e+00 | 0.000e+00 |
| ESS KL divergence & deriv | 52 | 6.939e-17 | 7.992e-15 |
| Potential game orbits & bounds | 7 | 0.000e+00 | 0.000e+00 |
| RPS exact parameters | 22 | 0.000e+00 | 0.000e+00 |
| RPS trajectory states | 693 | 0.000e+00 | 0.000e+00 |
| RPS KL, dist_sq & product | 924 | 0.000e+00 | 0.000e+00 |
| Exit caps & allocations | 14 | 0.000e+00 | 0.000e+00 |
| Enclosure gains | 15 | 0.000e+00 | 0.000e+00 |
| Seasonal switching | 35 | 0.000e+00 | 0.000e+00 |
