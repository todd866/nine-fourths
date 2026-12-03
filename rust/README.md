# Euler-Zeitlin embedding check (Rust)

Zero-dependency Rust port of `../check/verify_embedding.py`. Verifies in exact
arithmetic (no floating point) that the Euler-Zeitlin vector field contains
matrix multiplication on both the sphere and the torus. It also checks the
axisymmetric embedding, tripod ratios, and matrix-field Jacobian traces.

## What is checked

**Exact over the rationals (`i128`, gcd-reduced, overflow-checked):**
- **(a)** `su(2)` relations, `Lap(I) = 0`, and eigenvalues `l(l+1)` on `(S+)^l`
  for `l = 1..4`, `N = 3..30`.
- **(b)** Sphere `B'(A, C)` identity on residue classes `0, 1, 2 mod 3` across
  every basis pair for `N = 3..30`.
- **(c)** Sphere identity on 228 random valid index triples (`N = 6..24`).
- **(d)** Sphere negative control: adjacent indices in `J` break the identity
  (`N = 6..8`).
- **(e)** Torus `B'(A, C)` identity on residue classes `2, 0, 1 mod 3` for
  `N = 6, 9, ..., 30`, with random rational `sigma` and `c = +1, -1`.
- **(f)** Torus identity on 228 random valid index triples (`N = 6..24`).
- **(g)** Torus negative control: indices in `J` at cyclic distance 1 or 2
  break the identity (`N = 6..8`).

**Exact modulo the prime `p = 2^61 - 1` (`u128` products, doubled integer operators):**
- **(h)** Full sphere pipeline `Q(X+Y) - Q(X) - Q(Y)` through `Lap^-1` by exact
  Gauss-Jordan elimination for `N = 6..16` (the Python script checks `N = 6..8`
  over the rationals, where elimination denominators outgrow `i128` at larger `N`).
- **(i)** Conservation sanity checks on random rational `W` (`N = 4..8`):
  `trace(W^{k-1}[P, W]) = 0` (`k = 2..5`) and `trace(P[P, W]) = 0`.

**Additional exact rational checks:**
- **(j)** The Modin–Preston axisymmetric polar form has `-[P,B]` in both
  components. The field reduces to the 2D field at `B=0`. A two-block polar form
  and a three-block skew state recover matrix products through the sphere
  Laplacian inverse. Two skew blocks or overlapping index sets give
  counterexamples to the two-block product claim.
- **(k)** The tripod price factors, reciprocal exponents recover the positive
  arms that attain the rectangular exponent, and the volume law plus
  penalty equals the symmetric exponent formula. Two polynomial identities
  certify optimality. The program checks both identities on the 343 × 343
  grid, along with the normalised wire rates, flat sharpness and zero-arm
  equality. The volume law, an incorrect arm formula and the unclipped
  exponent outside the active regime provide negative controls. Both
  certificates are also proved in
  [NineFourths.lean](../lean/core/NineFourths.lean).
- **(l)** Jacobian traces vanish for the sphere and torus quadratic fields
  and for the sphere axisymmetric field at sampled rational states. The
  spectrum gives sphere Laplacian traces 36, 120, and 300. Linear friction
  scales these by `-nu`, and a cubic control has nonzero divergence.
- **(m)** On the 12 × 12 lattice, two bijections have equal collision and
  separation counts and doubly stochastic cell transitions after normalisation.
  For the contraction, the net count is zero on the 2 × 2 and 3 × 3 cell grids
  and positive on the 4 × 4 grid. All counts satisfy the occupancy-square identity.
- **(n)** Exact rational elimination gives rank `n^k` across the alternating cut
  of rings with 2 and 4 parties, matching the tensor rank upper bound.
  For a 3-party ring the best flattening lower bound is `n^2`.

The inviscid part that embeds matrix multiplication preserves phase volume
and keeps distinct trajectories distinct. Linear friction contracts phase
volume and can merge histories in the long-time limit. For example,
`W(0)=0` and `W(0)=E` with `Lap(E)=2E` give `0` and
`exp(-2 nu t) E` under friction alone. These coincide as `t` tends to
infinity for positive `nu` and remain distinct at each finite time.

## How to run

```sh
cargo test            # fast subset across all checks and arithmetic unit tests
cargo run --release   # full suite; exits 0 and prints ALL CHECKS PASSED
```

Saved output from the full release run is in `RESULTS.txt`.
