# Lorentzian manifolds, against the pinned Mathlib

Pin: Lean `leanprover/lean4:v4.34.1`, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`.
Code: `lean/mathlib/Unification/PseudoRiemannian/`.

## What Mathlib already has

The Riemannian metric is positive definite. `RiemannianBundle` installs `InnerProductSpace` on each fibre, and `IsContMDiffRiemannianBundle` says that inner product is a `C^n` section of `E →L E →L ℝ`. `ContMDiffRiemannianMetric` is the bundled form of the same data, plus positive-definiteness. There is no pseudo-Riemannian or Lorentzian metric in this pin.

The Levi-Civita connection is `CovariantDerivative.leviCivitaConnection` (Massot, Rothgang, Macbeth 2025). A connection is Levi-Civita when it is metric-compatible and torsion-free. The Koszul formula writes `⟨∇_X Y, Z⟩` for differentiable fields, and the vector `∇_X Y` is recovered by the Riesz map `InnerProductSpace.toDual`. Positivity is used only there, and in the uniqueness argument via `inner_self_eq_zero`. Torsion, the Lie bracket and tensoriality (`TensorialAt.mkHom₂`) do not use positivity.

`Unification/Geometry.lean` already has chart-level Christoffel symbols, Riemann, Ricci and scalar curvature, as algebraic identities that hold in every signature. `Unification/Jacobson.lean` Part C3 is the contracted second Bianchi and the divergence, stated as structure fields on a chart, not on a manifold. The Physlib port `Unification/Physlib/Lorentz.lean` uses the opposite, mostly-minus, matrix convention. This development uses `diag(-1, 1, …, 1)`, the same sign as `minkowskiMatrix` in `Jacobson.lean`.

## What this change adds

`PseudoRiemannianMetric` is a `C^n` section `x ↦ g_x` of symmetric nondegenerate bilinear forms on `T_x M`, with the same total-space smoothness predicate as `ContMDiffRiemannianMetric.contMDiff`. The form is data. It is not a fibrewise inner-product instance, so it does not fight `RiemannianBundle` or put the wrong topology on the tangent space.

The index at `x` is `sigNeg` of the quadratic form `v ↦ g_x(v, v)`. It is computed, not stored, so it cannot drift from `g`. Constancy on a connected manifold is not proved. `LorentzianMetric` is a pseudo-Riemannian metric whose index is `1` at every point.

`minkowskiMetric n` is the constant metric `diag(-1, 1, …, 1)` on `ℝ^{1+n}` (`n` space directions). It is nondegenerate and has index `1`. `ofRiemannian` sends a Mathlib Riemannian metric to a pseudo-Riemannian metric, and `ofRiemannian_index` says that metric has index `0`.

`IsLeviCivita` is torsion-freeness plus `g`-compatibility, `X(g(Y,Z)) = g(∇_X Y, Z) + g(Y, ∇_X Z)`. The Koszul formula, uniqueness on differentiable fields, and existence follow the Mathlib proof. The musical isomorphism is `LinearMap.BilinForm.toDual` of the nondegenerate form, promoted by `LinearMap.toContinuousLinearMap` on the finite-dimensional Hausdorff tangent space. Uniqueness tests against `FiberBundle.extend` and uses nondegeneracy, not positivity.

`leviCivitaConnection_eq_riemannian` is the compatibility check: on a Riemannian metric, `ofRiemannian` and Mathlib's `leviCivitaConnection` agree on differentiable vector fields. The connection is stated at class `C¹`, as in Mathlib. A smoother metric, including Minkowski space at class `ω`, is passed through `PseudoRiemannianMetric.of_le`.

`IsLeviCivita.uniqueness` and `isLeviCivita_leviCivitaConnection` depend on `propext`, `Classical.choice` and `Quot.sound`. The choice is the `dite` that sends a non-differentiable field to `0`, the same junk value Mathlib uses. There is no `sorryAx`.

## Plan

| | | Status |
| --- | --- | --- |
| L1 | Pseudo-Riemannian and Lorentzian metrics, index, Minkowski space, Riemannian metrics as index 0 | this change |
| L2 | Levi-Civita connection: Koszul, uniqueness, existence, agreement with Mathlib | this change |
| L3 | Riemann, Ricci and scalar curvature of a connection, with tensoriality | not started |
| L4 | Contracted second Bianchi: `div(Ric − ½ S g) = 0` | not started |
| L5 | On a connected manifold, `df = 0` implies `f` constant | not started |
| L6 | Global Jacobson C3: rewire the chart-level Part C3 in `Unification/Jacobson.lean` to a connected Lorentzian manifold, using L3–L5 | not started |
| later | Geodesics and the exponential map; null congruences and Raychaudhuri | not started |

`Unification.lean` imports `Unification.PseudoRiemannian.LeviCivita`, which includes the metric foundations used in L1.
