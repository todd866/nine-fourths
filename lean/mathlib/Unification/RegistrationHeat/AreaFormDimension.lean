import Mathlib
import Unification.RegistrationHeat.AreaMetric
import Unification.RegistrationHeat.AreaMetricLorentz

/-!
# Area forms by dimension: when positive areas are exactly one metric's

An area form gives each 2-plane a squared area, quadratic in the plane's bivector; a metric `g`
gives the plane on `u, v` the squared area `gram g u v`. `d` is the dimension of the vector space
that carries both. This module decides, for `d = 2, 3, 4`, whether every positive-definite area
form is the area form of exactly one positive-definite metric. Only `d = 3` passes.

* `areas_metric_existsUnique` (THEOREM, `d = 3`): every positive-definite form `h` in the bivector
  `u × v` is the area form of exactly one positive-definite metric (`AreaMetric.areas_exist_iff`
  gives one, `AreaMetric.metric_of_areas_unique` makes it the only one).
* `two_dim_areas_exist`, `two_dim_posDef_not_unique` (THEOREMS, `d = 2`): the bivector is the
  number `u₀v₁ − u₁v₀`. Every positive area form `c (u₀v₁ − u₁v₀)²` is a positive-definite
  metric's, and uniqueness fails: `diag(2, ½)` and `1` give the same areas
  (`AreaMetricLorentz.two_dim_not_unique`).
* `posAreaQ_posDef`, `posAreaQ_not_metric` (THEOREMS, `d = 4`): `posAreaQ = diag(1, 1, 1, 2, 1, 1)`
  in the coordinates `(b₀₁, b₀₂, b₀₃, b₂₃, b₃₁, b₁₂)` is positive definite and is the area form of
  no symmetric `g`: it fails the closure relation `AreaMetricLorentz.closure_of_metric_areas`.
  The existing `AreaMetricLorentz.nonmetric_example` is indefinite. In `d = 4` uniqueness up to
  sign does hold for nondegenerate metrics (`AreaMetricLorentz.gram_unique`).
* `area_forms_by_dimension` (THEOREM): the three cases together.

READING (`d = 2` a surface element, `d = 3` a spatial slice at a point, `d = 4` spacetime at a point;
areas as link counts, as in `LinkCrofton`): on a spatial slice, a count whose square is a
positive-definite quadratic form in the bivector is the areas of exactly one positive-definite metric; on a
surface element the count fixes only the area element; at a point of spacetime it must also
satisfy closure.
-/

namespace Unification.RegistrationCore.AreaFormDimension

open Matrix
open AreaMetric (areas_exist_iff metric_of_areas_unique)
open AreaMetricLorentz (biv plE axionFree closure_of_metric_areas two_dim_not_unique)

/-- **THEOREM** (in `d = 3` a positive area form is exactly one positive-definite metric's). -/
theorem areas_metric_existsUnique {h : Matrix (Fin 3) (Fin 3) ℝ} (hh : h.PosDef) :
    ∃! g : Matrix (Fin 3) (Fin 3) ℝ, g.PosDef ∧
      ∀ u v, AreaMetric.gram g u v = (u ⨯₃ v) ⬝ᵥ h *ᵥ (u ⨯₃ v) := by
  obtain ⟨g, hg, H⟩ :=
    (areas_exist_iff fun u v => (u ⨯₃ v) ⬝ᵥ h *ᵥ (u ⨯₃ v)).2 ⟨h, hh, fun _ _ => rfl⟩
  exact ⟨g, ⟨hg, fun u v => (H u v).symm⟩, fun g' ⟨hg', H'⟩ =>
    metric_of_areas_unique hg' hg fun u v => (H' u v).trans (H u v)⟩

/-- **THEOREM** (in `d = 2` every positive area form is a positive-definite metric's). The bivector
of `u, v` is the number `u₀v₁ − u₁v₀`, and `diag(c, 1)` gives it the squared area
`c (u₀v₁ − u₁v₀)²`. -/
theorem two_dim_areas_exist {c : ℝ} (hc : 0 < c) : ∃ g : Matrix (Fin 2) (Fin 2) ℝ, g.PosDef ∧
    ∀ u v, AreaMetricLorentz.gram g u v = c * (u 0 * v 1 - u 1 * v 0) ^ 2 :=
  ⟨diagonal ![c, 1], .diagonal fun i => by fin_cases i <;> simp [hc], fun u v => by
    simp [AreaMetricLorentz.gram, dotProduct, mulVec, Fin.sum_univ_two, diagonal_apply]; ring⟩

/-- **THEOREM** (in `d = 2` positive-definite metrics with the same areas need not agree). -/
theorem two_dim_posDef_not_unique :
    ∃ g g' : Matrix (Fin 2) (Fin 2) ℝ, g.PosDef ∧ g'.PosDef ∧ g ≠ g' ∧
      ∀ u v, AreaMetricLorentz.gram g u v = AreaMetricLorentz.gram g' u v :=
  ⟨diagonal ![2, 1 / 2], 1, .diagonal fun i => by fin_cases i <;> norm_num, .one,
    two_dim_not_unique.2.1, two_dim_not_unique.1⟩

/-- The area form `b ↦ b₀₁² + b₀₂² + b₀₃² + 2 b₂₃² + b₃₁² + b₁₂²` on bivectors of `ℝ⁴`: the square
on `eᵢ, eⱼ` gets squared area `1`, except the one on `e₂, e₃`, which gets `2`. -/
def posAreaQ : Matrix (Fin 6) (Fin 6) ℝ := diagonal ![1, 1, 1, 2, 1, 1]

/-- **THEOREM**. `posAreaQ` is positive definite. -/
theorem posAreaQ_posDef : posAreaQ.PosDef := .diagonal fun i => by fin_cases i <;> norm_num

/-- **THEOREM** (in `d = 4` a positive-definite area form need not be a metric's). No symmetric `g`
gives every 2-plane the squared area of `Q = posAreaQ`. As `tr(EQ) = 0`, closure
(`closure_of_metric_areas`) would need `(EQ)² = det g · 1`, but `(EQ)²` has diagonal
`(2, 1, 1, 2, 1, 1)`. -/
theorem posAreaQ_not_metric :
    ¬ ∃ g : Matrix (Fin 4) (Fin 4) ℝ, g.IsSymm ∧
      ∀ u v, AreaMetricLorentz.gram g u v = biv u v ⬝ᵥ posAreaQ *ᵥ biv u v := by
  rintro ⟨g, hg, H⟩
  have hQ : posAreaQ.IsSymm := by simp [posAreaQ, IsSymm]
  have hc := closure_of_metric_areas hQ hg fun u v => (H u v).symm
  have h00 := congrFun (congrFun hc 0) 0
  have h11 := congrFun (congrFun hc 1) 1
  simp [axionFree, posAreaQ, trace, Matrix.mul_apply, Fin.sum_univ_succ, plE, diagonal_apply]
    at h00 h11
  linarith

/-- **THEOREM** (the dimensional distinction). Among `d = 2, 3, 4`, only in `d = 3` is every
positive-definite area form exactly one positive-definite metric's. In `d = 2` two different
positive-definite metrics give the same areas (that every positive form is some metric's is
`two_dim_areas_exist`). In `d = 4` a positive-definite area form is no symmetric metric's. -/
theorem area_forms_by_dimension :
    (∃ g g' : Matrix (Fin 2) (Fin 2) ℝ, g.PosDef ∧ g'.PosDef ∧ g ≠ g' ∧
        ∀ u v, AreaMetricLorentz.gram g u v = AreaMetricLorentz.gram g' u v) ∧
    (∀ h : Matrix (Fin 3) (Fin 3) ℝ, h.PosDef → ∃! g : Matrix (Fin 3) (Fin 3) ℝ, g.PosDef ∧
        ∀ u v, AreaMetric.gram g u v = (u ⨯₃ v) ⬝ᵥ h *ᵥ (u ⨯₃ v)) ∧
    ∃ Q : Matrix (Fin 6) (Fin 6) ℝ, Q.PosDef ∧ ¬ ∃ g : Matrix (Fin 4) (Fin 4) ℝ, g.IsSymm ∧
        ∀ u v, AreaMetricLorentz.gram g u v = biv u v ⬝ᵥ Q *ᵥ biv u v :=
  ⟨two_dim_posDef_not_unique, fun _ hh => areas_metric_existsUnique hh, posAreaQ, posAreaQ_posDef,
    posAreaQ_not_metric⟩

end Unification.RegistrationCore.AreaFormDimension

#print axioms Unification.RegistrationCore.AreaFormDimension.areas_metric_existsUnique
#print axioms Unification.RegistrationCore.AreaFormDimension.two_dim_areas_exist
#print axioms Unification.RegistrationCore.AreaFormDimension.two_dim_posDef_not_unique
#print axioms Unification.RegistrationCore.AreaFormDimension.posAreaQ_posDef
#print axioms Unification.RegistrationCore.AreaFormDimension.posAreaQ_not_metric
#print axioms Unification.RegistrationCore.AreaFormDimension.area_forms_by_dimension
