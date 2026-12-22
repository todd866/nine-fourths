import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.Order.Star.Real

/-!
# The metric from the areas it gives: the algebraic core at a point

Step 3 of section R. If area is a count of exchange links, the spatial metric is the one whose
areas are those counts. This module proves the algebraic core at one point, in three dimensions:
a positive-definite form is determined by the areas it gives to all parallelograms, and an area
function comes from such a form exactly when its square is a positive-definite quadratic form in
the bivector `u × v`.

* `gram g u v = (u·g u)(v·g v) − (u·g v)²`, the squared area of the parallelogram on `u, v`.
* `gram_eq_adjugate` (THEOREM): for symmetric `g`, `gram g u v = (u × v)·adj(g)(u × v)`.
* `quadForm_ext` (THEOREM): a symmetric form is determined by its values on cross products.
* `metric_of_areas_unique` (THEOREM, uniqueness): two positive-definite forms that give every
  parallelogram the same area are equal.
* `areas_exist_iff` (THEOREM, existence condition): a function `A` of pairs of vectors is the
  squared area function of a positive-definite form exactly when `A u v = (u × v)·h(u × v)` for a
  positive-definite `h`. In three dimensions every such `h` arises (`g = adj(h)/√det h`), so the
  only condition is that the squared area be a positive quadratic form in the bivector.
* `cubic_link_area_not_metric` (THEOREM, the condition is a genuine constraint): the link count of
  the cubic exchange lattice through a flat parallelogram, `|x₀| + |x₁| + |x₂|` for bivector
  `x = u × v` (links along `eᵢ` cross with density `|xᵢ|`; this density is the reading, not a
  lattice count proved here), is not the area function of any positive-definite form.

So "the spatial metric is the one whose areas count exchange links" is a definition when the link
counts satisfy the condition of `areas_exist_iff`, and it is unique. The exchange graph of
section P's `Local` exchange on `ℤ^D` fails it; a graph whose link density through a surface is a
quadratic function of the surface's bivector at large scale passes it. COMPARISON (standard, not
used): in dimension `≥ 4` the squared areas of 2-planes form an area metric with more components
than a metric (21 against 10 in four dimensions), so there the condition has further content.
-/

namespace Unification.RegistrationCore.AreaMetric

open Matrix

/-- The squared area of the parallelogram on `u, v` for the form `g` (the Gram determinant). -/
def gram (g : Matrix (Fin 3) (Fin 3) ℝ) (u v : Fin 3 → ℝ) : ℝ :=
  (u ⬝ᵥ g *ᵥ u) * (v ⬝ᵥ g *ᵥ v) - (u ⬝ᵥ g *ᵥ v) ^ 2

/-- **THEOREM**. Entries of a symmetric matrix. -/
theorem symm_entry {g : Matrix (Fin 3) (Fin 3) ℝ} (hg : g.IsSymm) (i j : Fin 3) :
    g j i = g i j := by
  have := congrFun (congrFun hg i) j
  simpa [transpose_apply] using this

/-- **THEOREM** (the squared area is a quadratic form in the bivector). For symmetric `g`,
`gram g u v = (u × v)·adj(g)(u × v)`. -/
theorem gram_eq_adjugate {g : Matrix (Fin 3) (Fin 3) ℝ} (hg : g.IsSymm) (u v : Fin 3 → ℝ) :
    gram g u v = (u ⨯₃ v) ⬝ᵥ (adjugate g *ᵥ (u ⨯₃ v)) := by
  have h10 := symm_entry hg 0 1
  have h20 := symm_entry hg 0 2
  have h21 := symm_entry hg 1 2
  simp [gram, adjugate_fin_three, cross_apply, dotProduct, mulVec, Fin.sum_univ_three, h10, h20,
    h21]
  ring

/-- **THEOREM**. The adjugate of a symmetric matrix is symmetric. -/
theorem adjugate_isSymm {g : Matrix (Fin 3) (Fin 3) ℝ} (hg : g.IsSymm) : (adjugate g).IsSymm := by
  unfold IsSymm; rw [adjugate_transpose, hg]

/-- **THEOREM** (a symmetric form is determined by its values on cross products). -/
theorem quadForm_ext {h h' : Matrix (Fin 3) (Fin 3) ℝ} (hs : h.IsSymm) (hs' : h'.IsSymm)
    (H : ∀ u v : Fin 3 → ℝ, (u ⨯₃ v) ⬝ᵥ (h *ᵥ (u ⨯₃ v)) = (u ⨯₃ v) ⬝ᵥ (h' *ᵥ (u ⨯₃ v))) :
    h = h' := by
  have e := fun u v => H u v
  have q : ∀ x : Fin 3 → ℝ, (∃ u v, u ⨯₃ v = x) → x ⬝ᵥ (h *ᵥ x) = x ⬝ᵥ (h' *ᵥ x) := by
    rintro x ⟨u, v, rfl⟩; exact e u v
  have ev : ∀ a b c : ℝ, (![a, b, c] : Fin 3 → ℝ) ⬝ᵥ (h *ᵥ ![a, b, c]) =
      a * a * h 0 0 + b * b * h 1 1 + c * c * h 2 2 + a * b * (h 0 1 + h 1 0) +
        a * c * (h 0 2 + h 2 0) + b * c * (h 1 2 + h 2 1) := by
    intro a b c
    simp [dotProduct, mulVec, Fin.sum_univ_three]
    ring
  have ev' : ∀ a b c : ℝ, (![a, b, c] : Fin 3 → ℝ) ⬝ᵥ (h' *ᵥ ![a, b, c]) =
      a * a * h' 0 0 + b * b * h' 1 1 + c * c * h' 2 2 + a * b * (h' 0 1 + h' 1 0) +
        a * c * (h' 0 2 + h' 2 0) + b * c * (h' 1 2 + h' 2 1) := by
    intro a b c
    simp [dotProduct, mulVec, Fin.sum_univ_three]
    ring
  have cr : ∀ u v : Fin 3 → ℝ, u ⨯₃ v =
      ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0] := cross_apply
  have val : ∀ a b c : ℝ, (∃ u v, u ⨯₃ v = ![a, b, c]) →
      a * a * h 0 0 + b * b * h 1 1 + c * c * h 2 2 + a * b * (h 0 1 + h 1 0) +
        a * c * (h 0 2 + h 2 0) + b * c * (h 1 2 + h 2 1) =
      a * a * h' 0 0 + b * b * h' 1 1 + c * c * h' 2 2 + a * b * (h' 0 1 + h' 1 0) +
        a * c * (h' 0 2 + h' 2 0) + b * c * (h' 1 2 + h' 2 1) := by
    intro a b c hx; rw [← ev, ← ev']; exact q _ hx
  have w : ∀ u v : Fin 3 → ℝ, ∃ u' v', u' ⨯₃ v' =
      ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0] :=
    fun u v => ⟨u, v, cr u v⟩
  -- e₀ = e₁ × e₂, e₁ = e₂ × e₀, e₂ = e₀ × e₁, e₀+e₁ = e₂ × (e₀ − e₁), e₀+e₂ = e₁ × (e₂ − e₀),
  -- e₁+e₂ = e₀ × (e₁ − e₂)
  have v0 := val 1 0 0 (by simpa using w ![0, 1, 0] ![0, 0, 1])
  have v1 := val 0 1 0 (by simpa using w ![0, 0, 1] ![1, 0, 0])
  have v2 := val 0 0 1 (by simpa using w ![1, 0, 0] ![0, 1, 0])
  have v01 := val 1 1 0 (by simpa using w ![0, 0, 1] ![1, -1, 0])
  have v02 := val 1 0 1 (by simpa using w ![0, 1, 0] ![-1, 0, 1])
  have v12 := val 0 1 1 (by simpa using w ![1, 0, 0] ![0, 1, -1])
  have s10 := symm_entry hs 0 1; have s20 := symm_entry hs 0 2; have s21 := symm_entry hs 1 2
  have t10 := symm_entry hs' 0 1; have t20 := symm_entry hs' 0 2; have t21 := symm_entry hs' 1 2
  norm_num at v0 v1 v2 v01 v02 v12
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> linarith

/-- **THEOREM** (uniqueness: a metric is determined by its areas). Two positive-definite forms on a
three-dimensional space that give every parallelogram the same area are equal. -/
theorem metric_of_areas_unique {g g' : Matrix (Fin 3) (Fin 3) ℝ} (hg : g.PosDef) (hg' : g'.PosDef)
    (H : ∀ u v, gram g u v = gram g' u v) : g = g' := by
  have sg : g.IsSymm := by simpa [IsSymm, IsHermitian] using hg.1
  have sg' : g'.IsSymm := by simpa [IsSymm, IsHermitian] using hg'.1
  have hadj : adjugate g = adjugate g' :=
    quadForm_ext (adjugate_isSymm sg) (adjugate_isSymm sg') fun u v => by
      rw [← gram_eq_adjugate sg, ← gram_eq_adjugate sg']; exact H u v
  have hd : g.det ^ 2 = g'.det ^ 2 := by
    have := congrArg det hadj
    simpa [det_adjugate] using this
  have dpos := hg.det_pos
  have dpos' := hg'.det_pos
  have hdet : g.det = g'.det := by nlinarith
  have := congrArg adjugate hadj
  rw [adjugate_adjugate g (by simp), adjugate_adjugate g' (by simp)] at this
  norm_num at this
  rw [hdet] at this
  exact smul_right_injective _ dpos'.ne' this

/-- **THEOREM**. The adjugate of a positive-definite `3 × 3` form is positive definite. -/
theorem adjugate_posDef {h : Matrix (Fin 3) (Fin 3) ℝ} (hh : h.PosDef) : (adjugate h).PosDef := by
  have hu : IsUnit h.det := (hh.det_pos).ne'.isUnit
  have e : adjugate h = h.det • h⁻¹ := by
    rw [inv_def, smul_smul, Ring.mul_inverse_cancel _ hu, one_smul]
  rw [e]
  exact hh.inv.smul hh.det_pos

/-- **THEOREM** (the existence condition). A function `A` of pairs of vectors in three dimensions
is the squared area function of a positive-definite form exactly when it is a positive-definite
quadratic form in the bivector: `A u v = (u × v)·h(u × v)` with `h` positive definite. -/
theorem areas_exist_iff (A : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) :
    (∃ g : Matrix (Fin 3) (Fin 3) ℝ, g.PosDef ∧ ∀ u v, A u v = gram g u v) ↔
      ∃ h : Matrix (Fin 3) (Fin 3) ℝ, h.PosDef ∧
        ∀ u v, A u v = (u ⨯₃ v) ⬝ᵥ (h *ᵥ (u ⨯₃ v)) := by
  constructor
  · rintro ⟨g, hg, hA⟩
    have sg : g.IsSymm := by simpa [IsSymm, IsHermitian] using hg.1
    exact ⟨adjugate g, adjugate_posDef hg, fun u v => by rw [hA, gram_eq_adjugate sg]⟩
  · rintro ⟨h, hh, hA⟩
    have dpos := hh.det_pos
    set s := Real.sqrt h.det
    have spos : 0 < s := Real.sqrt_pos.2 dpos
    have s2 : s ^ 2 = h.det := Real.sq_sqrt dpos.le
    refine ⟨(1 / s) • adjugate h, (adjugate_posDef hh).smul (by positivity), fun u v => ?_⟩
    have sg : ((1 / s) • adjugate h).IsSymm := by
      have := (adjugate_posDef hh).1
      have hs : (adjugate h).IsSymm := by simpa [IsSymm, IsHermitian] using this
      unfold IsSymm at hs ⊢; rw [transpose_smul, hs]
    rw [hA, gram_eq_adjugate sg, adjugate_smul, adjugate_adjugate h (by simp)]
    simp only [Fintype.card_fin, smul_smul]
    have e2 : (1 / s) ^ (3 - 1) * h.det ^ (3 - 2) = 1 := by
      rw [show (3 - 1 : ℕ) = 2 from rfl, show (3 - 2 : ℕ) = 1 from rfl, pow_one, div_pow, one_pow,
        s2, one_div, inv_mul_cancel₀ dpos.ne']
    rw [e2, one_smul]

/-- The link count of the cubic exchange lattice through a flat parallelogram with bivector `x`:
links along `eᵢ` cross it with density `|xᵢ|`. (The density is the reading; this is its
definition here.) -/
def cubicLinkArea (x : Fin 3 → ℝ) : ℝ := |x 0| + |x 1| + |x 2|

/-- **THEOREM** (the cubic lattice's link area is not a metric's). No positive-definite form gives
every parallelogram the cubic link count as its area. -/
theorem cubic_link_area_not_metric :
    ¬ ∃ g : Matrix (Fin 3) (Fin 3) ℝ, g.PosDef ∧
      ∀ u v, gram g u v = cubicLinkArea (u ⨯₃ v) ^ 2 := by
  rintro ⟨g, hg, hA⟩
  have sg : g.IsSymm := by simpa [IsSymm, IsHermitian] using hg.1
  set h := adjugate g
  have hs : h.IsSymm := adjugate_isSymm sg
  have key : ∀ u v : Fin 3 → ℝ,
      (u ⨯₃ v) ⬝ᵥ (h *ᵥ (u ⨯₃ v)) = cubicLinkArea (u ⨯₃ v) ^ 2 := fun u v => by
    rw [← gram_eq_adjugate sg]; exact hA u v
  have ev : ∀ u v : Fin 3 → ℝ, (u ⨯₃ v) ⬝ᵥ (h *ᵥ (u ⨯₃ v)) =
      (u 1 * v 2 - u 2 * v 1) * (u 1 * v 2 - u 2 * v 1) * h 0 0 +
        (u 2 * v 0 - u 0 * v 2) * (u 2 * v 0 - u 0 * v 2) * h 1 1 +
        (u 0 * v 1 - u 1 * v 0) * (u 0 * v 1 - u 1 * v 0) * h 2 2 +
        (u 1 * v 2 - u 2 * v 1) * (u 2 * v 0 - u 0 * v 2) * (h 0 1 + h 1 0) +
        (u 1 * v 2 - u 2 * v 1) * (u 0 * v 1 - u 1 * v 0) * (h 0 2 + h 2 0) +
        (u 2 * v 0 - u 0 * v 2) * (u 0 * v 1 - u 1 * v 0) * (h 1 2 + h 2 1) := by
    intro u v
    simp [cross_apply, dotProduct, mulVec, Fin.sum_univ_three]
    ring
  -- e₀ = e₁ × e₂, e₁ = e₂ × e₀, e₀ + e₁ = e₂ × (e₀ − e₁), e₀ − e₁ = e₂ × (−e₀ − e₁)
  have k0 := key ![0, 1, 0] ![0, 0, 1]
  have k1 := key ![0, 0, 1] ![1, 0, 0]
  have kp := key ![0, 0, 1] ![1, -1, 0]
  have km := key ![0, 0, 1] ![-1, -1, 0]
  rw [ev] at k0 k1 kp km
  simp only [cubicLinkArea, cross_apply] at k0 k1 kp km
  norm_num at k0 k1 kp km
  linarith

end Unification.RegistrationCore.AreaMetric

#print axioms Unification.RegistrationCore.AreaMetric.symm_entry
#print axioms Unification.RegistrationCore.AreaMetric.gram_eq_adjugate
#print axioms Unification.RegistrationCore.AreaMetric.adjugate_isSymm
#print axioms Unification.RegistrationCore.AreaMetric.quadForm_ext
#print axioms Unification.RegistrationCore.AreaMetric.metric_of_areas_unique
#print axioms Unification.RegistrationCore.AreaMetric.adjugate_posDef
#print axioms Unification.RegistrationCore.AreaMetric.areas_exist_iff
#print axioms Unification.RegistrationCore.AreaMetric.cubic_link_area_not_metric
