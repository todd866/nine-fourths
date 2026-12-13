import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Integer characters and annihilators of the unit torus

Integer characters on the finite-dimensional unit torus and their span annihilators.

Reusable mathematical helper module under `Unification.Spine`; for the canonical seven-item
capstone theorem of the repository, see `Unification.Spine.emergent_spacetime`.
-/

namespace Unification.Spine.Torus

open scoped BigOperators

variable {ι : Type*} [Fintype ι]

/-- The integer character with coefficients `k` sums the weighted phases modulo one. -/
noncomputable def χ (k : ι → ℤ) (θ : ι → UnitAddCircle) : UnitAddCircle :=
  ∑ i, k i • θ i

/-- The phases on which every integer character in `L` vanishes. -/
def annihilator (L : Submodule ℤ (ι → ℤ)) : Set (ι → UnitAddCircle) :=
  {θ | ∀ k ∈ L, χ k θ = 0}

/-- A phase annihilates the integer span of a family exactly when it annihilates every row. -/
theorem mem_annihilator_span_range_iff {α : Type*} (v : α → ι → ℤ) (θ : ι → UnitAddCircle) :
    θ ∈ annihilator (Submodule.span ℤ (Set.range v)) ↔ ∀ i, χ (v i) θ = 0 := by
  change Submodule.span ℤ (Set.range v) ≤ LinearMap.ker (Fintype.linearCombination ℤ θ) ↔ _
  rw [Submodule.span_le]
  exact Set.range_subset_iff

#print axioms mem_annihilator_span_range_iff

end Unification.Spine.Torus
