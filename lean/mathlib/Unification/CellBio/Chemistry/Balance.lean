import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Stoichiometric balance with measured exchange

A linear stoichiometric map sends signed reaction extents to changes in
species amounts. After subtracting external exchange, a proposed change
lies in the range exactly when every conserved linear total agrees. This
tests compatibility only. A real solution may violate reaction direction,
nonnegativity, or kinetics. A discrepancy larger than the combined error
of two readings and the exchange measurement rules out compatibility.

**THESIS.** Conserved totals retain the compatibility class while discarding
the particular path of reactions within it.
-/

namespace Unification.CellBio.Chemistry

variable {R S : Type*} [AddCommGroup R] [Module ℝ R] [AddCommGroup S] [Module ℝ S]
variable (ν : R →ₗ[ℝ] S) (mass : S →ₗ[ℝ] ℝ)

/-- The input is net material transferred across the boundary. -/
theorem exchange_balance (balanced : ∀ r, mass (ν r) = 0)
    (x input : S) (r : R) :
    mass (x + input + ν r) = mass x + mass input := by
  rw [map_add, map_add, balanced, add_zero]

theorem compatible_iff (x y input : S) :
    (∃ r, y = x + input + ν r) ↔
      ∀ m : S →ₗ[ℝ] ℝ, (∀ r, m (ν r) = 0) → m y = m x + m input := by
  constructor
  · rintro ⟨r,rfl⟩ m hm
    exact exchange_balance ν m hm x input r
  · intro h
    have hy : y - (x + input) ∈ LinearMap.range ν := by
      apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
      intro m hm
      have hb : ∀ r, m (ν r) = 0 :=
        fun r => (Submodule.mem_dualAnnihilator _).mp hm _ ⟨r,rfl⟩
      rw [map_sub, map_add, h m hb, sub_self]
    obtain ⟨r,hr⟩ := hy
    exact ⟨r, by rw [add_comm (x + input), ← sub_eq_iff_eq_add]; exact hr.symm⟩

theorem residual_bound (balanced : ∀ r, mass (ν r) = 0)
    (x input : S) (r : R) {before after transfer εx εy εu : ℝ}
    (hx : |before - mass x| ≤ εx)
    (hy : |after - mass (x + input + ν r)| ≤ εy)
    (hu : |transfer - mass input| ≤ εu) :
    |after - before - transfer| ≤ εx + εy + εu := by
  rw [exchange_balance ν mass balanced] at hy
  rw [abs_le] at hx hy hu ⊢
  constructor <;> linarith

end Unification.CellBio.Chemistry
