import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Finite precision on a compact observation window

For an operator-norm continuous family with finite-dimensional output,
one unit input is uniformly below any prescribed positive tolerance on
a compact window. It can simultaneously vanish at finitely many specified
sampling times, including times outside the window. The input may depend
on the tolerance, so exact observation of a whole interval can be injective.
-/

namespace HilbertSpine.ShearSector

theorem compact_blind {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hE : ¬ FiniteDimensional ℝ E) (A : ℝ → E →L[ℝ] F) (hA : Continuous A)
    (K : Set ℝ) (hK : IsCompact K) (S : Finset ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : E, ‖x‖ = 1 ∧ (∀ t ∈ S, A t x = 0) ∧ (∀ t ∈ K, ‖A t x‖ < ε) := by
  classical
  obtain ⟨C, _, hC, cover⟩ := (hK.image hA).finite_cover_balls hε
  -- Stack the net centres and the exact sample operators into one linear map.
  let U := C ∪ A '' (↑S : Set ℝ)
  have hU : U.Finite := hC.union (S.finite_toSet.image A)
  let _ := hU.fintype
  let L : E →ₗ[ℝ] (↥U → F) := LinearMap.pi fun B : ↥U => B.val.toLinearMap
  have hL : ¬ Function.Injective L := fun hi => hE (FiniteDimensional.of_injective L hi)
  obtain ⟨y, z, heq, hne⟩ := Function.not_injective_iff.mp hL
  let x := ‖y - z‖⁻¹ • (y - z)
  have hx : ‖x‖ = 1 := by
    unfold x
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))]
  have zero : ∀ B ∈ U, B x = 0 := by
    intro B hB
    have he : B y = B z := congrFun heq ⟨B, hB⟩
    unfold x
    rw [map_smul, map_sub, he, sub_self, smul_zero]
  refine ⟨x, hx, fun t ht => zero _ (Or.inr ⟨t, ht, rfl⟩), ?_⟩
  intro t ht
  obtain ⟨B, hB, hball⟩ := Set.mem_iUnion₂.mp (cover ⟨t, ht, rfl⟩)
  rw [Metric.mem_ball, dist_eq_norm] at hball
  have bound := (A t - B).le_opNorm x
  rw [sub_apply, zero B (Or.inl hB), sub_zero, hx, mul_one] at bound
  exact bound.trans_lt hball

end HilbertSpine.ShearSector

#print axioms HilbertSpine.ShearSector.compact_blind
