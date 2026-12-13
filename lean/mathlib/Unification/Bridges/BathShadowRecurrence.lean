import Unification.BathLeak
import Unification.ShadowLeak

/-!
# Recurrence of sampled bath readouts

Along any solution of `ẋ = -i H x` with finite Hermitian `H`, sampled continuous
complex-linear readouts return arbitrarily close in squared norm to their initial value.
For every real time step `Δ`, this return holds at arbitrarily large sample indices:
`BathLeak.bathFlow` acts by a phase on each eigenmode, so its powers give the sampled
solution, to which `ShadowLeak.finite_whole_shadow_recurrence` applies. Orthogonal
projection onto any bath subspace is one such readout.
-/

namespace Unification.Bridges.BathShadowRecurrence

open BathLeak ShadowLeak

variable {n : ℕ} {H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}

private noncomputable def bathStep (hH : H.IsHermitian) (Δ : ℝ) :
    BathState n →L[ℂ] BathState n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => bathFlow hH y Δ
      map_add' := by
        intro y z
        apply hH.eigenvectorBasis.repr.injective
        ext k
        simp only [map_add, PiLp.add_apply, repr_bathFlow, mul_add]
      map_smul' := by
        intro c y
        apply hH.eigenvectorBasis.repr.injective
        ext k
        simp only [map_smul, PiLp.smul_apply, repr_bathFlow, smul_eq_mul, RingHom.id_apply]
        ring }

private theorem bathStep_pow_apply (hH : H.IsHermitian) (Δ : ℝ) (y : BathState n) (j : ℕ) :
    (bathStep hH Δ ^ j) y = bathFlow hH y ((j : ℝ) * Δ) := by
  induction j with
  | zero => simp [bathFlow_zero]
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp, ih]
    change bathFlow hH (bathFlow hH y ((j : ℝ) * Δ)) Δ = _
    apply hH.eigenvectorBasis.repr.injective
    ext k
    rw [repr_bathFlow, repr_bathFlow, repr_bathFlow, ← mul_assoc, ← Complex.exp_add]
    push_cast
    congr 2
    ring

/-- Along any solution of `ẋ = -i H x` with finite Hermitian `H`, for any continuous
complex-linear readout `P`, real step `Δ`, tolerance `ε > 0`, and lower bound `N`, some
sample `j ≥ N` has squared readout norm within `ε` of its value at time zero. -/
theorem sampled_readout_recurrence {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (hH : H.IsHermitian) {x : ℝ → BathState n} (hx : IsBathSolution H x)
    (P : BathState n →L[ℂ] W) (Δ : ℝ) {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ∃ j ≥ N, |‖P (x ((j : ℝ) * Δ))‖ ^ 2 - ‖P (x 0)‖ ^ 2| < ε := by
  have hiso (y : BathState n) : ‖bathStep hH Δ y‖ = ‖y‖ := by
    change ‖bathFlow hH y Δ‖ = ‖y‖
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (bathFlow_norm_sq hH y Δ)
  obtain ⟨j, hj, hret⟩ := finite_whole_shadow_recurrence (bathStep hH Δ) hiso P (x 0) hε N
  rw [bathStep_pow_apply, ← congrFun (hx.eq_bathFlow hH) ((j : ℝ) * Δ)] at hret
  exact ⟨j, hj, hret⟩

/-- Along any solution of `ẋ = -i H x` with finite Hermitian `H`, for any bath subspace `K`
and real step `Δ`, the squared norm of the orthogonal projection onto `K` returns within any
positive tolerance of its initial value at arbitrarily large sample indices. -/
theorem sampled_finiteShadow_recurrence (hH : H.IsHermitian) {x : ℝ → BathState n}
    (hx : IsBathSolution H x) (K : Submodule ℂ (BathState n)) (Δ : ℝ)
    {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ∃ j ≥ N, |‖finiteShadow K (x ((j : ℝ) * Δ))‖ ^ 2 - ‖finiteShadow K (x 0)‖ ^ 2| < ε :=
  sampled_readout_recurrence hH hx (finiteShadow K) Δ hε N

#print axioms bathStep_pow_apply
#print axioms sampled_readout_recurrence
#print axioms sampled_finiteShadow_recurrence

end Unification.Bridges.BathShadowRecurrence
