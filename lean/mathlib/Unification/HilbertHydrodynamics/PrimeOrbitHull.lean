import Unification.PrimeOrbitStates
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Norm compactness of the prime orbit closure

For a fixed square-summable state, all independent coordinate rotations
already form a compact set in Hilbert norm. The actual log-frequency orbit
lies inside it. This bound does not require the phases to be independent.
-/

noncomputable section
namespace Unification.PrimeOrbitStates

/-- Every fixed state's orbit has compact closure in the strong topology. -/
theorem orbit_compact (x : State) :
    IsCompact (closure (Set.range (fun t : ℝ => evolve t x))) := by
  let Phases := (n : ℕ) → Metric.sphere (0 : ℂ) ‖x n‖
  have hnorm (z : Phases) (n : ℕ) : ‖(z n : ℂ)‖ = ‖x n‖ :=
    mem_sphere_zero_iff_norm.mp (z n).property
  let pack : Phases → State := fun z => ⟨fun n => (z n : ℂ), by
    apply memℓp_gen
    simpa only [hnorm] using (lp.hasSum_norm (p := 2) (by norm_num) x).summable⟩
  have hsq (y : State) : HasSum (fun n => ‖y n‖ ^ 2) (‖y‖ ^ 2) := by
    simpa using lp.hasSum_norm (p := 2) (by norm_num) y
  have hpack : Continuous pack := by
    refine continuous_iff_continuousAt.mpr fun w => ?_
    -- The squared distances have a common summable majorant independent of the phases.
    have hc : Continuous (fun z : Phases => ‖pack z - pack w‖ ^ 2) := by
      have heq (z : Phases) : ‖pack z - pack w‖ ^ 2 =
          ∑' n, ‖(z n : ℂ) - (w n : ℂ)‖ ^ 2 :=
        (hsq (pack z - pack w)).tsum_eq.symm
      simp_rw [heq]
      refine continuous_tsum (f := fun n (z : Phases) => ‖(z n : ℂ) - (w n : ℂ)‖ ^ 2)
        ?_ ((hsq x).summable.mul_left 4) ?_
      · intro n
        exact (((continuous_apply n).subtype_val.sub continuous_const).norm.pow 2)
      · intro n z
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        calc
          _ ≤ (‖(z n : ℂ)‖ + ‖(w n : ℂ)‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) _
          _ = 4 * ‖x n‖ ^ 2 := by rw [hnorm, hnorm]; ring
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa only [Real.sqrt_sq (norm_nonneg _), sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
      Real.sqrt_zero] using
      hc.sqrt.continuousAt (x := w) |>.tendsto
  have hk := isCompact_range hpack
  refine hk.of_isClosed_subset isClosed_closure (closure_minimal ?_ hk.isClosed)
  rintro _ ⟨t, rfl⟩
  refine ⟨fun n => ⟨rotation t n • x n, mem_sphere_zero_iff_norm.mpr ?_⟩, rfl⟩
  rw [norm_smul, rotation_unit, one_mul]

end Unification.PrimeOrbitStates

#print axioms Unification.PrimeOrbitStates.orbit_compact
