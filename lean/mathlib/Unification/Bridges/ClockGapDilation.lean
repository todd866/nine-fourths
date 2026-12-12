import Unification.ClockScaleComposition
import Unification.ClockRecordScale

/-! # Exact clock gaps characterize the continuous dilation law

The clock record assigns an energy gap to each ratio of positive integer labels.
These gaps are dense in logarithmic coordinates, so their values determine a
continuous rate on all positive scales. Matching every gap is therefore
equivalent to adding rates under dilation and calibrating the rate at two.
-/

namespace Unification.Bridges.ClockGapDilation

open ClockScaleComposition ClockRecordScale

/-- A rate continuous on positive scales adds under dilation and takes the value
`Real.log 2` at two if and only if its value at every ratio of positive integer
labels equals their clock gap. -/
theorem calibrated_dilation_iff_clock_gaps {rate : ℝ → ℝ}
    (hc : ContinuousOn rate (Set.Ioi 0)) :
    (AdditiveUnderDilation rate ∧ rate 2 = Real.log 2) ↔
      ∀ m n : ℕ+, rate ((m : ℝ) / (n : ℝ)) = gap m n := by
  constructor
  · rintro ⟨hm, htwo⟩ m n
    have hunit : rate (Real.exp 1) = 1 := by
      apply (mul_eq_right₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne').mp
      exact (rate_eq_log hc hm (by norm_num : (0 : ℝ) < 2)).symm.trans htwo
    rw [← exp_gap, rate_eq_log hc hm (Real.exp_pos _), hunit, one_mul, Real.log_exp]
  · intro hgaps
    have hcont : Continuous (rate ∘ Real.exp) :=
      hc.comp_continuous Real.continuous_exp (fun t => Real.exp_pos t)
    have heq : rate ∘ Real.exp = id := by
      apply Continuous.ext_on gaps_dense hcont continuous_id
      rintro _ ⟨⟨m, n⟩, rfl⟩
      simpa only [Function.comp_apply, id_eq, exp_gap] using hgaps m n
    have hlog {x : ℝ} (hx : 0 < x) : rate x = Real.log x := by
      simpa only [Function.comp_apply, id_eq, Real.exp_log hx] using congrFun heq (Real.log x)
    refine ⟨?_, hlog (by norm_num)⟩
    intro x y hx hy
    rw [hlog (mul_pos hx hy), hlog hx, hlog hy, Real.log_mul hx.ne' hy.ne']

end Unification.Bridges.ClockGapDilation

#print axioms Unification.Bridges.ClockGapDilation.calibrated_dilation_iff_clock_gaps
