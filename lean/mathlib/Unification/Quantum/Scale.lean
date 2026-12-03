import Whole.RecordMatch
import Unification.Quantum.Dynamics

/-!
# The matrix side that fits a K41 record

We can choose the side of the Weyl truncation to equal the largest matrix side
admitted by the library's record restriction. The K41 channel count then takes
this family to its Poisson limit. This choice compares two finite models. The
numerical value of the matrix multiplication exponent enters only in the final,
conditional rate statement.
-/

namespace Unification.Quantum

open Filter Topology Whole

/-- The nine-fourths channel growth eventually accommodates every finite matrix side. -/
theorem record_side_tendsto (c : ℝ) (hc : 0 < c) :
    Tendsto (fun R => maximalRecordSide (k41Cutoff c R)) atTop atTop := by
  have logs := Real.tendsto_log_atTop.num (by norm_num : (0:ℝ) < 9/4)
    (k41_channel_exponents c hc).1
  have channels : Tendsto (fun R => retainedCount (k41Cutoff c R)) atTop atTop := by
    apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
    exact tendsto_atTop_mono (fun R => Real.log_le_self (Nat.cast_nonneg _)) logs
  apply tendsto_atTop.mpr
  intro n
  filter_upwards [channels.eventually_ge_atTop (recordMatrixRank n)] with R fits
  exact (maximalRecordSide_greatest _).2
    (record_restriction_trans ((record_rank_le_iff _ _).mp fits) (record_finite_bounds _).1)

/-- At that side, the dimensionless deformation vanishes and each fixed sine-bracket
coefficient converges to the Poisson coefficient. No tensor-rank exponent is required. -/
theorem record_side_classical_limit (c : ℝ) (hc : 0 < c) (d : ℤ) :
    let N := fun R => maximalRecordSide (k41Cutoff c R)
    Tendsto (fun R => hbar (N R)) atTop (𝓝 0) ∧
      Tendsto (fun R => 2 * Real.sin (Real.pi * d / N R) / hbar (N R)) atTop (𝓝 (d : ℝ)) := by
  intro N
  exact ⟨(tendsto_const_div_atTop_nhds_zero_nat (2 * Real.pi)).comp (record_side_tendsto c hc),
    (poisson_coefficient_limit d).comp (record_side_tendsto c hc)⟩

/-- If the real multiplication-rank exponent equals 9/4, the deformation at the
largest admissible side has logarithmic slope −1 against Reynolds number. -/
theorem hbar_record_side_exponent (c : ℝ) (hc : 0 < c)
    (exponent : Tendsto (fun n : ℕ => Real.log (recordMatrixRank n) / Real.log n)
      atTop (𝓝 (9/4 : ℝ))) :
    Tendsto (fun R => Real.log (hbar (maximalRecordSide (k41Cutoff c R))) / Real.log R)
      atTop (𝓝 (-1 : ℝ)) := by
  have small : Tendsto (fun R => Real.log (2 * Real.pi) / Real.log R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  apply Tendsto.congr' _ (by simpa using small.sub (record_side_nine_fourths c hc exponent))
  filter_upwards [(record_side_tendsto c hc).eventually_gt_atTop 0] with R h
  rw [hbar, Real.log_div (by positivity) (by exact_mod_cast h.ne'), sub_div]

end Unification.Quantum

#print axioms Unification.Quantum.record_side_tendsto
#print axioms Unification.Quantum.record_side_classical_limit
#print axioms Unification.Quantum.hbar_record_side_exponent
