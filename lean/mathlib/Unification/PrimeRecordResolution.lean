import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-! # Relative resolution of the Chebyshev prime record

Schoenfeld's explicit estimate supplies the analytic input. Squaring its relative
error envelope gives a sufficient scale for any requested tolerance.
-/

namespace Unification.PrimeRecordResolution

open Filter
open scoped Topology

/-- Schoenfeld's strict estimate for Mathlib's weighted prime-power count. -/
def SchoenfeldBound : Prop :=
  ∀ x : ℝ, 73.2 ≤ x →
    |Chebyshev.psi x - x| < Real.sqrt x * Real.log x ^ 2 / (8 * Real.pi)

/-- Dividing by the observation scale converts the absolute bound to relative error. -/
theorem relative_error_lt (h : SchoenfeldBound) {x : ℝ} (hx : 73.2 ≤ x) :
    |(Chebyshev.psi x - x) / x| < Real.log x ^ 2 / Real.sqrt x / (8 * Real.pi) := by
  have hx' : 0 < x := by linarith
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx'
  rw [abs_div, abs_of_pos hx']
  calc
    _ < (Real.sqrt x * Real.log x ^ 2 / (8 * Real.pi)) / x :=
      div_lt_div_of_pos_right (h x hx) hx'
    _ = _ := by
      conv_lhs => arg 2; rw [← Real.sq_sqrt hx'.le]
      field_simp

/-- The scale condition retains the fourth power of the logarithm as well as the
inverse square of the tolerance. Its equivalence concerns the explicit envelope. -/
theorem envelope_le_iff_scale {x δ : ℝ} (hx : 0 < x) (hδ : 0 < δ) :
    Real.log x ^ 2 / Real.sqrt x / (8 * Real.pi) ≤ δ ↔
      Real.log x ^ 4 / (8 * Real.pi * δ) ^ 2 ≤ x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have hc : 0 < 8 * Real.pi := by positivity
  have hd : 0 < 8 * Real.pi * δ := mul_pos hc hδ
  have hsq : (Real.log x ^ 2 / (8 * Real.pi * δ)) ^ 2 =
      Real.log x ^ 4 / (8 * Real.pi * δ) ^ 2 := by ring
  rw [← hsq, ← Real.le_sqrt (by positivity) hx.le, div_le_iff₀ hd,
    div_le_iff₀ hc, div_le_iff₀ hs]
  ring_nf

/-- A sufficient condition for relative error strictly below the requested tolerance. -/
theorem relative_error_lt_of_scale (h : SchoenfeldBound) {x δ : ℝ}
    (hx : 73.2 ≤ x) (hδ : 0 < δ)
    (hscale : Real.log x ^ 4 / (8 * Real.pi * δ) ^ 2 ≤ x) :
    |(Chebyshev.psi x - x) / x| < δ :=
  (relative_error_lt h hx).trans_le ((envelope_le_iff_scale (by linarith) hδ).2 hscale)

/-- The logarithm-squared relative error envelope tends to zero at large scales. -/
theorem relative_error_tendsto_zero (h : SchoenfeldBound) :
    Tendsto (fun x : ℝ => (Chebyshev.psi x - x) / x) atTop (𝓝 0) := by
  have hratio : Tendsto (fun x : ℝ => Real.log x ^ 2 / Real.sqrt x) atTop (𝓝 0) := by
    simpa only [Real.rpow_two, Real.sqrt_eq_rpow] using
      (isLittleO_log_rpow_rpow_atTop 2 (show 0 < (1 / 2 : ℝ) by norm_num)).tendsto_div_nhds_zero
  have henv := hratio.div_const (8 * Real.pi)
  rw [zero_div] at henv
  apply squeeze_zero_norm' _ henv
  filter_upwards [eventually_ge_atTop (73.2 : ℝ)] with x hx
  simpa only [Real.norm_eq_abs] using (relative_error_lt h hx).le

end Unification.PrimeRecordResolution

#print axioms Unification.PrimeRecordResolution.relative_error_lt
#print axioms Unification.PrimeRecordResolution.envelope_le_iff_scale
#print axioms Unification.PrimeRecordResolution.relative_error_lt_of_scale
#print axioms Unification.PrimeRecordResolution.relative_error_tendsto_zero
