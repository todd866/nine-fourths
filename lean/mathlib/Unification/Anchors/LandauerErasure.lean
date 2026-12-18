import Unification.Landauer
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Uniform-bit erasure heat bounds under an assumed ceiling

For uniform-bit erasure, a heat ceiling of `0.74 kT` bounds the excess above `kT · ln 2`
by less than `0.05 kT`. The ceiling is an assumption about heat delivered to the bath.

The 2014 feedback-trap experiment (Phys. Rev. Lett. **113**, 190601,
doi `10.1103/PhysRevLett.113.190601`) reports *mean work* extrapolated to infinite cycle
time. In units of `kT`, the reported full-erasure interval `0.71 ± 0.03` contains `ln 2`,
and the control interval `0.05 ± 0.03` has upper endpoint below `ln 2`. The full-erasure
upper endpoint supplies the numerical value of the assumed heat ceiling.

The model's second-law inequality gives a heat lower bound of `kT · ln 2` for erasure
from a uniform bit to a point mass and a lower bound of zero for unchanged entropy.
The 2012 colloidal-erasure experiment (Nature **483**, 187–189, doi `10.1038/nature10872`)
discusses mean dissipated heat in the limit of long erasure cycles.
-/

namespace Unification.Anchors.LandauerErasure

open Unification.Landauer

/-- Lower endpoint of the full-erasure mean-work interval, in units of `kT`. -/
def erasureLo : ℚ := 0.68

/-- Reported central full-erasure mean work, in units of `kT`. -/
def erasureCenter : ℚ := 0.71

/-- Upper endpoint of the full-erasure mean-work interval, in units of `kT`. -/
def erasureHi : ℚ := 0.74

/-- Reported full-erasure mean-work uncertainty, in units of `kT`. -/
def quotedError : ℚ := 0.03

/-- Lower endpoint of the control mean-work interval, in units of `kT`. -/
def controlLo : ℚ := 0.02

/-- Upper endpoint of the control mean-work interval, in units of `kT`. -/
def controlHi : ℚ := 0.08

/-- The reported full-erasure mean-work interval `[0.68, 0.74]` strictly contains `ln 2`. -/
theorem floor_inside_measured_interval :
    (erasureLo : ℝ) < Real.log 2 ∧ Real.log 2 < (erasureHi : ℝ) := by
  constructor
  · calc (erasureLo : ℝ) = 0.68 := by norm_num [erasureLo]
      _ < 0.6931471803 := by norm_num
      _ < Real.log 2 := Real.log_two_gt_d9
  · calc Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
      _ < 0.74 := by norm_num
      _ = (erasureHi : ℝ) := by norm_num [erasureHi]

/-- The reported central mean work exceeds `ln 2` by less than the quoted error,
in units of `kT`. -/
theorem center_above_floor_within_error :
    Real.log 2 < (erasureCenter : ℝ) ∧ (erasureCenter : ℝ) - Real.log 2 < (quotedError : ℝ) := by
  have hc : (erasureCenter : ℝ) = 0.71 := by norm_num [erasureCenter]
  have he : (quotedError : ℝ) = 0.03 := by norm_num [quotedError]
  have hgt := Real.log_two_gt_d9
  have hlt := Real.log_two_lt_d9
  constructor
  · rw [hc]; linarith
  · rw [hc, he]; linarith

/-- The reported control-work upper endpoint `0.08` lies strictly below the uniform-bit
erasure benchmark `ln 2`, in units of `kT`. -/
theorem control_work_upper_endpoint_lt_log_two : (controlHi : ℝ) < Real.log 2 := by
  calc (controlHi : ℝ) = 0.08 := by norm_num [controlHi]
    _ < 0.6931471803 := by norm_num
    _ < Real.log 2 := Real.log_two_gt_d9

@[deprecated control_work_upper_endpoint_lt_log_two (since := "2026-12-11")]
alias control_below_floor := control_work_upper_endpoint_lt_log_two

/-- When the initial and final Shannon entropies are equal, the Clausius inequality
assumed by `ThermodynamicProcess` gives nonnegative heat delivered to the bath. -/
theorem heat_nonneg_of_entropy_eq {Ω : Type*} [Fintype Ω] {bath : ThermalBath}
    (proc : ThermodynamicProcess (Ω := Ω) bath)
    (hsame : shannonEntropy proc.initial = shannonEntropy proc.final) : 0 ≤ proc.heat := by
  simpa only [hsame, sub_self, mul_zero] using heat_ge_of_second_law proc

/-- If the initial and final distributions coincide, the second-law inequality gives
`0 ≤ proc.heat`. -/
theorem heat_nonneg_of_initial_eq_final {Ω : Type*} [Fintype Ω]
    {bath : ThermalBath} (proc : ThermodynamicProcess (Ω := Ω) bath)
    (hsame : proc.initial = proc.final) : 0 ≤ proc.heat := by
  exact heat_nonneg_of_entropy_eq proc (congrArg shannonEntropy hsame)

@[deprecated heat_nonneg_of_initial_eq_final (since := "2026-12-11")]
alias control_consistent_with_zero_floor := heat_nonneg_of_initial_eq_final

/-- The gap between the numerical ceiling and the uniform-bit floor is less than `0.05 kT`. -/
theorem ceiling_sub_floor_lt (bath : ThermalBath) :
    (erasureHi : ℝ) * bath.kT - bath.kT * Real.log 2 < 0.05 * bath.kT := by
  have hgap : (erasureHi : ℝ) - Real.log 2 < 0.05 := by
    have hhi : (erasureHi : ℝ) = 0.74 := by norm_num [erasureHi]
    linarith [Real.log_two_gt_d9]
  simpa only [sub_mul, mul_comm (Real.log 2)] using mul_lt_mul_of_pos_right hgap bath.kT_pos

/-- For uniform-bit erasure, assume heat is at most `0.74 kT`, using the reported
mean-work upper endpoint as the ceiling. Heat is then at least `kT · ln 2`, and its excess
above that floor is less than `0.05 kT`. -/
theorem heat_excess_lt_of_assumed_ceiling {bath : ThermalBath}
    (proc : ThermodynamicProcess (Ω := Bool) bath) (b₀ : Bool)
    (hinit : proc.initial = ProbDist.uniformBit)
    (hfinal : proc.final = ProbDist.pointMass b₀)
    (hceil : proc.heat ≤ (erasureHi : ℝ) * bath.kT) :
    bath.kT * Real.log 2 ≤ proc.heat ∧
      proc.heat - bath.kT * Real.log 2 < 0.05 * bath.kT := by
  exact ⟨landauer_bit_erasure proc b₀ hinit hfinal,
    lt_of_le_of_lt (sub_le_sub_right hceil _) (ceiling_sub_floor_lt bath)⟩

@[deprecated heat_excess_lt_of_assumed_ceiling (since := "2026-12-11")]
alias measured_heat_window := heat_excess_lt_of_assumed_ceiling

end Unification.Anchors.LandauerErasure

#print axioms Unification.Anchors.LandauerErasure.floor_inside_measured_interval
#print axioms Unification.Anchors.LandauerErasure.center_above_floor_within_error
#print axioms Unification.Anchors.LandauerErasure.control_work_upper_endpoint_lt_log_two
#print axioms Unification.Anchors.LandauerErasure.heat_nonneg_of_initial_eq_final
#print axioms Unification.Anchors.LandauerErasure.heat_excess_lt_of_assumed_ceiling
#print axioms Unification.Anchors.LandauerErasure.heat_nonneg_of_entropy_eq
#print axioms Unification.Anchors.LandauerErasure.ceiling_sub_floor_lt
