import Unification.Landauer
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# An assumed heat ceiling from a measured erasure work, against the Landauer floor

A published measurement of the work of erasure enters as explicit rational
intervals. Data are never asserted as theorems.

* Y. Jun, M. Gavrilov and J. Bechhoefer, *High-Precision Test of Landauer's
  Principle in a Feedback Trap*, Phys. Rev. Lett. **113**, 190601 (2014), doi
  `10.1103/PhysRevLett.113.190601` (Crossref: title, authors, volume and
  article number as quoted). A colloidal particle in a feedback-trap
  double-well potential holds one bit. Extrapolated to infinite cycle time,
  the reported mean work, in units of `kT`, is:

  * full erasure: `0.71 ± 0.03`, entering here as the rational interval
    `[0.68, 0.74]`;
  * the no-erasure control: `0.05 ± 0.03`, entering here as `[0.02, 0.08]`.

* A. Bérut, A. Arakelyan, A. Petrosyan, S. Ciliberto et al., *Experimental
  verification of Landauer's principle linking information and thermodynamics*,
  Nature **483**, 187–189 (2012), doi `10.1038/nature10872` (Crossref: title,
  authors, volume and pages as quoted). Its abstract states that the mean
  dissipated heat saturates the Landauer bound from above in the limit of long
  erasure cycles. It quotes no numeric interval, so no number from it enters.

The hub is `Unification.Landauer`. Its only physical field is the Clausius
second-law inequality, and `landauer_bit_erasure` gives the floor `kT · ln 2`
for erasing a uniform bit. Mathlib's `Real.log_two_gt_d9` and
`Real.log_two_lt_d9` bound `ln 2`.

**The observable.** The source measures mean work. The hub bounds `proc.heat`,
the heat a process delivers to the bath. Nothing in the library identifies the
two. So `0.74 kT` is not a measured heat. It is the size of a ceiling that the
theorem below assumes on `proc.heat`, taken from the upper end of the measured
work interval.

**One CONDITIONAL theorem.** `measured_heat_window` takes that assumed ceiling
`proc.heat ≤ 0.74 kT` as a hypothesis. No hub theorem consumes it:
`landauer_bit_erasure` takes only the initial and final distributions. For any
erasure of a uniform bit in the library's model whose heat respects the assumed
ceiling, the proved floor and the assumed ceiling together confine the heat to
`[kT · ln 2, 0.74 kT]`, a window narrower than `0.05 kT`. The first conjunct is
the hub's floor and uses neither the ceiling nor any other datum.

**The rest is ILLUSTRATION.** `floor_inside_measured_interval`,
`center_above_floor_within_error` and `control_below_floor` compare the printed
intervals with the constant `ln 2`. `control_consistent_with_zero_floor` is the
hub's heat bound for a process whose distribution does not change. None of
those four takes a measured value as a hypothesis, of a hub theorem or of its
own.

**Reading the numbers.** The measured full-erasure interval contains the floor
`ln 2 ≈ 0.6931`: its central value is above the floor by less than the quoted
`0.03`, and its lower part is below it. The control interval lies entirely
below the floor. The library proves the floor only for a process that drops
entropy, and proves the floor `0` for one that does not. That is the same
split the two measurements show.

**What this anchor does not show.** It does not show that every record-writing
event in nature pays this price, that the trap is any structure of the
library, or that the measured mean work is the hub's `heat`. It is not a test
of any ontology, and it fixes no number that standard
physics leaves free.
-/

namespace Unification.Anchors.LandauerErasure

open Unification.Landauer

/-- Lower endpoint of the measured full-erasure interval: `0.71 − 0.03`, in
units of `kT`. -/
def erasureLo : ℚ := 0.68

/-- Measured central value of the full erasure, in units of `kT`. -/
def erasureCenter : ℚ := 0.71

/-- Upper endpoint of the measured full-erasure interval: `0.71 + 0.03`, in
units of `kT`. -/
def erasureHi : ℚ := 0.74

/-- Quoted error on the full-erasure mean, in units of `kT`. -/
def quotedError : ℚ := 0.03

/-- Lower endpoint of the measured control interval: `0.05 − 0.03`. -/
def controlLo : ℚ := 0.02

/-- Upper endpoint of the measured control interval: `0.05 + 0.03`. -/
def controlHi : ℚ := 0.08

/-- ILLUSTRATION. The floor `ln 2` lies strictly inside the measured
full-erasure interval `[0.68, 0.74]`. No hub theorem is applied. -/
theorem floor_inside_measured_interval :
    (erasureLo : ℝ) < Real.log 2 ∧ Real.log 2 < (erasureHi : ℝ) := by
  constructor
  · calc (erasureLo : ℝ) = 0.68 := by norm_num [erasureLo]
      _ < 0.6931471803 := by norm_num
      _ < Real.log 2 := Real.log_two_gt_d9
  · calc Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
      _ < 0.74 := by norm_num
      _ = (erasureHi : ℝ) := by norm_num [erasureHi]

/-- ILLUSTRATION. The measured central value is strictly above the floor `ln 2`
and within the quoted error of it. No hub theorem is applied. -/
theorem center_above_floor_within_error :
    Real.log 2 < (erasureCenter : ℝ) ∧ (erasureCenter : ℝ) - Real.log 2 < (quotedError : ℝ) := by
  have hc : (erasureCenter : ℝ) = 0.71 := by norm_num [erasureCenter]
  have he : (quotedError : ℝ) = 0.03 := by norm_num [quotedError]
  have hgt := Real.log_two_gt_d9
  have hlt := Real.log_two_lt_d9
  constructor
  · rw [hc]; linarith
  · rw [hc, he]; linarith

/-- ILLUSTRATION. The measured control interval lies strictly below the floor
`ln 2`. No hub theorem is applied. -/
theorem control_below_floor : (controlHi : ℝ) < Real.log 2 := by
  calc (controlHi : ℝ) = 0.08 := by norm_num [controlHi]
    _ < 0.6931471803 := by norm_num
    _ < Real.log 2 := Real.log_two_gt_d9

/-- ILLUSTRATION. A process whose final distribution equals its initial one has
proved heat floor `0`, not `kT · ln 2`. Hub theorem: `heat_ge_of_second_law`.
No measured value is a hypothesis here, of a hub theorem or of this one. -/
theorem control_consistent_with_zero_floor {Ω : Type*} [Fintype Ω]
    {bath : ThermalBath} (proc : ThermodynamicProcess (Ω := Ω) bath)
    (hsame : proc.initial = proc.final) : 0 ≤ proc.heat := by
  have h := heat_ge_of_second_law proc
  rw [hsame, sub_self, mul_zero] at h
  exact h

/-- CONDITIONAL. `hceil` is an assumed ceiling on the hub's `proc.heat`, sized
by the upper end `0.74 kT` of the measured mean-work interval. The source
measures work, and the identification with `proc.heat` is not made here. Any
erasure of a uniform bit in the library's model whose heat respects that assumed
ceiling is confined by the proved floor and the assumed ceiling to a window
narrower than `0.05 kT`. Hub theorem: `landauer_bit_erasure`, which takes only
`proc`, `b₀`, `hinit` and `hfinal`, consumes no datum, and gives the first
conjunct. The second conjunct compares that floor with the assumed ceiling,
using Mathlib's bound on `ln 2`. -/
theorem measured_heat_window {bath : ThermalBath}
    (proc : ThermodynamicProcess (Ω := Bool) bath) (b₀ : Bool)
    (hinit : proc.initial = ProbDist.uniformBit)
    (hfinal : proc.final = ProbDist.pointMass b₀)
    (hceil : proc.heat ≤ (erasureHi : ℝ) * bath.kT) :
    bath.kT * Real.log 2 ≤ proc.heat ∧
      proc.heat - bath.kT * Real.log 2 < 0.05 * bath.kT := by
  have hfloor := landauer_bit_erasure proc b₀ hinit hfinal
  refine ⟨hfloor, ?_⟩
  have hkT := bath.kT_pos
  have hgt := Real.log_two_gt_d9
  have hhi : (erasureHi : ℝ) = 0.74 := by norm_num [erasureHi]
  nlinarith

end Unification.Anchors.LandauerErasure

#print axioms Unification.Anchors.LandauerErasure.floor_inside_measured_interval
#print axioms Unification.Anchors.LandauerErasure.center_above_floor_within_error
#print axioms Unification.Anchors.LandauerErasure.control_below_floor
#print axioms Unification.Anchors.LandauerErasure.control_consistent_with_zero_floor
#print axioms Unification.Anchors.LandauerErasure.measured_heat_window
