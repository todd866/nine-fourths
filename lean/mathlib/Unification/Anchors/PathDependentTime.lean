import Unification.CausalTime
import Unification.Simultaneity

/-!
# Proper time along straight and broken paths, with two optical-clock illustrations

From `(0,0)` to `(10,0)`, the path through `(5,3)` has less elapsed proper time than the
direct leg. Both routes have the same endpoints, and every Lorentz boost preserves the
inequality in the flat 1+1 Minkowski model.

*Optical Clocks and Relativity*, Science **329**, 1630–1633 (2010),
doi `10.1126/science.1192720`, reports two optical-clock comparisons.

* For rational rms speed `0 < v < 10` m/s in the Fig. 2 inset, assume the quadratic
  approximation `δ = −v²/(2c²)`. Here `c` is the exact SI speed of light in metres per second.
  The shift lies strictly between the formula's values at 10 m/s and at rest. In units with
  `c = 1`, the resting and moving legs constructed from this shift have distinct final events.
  Both are future-causal, and the moving leg has less proper time under every boost.
* For the 33 cm raise in Fig. 3, the value of `g Δh / c²` at the stated constants lies within
  the reported shift interval `(4.1 ± 1.6) × 10⁻¹⁷`. The applied raise also lies within the
  reported inferred height interval `37 ± 15 cm`.
-/

namespace Unification.Anchors.PathDependentTime

open Unification.CausalTime
open Unification.Simultaneity

/-! ### Moving clock: the Fig. 2 inset and the approximation to Eq. 1 -/

/-- The exact SI speed of light, expressed in metres per second. -/
def siLightSpeed : ℚ := 299792458

/-- For rational rms speed `0 < v < 10` m/s, the quadratic shift approximation lies
strictly between its values at 10 m/s and at rest. -/
theorem fig2_inset_shift_in_doppler_interval (δ v : ℚ)
    (hv : 0 < v ∧ v < 10)
    (hδ : δ = -v ^ 2 / (2 * siLightSpeed ^ 2)) :
    -(10 : ℚ) ^ 2 / (2 * siLightSpeed ^ 2) < δ ∧ δ < 0 := by
  subst hδ
  have hden : (0 : ℚ) < 2 * siLightSpeed ^ 2 := by norm_num [siLightSpeed]
  refine ⟨?_, ?_⟩
  · have hv2 : v ^ 2 < (10 : ℚ) ^ 2 := by
      rw [sq_lt_sq]
      have h10 : (0 : ℚ) < 10 := by norm_num
      simpa [abs_of_pos hv.1, abs_of_pos h10] using hv.2
    exact div_lt_div_of_pos_right (neg_lt_neg hv2) hden
  · have hvpos : (0 : ℚ) < v ^ 2 := sq_pos_of_pos hv.1
    rw [neg_div]
    exact neg_lt_zero.mpr (div_pos hvpos hden)

/-- The quantity `√(-intervalDiff)` is the elapsed proper time on a timelike straight leg
in signature `(−, +)` with `c = 1`. -/
noncomputable def straightProperTime (e₁ e₂ : Event) : ℝ :=
  Real.sqrt (-intervalDiff e₁ e₂)

private theorem straightProperTime_sq {e₁ e₂ : Event} {t : ℝ}
    (ht : 0 ≤ t) (h : -intervalDiff e₁ e₂ = t ^ 2) :
    straightProperTime e₁ e₂ = t := by
  unfold straightProperTime
  rw [h, Real.sqrt_sq ht]

/-- A boost preserves `√(-intervalDiff)` for every event pair. On a timelike leg this
quantity is its elapsed proper time. -/
theorem straightProperTime_boost (v : Velocity) (e₁ e₂ : Event) :
    straightProperTime (boost v e₁) (boost v e₂) = straightProperTime e₁ e₂ := by
  unfold straightProperTime
  rw [boost_preserves_intervalDiff]

/-- For rational rms speed `0 < v < 10` m/s and Fig. 2 shift `δ = −v²/(2c²)`,
the resting and moving legs are future-causal. The resting leg has smaller squared interval
and greater proper time. The proof computes proper times `1` and `√(1 − s²)`, where
`s² = v²/c²`, for legs with distinct final events. -/
theorem fig2_moving_leg_has_less_proper_time (δ v : ℚ) (hv : 0 < v ∧ v < 10)
    (hδ : δ = -v ^ 2 / (2 * siLightSpeed ^ 2)) :
    minkowskiCausalLt (0, 0) (1, 0) ∧
      minkowskiCausalLt (0, 0) (1, Real.sqrt (-2 * (δ : ℝ))) ∧
      intervalDiff (0, 0) (1, 0) <
        intervalDiff (0, 0) (1, Real.sqrt (-2 * (δ : ℝ))) ∧
      straightProperTime (0, 0) (1, Real.sqrt (-2 * (δ : ℝ))) <
        straightProperTime (0, 0) (1, 0) := by
  have hc0 : (siLightSpeed : ℝ) ≠ 0 := by norm_num [siLightSpeed]
  have hβ : -2 * (δ : ℝ) = (v : ℝ) ^ 2 / (siLightSpeed : ℝ) ^ 2 := by
    rw [hδ]
    push_cast
    field_simp [hc0]
  have hβ_pos : (0 : ℝ) < -2 * (δ : ℝ) := by
    have hv0 : (0 : ℝ) < v := by exact_mod_cast hv.1
    have hcpos : (0 : ℝ) < siLightSpeed := by norm_num [siLightSpeed]
    rw [hβ]
    exact div_pos (sq_pos_of_pos hv0) (sq_pos_of_pos hcpos)
  have hβ_lt : -2 * (δ : ℝ) < 1 := by
    have hv10 : (v : ℝ) < 10 := by exact_mod_cast hv.2
    have hv0 : (0 : ℝ) < v := by exact_mod_cast hv.1
    have hcpos : (0 : ℝ) < siLightSpeed := by norm_num [siLightSpeed]
    have h10c : (10 : ℝ) < siLightSpeed := by norm_num [siLightSpeed]
    have hvc : (v : ℝ) < siLightSpeed := lt_trans hv10 h10c
    have hv2 : (v : ℝ) ^ 2 < siLightSpeed ^ 2 := by
      rw [sq_lt_sq]
      simpa [abs_of_pos hv0, abs_of_pos hcpos] using hvc
    rw [hβ, div_lt_one (sq_pos_of_pos hcpos)]
    exact hv2
  set s : ℝ := Real.sqrt (-2 * (δ : ℝ))
  have hs_sq : s ^ 2 = -2 * (δ : ℝ) := Real.sq_sqrt (le_of_lt hβ_pos)
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs_lt_one : s < 1 := by
    rw [show s = Real.sqrt (-2 * (δ : ℝ)) from rfl, ← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (le_of_lt hβ_pos) hβ_lt
  have hrest_iv : intervalDiff (0, 0) (1, 0) = -1 := by
    unfold intervalDiff interval
    norm_num
  have hmov_iv : intervalDiff (0, 0) (1, s) = -1 + s ^ 2 := by
    unfold intervalDiff interval
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold minkowskiCausalLt
    norm_num
  · unfold minkowskiCausalLt
    refine ⟨by norm_num, ?_⟩
    rw [sub_zero, abs_of_nonneg hs_nonneg, sub_zero]
    exact le_of_lt hs_lt_one
  · rw [hrest_iv, hmov_iv]
    have hs_pos : 0 < s ^ 2 := by
      rw [hs_sq]
      exact hβ_pos
    linarith
  · have hτr : straightProperTime (0, 0) (1, 0) = 1 := by
      refine straightProperTime_sq (by norm_num) ?_
      rw [hrest_iv]
      norm_num
    have hone : (0 : ℝ) ≤ 1 - s ^ 2 := by
      rw [hs_sq]
      linarith [hβ_lt]
    have hτm : straightProperTime (0, 0) (1, s) = Real.sqrt (1 - s ^ 2) := by
      refine straightProperTime_sq (Real.sqrt_nonneg _) ?_
      rw [hmov_iv]
      have hrewrite : -(-1 + s ^ 2) = 1 - s ^ 2 := by ring
      rw [hrewrite]
      exact (Real.sq_sqrt hone).symm
    have hlt_arg : 1 - s ^ 2 < 1 := by
      have hs_pos : (0 : ℝ) < s ^ 2 := by
        rw [hs_sq]
        exact hβ_pos
      linarith
    rw [hτr, hτm]
    have hsqrt : Real.sqrt (1 - s ^ 2) < Real.sqrt 1 :=
      Real.sqrt_lt_sqrt hone hlt_arg
    rw [Real.sqrt_one] at hsqrt
    exact hsqrt

@[deprecated fig2_moving_leg_has_less_proper_time (since := "2026-12-11")]
alias fig2_records_disagree := fig2_moving_leg_has_less_proper_time

/-- For rational rms speed `0 < v < 10` m/s and Fig. 2 shift `δ = −v²/(2c²)`, every boost
preserves the two legs’ future-causal order and the strict comparisons of their intervals
and proper times. -/
theorem fig2_boosted_moving_leg_has_less_proper_time (u : Velocity) (δ v : ℚ)
    (hv : 0 < v ∧ v < 10)
    (hδ : δ = -v ^ 2 / (2 * siLightSpeed ^ 2)) :
    minkowskiCausalLt (boost u (0, 0)) (boost u (1, 0)) ∧
      minkowskiCausalLt (boost u (0, 0))
          (boost u (1, Real.sqrt (-2 * (δ : ℝ)))) ∧
        intervalDiff (boost u (0, 0)) (boost u (1, 0)) <
          intervalDiff (boost u (0, 0))
            (boost u (1, Real.sqrt (-2 * (δ : ℝ)))) ∧
          straightProperTime (boost u (0, 0))
              (boost u (1, Real.sqrt (-2 * (δ : ℝ)))) <
            straightProperTime (boost u (0, 0)) (boost u (1, 0)) := by
  have h := fig2_moving_leg_has_less_proper_time δ v hv hδ
  refine ⟨boost_preserves_minkowskiCausalLt u h.1,
    boost_preserves_minkowskiCausalLt u h.2.1, ?_, ?_⟩
  · rw [boost_preserves_intervalDiff, boost_preserves_intervalDiff]
    exact h.2.2.1
  · rw [straightProperTime_boost u, straightProperTime_boost u]
    exact h.2.2.2

@[deprecated fig2_boosted_moving_leg_has_less_proper_time (since := "2026-12-11")]
alias fig2_boosted_records_disagree := fig2_boosted_moving_leg_has_less_proper_time

/-! ### Height: the Fig. 3 shift against the printed formula `g Δh / c²` -/

/-- Local gravitational acceleration as printed in Eq. 2: `g ≈ 9.80 m/s²`. -/
def statedGravity : ℚ := 98 / 10

/-- Height raise printed in the text and in the Fig. 3 caption, in metres. -/
def raisedHeightMetre : ℚ := 33 / 100

/-- Eq. 2 at the printed `g` and `Δh` and the SI speed of light. This is a
formula printed by the source, not a theorem of the library. -/
def predictedFractionalShift : ℚ :=
  statedGravity * raisedHeightMetre / siLightSpeed ^ 2

/-- Central fractional shift `(4.1 ± 1.6) × 10⁻¹⁷` from the Fig. 3 caption. -/
def measuredFractionalShift : ℚ := 41 / (10 ^ 18 : ℚ)

/-- Stated statistical uncertainty `1.6 × 10⁻¹⁷` on that shift. -/
def statedStatisticalUncertainty : ℚ := 16 / (10 ^ 18 : ℚ)

/-- For the stated constants, `gΔh/c²` lies strictly within the measured central shift
plus or minus its reported statistical uncertainty. -/
theorem measured_shift_in_ghc2_interval :
    predictedFractionalShift - statedStatisticalUncertainty < measuredFractionalShift ∧
      measuredFractionalShift <
        predictedFractionalShift + statedStatisticalUncertainty := by
  norm_num [predictedFractionalShift, measuredFractionalShift, statedStatisticalUncertainty,
    statedGravity, raisedHeightMetre, siLightSpeed]

/-- Known raise of 33 cm, printed beside the inferred reading. -/
def knownRaiseCm : ℚ := 33

/-- Height read from the frequency shift in the source: `37 ± 15 cm`. -/
def inferredRaiseCm : ℚ := 37

/-- Half-width of that inferred height, in centimetres. -/
def inferredRaiseUncertaintyCm : ℚ := 15

/-- The reported height interval has endpoints 22 cm and 52 cm. The applied raise of
33 cm lies strictly between them. -/
theorem known_raise_inside_inferred_interval :
    inferredRaiseCm - inferredRaiseUncertaintyCm < knownRaiseCm ∧
      knownRaiseCm < inferredRaiseCm + inferredRaiseUncertaintyCm := by
  norm_num [knownRaiseCm, inferredRaiseCm, inferredRaiseUncertaintyCm]

/-! ### Elapsed time along two worldlines, from `Simultaneity.intervalDiff` -/

/-- The direct leg and both legs through `(5,3)` have strictly negative squared interval. -/
theorem witness_legs_timelike :
    intervalDiff (0, 0) (10, 0) < 0 ∧
      intervalDiff (0, 0) (5, 3) < 0 ∧
        intervalDiff (5, 3) (10, 0) < 0 := by
  unfold intervalDiff interval
  norm_num

/-- The two legs via `(5,3)` each take four units of proper time. The direct leg takes ten. -/
theorem witness_proper_times :
    straightProperTime (0, 0) (5, 3) = 4 ∧ straightProperTime (5, 3) (10, 0) = 4 ∧
      straightProperTime (0, 0) (10, 0) = 10 := by
  refine ⟨?_, ?_, ?_⟩ <;> apply straightProperTime_sq (by norm_num) <;>
    norm_num [intervalDiff, interval]

/-- From `(0,0)` to `(10,0)`, the two legs through `(5,3)` have smaller total proper
time than the direct leg. -/
theorem witness_broken_proper_time_lt_straight :
    straightProperTime (0, 0) (5, 3) + straightProperTime (5, 3) (10, 0)
      < straightProperTime (0, 0) (10, 0) := by
  obtain ⟨hout, hback, hdirect⟩ := witness_proper_times
  rw [hout, hback, hdirect]
  norm_num

@[deprecated witness_broken_proper_time_lt_straight (since := "2026-12-11")]
alias straight_record_exceeds_broken := witness_broken_proper_time_lt_straight

/-- Under every boost, the two legs through the boosted intermediate event still have
smaller total proper time than the boosted direct leg. -/
theorem witness_boosted_broken_proper_time_lt_straight (v : Velocity) :
    straightProperTime (boost v (0, 0)) (boost v (5, 3))
      + straightProperTime (boost v (5, 3)) (boost v (10, 0))
      < straightProperTime (boost v (0, 0)) (boost v (10, 0)) := by
  rw [straightProperTime_boost, straightProperTime_boost, straightProperTime_boost]
  exact witness_broken_proper_time_lt_straight

@[deprecated witness_boosted_broken_proper_time_lt_straight (since := "2026-12-11")]
alias boosted_records_disagree := witness_boosted_broken_proper_time_lt_straight

end Unification.Anchors.PathDependentTime

#print axioms Unification.Anchors.PathDependentTime.fig2_inset_shift_in_doppler_interval
#print axioms Unification.Anchors.PathDependentTime.fig2_moving_leg_has_less_proper_time
#print axioms Unification.Anchors.PathDependentTime.fig2_boosted_moving_leg_has_less_proper_time
#print axioms Unification.Anchors.PathDependentTime.measured_shift_in_ghc2_interval
#print axioms Unification.Anchors.PathDependentTime.known_raise_inside_inferred_interval
#print axioms Unification.Anchors.PathDependentTime.witness_legs_timelike
#print axioms Unification.Anchors.PathDependentTime.witness_broken_proper_time_lt_straight
#print axioms Unification.Anchors.PathDependentTime.straightProperTime_boost
#print axioms Unification.Anchors.PathDependentTime.witness_boosted_broken_proper_time_lt_straight
#print axioms Unification.Anchors.PathDependentTime.witness_proper_times
