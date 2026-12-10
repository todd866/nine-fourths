import Unification.CausalTime
import Unification.Simultaneity

/-!
# Path-dependent record time, and two measured clock comparisons

Two published clock comparisons of one article enter as explicit rational data.
The Fig. 2 comparison enters through hypotheses: an rms speed in the inset and
the printed approximation. The Fig. 3 numbers are constants of the statements
that evaluate them, and no theorem takes them as a hypothesis. Data are never
asserted as theorems.

C. W. Chou, D. B. Hume, T. Rosenband and D. J. Wineland, *Optical Clocks and
Relativity*, Science **329**, 1630–1633 (2010), doi
`10.1126/science.1192720` (Crossref: title, authors, volume and pages as
quoted). The article compares an Al⁺ optical clock with other optical clocks.
It reports a time dilation from relative speeds below 10 m/s (Fig. 2) and a
gravitational redshift from a height change of under a metre (Fig. 3).

**Moving clock (Fig. 2).** The abstract states relative speeds of less than
10 metres per second and prints no fractional-frequency interval. Fig. 2 plots
the fractional frequency difference against the rms speed `v_rms = √⟨v²⟩`, and
its upper-right inset is the close-up for `v_rms < 10` m/s. The caption prints
no endpoints of the uncertainty bars and the article has no data table, so no
pointwise central value is entered. Eq. 1 is `df/f₀ = 1/⟨γ(1 − v∥/c)⟩ − 1`, and
the text approximates it for `v/c ≪ 1` by `df/f₀ ≈ −⟨v²⟩/(2c²)`. The speed of
light in that expression is the SI value `299792458 m/s`, which the article
does not print. It is a unit here, not a measured datum.

**Height (Fig. 3).** Raising the Al–Mg clock by 33 cm gave a fractional
frequency change of `(4.1 ± 1.6) × 10⁻¹⁷`, printed in the Fig. 3 caption and in
the paragraph that cites it. The same paragraph reads that shift as a height of
`37 ± 15 cm`. Eq. 2 is `df/f₀ = g Δh / c²` with `g ≈ 9.80 m/s²`.

**ILLUSTRATION, not BRIDGE.** No theorem of `Unification.Simultaneity` or
`Unification.CausalTime` takes a measured frequency shift as a hypothesis. The
hub statements used are the flat 1+1 Minkowski interval `intervalDiff`
(`c = 1`, signature `(−, +)`), the causal order `minkowskiCausalLt`, and the
Lorentz `boost`, which preserves both. Every theorem below either evaluates the
printed numbers or builds events from the printed approximation and checks the
hub's order on them.

* `fig2_inset_shift_in_doppler_interval`: the approximated shift at an rms
  speed in the inset lies strictly between the same expression at `10` m/s
  and at rest. ILLUSTRATION, conditional on the inset speed and on that
  approximation.
* `fig2_records_disagree` and `fig2_boosted_records_disagree`: the resting leg
  `(0,0) → (1,0)` and the moving leg `(0,0) → (1, √(-2δ))` are future-causal,
  and the moving leg has the smaller proper time, before and after every
  boost. ILLUSTRATION. Each theorem concludes two causal-order facts and two
  strict inequalities. It does not conclude a proper-time fraction. The proof
  computes the moving leg's proper time as `√(1 − v²/c²)` against the resting
  leg's `1`, which explains the inequalities; the first-order term `δ` is not
  what is compared.
* `measured_shift_in_ghc2_interval` and `known_raise_inside_inferred_interval`:
  the printed height shift lies within the stated statistical uncertainty of
  Eq. 2, and the known raise lies inside the inferred height interval.
  ILLUSTRATION. Eq. 2 is a printed formula of the source, not a theorem of this
  library. Both theorems take no hypothesis and evaluate the constants.
* `straight_record_exceeds_broken`, `witness_legs_timelike` and
  `boosted_records_disagree`: in the hub's Minkowski space, the straight
  record from `(0,0)` to `(10,0)` and the broken record through `(5,3)` share
  their endpoints and disagree on elapsed proper time, in every inertial
  frame. PROVED. This is a statement about two worldlines. It is not the 33 cm
  run, where the clocks differ in gravitational potential and flat 1+1
  Minkowski structure does not apply.

**What this anchor does not show.** It does not show that a clock-reading
disagreement is a record of any kind the library defines, or that Eq. 2 follows
from the hub. It is not a test of any ontology, and it fixes no number that
standard physics leaves free.
-/

namespace Unification.Anchors.PathDependentTime

open Unification.CausalTime
open Unification.Simultaneity

/-! ### Moving clock: the Fig. 2 inset and the approximation to Eq. 1 -/

/-- SI speed of light, in metres per second. The unit in the approximation
to Eq. 1. Not a number printed by Chou et al. -/
def siLightSpeed : ℚ := 299792458

/-- ILLUSTRATION, cf. the approximation to Eq. 1 and the Fig. 2 inset
`v_rms < 10` m/s. If the fractional shift is `−v²/(2c²)` at an rms speed in
that inset, it lies strictly inside the interval bounded by the same
expression at `10` m/s and at rest. Conditional on the inset speed and on that
approximation. -/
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

/-- Proper time of one straight leg: `√(-intervalDiff)`, in the hub's
signature `(−, +)` with `c = 1`. -/
noncomputable def straightProperTime (e₁ e₂ : Event) : ℝ :=
  Real.sqrt (-intervalDiff e₁ e₂)

private theorem straightProperTime_sq {e₁ e₂ : Event} {t : ℝ}
    (ht : 0 ≤ t) (h : -intervalDiff e₁ e₂ = t ^ 2) :
    straightProperTime e₁ e₂ = t := by
  unfold straightProperTime
  rw [h, Real.sqrt_sq ht]

/-- A Lorentz boost preserves the proper time of every straight leg. Hub
theorem: `boost_preserves_intervalDiff`. -/
theorem straightProperTime_boost (v : Velocity) (e₁ e₂ : Event) :
    straightProperTime (boost v e₁) (boost v e₂) = straightProperTime e₁ e₂ := by
  unfold straightProperTime
  rw [boost_preserves_intervalDiff]

/-- ILLUSTRATION. Fig. 2 inset speed and the printed approximation, as
hypotheses. The resting leg `(0,0) → (1,0)` and the moving leg
`(0,0) → (1, √(-2δ))` are future-causal under `minkowskiCausalLt`.
`intervalDiff` is strictly more negative on the resting leg, and
`straightProperTime` is strictly shorter on the moving leg. Those four facts
are the conclusion; no proper-time fraction is. The proof computes the moving
leg's proper time as `√(1 − s²)` with `s² = v²/c²`, the exact fraction
`√(1 − v²/c²) − 1` rather than the first-order term `δ`. That computation
explains the last inequality and is not itself a conclusion of the theorem.
`minkowskiCausalLt` and `intervalDiff` do not take a frequency shift as a
hypothesis: the events built from the shift meet the causal order. -/
theorem fig2_records_disagree (δ v : ℚ) (hv : 0 < v ∧ v < 10)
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

/-- ILLUSTRATION. The same two Fig. 2 legs stay future-causal and still
disagree after every Lorentz boost. `boost_preserves_minkowskiCausalLt`
and `boost_preserves_intervalDiff` take the event order, which the inset
shift meets, not the frequency numeral itself. -/
theorem fig2_boosted_records_disagree (u : Velocity) (δ v : ℚ)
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
  have h := fig2_records_disagree δ v hv hδ
  refine ⟨boost_preserves_minkowskiCausalLt u h.1,
    boost_preserves_minkowskiCausalLt u h.2.1, ?_, ?_⟩
  · rw [boost_preserves_intervalDiff, boost_preserves_intervalDiff]
    exact h.2.2.1
  · rw [straightProperTime_boost u, straightProperTime_boost u]
    exact h.2.2.2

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

/-- ILLUSTRATION. The measured central shift lies strictly inside the interval
of half-width the stated statistical uncertainty about `gΔh/c²`.
Equivalently, the printed formula's value lies strictly inside the measured
interval. No hub theorem takes the shift as a hypothesis. -/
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

/-- ILLUSTRATION. The known 33 cm raise lies strictly inside the height
interval `37 ± 15 cm` that the source reads off the measured shift. No hub
theorem takes the shift as a hypothesis. -/
theorem known_raise_inside_inferred_interval :
    inferredRaiseCm - inferredRaiseUncertaintyCm < knownRaiseCm ∧
      knownRaiseCm < inferredRaiseCm + inferredRaiseUncertaintyCm := by
  norm_num [knownRaiseCm, inferredRaiseCm, inferredRaiseUncertaintyCm]

/-! ### Elapsed time along two worldlines, from `Simultaneity.intervalDiff` -/

/-- The three legs of the witness are timelike, so the square root is an elapsed time. -/
theorem witness_legs_timelike :
    intervalDiff (0, 0) (10, 0) < 0 ∧
      intervalDiff (0, 0) (5, 3) < 0 ∧
        intervalDiff (5, 3) (10, 0) < 0 := by
  unfold intervalDiff interval
  norm_num

/-- PROVED. In the hub's 1+1 Minkowski space, the straight record from `(0,0)`
to `(10,0)` and the broken record through `(5,3)` share their endpoints and
disagree on elapsed proper time (`8 < 10`). This is a statement about two
worldlines in the hub. It is not either measured run of Chou et al. -/
theorem straight_record_exceeds_broken :
    straightProperTime (0, 0) (5, 3) + straightProperTime (5, 3) (10, 0)
      < straightProperTime (0, 0) (10, 0) := by
  have h10 : straightProperTime (0, 0) (10, 0) = 10 := by
    refine straightProperTime_sq (by norm_num) ?_
    unfold intervalDiff interval
    norm_num
  have h53 : straightProperTime (0, 0) (5, 3) = 4 := by
    refine straightProperTime_sq (by norm_num) ?_
    unfold intervalDiff interval
    norm_num
  have h35 : straightProperTime (5, 3) (10, 0) = 4 := by
    refine straightProperTime_sq (by norm_num) ?_
    unfold intervalDiff interval
    norm_num
  linarith

/-- PROVED. The same two records still disagree after every Lorentz boost. -/
theorem boosted_records_disagree (v : Velocity) :
    straightProperTime (boost v (0, 0)) (boost v (5, 3))
      + straightProperTime (boost v (5, 3)) (boost v (10, 0))
      < straightProperTime (boost v (0, 0)) (boost v (10, 0)) := by
  rw [straightProperTime_boost, straightProperTime_boost, straightProperTime_boost]
  exact straight_record_exceeds_broken

end Unification.Anchors.PathDependentTime

#print axioms Unification.Anchors.PathDependentTime.fig2_inset_shift_in_doppler_interval
#print axioms Unification.Anchors.PathDependentTime.fig2_records_disagree
#print axioms Unification.Anchors.PathDependentTime.fig2_boosted_records_disagree
#print axioms Unification.Anchors.PathDependentTime.measured_shift_in_ghc2_interval
#print axioms Unification.Anchors.PathDependentTime.known_raise_inside_inferred_interval
#print axioms Unification.Anchors.PathDependentTime.witness_legs_timelike
#print axioms Unification.Anchors.PathDependentTime.straight_record_exceeds_broken
#print axioms Unification.Anchors.PathDependentTime.straightProperTime_boost
#print axioms Unification.Anchors.PathDependentTime.boosted_records_disagree
