import Unification.CausalTime
import Unification.Simultaneity

/-!
# Anchor: path-dependent record time against a measured clock shift (L2)

`Unification.CausalTime` is on main. Future causal precedence of events is
`CausalTime.minkowskiCausalLt`. Elapsed time of one straight leg is
`√(-Simultaneity.intervalDiff)` in the hub's signature `(-, +)` with `c = 1`.

A published clock comparison enters as explicit rational data, as hypotheses
(data are never asserted as theorems):

* **Chou, Hume, Rosenband, Wineland 2010** — C. W. Chou, D. B. Hume, T. Rosenband,
  D. J. Wineland, *Optical Clocks and Relativity*, Science **329**, 1630–1633 (2010),
  doi `10.1126/science.1192720`. The author abstract states a height change of less
  than 1 metre and quotes no fractional interval. The fractional shift is printed in
  the Fig. 3 caption and in the paragraph that cites Fig. 3: raising the Al–Mg clock
  by **33 cm** produced a fractional frequency change of **`(4.1 ± 1.6) × 10⁻¹⁷`**
  (the vertical bars are the stated statistical uncertainties). The same paragraph
  reads that shift as a height of **`37 ± 15 cm`**, which it says agrees with the
  known raise of 33 cm. Eq. 2 prints `δf/f₀ = g Δh / c²` with **`g ≈ 9.80 m/s²`**.

The DOI, authors, journal, volume and pages were checked against Crossref on
10 Dec 2026. The integers above were read from the Science article (Fig. 3 caption
and the citing paragraph; Eq. 2 for `g`). The speed of light in the numerical
prediction is the SI metre definition `299792458 m/s`. The article does not print
that integer; it is the unit in Eq. 2, not a measured datum.

**Two separate claims.**

1. **Named premise, then a comparison (PROVED given that premise).** Eq. 2 is not a
   theorem of `CausalTime`. Evaluated at the printed `g`, the printed `Δh = 0.33 m`
   and the SI speed of light, `gΔh/c²` lies strictly inside the measured interval, so
   the measured central shift lies in the interval of half-width `1.6 × 10⁻¹⁷` about
   that prediction. The article's own inverted reading is the same comparison in
   centimetres: `33` lies strictly inside `[22, 52]`.
2. **Hub witness (PROVED).** Both the straight leg from `(0,0)` to `(10,0)` and the
   broken legs through `(5,3)` satisfy `minkowskiCausalLt`. Their proper times are
   `10` and `4 + 4`. The two records share their endpoints and disagree on elapsed
   time. Every Lorentz boost preserves each leg (`boost_preserves_minkowskiCausalLt`,
   `boost_preserves_intervalDiff`), so the disagreement survives every inertial frame.
   The hub's incomparable σ-algebras on `Bool × Bool` are a separate fact about
   information inclusion; they are not this witness.

**What this anchor does not show.** It does not show that the 33 cm run is an
instance of that witness: the clocks differ in gravitational potential, and Eq. 2 is
a named premise. It does not show that a record ontology is why the rates differ.
Consistency of the measured shift with Eq. 2 is a bridge, not a confirmation.
The ontological reading is not a theorem of this file.
-/

namespace Unification.Anchors.PathDependentTime

open Unification.CausalTime
open Unification.Simultaneity

/-! ### Measured shift against the printed formula `g Δh / c²` -/

/-- Local gravitational acceleration as printed in Eq. 2: `g ≈ 9.80 m/s²`. -/
def statedGravity : ℚ := 98 / 10

/-- Height raise printed in the text and in the Fig. 3 caption, in metres. -/
def raisedHeightMetre : ℚ := 33 / 100

/-- SI speed of light, the unit of Eq. 2. Not a number printed by Chou et al. -/
def siLightSpeed : ℚ := 299792458

/-- Eq. 2 at the printed `g` and `Δh` and the SI speed of light. Named premise. -/
def predictedFractionalShift : ℚ :=
  statedGravity * raisedHeightMetre / siLightSpeed ^ 2

/-- Central fractional shift `(4.1 ± 1.6) × 10⁻¹⁷` from the Fig. 3 caption. -/
def measuredFractionalShift : ℚ := 41 / (10 ^ 18 : ℚ)

/-- Stated statistical uncertainty `1.6 × 10⁻¹⁷` on that shift. -/
def statedStatisticalUncertainty : ℚ := 16 / (10 ^ 18 : ℚ)

/-- The measured central shift lies strictly inside the interval of half-width the
stated statistical uncertainty about `gΔh/c²`. Equivalently, the prediction lies
strictly inside the measured interval. -/
theorem measured_shift_in_ghc2_interval :
    predictedFractionalShift - statedStatisticalUncertainty < measuredFractionalShift ∧
      measuredFractionalShift <
        predictedFractionalShift + statedStatisticalUncertainty := by
  norm_num [predictedFractionalShift, measuredFractionalShift, statedStatisticalUncertainty,
    statedGravity, raisedHeightMetre, siLightSpeed]

/-- Known raise of 33 cm, printed beside the inverted reading. -/
def knownRaiseCm : ℚ := 33

/-- Height inferred from the frequency shift: `37 ± 15 cm` (same paragraph). -/
def inferredRaiseCm : ℚ := 37

/-- Half-width of that inferred height, in centimetres. -/
def inferredRaiseUncertaintyCm : ℚ := 15

/-- The known 33 cm raise lies strictly inside the height interval `37 ± 15 cm`
that the article reads off the measured shift. -/
theorem known_raise_inside_inferred_interval :
    inferredRaiseCm - inferredRaiseUncertaintyCm < knownRaiseCm ∧
      knownRaiseCm < inferredRaiseCm + inferredRaiseUncertaintyCm := by
  norm_num [knownRaiseCm, inferredRaiseCm, inferredRaiseUncertaintyCm]

/-! ### Elapsed time along two worldlines -/

/-- Proper time of one straight leg: `√(-intervalDiff)`, in the hub's signature
`(-, +)` with `c = 1`. -/
noncomputable def straightProperTime (e₁ e₂ : Event) : ℝ :=
  Real.sqrt (-intervalDiff e₁ e₂)

private theorem straightProperTime_sq {e₁ e₂ : Event} {t : ℝ}
    (ht : 0 ≤ t) (h : -intervalDiff e₁ e₂ = t ^ 2) :
    straightProperTime e₁ e₂ = t := by
  unfold straightProperTime
  rw [h, Real.sqrt_sq ht]

/-- The three legs of the witness are timelike, so the square root is an elapsed time. -/
theorem witness_legs_timelike :
    intervalDiff (0, 0) (10, 0) < 0 ∧
      intervalDiff (0, 0) (5, 3) < 0 ∧
        intervalDiff (5, 3) (10, 0) < 0 := by
  unfold intervalDiff interval
  norm_num

/-- The straight leg and both pieces of the broken leg are future-causal in the
hub's sense (`minkowskiCausalLt`). -/
theorem witness_legs_causal :
    minkowskiCausalLt (0, 0) (10, 0) ∧
      minkowskiCausalLt (0, 0) (5, 3) ∧
        minkowskiCausalLt (5, 3) (10, 0) := by
  unfold minkowskiCausalLt
  norm_num

/-- Witness: the straight record and the broken record share the endpoints `(0,0)`
and `(10,0)` and disagree on elapsed proper time (`8 < 10`). -/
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

/-- A Lorentz boost preserves the proper time of every straight leg. -/
theorem straightProperTime_boost (v : Velocity) (e₁ e₂ : Event) :
    straightProperTime (boost v e₁) (boost v e₂) = straightProperTime e₁ e₂ := by
  unfold straightProperTime
  rw [boost_preserves_intervalDiff]

/-- The same two records stay future-causal and still disagree after every Lorentz boost. -/
theorem boosted_records_disagree (v : Velocity) :
    minkowskiCausalLt (boost v (0, 0)) (boost v (10, 0)) ∧
      minkowskiCausalLt (boost v (0, 0)) (boost v (5, 3)) ∧
        minkowskiCausalLt (boost v (5, 3)) (boost v (10, 0)) ∧
          straightProperTime (boost v (0, 0)) (boost v (5, 3))
            + straightProperTime (boost v (5, 3)) (boost v (10, 0))
            < straightProperTime (boost v (0, 0)) (boost v (10, 0)) := by
  have hleg := witness_legs_causal
  refine ⟨boost_preserves_minkowskiCausalLt v hleg.1,
    boost_preserves_minkowskiCausalLt v hleg.2.1,
    boost_preserves_minkowskiCausalLt v hleg.2.2, ?_⟩
  rw [straightProperTime_boost, straightProperTime_boost, straightProperTime_boost]
  exact straight_record_exceeds_broken

end Unification.Anchors.PathDependentTime

#print axioms Unification.Anchors.PathDependentTime.measured_shift_in_ghc2_interval
#print axioms Unification.Anchors.PathDependentTime.known_raise_inside_inferred_interval
#print axioms Unification.Anchors.PathDependentTime.witness_legs_timelike
#print axioms Unification.Anchors.PathDependentTime.witness_legs_causal
#print axioms Unification.Anchors.PathDependentTime.straight_record_exceeds_broken
#print axioms Unification.Anchors.PathDependentTime.straightProperTime_boost
#print axioms Unification.Anchors.PathDependentTime.boosted_records_disagree
