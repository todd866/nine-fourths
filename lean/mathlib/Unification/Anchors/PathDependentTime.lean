import Unification.CausalTime
import Unification.Simultaneity

/-!
# Moving-clock time dilation (Fig. 2)

Chou, Hume, Rosenband and Wineland compared two optical clocks and plotted
the fractional frequency difference of a moving Al⁺ ion against its rms speed
(*Optical Clocks and Relativity*, Science **329**, 1630–1633 (2010),
doi `10.1126/science.1192720`). The lowest-order shifts for the Fig. 2 inset
lie in the interval set by `−v²/(2c²)` (PROVED). A shift in that interval
makes two hub worldlines disagree on elapsed time (ILLUSTRATION). Reading
that disagreement as a record ontology is a THESIS.

The article abstract states time dilation from relative speeds of less than
10 meters per second. It does not print a fractional-frequency interval.
Fig. 2 plots that difference against `v_rms = √⟨v²⟩`. The solid curve is the
theoretical prediction. The upper-right inset is the close-up for
`v_rms < 10` m/s. Vertical bars are statistical uncertainties; the caption
does not print their endpoints, and the article has no data table, so no
pointwise central value is entered.

Eq. 1 is `df/f₀ = 1/⟨γ(1 − v∥/c)⟩ − 1`. The text says that for `v/c ≪ 1`
this is approximated by `df/f₀ ≈ −⟨v²⟩/(2c²)`. For the plotted rms speed,
`⟨v²⟩ = v_rms²`. The identification of a reading with that expression is a
hypothesis, not a theorem.

Fig. 3 and Eq. 2 are the gravitational height comparison. They are out of
scope for `minkowskiCausalLt` and `intervalDiff`, which are flat 1+1
Minkowski structure (`c = 1`, signature `(−, +)`).

**Labels.**

* `siLightSpeed` — DEFINITION. The SI metre. Not printed in the article.
* `fig2_inset_shift_in_doppler_interval` — PROVED, cf. the approximation to
  Eq. 1 and the Fig. 2 inset. Conditional on the inset speed and on that
  approximation.
* `straightProperTime` — DEFINITION. `√(-intervalDiff)`.
* `fig2_records_disagree` — ILLUSTRATION. The hypotheses are the inset speed
  and the approximation. `minkowskiCausalLt` and `intervalDiff` do not take
  a frequency shift as a hypothesis; the events built from the shift meet
  `minkowskiCausalLt`. Not a BRIDGE.
* `fig2_boosted_records_disagree` — ILLUSTRATION. Same reading, after
  `boost_preserves_minkowskiCausalLt` and `boost_preserves_intervalDiff`.

**Where this runs counter to the program's ontology.** The source is right
that a clock moving at a few metres per second runs slow by the flat-space
term `−⟨v²⟩/(2c²)`, and that the moving ion is the traveling twin. It is not
a theorem that this rate difference is why a record disagrees with another
record. That reading is a THESIS. The height run is a different effect.
-/

namespace Unification.Anchors.PathDependentTime

open Unification.CausalTime
open Unification.Simultaneity

/-- SI speed of light, in metres per second. The unit in the approximation
to Eq. 1. Not a number printed by Chou et al. DEFINITION. -/
def siLightSpeed : ℚ := 299792458

/-- PROVED, cf. Chou et al. 2010, the approximation to Eq. 1 and the Fig. 2
inset `v_rms < 10` m/s. If the fractional shift is `−v²/(2c²)` at an rms
speed in that inset, it lies strictly inside the interval bounded by the
same expression at `10` m/s and at rest. -/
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
signature `(−, +)` with `c = 1`. DEFINITION. -/
noncomputable def straightProperTime (e₁ e₂ : Event) : ℝ :=
  Real.sqrt (-intervalDiff e₁ e₂)

private theorem straightProperTime_sq {e₁ e₂ : Event} {t : ℝ}
    (ht : 0 ≤ t) (h : -intervalDiff e₁ e₂ = t ^ 2) :
    straightProperTime e₁ e₂ = t := by
  unfold straightProperTime
  rw [h, Real.sqrt_sq ht]

private theorem straightProperTime_boost (u : Velocity) (e₁ e₂ : Event) :
    straightProperTime (boost u e₁) (boost u e₂) = straightProperTime e₁ e₂ := by
  unfold straightProperTime
  rw [boost_preserves_intervalDiff]

/-- ILLUSTRATION. Fig. 2 inset speed and the printed approximation, as
hypotheses. The resting leg `(0,0) → (1,0)` and the moving leg
`(0,0) → (1, √(-2δ))` are future-causal under `minkowskiCausalLt`.
`intervalDiff` is strictly more negative on the resting leg, and
`straightProperTime` is strictly shorter on the moving leg. The exact
proper-time fraction is `√(1 − v²/c²) − 1`, not the first-order term `δ`. -/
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
  · rw [straightProperTime_boost, straightProperTime_boost]
    exact h.2.2.2

end Unification.Anchors.PathDependentTime

#print axioms Unification.Anchors.PathDependentTime.fig2_inset_shift_in_doppler_interval
#print axioms Unification.Anchors.PathDependentTime.fig2_records_disagree
#print axioms Unification.Anchors.PathDependentTime.fig2_boosted_records_disagree
