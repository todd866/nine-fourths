import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic
import Unification.MeasurementAsErasure

/-!
# Anchor: C₇₀ collisional decoherence vs the block-diagonal cut (L2)

A published measurement enters as rational data and a named fit, as hypotheses
(data are never asserted as theorems):

* **Hornberger, Uttenthaler, Brezger, Hackermüller, Arndt, Zeilinger 2003** —
  *Collisional Decoherence Observed in Matter Wave Interferometry*,
  Phys. Rev. Lett. **90**, 160401 (2003), doi `10.1103/PhysRevLett.90.160401`
  (Crossref: volume 90, issue 16, article 160401, published online 22 Apr 2003).
  C₇₀ fullerenes in a Talbot–Lau interferometer, with background gas.
  The abstract states a gradual suppression of interference as gas pressure
  rises and quotes no numeric interval. The only table (Table I) lists van der
  Waals `C₆` parameters taken from other sources, so none of those numbers
  enter. From the authors' source (arXiv `quant-ph/0303093`):

  - Eq. (5): fringe visibility `V(p) = V₀ exp(-p / p₀)`, with `p₀` the
    decoherence pressure fixed by an exponential fit to the measured
    visibilities.
  - Fig. 2 caption: methane interference patterns at
    `p = 0.05 × 10⁻⁶ mbar` and `p = 0.6 × 10⁻⁶ mbar`.
  - Body, after Fig. 3: the experimental error is mainly the uncertainty in
    the pressure measurement, about 15%.

  No tabulated visibility, and no tabulated `p₀`, appears in that source, so
  neither enters as a rational. The two caption pressures, widened by the
  stated 15%, are the intervals below (units of `10⁻⁶ mbar`).

Against `Unification.MeasurementAsErasure`, Lean proves:

1. **Monotone decay.** For `V₀ > 0` and `p₀ > 0`, `V(p) = V₀ exp(-p / p₀)` is
   strictly decreasing in pressure. On the two-path cut, the off-block
   Hilbert–Schmidt weight of the record mixture is strictly decreasing in the
   recorded weight `λ`.
2. **Interval check.** Widening each caption pressure by the stated 15% keeps
   the intervals disjoint and ordered. For every `p₀ > 0`, every pressure in
   the higher interval has a strictly smaller visibility factor than every
   pressure in the lower one, and that factor lies strictly between `0` (the
   pinch: a complete path record) and `1` (no record). The recorded weights of
   both intervals lie in `[0, 1]`, which is the hypothesis of the mixture, and
   the off-block weight is strictly smaller on the higher interval whenever
   the vacuum state still has a path coherence.

`RecordRank` is the separable-record bound for CHSH. This paper quotes no Bell
value, so that module is not applied.

**What this anchor does not show.** Consistency of the exponential fit with the
block-diagonal cut is a bridge, not a confirmation that registration is the
mechanism: the same exponential is what a collision rate produces. The
ontological reading stays labelled CONJECTURE in `ontology/PHYSICS_CONTACT.md`.
-/

namespace Unification.Anchors.CollisionalDecoherence

open Unification.MeasurementAsErasure

noncomputable section

/-- Two paths, each its own block: the which-path cut. -/
def pathCut : Fin 2 → Fin 2 := id

/-- Fig. 2 caption, pattern (a): `0.05 × 10⁻⁶ mbar` of methane. -/
def insetA : ℚ := 5 / 100

/-- Fig. 2 caption, pattern (b): `0.6 × 10⁻⁶ mbar` of methane. -/
def insetB : ℚ := 6 / 10

/-- Stated pressure-measurement uncertainty, about 15% (body, after Fig. 3). -/
def pressureRelUnc : ℚ := 15 / 100

/-- Lower end of the widened low-pressure caption interval. -/
def insetALo : ℚ := insetA * (1 - pressureRelUnc)

/-- Upper end of the widened low-pressure caption interval. -/
def insetAHi : ℚ := insetA * (1 + pressureRelUnc)

/-- Lower end of the widened high-pressure caption interval. -/
def insetBLo : ℚ := insetB * (1 - pressureRelUnc)

/-- Upper end of the widened high-pressure caption interval. -/
def insetBHi : ℚ := insetB * (1 + pressureRelUnc)

/-- Eq. (5) coherence factor `exp(-p / p₀)`, the unrecorded weight. -/
def visibilityFactor (p p₀ : ℝ) : ℝ := Real.exp (-p / p₀)

/-- Eq. (5) fringe visibility `V₀` times the coherence factor. -/
def fringeVisibility (V₀ p p₀ : ℝ) : ℝ := V₀ * visibilityFactor p p₀

/-- Recorded weight complementary to the coherence factor. -/
def recordedWeight (p p₀ : ℝ) : ℝ := 1 - visibilityFactor p p₀

/-- Unrecorded weight on the original state, recorded weight on its path pinch. -/
def recordMixture (w : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Complex.ofReal (1 - w)) • ρ + (Complex.ofReal w) • pinch pathCut ρ

/-- The widened caption intervals are nonempty and strictly ordered. -/
theorem inset_intervals_separated :
    0 < insetALo ∧ insetALo < insetAHi ∧ insetAHi < insetBLo ∧ insetBLo < insetBHi := by
  norm_num [insetALo, insetAHi, insetBLo, insetBHi, insetA, insetB, pressureRelUnc]

/-- For positive decoherence pressure the coherence factor is strictly decreasing. -/
theorem visibilityFactor_strictAnti {p₀ : ℝ} (hp₀ : 0 < p₀) :
    StrictAnti (visibilityFactor · p₀) := by
  intro p q hpq
  unfold visibilityFactor
  rw [Real.exp_lt_exp, neg_div, neg_div]
  exact neg_lt_neg (div_lt_div_of_pos_right hpq hp₀)

/-- Eq. (5): positive vacuum visibility keeps the fringe visibility strictly decreasing. -/
theorem fringeVisibility_strictAnti {V₀ p₀ : ℝ} (hV : 0 < V₀) (hp₀ : 0 < p₀) :
    StrictAnti (fringeVisibility V₀ · p₀) := by
  intro p q hpq
  unfold fringeVisibility
  exact mul_lt_mul_of_pos_left (visibilityFactor_strictAnti hp₀ hpq) hV

/-- At positive pressure the coherence factor lies strictly between the full-record
value `0` and the no-record value `1`. -/
theorem visibilityFactor_mem_Ioo {p p₀ : ℝ} (hp : 0 < p) (hp₀ : 0 < p₀) :
    0 < visibilityFactor p p₀ ∧ visibilityFactor p p₀ < 1 := by
  unfold visibilityFactor
  refine ⟨Real.exp_pos _, ?_⟩
  rw [Real.exp_lt_one_iff, neg_div]
  exact neg_lt_zero.mpr (div_pos hp hp₀)

/-- The recorded weight of a nonnegative pressure lies in the mixture's interval `[0, 1]`. -/
theorem recordedWeight_bounds {p p₀ : ℝ} (hp : 0 ≤ p) (hp₀ : 0 < p₀) :
    0 ≤ recordedWeight p p₀ ∧ recordedWeight p p₀ ≤ 1 := by
  unfold recordedWeight visibilityFactor
  have harg : -p / p₀ ≤ 0 := by
    rw [neg_div]
    exact neg_nonpos.mpr (div_nonneg hp hp₀.le)
  have hexp : Real.exp (-p / p₀) ≤ 1 := Real.exp_le_one_iff.mpr harg
  have hpos : 0 < Real.exp (-p / p₀) := Real.exp_pos _
  constructor <;> linarith

/-- A heavier record strictly raises the recorded weight. -/
theorem recordedWeight_strictMono {p₀ : ℝ} (hp₀ : 0 < p₀) :
    StrictMono (recordedWeight · p₀) := by
  intro p q hpq
  unfold recordedWeight
  have hlt := visibilityFactor_strictAnti hp₀ hpq
  linarith

/-- Entries of the record mixture: diagonal entries are kept, and each path coherence
is multiplied by the unrecorded weight. -/
theorem recordMixture_apply {w : ℝ} (ρ : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    recordMixture w ρ i j =
      if i = j then ρ i j else (Complex.ofReal (1 - w)) * ρ i j := by
  unfold recordMixture pathCut
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, pinch_apply, id_eq]
  by_cases h : i = j
  · simp only [h, ite_true]
    rw [← add_mul, ← Complex.ofReal_add]
    simp
  · simp [h]

/-- Off-block weight scales by the square of the unrecorded weight. -/
theorem recordMixture_offBlockNormSq {w : ℝ} (hw1 : w ≤ 1)
    (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    offBlockNormSq pathCut (recordMixture w ρ) =
      (1 - w) ^ 2 * offBlockNormSq pathCut ρ := by
  unfold offBlockNormSq
  have hnn : 0 ≤ 1 - w := sub_nonneg.mpr hw1
  have hfactor : ∀ i j : Fin 2,
      (if pathCut i ≠ pathCut j then ‖recordMixture w ρ i j‖ ^ 2 else 0) =
        (1 - w) ^ 2 * (if pathCut i ≠ pathCut j then ‖ρ i j‖ ^ 2 else 0) := by
    intro i j
    by_cases h : i = j
    · simp [pathCut, h]
    · have hne : pathCut i ≠ pathCut j := by simpa [pathCut] using h
      rw [ite_eq_left hne, ite_eq_left hne]
      have happ : recordMixture w ρ i j = (Complex.ofReal (1 - w)) * ρ i j := by
        simpa [h] using recordMixture_apply ρ i j
      rw [happ, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
      ring
  simp_rw [hfactor, ← Finset.mul_sum]

/-- Off-block weight is antitone in the recorded weight, for weights at most `1`. -/
theorem offBlockNormSq_anti {w₁ w₂ : ℝ} (h₁₂ : w₁ ≤ w₂) (h₂ : w₂ ≤ 1)
    (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    offBlockNormSq pathCut (recordMixture w₂ ρ) ≤
      offBlockNormSq pathCut (recordMixture w₁ ρ) := by
  rw [recordMixture_offBlockNormSq h₂ ρ,
    recordMixture_offBlockNormSq (le_trans h₁₂ h₂) ρ]
  have hsq : (1 - w₂) ^ 2 ≤ (1 - w₁) ^ 2 := by
    have hnn₂ : 0 ≤ 1 - w₂ := sub_nonneg.mpr h₂
    have hnn₁ : 0 ≤ 1 - w₁ := sub_nonneg.mpr (le_trans h₁₂ h₂)
    have hle : 1 - w₂ ≤ 1 - w₁ := by linarith
    have habs : |1 - w₂| ≤ |1 - w₁| := by rwa [abs_of_nonneg hnn₂, abs_of_nonneg hnn₁]
    exact (sq_le_sq).mpr habs
  have hnn := offBlockNormSq_nonneg pathCut ρ
  nlinarith

/-- A strictly heavier record strictly cuts a positive path coherence. -/
theorem offBlockNormSq_strictAnti {w₁ w₂ : ℝ} (h₁₂ : w₁ < w₂) (h₂ : w₂ ≤ 1)
    (ρ : Matrix (Fin 2) (Fin 2) ℂ) (hpos : 0 < offBlockNormSq pathCut ρ) :
    offBlockNormSq pathCut (recordMixture w₂ ρ) <
      offBlockNormSq pathCut (recordMixture w₁ ρ) := by
  rw [recordMixture_offBlockNormSq h₂ ρ,
    recordMixture_offBlockNormSq (le_trans h₁₂.le h₂) ρ]
  have hsq : (1 - w₂) ^ 2 < (1 - w₁) ^ 2 := by
    have hnn₂ : 0 ≤ 1 - w₂ := sub_nonneg.mpr h₂
    have hnn₁ : 0 ≤ 1 - w₁ := sub_nonneg.mpr (le_trans h₁₂.le h₂)
    have hlt : 1 - w₂ < 1 - w₁ := by linarith
    have habs : |1 - w₂| < |1 - w₁| := by rwa [abs_of_nonneg hnn₂, abs_of_nonneg hnn₁]
    exact (sq_lt_sq).mpr habs
  exact mul_lt_mul_of_pos_right hsq hpos

/-- Every pressure in the higher caption interval has a strictly smaller coherence
factor than every pressure in the lower one. -/
theorem visibility_orders_pressure_intervals {p₀ : ℝ} (hp₀ : 0 < p₀) {p q : ℝ}
    (hp : (insetALo : ℝ) ≤ p ∧ p ≤ (insetAHi : ℝ))
    (hq : (insetBLo : ℝ) ≤ q ∧ q ≤ (insetBHi : ℝ)) :
    visibilityFactor q p₀ < visibilityFactor p p₀ := by
  have hsep : (insetAHi : ℝ) < (insetBLo : ℝ) := by
    exact_mod_cast inset_intervals_separated.2.2.1
  have hpq : p < q := by linarith
  exact visibilityFactor_strictAnti hp₀ hpq

/-- The same ordering for the fringe visibility of Eq. (5), at any positive `V₀`. -/
theorem fringe_orders_pressure_intervals {V₀ p₀ : ℝ} (hV : 0 < V₀) (hp₀ : 0 < p₀) {p q : ℝ}
    (hp : (insetALo : ℝ) ≤ p ∧ p ≤ (insetAHi : ℝ))
    (hq : (insetBLo : ℝ) ≤ q ∧ q ≤ (insetBHi : ℝ)) :
    fringeVisibility V₀ q p₀ < fringeVisibility V₀ p p₀ := by
  unfold fringeVisibility
  exact mul_lt_mul_of_pos_left (visibility_orders_pressure_intervals hp₀ hp hq) hV

/-- A caption-interval pressure puts the coherence factor strictly inside `(0, 1)`. -/
theorem measured_factor_inside_unit_interval {p₀ : ℝ} (hp₀ : 0 < p₀) {p : ℝ}
    (hp : (insetALo : ℝ) ≤ p) :
    0 < visibilityFactor p p₀ ∧ visibilityFactor p p₀ < 1 := by
  have hpos : (0 : ℝ) < insetALo := by exact_mod_cast inset_intervals_separated.1
  exact visibilityFactor_mem_Ioo (lt_of_lt_of_le hpos hp) hp₀

/-- Both caption intervals meet the mixture hypothesis: their recorded weights lie in `[0, 1]`. -/
theorem recordedWeight_of_insets {p₀ : ℝ} (hp₀ : 0 < p₀) {p : ℝ}
    (hp : (insetALo : ℝ) ≤ p) :
    0 ≤ recordedWeight p p₀ ∧ recordedWeight p p₀ ≤ 1 := by
  have hpos : (0 : ℝ) ≤ insetALo := by exact_mod_cast inset_intervals_separated.1.le
  exact recordedWeight_bounds (le_trans hpos hp) hp₀

/-- Across the two measured pressure intervals, a positive path coherence is strictly
smaller at the higher pressure, where the recorded weight is strictly larger. -/
theorem coherence_falls_across_insets {p₀ : ℝ} (hp₀ : 0 < p₀) {p q : ℝ}
    (hp : (insetALo : ℝ) ≤ p ∧ p ≤ (insetAHi : ℝ))
    (hq : (insetBLo : ℝ) ≤ q ∧ q ≤ (insetBHi : ℝ))
    (ρ : Matrix (Fin 2) (Fin 2) ℂ) (hpos : 0 < offBlockNormSq pathCut ρ) :
    offBlockNormSq pathCut (recordMixture (recordedWeight q p₀) ρ) <
      offBlockNormSq pathCut (recordMixture (recordedWeight p p₀) ρ) := by
  have hsep : (insetAHi : ℝ) < (insetBLo : ℝ) := by
    exact_mod_cast inset_intervals_separated.2.2.1
  have hpq : p < q := by linarith
  have hw : recordedWeight p p₀ < recordedWeight q p₀ :=
    recordedWeight_strictMono hp₀ hpq
  have hp0 : (0 : ℝ) ≤ insetALo := by exact_mod_cast inset_intervals_separated.1.le
  have hq0 : 0 ≤ q := le_trans hp0 (le_trans hp.1 (le_of_lt hpq))
  have hbq := recordedWeight_bounds hq0 hp₀
  exact offBlockNormSq_strictAnti hw hbq.2 ρ hpos

end

end Unification.Anchors.CollisionalDecoherence

#print axioms Unification.Anchors.CollisionalDecoherence.inset_intervals_separated
#print axioms Unification.Anchors.CollisionalDecoherence.fringeVisibility_strictAnti
#print axioms Unification.Anchors.CollisionalDecoherence.visibility_orders_pressure_intervals
#print axioms Unification.Anchors.CollisionalDecoherence.fringe_orders_pressure_intervals
#print axioms Unification.Anchors.CollisionalDecoherence.measured_factor_inside_unit_interval
#print axioms Unification.Anchors.CollisionalDecoherence.recordedWeight_of_insets
#print axioms Unification.Anchors.CollisionalDecoherence.recordMixture_offBlockNormSq
#print axioms Unification.Anchors.CollisionalDecoherence.offBlockNormSq_anti
#print axioms Unification.Anchors.CollisionalDecoherence.coherence_falls_across_insets
