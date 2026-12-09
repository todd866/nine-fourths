import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic
import Unification.MeasurementAsErasure
import Unification.RecordRank

/-!
# C₇₀ fringe visibility under collisional decoherence (ILLUSTRATION)

The published fringe factor `V(p) = V₀ exp(-p / p₀)` is strictly decreasing for
`p₀ > 0`, and the higher methane pressure in the Fig. 2 caption has the smaller
factor. No theorem of the block-diagonal cut or of `RecordRank` takes those
pressures as a hypothesis.

Hornberger, Uttenthaler, Brezger, Hackermüller, Arndt and Zeilinger,
*Collisional Decoherence Observed in Matter Wave Interferometry*,
Phys. Rev. Lett. **90**, 160401 (2003), doi `10.1103/PhysRevLett.90.160401`
(Crossref: volume 90, issue 16, article 160401, published online 22 Apr 2003).
C₇₀ in a Talbot–Lau interferometer with background gas. From the author source
arXiv `quant-ph/0303093`:

* Eq. (5), the fringe visibility `V(p) = V₀ exp(-p / p₀)`, in the regime where
  one collision wipes the fringe coherence. No numeric `p₀` is printed, so none
  is entered.
* Fig. 2 caption: methane patterns at `0.05 × 10⁻⁶ mbar` and
  `0.6 × 10⁻⁶ mbar`, with no uncertainties on those two pressures.
* After Fig. 3 the experimental error is described as about 15%, and that
  sentence is the uncertainty on the fitted decoherence pressures `p₀`. It is
  not an endpoint for the Fig. 2 pressures, and it is not used.
* The scattering model is the position-space factor `η(|r − r′|)`, with the
  effective cross section fixed by `C₆`. Table I lists `C₆` values taken from
  other sources; those numbers are not entered.

The object formalized below is that fringe factor. A two-level which-path
mixture is not the interferometer. Complete localization, the case in which
the coherence factor is zero, is the hub pinch: `pinch` sends every off-block
entry to zero, and `block_diagonalisation_as_cut` is that cut. The Fig. 2
pressures leave a factor in `(0, 1)` for every `p₀ > 0`, so they are not that
pinch.

**No hub theorem fits these data.** `block_diagonalisation_as_cut`,
`erasure_content_of_pinching` and `blockRecord_average_heat_ge` ask for a
block map and a density matrix, and the heat bound also asks for a thermal
bath and a readout. `RecordRank.chsh_record_bound` asks for a separable
`RecordRank.JointLaw`. A gas pressure is not a hypothesis of any of them, and
the paper quotes no Bell correlator, so `chsh_record_bound` is not applied.
The which-path cut below is an ILLUSTRATION of that hub pinch on `Fin 2`.
It is not a BRIDGE, and it is not a confirmation that a collision registers a
path. That reading is a conjecture. This repository has no ledger row for it.

The source is right that the fringe factor falls exponentially with pressure
in the one-collision regime. Reading that fall as registration at a
block-diagonal cut is not a theorem of this file.
-/

namespace Unification.Anchors.CollisionalDecoherence

open Unification.MeasurementAsErasure
open scoped ComplexOrder MatrixOrder

noncomputable section

/-- Fig. 2 caption, pattern (a): `0.05 × 10⁻⁶ mbar` of methane. DEFINITION. -/
def insetA : ℚ := 5 / 100

/-- Fig. 2 caption, pattern (b): `0.6 × 10⁻⁶ mbar` of methane. DEFINITION. -/
def insetB : ℚ := 6 / 10

/-- The two caption pressures are positive and strictly ordered. DEFINITION. -/
theorem inset_pressures_ordered : 0 < insetA ∧ insetA < insetB := by
  norm_num [insetA, insetB]

/-- Eq. (5) coherence factor `exp(-p / p₀)`. DEFINITION. -/
def visibilityFactor (p p₀ : ℝ) : ℝ := Real.exp (-p / p₀)

/-- Eq. (5) fringe visibility `V₀` times the coherence factor. DEFINITION. -/
def fringeVisibility (V₀ p p₀ : ℝ) : ℝ := V₀ * visibilityFactor p p₀

/-- PROVED, cf. Hornberger et al. 2003, Eq. (5): for `p₀ > 0` the coherence
factor is strictly decreasing. -/
theorem visibilityFactor_strictAnti {p₀ : ℝ} (hp₀ : 0 < p₀) :
    StrictAnti (visibilityFactor · p₀) := by
  intro p q hpq
  unfold visibilityFactor
  rw [Real.exp_lt_exp, neg_div, neg_div]
  exact neg_lt_neg (div_lt_div_of_pos_right hpq hp₀)

/-- PROVED, cf. Hornberger et al. 2003, Eq. (5): a positive vacuum visibility
keeps the fringe visibility strictly decreasing. -/
theorem fringeVisibility_strictAnti {V₀ p₀ : ℝ} (hV : 0 < V₀) (hp₀ : 0 < p₀) :
    StrictAnti (fringeVisibility V₀ · p₀) := by
  intro p q hpq
  unfold fringeVisibility
  exact mul_lt_mul_of_pos_left (visibilityFactor_strictAnti hp₀ hpq) hV

/-- PROVED, cf. Hornberger et al. 2003, Eq. (5): at every positive pressure the
coherence factor lies strictly between `0` and `1`. -/
theorem visibilityFactor_mem_Ioo {p p₀ : ℝ} (hp : 0 < p) (hp₀ : 0 < p₀) :
    0 < visibilityFactor p p₀ ∧ visibilityFactor p p₀ < 1 := by
  unfold visibilityFactor
  refine ⟨Real.exp_pos _, ?_⟩
  rw [Real.exp_lt_one_iff, neg_div]
  exact neg_lt_zero.mpr (div_pos hp hp₀)

/-- PROVED, cf. Hornberger et al. 2003, Eq. (5) and Fig. 2: the higher caption
pressure has the strictly smaller coherence factor, for every `p₀ > 0`. -/
theorem caption_visibility_ordered {p₀ : ℝ} (hp₀ : 0 < p₀) :
    visibilityFactor (insetB : ℝ) p₀ < visibilityFactor (insetA : ℝ) p₀ := by
  have hlt : (insetA : ℝ) < insetB := by exact_mod_cast inset_pressures_ordered.2
  exact visibilityFactor_strictAnti hp₀ hlt

/-- PROVED, cf. Hornberger et al. 2003, Eq. (5) and Fig. 2: the same ordering
for the fringe visibility, at every positive `V₀`. -/
theorem caption_fringe_ordered {V₀ p₀ : ℝ} (hV : 0 < V₀) (hp₀ : 0 < p₀) :
    fringeVisibility V₀ (insetB : ℝ) p₀ < fringeVisibility V₀ (insetA : ℝ) p₀ := by
  unfold fringeVisibility
  exact mul_lt_mul_of_pos_left (caption_visibility_ordered hp₀) hV

/-- PROVED, cf. Hornberger et al. 2003, Eq. (5) and Fig. 2: both caption
pressures put the coherence factor strictly inside `(0, 1)`. -/
theorem caption_factor_mem_Ioo {p₀ : ℝ} (hp₀ : 0 < p₀) :
    0 < visibilityFactor (insetA : ℝ) p₀ ∧ visibilityFactor (insetA : ℝ) p₀ < 1 ∧
      0 < visibilityFactor (insetB : ℝ) p₀ ∧ visibilityFactor (insetB : ℝ) p₀ < 1 := by
  have hA : (0 : ℝ) < insetA := by exact_mod_cast inset_pressures_ordered.1
  have hB : (0 : ℝ) < insetB := by
    exact_mod_cast lt_trans inset_pressures_ordered.1 inset_pressures_ordered.2
  exact ⟨(visibilityFactor_mem_Ioo hA hp₀).1, (visibilityFactor_mem_Ioo hA hp₀).2,
    (visibilityFactor_mem_Ioo hB hp₀).1, (visibilityFactor_mem_Ioo hB hp₀).2⟩

/-- ILLUSTRATION. Two indices, each its own block, supplied to the hub cut.
Not the Talbot–Lau gratings. DEFINITION of that index map. -/
def whichPathBlocks : Fin 2 → Fin 2 := id

/-- ILLUSTRATION of complete localization: the hub norm of the pinch is zero,
by `pinch_isBlockDiagonal` and `offBlockNormSq_eq_zero_iff`. The Fig. 2
pressures are not hypotheses. -/
theorem whichPath_pinch_offBlock_zero (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    offBlockNormSq whichPathBlocks (pinch whichPathBlocks ρ) = 0 :=
  (offBlockNormSq_eq_zero_iff whichPathBlocks _).mpr
    (pinch_isBlockDiagonal whichPathBlocks ρ)

/-- ILLUSTRATION. Complete localization on `whichPathBlocks` is the hub theorem
`block_diagonalisation_as_cut`, not a local mixture. The Fig. 2 pressures do
not meet a hypothesis of this theorem: it asks for a block map, a pointer, and
a density matrix. `RecordRank.chsh_record_bound` is not applied. -/
theorem whichPath_complete_localization (b₀ : Fin 2) (ρ : DensityMatrix (Fin 2)) :
    (pinch whichPathBlocks ρ.mat).trace = ρ.mat.trace ∧
      pinch whichPathBlocks (pinch whichPathBlocks ρ.mat) = pinch whichPathBlocks ρ.mat ∧
      (pinch whichPathBlocks ρ.mat).PosSemidef ∧
      (∀ i j : Fin 2, pinch whichPathBlocks ρ.mat i j =
        if whichPathBlocks i = whichPathBlocks j then ρ.mat i j else 0) ∧
      partialTraceRight (measurementDilation whichPathBlocks b₀ ρ.mat) =
        pinch whichPathBlocks ρ.mat ∧
      partialTraceLeft (measurementDilation whichPathBlocks b₀ ρ.mat) =
        Matrix.diagonal (fun b : Fin 2 => ((blockDist whichPathBlocks ρ).prob b : ℂ)) :=
  block_diagonalisation_as_cut whichPathBlocks b₀ ρ

end

end Unification.Anchors.CollisionalDecoherence

#print axioms Unification.Anchors.CollisionalDecoherence.inset_pressures_ordered
#print axioms Unification.Anchors.CollisionalDecoherence.visibilityFactor_strictAnti
#print axioms Unification.Anchors.CollisionalDecoherence.fringeVisibility_strictAnti
#print axioms Unification.Anchors.CollisionalDecoherence.visibilityFactor_mem_Ioo
#print axioms Unification.Anchors.CollisionalDecoherence.caption_visibility_ordered
#print axioms Unification.Anchors.CollisionalDecoherence.caption_fringe_ordered
#print axioms Unification.Anchors.CollisionalDecoherence.caption_factor_mem_Ioo
#print axioms Unification.Anchors.CollisionalDecoherence.whichPath_pinch_offBlock_zero
#print axioms Unification.Anchors.CollisionalDecoherence.whichPath_complete_localization
