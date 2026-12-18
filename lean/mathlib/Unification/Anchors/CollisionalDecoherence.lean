import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic
import Unification.MeasurementAsErasure
import Unification.RecordRank

/-!
# Pressure-dependent fringe visibility and two-state pinching

The fringe factor decreases strictly with pressure for `p₀ > 0`. The predicted visibility
also decreases strictly when both `V₀ > 0` and `p₀ > 0`.

The comparisons at the two methane pressures use common parameter values.

*Collisional Decoherence Observed in Matter Wave Interferometry*, Phys. Rev. Lett. **90**,
160401 (2003), doi `10.1103/PhysRevLett.90.160401`, arXiv `quant-ph/0303093`.
Eq. (5) gives the fringe visibility in the regime where one collision suppresses coherence
at the relevant path separations. The Fig. 2 pressures are `0.05` and `0.6` in units of
`10⁻⁶ mbar`. The calculation leaves `p₀` unspecified in the same units. The paper attributes
the main experimental error to about 15% uncertainty in pressure measurement. Its scattering
calculation uses `C₆` and velocity-dependent inputs.

The pressure lemmas evaluate Eq. (5) at the two caption pressures. The matrix lemmas specialize
`pinch` to two singleton blocks. Identifying that map with the experimental scattering process
would require a relation between the scattering dynamics and the two-state matrix.
-/

namespace Unification.Anchors.CollisionalDecoherence

open Unification.MeasurementAsErasure
open scoped ComplexOrder MatrixOrder

noncomputable section

/-- Fig. 2 caption, pattern (a): `0.05 × 10⁻⁶ mbar` of methane. DEFINITION. -/
def insetA : ℚ := 5 / 100

/-- Fig. 2 caption, pattern (b): `0.6 × 10⁻⁶ mbar` of methane. DEFINITION. -/
def insetB : ℚ := 6 / 10

/-- The two methane pressures in Fig. 2 satisfy `0 < insetA < insetB`, in units of
`10⁻⁶ mbar`. -/
theorem inset_pressures_ordered : 0 < insetA ∧ insetA < insetB := by
  norm_num [insetA, insetB]

/-- The pressure-dependent visibility factor `exp(-p / p₀)` in Eq. (5). -/
def visibilityFactor (p p₀ : ℝ) : ℝ := Real.exp (-p / p₀)

/-- The predicted fringe visibility in Eq. (5), with vacuum visibility `V₀`. -/
def fringeVisibility (V₀ p p₀ : ℝ) : ℝ := V₀ * visibilityFactor p p₀

/-- For `0 < p₀`, the visibility factor in Eq. (5) is strictly decreasing in `p`. -/
theorem visibilityFactor_strictAnti {p₀ : ℝ} (hp₀ : 0 < p₀) :
    StrictAnti (visibilityFactor · p₀) := by
  intro p q hpq
  unfold visibilityFactor
  rw [Real.exp_lt_exp, neg_div, neg_div]
  exact neg_lt_neg (div_lt_div_of_pos_right hpq hp₀)

/-- For `0 < V₀` and `0 < p₀`, the fringe visibility in Eq. (5) is strictly decreasing
in `p`. -/
theorem fringeVisibility_strictAnti {V₀ p₀ : ℝ} (hV : 0 < V₀) (hp₀ : 0 < p₀) :
    StrictAnti (fringeVisibility V₀ · p₀) := by
  intro p q hpq
  unfold fringeVisibility
  exact mul_lt_mul_of_pos_left (visibilityFactor_strictAnti hp₀ hpq) hV

/-- For `0 < p` and `0 < p₀`, the visibility factor lies strictly between zero and one. -/
theorem visibilityFactor_mem_Ioo {p p₀ : ℝ} (hp : 0 < p) (hp₀ : 0 < p₀) :
    0 < visibilityFactor p p₀ ∧ visibilityFactor p p₀ < 1 := by
  unfold visibilityFactor
  refine ⟨Real.exp_pos _, ?_⟩
  rw [Real.exp_lt_one_iff, neg_div]
  exact neg_lt_zero.mpr (div_pos hp hp₀)

/-- For a common positive `p₀`, Eq. (5) gives a smaller visibility factor at `insetB`
than at `insetA`. -/
theorem caption_visibilityFactor_ordered {p₀ : ℝ} (hp₀ : 0 < p₀) :
    visibilityFactor (insetB : ℝ) p₀ < visibilityFactor (insetA : ℝ) p₀ := by
  have hlt : (insetA : ℝ) < insetB := by exact_mod_cast inset_pressures_ordered.2
  exact visibilityFactor_strictAnti hp₀ hlt

@[deprecated caption_visibilityFactor_ordered (since := "2026-12-11")]
alias caption_visibility_ordered := caption_visibilityFactor_ordered

/-- For common positive `V₀` and `p₀`, Eq. (5) predicts lower fringe visibility at
`insetB` than at `insetA`. -/
theorem caption_fringe_ordered {V₀ p₀ : ℝ} (hV : 0 < V₀) (hp₀ : 0 < p₀) :
    fringeVisibility V₀ (insetB : ℝ) p₀ < fringeVisibility V₀ (insetA : ℝ) p₀ := by
  unfold fringeVisibility
  exact mul_lt_mul_of_pos_left (caption_visibilityFactor_ordered hp₀) hV

/-- For `0 < p₀`, the visibility factor lies strictly between zero and one at each
Fig. 2 pressure. -/
theorem caption_factor_mem_Ioo {p₀ : ℝ} (hp₀ : 0 < p₀) :
    0 < visibilityFactor (insetA : ℝ) p₀ ∧ visibilityFactor (insetA : ℝ) p₀ < 1 ∧
      0 < visibilityFactor (insetB : ℝ) p₀ ∧ visibilityFactor (insetB : ℝ) p₀ < 1 := by
  have hA : (0 : ℝ) < insetA := by exact_mod_cast inset_pressures_ordered.1
  have hB : (0 : ℝ) < insetB := by
    exact_mod_cast lt_trans inset_pressures_ordered.1 inset_pressures_ordered.2
  exact ⟨(visibilityFactor_mem_Ioo hA hp₀).1, (visibilityFactor_mem_Ioo hA hp₀).2,
    (visibilityFactor_mem_Ioo hB hp₀).1, (visibilityFactor_mem_Ioo hB hp₀).2⟩

/-- The identity map on `Fin 2` assigns each index to its own block. -/
def whichPathBlocks : Fin 2 → Fin 2 := id

/-- For any complex two-by-two matrix, pinching into singleton blocks gives zero
squared off-block norm. -/
theorem whichPath_pinch_offBlock_zero (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    offBlockNormSq whichPathBlocks (pinch whichPathBlocks ρ) = 0 :=
  (offBlockNormSq_eq_zero_iff whichPathBlocks _).mpr
    (pinch_isBlockDiagonal whichPathBlocks ρ)

/-- For a two-state density matrix, pinching into singleton blocks preserves trace and
positivity, is idempotent, and deletes the off-diagonal entries. The dilation has the pinched
state and the diagonal block probabilities as its marginals. -/
theorem whichPath_block_diagonalisation_as_cut (b₀ : Fin 2) (ρ : DensityMatrix (Fin 2)) :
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

@[deprecated whichPath_block_diagonalisation_as_cut (since := "2026-12-11")]
alias whichPath_complete_localization := whichPath_block_diagonalisation_as_cut

end

end Unification.Anchors.CollisionalDecoherence

#print axioms Unification.Anchors.CollisionalDecoherence.inset_pressures_ordered
#print axioms Unification.Anchors.CollisionalDecoherence.visibilityFactor_strictAnti
#print axioms Unification.Anchors.CollisionalDecoherence.fringeVisibility_strictAnti
#print axioms Unification.Anchors.CollisionalDecoherence.visibilityFactor_mem_Ioo
#print axioms Unification.Anchors.CollisionalDecoherence.caption_visibilityFactor_ordered
#print axioms Unification.Anchors.CollisionalDecoherence.caption_fringe_ordered
#print axioms Unification.Anchors.CollisionalDecoherence.caption_factor_mem_Ioo
#print axioms Unification.Anchors.CollisionalDecoherence.whichPath_pinch_offBlock_zero
#print axioms Unification.Anchors.CollisionalDecoherence.whichPath_block_diagonalisation_as_cut
