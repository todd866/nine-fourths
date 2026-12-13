import Unification.HilbertHydrodynamics.TwoChannel

/-!
For a closed triad the bilinear channel transforms with the opposite
translation phase to the linear channel. Conjugating one puts both
channels in the same phase. Their interference gives the cubic flux
without using an external phase reference.
-/

noncomputable section
namespace HilbertSpine

open Filter Unification Unification.Triads Unification.OnsagerFlux
open scoped Topology

abbrev Triple (T : Truncation) := T.K × T.K × T.K

def channels (T : Truncation) (u : ModeField T) (t : Triple T) : ChannelVec :=
  ![star (cDot (u t.2.1) (u t.2.2)), kDot t.2.1.val (u t.1)]

/-- An unnormalized positive matrix. Its intensity is retained. -/
def interference (T : Truncation) (u : ModeField T) (t : Triple T) : ChannelMat :=
  dyad (channels T u t)

theorem common_phase (T : Truncation) (u : ModeField T)
    {t : Triple T} (ht : t ∈ closedTriads T) (s : Fin 3 → ℝ) :
    channels T (translate T s u) t = phaseFactor t.1.val s • channels T u t := by
  have h : t.2.1.val + t.2.2.val = -t.1.val := by
    have e := (Finset.mem_filter.mp ht).2
    rw [add_assoc] at e
    exact eq_neg_of_add_eq_zero_right e
  ext i
  fin_cases i
  · change star (cDot (phaseFactor t.2.1.val s • u t.2.1)
      (phaseFactor t.2.2.val s • u t.2.2)) =
        phaseFactor t.1.val s * star (cDot (u t.2.1) (u t.2.2))
    rw [cDot_smul_left, cDot_smul_right, ← mul_assoc, ← phaseFactor_add, h,
      phaseFactor_neg_eq_conj, star_mul', starRingEnd_apply, star_star]
  · exact kDot_smul _ _ _

theorem invariant (T : Truncation) (u : ModeField T)
    {t : Triple T} (ht : t ∈ closedTriads T) (s : Fin 3 → ℝ) :
    interference T (translate T s u) t = interference T u t := by
  have h : star (phaseFactor t.1.val s) = (phaseFactor t.1.val s)⁻¹ :=
    (phaseFactor_neg_eq_conj _ _).symm.trans (phaseFactor_neg _ _)
  unfold interference
  rw [common_phase T u ht s]
  ext i j
  simp only [dyad, Pi.smul_apply, smul_eq_mul, star_mul', h]
  field_simp [phaseFactor_ne_zero]

theorem cross_term (T : Truncation) (u : ModeField T) (t : Triple T) :
    interference T u t 1 0 =
      kDot t.2.1.val (u t.1) * cDot (u t.2.1) (u t.2.2) := by
  change _ * star (star _) = _
  rw [star_star]
  rfl

def fluxFromTriads (T : Truncation) (K : ℝ) (A : Triple T → ChannelMat) : ℝ :=
  ∑ t ∈ closedTriads T, (1 / 2 : ℝ) *
    (lowPassWeight K t.2.2.val - lowPassWeight K t.2.1.val) *
    (Complex.I * A t 1 0).re

theorem triad_flux (T : Truncation) (K : ℝ) {u : ModeField T}
    (hi : IsIncomp T u) (hr : IsReal T u) :
    fluxFromTriads T K (interference T u) = energyFlux3 T K u := by
  rw [energyFlux3_eq_energyFlux, energyFlux_eq_symm_triad_sum (truncOfTriads T) K (u := u) hi hr]
  apply Finset.sum_congr rfl
  intro t _
  rw [cross_term, ← mul_assoc]
  rfl

theorem invariant_limit {u : Field} (hu : physical u) {K : ℝ} (hK : 0 < K) :
    Tendsto (fun n => fluxFromTriads (triCube n) K
      (interference (triCube n) (restrictCube n (coeff u)))) atTop
      (𝓝 (energyFluxInf K (coeff u))) := by
  apply (energyFlux_restrictCube_tendsto hK hu.1 hu.2 (square u)).congr'
  exact .of_forall fun n => (triad_flux (triCube n) K (u := restrictCube n (coeff u))
    (restrictCube_isIncomp n hu.1) (restrictCube_isReal n hu.2)).symm

end HilbertSpine

#print axioms HilbertSpine.common_phase
#print axioms HilbertSpine.invariant
#print axioms HilbertSpine.cross_term
#print axioms HilbertSpine.triad_flux
#print axioms HilbertSpine.invariant_limit
