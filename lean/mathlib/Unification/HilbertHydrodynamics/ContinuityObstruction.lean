import Unification.HilbertHydrodynamics.HilbertModes
import Unification.RecordAnomaly

/-!
The completion used for the energy norm does not support a jointly
continuous raw triad interaction. A fixed filtered energy flux can
nevertheless have a limit. The two questions have different quantifiers.
-/

noncomputable section
namespace HilbertSpine

open Filter Unification Unification.Triads Unification.InfiniteWhole
open Unification.RecordAnomaly Unification.OnsagerFlux
open scoped Topology

/-- Move the same real solenoidal six-mode data to frequencies scaled by 3^t. -/
def block (v : SolenoidalRealSpace witnessTrunc) (t : ℕ) : FullSolenoidalRealSpace :=
  let f := embedFullSol witnessTrunc v
  ⟨scaledField t f.val, scaledField_incomp t f.property.1, scaledField_real t f.property.2⟩

theorem block_energy (v : SolenoidalRealSpace witnessTrunc) (t : ℕ) :
    ‖sol (block v t)‖ ^ 2 =
      ∑ k ∈ witnessK, modeNorm (embedFullMode witnessTrunc v.val k) ^ 2 := by
  let f := embedFullMode witnessTrunc v.val
  have hinj : Function.Injective (scaleWave ((3 : ℤ) ^ t)) := by
    intro x y h
    ext j
    exact mul_left_cancel₀ (by positivity : (3 : ℤ) ^ t ≠ 0) (congrFun h j)
  have h := (energy (sol (block v t))).unique
    (hasSum_sum_of_ne_finset_zero (s := witnessK.image (scaleWave ((3 : ℤ) ^ t))) (by
      intro k hk
      change modeNorm (scaledField t f k) ^ 2 = 0
      rw [scaledField_apply_of_not_mem t f hk, modeNorm_zero]
      norm_num))
  rw [h, Finset.sum_image hinj.injOn]
  refine Finset.sum_congr rfl fun k hk => ?_
  change modeNorm (scaledField t f (scaleWave ((3 : ℤ) ^ t) k)) ^ 2 = _
  rw [scaledField_apply_scaleWave t f hk]

/-- Each factor has norm proportional to 3^(-n) at frequency scale 3^(3n). -/
def shrinking (v : SolenoidalRealSpace witnessTrunc) (n : ℕ) : FullSolenoidalRealSpace :=
  ((3 : ℝ) ^ n)⁻¹ • block v (n * 3)

theorem shrinking_limit (v : SolenoidalRealSpace witnessTrunc) :
    Tendsto (fun n => sol (shrinking v n)) atTop (𝓝 0) := by
  have he (n : ℕ) : ‖sol (block v (n * 3))‖ = ‖sol (block v 0)‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      ((block_energy v _).trans (block_energy v _).symm)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have ht := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3)).inv_tendsto_atTop
  have ha (n : ℕ) : ‖((3 : ℝ) ^ n)⁻¹‖ = ((3 : ℝ) ^ n)⁻¹ :=
    Real.norm_of_nonneg (by positivity)
  simpa only [shrinking, map_smul, norm_smul, ha, he, zero_mul, Pi.inv_apply] using
    ht.mul_const ‖sol (block v 0)‖

private theorem recover (v : SolenoidalRealSpace witnessTrunc) :
    restrictField witnessTrunc (embedFullSol witnessTrunc v).val = v.val := by
  funext k
  exact (embedFullMode_apply _ _ _).trans (dite_eq_left k.property)

set_option maxHeartbeats 800000 in
theorem block_action (v w : SolenoidalRealSpace witnessTrunc) (t : ℕ) :
    fullTriadLaw (block v t) (block v t) (block w t) =
      (3 : ℝ) ^ t * (triForm witnessTrunc v.val v.val w.val).re := by
  have raw (a b c : FullSolenoidalRealSpace) :
      fullTriadLaw a b c = (fullTriForm a.val b.val c.val).re := rfl
  rw [raw]
  simp only [block]
  rw [fullTriForm_scaled_blocks t t t _ _ _
    (embedFullSol witnessTrunc w).property.1 (embedFullSol witnessTrunc w).property.2,
    ite_eq_left ⟨rfl, rfl⟩, recover, recover]
  have hp : ((3 : ℤ) ^ t : ℂ) = (((3 : ℝ) ^ t : ℝ) : ℂ) := by simp
  rw [hp, Complex.re_ofReal_mul]

theorem shrinking_action (v w : SolenoidalRealSpace witnessTrunc) (n : ℕ) :
    fullTriadLaw (shrinking v n) (shrinking v n) (shrinking w n) =
      (triForm witnessTrunc v.val v.val w.val).re := by
  simp only [shrinking, map_smul, LinearMap.smul_apply, smul_eq_mul, block_action, pow_mul]
  field_simp

/-- Even a nonlinear extension agreeing on the finite core is discontinuous
at the origin. The diagonal energy cancellation does not bound mixed tests. -/
theorem no_continuous_extension (F : Field × Field × Field → ℝ)
    (agree : ∀ a b c, F (sol a, sol b, sol c) = fullTriadLaw a b c) :
    ¬ ContinuousAt F (0, 0, 0) := by
  intro hc
  let v : SolenoidalRealSpace witnessTrunc :=
    ⟨stretchWitness witnessTrunc, stretchWitness_isIncomp _, stretchWitness_isReal _⟩
  let w : SolenoidalRealSpace witnessTrunc :=
    ⟨negLaplacianMode witnessTrunc v.val, negLaplacianMode_isIncomp _ v.property.1,
      negLaplacianMode_isReal _ v.property.2⟩
  have hw : triForm witnessTrunc v.val v.val w.val = -2 :=
    stretchWitness_triForm_negLaplacian _ (Finset.Subset.refl _)
  have hz : F (0, 0, 0) = 0 := by simpa using agree 0 0 0
  have hv := shrinking_limit v
  have ht := hc.tendsto.comp (hv.prodMk_nhds (hv.prodMk_nhds (shrinking_limit w)))
  have bad : Tendsto (fun _ : ℕ => (-2 : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, agree, shrinking_action, hw, Complex.neg_re,
      Complex.re_ofNat, hz] using ht
  have he : (-2 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds bad
  norm_num at he

end HilbertSpine

#print axioms HilbertSpine.block_energy
#print axioms HilbertSpine.shrinking_limit
#print axioms HilbertSpine.block_action
#print axioms HilbertSpine.shrinking_action
#print axioms HilbertSpine.no_continuous_extension
