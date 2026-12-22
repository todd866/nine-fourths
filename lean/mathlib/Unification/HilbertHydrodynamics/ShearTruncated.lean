import Unification.HilbertHydrodynamics.ShearConsistency

/-!
# A masked shear trajectory solves the finite Galerkin equations

Here the bilateral chain itself evolves with zeros outside the mask.
The two endpoint equations therefore agree with their finite convolution,
even when a neighbor is missing. This also covers disconnected masks.
The fluid viscosity is zero. The detector may be damped.
-/

noncomputable section
namespace HilbertSpine.ShearSector

open Unification Unification.Triads Filter

def GlobalGalerkin (T : Truncation) (g ω γ : ℝ)
    (u : ℝ → ModeField T) (q p : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, IsIncomp T (u t) ∧ IsReal T (u t) ∧
    HasDerivAt u ((-navierQuad T (u t) (u t) + viscousTerm T 0 (u t)) -
      (g * p t) • pickup T) t ∧
    HasDerivAt q (p t) t ∧
    HasDerivAt p (g * work T (pickup T) (u t) - ω^2 * q t - γ * p t) t

variable {b g ω γ : ℝ} {x : ℝ → Band} {q p : ℝ → ℝ}

/-- The two branches at a retained index have the same real amplitude.
A missing adjacent mode contributes exactly zero to the projected force. -/
theorem truncated_fluid (T : Truncation) (hc : carrier ∈ T.K)
    (hk : ∀ j t, R j ∉ T.K → x t j = 0)
    (hx : ∀ j t, HasDerivAt (fun s => x s j)
      (if R j ∈ T.K then b * (x t (j-1) - x t (j+1)) -
        g * p t * (if j = 1 then 1 else 0) else 0) t) (t : ℝ) :
    HasDerivAt (fun s => bandField T b (x s))
      (-navierQuad T (bandField T b (x t)) (bandField T b (x t)) -
        (g * p t) • pickup T) t := by
  have masked (j : ℤ) : bandMask T (x t) j = x t j := by
    by_cases hj : R j ∈ T.K
    · exact ite_eq_left hj
    · simp [bandMask, hj, hk j t hj]
  rw [band_closure T hc, ← band_pickup T]
  apply hasDerivAt_pi.mpr
  intro k
  simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, bandField]
  by_cases hm : ∃ j : ℤ, k.val = R j ∨ k.val = -R j
  · obtain ⟨j,hj⟩ := hm
    have hmem : R j ∈ T.K := by
      rcases hj with e | e
      · rw [← e]
        exact k.property
      · simpa only [e, neg_neg] using T.neg_mem k.property
    have hd := hx j t
    rw [ite_eq_left hmem] at hd
    simp_rw [band_signed_value hj]
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · refine hd.ofReal_comp.congr_deriv ?_
      simp [bandDiff, masked, Complex.real_smul]
      split_ifs <;> simp <;> ring
    · simpa using hasDerivAt_const t (0 : ℂ)
    · simpa using hasDerivAt_const t (0 : ℂ)
  · have hp : k.val ∉ Set.range R := by
      rintro ⟨j,hj⟩
      exact hm ⟨j, Or.inl hj.symm⟩
    have hn : -k.val ∉ Set.range R := by
      rintro ⟨j,hj⟩
      exact hm ⟨j, Or.inr (by rw [hj, neg_neg])⟩
    have hz (u : ℤ → ℝ) : W 0 u k.val = 0 := by
      funext i
      fin_cases i <;> simp [W, band_signal_off u hp hn, shear]
    rw [hz, hz, smul_zero, neg_zero, sub_zero]
    simp_rw [W, band_signal_off _ hp hn]
    exact hasDerivAt_const _ _

/-- An all-time solution on the zero-extended band lifts to the full
finite field and exchanges power with the same retained cosine pickup. -/
theorem truncated_galerkin (T : Truncation) (hc : carrier ∈ T.K) (h1 : R 1 ∈ T.K)
    (hk : ∀ j t, R j ∉ T.K → x t j = 0)
    (hx : ∀ j t, HasDerivAt (fun s => x s j)
      (if R j ∈ T.K then b * (x t (j-1) - x t (j+1)) -
        g * p t * (if j = 1 then 1 else 0) else 0) t)
    (hq : ∀ t, HasDerivAt q (p t) t)
    (hp : ∀ t, HasDerivAt p (2 * g * x t 1 - ω^2 * q t - γ * p t) t) :
    GlobalGalerkin T g ω γ (fun t => bandField T b (x t)) q p := by
  intro t
  refine ⟨band_solenoidal _ _ _, band_real _ _ _, ?_, hq t, ?_⟩
  · have hz : viscousTerm T 0 (bandField T b (x t)) = 0 := by
      funext k
      simp [viscousTerm]
    rw [hz, add_zero]
    exact truncated_fluid T hc hk hx t
  · rw [band_feedback T h1]
    exact (hp t).congr_deriv (by ring)

variable {T : Truncation} {u : ℝ → ModeField T}

theorem galerkin_coupled (h : GlobalGalerkin T g ω γ u q p) :
    Coupled T 0 g ω γ (pickup T) (work T (pickup T)) u q p :=
  Eventually.of_forall h

/-- No endpoint loss remains. All internal transfer cancels. -/
theorem galerkin_power (h : GlobalGalerkin T g ω γ u q p) (t : ℝ) :
    HasDerivAt (fun s => jointEnergy T ω (u s) (q s) (p s)) (-γ * (p t)^2) t := by
  obtain ⟨hi, hr, hu, hq, hp⟩ := h t
  have hf := fluid_power T 0 (g * p t) (pickup T) hi hr hu
  have hs := sensor_power ω γ (g * work T (pickup T) (u t)) hq hp
  unfold jointEnergy
  convert hf.fun_add hs using 1
  ring

end HilbertSpine.ShearSector

#print axioms HilbertSpine.ShearSector.truncated_fluid
#print axioms HilbertSpine.ShearSector.truncated_galerkin
#print axioms HilbertSpine.ShearSector.galerkin_coupled
#print axioms HilbertSpine.ShearSector.galerkin_power
