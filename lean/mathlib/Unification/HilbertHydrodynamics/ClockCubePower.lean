import Unification.HilbertHydrodynamics.ShearSpine

/-!
# A forward bound independent of the Galerkin cutoff

The fixed carrier contributes the same energy at both times. With the
sensor initially at rest, only the projected band energy can supply
oscillator energy. Nonnegative damping preserves the bound for all t ≥ 0.
-/

noncomputable section
namespace HilbertSpine.ShearSector

open Unification.PhaseCascade

theorem cube_power_bound (b g ω : ℝ) {γ : ℝ} (hd : 0 ≤ γ) (u : Band)
    (n : ℕ) (hn : 1 ≤ n) (t : ℝ) (ht : 0 ≤ t) :
    ω^2 * (approximation b g ω γ (u, 0, 0) n t).2.1^2 ≤ 2 * ‖u‖^2 := by
  let v := approximation b g ω γ (u, 0, 0) n
  let T := triCube (2*n)
  let E := fun r => jointEnergy T ω (bandField T b (v r).1) (v r).2.1 (v r).2.2
  have ha (r : ℝ) : HasDerivAt E (-γ * (v r).2.2^2) r :=
    galerkin_power (approximation_galerkin b g ω γ (u, 0, 0) n hn) r
  have hmono : Antitone E := by
    refine antitone_of_deriv_nonpos (fun r => (ha r).differentiableAt) ?_
    intro r
    rw [(ha r).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd) (sq_nonneg _)
  have hE (r : ℝ) : E r = b^2 + ‖(v r).1‖^2 + sensorEnergy ω (v r).2.1 (v r).2.2 :=
    band_joint_energy T (cube_carrier hn) b ω (v r).1
      (fun j => approximation_support b g ω γ (u, 0, 0) n hn j r) _ _
  have h0 : v 0 = (bandCut n u, 0, 0) := approximation_zero b g ω γ (u, 0, 0) n
  have hbound := hmono ht
  rw [hE, hE, h0] at hbound
  simp only [sensorEnergy, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, zero_div] at hbound
  change ω^2 * (v t).2.1^2 ≤ 2 * ‖u‖^2
  have hc := pow_le_pow_left₀ (norm_nonneg _) (bandCut_contract n u) 2
  linarith [sq_nonneg ‖(v t).1‖, sq_nonneg (v t).2.2]

theorem cube_small (b g : ℝ) {ω γ : ℝ} (hw : 0 < ω) (hd : 0 ≤ γ) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : Band, ‖u‖ < δ → ∀ n : ℕ, 1 ≤ n → ∀ t : ℝ, 0 ≤ t →
      |(approximation b g ω γ (u, 0, 0) n t).2.1| < ε := by
  refine ⟨ω * ε / 2, by positivity, ?_⟩
  intro u hu n hn t ht
  have hb := cube_power_bound b g ω hd u n hn t ht
  by_contra! hge
  have hlt : 2 * ‖u‖ < ω * |(approximation b g ω γ (u, 0, 0) n t).2.1| := by
    linarith [mul_le_mul_of_nonneg_left hge hw.le]
  have hs := pow_lt_pow_left₀ hlt (by positivity) (by decide : 2 ≠ 0)
  rw [mul_pow, mul_pow, sq_abs] at hs
  nlinarith [sq_nonneg ‖u‖]

end HilbertSpine.ShearSector

#print axioms HilbertSpine.ShearSector.cube_power_bound
#print axioms HilbertSpine.ShearSector.cube_small
