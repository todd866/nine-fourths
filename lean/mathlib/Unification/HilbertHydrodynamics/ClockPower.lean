import Unification.HilbertHydrodynamics.ShearSpine
import Unification.HilbertHydrodynamics.ClockWindow

/-!
# Uniform control of an initially resting sensor

For a positive restoring frequency and nonnegative damping, the energy
estimate bounds all three observations at once for every future time.
The same initial tolerance works for any shear speed and coupling.
-/

namespace HilbertSpine.ShearSector

/-- The sensor's displacement, velocity and adjacent band reading remain
small for all forward times when the initial band norm is small. -/
theorem forward_small (b g : ℝ) {ω γ : ℝ} (hw : 0 < ω) (hd : 0 ≤ γ)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : Band, ‖u‖ < δ → ∀ t : ℝ, 0 ≤ t →
      ‖bandObservation b g ω γ t u‖ < ε := by
  refine ⟨min (ε / 2) (ω * ε / 2), by positivity, ?_⟩
  intro u hu t ht
  obtain ⟨x, q, p, hx, hq, hp, h⟩ := band_exists b g ω γ u 0 0
  subst u
  have hen := band_nonincrease h hd ht
  simp only [sensorEnergy, hq, hp, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, add_zero, zero_div] at hen
  obtain ⟨hu₁, hu₂⟩ := lt_min_iff.mp hu
  have hv := (sq_lt_sq₀ (norm_nonneg _) (show 0 ≤ ε / 2 by positivity)).mpr hu₁
  have hwv := (sq_lt_sq₀ (norm_nonneg _) (show 0 ≤ ω * ε / 2 by positivity)).mpr hu₂
  have hqpos : 0 ≤ ω ^ 2 * q t ^ 2 := by positivity
  rw [bandObservation_apply h hq hp]
  simp only [Prod.norm_def, max_lt_iff, Real.norm_eq_abs]
  refine ⟨?_, ?_, ?_⟩
  · apply lt_of_mul_lt_mul_left _ hw.le
    apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, sq_abs]
    nlinarith only [hen, hwv, sq_nonneg (p t), sq_nonneg ‖x t‖, sq_nonneg ‖x 0‖]
  · apply (sq_lt_sq₀ (abs_nonneg _) he.le).mp
    rw [sq_abs]
    nlinarith only [hen, hv, hqpos, sq_nonneg ‖x t‖, sq_nonneg ‖x 0‖]
  · rw [← Real.norm_eq_abs]
    refine (lp.norm_apply_le_norm (by norm_num) (x t) 2).trans_lt ?_
    apply (sq_lt_sq₀ (norm_nonneg _) he.le).mp
    nlinarith only [hen, hv, hqpos, sq_nonneg (p t), sq_nonneg ‖x 0‖]

end HilbertSpine.ShearSector

#print axioms HilbertSpine.ShearSector.forward_small
