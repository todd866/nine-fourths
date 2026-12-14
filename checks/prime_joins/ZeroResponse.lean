import Unification.PrimeZeroModes
import Unification.ClockRecordTransfer

/-!
# What the Riemann hypothesis supplies to a clock readout

The premise is Mathlib's own RiemannHypothesis, the exact target of
OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis.
This concerns one nontrivial zeta zero at a time.
-/
noncomputable section

namespace PrimeJoins
open Unification.PrimeZeroModes Unification.ClockRecordTransfer

def scaled (k x : ℝ) (ρ : ℂ) : ℝ :=
  ‖readoutFactor k ρ * ((x : ℂ) ^ ρ / ρ)‖ * ‖ρ‖ ^ 2 / Real.sqrt x

theorem scaled_eq (rh : RiemannHypothesis) {ρ : ℂ} (hz : NontrivialZero ρ)
    {x : ℝ} (hx : 0 < x) (k : ℝ) :
    scaled k x ρ = ‖transfer k ρ‖ := by
  have hre := rh ρ hz.1 hz.2.1 hz.2.2
  have hn : ρ ≠ 0 := by intro he; simp [he] at hre
  have hρ := norm_ne_zero_iff.mpr hn
  have hs := (Real.sqrt_pos.mpr hx).ne'
  rw [scaled, norm_mul, weighted_zero_mode_norm (rh_iff_squareRootModes.mp rh) hz hx,
    readoutFactor, norm_div]
  field_simp

/-- A fixed band independent of the zero's height and the scale x.
The lower endpoint is positive at every k > 1. -/
theorem band (rh : RiemannHypothesis) {ρ : ℂ} (hz : NontrivialZero ρ)
    {x k : ℝ} (hx : 0 < x) (hk : 1 < k) :
    0 < k ^ (-(1 / 2 : ℝ)) - 1 / k ∧
    scaled k x ρ ∈ Set.Icc (k ^ (-(1 / 2 : ℝ)) - 1 / k) (k ^ (-(1 / 2 : ℝ)) + 1 / k) := by
  have hre := rh ρ hz.1 hz.2.1 hz.2.2
  have hp := zero_lt_one.trans hk
  have hd : ‖delay k ρ‖ = k ^ (-(1 / 2 : ℝ)) := by rw [delay_norm hp, hre]
  have hi : ‖(k : ℂ)⁻¹‖ = 1 / k := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp, one_div]
  rw [scaled_eq rh hz hx, ← hd]
  refine ⟨sub_pos.mpr (delay_norm_gt hk (by rw [hre]; norm_num)), ?_⟩
  rw [← hi, transfer, norm_sub_rev]
  exact ⟨norm_sub_norm_le _ _, norm_sub_le _ _⟩

end PrimeJoins

#print axioms PrimeJoins.scaled_eq
#print axioms PrimeJoins.band
