import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! # Thermal resolution of two excited sectors

Two independent ancillary systems have excited-to-ground partition ratios
`a,b` at the chosen inverse temperature and share the phase `z` at one
excitation. Their product has a ground sector, two single excitations and
one double excitation. The estimate holds simultaneously at all phases.
-/

namespace Unification.ClockThermalResolution

noncomputable def thermalFactor (a b : ℝ) (z : ℂ) : ℂ :=
  (1 + (a : ℂ) * z) * (1 + (b : ℂ) * z) / (((1 + a) * (1 + b) : ℝ) : ℂ)

noncomputable def excitedProbability (a b : ℝ) : ℝ :=
  (a + b + a*b) / ((1 + a) * (1 + b))

/-- A normalized clock return differs from the ground return by at most twice
the probability of at least one excitation, uniformly on the unit circle. -/
theorem thermalFactor_sub_one_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {z : ℂ} (hz : ‖z‖ = 1) :
    ‖thermalFactor a b z - 1‖ ≤ 2 * excitedProbability a b := by
  have hden : 0 < (1 + a) * (1 + b) := by positivity
  have hdenC : (((1 + a) * (1 + b) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hden.ne'
  have expand : thermalFactor a b z - 1 =
      (((a+b : ℝ) : ℂ) * (z-1) + ((a*b : ℝ) : ℂ) * (z^2-1)) /
        (((1+a)*(1+b) : ℝ) : ℂ) := by
    unfold thermalFactor
    field_simp
    push_cast
    ring
  have h₁ : ‖z - 1‖ ≤ 2 := (norm_sub_le z (1 : ℂ)).trans_eq (by rw [hz, norm_one]; norm_num)
  have h₂ : ‖z^2 - 1‖ ≤ 2 := (norm_sub_le (z^2) (1 : ℂ)).trans_eq (by
    rw [Complex.norm_pow, hz, norm_one]; norm_num)
  rw [expand, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hden]
  unfold excitedProbability
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hden.le
  calc
    _ ≤ ‖((a+b : ℝ) : ℂ) * (z-1)‖ + ‖((a*b : ℝ) : ℂ) * (z^2-1)‖ := norm_add_le _ _
    _ = (a+b) * ‖z-1‖ + (a*b) * ‖z^2-1‖ := by
      rw [Complex.norm_mul, Complex.norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (add_nonneg ha hb),
        abs_of_nonneg (mul_nonneg ha hb)]
    _ ≤ (a+b) * 2 + (a*b) * 2 := by gcongr
    _ = _ := by ring

/-- Union bound for the two excitation probabilities. -/
theorem excitedProbability_le_sum {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    excitedProbability a b ≤ a + b := by
  unfold excitedProbability
  apply (div_le_iff₀ (by positivity)).2
  apply sub_nonneg.mp
  have h : (a+b)*((1+a)*(1+b)) - (a+b+a*b) =
      a^2 + b^2 + a*b + a*b*(a+b) := by ring
  rw [h]
  positivity

/-- At inverse temperature `β ≥ 1`, the common scale is `m⁴` and the
excited multiplicities are `m` and `m³`. Their normalized ancillary factor
perturbs the return by at most `4/m`. The physical model uses integer `m`. -/
theorem thermal_family_bound {m β : ℝ} (hm : 1 ≤ m) (hβ : 1 ≤ β)
    {z : ℂ} (hz : ‖z‖ = 1) :
    ‖thermalFactor (m / (m^4 : ℝ)^β) (m^3 / (m^4 : ℝ)^β) z - 1‖ ≤ 4 / m := by
  have hm0 : 0 < m := by linarith
  have hm4 : (1 : ℝ) ≤ m^4 := one_le_pow₀ hm
  have hpow : m^4 ≤ (m^4 : ℝ)^β := by
    simpa using Real.rpow_le_rpow_of_exponent_le hm4 hβ
  have hpow_pos : 0 < (m^4 : ℝ)^β := by positivity
  have hsmall : m / (m^4 : ℝ)^β ≤ 1 / m := by
    rw [div_le_div_iff₀ hpow_pos hm0]
    calc
      m * m = m^2 := by ring
      _ ≤ m^4 := by exact pow_le_pow_right₀ hm (by decide : 2 ≤ 4)
      _ ≤ 1 * (m^4 : ℝ)^β := by simpa using hpow
  have hlarge : m^3 / (m^4 : ℝ)^β ≤ 1 / m := by
    rw [div_le_div_iff₀ hpow_pos hm0]
    simpa [← pow_succ] using hpow
  have ha : 0 ≤ m / (m^4 : ℝ)^β := by positivity
  have hb : 0 ≤ m^3 / (m^4 : ℝ)^β := by positivity
  calc
    _ ≤ 2 * excitedProbability _ _ := thermalFactor_sub_one_le ha hb hz
    _ ≤ 2 * (m / (m^4 : ℝ)^β + m^3 / (m^4 : ℝ)^β) := by
      gcongr
      exact excitedProbability_le_sum ha hb
    _ ≤ 2 * (1/m + 1/m) := by gcongr
    _ = 4/m := by ring

/-- Multiplying a normalized bare return of magnitude at most one preserves
the perturbation bound. -/
theorem normalized_return_difference {K A : ℂ} (hK : ‖K‖ ≤ 1) :
    ‖K*A-K‖ ≤ ‖A-1‖ := by
  rw [show K*A-K = K*(A-1) by ring, norm_mul]
  simpa using mul_le_mul_of_nonneg_right hK (norm_nonneg (A-1))

end Unification.ClockThermalResolution
