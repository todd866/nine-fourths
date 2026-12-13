import Unification.RegistrationSpine.ThermalStability
import Unification.RegistrationSpine.PhaseArray
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Selecting dimension by repeating one measurement

For a built intensity record r the four-copy energy at x equals the
original energy at 2x. Volume then fixes the ratio of the partition
integrals for *any* common profile. A local phase array has a different
scaling argument. Agreement at a single live record and its fourfold
repeat, with one fixed gain, selects four real probe directions.
-/
namespace Unification.RegistrationSpine.ThermalSelection
open ThermalStability DetectorSelection DetectorInterval ProbeCalibration
open MeasureTheory Module PhaseArray
noncomputable section

variable {E ι : Type*}

def copies (r : E → ℝ) := (r+r)+(r+r)

theorem array_repeat (f : (E → ℝ) →ₗ[ℝ] (ι → ℝ)) (q : ι → ℝ) (r : E → ℝ) :
    signal f q (copies r) = 16 * signal f q r := by
  simp only [signal,output,← tsum_mul_left]
  apply tsum_congr
  intro i
  simp only [term,copies,map_add,Pi.add_apply]
  ring

variable [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- Used as a mass only when integrable. The scaling test requires a
nonzero product, which excludes Lean's undefined-integral convention. -/
def mass (w : ℝ → ℝ) (r : E → ℝ) := ∫ x, w (r x) ∂μ

theorem mass_repeat (w : ℝ → ℝ) {r : E → ℝ} (h : Built r) :
    mass μ w (copies r) = ((2:ℝ)^finrank ℝ E)⁻¹ * mass μ w r := by
  have e : ∀ x, copies r x = r ((2:ℝ) • x) := by
    intro x
    rw [two_smul,quadruple h]
    simp only [copies,Pi.add_apply]
    ring
  simp only [mass,e]
  exact μ.integral_comp_smul_of_nonneg (fun x => w (r x)) 2 (hR := by norm_num)

/-- No hypothesis about the number of modes, blindness, single pulses,
or a response away from the two calibration records. -/
theorem dimension (w : ℝ → ℝ) {r : E → ℝ} (h : Built r)
    {F : (E → ℝ) → ℝ} (gain : F (copies r) = 16 * F r)
    (live : F r * mass μ w r ≠ 0)
    (same : F (copies r) * mass μ w (copies r) = F r * mass μ w r) :
    finrank ℝ E = 4 := by
  rw [gain,mass_repeat μ w h] at same
  have e : (2:ℝ)^finrank ℝ E = 2^4 := by
    apply mul_right_cancel₀ live
    field_simp at same
    linarith
  exact (pow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).injective e

omit [MeasurableSpace E] [BorelSpace E] in
theorem modes (h : finrank ℝ E = 4) : Nonempty (E ≃ₗ[ℂ] ℂ × ℂ) := by
  rw [finrank_real_of_complex] at h
  refine ⟨LinearEquiv.ofFinrankEq _ _ ?_⟩
  rw [Module.finrank_prod,Module.finrank_self]
  omega

/-- Two calibration readings suffice to infer dimension. Requiring
normalization at every live output additionally forces the earlier
detector law. This is a physical correspondence assumption. -/
structure Agreement (w : ℝ → ℝ) (F : (E → ℝ) → ℝ) : Prop where
  example_live : ∃ r, Built r ∧ F r * mass μ w r ≠ 0 ∧
    F (copies r) * mass μ w (copies r) = F r * mass μ w r
  stable : ∀ r, Built r → F r ≠ 0 → Integrable (fun x => w (r x)) μ

theorem selected {w : ℝ → ℝ} (c : Continuous w) (p : ∀ t, 0 < w t)
    (f : (E → ℝ) →ₗ[ℝ] (ι → ℝ)) (q : ι → ℝ)
    (s : ∀ r, Summable (term q (f r))) (a : Agreement μ w (signal f q)) :
    finrank ℝ E = 4 ∧ Admissible (signal f q) ∧ IsLeast {n | Stores E n} 4 := by
  obtain ⟨r,hr,live,same⟩ := a.example_live
  have d := dimension μ w hr (array_repeat f q r) live same
  obtain ⟨e⟩ := modes d
  have adm : Admissible (signal f q) := by
    refine ⟨one_blind e,?_,composition f q s,⟨r,hr,left_ne_zero_of_mul live⟩⟩
    intro x hx b
    by_contra ne
    exact blind_diverges μ hx b c p (a.stable x hx ne)
  exact ⟨d,adm,exact_width adm⟩

end
end Unification.RegistrationSpine.ThermalSelection
#print axioms Unification.RegistrationSpine.ThermalSelection.array_repeat
#print axioms Unification.RegistrationSpine.ThermalSelection.mass_repeat
#print axioms Unification.RegistrationSpine.ThermalSelection.dimension
#print axioms Unification.RegistrationSpine.ThermalSelection.modes
#print axioms Unification.RegistrationSpine.ThermalSelection.selected
