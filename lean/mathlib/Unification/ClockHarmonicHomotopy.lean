import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Unification.ClockHarmonicSelection

/-!
# Removing the weaker harmonic of a clock signal

On the unit circle the two harmonics of `a z + b z³` have constant amplitudes.
A straight-line attenuation of its weaker component preserves nonvanishing at
all phases. At equal amplitudes some phase makes the output vanish exactly.
-/

namespace Unification.ClockHarmonicHomotopy

noncomputable section

/-- The complex output of a harmonic with a fixed coefficient. -/
def harmonic (a : ℂ) (k : ℕ) : C(Circle, ℂ) where
  toFun z := a * (z : ℂ) ^ k
  continuous_toFun := by fun_prop

/-- A phase is defined at each input on the circle. -/
def Nonvanishing (f : C(Circle, ℂ)) : Prop := ∀ z, f z ≠ 0

@[simp] lemma norm_harmonic (a : ℂ) (k : ℕ) (z : Circle) :
    ‖harmonic a k z‖ = ‖a‖ := by simp [harmonic, norm_pow]

private theorem homotopicWith_add_smaller (f g : C(Circle, ℂ))
    (h : ∀ z, ‖g z‖ < ‖f z‖) : f.HomotopicWith (f + g) Nonvanishing := by
  refine ⟨{
    toFun := fun p ↦ f p.2 + ((p.1 : ℝ) : ℂ) * g p.2
    continuous_toFun := by fun_prop
    map_zero_left := by simp
    map_one_left := by simp
    prop' := ?_ }⟩
  intro t z heq
  change f z + ((t : ℝ) : ℂ) * g z = 0 at heq
  have ht : ‖((t : ℝ) : ℂ)‖ ≤ 1 := by
    simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg t.property.1] using t.property.2
  have hb : ‖((t : ℝ) : ℂ) * g z‖ < ‖f z‖ := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht).trans_lt (h z)
  have hneg : f z = -(((t : ℝ) : ℂ) * g z) := eq_neg_of_add_eq_zero_left heq
  have he := congrArg norm hneg
  simp only [norm_neg] at he
  exact (ne_of_lt hb) he.symm

/-- Removing the weaker third harmonic leaves the first-harmonic class in the
punctured plane. -/
theorem first_harmonic_class {a b : ℂ} (h : ‖b‖ < ‖a‖) :
    (harmonic a 1 + harmonic b 3).HomotopicWith (harmonic a 1) Nonvanishing :=
  (homotopicWith_add_smaller _ _ (fun z ↦ by simpa using h)).symm

/-- Removing the weaker first harmonic leaves the third-harmonic class in the
punctured plane. -/
theorem third_harmonic_class {a b : ℂ} (h : ‖a‖ < ‖b‖) :
    (harmonic a 1 + harmonic b 3).HomotopicWith (harmonic b 3) Nonvanishing := by
  rw [add_comm]
  exact (homotopicWith_add_smaller _ _ (fun z ↦ by simpa using h)).symm

/-- A tie in amplitude is the exact condition for the clock to lose phase at
some point of the input cycle, for arbitrary complex coefficients. -/
theorem has_zero_iff_equal_amplitude (a b : ℂ) :
    (∃ z : Circle, (harmonic a 1 + harmonic b 3) z = 0) ↔ ‖a‖ = ‖b‖ := by
  constructor
  · rintro ⟨z, hz⟩
    have hneg : harmonic a 1 z = -harmonic b 3 z := eq_neg_of_add_eq_zero_left hz
    simpa using congrArg norm hneg
  · intro h
    by_cases hb : b = 0
    · subst b
      have ha : a = 0 := norm_eq_zero.mp (by simpa using h)
      exact ⟨1, by simp [harmonic, ha]⟩
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (-a / b) (n := 2) (by decide)
    have hn : ‖w‖ ^ 2 = 1 := by
      simpa [norm_pow, norm_div, h, norm_ne_zero_iff.mpr hb] using congrArg norm hw
    have hw1 : ‖w‖ = 1 := by nlinarith [norm_nonneg w]
    refine ⟨⟨w, mem_sphere_zero_iff_norm.mpr hw1⟩, ?_⟩
    change a * w ^ 1 + b * w ^ 3 = 0
    have hscale : w ^ 2 * b = -a := (eq_div_iff hb).mp hw
    linear_combination w * hscale

/-- Exact minimum of the signal amplitude as the input phase traverses a cycle. -/
theorem minimum_amplitude (a b : ℂ) :
    IsLeast (Set.range fun z : Circle ↦ ‖(harmonic a 1 + harmonic b 3) z‖) |‖a‖ - ‖b‖| := by
  constructor
  · by_cases ha : a = 0
    · subst a
      exact ⟨1, by simp [harmonic]⟩
    let r : ℝ := ‖b‖ / ‖a‖
    have hr : 0 ≤ r := div_nonneg (norm_nonneg _) (norm_nonneg _)
    have hr_mul : r * ‖a‖ = ‖b‖ := div_mul_cancel₀ _ (norm_ne_zero_iff.mpr ha)
    have hmatch : ‖r • a‖ = ‖b‖ := by
      simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr] using hr_mul
    obtain ⟨z, hz⟩ := (has_zero_iff_equal_amplitude (r • a) b).mpr hmatch
    have hfactor : (harmonic a 1 + harmonic b 3) z = (1 - r) • harmonic a 1 z := by
      change a * (z : ℂ) ^ 1 + b * (z : ℂ) ^ 3 = (1 - r) • (a * (z : ℂ) ^ 1)
      change (r • a) * (z : ℂ) ^ 1 + b * (z : ℂ) ^ 3 = 0 at hz
      simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one] at hz ⊢
      linear_combination hz
    have hdiff : (1 - r) * ‖a‖ = ‖a‖ - ‖b‖ := by rw [sub_mul, one_mul, hr_mul]
    refine ⟨z, ?_⟩
    change ‖(harmonic a 1 + harmonic b 3) z‖ = |‖a‖ - ‖b‖|
    rw [hfactor, norm_smul, Real.norm_eq_abs, norm_harmonic, ← hdiff, abs_mul,
      abs_of_nonneg (norm_nonneg a)]
  · rintro _ ⟨z, rfl⟩
    simpa using abs_norm_sub_norm_le (harmonic a 1 z) (-(harmonic b 3 z))

open ClockHarmonicSelection

/-- Phase-cycle signal with the coefficients supplied by the resonator ODE. -/
def resonatorCycle (γ Ω : ℝ) : C(Circle, ℂ) :=
  harmonic (gain γ Ω 1) 1 + harmonic (gain γ Ω 3) 3

/-- Evaluating the cycle on the actual driving tone gives the forced solution. -/
theorem resonatorCycle_on_tone (γ Ω t : ℝ) :
    resonatorCycle γ Ω ⟨tone 1 t, mem_sphere_zero_iff_norm.mpr (tone_unit 1 t)⟩ =
      response γ Ω t := by
  change gain γ Ω 1 * tone 1 t ^ 1 + gain γ Ω 3 * tone 1 t ^ 3 = response γ Ω t
  rw [pow_one, response, third_tone]

/-- Below the frequency crossover the forced signal deforms to the fundamental
through nonzero outputs. -/
theorem resonator_first_class {γ Ω : ℝ} (hγ : 0 < γ) (hΩ : Ω < 2) :
    (resonatorCycle γ Ω).HomotopicWith (harmonic (gain γ Ω 1) 1) Nonvanishing :=
  first_harmonic_class ((sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    ((first_dominates hγ Ω).mpr hΩ))

/-- Above the frequency crossover the forced signal deforms to the third
harmonic through nonzero outputs. -/
theorem resonator_third_class {γ Ω : ℝ} (hγ : 0 < γ) (hΩ : 2 < Ω) :
    (resonatorCycle γ Ω).HomotopicWith (harmonic (gain γ Ω 3) 3) Nonvanishing :=
  third_harmonic_class ((sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    ((third_dominates hγ Ω).mpr hΩ))

/-- A transient smaller than the cycle's amplitude margin leaves a
well-defined phase at the specified observation time. -/
theorem trajectory_nonzero_of_transient_lt_margin (γ Ω : ℝ) (u₀ : ℂ) (t : ℝ)
    (h : ‖u₀ - response γ Ω 0‖ * Real.exp (-γ*t) <
      |‖gain γ Ω 1‖ - ‖gain γ Ω 3‖|) : trajectory γ Ω u₀ t ≠ 0 := by
  intro hz
  have hdist := distance_from_response γ Ω u₀ t
  rw [hz, dist_zero_left] at hdist
  have hclear := (minimum_amplitude (gain γ Ω 1) (gain γ Ω 3)).2
    (Set.mem_range_self ⟨tone 1 t, mem_sphere_zero_iff_norm.mpr (tone_unit 1 t)⟩)
  change _ ≤ ‖resonatorCycle γ Ω _‖ at hclear
  rw [resonatorCycle_on_tone, hdist] at hclear
  exact (not_lt_of_ge hclear) h

#print axioms first_harmonic_class
#print axioms third_harmonic_class
#print axioms has_zero_iff_equal_amplitude
#print axioms minimum_amplitude
#print axioms resonatorCycle_on_tone
#print axioms resonator_first_class
#print axioms resonator_third_class
#print axioms trajectory_nonzero_of_transient_lt_margin

end

end Unification.ClockHarmonicHomotopy
