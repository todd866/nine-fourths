import Unification.WeilOscillatorResponse
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Tactic

/-! # Jacobi inversion for squared oscillator gaps

The ground-referenced, half-gap of radial mode n is n. The chosen Gaussian
readout has unit point weight at every positive gap, with the two equal signs
of the integer extension counted separately. Its Mellin transform and reciprocal
law specialize mathlib's even theta kernel. A bounded readout with nonvanishing
ground contribution cannot have that law at every positive scale. -/

namespace Unification.WeilGapTheta

open HurwitzZeta
noncomputable section

def halfGap (n : ℕ) : ℝ :=
  (WeilOscillatorResponse.rate n - WeilOscillatorResponse.rate 0) / 2

theorem halfGap_eq (n : ℕ) : halfGap n = n := by
  simp [halfGap, WeilOscillatorResponse.rate]

/-- The zero-shift even Jacobi kernel used to define completed zeta in mathlib. -/
def theta (t : ℝ) : ℝ := evenKernel 0 t

/-- Absolute integer gap labels implement the even extension, including the
single ground term. The theorem proves convergence as well as the sum. -/
theorem hasSum_squared_gaps {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℤ => Real.exp (-Real.pi * halfGap n.natAbs ^ 2 * t)) (theta t) := by
  simpa [theta, halfGap_eq] using hasSum_int_evenKernel 0 ht

theorem theta_eq_ground_add_positive {t : ℝ} (ht : 0 < t) :
    theta t = 1 + 2 * ∑' n : ℕ+, Real.exp (-Real.pi * halfGap (n : ℕ) ^ 2 * t) := by
  rw [← (hasSum_squared_gaps ht).tsum_eq]
  have he : (fun n : ℤ => Real.exp (-Real.pi * halfGap n.natAbs ^ 2 * t)).Even := by
    intro n
    simp
  simpa [halfGap_eq] using
    tsum_int_eq_zero_add_two_mul_tsum_pnat he (hasSum_squared_gaps ht).summable

/-- The square root is the positive real square root. -/
def Reciprocal (f : ℝ → ℝ) : Prop := ∀ t, 0 < t → f (1/t) = Real.sqrt t * f t

theorem theta_reciprocal : Reciprocal theta := by
  intro t ht
  have h := evenKernel_functional_equation (0 : UnitAddCircle) t
  rw [← evenKernel_eq_cosKernel_of_zero, ← Real.sqrt_eq_rpow] at h
  change evenKernel 0 (1 / t) = Real.sqrt t * evenKernel 0 t
  rw [h, ← mul_assoc, mul_one_div, div_self (Real.sqrt_pos.2 ht).ne', one_mul]

/-- A positive combination with rates 1/256, 1 and 256. -/
def mixture (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (f (t / 256) + 10 * f t + 16 * f (256 * t)) / 27

theorem mixture_reciprocal {f : ℝ → ℝ} (hf : Reciprocal f) : Reciprocal (mixture f) := by
  intro t ht
  have left := hf (256*t) (by positivity)
  have right := hf (t/256) (by positivity)
  have h256 : Real.sqrt 256 = 16 := by norm_num
  rw [Real.sqrt_mul (by norm_num : 0 ≤ (256 : ℝ)), h256] at left
  rw [Real.sqrt_div ht.le, h256] at right
  unfold mixture
  rw [show (1/t)/256 = 1/(256*t) by ring, show 256*(1/t) = 1/(t/256) by ring,
    left, right, hf t ht]
  ring

theorem mixture_theta_reciprocal : Reciprocal (mixture theta) :=
  mixture_reciprocal theta_reciprocal

/-- An unremoved ground term forces an unbounded short-scale response. -/
theorem no_bounded_reciprocal {f : ℝ → ℝ} (hfloor : ∀ t, 0 < t → 1 ≤ f t)
    (hfinite : ∃ B : ℝ, ∀ t, 0 < t → f t ≤ B) : ¬ Reciprocal f := by
  intro hrec
  obtain ⟨B, hB⟩ := hfinite
  have hB1 : 1 ≤ B := (hfloor 1 zero_lt_one).trans (hB 1 zero_lt_one)
  have hpos : 0 < B + 1 := by linarith
  have hs : 0 < (B + 1)^2 := by positivity
  have h := hB (1 / (B + 1)^2) (by positivity)
  rw [hrec _ hs, Real.sqrt_sq hpos.le] at h
  have bound := mul_le_mul_of_nonneg_left (hfloor _ hs) hpos.le
  linarith

/-- The finite-mass obstruction applied to the weighted squared-gap readout.
The weights include only positive gaps; the ground term is normalized to one. -/
theorem no_finite_weight_reciprocal {w : ℕ+ → ℝ} (hw : ∀ n, 0 ≤ w n)
    (hmass : Summable w) :
    ¬ Reciprocal (fun t => 1 + 2 * ∑' n : ℕ+,
      w n * Real.exp (-Real.pi * halfGap (n : ℕ)^2 * t)) := by
  apply no_bounded_reciprocal
  · intro t _
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num)
      (tsum_nonneg (fun n => mul_nonneg (hw n) (Real.exp_pos _).le)))
  · refine ⟨1 + 2 * ∑' n, w n, ?_⟩
    intro t ht
    have le_weight (n : ℕ+) : w n * Real.exp (-Real.pi * halfGap (n : ℕ)^2 * t) ≤ w n := by
      apply mul_le_of_le_one_right (hw n)
      apply Real.exp_le_one_iff.mpr
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith [Real.pi_pos]) (sq_nonneg _)) ht.le
    have hsum := hmass.of_nonneg_of_le
      (fun n => mul_nonneg (hw n) (Real.exp_pos _).le) le_weight
    have h := hsum.tsum_le_tsum le_weight hmass
    linarith

/-- The Mellin transform of the ground-subtracted response, including its
factor of 1/2 from the two signs, in its absolute half-plane. -/
theorem gap_mellin_eq_completed {s : ℂ} (hs : 1 < s.re) :
    mellin (fun t => ((theta t : ℂ) - 1) / 2) (s/2) = completedRiemannZeta s := by
  rw [mellin_div_const, completedRiemannZeta, completedHurwitzZetaEven]
  congr 1
  have h : 1 / 2 < (s / 2).re := by
    rwa [Complex.div_ofNat_re, div_lt_div_iff_of_pos_right two_pos]
  simpa [hurwitzEvenFEPair, theta] using ((hurwitzEvenFEPair 0).hasMellin h).2

end
end Unification.WeilGapTheta

#print axioms Unification.WeilGapTheta.hasSum_squared_gaps
#print axioms Unification.WeilGapTheta.theta_eq_ground_add_positive
#print axioms Unification.WeilGapTheta.theta_reciprocal
#print axioms Unification.WeilGapTheta.mixture_theta_reciprocal
#print axioms Unification.WeilGapTheta.no_bounded_reciprocal
#print axioms Unification.WeilGapTheta.no_finite_weight_reciprocal
#print axioms Unification.WeilGapTheta.gap_mellin_eq_completed
