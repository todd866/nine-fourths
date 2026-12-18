import Unification.HilbertHydrodynamics.HarmonicPair

/-!
# Sensitivity to the neighboring amplitude

The two-point identity avoids differentiating the gate. The constant is
uniform on each bounded energy ball and is strictly less than one there.
-/

noncomputable section
namespace HilbertSpine.Harmonic

theorem lower_secant (a b c : ℝ) :
    (lower a b - lower a c) * (size a b + size a c) =
      (b - c) * (-(lower a b + lower a c)) := by
  have h := size_sq a b
  have k := size_sq a c
  unfold lower
  field_simp [(denom_pos a b).ne', (denom_pos a c).ne']
  linear_combination a * k - a * h

theorem lower_ratio {E : ℝ} (hE : 0 ≤ E) (a b : ℝ) (hb : a ^ 2 + b ^ 2 ≤ E) :
    |lower a b| ≤ Real.sqrt (E / (1 + E)) * size a b := by
  have s : 0 ≤ size a b := Real.sqrt_nonneg _
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity), size_sq, div_mul_eq_mul_div]
  rw [le_div_iff₀ (by positivity : 0 < 1 + E)]
  have k : lower a b ^ 2 ≤ a ^ 2 + b ^ 2 := by
    linarith only [balance a b, sq_nonneg (upper a b)]
  nlinarith only [k, hb, mul_le_mul_of_nonneg_left k hE]

theorem lower_contract {E : ℝ} (hE : 0 ≤ E) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧
      ∀ a b c : ℝ, a ^ 2 + b ^ 2 ≤ E → a ^ 2 + c ^ 2 ≤ E →
        |lower a b - lower a c| ≤ q * |b - c| := by
  let q := Real.sqrt (E / (1 + E))
  refine ⟨q, Real.sqrt_nonneg _, ?_, ?_⟩
  · have hs : q ^ 2 = E / (1 + E) := Real.sq_sqrt (by positivity)
    have ht : E / (1 + E) < 1 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
    nlinarith only [hs, ht]
  · intro a b c hb hc
    have hd : 0 < size a b + size a c := by unfold size; positivity
    apply le_of_mul_le_mul_right _ hd
    rw [← abs_of_pos hd, ← abs_mul, lower_secant, abs_mul, abs_neg, abs_of_pos hd]
    have bound : |lower a b + lower a c| ≤ q * (size a b + size a c) := by
      rw [mul_add]
      exact (abs_add_le _ _).trans (add_le_add (lower_ratio hE a b hb) (lower_ratio hE a c hc))
    calc
      _ ≤ |b - c| * (q * (size a b + size a c)) := mul_le_mul_of_nonneg_left bound (abs_nonneg _)
      _ = _ := by ring

end HilbertSpine.Harmonic

#print axioms HilbertSpine.Harmonic.lower_secant
#print axioms HilbertSpine.Harmonic.lower_ratio
#print axioms HilbertSpine.Harmonic.lower_contract
