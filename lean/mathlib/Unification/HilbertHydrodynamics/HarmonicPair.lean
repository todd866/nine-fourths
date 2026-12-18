import Unification.HilbertHydrodynamics.ResonantGate

/-!
# Reversible transfer between a real pair

The denominator stays positive for arbitrary signs. Reversing the sign
of the second coordinate conjugates the update to its inverse. The
quantitative transfer estimate only assumes the second input is nonnegative.
-/

noncomputable section
namespace HilbertSpine.Harmonic

def size (a b : ℝ) := Real.sqrt (1 + a ^ 2 + b ^ 2)

def lower (a b : ℝ) := a / (size a b + b)

def upper (a b : ℝ) := b + a ^ 2 / (size a b + b)

theorem size_sq (a b : ℝ) : size a b ^ 2 = 1 + a ^ 2 + b ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem denom_pos (a b : ℝ) : 0 < size a b + b := by
  have h : b ^ 2 < size a b ^ 2 := by
    rw [size_sq]
    exact lt_add_of_pos_left _ (by positivity)
  have hab : |b| < size a b := abs_lt_of_sq_lt_sq h (Real.sqrt_nonneg _)
  linarith only [(abs_lt.mp hab).1]

theorem lower_mul (a b : ℝ) : lower a b * (size a b + b) = a :=
  div_mul_cancel₀ _ (denom_pos a b).ne'

theorem upper_mul (a b : ℝ) : upper a b * (size a b + b) = b * (size a b + b) + a ^ 2 := by
  rw [upper, add_mul, div_mul_cancel₀ _ (denom_pos a b).ne']

theorem balance (a b : ℝ) : lower a b ^ 2 + upper a b ^ 2 = a ^ 2 + b ^ 2 := by
  apply mul_right_cancel₀ (pow_ne_zero 2 (denom_pos a b).ne')
  rw [add_mul, ← mul_pow, ← mul_pow, lower_mul, upper_mul]
  linear_combination -(a ^ 2) * size_sq a b

theorem reverse_pair (a b : ℝ) :
    lower (lower a b) (-upper a b) = a ∧ upper (lower a b) (-upper a b) = -b := by
  have same : size (lower a b) (-upper a b) = size a b := by
    unfold size
    rw [neg_sq, add_assoc, balance, ← add_assoc]
  have reciprocal : size (lower a b) (-upper a b) + -upper a b = (size a b + b)⁻¹ := by
    rw [same]
    apply mul_right_cancel₀ (denom_pos a b).ne'
    rw [add_mul, neg_mul, upper_mul, inv_mul_cancel₀ (denom_pos a b).ne']
    linear_combination size_sq a b
  constructor
  · rw [lower, reciprocal, div_inv_eq_mul, lower_mul]
  · rw [upper, reciprocal, div_inv_eq_mul, sq, mul_assoc, lower_mul, lower, upper]
    ring

def gate : (ℝ × ℝ) ≃ (ℝ × ℝ) where
  toFun p := (lower p.1 p.2, upper p.1 p.2)
  invFun p := (lower p.1 (-p.2), -upper p.1 (-p.2))
  left_inv := by
    rintro ⟨a,b⟩
    exact Prod.ext (reverse_pair a b).1 ((congrArg Neg.neg (reverse_pair a b).2).trans (neg_neg b))
  right_inv := by
    rintro ⟨a,b⟩
    exact Prod.ext (reverse_pair a (-b)).1 ((reverse_pair a (-b)).2.trans (neg_neg b))

theorem nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ lower a b ∧ 0 ≤ upper a b :=
  ⟨div_nonneg ha (denom_pos a b).le,
    add_nonneg hb (div_nonneg (sq_nonneg _) (denom_pos a b).le)⟩

theorem cost {a b M : ℝ} (hb : 0 ≤ b) (hm : a ^ 2 + b ^ 2 ≤ M) :
    (a ^ 2) ^ 2 ≤ (4 * (1 + M)) * (a ^ 2 - lower a b ^ 2) := by
  let c := a ^ 2 / (size a b + b)
  have hc : 0 ≤ c := div_nonneg (sq_nonneg _) (denom_pos a b).le
  have gain : c ^ 2 ≤ a ^ 2 - lower a b ^ 2 := by
    have h : lower a b ^ 2 + (b + c) ^ 2 = a ^ 2 + b ^ 2 := balance a b
    nlinarith only [h, mul_nonneg hb hc]
  have bound : (size a b + b) ^ 2 ≤ 4 * (1 + M) := by
    nlinarith only [size_sq a b, sq_nonneg (size a b - b), sq_nonneg a, hm]
  calc
    (a ^ 2) ^ 2 = (size a b + b) ^ 2 * c ^ 2 := by
      unfold c
      rw [← mul_pow, mul_div_cancel₀ _ (denom_pos a b).ne']
    _ ≤ (4 * (1 + M)) * c ^ 2 := mul_le_mul_of_nonneg_right bound (sq_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left gain ((sq_nonneg _).trans bound)

end HilbertSpine.Harmonic

#print axioms HilbertSpine.Harmonic.size_sq
#print axioms HilbertSpine.Harmonic.denom_pos
#print axioms HilbertSpine.Harmonic.lower_mul
#print axioms HilbertSpine.Harmonic.upper_mul
#print axioms HilbertSpine.Harmonic.balance
#print axioms HilbertSpine.Harmonic.reverse_pair
#print axioms HilbertSpine.Harmonic.nonneg
#print axioms HilbertSpine.Harmonic.cost
