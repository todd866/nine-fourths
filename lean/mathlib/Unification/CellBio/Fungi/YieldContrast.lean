import Unification.CellBio.Fungi.GroupYield

/-!
# A lower bound for the error of every triple yield curve

A contrast is a weighted sum of reported means. Choose weights for
which each of the four composition probabilities sums to zero after
weighting. The contrast then measures only residuals. Divide its
absolute value by the sum of |weight| times error bar; when that sum is
positive, the quotient is a lower bound on the common multiplier of the
error bars needed for a fit. The contrast alone bounds nothing, since
rescaling the weights rescales it. The workbook check supplies a finite
certificate separately.
-/

namespace CellBio.Fungi.GroupYield
variable {ι : Type*} (s : Finset ι) (x w : ι → ℝ)

theorem triple_contrast
    (h₀ : ∑ i ∈ s, w i * (1-x i)^3 = 0)
    (h₁ : ∑ i ∈ s, w i * (3*x i*(1-x i)^2) = 0)
    (h₂ : ∑ i ∈ s, w i * (3*(x i)^2*(1-x i)) = 0)
    (h₃ : ∑ i ∈ s, w i * (x i)^3 = 0)
    (a b c d : ℝ) :
    ∑ i ∈ s, w i * triple a b c d (x i) = 0 := by
  calc
    _ = (∑ i ∈ s, w i * (1-x i)^3)*a +
        (∑ i ∈ s, w i * (3*x i*(1-x i)^2))*b +
        (∑ i ∈ s, w i * (3*(x i)^2*(1-x i)))*c +
        (∑ i ∈ s, w i * (x i)^3)*d := by
      simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      unfold triple
      ring
    _ = 0 := by rw [h₀, h₁, h₂, h₃]; ring

/-- The fit error at each point is bounded by t times its reported bar.
The prediction may be any function with vanishing contrast. -/
theorem error_bound (observed predicted bar : ι → ℝ) (t : ℝ)
    (hzero : ∑ i ∈ s, w i * predicted i = 0)
    (hfit : ∀ i ∈ s, |observed i - predicted i| ≤ t * bar i) :
    |∑ i ∈ s, w i * observed i| ≤ t * ∑ i ∈ s, |w i| * bar i := by
  calc
    _ = |∑ i ∈ s, w i * (observed i - predicted i)| := by
      simp only [mul_sub, Finset.sum_sub_distrib, hzero, sub_zero]
    _ ≤ ∑ i ∈ s, |w i * (observed i - predicted i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul, mul_left_comm t]
      exact mul_le_mul_of_nonneg_left (hfit i hi) (abs_nonneg _)

#print axioms triple_contrast
#print axioms error_bound
end CellBio.Fungi.GroupYield
