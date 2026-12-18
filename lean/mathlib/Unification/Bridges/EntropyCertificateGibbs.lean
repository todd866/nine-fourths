import Unification.EntropyCertificate
import Unification.Landauer

/-!
# An integer certificate for a Gibbs entropy difference

For a finite count table of positive total mass, joint Gibbs entropy minus row Gibbs entropy
equals `k * Real.log 2` times conditional entropy in bits.
This identity holds for every real scale `k`; when `k` is positive, an integer inequality therefore
decides whether this difference reaches a nonnegative rational threshold `r / u` in bits.
Rows of zero mass contribute zero to both entropies.
-/

namespace Unification.Bridges.EntropyCertificateGibbs

open EntropyCertificate Landauer

variable {α β : Type*} [Fintype α] [Fintype β]

/-- The empirical joint distribution assigns each cell its fraction of the total count. -/
noncomputable def jointDist (n : α → β → ℕ) (h : 0 < totalMass n) : ProbDist (α × β) where
  prob x := (n x.1 x.2 : ℝ) / totalMass n
  nonneg _ := by positivity
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.sum_div, ← Nat.cast_sum]
    exact div_self (Nat.cast_ne_zero.mpr h.ne')

/-- The empirical row marginal assigns each row its fraction of the total count. -/
noncomputable def rowDist (n : α → β → ℕ) (h : 0 < totalMass n) : ProbDist α where
  prob a := (rowMass n a : ℝ) / totalMass n
  nonneg _ := by positivity
  sum_eq_one := by
    rw [← Finset.sum_div, ← Nat.cast_sum]
    exact div_self (Nat.cast_ne_zero.mpr h.ne')

private theorem row_entropy (n : α → β → ℕ) (h : 0 < totalMass n) (a : α) :
    ∑ z, Real.negMulLog ((jointDist n h).prob (a, z)) =
      Real.negMulLog ((rowDist n h).prob a) +
        (rowDist n h).prob a * ∑ z, Real.negMulLog ((n a z : ℝ) / rowMass n a) := by
  by_cases ha : rowMass n a = 0
  · simp [jointDist, rowDist, ha, rowMass_eq_zero ha]
  have hm : (rowMass n a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha
  have hsum : ∑ z, (n a z : ℝ) / rowMass n a = 1 := by
    rw [← Finset.sum_div, ← Nat.cast_sum]
    exact div_self hm
  have hcell (z : β) : (jointDist n h).prob (a, z) =
      (rowDist n h).prob a * ((n a z : ℝ) / rowMass n a) := by
    change _ / _ = _ / _ * (_ / _)
    field_simp [hm]
  simp_rw [hcell, Real.negMulLog_mul]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul, ← Finset.mul_sum]

/-- For a finite count table of positive total mass (`0 < totalMass n`) and every real scale `k`,
the Gibbs entropy of the empirical joint distribution minus that of its row marginal equals
`k * Real.log 2` times the conditional entropy of the table in bits. -/
theorem gibbsEntropy_sub_eq (n : α → β → ℕ) (h : 0 < totalMass n) (k : ℝ) :
    gibbsEntropy k (jointDist n h) - gibbsEntropy k (rowDist n h) =
      k * Real.log 2 * condEntropy n := by
  unfold gibbsEntropy shannonEntropy
  rw [Fintype.sum_prod_type]
  simp_rw [row_entropy n h]
  rw [Finset.sum_add_distrib]
  simp only [condEntropy, rowDist, ← Finset.sum_div, ← mul_div_assoc]
  field_simp [log_two_ne_zero]
  ring

/-- For a finite count table of positive total mass (`0 < totalMass n`), natural numbers
`u, r : ℕ` with `0 < u`, and positive real scale `k`, the integer certificate holds exactly when
the joint-minus-row Gibbs entropy is at least `k * Real.log 2 * (r / u)`. -/
theorem certificate_iff_gibbsEntropy_sub (n : α → β → ℕ) (h : 0 < totalMass n)
    (u r : ℕ) (hu : 0 < u) (k : ℝ) (hk : 0 < k) :
    Certificate n u r ↔ k * Real.log 2 * ((r : ℝ) / u) ≤
      gibbsEntropy k (jointDist n h) - gibbsEntropy k (rowDist n h) := by
  rw [gibbsEntropy_sub_eq, mul_le_mul_iff_right₀ (mul_pos hk log_two_pos)]
  exact certificate_iff_cond_entropy n u r hu h

end Unification.Bridges.EntropyCertificateGibbs

#print axioms Unification.Bridges.EntropyCertificateGibbs.gibbsEntropy_sub_eq
#print axioms Unification.Bridges.EntropyCertificateGibbs.certificate_iff_gibbsEntropy_sub
