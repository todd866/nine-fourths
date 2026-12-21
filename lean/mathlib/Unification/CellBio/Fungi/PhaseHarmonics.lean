import Unification.AlignmentArrow

/-!
# Variation in pairwise alignment during the yeast cell cycle

Each frame of estimated cell phases defines a population of ordered
pairs, including the diagonal. Their alignment is the cosine of the phase
difference. The usual squared order parameter gives the mean. Doubling
the phases recovers a second moment without enumerating the pairs.
-/

namespace CellBio.Fungi.PhaseHarmonics
open Unification.AlignmentArrow
variable {N : ℕ}

/-- The mean squared cosine is half of one plus the doubled-phase
squared order parameter. The identity is written without division by N. -/
theorem second_moment (hN : 1 ≤ N) (θ : Fin N → ℝ) :
    (∑ i, ∑ j, Real.cos (θ j - θ i) ^ 2) =
      (N : ℝ)^2 * ((1 + orderParamSq (fun i => 2 * θ i)) / 2) := by
  have h := sum_cos_sub_eq_N_sq_mul_orderParamSq hN (fun i => 2 * θ i)
  have point (i j : Fin N) :
      Real.cos (2 * θ j - 2 * θ i) = 2 * Real.cos (θ j - θ i)^2 - 1 := by
    rw [← mul_sub, Real.cos_two_mul]
  simp only [point, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  linarith only [h]

/-- The two harmonics together determine the variance of pair alignment. -/
theorem pair_variance (hN : 1 ≤ N) (θ : Fin N → ℝ) :
    (∑ i, ∑ j, (Real.cos (θ j - θ i) - orderParamSq θ)^2) =
      (N : ℝ)^2 * ((1 + orderParamSq (fun i => 2 * θ i)) / 2 - (orderParamSq θ)^2) := by
  have point (i j : Fin N) :
      (Real.cos (θ j - θ i) - orderParamSq θ)^2 =
        Real.cos (θ j - θ i)^2 - (2 * orderParamSq θ) * Real.cos (θ j - θ i) +
        (orderParamSq θ)^2 := by ring
  simp only [point, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [second_moment hN θ, sum_cos_sub_eq_N_sq_mul_orderParamSq hN θ]
  ring

/-- The variance must be nonnegative, restricting possible readings. -/
theorem harmonic_bound (hN : 1 ≤ N) (θ : Fin N → ℝ) :
    2 * (orderParamSq θ)^2 - 1 ≤ orderParamSq (fun i => 2 * θ i) := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N from hN)
  have h := pair_variance hN θ
  have hpos : 0 ≤ (1 + orderParamSq (fun i => 2 * θ i)) / 2 - (orderParamSq θ)^2 := by
    apply nonneg_of_mul_nonneg_right _ (pow_pos hn 2)
    rw [← h]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  linarith only [hpos]

#print axioms second_moment
#print axioms pair_variance
#print axioms harmonic_bound
end CellBio.Fungi.PhaseHarmonics
