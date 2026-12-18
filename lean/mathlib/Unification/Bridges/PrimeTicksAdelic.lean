import Unification.PrimeTicks
import Unification.PrimeBalance

/-!
# Local and global divisor weights

For positive integers, each prime contributes the negative logarithm of its local norm.
The exponential of the full divisor sum is the real factor in the rational product formula.
-/

namespace Unification.Bridges.PrimeTicksAdelic

open Finset
open scoped ArithmeticFunction Classical

/-- For a positive integer `n`, the sum of `Λ d` over divisors that are positive powers
of the prime `p` equals the negative logarithm of the `p`-adic norm of `n`. -/
theorem sum_prime_power_divisors_eq_neg_log_padicNorm {n p : ℕ} (hn : 0 < n) (hp : p.Prime) :
    (∑ d ∈ n.divisors with (∃ k : ℕ, 0 < k ∧ d = p ^ k), Λ d) =
      -Real.log (padicNorm p (n : ℚ) : ℝ) := by
  have hdiv : (n.divisors.filter (fun d => ∃ k : ℕ, 0 < k ∧ d = p ^ k)) =
      (p ^ n.factorization p).divisors.erase 1 := by
    ext d
    rw [mem_filter, Nat.mem_divisors, mem_erase, Nat.mem_divisors_prime_pow hp]
    constructor
    · rintro ⟨⟨hd, _⟩, k, hk, rfl⟩
      exact ⟨(one_lt_pow₀ hp.one_lt hk.ne').ne',
        k, (hp.pow_dvd_iff_le_factorization hn.ne').mp hd, rfl⟩
    · rintro ⟨hd, k, hk, rfl⟩
      refine ⟨⟨(hp.pow_dvd_iff_le_factorization hn.ne').mpr hk, hn.ne'⟩, k, ?_, rfl⟩
      exact Nat.pos_of_ne_zero (fun h => hd (by simp [h]))
  rw [hdiv, sum_erase _ ArithmeticFunction.vonMangoldt_apply_one]
  change PrimeTicks.delivered (p ^ n.factorization p) = _
  rw [PrimeTicks.delivered_eq_log, Nat.cast_pow, Real.log_pow,
    padicNorm.eq_zpow_of_ne_zero (Nat.cast_ne_zero.mpr hn.ne'), Rat.cast_zpow,
    Real.log_zpow, padicValRat.of_nat, Nat.factorization_def n hp]
  simp only [Int.cast_neg, Int.cast_natCast, Rat.cast_natCast, neg_mul, neg_neg]

/-- For a positive integer `n`, the exponential of its delivered divisor weight times
the product of its absolute values at all finite places of the rationals equals one. -/
theorem exp_delivered_mul_finprod_eq_one {n : ℕ} (hn : 0 < n) :
    Real.exp (PrimeTicks.delivered n) * (∏ᶠ v : NumberField.FinitePlace ℚ, v (n : ℚ)) = 1 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [PrimeTicks.delivered_eq_log, Real.exp_log hn']
  simpa only [Rat.cast_natCast, abs_of_pos hn'] using
    PrimeBalance.rational_product_formula (Nat.cast_ne_zero.mpr hn.ne' : (n : ℚ) ≠ 0)

#print axioms sum_prime_power_divisors_eq_neg_log_padicNorm
#print axioms exp_delivered_mul_finprod_eq_one

end Unification.Bridges.PrimeTicksAdelic
