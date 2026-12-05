import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.PadicNorm
import Mathlib.Tactic

/-!
# Finite prime divisibility, real size, and square-root balance

On the rationals the ordinary absolute value compensates exactly for the product of the
normalized finite-place absolute values. For a nonzero integer, divisibility data at distinct
primes give a lower bound on its absolute value. The final two lemmas express the sharp real
minimum in a two-term estimate of the form `x / m + m`.
-/

namespace Unification.PrimeBalance

/-- The rational product formula, with the ordinary absolute value displayed separately. -/
theorem rational_product_formula {q : ℚ} (hq : q ≠ 0) :
    |(q : ℝ)| * (∏ᶠ v : NumberField.FinitePlace ℚ, v q) = 1 := by
  rw [NumberField.FinitePlace.prod_eq_inv_abs_norm hq, Algebra.norm_self]
  simp [hq]

/-- A nonzero integer has absolute value at least one. -/
theorem integer_grain {z : ℤ} (hz : z ≠ 0) : 1 ≤ z.natAbs :=
  Int.natAbs_pos.mpr hz

/-- Each bound on the `p`-adic norm forces a prime power to divide `z`. Distinct primes
give coprime powers, so their product fits in the usual absolute value of `z`. -/
theorem prime_power_product_le_natAbs {z : ℤ} (hz : z ≠ 0) (s : Finset Nat.Primes)
    (k : Nat.Primes → ℕ)
    (hv : ∀ p ∈ s, padicNorm p z ≤ (p : ℚ) ^ (-(k p : ℤ))) :
    ∏ p ∈ s, (p : ℕ) ^ k p ≤ z.natAbs := by
  have coprime : (s : Set Nat.Primes).Pairwise
      (Function.onFun Nat.Coprime (fun p : Nat.Primes ↦ (p : ℕ) ^ k p)) := by
    intro p _ q _ hpq
    exact ((Nat.coprime_primes p.property q.property).mpr (fun h ↦ hpq (Subtype.ext h))).pow _ _
  apply Nat.le_of_dvd (Int.natAbs_pos.mpr hz)
  rw [← Finset.lcm_eq_prod coprime]
  apply Finset.lcm_dvd
  intro p hp
  let _ : Fact (p : ℕ).Prime := ⟨p.property⟩
  simpa using Int.natAbs_dvd_natAbs.mpr (padicNorm.dvd_iff_norm_le.mpr (hv p hp))

private theorem balance_gap {x m : ℝ} (hx : 0 ≤ x) (hm : 0 < m) :
    x / m + m - 2 * Real.sqrt x = (m - Real.sqrt x) ^ 2 / m := by
  field_simp [hm.ne']
  nlinarith [Real.sq_sqrt hx]

/-- The real two-term estimate is bounded below by twice the square root of its scale. -/
theorem sqrt_balance {x m : ℝ} (hx : 0 ≤ x) (hm : 0 < m) :
    2 * Real.sqrt x ≤ x / m + m := by
  apply sub_nonneg.mp
  rw [balance_gap hx hm]
  positivity

/-- Equality occurs precisely at the square-root scale of the balancing parameter. -/
theorem sqrt_balance_eq_iff {x m : ℝ} (hx : 0 ≤ x) (hm : 0 < m) :
    x / m + m = 2 * Real.sqrt x ↔ m = Real.sqrt x := by
  rw [← sub_eq_zero, balance_gap hx hm]
  simp [hm.ne', sub_eq_zero]

end Unification.PrimeBalance

#print axioms Unification.PrimeBalance.rational_product_formula
#print axioms Unification.PrimeBalance.integer_grain
#print axioms Unification.PrimeBalance.prime_power_product_le_natAbs
#print axioms Unification.PrimeBalance.sqrt_balance
#print axioms Unification.PrimeBalance.sqrt_balance_eq_iff
