import Unification.CyclicTimeRecord
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Tactic

/-!
# Reciprocal coefficients of the finite prime-gas control

Let `Y = 2⁻ˢ` be the local variable at two. The bare Euler factor has inverse
`1 - Y`. The 27-state control adds the finite factor
`(1 + 2 Y⁴)(1 + 8 Y⁴)`. Coefficients in this file are taken in formal integer
power series, so no convergence assumptions are needed.
-/

namespace Unification.TimeRecordMobius

open PowerSeries Finset
open scoped BigOperators

/-- Formal geometric expansion of `1 / (1 + a X)`. -/
noncomputable def geometric (a : ℤ) : PowerSeries ℤ := PowerSeries.mk (fun j ↦ (-a)^j)

theorem geometric_inverse (a : ℤ) : (1 + PowerSeries.C a * X) * geometric a = 1 := by
  rw [add_mul, one_mul, mul_assoc]
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp [geometric]
  | succ n =>
    simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      geometric, PowerSeries.coeff_mk, PowerSeries.coeff_one, Nat.succ_ne_zero, ite_false, pow_succ]
    ring

noncomputable def reciprocalControl : PowerSeries ℤ := geometric 2 * geometric 8

theorem control_inverse :
    ((1 + 2 * X) * (1 + 8 * X)) * reciprocalControl = 1 := by
  calc
    _ = ((1 + PowerSeries.C (2 : ℤ) * X) * geometric 2) *
      ((1 + PowerSeries.C (8 : ℤ) * X) * geometric 8) := by
        unfold reciprocalControl
        norm_num
        ring
    _ = 1 := by rw [geometric_inverse, geometric_inverse, one_mul]

/-- Forward and reciprocal Euler factors at two, with `Y⁴ = 16⁻ˢ`. -/
noncomputable def localFactor : PowerSeries ℤ :=
  geometric (-1) * ((1 + 2 * X^4) * (1 + 8 * X^4))

noncomputable def localReciprocal : PowerSeries ℤ :=
  (1 - X) * PowerSeries.expand 4 (by decide) reciprocalControl

theorem local_inverse : localFactor * localReciprocal = 1 := by
  have bare : (1 - X) * geometric (-1) = 1 := by
    simpa [sub_eq_add_neg] using geometric_inverse (-1)
  have h := congrArg (PowerSeries.expand (R := ℤ) 4 (by decide)) control_inverse
  simp only [map_mul, map_add, map_one, map_ofNat, PowerSeries.expand_X] at h
  unfold localFactor localReciprocal
  calc
    _ = ((1-X) * geometric (-1)) * (((1+2*X^4)*(1+8*X^4)) *
        PowerSeries.expand 4 (by decide) reciprocalControl) := by ring
    _ = 1 := by rw [bare, h, one_mul]

/-- The forward Euler series really counts the microscopic states of the 27-state
control at every power of two, including all degeneracies above the first new levels. -/
theorem forward_counts (j : ℕ) :
    PowerSeries.coeff j localFactor =
      (CyclicTimeRecord.dressedMultiplicity ⟨2^j, by positivity⟩ : ℤ) := by
  have hc := CyclicTimeRecord.dressedMultiplicity_eq (⟨2^j, by positivity⟩ : ℕ+)
  have hfour : (16 : ℕ) ∣ 2^j ↔ 4 ≤ j := by
    rw [show (16 : ℕ) = 2^4 by decide, Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)]
  have height : (256 : ℕ) ∣ 2^j ↔ 8 ≤ j := by
    rw [show (256 : ℕ) = 2^8 by decide, Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)]
  simp only [PNat.mk_coe, hfour, height] at hc
  rw [hc]
  have hexpand : localFactor = geometric (-1) + 10 * (geometric (-1) * X^4) +
      16 * (geometric (-1) * X^8) := by unfold localFactor; ring
  rw [hexpand]
  simp only [map_add, PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_mul_X_pow',
    geometric, PowerSeries.coeff_mk, neg_neg, one_pow]
  split_ifs <;> norm_num

theorem bare_at_sixteen_power {k : ℕ} (hk : 0 < k) :
    PowerSeries.coeff (4*k) (1 - X : PowerSeries ℤ) = 0 := by
  have h₀ : 4*k ≠ 0 := by omega
  have h₁ : 4*k ≠ 1 := by omega
  simp [PowerSeries.coeff_one, PowerSeries.coeff_X, h₀, h₁]

/-- Exponent `4k` of `Y` labels the integer `2^(4k) = 16^k`. The linear
bare Möbius factor does not change that coefficient. -/
theorem coeff_local_four_mul (k : ℕ) :
    PowerSeries.coeff (R := ℤ) (4*k) localReciprocal = PowerSeries.coeff k reciprocalControl := by
  rw [localReciprocal, sub_mul, one_mul, map_sub, PowerSeries.coeff_expand_mul]
  suffices h : PowerSeries.coeff (4*k) (X * PowerSeries.expand 4 (by decide) reciprocalControl) = 0 by
    rw [h, sub_zero]
  cases k with
  | zero => simp
  | succ k =>
    rw [show 4 * (k + 1) = (4*k + 3) + 1 by omega, PowerSeries.coeff_succ_X_mul]
    exact PowerSeries.coeff_expand_of_not_dvd 4 (by decide) _ (by omega)

def magnitude (k : ℕ) : ℤ := ∑ j ∈ range (k+1), 2^j * 8^(k-j)

theorem coeff_local_formula (k : ℕ) :
    PowerSeries.coeff (R := ℤ) (4*k) localReciprocal = (-1 : ℤ)^k * magnitude k := by
  rw [coeff_local_four_mul, reciprocalControl, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, magnitude, Finset.mul_sum]
  simp only [geometric, PowerSeries.coeff_mk]
  apply Finset.sum_congr rfl
  intro j hj
  have h : j + (k-j) = k := by have := Finset.mem_range.mp hj; omega
  calc
    (-2 : ℤ)^j * (-8 : ℤ)^(k-j) =
        ((-1 : ℤ)^j * (-1 : ℤ)^(k-j)) * (2^j * 8^(k-j)) := by
          rw [show (-2 : ℤ) = (-1) * 2 by decide, show (-8 : ℤ) = (-1) * 8 by decide]
          simp only [mul_pow]
          ring
    _ = _ := by rw [← pow_add, h]

theorem magnitude_lower (k : ℕ) : (8 : ℤ)^k ≤ magnitude k := by
  unfold magnitude
  simpa using Finset.single_le_sum (f := fun j ↦ (2 : ℤ)^j * 8^(k-j))
    (fun j _ ↦ by positivity) (Finset.mem_range_succ_iff.mpr (Nat.zero_le k))

theorem coeff_abs_lower (k : ℕ) :
    (8 : ℤ)^k ≤ |PowerSeries.coeff (R := ℤ) (4*k) localReciprocal| := by
  have h : 0 ≤ magnitude k := le_trans (by positivity) (magnitude_lower k)
  simpa [coeff_local_formula, abs_mul, abs_pow, abs_of_nonneg h] using magnitude_lower k

theorem alternating_sign (k : ℕ) :
    0 < PowerSeries.coeff (4*(2*k)) localReciprocal ∧
    PowerSeries.coeff (4*(2*k+1)) localReciprocal < 0 := by
  have h (m : ℕ) : 0 < magnitude m := lt_of_lt_of_le (by positivity) (magnitude_lower m)
  simp [coeff_local_formula, pow_succ, pow_mul, h]

/-- A cumulative record with these jumps must be large at one of the two neighboring
indices. This conclusion allows for cancellation by every earlier coefficient. -/
theorem summatory_neighbor (M : ℕ → ℝ) (k : ℕ)
    (hjump : M (16^k) - M (16^k - 1) = PowerSeries.coeff (R := ℤ) (4*k) localReciprocal) :
    (8 : ℝ)^k / 2 ≤ max |M (16^k)| |M (16^k - 1)| := by
  have hc : (8 : ℝ)^k ≤ |(PowerSeries.coeff (R := ℤ) (4*k) localReciprocal : ℝ)| := by
    exact_mod_cast coeff_abs_lower k
  rw [← hjump] at hc
  have htri := abs_sub (M (16^k)) (M (16^k - 1))
  have h₁ := le_max_left |M (16^k)| |M (16^k - 1)|
  have h₂ := le_max_right |M (16^k)| |M (16^k - 1)|
  linarith

/-- The same lower bound for the actual partial sums of any sequence with the
specified Euler coefficients, with all other terms left arbitrary. -/
theorem coefficient_sum_neighbor (f : ℕ → ℤ) (k : ℕ)
    (hf : f (16^k) = PowerSeries.coeff (4*k) localReciprocal) :
    (8 : ℝ)^k / 2 ≤ max |∑ j ∈ range (16^k+1), (f j : ℝ)|
      |∑ j ∈ range (16^k), (f j : ℝ)| := by
  have hpos : 0 < (16 : ℕ)^k := by positivity
  have hpred : (16 : ℕ)^k - 1 + 1 = 16^k := by omega
  have hjump : (∑ j ∈ range (16^k+1), (f j : ℝ)) -
      (∑ j ∈ range (16^k-1+1), (f j : ℝ)) = (PowerSeries.coeff (R := ℤ) (4*k) localReciprocal : ℝ) := by
    rw [hpred, sum_range_succ, add_sub_cancel_left, hf]
  simpa only [hpred] using summatory_neighbor (fun n ↦ ∑ j ∈ range (n+1), (f j : ℝ)) k hjump

/-- The same bound for the magnitude of a partial sum, stated disjunctively: for one of the
    two neighbours (the sums through `16^k` and through `16^k - 1`), the partial sum has
    magnitude at least `8^k / 2`. The bound is on the magnitude only. A signed lower bound
    is deliberately not stated: for the paper's coefficient sequence it fails at `k = 1`, where both
    neighbouring sums are negative. -/
theorem coefficient_sum_abs_lower (f : ℕ → ℤ) (k : ℕ)
    (hf : f (16^k) = PowerSeries.coeff (4*k) localReciprocal) :
    (8 : ℝ)^k / 2 ≤ |∑ j ∈ range (16^k+1), (f j : ℝ)| ∨
      (8 : ℝ)^k / 2 ≤ |∑ j ∈ range (16^k), (f j : ℝ)| :=
  le_max_iff.mp (coefficient_sum_neighbor f k hf)

end Unification.TimeRecordMobius

#print axioms Unification.TimeRecordMobius.forward_counts
#print axioms Unification.TimeRecordMobius.alternating_sign
#print axioms Unification.TimeRecordMobius.coefficient_sum_neighbor
#print axioms Unification.TimeRecordMobius.local_inverse
#print axioms Unification.TimeRecordMobius.coeff_local_formula
#print axioms Unification.TimeRecordMobius.coeff_abs_lower
#print axioms Unification.TimeRecordMobius.summatory_neighbor
#print axioms Unification.TimeRecordMobius.coefficient_sum_abs_lower
