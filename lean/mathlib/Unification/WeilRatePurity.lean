import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # What two measurements determine about clock rates

In a finite positive mixture of integer-shell heat kernels, the leading
small-time coefficient is the weighted mean of the reciprocal rates. This
module starts at that coefficient and quantifies how a lower observed frequency
bounds the weight at faster rates. A zero-weight component can be discarded.
The lower bound may be any positive number below all rates, including the
smallest rate in the support after such components are discarded. -/

namespace Unification.WeilRatePurity

structure Mixture (ι : Type*) [Fintype ι] where
  weight : ι → ℝ
  rate : ι → ℝ
  weight_nonneg : ∀ i, 0 ≤ weight i
  rate_pos : ∀ i, 0 < rate i
  normalized : ∑ i, weight i = 1

variable {ι : Type*} [Fintype ι] (m : Mixture ι)

noncomputable def shortCoefficient : ℝ := ∑ i, m.weight i / m.rate i

/-- The measured deficit splits into separate rate contributions. -/
theorem gap_identity (ν : ℝ) :
    1 - ν * shortCoefficient m = ∑ i, m.weight i * (1 - ν / m.rate i) := by
  calc
    1 - ν * shortCoefficient m =
        (∑ i, m.weight i) - ∑ i, ν * (m.weight i / m.rate i) := by
          rw [m.normalized, shortCoefficient, Finset.mul_sum]
    _ = ∑ i, (m.weight i - ν * (m.weight i / m.rate i)) := by rw [Finset.sum_sub_distrib]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      ring

private theorem component_nonneg {ν : ℝ} (hle : ∀ i, ν ≤ m.rate i) (i : ι) :
    0 ≤ m.weight i * (1 - ν / m.rate i) :=
  mul_nonneg (m.weight_nonneg i) (sub_nonneg.mpr ((div_le_one (m.rate_pos i)).mpr (hle i)))

theorem product_le_one {ν : ℝ} (hle : ∀ i, ν ≤ m.rate i) :
    ν * shortCoefficient m ≤ 1 := by
  apply sub_nonneg.mp
  rw [gap_identity]
  exact Finset.sum_nonneg fun i _ => component_nonneg m hle i

/-- A unit product characterizes a common rate on the occupied components. -/
theorem product_eq_one_iff {ν : ℝ} (hν : 0 < ν) (hle : ∀ i, ν ≤ m.rate i) :
    ν * shortCoefficient m = 1 ↔ ∀ i, 0 < m.weight i → m.rate i = ν := by
  constructor
  · intro h i hi
    have hs : ∑ j, m.weight j * (1 - ν / m.rate j) = 0 := by
      rw [← gap_identity, h, sub_self]
    have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => component_nonneg m hle j)).mp hs i (Finset.mem_univ i)
    have hz' := (mul_eq_zero.mp hz).resolve_left hi.ne'
    have hd : ν / m.rate i = 1 := by linarith
    simpa using ((div_eq_iff (m.rate_pos i).ne').mp hd).symm
  · intro h
    have hs : ∑ i, m.weight i * (1 - ν / m.rate i) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      by_cases hw : 0 < m.weight i
      · simp [h i hw, hν.ne']
      · simp [le_antisymm (le_of_not_gt hw) (m.weight_nonneg i)]
    rw [← gap_identity] at hs
    linarith

/-- At rates at least c times the lower endpoint, each unit of weight costs
at least 1 − 1/c of deficit. -/
theorem faster_weight_bound {ν c : ℝ} (hc : 1 < c) (hle : ∀ i, ν ≤ m.rate i) :
    (∑ i, if c * ν ≤ m.rate i then m.weight i else 0) ≤
      (1 - ν * shortCoefficient m) / (1 - 1 / c) := by
  have hc₀ : 0 < c := by linarith
  have hden : 0 < 1 - 1 / c := sub_pos.mpr ((div_lt_one hc₀).mpr hc)
  rw [le_div_iff₀ hden, gap_identity, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  by_cases hfast : c * ν ≤ m.rate i
  · rw [ite_eq_left hfast]
    apply mul_le_mul_of_nonneg_left _ (m.weight_nonneg i)
    apply sub_le_sub_left
    apply (div_le_div_iff₀ (m.rate_pos i) hc₀).mpr
    simpa [mul_comm] using hfast
  · rw [ite_eq_right hfast, zero_mul]
    exact component_nonneg m hle i

/-- The 1:10:16 mixture at rates 1/16, 1, 16 has the same short coefficient
as a single unit-rate clock. Its lowest visible frequency gives product 1/16. -/
theorem three_rate_control :
    let L : ℝ := (1 / 27) / (1 / 16) + (10 / 27) / 1 + (16 / 27) / 16
    L = 1 ∧ (1 / 16) * L = 1 / 16 := by
  norm_num

end Unification.WeilRatePurity
