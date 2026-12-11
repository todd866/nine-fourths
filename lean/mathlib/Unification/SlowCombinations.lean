import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset

/-!
# Slow combinations of free oscillator phases

`N` frequencies in `[0, F]` have a slow `{-1, 0, 1}` combination; for `N = 50` and `F = 100` the
period is at least `(2 ^ 50 - 1) / 5000`.

`N` real frequencies in `[0, F]` have `2 ^ N` subset sums in `[0, N * F]`. Two distinct subsets
then differ by at most `N * F / (2 ^ N - 1)`, so a nonzero `k` with each `kᵢ ∈ {-1, 0, 1}`
satisfies `|∑ kᵢ fᵢ| ≤ N * F / (2 ^ N - 1)`. The collective phase `∑ kᵢ θᵢ(t)` moves by at most
`2 * π * t * N * F / (2 ^ N - 1)`. Whenever `N * F > 0`, that displacement stays within one turn on
the interval of length `(2 ^ N - 1) / (N * F)`. For `N = 50` and `F = 100` the checked bound is
`(2 ^ 50 - 1) / 5000` (`exists_slow_period_fifty`).

One time line is dense on the torus (`Unification.TimeEquidistributed`), yet high-order
combinations are exponentially slow. Full alignment of many clocks is exponentially rare
(`Unification.AlignmentRare`). Among integer rates the independent clocks are the primes
(`Unification.PrimeRooted`). Those readings are not hypotheses of the theorems below: the only
assumption here is a finite band of real frequencies.

Sorting the indexed subset sums gives a small adjacent gap. Subtracting the two membership
indicators turns that gap into a signed frequency combination.
-/

namespace Unification.SlowCombinations

open scoped BigOperators

/-- The sum of the frequencies indexed by a subset. -/
noncomputable def subsetSum {N : ℕ} (f : Fin N → ℝ) (s : Finset (Fin N)) : ℝ :=
  ∑ i ∈ s, f i

/-- There are exactly `2 ^ N` subset labels. -/
theorem card_subsets (N : ℕ) : Fintype.card (Finset (Fin N)) = 2 ^ N := by
  rw [Fintype.card_finset, Fintype.card_fin]

/-- Every subset sum lies in the common frequency interval. -/
theorem subsetSum_bounds {N : ℕ} {F : ℝ} (f : Fin N → ℝ)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ F) (s : Finset (Fin N)) :
    0 ≤ subsetSum f s ∧ subsetSum f s ≤ (N : ℝ) * F := by
  constructor
  · exact Finset.sum_nonneg fun i _ => (hf i).1
  · calc
      subsetSum f s ≤ ∑ i : Fin N, f i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun i _ _ => (hf i).1
      _ ≤ ∑ _i : Fin N, F := Finset.sum_le_sum fun i _ => (hf i).2
      _ = (N : ℝ) * F := by
        simp [nsmul_eq_mul]

private theorem exists_close_pair {m : ℕ} (hm : 2 ≤ m) {B : ℝ}
    (x : Fin m → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ B) :
    ∃ i j, i ≠ j ∧ |x i - x j| ≤ B / ((m - 1 : ℕ) : ℝ) := by
  let σ := Tuple.sort x
  let y (i : ℕ) : ℝ := if h : i < m then x (σ ⟨i, h⟩) else 0
  let d := B / ((m - 1 : ℕ) : ℝ)
  have hpos : 0 < ((m - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < m - 1 by omega)
  have htotal : (∑ i ∈ Finset.range (m - 1), (y (i + 1) - y i)) ≤ B := by
    rw [Finset.sum_range_sub]
    have hlast : m - 1 < m := by omega
    have hzero : 0 < m := by omega
    simp only [y, dite_eq_left hlast, dite_eq_left hzero]
    exact (sub_le_self _ (hx _).1).trans (hx _).2
  have hgap : ∃ i ∈ Finset.range (m - 1), y (i + 1) - y i ≤ d := by
    by_contra! h
    have hlt : (∑ _i ∈ Finset.range (m - 1), d) <
        ∑ i ∈ Finset.range (m - 1), (y (i + 1) - y i) :=
      Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (by omega)⟩ h
    have hconst : (∑ _i ∈ Finset.range (m - 1), d) = B := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, d]
      exact mul_div_cancel₀ B hpos.ne'
    rw [hconst] at hlt
    exact (not_lt_of_ge htotal) hlt
  obtain ⟨i, hi, hgap⟩ := hgap
  have hi' := Finset.mem_range.mp hi
  have h₀ : i < m := by omega
  have h₁ : i + 1 < m := by omega
  simp only [y, dite_eq_left h₀, dite_eq_left h₁] at hgap
  have hle : x (σ ⟨i, h₀⟩) ≤ x (σ ⟨i + 1, h₁⟩) :=
    Tuple.monotone_sort x (show (⟨i, h₀⟩ : Fin m) ≤ ⟨i + 1, h₁⟩ from Nat.le_succ i)
  refine ⟨σ ⟨i + 1, h₁⟩, σ ⟨i, h₀⟩, ?_, ?_⟩
  · intro he
    have h := congrArg Fin.val (σ.injective he)
    change i + 1 = i at h
    omega
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    exact hgap

/-- Two distinct subsets have sums within the mean gap of the sorted subset sums. -/
theorem exists_close_subset_sums {N : ℕ} (hN : 0 < N) {F : ℝ}
    (f : Fin N → ℝ) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ F) :
    ∃ s u : Finset (Fin N), s ≠ u ∧
      |subsetSum f s - subsetSum f u| ≤ (N : ℝ) * F / ((2 : ℝ) ^ N - 1) := by
  classical
  let e := (Fintype.equivFinOfCardEq (card_subsets N)).symm
  have hm : 2 ≤ (2 : ℕ) ^ N := Nat.one_lt_pow hN.ne' (by decide)
  obtain ⟨i, j, hij, hgap⟩ :=
    exists_close_pair hm (fun i => subsetSum f (e i)) fun i => subsetSum_bounds f hf (e i)
  refine ⟨e i, e j, fun h => hij (e.injective h), ?_⟩
  have hcast : (((2 : ℕ) ^ N - 1 : ℕ) : ℝ) = (2 : ℝ) ^ N - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_pow]
    norm_num
  simpa only [hcast] using hgap

/-- The difference of two subset membership indicators. -/
def subsetDifference {N : ℕ} (s u : Finset (Fin N)) (i : Fin N) : ℤ :=
  (if i ∈ s then 1 else 0) - (if i ∈ u then 1 else 0)

private theorem sum_subsetDifference {N : ℕ} (f : Fin N → ℝ)
    (s u : Finset (Fin N)) :
    (∑ i, (subsetDifference s u i : ℝ) * f i) = subsetSum f s - subsetSum f u := by
  have hsum (v : Finset (Fin N)) :
      (∑ i : Fin N, ((if i ∈ v then (1 : ℤ) else 0 : ℤ) : ℝ) * f i) = subsetSum f v := by
    unfold subsetSum
    have hv : (Finset.univ.filter fun i => i ∈ v) = v := by
      ext i
      simp
    conv_rhs => rw [← hv, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ v <;> simp [hi]
  simp only [subsetDifference, Int.cast_sub, sub_mul, Finset.sum_sub_distrib, hsum]

/-- A nonzero signed frequency combination has magnitude at most the mean subset-sum gap. -/
theorem exists_slow_combination {N : ℕ} (hN : 0 < N) {F : ℝ}
    (f : Fin N → ℝ) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ F) :
    ∃ k : Fin N → ℤ, k ≠ 0 ∧
      (∀ i, k i = -1 ∨ k i = 0 ∨ k i = 1) ∧
      |∑ i, (k i : ℝ) * f i| ≤ (N : ℝ) * F / ((2 : ℝ) ^ N - 1) := by
  obtain ⟨s, u, hsu, hgap⟩ := exists_close_subset_sums hN f hf
  refine ⟨subsetDifference s u, ?_, ?_, ?_⟩
  · intro hzero
    apply hsu
    ext i
    have hi : subsetDifference s u i = 0 := congrFun hzero i
    by_cases hs : i ∈ s <;> by_cases hu : i ∈ u
    · simp [hs, hu]
    · have hdiff : subsetDifference s u i = 1 := by simp [subsetDifference, hs, hu]
      omega
    · have hdiff : subsetDifference s u i = -1 := by simp [subsetDifference, hs, hu]
      omega
    · simp [hs, hu]
  · intro i
    by_cases hs : i ∈ s <;> by_cases hu : i ∈ u <;>
      simp only [subsetDifference, hs, hu] <;> decide
  · rw [sum_subsetDifference]
    exact hgap

/-- The real-valued phase of a free oscillator whose frequency is measured in cycles per unit time. -/
noncomputable def freePhase {N : ℕ} (f θ₀ : Fin N → ℝ) (i : Fin N) (t : ℝ) : ℝ :=
  θ₀ i + (2 * Real.pi * t) * f i

/-- One signed combination controls the collective phase displacement for every elapsed time. -/
theorem exists_slow_collective_phase {N : ℕ} (hN : 0 < N) {F : ℝ}
    (f θ₀ : Fin N → ℝ) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ F) :
    ∃ k : Fin N → ℤ, k ≠ 0 ∧
      (∀ i, k i = -1 ∨ k i = 0 ∨ k i = 1) ∧
      ∀ t : ℝ, 0 ≤ t →
        |(∑ i, (k i : ℝ) * freePhase f θ₀ i t) -
          (∑ i, (k i : ℝ) * freePhase f θ₀ i 0)| ≤
          2 * Real.pi * t * ((N : ℝ) * F / ((2 : ℝ) ^ N - 1)) := by
  obtain ⟨k, hk, hcoeff, hgap⟩ := exists_slow_combination hN f hf
  refine ⟨k, hk, hcoeff, fun t ht => ?_⟩
  have hphase : (∑ i, (k i : ℝ) * freePhase f θ₀ i t) -
      (∑ i, (k i : ℝ) * freePhase f θ₀ i 0) =
      (2 * Real.pi * t) * ∑ i, (k i : ℝ) * f i := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold freePhase
    ring
  have ht' : 0 ≤ 2 * Real.pi * t := by positivity
  rw [hphase, abs_mul, abs_of_nonneg ht']
  exact mul_le_mul_of_nonneg_left hgap ht'

/-- For `N = 50` frequencies in `[0, 100]`, some nonzero combination with coefficients in
`{-1, 0, 1}` has collective period at least `(2 ^ 50 - 1) / 5000`. On that interval the
collective phase advances by at most one full turn. -/
theorem exists_slow_period_fifty (f θ₀ : Fin 50 → ℝ)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 100) :
    ∃ k : Fin 50 → ℤ, k ≠ 0 ∧
      (∀ i, k i = -1 ∨ k i = 0 ∨ k i = 1) ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ ((2 : ℝ) ^ 50 - 1) / 5000 →
        |(∑ i, (k i : ℝ) * freePhase f θ₀ i t) -
          (∑ i, (k i : ℝ) * freePhase f θ₀ i 0)| ≤
          2 * Real.pi := by
  obtain ⟨k, hk, hcoeff, hmove⟩ :=
    exists_slow_collective_phase (N := 50) (F := 100) (by decide) f θ₀ hf
  refine ⟨k, hk, hcoeff, fun t ht htT => ?_⟩
  have hmove_t := hmove t ht
  have hprod : (50 : ℝ) * 100 = 5000 := by norm_num
  have hden : (0 : ℝ) < (2 : ℝ) ^ 50 - 1 := by norm_num
  have hc : 0 ≤ 5000 / ((2 : ℝ) ^ 50 - 1) := div_nonneg (by norm_num) hden.le
  have hunit :
      ((2 : ℝ) ^ 50 - 1) / 5000 * (5000 / ((2 : ℝ) ^ 50 - 1)) = 1 := by
    field_simp [hden.ne']
  calc
    |(∑ i, (k i : ℝ) * freePhase f θ₀ i t) -
        (∑ i, (k i : ℝ) * freePhase f θ₀ i 0)|
      ≤ 2 * Real.pi * t * ((50 : ℝ) * 100 / ((2 : ℝ) ^ 50 - 1)) := hmove_t
    _ = 2 * Real.pi * (t * (5000 / ((2 : ℝ) ^ 50 - 1))) := by
        rw [hprod]; ring
    _ ≤ 2 * Real.pi *
        ((((2 : ℝ) ^ 50 - 1) / 5000) * (5000 / ((2 : ℝ) ^ 50 - 1))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul_of_nonneg_right htT hc
    _ = 2 * Real.pi * 1 := by rw [hunit]
    _ = 2 * Real.pi := by ring

#print axioms card_subsets
#print axioms subsetSum_bounds
#print axioms exists_close_pair
#print axioms exists_close_subset_sums
#print axioms sum_subsetDifference
#print axioms exists_slow_combination
#print axioms exists_slow_collective_phase
#print axioms exists_slow_period_fifty

end Unification.SlowCombinations
