import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset

/-!
# Slow oscillator combinations

For 50 free oscillators with frequencies in `[0, 100]` cycles per unit time, some signed
phase combination stays within one turn of its start on `[0, (2^50 − 1)/5000]`.

The phase bounds use the real-valued free oscillator phase `θᵢ(t) = θ₀ᵢ + 2πtfᵢ`, in radians,
with arbitrary initial phase `θ₀ᵢ` and frequency `fᵢ` in cycles per unit time.

A nonempty family of `N` frequencies in `[0, F]` has at least two subsets. Sorting them by their sums in
`[0, N * F]` gives `2 ^ N - 1` adjacent gaps whose total is at most `N * F`. Two distinct subsets
therefore have sums within `N * F / (2 ^ N - 1)` of each other. Subtracting their membership
indicators gives a nonzero coefficient vector `k` with entries in `{-1, 0, 1}` and
`|∑ kᵢ fᵢ| ≤ N * F / (2 ^ N - 1)`. For this same `k` and every `t ≥ 0`, the absolute
displacement of the collective phase `∑ kᵢ θᵢ(t)` from time zero is at most
`2 * π * t * N * F / (2 ^ N - 1)`. When `N * F > 0`, this is at most one turn throughout
`[0, (2 ^ N - 1) / (N * F)]`. The collective phase is stationary if the signed frequency sum is zero.

For a hierarchy of positive frequencies, the real-time orbit of a pair with an irrational
frequency ratio is dense in the two-torus (`Unification.Scale.Hierarchy.dense_pair_orbit`).

At a cutoff `C`, the logarithms of primes `p ≤ C` are linearly independent over `ℚ`
(`Unification.PrimePhaseCycles.modeEnergy_linearIndependent`). Prime factorization expresses
`log n` for each `1 ≤ n ≤ C` as a sum of prime logarithms weighted by their exponents
(`Unification.Primes.gasEnergy_factorization`). Each prime divisor of `n` is at most `n`, and
each prime at most `C` is among the integers `1 ≤ n ≤ C`, so these prime logarithms form a
basis of the rational span of those integer logarithms. The dimension is the number of primes
at most `C` (`Unification.PrimePhaseCycles.cutoff_finrank`).
-/

namespace Unification.SlowCombinations

open scoped BigOperators

/-- The sum of the frequencies indexed by a subset. -/
noncomputable def subsetSum {N : ℕ} (f : Fin N → ℝ) (s : Finset (Fin N)) : ℝ :=
  ∑ i ∈ s, f i

/-- There are exactly `2 ^ N` subset labels. -/
theorem card_subsets (N : ℕ) : Fintype.card (Finset (Fin N)) = 2 ^ N := by
  rw [Fintype.card_finset, Fintype.card_fin]

/-- Every subset sum of frequencies in `[0, F]` lies in `[0, N * F]`. -/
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

/-- Any m readings in a bounded interval have two within the average spacing. -/
theorem exists_close_pair {m : ℕ} (hm : 2 ≤ m) {B : ℝ}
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

/-- For `N > 0` frequencies in `[0, F]`, two distinct subsets have sums that differ in
absolute value by at most `N * F / (2 ^ N - 1)`. -/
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

/-- For `N > 0` frequencies in `[0, F]`, there is a nonzero coefficient vector with entries in
`{-1, 0, 1}` whose signed frequency sum has magnitude at most `N * F / (2 ^ N - 1)`. -/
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

/-- For `N > 0` free oscillators with frequencies in `[0, F]`, some nonzero coefficient vector
with entries in `{-1, 0, 1}` gives a signed sum of real-valued phases whose absolute displacement
from time zero is at most `2 * π * t * N * F / (2 ^ N - 1)` for every `t ≥ 0`. -/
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

/-- For 50 free oscillators with frequencies in `[0, 100]` cycles per unit time, some nonzero
coefficient vector with entries in `{-1, 0, 1}` gives a signed sum of real-valued phases whose
absolute displacement from time zero is at most one turn throughout `[0, (2 ^ 50 - 1) / 5000]`. -/
theorem exists_phase_displacement_le_one_turn_fifty (f θ₀ : Fin 50 → ℝ)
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

@[deprecated exists_phase_displacement_le_one_turn_fifty (since := "2026-12-11")]
alias exists_slow_period_fifty := exists_phase_displacement_le_one_turn_fifty

#print axioms card_subsets
#print axioms subsetSum_bounds
#print axioms exists_close_pair
#print axioms exists_close_subset_sums
#print axioms sum_subsetDifference
#print axioms exists_slow_combination
#print axioms exists_slow_collective_phase
#print axioms exists_phase_displacement_le_one_turn_fifty

end Unification.SlowCombinations
