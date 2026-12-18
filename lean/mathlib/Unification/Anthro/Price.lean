/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# The Price Equation and Multilevel Selection

Exact finite-population identities for evolutionary change in a trait, following:

* G. R. Price (1970), *Selection and Covariance*, Nature **227**(5257), 520–521,
  doi `10.1038/227520a0`.
* G. R. Price (1972), *Extension of covariance selection mathematics*, Annals of Human
  Genetics **35**(4), 485–490, doi `10.1111/j.1469-1809.1957.tb01874.x`.
* S. Okasha (2006), *Evolution and the Levels of Selection*, Oxford University Press,
  doi `10.1093/acprof:oso/9780199267972.001.0001`.
* W. D. Hamilton (1964), *The genetical evolution of social behaviour. I*, Journal of
  Theoretical Biology **7**(1), 1–16, doi `10.1016/0022-5193(64)90038-4`.

## Ontology of agents

Individuals are the agents. Every individual `i ∈ s` carries a trait value `z i`, a
fitness `w i` (reproductive output or descendant count), and a mean descendant trait
`z' i`. A group is a subset of individuals indexed by a partition map `grp : ι → γ`.
Group-level selection is a level of selection on individuals' traits (the covariance
between group-mean fitness and group-mean trait across the partition), never a group
acting as a separate agent.

## Main results

Here `wMean` is the weighted sum `∑ i ∈ s, q i * f i`. Normalization means the weights
sum to one. With nonnegative normalized weights, the sums denoted by `E` are expectations.
The trait-change identities assume normalization and nonzero overall mean fitness `w̄`.
Grouped versions also require nonnegative weights and a grouping that maps each unit
into the specified set of groups at the next level.

1. **Single-level identity** (`price_equation`, `price_equation_div`, `price_equation_uniform`).
   `w̄ · Δz̄ = Cov(w, z) + E[w · (z' - z)]`. The cleared identity `price_equation_mul`
   uses `E[w · z'] - w̄ · z̄` on the left and holds even when `w̄ = 0`.
2. **Two-level identity** (`law_of_total_covariance`, `multilevel_price_recursive`,
   `multilevel_price_expanded`).
   `w̄ · Δz̄ = Cov_G(W, Z) + E_G[E_g[w · z'] - W_g · Z_g]`
   `= Cov_G(W, Z) + E_G[Cov_g(w, z)] + E[w · (z' - z)]`.
   The cleared group term equals `W_g · ΔZ_g` when `W_g ≠ 0`.
3. **Sign conditions and public goods**.
   * With positive overall mean fitness and faithful transmission (`z' = z`),
     `costly_trait_rises_iff` characterizes a rise by between-group covariance exceeding
     the negative of expected within-group covariance. If every within-group covariance
     is nonpositive, a rise requires strictly positive between-group covariance exceeding
     the magnitude of that expectation (`between_group_must_dominate_when_within_costly`).
   * Under the same fitness and transmission assumptions, if positive-weight groups
     have equal mean traits, strictly negative expected within-group covariance forces
     decline (`within_costly_declines_without_between_variance`). Zero permits equality.
   * For `w̄ > 0`, a transmission term below `-Cov(w, z)` forces decline
     (`transmission_error_overwhelms_selection`), while absolute transmission error
     below `Cov(w, z)` forces a rise (`high_fidelity_preserves_selection`).
   * With faithful transmission, linear fitness `w i = w₀ - c · z i + b · Z_{grp i}`
     and `w̄ ≠ 0`, `linear_public_goods_price` gives `w̄ · Δz̄ = b · Var_G(Z) - c · Var(z)`.
     For `w̄ > 0` and `Var(z) > 0`, `hamilton_rule_from_price` then gives
     `Δz̄ > 0 ↔ c < r · b` with `r = Var_G(Z) / Var(z)`.
   * `simpson_reversal_witness`: explicit four-individual, two-group witness where the
     trait is strictly costly within both groups yet rises overall.
4. **Iterated `k`-level Price decomposition** (`iterated_total_covariance`,
   `iterated_price_equation`, `iterated_price_equation_singleton_top`):
   exact induction to `k` nested levels of grouping.
-/

namespace Unification.Anthro.Price

noncomputable section

open Finset BigOperators

section SingleLevel

variable {ι : Type*}

/-- Unnormalized weighted sum of `f` over `s`. It is a weighted mean when `∑ i ∈ s, q i = 1`. -/
def wMean (s : Finset ι) (q : ι → ℝ) (f : ι → ℝ) : ℝ :=
  ∑ i ∈ s, q i * f i

/-- Weighted sum of products of deviations from `wMean`. For normalized nonnegative
weights this is the covariance of `f` and `g`. -/
def wCov (s : Finset ι) (q : ι → ℝ) (f g : ι → ℝ) : ℝ :=
  ∑ i ∈ s, q i * (f i - wMean s q f) * (g i - wMean s q g)

/-- Weighted sum of squared deviations from `wMean`, the variance for normalized
nonnegative weights. -/
def wVar (s : Finset ι) (q : ι → ℝ) (f : ι → ℝ) : ℝ :=
  wCov s q f f

/-- The ratio `E[w · z'] / E[w]` gives the descendant mean for nonzero mean fitness. -/
def descendantMean (s : Finset ι) (q w z' : ι → ℝ) : ℝ :=
  wMean s q (fun i => w i * z' i) / wMean s q w

/-- Change in mean trait `z̄' - z̄` for normalized weights and nonzero mean fitness. -/
def traitChange (s : Finset ι) (q w z z' : ι → ℝ) : ℝ :=
  descendantMean s q w z' - wMean s q z

/-- Transmission term `E[w · (z' - z)]` in the Price equation. -/
def transmissionTerm (s : Finset ι) (q w z z' : ι → ℝ) : ℝ :=
  wMean s q (fun i => w i * (z' i - z i))

/-- Uniform weights `1 / |s|`, normalized when `s` is nonempty. -/
def unifWeight (s : Finset ι) : ι → ℝ :=
  fun _ => (s.card : ℝ)⁻¹

lemma unifWeight_nonneg (s : Finset ι) (i : ι) : 0 ≤ unifWeight s i := by
  unfold unifWeight
  positivity

lemma unifWeight_sum {s : Finset ι} (hs : s.Nonempty) :
    ∑ i ∈ s, unifWeight s i = 1 := by
  unfold unifWeight
  rw [sum_const, nsmul_eq_mul]
  have hcard : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_pos.ne'
  exact mul_inv_cancel₀ hcard

lemma wMean_const {s : Finset ι} {q : ι → ℝ} (hq : ∑ i ∈ s, q i = 1) (c : ℝ) :
    wMean s q (fun _ => c) = c := by
  unfold wMean
  rw [← sum_mul, hq, one_mul]

lemma wMean_add (s : Finset ι) (q f g : ι → ℝ) :
    wMean s q (fun i => f i + g i) = wMean s q f + wMean s q g := by
  unfold wMean
  simp_rw [mul_add]
  exact sum_add_distrib

lemma wMean_sub (s : Finset ι) (q f g : ι → ℝ) :
    wMean s q (fun i => f i - g i) = wMean s q f - wMean s q g := by
  unfold wMean
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib]

lemma wMean_const_mul (s : Finset ι) (q f : ι → ℝ) (c : ℝ) :
    wMean s q (fun i => c * f i) = c * wMean s q f := by
  unfold wMean
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  ring

lemma wMean_nonneg {s : Finset ι} {q f : ι → ℝ}
    (hq0 : ∀ i ∈ s, 0 ≤ q i) (hf0 : ∀ i ∈ s, 0 ≤ f i) :
    0 ≤ wMean s q f :=
  sum_nonneg fun i hi => mul_nonneg (hq0 i hi) (hf0 i hi)

lemma wMean_nonpos {s : Finset ι} {q f : ι → ℝ}
    (hq0 : ∀ i ∈ s, 0 ≤ q i) (hf0 : ∀ i ∈ s, f i ≤ 0) :
    wMean s q f ≤ 0 :=
  sum_nonpos fun i hi => mul_nonpos_of_nonneg_of_nonpos (hq0 i hi) (hf0 i hi)

/-- For weights summing to one, `Cov(f, g) = E[f · g] - E[f] · E[g]`. -/
theorem wCov_eq_mean_mul_sub {s : Finset ι} {q : ι → ℝ} (hq : ∑ i ∈ s, q i = 1)
    (f g : ι → ℝ) :
    wCov s q f g = wMean s q (fun i => f i * g i) - wMean s q f * wMean s q g := by
  unfold wCov wMean
  generalize hmf : (∑ j ∈ s, q j * f j) = mf
  generalize hmg : (∑ j ∈ s, q j * g j) = mg
  have h :
      ∑ i ∈ s, q i * (f i - mf) * (g i - mg) =
      (∑ i ∈ s, q i * (f i * g i)) -
        mg * (∑ i ∈ s, q i * f i) -
        mf * (∑ i ∈ s, q i * g i) +
        (mf * mg) * (∑ i ∈ s, q i) := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    ring
  rw [h, hmf, hmg, hq]
  ring

theorem wVar_nonneg {s : Finset ι} {q : ι → ℝ} (hq0 : ∀ i ∈ s, 0 ≤ q i) (f : ι → ℝ) :
    0 ≤ wVar s q f := by
  unfold wVar wCov
  refine sum_nonneg fun i hi => ?_
  have hsq : q i * (f i - wMean s q f) * (f i - wMean s q f) =
      q i * (f i - wMean s q f) ^ 2 := by ring
  rw [hsq]
  exact mul_nonneg (hq0 i hi) (sq_nonneg _)

theorem wCov_comm (s : Finset ι) (q f g : ι → ℝ) :
    wCov s q f g = wCov s q g f := by
  unfold wCov
  refine sum_congr rfl fun i _ => ?_
  ring

theorem wCov_const_right {s : Finset ι} {q : ι → ℝ} (hq : ∑ i ∈ s, q i = 1)
    (f : ι → ℝ) (c : ℝ) :
    wCov s q f (fun _ => c) = 0 := by
  rw [wCov_eq_mean_mul_sub hq, wMean_const hq]
  unfold wMean
  have h : (∑ i ∈ s, q i * (f i * c)) = (∑ i ∈ s, q i * f i) * c := by
    rw [sum_mul]
    refine sum_congr rfl fun i _ => ?_
    ring
  rw [h]
  ring

theorem wCov_const_left {s : Finset ι} {q : ι → ℝ} (hq : ∑ i ∈ s, q i = 1)
    (c : ℝ) (g : ι → ℝ) :
    wCov s q (fun _ => c) g = 0 := by
  rw [wCov_comm, wCov_const_right hq]

theorem wCov_zero_of_eq_on_support {s : Finset ι} {q : ι → ℝ} (hq : ∑ i ∈ s, q i = 1)
    (f g : ι → ℝ) (c : ℝ) (hc : ∀ i ∈ s, q i ≠ 0 → g i = c) :
    wCov s q f g = 0 := by
  have hmean : wMean s q g = c := by
    have : wMean s q g = wMean s q (fun _ => c) := by
      unfold wMean
      refine sum_congr rfl fun i hi => ?_
      by_cases hqi : q i = 0
      · simp [hqi]
      · rw [hc i hi hqi]
    rw [this, wMean_const hq]
  unfold wCov
  refine sum_eq_zero fun i hi => ?_
  by_cases hqi : q i = 0
  · simp [hqi]
  · rw [hc i hi hqi, hmean, sub_self, mul_zero]

theorem wCov_singleton {x : ι} {q : ι → ℝ} (hq : q x = 1) (f g : ι → ℝ) :
    wCov ({x} : Finset ι) q f g = 0 := by
  unfold wCov wMean
  simp [hq]

theorem wCov_add_left {s : Finset ι} {q : ι → ℝ} (hq : ∑ i ∈ s, q i = 1)
    (f₁ f₂ g : ι → ℝ) :
    wCov s q (fun i => f₁ i + f₂ i) g = wCov s q f₁ g + wCov s q f₂ g := by
  rw [wCov_eq_mean_mul_sub hq, wCov_eq_mean_mul_sub hq, wCov_eq_mean_mul_sub hq, wMean_add]
  have hmul :
      wMean s q (fun i => (f₁ i + f₂ i) * g i) =
      wMean s q (fun i => f₁ i * g i) + wMean s q (fun i => f₂ i * g i) := by
    rw [← wMean_add]
    unfold wMean
    refine sum_congr rfl fun i _ => ?_
    ring
  rw [hmul]
  ring

theorem wCov_sub_left {s : Finset ι} {q : ι → ℝ} (hq : ∑ i ∈ s, q i = 1)
    (f₁ f₂ g : ι → ℝ) :
    wCov s q (fun i => f₁ i - f₂ i) g = wCov s q f₁ g - wCov s q f₂ g := by
  rw [wCov_eq_mean_mul_sub hq, wCov_eq_mean_mul_sub hq, wCov_eq_mean_mul_sub hq, wMean_sub]
  have hmul :
      wMean s q (fun i => (f₁ i - f₂ i) * g i) =
      wMean s q (fun i => f₁ i * g i) - wMean s q (fun i => f₂ i * g i) := by
    rw [← wMean_sub]
    unfold wMean
    refine sum_congr rfl fun i _ => ?_
    ring
  rw [hmul]
  ring

theorem wCov_const_mul_left {s : Finset ι} {q : ι → ℝ} (hq : ∑ i ∈ s, q i = 1)
    (c : ℝ) (f g : ι → ℝ) :
    wCov s q (fun i => c * f i) g = c * wCov s q f g := by
  rw [wCov_eq_mean_mul_sub hq, wCov_eq_mean_mul_sub hq, wMean_const_mul]
  have hmul :
      wMean s q (fun i => c * f i * g i) = c * wMean s q (fun i => f i * g i) := by
    rw [← wMean_const_mul]
    unfold wMean
    refine sum_congr rfl fun i _ => ?_
    ring
  rw [hmul]
  ring

theorem wCov_add_right {s : Finset ι} {q : ι → ℝ} (hq : ∑ i ∈ s, q i = 1)
    (f g₁ g₂ : ι → ℝ) :
    wCov s q f (fun i => g₁ i + g₂ i) = wCov s q f g₁ + wCov s q f g₂ := by
  rw [wCov_comm, wCov_add_left hq, wCov_comm s q g₁ f, wCov_comm s q g₂ f]

theorem wCov_sub_right {s : Finset ι} {q : ι → ℝ} (hq : ∑ i ∈ s, q i = 1)
    (f g₁ g₂ : ι → ℝ) :
    wCov s q f (fun i => g₁ i - g₂ i) = wCov s q f g₁ - wCov s q f g₂ := by
  rw [wCov_comm, wCov_sub_left hq, wCov_comm s q g₁ f, wCov_comm s q g₂ f]

theorem wCov_const_mul_right {s : Finset ι} {q : ι → ℝ} (hq : ∑ i ∈ s, q i = 1)
    (c : ℝ) (f g : ι → ℝ) :
    wCov s q f (fun i => c * g i) = c * wCov s q f g := by
  rw [wCov_comm, wCov_const_mul_left hq, wCov_comm]

theorem wMean_congr_support {s : Finset ι} {q f f' : ι → ℝ}
    (h : ∀ i ∈ s, q i ≠ 0 → f i = f' i) :
    wMean s q f = wMean s q f' := by
  unfold wMean
  refine sum_congr rfl fun i hi => ?_
  by_cases hq : q i = 0
  · simp [hq]
  · rw [h i hi hq]

theorem wCov_congr_support_left {s : Finset ι} {q f f' g : ι → ℝ}
    (h : ∀ i ∈ s, q i ≠ 0 → f i = f' i) :
    wCov s q f g = wCov s q f' g := by
  unfold wCov
  rw [wMean_congr_support h]
  refine sum_congr rfl fun i hi => ?_
  by_cases hq : q i = 0
  · simp [hq]
  · rw [h i hi hq]

/-- Uniform-weight mean as the arithmetic average over `s`. -/
theorem wMean_unifWeight (s : Finset ι) (f : ι → ℝ) :
    wMean s (unifWeight s) f = (∑ i ∈ s, f i) / s.card := by
  unfold wMean unifWeight
  rw [← mul_sum, div_eq_inv_mul]

/-- Weighted variance written as the weighted mean of squared deviations. -/
theorem wVar_eq_wMean_sq (s : Finset ι) (q f : ι → ℝ) :
    wVar s q f = wMean s q (fun i => (f i - wMean s q f) ^ 2) := by
  unfold wVar wCov wMean
  refine sum_congr rfl fun i _ => ?_
  ring

/-- Uniform-weight variance as the arithmetic average of squared deviations over `s`. -/
theorem wVar_unifWeight (s : Finset ι) (f : ι → ℝ) :
    wVar s (unifWeight s) f = (∑ i ∈ s, (f i - wMean s (unifWeight s) f) ^ 2) / s.card := by
  rw [wVar_eq_wMean_sq, wMean_unifWeight]

/-- For weights summing to one, the parallel-axis identity expresses mean squared
deviation about `c` as variance plus the squared shift `(wMean s q f - c)²`. -/
theorem wMean_sq_sub_eq_wVar_add {s : Finset ι} {q : ι → ℝ} (hq : ∑ i ∈ s, q i = 1)
    (f : ι → ℝ) (c : ℝ) :
    wMean s q (fun i => (f i - c) ^ 2) = wVar s q f + (wMean s q f - c) ^ 2 := by
  rw [wVar_eq_wMean_sq]
  have hdev : wMean s q (fun i => f i - wMean s q f) = 0 := by
    rw [wMean_sub, wMean_const hq, sub_self]
  have hexp : wMean s q (fun i => (f i - c) ^ 2) =
      wMean s q (fun i => (f i - wMean s q f) ^ 2) +
        2 * (wMean s q f - c) * wMean s q (fun i => f i - wMean s q f) +
        wMean s q (fun _ => (wMean s q f - c) ^ 2) := by
    rw [← wMean_const_mul, ← wMean_add, ← wMean_add]
    unfold wMean
    refine sum_congr rfl fun i _ => ?_
    ring
  rw [hexp, hdev, mul_zero, add_zero, wMean_const hq]

/-- For weights summing to one, the weighted mean minimizes mean squared deviation. -/
theorem wVar_le_wMean_sq_sub {s : Finset ι} {q : ι → ℝ} (hq : ∑ i ∈ s, q i = 1)
    (f : ι → ℝ) (c : ℝ) :
    wVar s q f ≤ wMean s q (fun i => (f i - c) ^ 2) := by
  rw [wMean_sq_sub_eq_wVar_add hq]
  linarith [sq_nonneg (wMean s q f - c)]

/-- Popoviciu's bound for weighted variance: if every value on `s` lies in `[m, M]` and weights
are nonnegative and sum to `1`, then `wVar s q f ≤ (M - m)² / 4`. -/
theorem wVar_le_of_bounds {s : Finset ι} {q : ι → ℝ} (hq : ∑ i ∈ s, q i = 1)
    (hq0 : ∀ i ∈ s, 0 ≤ q i) {f : ι → ℝ} {m M : ℝ}
    (hf : ∀ i ∈ s, m ≤ f i ∧ f i ≤ M) :
    wVar s q f ≤ (M - m) ^ 2 / 4 := by
  calc wVar s q f ≤ wMean s q (fun i => (f i - (m + M) / 2) ^ 2) :=
        wVar_le_wMean_sq_sub hq f ((m + M) / 2)
    _ ≤ wMean s q (fun _ => (M - m) ^ 2 / 4) := by
        unfold wMean
        refine sum_le_sum fun i hi => ?_
        obtain ⟨h1, h2⟩ := hf i hi
        exact mul_le_mul_of_nonneg_left (by nlinarith) (hq0 i hi)
    _ = (M - m) ^ 2 / 4 := wMean_const hq _

/-- For weights summing to one, subtracting a constant preserves weighted variance. -/
theorem wVar_sub_const {s : Finset ι} {q : ι → ℝ} (hq : ∑ i ∈ s, q i = 1)
    (f : ι → ℝ) (c : ℝ) :
    wVar s q (fun i => f i - c) = wVar s q f := by
  unfold wVar
  rw [wCov_sub_left hq, wCov_const_left hq, sub_zero, wCov_sub_right hq, wCov_const_right hq,
    sub_zero]

/-- For weights summing to one, adding a constant preserves weighted variance. -/
theorem wVar_add_const {s : Finset ι} {q : ι → ℝ} (hq : ∑ i ∈ s, q i = 1)
    (f : ι → ℝ) (c : ℝ) :
    wVar s q (fun i => f i + c) = wVar s q f := by
  unfold wVar
  rw [wCov_add_left hq, wCov_const_left hq, add_zero, wCov_add_right hq, wCov_const_right hq,
    add_zero]

/-- Double-sum identity for weighted covariance when weights sum to `1`:
`2 · Cov(f, g) = ∑_i ∑_j q_i q_j (f_i - f_j)(g_i - g_j)`. -/
theorem wCov_double_sum {s : Finset ι} {q : ι → ℝ} (hq : ∑ i ∈ s, q i = 1) (f g : ι → ℝ) :
    2 * wCov s q f g = ∑ i ∈ s, ∑ j ∈ s, q i * q j * ((f i - f j) * (g i - g j)) := by
  rw [wCov_eq_mean_mul_sub hq]
  unfold wMean
  have hsum : ∑ i ∈ s, ∑ j ∈ s, q i * q j * ((f i - f j) * (g i - g j)) =
      (∑ i ∈ s, q i * (f i * g i)) * (∑ j ∈ s, q j) +
        (∑ i ∈ s, q i) * (∑ j ∈ s, q j * (f j * g j)) -
        (∑ i ∈ s, q i * f i) * (∑ j ∈ s, q j * g j) -
        (∑ i ∈ s, q i * g i) * (∑ j ∈ s, q j * f j) := by
    simp only [sum_mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [hsum, hq]
  ring

/-- Weighted Chebyshev sum inequality on a set `S`: if `φ` is monotone on `S` containing every
value of `f` on `s`, and weights are nonnegative and sum to `1`, then `Cov(φ ∘ f, f) ≥ 0`. -/
theorem wCov_comp_monotoneOn_nonneg {s : Finset ι} {q : ι → ℝ} (hq : ∑ i ∈ s, q i = 1)
    (hq0 : ∀ i ∈ s, 0 ≤ q i) {φ : ℝ → ℝ} {S : Set ℝ} (hφ : MonotoneOn φ S) (f : ι → ℝ)
    (hf : ∀ i ∈ s, f i ∈ S) :
    0 ≤ wCov s q (fun i => φ (f i)) f := by
  have h := wCov_double_sum hq (fun i => φ (f i)) f
  have hnn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, q i * q j * ((φ (f i) - φ (f j)) * (f i - f j)) := by
    refine sum_nonneg fun i hi => sum_nonneg fun j hj => ?_
    refine mul_nonneg (mul_nonneg (hq0 i hi) (hq0 j hj)) ?_
    rcases le_total (f i) (f j) with hle | hle
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (hφ (hf i hi) (hf j hj) hle)) (sub_nonpos.mpr hle)
    · exact mul_nonneg (sub_nonneg.mpr (hφ (hf j hj) (hf i hi) hle)) (sub_nonneg.mpr hle)
  linarith

/-- Weighted Chebyshev sum inequality: if `φ` is monotone and weights are nonnegative and sum to
`1`, then `Cov(φ ∘ f, f) ≥ 0`. -/
theorem wCov_comp_monotone_nonneg {s : Finset ι} {q : ι → ℝ} (hq : ∑ i ∈ s, q i = 1)
    (hq0 : ∀ i ∈ s, 0 ≤ q i) {φ : ℝ → ℝ} (hφ : Monotone φ) (f : ι → ℝ) :
    0 ≤ wCov s q (fun i => φ (f i)) f :=
  wCov_comp_monotoneOn_nonneg hq hq0 (hφ.monotoneOn Set.univ) f (fun _ _ => Set.mem_univ _)

/-- Sign equivalence for bilinear rate identities: if `W > 0`, `V > 0`, and
`W * Δ = V * (r * b - c)`, then `0 < Δ ↔ c < r * b`. -/
theorem hamilton_sign {W V Δ r b c : ℝ} (hW : 0 < W) (hV : 0 < V)
    (h : W * Δ = V * (r * b - c)) : 0 < Δ ↔ c < r * b := by
  constructor
  · intro hΔ
    have hpos : 0 < V * (r * b - c) := h ▸ mul_pos hW hΔ
    have := (pos_iff_pos_of_mul_pos hpos).mp hV
    linarith
  · intro hc
    have hpos : 0 < W * Δ := h ▸ mul_pos hV (by linarith)
    exact (pos_iff_pos_of_mul_pos hpos).mp hW

/-- For normalized weights, the cleared identity with left side `E[w · z'] - w̄ · z̄`
holds even at zero mean fitness. -/
theorem price_equation_mul {s : Finset ι} {q : ι → ℝ} (hq : ∑ i ∈ s, q i = 1)
    (w z z' : ι → ℝ) :
    wMean s q (fun i => w i * z' i) - wMean s q w * wMean s q z =
      wCov s q w z + transmissionTerm s q w z z' := by
  rw [wCov_eq_mean_mul_sub hq]
  unfold transmissionTerm
  have htr :
      wMean s q (fun i => w i * (z' i - z i)) =
      wMean s q (fun i => w i * z' i) - wMean s q (fun i => w i * z i) := by
    rw [← wMean_sub]
    unfold wMean
    refine sum_congr rfl fun i _ => ?_
    ring
  rw [htr]
  ring

/-- For normalized weights and nonzero mean fitness,
`w̄ · Δz̄ = Cov(w, z) + E[w · (z' - z)]`. -/
theorem price_equation {s : Finset ι} {q : ι → ℝ} (hq : ∑ i ∈ s, q i = 1)
    {w : ι → ℝ} (hw : wMean s q w ≠ 0) (z z' : ι → ℝ) :
    wMean s q w * traitChange s q w z z' =
      wCov s q w z + transmissionTerm s q w z z' := by
  unfold traitChange descendantMean
  rw [mul_sub, mul_div_cancel₀ _ hw]
  exact price_equation_mul hq w z z'

/-- For normalized weights and nonzero mean fitness,
`Δz̄ = Cov(w, z) / w̄ + E[w · (z' - z)] / w̄`. -/
theorem price_equation_div {s : Finset ι} {q : ι → ℝ} (hq : ∑ i ∈ s, q i = 1)
    {w : ι → ℝ} (hw : wMean s q w ≠ 0) (z z' : ι → ℝ) :
    traitChange s q w z z' =
      wCov s q w z / wMean s q w + transmissionTerm s q w z z' / wMean s q w := by
  have h := price_equation hq hw z z'
  rw [← add_div, ← h, mul_div_cancel_left₀ _ hw]

/-- Under faithful transmission (`z' = z`), the transmission term vanishes identically. -/
theorem transmissionTerm_faithful (s : Finset ι) (q w z : ι → ℝ) :
    transmissionTerm s q w z z = 0 := by
  unfold transmissionTerm wMean
  simp

/-- With normalized weights, nonzero mean fitness and faithful transmission,
`w̄ · Δz̄ = Cov(w, z)`. -/
theorem price_equation_faithful {s : Finset ι} {q : ι → ℝ} (hq : ∑ i ∈ s, q i = 1)
    {w : ι → ℝ} (hw : wMean s q w ≠ 0) (z : ι → ℝ) :
    wMean s q w * traitChange s q w z z = wCov s q w z := by
  rw [price_equation hq hw z z, transmissionTerm_faithful, add_zero]

/-- Uniform-weight identity for a nonempty population with nonzero mean fitness. -/
theorem price_equation_uniform {s : Finset ι} (hs : s.Nonempty)
    {w : ι → ℝ} (hw : wMean s (unifWeight s) w ≠ 0) (z z' : ι → ℝ) :
    wMean s (unifWeight s) w * traitChange s (unifWeight s) w z z' =
      wCov s (unifWeight s) w z + transmissionTerm s (unifWeight s) w z z' :=
  price_equation (unifWeight_sum hs) hw z z'

/-- With normalized weights and positive mean fitness, the mean trait declines if
the transmission term falls below `-Cov(w, z)`, even if selection favors the trait. -/
theorem transmission_error_overwhelms_selection {s : Finset ι} {q : ι → ℝ}
    (hq : ∑ i ∈ s, q i = 1) {w : ι → ℝ} (hw : 0 < wMean s q w) (z z' : ι → ℝ)
    (hfail : transmissionTerm s q w z z' < -wCov s q w z) :
    traitChange s q w z z' < 0 := by
  have h := price_equation hq hw.ne' z z'
  have hneg : wMean s q w * traitChange s q w z z' < 0 := by linarith
  nlinarith

/-- With normalized weights and positive mean fitness, the mean trait rises if the
absolute value of the transmission term is strictly below `Cov(w, z)`. -/
theorem high_fidelity_preserves_selection {s : Finset ι} {q : ι → ℝ}
    (hq : ∑ i ∈ s, q i = 1) {w : ι → ℝ} (hw : 0 < wMean s q w) (z z' : ι → ℝ)
    (hbound : |transmissionTerm s q w z z'| < wCov s q w z) :
    0 < traitChange s q w z z' := by
  have h := price_equation hq hw.ne' z z'
  have hlo : -wCov s q w z < transmissionTerm s q w z z' := (abs_lt.mp hbound).1
  have hpos : 0 < wMean s q w * traitChange s q w z z' := by linarith
  nlinarith

end SingleLevel

section TwoLevel

variable {ι γ : Type*} [DecidableEq γ]

/-- Members of group `g` in population `s` under assignment `grp : ι → γ`. -/
def groupFiber (s : Finset ι) (grp : ι → γ) (g : γ) : Finset ι :=
  s.filter (fun i => grp i = g)

/-- Total weight of group `g`: `Q_g = ∑_{i ∈ s_g} q_i`. -/
def groupWeight (s : Finset ι) (q : ι → ℝ) (grp : ι → γ) (g : γ) : ℝ :=
  ∑ i ∈ groupFiber s grp g, q i

/-- Conditional within-group weight of individual `i` inside group `g`: `q_i / Q_g`. -/
def condWeight (s : Finset ι) (q : ι → ℝ) (grp : ι → γ) (g : γ) (i : ι) : ℝ :=
  q i / groupWeight s q grp g

/-- Group-level mean of individual quantity `f` within group `g`. -/
def groupMean (s : Finset ι) (q : ι → ℝ) (grp : ι → γ) (f : ι → ℝ) (g : γ) : ℝ :=
  wMean (groupFiber s grp g) (condWeight s q grp g) f

/-- Within-group covariance of `f` and `h` inside group `g`. -/
def withinGroupCov (s : Finset ι) (q : ι → ℝ) (grp : ι → γ) (f h : ι → ℝ) (g : γ) : ℝ :=
  wCov (groupFiber s grp g) (condWeight s q grp g) f h

/-- Cleared within-group change `E_g[w · z'] - W_g · Z_g`. This equals `W_g · ΔZ_g`
when the group mean fitness `W_g` is nonzero. -/
def withinGroupWeightedChange (s : Finset ι) (q w z z' : ι → ℝ) (grp : ι → γ) (g : γ) : ℝ :=
  wMean (groupFiber s grp g) (condWeight s q grp g) (fun i => w i * z' i) -
    groupMean s q grp w g * groupMean s q grp z g

lemma sum_groupFiber_eq {s : Finset ι} {G : Finset γ} {grp : ι → γ}
    (hgrp : ∀ i ∈ s, grp i ∈ G) (f : ι → ℝ) :
    ∑ g ∈ G, ∑ i ∈ groupFiber s grp g, f i = ∑ i ∈ s, f i := by
  unfold groupFiber
  exact sum_fiberwise_of_maps_to hgrp f

lemma groupWeight_nonneg {s : Finset ι} {q : ι → ℝ} (hq0 : ∀ i ∈ s, 0 ≤ q i)
    (grp : ι → γ) (g : γ) :
    0 ≤ groupWeight s q grp g := by
  unfold groupWeight groupFiber
  exact sum_nonneg fun i hi => hq0 i (mem_filter.mp hi).1

lemma groupWeight_sum {s : Finset ι} {G : Finset γ} {grp : ι → γ}
    (hgrp : ∀ i ∈ s, grp i ∈ G) (q : ι → ℝ) :
    ∑ g ∈ G, groupWeight s q grp g = ∑ i ∈ s, q i :=
  sum_groupFiber_eq hgrp q

lemma condWeight_nonneg {s : Finset ι} {q : ι → ℝ} (hq0 : ∀ i ∈ s, 0 ≤ q i)
    (grp : ι → γ) (g : γ) {i : ι} (hi : i ∈ groupFiber s grp g) :
    0 ≤ condWeight s q grp g i :=
  div_nonneg (hq0 i (mem_filter.mp hi).1) (groupWeight_nonneg hq0 grp g)

lemma condWeight_sum {s : Finset ι} {q : ι → ℝ} (grp : ι → γ) {g : γ}
    (hQ : groupWeight s q grp g ≠ 0) :
    ∑ i ∈ groupFiber s grp g, condWeight s q grp g i = 1 := by
  unfold condWeight
  rw [← sum_div]
  exact div_self hQ

lemma eq_zero_of_groupWeight_eq_zero {s : Finset ι} {q : ι → ℝ}
    (hq0 : ∀ i ∈ s, 0 ≤ q i) (grp : ι → γ) {g : γ}
    (hQ : groupWeight s q grp g = 0) {i : ι} (hi : i ∈ groupFiber s grp g) :
    q i = 0 := by
  have h := (sum_eq_zero_iff_of_nonneg fun j hj => hq0 j (mem_filter.mp hj).1).mp hQ
  exact h i hi

lemma groupWeight_mul_groupMean {s : Finset ι} {q : ι → ℝ}
    (hq0 : ∀ i ∈ s, 0 ≤ q i) (grp : ι → γ) (f : ι → ℝ) (g : γ) :
    groupWeight s q grp g * groupMean s q grp f g =
      ∑ i ∈ groupFiber s grp g, q i * f i := by
  unfold groupMean wMean condWeight
  by_cases hQ : groupWeight s q grp g = 0
  · rw [hQ, zero_mul]
    symm
    refine sum_eq_zero fun i hi => ?_
    rw [eq_zero_of_groupWeight_eq_zero hq0 grp hQ hi, zero_mul]
  · rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have hmul : groupWeight s q grp g * (q i / groupWeight s q grp g * f i) =
        (groupWeight s q grp g * (q i / groupWeight s q grp g)) * f i := by ring
    rw [hmul, mul_div_cancel₀ _ hQ]

lemma wMean_groupMean {s : Finset ι} {G : Finset γ} {grp : ι → γ}
    (hgrp : ∀ i ∈ s, grp i ∈ G) {q : ι → ℝ} (hq0 : ∀ i ∈ s, 0 ≤ q i) (f : ι → ℝ) :
    wMean G (groupWeight s q grp) (groupMean s q grp f) = wMean s q f := by
  unfold wMean
  simp_rw [groupWeight_mul_groupMean hq0 grp f]
  exact sum_groupFiber_eq hgrp (fun i => q i * f i)

lemma groupWeight_mul_withinGroupCov {s : Finset ι} {q : ι → ℝ}
    (hq0 : ∀ i ∈ s, 0 ≤ q i) (grp : ι → γ) (f h : ι → ℝ) (g : γ) :
    groupWeight s q grp g * withinGroupCov s q grp f h g =
      (∑ i ∈ groupFiber s grp g, q i * (f i * h i)) -
        groupWeight s q grp g * groupMean s q grp f g * groupMean s q grp h g := by
  by_cases hQ : groupWeight s q grp g = 0
  · rw [hQ, zero_mul, zero_mul, zero_mul, sub_zero]
    symm
    refine sum_eq_zero fun i hi => ?_
    rw [eq_zero_of_groupWeight_eq_zero hq0 grp hQ hi, zero_mul]
  · unfold withinGroupCov
    rw [wCov_eq_mean_mul_sub (condWeight_sum grp hQ), mul_sub]
    have h1 : groupWeight s q grp g *
        wMean (groupFiber s grp g) (condWeight s q grp g) (fun i => f i * h i) =
        ∑ i ∈ groupFiber s grp g, q i * (f i * h i) :=
      groupWeight_mul_groupMean hq0 grp (fun i => f i * h i) g
    rw [h1]
    unfold groupMean
    ring

/-- For normalized nonnegative weights and a grouping mapping `s` into `G`,
`Cov(w, z) = Cov_G(W, Z) + E_G[Cov_g(w, z)]`. -/
theorem law_of_total_covariance {s : Finset ι} {G : Finset γ} {grp : ι → γ}
    (hgrp : ∀ i ∈ s, grp i ∈ G) {q : ι → ℝ}
    (hq : ∑ i ∈ s, q i = 1) (hq0 : ∀ i ∈ s, 0 ≤ q i) (w z : ι → ℝ) :
    wCov s q w z =
      wCov G (groupWeight s q grp) (groupMean s q grp w) (groupMean s q grp z) +
        wMean G (groupWeight s q grp) (withinGroupCov s q grp w z) := by
  have hQ : ∑ g ∈ G, groupWeight s q grp g = 1 := by
    rw [groupWeight_sum hgrp, hq]
  rw [wCov_eq_mean_mul_sub hq, wCov_eq_mean_mul_sub hQ,
    wMean_groupMean hgrp hq0 w, wMean_groupMean hgrp hq0 z]
  have hwithin :
      wMean G (groupWeight s q grp) (withinGroupCov s q grp w z) =
        wMean s q (fun i => w i * z i) -
          wMean G (groupWeight s q grp) (fun g => groupMean s q grp w g * groupMean s q grp z g) := by
    unfold wMean
    simp_rw [groupWeight_mul_withinGroupCov hq0 grp w z]
    rw [sum_sub_distrib, sum_groupFiber_eq hgrp (fun i => q i * (w i * z i))]
    congr 1
    refine sum_congr rfl fun g _ => ?_
    ring
  rw [hwithin]
  ring

/-- For normalized nonnegative weights and a grouping mapping `s` into `G`,
`Var(z) = Var_G(Z) + E_G[Var_g(z)]`. -/
theorem law_of_total_variance {s : Finset ι} {G : Finset γ} {grp : ι → γ}
    (hgrp : ∀ i ∈ s, grp i ∈ G) {q : ι → ℝ}
    (hq : ∑ i ∈ s, q i = 1) (hq0 : ∀ i ∈ s, 0 ≤ q i) (z : ι → ℝ) :
    wVar s q z =
      wVar G (groupWeight s q grp) (groupMean s q grp z) +
        wMean G (groupWeight s q grp) (fun g => withinGroupCov s q grp z z g) :=
  law_of_total_covariance hgrp hq hq0 z z

lemma withinGroupWeightedChange_eq {s : Finset ι} {q : ι → ℝ}
    (grp : ι → γ) {g : γ} (hQ : groupWeight s q grp g ≠ 0) (w z z' : ι → ℝ) :
    withinGroupWeightedChange s q w z z' grp g =
      withinGroupCov s q grp w z g +
        transmissionTerm (groupFiber s grp g) (condWeight s q grp g) w z z' := by
  unfold withinGroupWeightedChange withinGroupCov groupMean
  exact price_equation_mul (condWeight_sum grp hQ) w z z'

lemma wMean_withinGroupWeightedChange {s : Finset ι} {G : Finset γ} {grp : ι → γ}
    (hgrp : ∀ i ∈ s, grp i ∈ G) {q : ι → ℝ} (hq0 : ∀ i ∈ s, 0 ≤ q i) (w z z' : ι → ℝ) :
    wMean G (groupWeight s q grp) (withinGroupWeightedChange s q w z z' grp) =
      wMean G (groupWeight s q grp) (withinGroupCov s q grp w z) +
        transmissionTerm s q w z z' := by
  have htr :
      transmissionTerm s q w z z' =
        ∑ g ∈ G, groupWeight s q grp g *
          transmissionTerm (groupFiber s grp g) (condWeight s q grp g) w z z' := by
    unfold transmissionTerm
    simp_rw [show ∀ g, groupWeight s q grp g *
        wMean (groupFiber s grp g) (condWeight s q grp g) (fun i => w i * (z' i - z i)) =
        ∑ i ∈ groupFiber s grp g, q i * (w i * (z' i - z i)) from
      fun g => groupWeight_mul_groupMean hq0 grp (fun i => w i * (z' i - z i)) g]
    exact (sum_groupFiber_eq hgrp (fun i => q i * (w i * (z' i - z i)))).symm
  rw [htr]
  unfold wMean
  rw [← sum_add_distrib]
  refine sum_congr rfl fun g _ => ?_
  by_cases hQ : groupWeight s q grp g = 0
  · simp [hQ]
  · rw [withinGroupWeightedChange_eq grp hQ w z z', mul_add]

/-- For normalized nonnegative weights, a grouping mapping `s` into `G` and nonzero
overall mean fitness, `w̄ · Δz̄ = Cov_G(W, Z) + E_G[E_g[w · z'] - W_g · Z_g]`.
Group mean fitness may vanish. -/
theorem multilevel_price_recursive {s : Finset ι} {G : Finset γ} {grp : ι → γ}
    (hgrp : ∀ i ∈ s, grp i ∈ G) {q : ι → ℝ}
    (hq : ∑ i ∈ s, q i = 1) (hq0 : ∀ i ∈ s, 0 ≤ q i)
    {w : ι → ℝ} (hw : wMean s q w ≠ 0) (z z' : ι → ℝ) :
    wMean s q w * traitChange s q w z z' =
      wCov G (groupWeight s q grp) (groupMean s q grp w) (groupMean s q grp z) +
        wMean G (groupWeight s q grp) (withinGroupWeightedChange s q w z z' grp) := by
  rw [price_equation hq hw z z', law_of_total_covariance hgrp hq hq0 w z,
    wMean_withinGroupWeightedChange hgrp hq0 w z z']
  ring

/-- For normalized nonnegative weights, a grouping mapping `s` into `G` and nonzero
overall mean fitness, `w̄ · Δz̄` is the sum of between-group covariance, expected
within-group covariance and transmission. -/
theorem multilevel_price_expanded {s : Finset ι} {G : Finset γ} {grp : ι → γ}
    (hgrp : ∀ i ∈ s, grp i ∈ G) {q : ι → ℝ}
    (hq : ∑ i ∈ s, q i = 1) (hq0 : ∀ i ∈ s, 0 ≤ q i)
    {w : ι → ℝ} (hw : wMean s q w ≠ 0) (z z' : ι → ℝ) :
    wMean s q w * traitChange s q w z z' =
      wCov G (groupWeight s q grp) (groupMean s q grp w) (groupMean s q grp z) +
        wMean G (groupWeight s q grp) (withinGroupCov s q grp w z) +
        transmissionTerm s q w z z' := by
  rw [multilevel_price_recursive hgrp hq hq0 hw z z',
    wMean_withinGroupWeightedChange hgrp hq0 w z z']
  ring

/-- With normalized nonnegative weights, a grouping into `G`, positive overall mean
fitness and faithful transmission, the trait rises iff between-group covariance
strictly exceeds the negative of expected within-group covariance. -/
theorem costly_trait_rises_iff {s : Finset ι} {G : Finset γ} {grp : ι → γ}
    (hgrp : ∀ i ∈ s, grp i ∈ G) {q : ι → ℝ}
    (hq : ∑ i ∈ s, q i = 1) (hq0 : ∀ i ∈ s, 0 ≤ q i)
    {w : ι → ℝ} (hw : 0 < wMean s q w) (z : ι → ℝ) :
    0 < traitChange s q w z z ↔
      -wMean G (groupWeight s q grp) (withinGroupCov s q grp w z) <
        wCov G (groupWeight s q grp) (groupMean s q grp w) (groupMean s q grp z) := by
  have h := multilevel_price_expanded hgrp hq hq0 hw.ne' z z
  rw [transmissionTerm_faithful, add_zero] at h
  constructor
  · intro hpos
    have hmul : 0 < wMean s q w * traitChange s q w z z := mul_pos hw hpos
    linarith
  · intro hdom
    have hmul : 0 < wMean s q w * traitChange s q w z z := by linarith
    nlinarith

/-- Assume normalized nonnegative weights, a grouping into `G`, positive overall mean
fitness and faithful transmission. If covariance with fitness is nonpositive in each
group, an overall rise requires strictly positive between-group covariance exceeding
the magnitude of expected within-group covariance. -/
theorem between_group_must_dominate_when_within_costly {s : Finset ι} {G : Finset γ}
    {grp : ι → γ} (hgrp : ∀ i ∈ s, grp i ∈ G) {q : ι → ℝ}
    (hq : ∑ i ∈ s, q i = 1) (hq0 : ∀ i ∈ s, 0 ≤ q i)
    {w : ι → ℝ} (hw : 0 < wMean s q w) (z : ι → ℝ)
    (hcost : ∀ g ∈ G, withinGroupCov s q grp w z g ≤ 0)
    (hrise : 0 < traitChange s q w z z) :
    0 < wCov G (groupWeight s q grp) (groupMean s q grp w) (groupMean s q grp z) ∧
      |wMean G (groupWeight s q grp) (withinGroupCov s q grp w z)| <
        wCov G (groupWeight s q grp) (groupMean s q grp w) (groupMean s q grp z) := by
  have hdom := (costly_trait_rises_iff hgrp hq hq0 hw z).mp hrise
  have hwithin_le : wMean G (groupWeight s q grp) (withinGroupCov s q grp w z) ≤ 0 :=
    wMean_nonpos (fun g _ => groupWeight_nonneg hq0 grp g) hcost
  rw [abs_of_nonpos hwithin_le]
  exact ⟨by linarith, hdom⟩

/-- Assume normalized nonnegative weights, a grouping into `G`, positive overall mean
fitness and faithful transmission. If positive-weight groups share a mean trait,
strictly negative expected within-group covariance forces strict decline.
Nonpositive covariance alone permits equality. -/
theorem within_costly_declines_without_between_variance {s : Finset ι} {G : Finset γ}
    {grp : ι → γ} (hgrp : ∀ i ∈ s, grp i ∈ G) {q : ι → ℝ}
    (hq : ∑ i ∈ s, q i = 1) (hq0 : ∀ i ∈ s, 0 ≤ q i)
    {w : ι → ℝ} (hw : 0 < wMean s q w) (z : ι → ℝ)
    (c : ℝ) (hno_var : ∀ g ∈ G, groupWeight s q grp g ≠ 0 → groupMean s q grp z g = c)
    (hcost : wMean G (groupWeight s q grp) (withinGroupCov s q grp w z) < 0) :
    traitChange s q w z z < 0 := by
  have hQ : ∑ g ∈ G, groupWeight s q grp g = 1 := by
    rw [groupWeight_sum hgrp, hq]
  have hbtw : wCov G (groupWeight s q grp) (groupMean s q grp w) (groupMean s q grp z) = 0 :=
    wCov_zero_of_eq_on_support hQ _ _ c hno_var
  have h := multilevel_price_expanded hgrp hq hq0 hw.ne' z z
  rw [hbtw, transmissionTerm_faithful, zero_add, add_zero] at h
  have hneg : wMean s q w * traitChange s q w z z < 0 := by linarith
  nlinarith

/-- With normalized nonnegative weights, a grouping into `G`, faithful transmission
and nonzero overall mean fitness, linear fitness `w i = w₀ - c · z i + b · Z_{grp i}`
gives `w̄ · Δz̄ = b · Var_G(Z) - c · Var(z)`. -/
theorem linear_public_goods_price {s : Finset ι} {G : Finset γ} {grp : ι → γ}
    (hgrp : ∀ i ∈ s, grp i ∈ G) {q : ι → ℝ}
    (hq : ∑ i ∈ s, q i = 1) (hq0 : ∀ i ∈ s, 0 ≤ q i)
    (w0 b c : ℝ) (z : ι → ℝ)
    (w : ι → ℝ) (hw_def : ∀ i ∈ s, w i = w0 - c * z i + b * groupMean s q grp z (grp i))
    (hw : wMean s q w ≠ 0) :
    wMean s q w * traitChange s q w z z =
      b * wVar G (groupWeight s q grp) (groupMean s q grp z) - c * wVar s q z := by
  have hQ : ∑ g ∈ G, groupWeight s q grp g = 1 := by
    rw [groupWeight_sum hgrp, hq]
  rw [multilevel_price_expanded hgrp hq hq0 hw z z, transmissionTerm_faithful, add_zero]
  have hW : ∀ g ∈ G, groupWeight s q grp g ≠ 0 →
      groupMean s q grp w g = w0 + (b - c) * groupMean s q grp z g := by
    intro g _ hQg
    unfold groupMean
    have hq_g : ∑ i ∈ groupFiber s grp g, condWeight s q grp g i = 1 := condWeight_sum grp hQg
    have hEq :
        wMean (groupFiber s grp g) (condWeight s q grp g) w =
        wMean (groupFiber s grp g) (condWeight s q grp g)
          (fun i => w0 - c * z i + b * groupMean s q grp z g) := by
      unfold wMean
      refine sum_congr rfl fun i hi => ?_
      have his : i ∈ s := (mem_filter.mp hi).1
      have hgi : grp i = g := (mem_filter.mp hi).2
      rw [hw_def i his, hgi]
    rw [hEq, wMean_add, wMean_sub, wMean_const hq_g, wMean_const_mul, wMean_const hq_g]
    unfold groupMean
    ring
  have hbtw :
      wCov G (groupWeight s q grp) (groupMean s q grp w) (groupMean s q grp z) =
        (b - c) * wVar G (groupWeight s q grp) (groupMean s q grp z) := by
    have h1 :
        wCov G (groupWeight s q grp) (groupMean s q grp w) (groupMean s q grp z) =
        wCov G (groupWeight s q grp) (fun g => w0 + (b - c) * groupMean s q grp z g)
          (groupMean s q grp z) := by
      have hm : wMean G (groupWeight s q grp) (groupMean s q grp w) =
          wMean G (groupWeight s q grp) (fun g => w0 + (b - c) * groupMean s q grp z g) := by
        unfold wMean
        refine sum_congr rfl fun g hg => ?_
        by_cases hQg : groupWeight s q grp g = 0
        · simp [hQg]
        · rw [hW g hg hQg]
      unfold wCov
      rw [hm]
      refine sum_congr rfl fun g hg => ?_
      by_cases hQg : groupWeight s q grp g = 0
      · simp [hQg]
      · rw [hW g hg hQg]
    rw [h1, wCov_add_left hQ, wCov_const_left hQ, zero_add, wCov_const_mul_left hQ]
    rfl
  have hwithin :
      wMean G (groupWeight s q grp) (withinGroupCov s q grp w z) =
        -c * wMean G (groupWeight s q grp) (fun g => withinGroupCov s q grp z z g) := by
    rw [← wMean_const_mul]
    unfold wMean
    refine sum_congr rfl fun g _ => ?_
    by_cases hQg : groupWeight s q grp g = 0
    · simp [hQg]
    · have hq_g : ∑ i ∈ groupFiber s grp g, condWeight s q grp g i = 1 := condWeight_sum grp hQg
      have hw_g :
          withinGroupCov s q grp w z g =
          wCov (groupFiber s grp g) (condWeight s q grp g)
            (fun i => (w0 + b * groupMean s q grp z g) - c * z i) z := by
        have hm : wMean (groupFiber s grp g) (condWeight s q grp g) w =
            wMean (groupFiber s grp g) (condWeight s q grp g)
              (fun i => (w0 + b * groupMean s q grp z g) - c * z i) := by
          unfold wMean
          refine sum_congr rfl fun i hi => ?_
          have his : i ∈ s := (mem_filter.mp hi).1
          have hgi : grp i = g := (mem_filter.mp hi).2
          rw [hw_def i his, hgi]; ring
        unfold withinGroupCov wCov
        rw [hm]
        refine sum_congr rfl fun i hi => ?_
        have his : i ∈ s := (mem_filter.mp hi).1
        have hgi : grp i = g := (mem_filter.mp hi).2
        rw [hw_def i his, hgi]; ring
      rw [hw_g, wCov_sub_left hq_g, wCov_const_left hq_g, zero_sub,
        wCov_const_mul_left hq_g]
      unfold withinGroupCov
      ring
  rw [hbtw, hwithin]
  have hvar := law_of_total_variance hgrp hq hq0 z
  rw [hvar]
  ring

/-- For linear public-goods fitness with faithful transmission, normalized nonnegative
weights and a grouping into `G`, assume positive overall mean fitness and strictly
positive trait variance. Then `Δz̄ > 0 ↔ c < r · b` with `r = Var_G(Z) / Var(z)`. -/
theorem hamilton_rule_from_price {s : Finset ι} {G : Finset γ} {grp : ι → γ}
    (hgrp : ∀ i ∈ s, grp i ∈ G) {q : ι → ℝ}
    (hq : ∑ i ∈ s, q i = 1) (hq0 : ∀ i ∈ s, 0 ≤ q i)
    (w0 b c : ℝ) (z : ι → ℝ)
    (w : ι → ℝ) (hw_def : ∀ i ∈ s, w i = w0 - c * z i + b * groupMean s q grp z (grp i))
    (hw : 0 < wMean s q w) (hvar : 0 < wVar s q z) :
    0 < traitChange s q w z z ↔
      c < b * (wVar G (groupWeight s q grp) (groupMean s q grp z) / wVar s q z) := by
  have h := linear_public_goods_price hgrp hq hq0 w0 b c z w hw_def hw.ne'
  have hdiv :
      b * wVar G (groupWeight s q grp) (groupMean s q grp z) - c * wVar s q z =
        wVar s q z * ((wVar G (groupWeight s q grp) (groupMean s q grp z) / wVar s q z) * b - c) := by
    field_simp [hvar.ne']
  rw [hdiv] at h
  rw [mul_comm b]
  exact hamilton_sign hw hvar h

end TwoLevel

section SimpsonWitness

/-- Explicit four-individual, two-group witness of Simpson's reversal in multilevel
selection: four individuals in two groups of size 2 carry trait levels
`z = (0, 1, 2, 3)` with linear public-goods fitness `w_i = 2 - z_i + 3 · Z_g`.
Within each group `Cov_g(w, z) < 0` (higher `z` pays personal cost `1`), yet
between-group fitness covariance dominates and mean trait rises overall (`Δz̄ > 0`). -/
theorem simpson_reversal_witness :
    let s : Finset (Fin 4) := Finset.univ
    let G : Finset (Fin 2) := Finset.univ
    let grp : Fin 4 → Fin 2 := fun i => if i.val < 2 then 0 else 1
    let q : Fin 4 → ℝ := unifWeight s
    let z : Fin 4 → ℝ := fun i => (i.val : ℝ)
    let w : Fin 4 → ℝ := fun i => 2 - z i + 3 * groupMean s q grp z (grp i)
    (∀ g ∈ G, withinGroupCov s q grp w z g < 0) ∧
      0 < wMean s q w ∧
      0 < traitChange s q w z z := by
  intro s G grp q z w
  have hs : s.Nonempty := ⟨0, mem_univ 0⟩
  have hq : ∑ i ∈ s, q i = 1 := unifWeight_sum hs
  have hq0 : ∀ i ∈ s, 0 ≤ q i := fun i _ => unifWeight_nonneg s i
  have hgrp : ∀ i ∈ s, grp i ∈ G := fun i _ => mem_univ _
  have hfib0 : groupFiber s grp 0 = {0, 1} := by decide
  have hfib1 : groupFiber s grp 1 = {2, 3} := by decide
  have hQ0 : groupWeight s q grp 0 = 1 / 2 := by
    unfold groupWeight
    rw [hfib0]
    norm_num [q, unifWeight, s]
  have hQ1 : groupWeight s q grp 1 = 1 / 2 := by
    unfold groupWeight
    rw [hfib1]
    norm_num [q, unifWeight, s]
  have hZ0 : groupMean s q grp z 0 = 1 / 2 := by
    unfold groupMean wMean condWeight
    rw [hfib0, hQ0]
    norm_num [q, unifWeight, s, z]
  have hZ1 : groupMean s q grp z 1 = 5 / 2 := by
    unfold groupMean wMean condWeight
    rw [hfib1, hQ1]
    norm_num [q, unifWeight, s, z]
  have hw0 : w 0 = 7 / 2 := by
    have hg0 : grp 0 = 0 := by decide
    simp only [w, hg0, hZ0]
    norm_num [z]
  have hw1 : w 1 = 5 / 2 := by
    have hg1 : grp 1 = 0 := by decide
    simp only [w, hg1, hZ0]
    norm_num [z]
  have hw2 : w 2 = 15 / 2 := by
    have hg2 : grp 2 = 1 := by decide
    simp only [w, hg2, hZ1]
    norm_num [z]
  have hw3 : w 3 = 13 / 2 := by
    have hg3 : grp 3 = 1 := by decide
    simp only [w, hg3, hZ1]
    norm_num [z]
  have hW0 : groupMean s q grp w 0 = 3 := by
    unfold groupMean wMean condWeight
    rw [hfib0, hQ0]
    norm_num [q, unifWeight, s, hw0, hw1]
  have hW1 : groupMean s q grp w 1 = 7 := by
    unfold groupMean wMean condWeight
    rw [hfib1, hQ1]
    norm_num [q, unifWeight, s, hw2, hw3]
  have hw_pos : 0 < wMean s q w := by
    rw [← wMean_groupMean hgrp hq0 w]
    unfold wMean
    rw [Fin.sum_univ_two, hQ0, hQ1, hW0, hW1]
    norm_num
  have hcov0 : withinGroupCov s q grp w z 0 < 0 := by
    unfold withinGroupCov wCov wMean condWeight
    rw [hfib0, hQ0]
    norm_num [q, unifWeight, s, z, hw0, hw1]
  have hcov1 : withinGroupCov s q grp w z 1 < 0 := by
    unfold withinGroupCov wCov wMean condWeight
    rw [hfib1, hQ1]
    norm_num [q, unifWeight, s, z, hw2, hw3]
  have hlin := linear_public_goods_price hgrp hq hq0 2 3 1 z w
    (fun i _ => by simp [w]) hw_pos.ne'
  have hVarG : wVar G (groupWeight s q grp) (groupMean s q grp z) = 1 := by
    unfold wVar wCov wMean
    rw [Fin.sum_univ_two, Fin.sum_univ_two, hQ0, hQ1, hZ0, hZ1]
    norm_num
  have hVarS : wVar s q z = 5 / 4 := by
    unfold wVar wCov wMean
    rw [Fin.sum_univ_four, Fin.sum_univ_four]
    norm_num [q, unifWeight, s, z]
  have hrise : 0 < traitChange s q w z z := by
    rw [hVarG, hVarS] at hlin
    nlinarith
  refine ⟨?_, hw_pos, hrise⟩
  intro g _
  fin_cases g
  · exact hcov0
  · exact hcov1

end SimpsonWitness

section IteratedKLevels

variable {α : Type*} [DecidableEq α]

/-- A `k`-level hierarchy of finite groupings on index type `α`.
Level `0` consists of individuals (`units 0`); each step `l < k` maps level-`l` units
into level-`(l + 1)` groups via `parent l`. -/
structure LevelHierarchy (α : Type*) [DecidableEq α] (k : ℕ) where
  units : ℕ → Finset α
  parent : ℕ → α → α
  maps_into : ∀ l < k, ∀ x ∈ units l, parent l x ∈ units (l + 1)

/-- Induced population weight at level `l` of a `LevelHierarchy`. -/
def LevelHierarchy.weightAt {k : ℕ} (H : LevelHierarchy α k) (q : α → ℝ) : ℕ → α → ℝ
  | 0 => q
  | l + 1 => groupWeight (H.units l) (H.weightAt q l) (H.parent l)

/-- Induced mean of an individual function `f` at level `l` of a `LevelHierarchy`. -/
def LevelHierarchy.meanAt {k : ℕ} (H : LevelHierarchy α k) (q f : α → ℝ) : ℕ → α → ℝ
  | 0 => f
  | l + 1 => groupMean (H.units l) (H.weightAt q l) (H.parent l) (H.meanAt q f l)

/-- Expected covariance among level-`l` units within level-`(l + 1)` groups. -/
def LevelHierarchy.levelCov {k : ℕ} (H : LevelHierarchy α k) (q w z : α → ℝ) (l : ℕ) : ℝ :=
  wMean (H.units (l + 1)) (H.weightAt q (l + 1))
    (withinGroupCov (H.units l) (H.weightAt q l) (H.parent l)
      (H.meanAt q w l) (H.meanAt q z l))

lemma LevelHierarchy.weightAt_nonneg {k : ℕ} (H : LevelHierarchy α k) {q : α → ℝ}
    (hq0 : ∀ x ∈ H.units 0, 0 ≤ q x) :
    ∀ l ≤ k, ∀ x ∈ H.units l, 0 ≤ H.weightAt q l x := by
  intro l
  induction l with
  | zero =>
    intro _ x hx
    exact hq0 x hx
  | succ l ih =>
    intro hl x _
    exact groupWeight_nonneg (ih (Nat.le_of_succ_le hl)) (H.parent l) x

lemma LevelHierarchy.weightAt_sum {k : ℕ} (H : LevelHierarchy α k) {q : α → ℝ}
    (hq : ∑ x ∈ H.units 0, q x = 1) :
    ∀ l ≤ k, ∑ x ∈ H.units l, H.weightAt q l x = 1 := by
  intro l
  induction l with
  | zero =>
    intro _
    exact hq
  | succ l ih =>
    intro hl
    change ∑ x ∈ H.units (l + 1), groupWeight (H.units l) (H.weightAt q l) (H.parent l) x = 1
    rw [groupWeight_sum (H.maps_into l hl), ih (Nat.le_of_succ_le hl)]

lemma LevelHierarchy.wMean_meanAt {k : ℕ} (H : LevelHierarchy α k) {q : α → ℝ}
    (hq0 : ∀ x ∈ H.units 0, 0 ≤ q x) (f : α → ℝ) :
    ∀ l ≤ k, wMean (H.units l) (H.weightAt q l) (H.meanAt q f l) = wMean (H.units 0) q f := by
  intro l
  induction l with
  | zero =>
    intro _
    rfl
  | succ l ih =>
    intro hl
    change wMean (H.units (l + 1))
      (groupWeight (H.units l) (H.weightAt q l) (H.parent l))
      (groupMean (H.units l) (H.weightAt q l) (H.parent l) (H.meanAt q f l)) =
      wMean (H.units 0) q f
    rw [wMean_groupMean (H.maps_into l hl)
      (H.weightAt_nonneg hq0 l (Nat.le_of_succ_le hl)), ih (Nat.le_of_succ_le hl)]

/-- Exact `k`-level law of total covariance by telescoping `k` nested groupings:
individual-level `Cov(w, z)` equals top-level (level `k`) between-group covariance plus
the sum of expected within-parent-group covariances across levels `0, …, k - 1`. -/
theorem iterated_total_covariance {k : ℕ} (H : LevelHierarchy α k) {q : α → ℝ}
    (hq : ∑ x ∈ H.units 0, q x = 1) (hq0 : ∀ x ∈ H.units 0, 0 ≤ q x) (w z : α → ℝ) :
    ∀ m ≤ k,
      wCov (H.units 0) q w z =
        wCov (H.units m) (H.weightAt q m) (H.meanAt q w m) (H.meanAt q z m) +
          ∑ l ∈ Finset.range m, H.levelCov q w z l := by
  intro m
  induction m with
  | zero =>
    intro _
    simp [LevelHierarchy.weightAt, LevelHierarchy.meanAt]
  | succ m ih =>
    intro hm
    have hprev := ih (Nat.le_of_succ_le hm)
    have hstep := law_of_total_covariance (H.maps_into m hm)
      (H.weightAt_sum hq m (Nat.le_of_succ_le hm))
      (H.weightAt_nonneg hq0 m (Nat.le_of_succ_le hm))
      (H.meanAt q w m) (H.meanAt q z m)
    rw [Finset.sum_range_succ]
    change wCov (H.units 0) q w z =
      wCov (H.units (m + 1))
        (groupWeight (H.units m) (H.weightAt q m) (H.parent m))
        (groupMean (H.units m) (H.weightAt q m) (H.parent m) (H.meanAt q w m))
        (groupMean (H.units m) (H.weightAt q m) (H.parent m) (H.meanAt q z m)) +
      ((∑ l ∈ Finset.range m, H.levelCov q w z l) + H.levelCov q w z m)
    unfold LevelHierarchy.levelCov at *
    change wCov (H.units 0) q w z =
      wCov (H.units (m + 1))
        (groupWeight (H.units m) (H.weightAt q m) (H.parent m))
        (groupMean (H.units m) (H.weightAt q m) (H.parent m) (H.meanAt q w m))
        (groupMean (H.units m) (H.weightAt q m) (H.parent m) (H.meanAt q z m)) +
      ((∑ l ∈ Finset.range m,
          wMean (H.units (l + 1)) (H.weightAt q (l + 1))
            (withinGroupCov (H.units l) (H.weightAt q l) (H.parent l)
              (H.meanAt q w l) (H.meanAt q z l))) +
        wMean (H.units (m + 1))
          (groupWeight (H.units m) (H.weightAt q m) (H.parent m))
          (withinGroupCov (H.units m) (H.weightAt q m) (H.parent m)
            (H.meanAt q w m) (H.meanAt q z m)))
    linarith

/-- For a valid hierarchy with normalized nonnegative individual weights and nonzero
overall mean fitness, the iterated identity is
`w̄ · Δz̄ = Cov_{level k}(W_k, Z_k) + ∑_{l=0}^{k-1} levelCov(l) + E[w · (z' - z)]`. -/
theorem iterated_price_equation {k : ℕ} (H : LevelHierarchy α k) {q : α → ℝ}
    (hq : ∑ x ∈ H.units 0, q x = 1) (hq0 : ∀ x ∈ H.units 0, 0 ≤ q x)
    {w : α → ℝ} (hw : wMean (H.units 0) q w ≠ 0) (z z' : α → ℝ) :
    wMean (H.units 0) q w * traitChange (H.units 0) q w z z' =
      wCov (H.units k) (H.weightAt q k) (H.meanAt q w k) (H.meanAt q z k) +
        (∑ l ∈ Finset.range k, H.levelCov q w z l) +
        transmissionTerm (H.units 0) q w z z' := by
  rw [price_equation hq hw z z', iterated_total_covariance H hq hq0 w z k le_rfl]

/-- For a valid hierarchy with normalized nonnegative individual weights and nonzero
overall mean fitness, a singleton top level has zero covariance. This leaves `k`
within-parent selection terms plus transmission in the trait-change identity. -/
theorem iterated_price_equation_singleton_top {k : ℕ} (H : LevelHierarchy α k) {q : α → ℝ}
    (hq : ∑ x ∈ H.units 0, q x = 1) (hq0 : ∀ x ∈ H.units 0, 0 ≤ q x)
    {w : α → ℝ} (hw : wMean (H.units 0) q w ≠ 0) (z z' : α → ℝ)
    {top : α} (htop : H.units k = {top}) :
    wMean (H.units 0) q w * traitChange (H.units 0) q w z z' =
      (∑ l ∈ Finset.range k, H.levelCov q w z l) +
        transmissionTerm (H.units 0) q w z z' := by
  rw [iterated_price_equation H hq hq0 hw z z']
  have hsumk : ∑ x ∈ H.units k, H.weightAt q k x = 1 := H.weightAt_sum hq k le_rfl
  rw [htop] at hsumk ⊢
  simp only [sum_singleton] at hsumk
  rw [wCov_singleton hsumk, zero_add]

end IteratedKLevels

end

end Unification.Anthro.Price

#print axioms Unification.Anthro.Price.wMean_unifWeight
#print axioms Unification.Anthro.Price.wVar_eq_wMean_sq
#print axioms Unification.Anthro.Price.wVar_unifWeight
#print axioms Unification.Anthro.Price.wMean_sq_sub_eq_wVar_add
#print axioms Unification.Anthro.Price.wVar_le_wMean_sq_sub
#print axioms Unification.Anthro.Price.wVar_le_of_bounds
#print axioms Unification.Anthro.Price.wVar_sub_const
#print axioms Unification.Anthro.Price.wVar_add_const
#print axioms Unification.Anthro.Price.wCov_double_sum
#print axioms Unification.Anthro.Price.wCov_comp_monotoneOn_nonneg
#print axioms Unification.Anthro.Price.wCov_comp_monotone_nonneg
#print axioms Unification.Anthro.Price.hamilton_sign
#print axioms Unification.Anthro.Price.price_equation_mul
#print axioms Unification.Anthro.Price.price_equation
#print axioms Unification.Anthro.Price.price_equation_div
#print axioms Unification.Anthro.Price.price_equation_uniform
#print axioms Unification.Anthro.Price.law_of_total_covariance
#print axioms Unification.Anthro.Price.law_of_total_variance
#print axioms Unification.Anthro.Price.multilevel_price_recursive
#print axioms Unification.Anthro.Price.multilevel_price_expanded
#print axioms Unification.Anthro.Price.costly_trait_rises_iff
#print axioms Unification.Anthro.Price.between_group_must_dominate_when_within_costly
#print axioms Unification.Anthro.Price.within_costly_declines_without_between_variance
#print axioms Unification.Anthro.Price.transmission_error_overwhelms_selection
#print axioms Unification.Anthro.Price.high_fidelity_preserves_selection
#print axioms Unification.Anthro.Price.linear_public_goods_price
#print axioms Unification.Anthro.Price.hamilton_rule_from_price
#print axioms Unification.Anthro.Price.simpson_reversal_witness
#print axioms Unification.Anthro.Price.iterated_total_covariance
#print axioms Unification.Anthro.Price.iterated_price_equation
#print axioms Unification.Anthro.Price.iterated_price_equation_singleton_top
