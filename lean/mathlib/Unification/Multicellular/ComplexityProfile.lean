/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Whole.CutsVsWhole
import Whole.SeparatingTest
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multiscale Complexity Profiles and Coarse-Graining

General mathematical theory of multiscale complexity profiles via non-overlapping coarse-graining,
empirical dispersion, and multiscale Sample Entropy, connected explicitly to the algebraic
cuts-versus-whole obstruction in `Whole.CutsVsWhole` and `Whole.SeparatingTest`.

## Verified Literature Grounding

* M. Costa, A. L. Goldberger, and C.-K. Peng (2002), *"Multiscale Entropy Analysis of Complex
  Physiologic Time Series,"* *Physical Review Letters* **89**(6), 068102,
  doi `10.1103/PhysRevLett.89.068102`.
* L. A. Lipsitz and A. L. Goldberger (1992), *"Loss of 'complexity' and aging: potential
  applications of fractals and chaos theory to senescence,"* *JAMA* **267**(13), 1806–1809,
  doi `10.1001/jama.1992.03480130122036`.
* A. A. Cohen, L. Ferrucci, T. Fülöp, D. Gravel, N. Hao, A. Kriete, M. E. Levine,
  L. A. Lipsitz, M. G. M. Olde Rikkert, A. D. Rutenberg, N. Stroustrup, and R. Varadhan
  (2022), *"A complex systems approach to aging biology,"* *Nature Aging* **2**(7), 580–591,
  doi `10.1038/s43587-022-00252-6`.

## Main Results

1. **General readout and opaque-whole primitives (`OpaqueWhole`, `readoutErrorFloor`):**
   * `low_dim_readout_merges_states`, `low_dim_readout_cannot_determine_whole`, and
     `finite_readout_family_cannot_determine_whole`: finite low-dimensional readouts cannot
     determine an unreduced whole (`OpaqueWhole`).
   * `coordinate_cut_blind_to_dropped_axis` and `readout_error_antitone_in_d`: dropping a
     coupled axis leaves arbitrary variation invisible to a single-coordinate cut, while adding
     independent readout channels weakly lowers the uncensored MSE error floor.
2. **Coarse-graining operator laws (`coarseGrain`, `coarseGrainQ`):**
   * `coarseGrain_one`: scale `1` is the identity operator.
   * `coarseGrain_comp`: semigroup tower law `coarseGrain τ₂ (coarseGrain τ₁ x) = coarseGrain (τ₁ * τ₂) x`.
   * `coarseGrain_const`: constant processes are fixed points at every positive scale.
3. **Periodic / metronomic processes have low complexity at all scales:**
   * `periodic_coarseGrain_periodic`, `periodic_coarseGrain_const_of_dvd`,
     `periodic_distinct_patterns_le_period`, `periodic_sampleEntropy_zero_all_scales`,
     `metronomic_const_profile_zero`.
4. **Single-axis bounded-deviation processes collapse at coarse scales:**
   * `bounded_cumulative_deviation_coarseGrain_bound`: uniform `O(1 / τ)` contraction.
   * `single_axis_bounded_deviation_collapses_at_coarse_scales`: once `τ > 4 * B / r`,
     `sampleEntropy` vanishes identically and coarse dispersion falls below `(4 * B / τ) ^ 2`.
   * `uncorrelated_coarse_variance_decays`: uncorrelated per-step variation decays strictly as
     `σSq / τ → 0`.
5. **Cuts versus whole across scales (`Whole.CutsVsWhole` connection):**
   * `single_scale_cannot_determine_multiscale_profile`: no single-scale readout determines the
     multiscale profile across `S ≥ 2` scales.
   * `same_fine_distribution_different_coarse_profile` and
     `rich_vs_single_axis_multiscale_separation`: identical fine-scale statistics hide strict
     coarse-scale divergence between a collapsing periodic stream and a rich multi-scale stream.
   * `multiscale_cuts_vs_whole_parallel`: couples single-scale underdetermination directly to
     `Whole.matrix_mul_flattening_ranks`, `Whole.diag_law_flattening_ranks`,
     `Whole.cuts_do_not_fix_whole`, and `Whole.witness_not_limit_of_simultaneous_diagonal`.

## Epistemic Status

All theorems below are machine-checked consequences of their stated definitions. Identifying
biological physiological signals, healthy natural variation, or clinical time series with
`coarseGrain` and `multiscaleEntropyProfile` is an empirical hypothesis (`ClaimStatus.conjecture`).
-/

namespace Unification.Multicellular

open Finset BigOperators

/-! ## Section 1: Epistemic Status, Opaque Wholes, and Readout Error Floor -/

/-- Epistemic status separating proved mathematical consequences from empirical identifications
(`conjecture`). -/
inductive ClaimStatus : Type
  | proved
  | conjecture
  deriving DecidableEq, Repr

/-- An unreduced high-dimensional whole over state space `Ω`, represented solely by an injective
evaluation map into `Val` without closing it into a low-dimensional formula. -/
structure OpaqueWhole (Ω Val : Type*) where
  eval : Ω → Val
  separates : Function.Injective eval

/-- Any finite readout `R : Ω → Fin k` with `k < |Ω|` merges at least two distinct states. -/
theorem low_dim_readout_merges_states {Ω : Type*} [Fintype Ω] {k : ℕ}
    (R : Ω → Fin k) (hdim : k < Fintype.card Ω) :
    ∃ x y : Ω, x ≠ y ∧ R x = R y := by
  have hlt : Fintype.card (Fin k) < Fintype.card Ω := by
    simpa [Fintype.card_fin] using hdim
  exact Fintype.exists_ne_map_eq_of_card_lt R hlt

/-- No finite readout `R : Ω → Fin k` with `k < |Ω|` determines an `OpaqueWhole`. -/
theorem low_dim_readout_cannot_determine_whole {Ω Val : Type*} [Fintype Ω] {k : ℕ}
    (R : Ω → Fin k) (W : OpaqueWhole Ω Val) (hdim : k < Fintype.card Ω) :
    ¬ ∃ f : Fin k → Val, ∀ ω : Ω, f (R ω) = W.eval ω := by
  rintro ⟨f, hf⟩
  obtain ⟨x, y, hxy, hR⟩ := low_dim_readout_merges_states R hdim
  have hwx : W.eval x = W.eval y := by
    rw [← hf x, ← hf y, hR]
  exact hxy (W.separates hwx)

/-- Joint profile of a finite family of `m` finite-precision readouts into `Fin k`. -/
def readoutFamilyProfile {Ω : Type*} {m k : ℕ} (π : Fin m → Ω → Fin k) (ω : Ω) :
    Fin m → Fin k :=
  fun i => π i ω

/-- No finite family of `m` readouts into `Fin k` with `k ^ m < |Ω|` determines an `OpaqueWhole`. -/
theorem finite_readout_family_cannot_determine_whole {Ω Val : Type*} [Fintype Ω] {m k : ℕ}
    (π : Fin m → Ω → Fin k) (W : OpaqueWhole Ω Val) (hdim : k ^ m < Fintype.card Ω) :
    ¬ ∃ f : (Fin m → Fin k) → Val, ∀ ω : Ω, f (readoutFamilyProfile π ω) = W.eval ω := by
  rintro ⟨f, hf⟩
  have hlt : Fintype.card (Fin m → Fin k) < Fintype.card Ω := by
    simpa [Fintype.card_fun, Fintype.card_fin] using hdim
  obtain ⟨x, y, hxy, hprof⟩ := Fintype.exists_ne_map_eq_of_card_lt (readoutFamilyProfile π) hlt
  have hwx : W.eval x = W.eval y := by
    rw [← hf x, ← hf y, hprof]
  exact hxy (W.separates hwx)

/-- Continuous cuts versus whole: reading only coordinate `x` is blind to arbitrary variation
along a dropped coupled axis `y` whenever `w₂ ≠ 0`. -/
theorem coordinate_cut_blind_to_dropped_axis {w₁ w₂ x₀ v : ℝ} (hw₂ : w₂ ≠ 0) :
    ∃ y : ℝ, (Prod.fst (x₀, y) = x₀) ∧ w₁ * x₀ + w₂ * y = v := by
  refine ⟨(v - w₁ * x₀) / w₂, rfl, ?_⟩
  rw [mul_div_cancel₀ _ hw₂]
  ring

noncomputable section ReadoutErrorFloor

/-- Variance explained by a correlated channel of correlation `ρ`: `ρ² * σy²`. -/
def betweenVariance (σy ρ : ℝ) : ℝ :=
  ρ ^ 2 * σy ^ 2

/-- Residual outcome spread squared: `(1 - ρ²) * σy²`. -/
def withinSpreadSq (σy ρ : ℝ) : ℝ :=
  (1 - ρ ^ 2) * σy ^ 2

/-- Best achievable MSE using at most `d` channels when the correlated channel is retained. -/
def mseWithGroup (D d : ℕ) (σy ρ : ℝ) : ℝ :=
  withinSpreadSq σy ρ * (((D - min (d - 1) D : ℕ) : ℝ) / (D : ℝ))

/-- Best achievable MSE using at most `d` channels when the correlated channel is excluded. -/
def mseNoGroup (D d : ℕ) (σy ρ : ℝ) : ℝ :=
  betweenVariance σy ρ + withinSpreadSq σy ρ * (((D - min d D : ℕ) : ℝ) / (D : ℝ))

/-- Sharp MSE lower bound of an uncensored `d`-channel reader. -/
def readoutErrorFloor (D d : ℕ) (σy ρ : ℝ) : ℝ :=
  if d = 0 then σy ^ 2 else min (mseWithGroup D d σy ρ) (mseNoGroup D d σy ρ)

/-- Increasing the number of independent readout channels `d` weakly lowers the uncensored MSE
error floor. -/
theorem readout_error_antitone_in_d {D d₁ d₂ : ℕ} (hD : 0 < D) {σy ρ : ℝ}
    (hρ : ρ ^ 2 ≤ 1) (hd : d₁ ≤ d₂) :
    readoutErrorFloor D d₂ σy ρ ≤ readoutErrorFloor D d₁ σy ρ := by
  have hws : 0 ≤ withinSpreadSq σy ρ := mul_nonneg (sub_nonneg.mpr hρ) (sq_nonneg σy)
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hwg_mono : mseWithGroup D d₂ σy ρ ≤ mseWithGroup D d₁ σy ρ := by
    unfold mseWithGroup
    have hmin : min (d₁ - 1) D ≤ min (d₂ - 1) D := min_le_min_right D (Nat.sub_le_sub_right hd 1)
    have hsub : D - min (d₂ - 1) D ≤ D - min (d₁ - 1) D := Nat.sub_le_sub_left hmin D
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hsub) hDpos.le) hws
  have hng_mono : mseNoGroup D d₂ σy ρ ≤ mseNoGroup D d₁ σy ρ := by
    unfold mseNoGroup
    have hmin : min d₁ D ≤ min d₂ D := min_le_min_right D hd
    have hsub : D - min d₂ D ≤ D - min d₁ D := Nat.sub_le_sub_left hmin D
    have hmul :
        withinSpreadSq σy ρ * (((D - min d₂ D : ℕ) : ℝ) / (D : ℝ)) ≤
          withinSpreadSq σy ρ * (((D - min d₁ D : ℕ) : ℝ) / (D : ℝ)) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr hsub) hDpos.le) hws
    linarith
  by_cases h1 : d₁ = 0
  · subst h1
    by_cases h2 : d₂ = 0
    · subst h2; exact le_rfl
    · rw [readoutErrorFloor, ite_eq_right h2, readoutErrorFloor, ite_eq_left rfl]
      apply le_trans (min_le_left _ _)
      unfold mseWithGroup
      have hdiv : (((D - min (d₂ - 1) D : ℕ) : ℝ) / (D : ℝ)) ≤ 1 := by
        rw [div_le_one hDpos]
        exact Nat.cast_le.mpr (Nat.sub_le D _)
      have hbv : 0 ≤ betweenVariance σy ρ := mul_nonneg (sq_nonneg ρ) (sq_nonneg σy)
      have hle : withinSpreadSq σy ρ * (((D - min (d₂ - 1) D : ℕ) : ℝ) / (D : ℝ)) ≤
          withinSpreadSq σy ρ := by
        simpa using mul_le_mul_of_nonneg_left hdiv hws
      have hsplit : betweenVariance σy ρ + withinSpreadSq σy ρ = σy ^ 2 := by
        unfold betweenVariance withinSpreadSq; ring
      linarith
  · have h2 : d₂ ≠ 0 := by omega
    rw [readoutErrorFloor, ite_eq_right h2, readoutErrorFloor, ite_eq_right h1]
    exact min_le_min hwg_mono hng_mono

end ReadoutErrorFloor

namespace ComplexityProfile

/-! ## Section 2: Computable Exact Rational Evaluators -/

section ComputableQ

private def takeBlockQAux (scale : ℕ) (hpos : 0 < scale) (xs : List ℚ) : List (List ℚ) :=
  if _hlt : xs.length < scale then []
  else
    let blk := xs.take scale
    let tail := xs.drop scale
    blk :: takeBlockQAux scale hpos tail
termination_by xs.length
decreasing_by
  simp only [List.length_drop]
  omega

/-- Extract non-overlapping contiguous blocks of length `scale` from a rational list,
discarding any trailing incomplete block. -/
def takeBlockQ (scale : ℕ) (xs : List ℚ) : List (List ℚ) :=
  if h : scale = 0 then []
  else takeBlockQAux scale (Nat.pos_of_ne_zero h) xs

/-- Costa, Goldberger & Peng (2002) Eq. (1) non-overlapping coarse-graining operator on
finite rational sequences: averages consecutive non-overlapping blocks of length `scale`. -/
def coarseGrainQ (scale : ℕ) (xs : List ℚ) : List ℚ :=
  if scale = 0 then []
  else
    (takeBlockQ scale xs).map fun blk =>
      (blk.foldl (· + ·) 0) / (scale : ℚ)

/-- Exact rational arithmetic mean of a non-empty list (`0` if empty). -/
def meanQ (xs : List ℚ) : ℚ :=
  if xs.isEmpty then 0
  else (xs.foldl (· + ·) 0) / (xs.length : ℚ)

/-- Exact rational empirical variance (dispersion) of a list (`0` if empty). -/
def dispersionQ (xs : List ℚ) : ℚ :=
  if xs.isEmpty then 0
  else
    let μ := meanQ xs
    (xs.foldl (fun acc x => acc + (x - μ) ^ 2) 0) / (xs.length : ℚ)

/-- Chebyshev (`L∞`) distance check between two length-`m` templates starting at indices `i`
and `j` inside a rational array `ys`. -/
def templatesMatchArrQ (ys : Array ℚ) (m : ℕ) (r : ℚ) (i j : ℕ) : Bool :=
  (List.range m).all fun k =>
    match ys[i + k]?, ys[j + k]? with
    | some a, some b => decide (|a - b| ≤ r)
    | _, _ => false

/-- Exact template match counts `(B_m, A_{m+1})` over the shared index window
`0 ≤ i < j < ys.length - m`, guaranteeing `A_{m+1} ≤ B_m`. -/
def sampEnCountsQ (m : ℕ) (r : ℚ) (ys : List ℚ) : ℕ × ℕ :=
  let arr := ys.toArray
  let limit := ys.length - m
  (List.range limit).foldl (fun (acc : ℕ × ℕ) i =>
    (List.range limit).foldl (fun (inner : ℕ × ℕ) j =>
      if i < j then
        if templatesMatchArrQ arr m r i j then
          let b' := inner.1 + 1
          let a' :=
            if templatesMatchArrQ arr (m + 1) r i j then inner.2 + 1 else inner.2
          (b', a')
        else inner
      else inner) acc) (0, 0)

/-- Exact rational template match ratio `B_m / A_{m+1}` (returns `1` when `A_{m+1} = 0`,
matching the convention `SampEn = 0` when undefined). -/
def sampEnRatioQ (m : ℕ) (r : ℚ) (ys : List ℚ) : ℚ :=
  let (b, a) := sampEnCountsQ m r ys
  if a = 0 then 1 else (b : ℚ) / (a : ℚ)

/-- Canonical alternating single-axis stream of length 8 (4 ones, 4 zeros). -/
def alternatingStreamQ : List ℚ := [1, 0, 1, 0, 1, 0, 1, 0]

/-- Canonical structured stream of length 8 with the exact same scale-1 value counts
(4 ones, 4 zeros) as `alternatingStreamQ` but distinct coarse-scale structure. -/
def structuredStreamQ : List ℚ := [1, 1, 0, 0, 1, 0, 1, 0]

/-- Canonical rich multi-scale stream of length 16 combining fine, intermediate, and coarse
dyadic variation across scales `1, 2, 4`. -/
def richSampleStreamQ : List ℚ :=
  [2, 0, 2, 1, 0, 2, 0, 0, 3, 1, 2, 2, 1, 0, 3, 1]

/-- Canonical metronomic period-2 stream of length 16. -/
def periodicSampleStreamQ : List ℚ :=
  [1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0]

/-- Canonical single-axis dithered stream of length 16 oscillating around target `1`
with zero-sum length-2 blocks (`1 ± 1/2`), collapsing identically to constant `1` at
every even coarse scale `τ = 2, 4, 8`. -/
def singleAxisSampleStreamQ : List ℚ :=
  [3/2, 1/2, 3/2, 1/2, 3/2, 1/2, 3/2, 1/2,
   3/2, 1/2, 3/2, 1/2, 3/2, 1/2, 3/2, 1/2]

end ComputableQ

/-! ## Section 3: Real-Valued Coarse-Graining Operator and Semigroup Laws -/

noncomputable section

open scoped Classical

/-- Costa, Goldberger & Peng (2002) Eq. (1) coarse-graining operator on a process
`x : ℕ → ℝ` at positive scale `τ : ℕ`:
`coarseGrain τ x j = (1 / τ) * ∑_{r < τ} x (j * τ + r)`. -/
def coarseGrain (τ : ℕ) (x : ℕ → ℝ) : ℕ → ℝ :=
  fun j => (∑ r ∈ Finset.range τ, x (j * τ + r)) / (τ : ℝ)

/-- Scale `1` coarse-graining is the identity operator on every process `x`. -/
theorem coarseGrain_one (x : ℕ → ℝ) : coarseGrain 1 x = x := by
  funext j
  simp [coarseGrain]

/-- Constant processes are fixed points of coarse-graining at every positive scale `τ > 0`. -/
theorem coarseGrain_const {τ : ℕ} (hτ : 0 < τ) (c : ℝ) :
    coarseGrain τ (fun _ => c) = fun _ => c := by
  funext j
  have hτR : (τ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hτ)
  unfold coarseGrain
  simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp [hτR]

/-- Coarse-graining is additive in the process. -/
theorem coarseGrain_add (τ : ℕ) (x y : ℕ → ℝ) :
    coarseGrain τ (fun t => x t + y t) = fun j => coarseGrain τ x j + coarseGrain τ y j := by
  funext j
  unfold coarseGrain
  rw [Finset.sum_add_distrib, add_div]

/-- Coarse-graining respects differences of processes. -/
theorem coarseGrain_sub (τ : ℕ) (x y : ℕ → ℝ) :
    coarseGrain τ (fun t => x t - y t) = fun j => coarseGrain τ x j - coarseGrain τ y j := by
  funext j
  unfold coarseGrain
  rw [Finset.sum_sub_distrib, sub_div]

/-- Helper re-indexing a double sum over `range τ₂ × range τ₁` to `range (τ₁ * τ₂)`. -/
private lemma sum_range_mul_blocks (f : ℕ → ℝ) (τ₁ τ₂ : ℕ) :
    ∑ q ∈ Finset.range τ₂, ∑ r ∈ Finset.range τ₁, f (q * τ₁ + r) =
      ∑ k ∈ Finset.range (τ₁ * τ₂), f k := by
  induction τ₂ with
  | zero =>
    simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.mul_succ, Finset.sum_range_add]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Nat.mul_comm]

/-- **Semigroup / Tower Law of Coarse-Graining:**
Coarse-graining first at scale `τ₁ > 0` and then at scale `τ₂ > 0` equals coarse-graining
directly at the product scale `τ₁ * τ₂`. -/
theorem coarseGrain_comp {τ₁ τ₂ : ℕ} (_h₁ : 0 < τ₁) (_h₂ : 0 < τ₂) (x : ℕ → ℝ) :
    coarseGrain τ₂ (coarseGrain τ₁ x) = coarseGrain (τ₁ * τ₂) x := by
  funext j
  unfold coarseGrain
  have hsum_div :
      (∑ q ∈ Finset.range τ₂, (∑ r ∈ Finset.range τ₁, x ((j * τ₂ + q) * τ₁ + r)) / (τ₁ : ℝ)) =
        (∑ q ∈ Finset.range τ₂, ∑ r ∈ Finset.range τ₁, x ((j * τ₂ + q) * τ₁ + r)) / (τ₁ : ℝ) := by
    simp only [div_eq_mul_inv, Finset.sum_mul]
  rw [hsum_div, div_div, ← Nat.cast_mul]
  have hreindex :
      (∑ q ∈ Finset.range τ₂, ∑ r ∈ Finset.range τ₁, x ((j * τ₂ + q) * τ₁ + r)) =
        ∑ k ∈ Finset.range (τ₁ * τ₂), x (j * (τ₁ * τ₂) + k) := by
    have hshift : ∀ q r : ℕ, (j * τ₂ + q) * τ₁ + r = j * (τ₁ * τ₂) + (q * τ₁ + r) := by
      intro q r; ring
    simp_rw [hshift]
    exact sum_range_mul_blocks (fun k => x (j * (τ₁ * τ₂) + k)) τ₁ τ₂
  rw [hreindex]

/-! ## Section 4: Empirical Dispersion and Sample Entropy Across Scales -/

/-- Empirical mean of a finite window `0, …, N - 1` of a process `y : ℕ → ℝ`. -/
def empiricalMean (N : ℕ) (y : ℕ → ℝ) : ℝ :=
  if N = 0 then 0 else (∑ i ∈ Finset.range N, y i) / (N : ℝ)

/-- Empirical variance (dispersion) of a finite window `0, …, N - 1` of a process `y : ℕ → ℝ`. -/
def empiricalDispersion (N : ℕ) (y : ℕ → ℝ) : ℝ :=
  if N = 0 then 0
  else
    let μ := empiricalMean N y
    (∑ i ∈ Finset.range N, (y i - μ) ^ 2) / (N : ℝ)

theorem empiricalDispersion_nonneg (N : ℕ) (y : ℕ → ℝ) :
    0 ≤ empiricalDispersion N y := by
  unfold empiricalDispersion
  split_ifs
  · exact le_rfl
  · positivity

theorem empiricalDispersion_const (N : ℕ) (c : ℝ) :
    empiricalDispersion N (fun _ => c) = 0 := by
  unfold empiricalDispersion empiricalMean
  split_ifs with hN
  · rfl
  · have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [mul_div_cancel_left₀ c hNR]
    simp

/-- Two length-`m` templates starting at indices `i` and `j` match within Chebyshev tolerance `r`. -/
def TemplatesMatch (m : ℕ) (r : ℝ) (y : ℕ → ℝ) (i j : ℕ) : Prop :=
  ∀ k : ℕ, k < m → |y (i + k) - y (j + k)| ≤ r

/-- Set of ordered template-pair indices `(i, j)` with `i < j < N - m` whose length-`m`
templates match within tolerance `r`. -/
def matchingPairs (N m : ℕ) (r : ℝ) (y : ℕ → ℝ) : Finset (ℕ × ℕ) :=
  (Finset.range (N - m) ×ˢ Finset.range (N - m)).filter fun p =>
    p.1 < p.2 ∧ TemplatesMatch m r y p.1 p.2

/-- Count `B_m` of matching length-`m` template pairs over the shared window `i < j < N - m`. -/
def templateMatchCountB (N m : ℕ) (r : ℝ) (y : ℕ → ℝ) : ℕ :=
  (matchingPairs N m r y).card

/-- Count `A_{m+1}` of matching length-`(m+1)` template pairs over the same shared window
`i < j < N - m` (Costa, Goldberger & Peng 2002). -/
def templateMatchCountA (N m : ℕ) (r : ℝ) (y : ℕ → ℝ) : ℕ :=
  ((Finset.range (N - m) ×ˢ Finset.range (N - m)).filter fun p =>
    p.1 < p.2 ∧ TemplatesMatch (m + 1) r y p.1 p.2).card

/-- Every `(m + 1)`-match is automatically an `m`-match, so `A_{m+1} ≤ B_m` always holds. -/
theorem templateMatchCountA_le_B (N m : ℕ) (r : ℝ) (y : ℕ → ℝ) :
    templateMatchCountA N m r y ≤ templateMatchCountB N m r y := by
  unfold templateMatchCountA templateMatchCountB matchingPairs
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter] at hp ⊢
  refine ⟨hp.1, hp.2.1, fun k hk => hp.2.2 k (Nat.lt_succ_of_lt hk)⟩

/-- Exact Sample Entropy `SampEn(N, m, r, y) = log (B_m / A_{m+1})` (returns `0` when
`A_{m+1} = 0`). Because `A_{m+1} ≤ B_m`, `SampEn` is always nonnegative. -/
def sampleEntropy (N m : ℕ) (r : ℝ) (y : ℕ → ℝ) : ℝ :=
  let b := templateMatchCountB N m r y
  let a := templateMatchCountA N m r y
  if a = 0 then 0 else Real.log ((b : ℝ) / (a : ℝ))

/-- Sample Entropy is always nonnegative. -/
theorem sampleEntropy_nonneg (N m : ℕ) (r : ℝ) (y : ℕ → ℝ) :
    0 ≤ sampleEntropy N m r y := by
  unfold sampleEntropy
  dsimp only
  split_ifs with ha
  · exact le_rfl
  · apply Real.log_nonneg
    have hapos : (0 : ℝ) < (templateMatchCountA N m r y : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha)
    rw [one_le_div hapos]
    exact Nat.cast_le.mpr (templateMatchCountA_le_B N m r y)

/-- Whenever `0 < A_{m+1} < B_m`, Sample Entropy is strictly positive. -/
theorem sampleEntropy_pos_of_lt {N m : ℕ} {r : ℝ} {y : ℕ → ℝ}
    (ha : 0 < templateMatchCountA N m r y)
    (hlt : templateMatchCountA N m r y < templateMatchCountB N m r y) :
    0 < sampleEntropy N m r y := by
  unfold sampleEntropy
  dsimp only
  have ha0 : templateMatchCountA N m r y ≠ 0 := Nat.ne_of_gt ha
  rw [ite_eq_right ha0]
  apply Real.log_pos
  have hapos : (0 : ℝ) < (templateMatchCountA N m r y : ℝ) := Nat.cast_pos.mpr ha
  rw [one_lt_div hapos]
  exact Nat.cast_lt.mpr hlt

/-- Whenever `A_{m+1} = B_m`, Sample Entropy equals `0`. -/
theorem sampleEntropy_eq_zero_of_eq {N m : ℕ} {r : ℝ} {y : ℕ → ℝ}
    (heq : templateMatchCountA N m r y = templateMatchCountB N m r y) :
    sampleEntropy N m r y = 0 := by
  unfold sampleEntropy
  dsimp only
  split_ifs with ha
  · rfl
  · rw [heq]
    have hbne : (templateMatchCountB N m r y : ℝ) ≠ 0 := by
      rw [← heq]
      exact Nat.cast_ne_zero.mpr ha
    rw [div_self hbne, Real.log_one]

/-- Whenever every pair of points in the window lies within tolerance `r`, all templates match
at both lengths `m` and `m + 1`, driving `sampleEntropy` identically to `0`. -/
theorem sampleEntropy_eq_zero_of_all_close {N m : ℕ} {r : ℝ} {y : ℕ → ℝ}
    (hclose : ∀ i j, i < N → j < N → |y i - y j| ≤ r) :
    sampleEntropy N m r y = 0 := by
  apply sampleEntropy_eq_zero_of_eq
  unfold templateMatchCountA templateMatchCountB matchingPairs
  congr 1
  ext ⟨i, j⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨⟨hi, hj⟩, hlt, hmatch⟩
    exact ⟨⟨hi, hj⟩, hlt, fun k hk => hmatch k (Nat.lt_succ_of_lt hk)⟩
  · rintro ⟨⟨hi, hj⟩, hlt, _⟩
    refine ⟨⟨hi, hj⟩, hlt, fun k hk => hclose (i + k) (j + k) (by omega) (by omega)⟩

/-- **Multiscale Entropy Profile** (Costa, Goldberger & Peng 2002):
given a window length `N`, template length `m`, tolerance `r`, and process `x`,
evaluates `sampleEntropy` of `coarseGrain τ x` at each scale `τ = s.val + 1` for `s : Fin S`. -/
def multiscaleEntropyProfile (S N m : ℕ) (r : ℝ) (x : ℕ → ℝ) : Fin S → ℝ :=
  fun s => sampleEntropy N m r (coarseGrain (s.val + 1) x)

/-- **Multiscale Dispersion Profile**: empirical dispersion of `coarseGrain (s.val + 1) x`
across scales `s : Fin S`. -/
def multiscaleDispersionProfile (S N : ℕ) (x : ℕ → ℝ) : Fin S → ℝ :=
  fun s => empiricalDispersion N (coarseGrain (s.val + 1) x)

/-! ## Section 5: Periodic / Metronomic Processes Have Low Complexity at All Scales -/

/-- A process `x : ℕ → ℝ` is periodic with period `p > 0` if `x (t + p) = x t` for all `t`. -/
def IsPeriodic (p : ℕ) (x : ℕ → ℝ) : Prop :=
  0 < p ∧ ∀ t : ℕ, x (t + p) = x t

/-- Mean over a single period of length `p`. -/
def periodMean (x : ℕ → ℝ) (p : ℕ) : ℝ :=
  (∑ r ∈ Finset.range p, x r) / (p : ℝ)

lemma IsPeriodic.shift_mul {p : ℕ} {x : ℕ → ℝ} (hp : IsPeriodic p x) (t k : ℕ) :
    x (t + k * p) = x t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, hp.2, ih]

lemma IsPeriodic.eq_mod {p : ℕ} {x : ℕ → ℝ} (hp : IsPeriodic p x) (t : ℕ) :
    x t = x (t % p) := by
  have hdiv : t % p + (t / p) * p = t := by
    have := Nat.div_add_mod t p
    linarith
  conv_lhs => rw [← hdiv]
  exact hp.shift_mul (t % p) (t / p)

/-- **Coarse-graining preserves periodicity:** if `x` has period `p`, then `coarseGrain τ x`
also has period `p` at every scale `τ ≥ 1`. -/
theorem periodic_coarseGrain_periodic {p τ : ℕ} {x : ℕ → ℝ}
    (hp : IsPeriodic p x) (_hτ : 0 < τ) :
    IsPeriodic p (coarseGrain τ x) := by
  refine ⟨hp.1, fun j => ?_⟩
  unfold coarseGrain
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  have hidx : (j + p) * τ + r = (j * τ + r) + τ * p := by ring
  rw [hidx, hp.shift_mul]

/-- Any contiguous block of length `p` of a `p`-periodic sequence has the exact same sum as
the initial block `0, …, p - 1`. -/
private lemma periodic_block_sum_eq {p : ℕ} {x : ℕ → ℝ} (hp : IsPeriodic p x) (a : ℕ) :
    ∑ r ∈ Finset.range p, x (a + r) = ∑ r ∈ Finset.range p, x r := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h1 : ∑ r ∈ Finset.range p, x (a + 1 + r) + x a =
        ∑ r ∈ Finset.range (p + 1), x (a + r) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.add_zero]
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      ring_nf
    have h2 : ∑ r ∈ Finset.range (p + 1), x (a + r) =
        ∑ r ∈ Finset.range p, x (a + r) + x (a + p) :=
      Finset.sum_range_succ (fun r => x (a + r)) p
    have h3 : x (a + p) = x a := hp.2 a
    linarith

/-- **Exact coarse cancellation for periodic processes:** whenever the scale `τ` is a positive
multiple of period `p` (`p ∣ τ`), the coarse-grained process `coarseGrain τ x` is identically
constant and equal to `periodMean x p`, with `0` dispersion. -/
theorem periodic_coarseGrain_const_of_dvd {p τ : ℕ} {x : ℕ → ℝ}
    (hp : IsPeriodic p x) (hτ : 0 < τ) (hdvd : p ∣ τ) :
    (∀ j : ℕ, coarseGrain τ x j = periodMean x p) ∧
      (∀ N : ℕ, empiricalDispersion N (coarseGrain τ x) = 0) := by
  obtain ⟨q, rfl⟩ := hdvd
  have hq : 0 < q := by
    by_contra h
    have h0 : q = 0 := by omega
    subst h0
    simp at hτ
  have hconst : ∀ j : ℕ, coarseGrain (p * q) x j = periodMean x p := by
    intro j
    have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp.1)
    have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
    unfold coarseGrain periodMean
    rw [← sum_range_mul_blocks (fun k => x (j * (p * q) + k)) p q]
    have hinner : ∀ u ∈ Finset.range q,
        ∑ r ∈ Finset.range p, x (j * (p * q) + (u * p + r)) =
          ∑ r ∈ Finset.range p, x r := by
      intro u _
      have hassoc : ∀ r, j * (p * q) + (u * p + r) = (j * (p * q) + u * p) + r := by
        intro r; ring
      simp_rw [hassoc]
      exact periodic_block_sum_eq hp (j * (p * q) + u * p)
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Nat.cast_mul]
    field_simp [hpR, hqR]
  refine ⟨hconst, fun N => ?_⟩
  have hfun : coarseGrain (p * q) x = fun _ => periodMean x p := funext hconst
  rw [hfun]
  exact empiricalDispersion_const N (periodMean x p)

/-- **Bounded pattern diversity at all scales for periodic processes:**
For any `p`-periodic process `x`, at every scale `τ ≥ 1`, template length `m`, and horizon `N`,
the set of distinct length-`m` patterns occurring in `coarseGrain τ x` has cardinality at
most `p` — never growing with observation length `N`. -/
theorem periodic_distinct_patterns_le_period {p τ : ℕ} {x : ℕ → ℝ}
    (hp : IsPeriodic p x) (hτ : 0 < τ) (N m : ℕ) :
    ((Finset.range N).image (fun i (k : Fin m) => coarseGrain τ x (i + k.val))).card ≤ p := by
  have hper := periodic_coarseGrain_periodic hp hτ
  let pat : ℕ → Fin m → ℝ := fun i k => coarseGrain τ x (i + k.val)
  have hsub : (Finset.range N).image pat ⊆ (Finset.range p).image pat := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨i, _, rfl⟩
    refine Finset.mem_image.mpr ⟨i % p, Finset.mem_range.mpr (Nat.mod_lt i hp.1), ?_⟩
    funext k
    change coarseGrain τ x (i % p + k.val) = coarseGrain τ x (i + k.val)
    have hdiv : i % p + (i / p) * p = i := by
      have := Nat.div_add_mod i p; linarith
    have hshift : i + k.val = (i % p + k.val) + (i / p) * p := by omega
    rw [hshift, hper.shift_mul]
  calc
    ((Finset.range N).image pat).card ≤ ((Finset.range p).image pat).card :=
      Finset.card_le_card hsub
    _ ≤ (Finset.range p).card := Finset.card_image_le
    _ = p := Finset.card_range p

/-- **Periodic / Metronomic Process Has Zero Exact Sample Entropy at All Scales:**
For any `p`-periodic process `x`, once template length `m ≥ p`, every exact (`r = 0`) length-`m`
template match in `coarseGrain τ x` uniquely determines the `(m + 1)`-th symbol, forcing
`A_{m+1} = B_m` and `sampleEntropy = 0` at every scale `τ ≥ 1` and every horizon `N`. -/
theorem periodic_sampleEntropy_zero_all_scales {p τ : ℕ} {x : ℕ → ℝ}
    (hp : IsPeriodic p x) (hτ : 0 < τ) {N m : ℕ} (hm : p ≤ m) :
    sampleEntropy N m 0 (coarseGrain τ x) = 0 := by
  have hper := periodic_coarseGrain_periodic hp hτ
  apply sampleEntropy_eq_zero_of_eq
  unfold templateMatchCountA templateMatchCountB matchingPairs
  congr 1
  ext ⟨i, j⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨hmem, hlt, hmatch⟩
    exact ⟨hmem, hlt, fun k hk => hmatch k (Nat.lt_succ_of_lt hk)⟩
  · rintro ⟨hmem, hlt, hmatch⟩
    refine ⟨hmem, hlt, fun k hk => ?_⟩
    by_cases hkm : k < m
    · exact hmatch k hkm
    · have hkeq : k = m := by omega
      subst k
      have hp0 : 0 < p := hp.1
      have hprev : m - p < m := by omega
      have h0 := hmatch (m - p) hprev
      have heq : coarseGrain τ x (i + (m - p)) = coarseGrain τ x (j + (m - p)) :=
        sub_eq_zero.mp (abs_nonpos_iff.mp h0)
      have hi : i + m = (i + (m - p)) + p := by omega
      have hj : j + m = (j + (m - p)) + p := by omega
      rw [hi, hj, hper.2, hper.2, heq, sub_self, abs_zero]

/-- **Metronomic constant process has identically zero profile at all scales:**
For `x t = c`, every scale `τ ≥ 1`, every `N`, `m`, and `r ≥ 0` has `0` dispersion and `0`
Sample Entropy. -/
theorem metronomic_const_profile_zero (c : ℝ) {τ : ℕ} (hτ : 0 < τ)
    (N m : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    empiricalDispersion N (coarseGrain τ (fun _ => c)) = 0 ∧
      sampleEntropy N m r (coarseGrain τ (fun _ => c)) = 0 := by
  rw [coarseGrain_const hτ c]
  refine ⟨empiricalDispersion_const N c, ?_⟩
  exact sampleEntropy_eq_zero_of_all_close fun _ _ _ _ => by simp [hr]

/-! ## Section 6: Single-Axis Processes Collapse at Coarse Scales -/

/-- A process `x : ℕ → ℝ` has **bounded cumulative deviation `B` around a scalar target `c`**
if `|∑_{t < n} (x t - c)| ≤ B` for every prefix length `n`. This describes any single-axis
scalar regulator or replicator oscillating around a single scalar set-point without coupled
long-range multi-scale structure. -/
def BoundedCumulativeDeviation (x : ℕ → ℝ) (target B : ℝ) : Prop :=
  0 ≤ B ∧ ∀ n : ℕ, |∑ t ∈ Finset.range n, (x t - target)| ≤ B

/-- **Uniform `O(1 / τ)` coarse-graining contraction:**
Under `BoundedCumulativeDeviation x target B`, every coarse-grained block `coarseGrain τ x j`
lies within `2 * B / τ` of `target` uniformly across all block indices `j`. -/
theorem bounded_cumulative_deviation_coarseGrain_bound {x : ℕ → ℝ} {target B : ℝ}
    (hb : BoundedCumulativeDeviation x target B) {τ : ℕ} (hτ : 0 < τ) (j : ℕ) :
    |coarseGrain τ x j - target| ≤ 2 * B / (τ : ℝ) := by
  have hτpos : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.mpr hτ
  have hsub : coarseGrain τ x j - target =
      (∑ r ∈ Finset.range τ, (x (j * τ + r) - target)) / (τ : ℝ) := by
    unfold coarseGrain
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, sub_div,
      mul_div_cancel_left₀ target hτpos.ne']
  rw [hsub, abs_div, abs_of_pos hτpos]
  apply div_le_div_of_nonneg_right _ hτpos.le
  have hsplit :
      ∑ r ∈ Finset.range τ, (x (j * τ + r) - target) =
        (∑ t ∈ Finset.range (j * τ + τ), (x t - target)) -
          (∑ t ∈ Finset.range (j * τ), (x t - target)) := by
    have hadd := Finset.sum_range_add (fun t => x t - target) (j * τ) τ
    linarith
  rw [hsplit]
  have htri :
      |(∑ t ∈ Finset.range (j * τ + τ), (x t - target)) -
          (∑ t ∈ Finset.range (j * τ), (x t - target))| ≤
        |∑ t ∈ Finset.range (j * τ + τ), (x t - target)| +
          |∑ t ∈ Finset.range (j * τ), (x t - target)| :=
    abs_sub _ _
  have h1 := hb.2 (j * τ + τ)
  have h2 := hb.2 (j * τ)
  linarith

/-- **Single-Axis Bounded-Deviation Processes Collapse at Coarse Scales:**
For any tolerance `r > 0` and any scale `τ` strictly exceeding `4 * B / r`:
1. Every pair of coarse-grained values lies within `r`.
2. `sampleEntropy N m r (coarseGrain τ x) = 0` for every window `N` and template length `m`.
3. Coarse-grained empirical dispersion is bounded above by `(4 * B / τ) ^ 2`. -/
theorem single_axis_bounded_deviation_collapses_at_coarse_scales
    {x : ℕ → ℝ} {target B r : ℝ}
    (hb : BoundedCumulativeDeviation x target B) (hr : 0 < r)
    {τ : ℕ} (hτ : 0 < τ) (hcoarse : 4 * B / r < (τ : ℝ)) (N m : ℕ) :
    (∀ i j : ℕ, |coarseGrain τ x i - coarseGrain τ x j| ≤ r) ∧
      sampleEntropy N m r (coarseGrain τ x) = 0 ∧
      empiricalDispersion N (coarseGrain τ x) ≤ (4 * B / (τ : ℝ)) ^ 2 := by
  have hτpos : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.mpr hτ
  have h4B : 4 * B < (τ : ℝ) * r := by
    have := (div_lt_iff₀ hr).mp hcoarse
    linarith
  have hpair : ∀ i j : ℕ, |coarseGrain τ x i - coarseGrain τ x j| ≤ 4 * B / (τ : ℝ) := by
    intro i j
    have hi := bounded_cumulative_deviation_coarseGrain_bound hb hτ i
    have hj := bounded_cumulative_deviation_coarseGrain_bound hb hτ j
    have htri : |coarseGrain τ x i - coarseGrain τ x j| ≤
        |coarseGrain τ x i - target| + |coarseGrain τ x j - target| := by
      have : coarseGrain τ x i - coarseGrain τ x j =
          (coarseGrain τ x i - target) - (coarseGrain τ x j - target) := by ring
      rw [this]
      exact abs_sub _ _
    have hadd : 2 * B / (τ : ℝ) + 2 * B / (τ : ℝ) = 4 * B / (τ : ℝ) := by ring
    linarith
  have hclose : ∀ i j : ℕ, |coarseGrain τ x i - coarseGrain τ x j| ≤ r := by
    intro i j
    have hle := hpair i j
    have hdiv : 4 * B / (τ : ℝ) ≤ r := by
      rw [div_le_iff₀ hτpos]
      linarith
    exact le_trans hle hdiv
  have hse : sampleEntropy N m r (coarseGrain τ x) = 0 :=
    sampleEntropy_eq_zero_of_all_close fun i j _ _ => hclose i j
  have hdisp : empiricalDispersion N (coarseGrain τ x) ≤ (4 * B / (τ : ℝ)) ^ 2 := by
    unfold empiricalDispersion
    split_ifs with hN
    · positivity
    · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
      have hterm : ∀ i ∈ Finset.range N,
          (coarseGrain τ x i - empiricalMean N (coarseGrain τ x)) ^ 2 ≤
            (4 * B / (τ : ℝ)) ^ 2 := by
        intro i _
        have hmean_diff : |coarseGrain τ x i - empiricalMean N (coarseGrain τ x)| ≤
            4 * B / (τ : ℝ) := by
          unfold empiricalMean
          rw [ite_eq_right hN]
          have hrew : coarseGrain τ x i - (∑ j ∈ Finset.range N, coarseGrain τ x j) / (N : ℝ) =
              (∑ j ∈ Finset.range N, (coarseGrain τ x i - coarseGrain τ x j)) / (N : ℝ) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              sub_div, mul_div_cancel_left₀ _ hNpos.ne']
          rw [hrew, abs_div, abs_of_pos hNpos, div_le_iff₀ hNpos]
          calc
            |∑ j ∈ Finset.range N, (coarseGrain τ x i - coarseGrain τ x j)|
                ≤ ∑ j ∈ Finset.range N, |coarseGrain τ x i - coarseGrain τ x j| :=
                  Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _j ∈ Finset.range N, (4 * B / (τ : ℝ)) :=
                  Finset.sum_le_sum fun j _ => hpair i j
            _ = (N : ℝ) * (4 * B / (τ : ℝ)) := by
                  simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            _ = (4 * B / (τ : ℝ)) * (N : ℝ) := by ring
        have hnonneg : 0 ≤ 4 * B / (τ : ℝ) := div_nonneg (by linarith [hb.1]) hτpos.le
        have hsq : |coarseGrain τ x i - empiricalMean N (coarseGrain τ x)| ^ 2 ≤
            (4 * B / (τ : ℝ)) ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_nonneg hnonneg, abs_abs]; exact hmean_diff)
        simpa [sq_abs] using hsq
      have hsum : ∑ i ∈ Finset.range N,
          (coarseGrain τ x i - empiricalMean N (coarseGrain τ x)) ^ 2 ≤
            (N : ℝ) * (4 * B / (τ : ℝ)) ^ 2 := by
        calc
          ∑ i ∈ Finset.range N, (coarseGrain τ x i - empiricalMean N (coarseGrain τ x)) ^ 2
              ≤ ∑ _i ∈ Finset.range N, (4 * B / (τ : ℝ)) ^ 2 := Finset.sum_le_sum hterm
          _ = (N : ℝ) * (4 * B / (τ : ℝ)) ^ 2 := by
                simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [div_le_iff₀ hNpos]
      linarith
  exact ⟨hclose, hse, hdisp⟩

/-- **Uncorrelated fluctuation variance decay (Costa, Goldberger & Peng 2002 baseline):**
For uncorrelated per-step variation of variance `σSq`, block averaging at scale `τ ≥ 1`
reduces variance strictly as `σSq / τ`, vanishing below any `ε > 0` at sufficiently coarse
scales. -/
def uncorrelatedCoarseVariance (σSq : ℝ) (τ : ℕ) : ℝ :=
  σSq / (τ : ℝ)

theorem uncorrelated_coarse_variance_decays {σSq : ℝ} (hσ : 0 < σSq) :
    (∀ {τ₁ τ₂ : ℕ}, 0 < τ₁ → τ₁ < τ₂ →
      uncorrelatedCoarseVariance σSq τ₂ < uncorrelatedCoarseVariance σSq τ₁) ∧
    (∀ ε : ℝ, 0 < ε → ∃ τ₀ : ℕ, 0 < τ₀ ∧ ∀ τ : ℕ, τ₀ ≤ τ →
      uncorrelatedCoarseVariance σSq τ < ε) := by
  refine ⟨?_, ?_⟩
  · intro τ₁ τ₂ h1 hlt
    unfold uncorrelatedCoarseVariance
    have h1R : (0 : ℝ) < (τ₁ : ℝ) := Nat.cast_pos.mpr h1
    have hltR : (τ₁ : ℝ) < (τ₂ : ℝ) := Nat.cast_lt.mpr hlt
    exact div_lt_div_of_pos_left hσ h1R hltR
  · intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_gt (σSq / ε)
    refine ⟨n + 1, Nat.succ_pos n, fun τ hτ => ?_⟩
    unfold uncorrelatedCoarseVariance
    have hτpos : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.mpr (by omega)
    have hgt : σSq / ε < (τ : ℝ) := by
      have hle : (n : ℝ) < (τ : ℝ) := Nat.cast_lt.mpr (by omega)
      linarith
    rw [div_lt_iff₀ hτpos]
    have hmul := (div_lt_iff₀ hε).mp hgt
    linarith

/-! ## Section 7: Cuts vs. Whole Across Scales and Explicit `Whole.CutsVsWhole` Link -/

/-- **Cuts vs. Whole (General Finite-Resolution Obstruction):**
For any multiscale complexity profile taking values in `Fin k` (`k ≥ 2`) across `S ≥ 2` scales,
evaluating any single scale `s₀ : Fin S` maps `k ^ S` distinct profiles into `k < k ^ S` values.
Hence no function of a single-scale statistic determines the full multiscale profile. -/
theorem single_scale_cannot_determine_multiscale_profile {S k : ℕ}
    (hS : 2 ≤ S) (hk : 2 ≤ k) (s₀ : Fin S) :
    let W : OpaqueWhole (Fin S → Fin k) (Fin S → Fin k) := ⟨id, Function.injective_id⟩
    ¬ ∃ f : Fin k → (Fin S → Fin k), ∀ p : Fin S → Fin k, f (p s₀) = W.eval p := by
  dsimp only
  apply low_dim_readout_cannot_determine_whole (R := fun p : Fin S → Fin k => p s₀)
    (W := ⟨id, Function.injective_id⟩)
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hpow : k ^ 2 ≤ k ^ S := Nat.pow_le_pow_right (by omega) hS
  have hlt : k < k ^ 2 := by
    have : k * 1 < k * k := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    simpa [pow_two] using this
  omega

/-- Concrete length-8 periodic alternating process as `ℕ → ℝ`: repeats `[1, 0, 1, 0, …]`. -/
def alternatingReal (t : ℕ) : ℝ :=
  if t % 2 = 0 then 1 else 0

/-- Concrete length-8 structured process as `ℕ → ℝ`: `[1, 1, 0, 0, 1, 0, 1, 0]` on `0..7`. -/
def structuredReal (t : ℕ) : ℝ :=
  match t % 8 with
  | 0 => 1
  | 1 => 1
  | 2 => 0
  | 3 => 0
  | 4 => 1
  | 5 => 0
  | 6 => 1
  | _ => 0

/-- **Concrete Process Witness (Same Fine-Scale Distribution, Divergent Coarse Profile):**
Over the length-8 window `0..7`, `alternatingReal` and `structuredReal` have the exact same
scale-1 mean (`1 / 2`) and dispersion (`1 / 4`), yet at scale `τ = 2`, `alternatingReal`
collapses identically to constant `1 / 2` (`dispersion = 0`, `sampleEntropy = 0`) while
`structuredReal` retains strictly positive dispersion `1 / 8 > 0`. -/
theorem same_fine_distribution_different_coarse_profile :
    empiricalMean 8 (coarseGrain 1 alternatingReal) =
      empiricalMean 8 (coarseGrain 1 structuredReal) ∧
    empiricalDispersion 8 (coarseGrain 1 alternatingReal) =
      empiricalDispersion 8 (coarseGrain 1 structuredReal) ∧
    empiricalDispersion 4 (coarseGrain 2 alternatingReal) = 0 ∧
    sampleEntropy 4 1 0 (coarseGrain 2 alternatingReal) = 0 ∧
    empiricalDispersion 4 (coarseGrain 2 structuredReal) = (1 : ℝ) / 8 ∧
    0 < empiricalDispersion 4 (coarseGrain 2 structuredReal) := by
  have hmean_alt : empiricalMean 8 (coarseGrain 1 alternatingReal) = 1 / 2 := by
    rw [coarseGrain_one]
    unfold empiricalMean
    rw [ite_eq_right (by decide : (8 : ℕ) ≠ 0)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, alternatingReal]
    norm_num
  have hmean_str : empiricalMean 8 (coarseGrain 1 structuredReal) = 1 / 2 := by
    rw [coarseGrain_one]
    unfold empiricalMean
    rw [ite_eq_right (by decide : (8 : ℕ) ≠ 0)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, structuredReal]
    norm_num
  have hdisp_alt : empiricalDispersion 8 (coarseGrain 1 alternatingReal) = 1 / 4 := by
    rw [coarseGrain_one]
    unfold empiricalDispersion
    rw [ite_eq_right (by decide : (8 : ℕ) ≠ 0)]
    have hm : empiricalMean 8 alternatingReal = 1 / 2 := by
      simpa [coarseGrain_one] using hmean_alt
    rw [hm]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, alternatingReal]
    norm_num
  have hdisp_str : empiricalDispersion 8 (coarseGrain 1 structuredReal) = 1 / 4 := by
    rw [coarseGrain_one]
    unfold empiricalDispersion
    rw [ite_eq_right (by decide : (8 : ℕ) ≠ 0)]
    have hm : empiricalMean 8 structuredReal = 1 / 2 := by
      simpa [coarseGrain_one] using hmean_str
    rw [hm]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, structuredReal]
    norm_num
  have halt_per : IsPeriodic 2 alternatingReal := by
    refine ⟨by decide, fun t => ?_⟩
    unfold alternatingReal
    simp
  have hcoarse2_alt := periodic_coarseGrain_const_of_dvd halt_per (by decide : 0 < 2) (dvd_refl 2)
  have hse2_alt : sampleEntropy 4 1 0 (coarseGrain 2 alternatingReal) = 0 := by
    apply sampleEntropy_eq_zero_of_all_close
    intro i j _ _
    rw [hcoarse2_alt.1 i, hcoarse2_alt.1 j, sub_self, abs_zero]
  have hstr_c2 :
      coarseGrain 2 structuredReal 0 = 1 ∧
      coarseGrain 2 structuredReal 1 = 0 ∧
      coarseGrain 2 structuredReal 2 = 1 / 2 ∧
      coarseGrain 2 structuredReal 3 = 1 / 2 := by
    unfold coarseGrain
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, structuredReal] <;> norm_num
  have hmean2_str : empiricalMean 4 (coarseGrain 2 structuredReal) = 1 / 2 := by
    unfold empiricalMean
    rw [ite_eq_right (by decide : (4 : ℕ) ≠ 0)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      hstr_c2.1, hstr_c2.2.1, hstr_c2.2.2.1, hstr_c2.2.2.2]
    norm_num
  have hdisp2_str : empiricalDispersion 4 (coarseGrain 2 structuredReal) = (1 : ℝ) / 8 := by
    unfold empiricalDispersion
    rw [ite_eq_right (by decide : (4 : ℕ) ≠ 0), hmean2_str]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      hstr_c2.1, hstr_c2.2.1, hstr_c2.2.2.1, hstr_c2.2.2.2]
    norm_num
  refine ⟨by rw [hmean_alt, hmean_str], by rw [hdisp_alt, hdisp_str],
    hcoarse2_alt.2 4, hse2_alt, hdisp2_str, by rw [hdisp2_str]; norm_num⟩

/-- Concrete rich multi-scale process matching `richSampleStreamQ` on `0..15`,
exhibiting strictly positive Sample Entropy at coarse scale `τ = 2`. -/
def richSampleReal (t : ℕ) : ℝ :=
  match t % 16 with
  | 0 => 2  | 1 => 0  | 2 => 2  | 3 => 1
  | 4 => 0  | 5 => 2  | 6 => 0  | 7 => 0
  | 8 => 3  | 9 => 1  | 10 => 2 | 11 => 2
  | 12 => 1 | 13 => 0 | 14 => 3 | _ => 1

/-- **Rich Multi-Scale Process Retains Strictly Positive Complexity at Coarse Scale `τ = 2`:**
At scale `τ = 2` with tolerance `r = 1 / 2`, `alternatingReal` collapses to `sampleEntropy = 0`,
whereas `richSampleReal` retains strictly positive Sample Entropy (`0 < A_2 < B_1`). -/
theorem rich_vs_single_axis_multiscale_separation :
    sampleEntropy 8 1 ((1 : ℝ) / 2) (coarseGrain 2 alternatingReal) = 0 ∧
      0 < sampleEntropy 8 1 ((1 : ℝ) / 2) (coarseGrain 2 richSampleReal) := by
  have halt_per : IsPeriodic 2 alternatingReal := by
    refine ⟨by decide, fun t => ?_⟩
    unfold alternatingReal
    simp
  have hcoarse2_alt := periodic_coarseGrain_const_of_dvd halt_per (by decide : 0 < 2) (dvd_refl 2)
  have hzero : sampleEntropy 8 1 ((1 : ℝ) / 2) (coarseGrain 2 alternatingReal) = 0 := by
    apply sampleEntropy_eq_zero_of_all_close
    intro i j _ _
    rw [hcoarse2_alt.1 i, hcoarse2_alt.1 j, sub_self, abs_zero]
    norm_num
  have hr :
      coarseGrain 2 richSampleReal 0 = 1 ∧
      coarseGrain 2 richSampleReal 1 = 3 / 2 ∧
      coarseGrain 2 richSampleReal 2 = 1 ∧
      coarseGrain 2 richSampleReal 3 = 0 := by
    unfold coarseGrain
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [Finset.sum_range_succ, richSampleReal]
    norm_num
  have hApos : 0 < templateMatchCountA 8 1 ((1 : ℝ) / 2) (coarseGrain 2 richSampleReal) := by
    unfold templateMatchCountA
    refine Finset.card_pos.mpr ⟨(0, 1), ?_⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    refine ⟨⟨by decide, by decide⟩, by decide, ?_⟩
    intro k hk
    cases k with
    | zero =>
      simp only [Nat.add_zero, hr.1, hr.2.1]; norm_num
    | succ k' =>
      cases k' with
      | zero =>
        simp only [zero_add, hr.2.1, hr.2.2.1]; norm_num
      | succ k'' => omega
  have hAltB : templateMatchCountA 8 1 ((1 : ℝ) / 2) (coarseGrain 2 richSampleReal) <
      templateMatchCountB 8 1 ((1 : ℝ) / 2) (coarseGrain 2 richSampleReal) := by
    unfold templateMatchCountA templateMatchCountB matchingPairs
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨?_, ?_⟩
    · intro p hp
      simp only [Finset.mem_filter] at hp ⊢
      exact ⟨hp.1, hp.2.1, fun k hk => hp.2.2 k (Nat.lt_succ_of_lt hk)⟩
    · intro heq
      have hmemB : (0, 2) ∈
          ((Finset.range (8 - 1) ×ˢ Finset.range (8 - 1)).filter fun p =>
            p.1 < p.2 ∧ TemplatesMatch 1 ((1 : ℝ) / 2) (coarseGrain 2 richSampleReal) p.1 p.2) := by
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        refine ⟨⟨by decide, by decide⟩, by decide, ?_⟩
        intro k hk
        cases k with
        | zero =>
          simp only [Nat.add_zero, hr.1, hr.2.2.1]; norm_num
        | succ k' => omega
      have hmemA : (0, 2) ∈
          ((Finset.range (8 - 1) ×ˢ Finset.range (8 - 1)).filter fun p =>
            p.1 < p.2 ∧ TemplatesMatch 2 ((1 : ℝ) / 2) (coarseGrain 2 richSampleReal) p.1 p.2) :=
        heq ▸ hmemB
      simp only [Finset.mem_filter] at hmemA
      have h1 := hmemA.2.2 1 (by decide)
      simp only [zero_add, hr.2.1, hr.2.2.2] at h1
      norm_num at h1
  exact ⟨hzero, sampleEntropy_pos_of_lt hApos hAltB⟩

/-- **Explicit Connection to `Whole.CutsVsWhole` and `Whole.SeparatingTest`:**
Places the multiscale single-scale obstruction directly beside the algebraic cuts-versus-whole
obstruction of the core library:
1. No single-scale statistic `s₀ : Fin S` (`S ≥ 2`, `k ≥ 2`) determines a multiscale complexity
   profile (`single_scale_cannot_determine_multiscale_profile`).
2. Matching all scale-1 moments (`mean`, `dispersion`) does not determine scale-2 structure
   (`same_fine_distribution_different_coarse_profile`).
3. Algebraically, `n × n` matrix multiplication (`n ≥ 2`) and pointwise `n²`-channel
   multiplication share identical flattening ranks `n²` in every single-party cut
   (`Whole.matrix_mul_flattening_ranks`, `Whole.diag_law_flattening_ranks`), yet no bilinear
   pointwise factorisation recovers the matrix whole (`Whole.cuts_do_not_fix_whole`).
4. The obstruction survives entrywise real limits (`Whole.witness_not_limit_of_simultaneous_diagonal`). -/
theorem multiscale_cuts_vs_whole_parallel {K : Type*} [Field K] {n S k : ℕ}
    (hn : 2 ≤ n) (hS : 2 ≤ S) (hk : 2 ≤ k) (s₀ : Fin S) :
    (¬ ∃ f : Fin k → (Fin S → Fin k), ∀ p : Fin S → Fin k, f (p s₀) = p) ∧
    (empiricalMean 8 (coarseGrain 1 alternatingReal) =
        empiricalMean 8 (coarseGrain 1 structuredReal) ∧
      empiricalDispersion 4 (coarseGrain 2 alternatingReal) = 0 ∧
      0 < empiricalDispersion 4 (coarseGrain 2 structuredReal)) ∧
    (let μ := LinearMap.mul K (Matrix (Fin n) (Fin n) K)
     let δ := Whole.diagLaw (Fin (n * n)) K
     Module.finrank K (LinearMap.range (Whole.flattening₁ μ)) =
       Module.finrank K (LinearMap.range (Whole.flattening₁ δ)) ∧
     Module.finrank K (LinearMap.range (Whole.flattening₂ μ)) =
       Module.finrank K (LinearMap.range (Whole.flattening₂ δ)) ∧
     Module.finrank K (LinearMap.range (Whole.flattening₃ μ)) =
       Module.finrank K (LinearMap.range (Whole.flattening₃ δ))) ∧
    (¬ ∃ (P Q : Matrix (Fin n) (Fin n) K →ₗ[K] (Fin (n * n) → K))
        (R : (Fin (n * n) → K) →ₗ[K] Matrix (Fin n) (Fin n) K),
        ∀ A B, A * B = R (P A * Q B)) ∧
    (¬ ∃ (U V : ℕ → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)
        (d : ℕ → Fin 3 → (Fin 2 × Fin 2) → ℝ)
        (Mseq : ℕ → Fin 3 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ),
        (∀ t i, Mseq t i = U t * Matrix.diagonal (d t i) * V t) ∧
        let M : Fin 3 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
          ![Whole.leftMulMatrix 1,
            Whole.leftMulMatrix (Matrix.single (0 : Fin 2) 1 (1 : ℝ)),
            Whole.leftMulMatrix (Matrix.single (1 : Fin 2) 0 (1 : ℝ))]
        ∀ i r c, Filter.Tendsto (fun t => Mseq t i r c) Filter.atTop (nhds (M i r c))) := by
  have h1 := single_scale_cannot_determine_multiscale_profile hS hk s₀
  have h2 := same_fine_distribution_different_coarse_profile
  have hm := Whole.matrix_mul_flattening_ranks K n
  have hd := Whole.diag_law_flattening_ranks K n
  refine ⟨h1, ⟨h2.1, h2.2.2.1, h2.2.2.2.2.2⟩,
    ⟨by rw [hm.1, hd.1], by rw [hm.2.1, hd.2.1], by rw [hm.2.2.1, hd.2.2.1]⟩,
    Whole.cuts_do_not_fix_whole hn,
    Whole.witness_not_limit_of_simultaneous_diagonal⟩

/-- **CONJECTURE:** Empirical identification of multiscale physiological complexity profiles
and senescence (Costa, Goldberger & Peng 2002; Lipsitz & Goldberger 1992; Cohen et al. 2022)
with `coarseGrain` and `multiscaleEntropyProfile`. -/
def multiscaleEmpiricalStatus : ClaimStatus := .conjecture

end

end ComplexityProfile

end Unification.Multicellular

#print axioms Unification.Multicellular.low_dim_readout_merges_states
#print axioms Unification.Multicellular.low_dim_readout_cannot_determine_whole
#print axioms Unification.Multicellular.finite_readout_family_cannot_determine_whole
#print axioms Unification.Multicellular.coordinate_cut_blind_to_dropped_axis
#print axioms Unification.Multicellular.readout_error_antitone_in_d
#print axioms Unification.Multicellular.ComplexityProfile.coarseGrain_one
#print axioms Unification.Multicellular.ComplexityProfile.coarseGrain_const
#print axioms Unification.Multicellular.ComplexityProfile.coarseGrain_add
#print axioms Unification.Multicellular.ComplexityProfile.coarseGrain_sub
#print axioms Unification.Multicellular.ComplexityProfile.coarseGrain_comp
#print axioms Unification.Multicellular.ComplexityProfile.empiricalDispersion_nonneg
#print axioms Unification.Multicellular.ComplexityProfile.empiricalDispersion_const
#print axioms Unification.Multicellular.ComplexityProfile.templateMatchCountA_le_B
#print axioms Unification.Multicellular.ComplexityProfile.sampleEntropy_nonneg
#print axioms Unification.Multicellular.ComplexityProfile.sampleEntropy_pos_of_lt
#print axioms Unification.Multicellular.ComplexityProfile.sampleEntropy_eq_zero_of_eq
#print axioms Unification.Multicellular.ComplexityProfile.sampleEntropy_eq_zero_of_all_close
#print axioms Unification.Multicellular.ComplexityProfile.periodic_coarseGrain_periodic
#print axioms Unification.Multicellular.ComplexityProfile.periodic_coarseGrain_const_of_dvd
#print axioms Unification.Multicellular.ComplexityProfile.periodic_distinct_patterns_le_period
#print axioms Unification.Multicellular.ComplexityProfile.periodic_sampleEntropy_zero_all_scales
#print axioms Unification.Multicellular.ComplexityProfile.metronomic_const_profile_zero
#print axioms Unification.Multicellular.ComplexityProfile.bounded_cumulative_deviation_coarseGrain_bound
#print axioms Unification.Multicellular.ComplexityProfile.single_axis_bounded_deviation_collapses_at_coarse_scales
#print axioms Unification.Multicellular.ComplexityProfile.uncorrelated_coarse_variance_decays
#print axioms Unification.Multicellular.ComplexityProfile.single_scale_cannot_determine_multiscale_profile
#print axioms Unification.Multicellular.ComplexityProfile.same_fine_distribution_different_coarse_profile
#print axioms Unification.Multicellular.ComplexityProfile.rich_vs_single_axis_multiscale_separation
#print axioms Unification.Multicellular.ComplexityProfile.multiscale_cuts_vs_whole_parallel
