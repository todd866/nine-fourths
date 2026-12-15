import Unification.StatAudit.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Rank-one per-sample covariance estimates (leave-one-out blind spot)

This module describes a family of per-sample covariance estimates built from one sample
plus a leave-one-out population term, and proves exact finite-sample algebraic, rank,
and identifiability properties for `N ≥ 3` real vector samples indexed by `G`.

Let `x : Fin N → (G → ℝ)` be `N` samples, `xbar` their sample mean, `d i = x i - xbar`
the centered vector for sample `i`, `S` the pooled sample covariance (divisor `N - 1`),
and `S' i` the leave-one-out sample covariance on the `N - 1` samples other than `i`
(using their own mean and divisor `N - 2`). Combining a single-sample outer product
`d i ⊗ d i` with `S' i` via a weight `δ` yields a linear combination of `S` and
`d i ⊗ d i`. Consequently, differences between samples' estimates are second-order
features of the samples themselves: they have rank at most two and depend only on
`d i g * d i h - d j g * d j h`.

THESIS: In biological settings where per-sample covariance matrices are constructed by
blending a sample's deviation with a leave-one-out cohort covariance, differences
between estimated per-sample networks reflect sample-level quadratic deviations rather
than direct evidence of distinct underlying sample-specific covariances.
-/

noncomputable section
namespace Unification.StatAudit

open Finset

/-! ### Core definitions: sample mean, centered vectors, pooled and leave-one-out covariances -/

/-- Sample mean across all `N` samples, coordinatewise on `G`. -/
def sampleMean {N : ℕ} {G : Type*} (x : Fin N → (G → ℝ)) : G → ℝ :=
  fun g => (N : ℝ)⁻¹ * ∑ k : Fin N, x k g

/-- Centered vector `d i = x i - xbar` for sample `i`. -/
def centered {N : ℕ} {G : Type*} (x : Fin N → (G → ℝ)) (i : Fin N) : G → ℝ :=
  fun g => x i g - sampleMean x g

/-- Rank-one outer product `u ⊗ u` as a `G × G` real matrix. -/
def outerProd {G : Type*} (u : G → ℝ) : Matrix G G ℝ :=
  Matrix.vecMulVec u u

@[simp]
theorem outerProd_apply {G : Type*} (u : G → ℝ) (g h : G) :
    outerProd u g h = u g * u h := rfl

/-- Sample covariance `S` across all `N` samples with divisor `N - 1`. -/
def sampleCov {N : ℕ} {G : Type*} (x : Fin N → (G → ℝ)) : Matrix G G ℝ :=
  Matrix.of fun g h =>
    ((N : ℝ) - 1)⁻¹ * ∑ k : Fin N, centered x k g * centered x k h

/-- Leave-one-out mean across the `N - 1` samples other than `i`. -/
def looMean {N : ℕ} {G : Type*} (x : Fin N → (G → ℝ)) (i : Fin N) : G → ℝ :=
  fun g => ((N : ℝ) - 1)⁻¹ * ∑ k ∈ Finset.univ.erase i, x k g

/-- Leave-one-out sample covariance `S' i` across the `N - 1` samples other than `i`,
centered at their own mean `looMean x i`, with divisor `N - 2`. -/
def looCov {N : ℕ} {G : Type*} (x : Fin N → (G → ℝ)) (i : Fin N) : Matrix G G ℝ :=
  Matrix.of fun g h =>
    ((N : ℝ) - 2)⁻¹ *
      ∑ k ∈ Finset.univ.erase i, (x k g - looMean x i g) * (x k h - looMean x i h)

/-! ### Item 1: Exact leave-one-out covariance identity -/

/-- The centered vectors sum to zero in every coordinate. -/
theorem sum_centered_eq_zero {N : ℕ} {G : Type*} (hN : 1 ≤ N)
    (x : Fin N → (G → ℝ)) (g : G) :
    ∑ k : Fin N, centered x k g = 0 := by
  have hN0 : (N : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  simp only [centered, sampleMean, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hN0]
  ring

/-- The sum of centered vectors excluding sample `i` equals `-d i`. -/
theorem sum_erase_centered {N : ℕ} {G : Type*} (hN : 1 ≤ N)
    (x : Fin N → (G → ℝ)) (i : Fin N) (g : G) :
    ∑ k ∈ Finset.univ.erase i, centered x k g = -centered x i g := by
  have hsum := sum_centered_eq_zero hN x g
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hsum
  linarith

/-- Leave-one-out mean shift: `looMean x i g = sampleMean x g - d i g / (N - 1)`. -/
theorem looMean_eq {N : ℕ} {G : Type*} (hN : 2 ≤ N)
    (x : Fin N → (G → ℝ)) (i : Fin N) (g : G) :
    looMean x i g = sampleMean x g - centered x i g / ((N : ℝ) - 1) := by
  have hN_ge : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN0 : (N : ℝ) ≠ 0 := by linarith
  have hN1 : (N : ℝ) - 1 ≠ 0 := by linarith
  have hsplit : ∑ k ∈ Finset.univ.erase i, x k g = (∑ k : Fin N, x k g) - x i g := by
    have h := Finset.add_sum_erase Finset.univ (fun k => x k g) (Finset.mem_univ i)
    linarith
  have hmean_sum : ∑ k : Fin N, x k g = (N : ℝ) * sampleMean x g := by
    simp only [sampleMean]
    field_simp [hN0]
  simp only [looMean, centered]
  rw [hsplit, hmean_sum]
  field_simp [hN1]
  ring

/-- Deviation from the leave-one-out mean expressed in terms of centered vectors. -/
theorem sub_looMean_eq {N : ℕ} {G : Type*} (hN : 2 ≤ N)
    (x : Fin N → (G → ℝ)) (i k : Fin N) (g : G) :
    x k g - looMean x i g = centered x k g + centered x i g / ((N : ℝ) - 1) := by
  rw [looMean_eq hN x i g]
  simp only [centered]
  ring

/-- Entrywise leave-one-out covariance identity:
`(N - 2) * S' i g h = (N - 1) * S g h - (N / (N - 1)) * (d i g * d i h)`. -/
theorem looCov_identity_entry {N : ℕ} {G : Type*} (hN : 3 ≤ N)
    (x : Fin N → (G → ℝ)) (i : Fin N) (g h : G) :
    ((N : ℝ) - 2) * looCov x i g h =
      ((N : ℝ) - 1) * sampleCov x g h -
        ((N : ℝ) / ((N : ℝ) - 1)) * outerProd (centered x i) g h := by
  have hN_ge : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN1 : (N : ℝ) - 1 ≠ 0 := by linarith
  have hN2 : (N : ℝ) - 2 ≠ 0 := by linarith
  have hS : ((N : ℝ) - 1) * sampleCov x g h =
      ∑ k : Fin N, centered x k g * centered x k h := by
    simp only [sampleCov, Matrix.of_apply]
    field_simp [hN1]
  have hS' : ((N : ℝ) - 2) * looCov x i g h =
      ∑ k ∈ Finset.univ.erase i, (x k g - looMean x i g) * (x k h - looMean x i h) := by
    simp only [looCov, Matrix.of_apply]
    field_simp [hN2]
  rw [hS', hS]
  have hterm :
      ∑ k ∈ Finset.univ.erase i, (x k g - looMean x i g) * (x k h - looMean x i h) =
        (∑ k ∈ Finset.univ.erase i, centered x k g * centered x k h) +
        (centered x i h / ((N : ℝ) - 1)) * (∑ k ∈ Finset.univ.erase i, centered x k g) +
        (centered x i g / ((N : ℝ) - 1)) * (∑ k ∈ Finset.univ.erase i, centered x k h) +
        ∑ _k ∈ Finset.univ.erase i,
          (centered x i g / ((N : ℝ) - 1)) * (centered x i h / ((N : ℝ) - 1)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [sub_looMean_eq (by omega) x i k g, sub_looMean_eq (by omega) x i k h]
    ring
  rw [hterm]
  have hsum_prod :
      ∑ k ∈ Finset.univ.erase i, centered x k g * centered x k h =
        (∑ k : Fin N, centered x k g * centered x k h) - centered x i g * centered x i h := by
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun k => centered x k g * centered x k h) (Finset.mem_univ i)
    linarith
  have hcard : ((Finset.univ.erase i).card : ℝ) = (N : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    have h1 : 1 ≤ N := by omega
    rw [Nat.cast_sub h1, Nat.cast_one]
  rw [hsum_prod, sum_erase_centered (by omega) x i g, sum_erase_centered (by omega) x i h,
    Finset.sum_const, nsmul_eq_mul, hcard, outerProd_apply]
  field_simp [hN1]
  ring

/-- Matrix form of the leave-one-out covariance identity:
`(N - 2) • S' i = (N - 1) • S - (N / (N - 1)) • (d i ⊗ d i)`. -/
theorem looCov_identity {N : ℕ} {G : Type*} (hN : 3 ≤ N)
    (x : Fin N → (G → ℝ)) (i : Fin N) :
    ((N : ℝ) - 2) • looCov x i =
      ((N : ℝ) - 1) • sampleCov x -
        ((N : ℝ) / ((N : ℝ) - 1)) • outerProd (centered x i) := by
  ext g h
  simpa only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul] using
    looCov_identity_entry hN x i g h

/-! ### Item 2: Weighted per-sample estimate decomposition -/

/-- Per-sample covariance estimate combining sample `i`'s outer product `d i ⊗ d i` with
the leave-one-out covariance `S' i` using weight `δ`. -/
def sampleEst {N : ℕ} {G : Type*} (x : Fin N → (G → ℝ)) (δ : ℝ) (i : Fin N) :
    Matrix G G ℝ :=
  δ • outerProd (centered x i) + (1 - δ) • looCov x i

/-- Coefficient of the pooled sample covariance `S` in the decomposition of `sampleEst`. -/
def pooledCoeff (N : ℕ) (δ : ℝ) : ℝ :=
  (1 - δ) * ((N : ℝ) - 1) / ((N : ℝ) - 2)

/-- Coefficient of the rank-one outer product `d i ⊗ d i` in the decomposition of `sampleEst`. -/
def sampleCoeff (N : ℕ) (δ : ℝ) : ℝ :=
  δ - (1 - δ) * (N : ℝ) / (((N : ℝ) - 1) * ((N : ℝ) - 2))

/-- Entrywise decomposition of `sampleEst x δ i` into pooled covariance plus rank-one update. -/
theorem sampleEst_eq_decomp_entry {N : ℕ} {G : Type*} (hN : 3 ≤ N)
    (x : Fin N → (G → ℝ)) (δ : ℝ) (i : Fin N) (g h : G) :
    sampleEst x δ i g h =
      pooledCoeff N δ * sampleCov x g h +
        sampleCoeff N δ * outerProd (centered x i) g h := by
  have hN_ge : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN1 : (N : ℝ) - 1 ≠ 0 := by linarith
  have hN2 : (N : ℝ) - 2 ≠ 0 := by linarith
  have hloo := looCov_identity_entry hN x i g h
  have hS' : looCov x i g h =
      (((N : ℝ) - 1) * sampleCov x g h -
        ((N : ℝ) / ((N : ℝ) - 1)) * outerProd (centered x i) g h) / ((N : ℝ) - 2) := by
    rw [eq_div_iff hN2]
    linarith
  simp only [sampleEst, pooledCoeff, sampleCoeff, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hS']
  field_simp [hN1, hN2]
  ring

/-- Matrix decomposition:
`sampleEst x δ i = pooledCoeff N δ • S + sampleCoeff N δ • (d i ⊗ d i)`. -/
theorem sampleEst_eq_decomp {N : ℕ} {G : Type*} (hN : 3 ≤ N)
    (x : Fin N → (G → ℝ)) (δ : ℝ) (i : Fin N) :
    sampleEst x δ i =
      pooledCoeff N δ • sampleCov x +
        sampleCoeff N δ • outerProd (centered x i) := by
  ext g h
  simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using
    sampleEst_eq_decomp_entry hN x δ i g h

/-! ### Item 3: Pairwise differences between per-sample estimates -/

/-- Pairwise difference between two samples' estimates with the same weight `δ`:
the pooled covariance term cancels identically, leaving
`sampleCoeff N δ • (d i ⊗ d i - d j ⊗ d j)`. -/
theorem sampleEst_sub_eq {N : ℕ} {G : Type*} (hN : 3 ≤ N)
    (x : Fin N → (G → ℝ)) (δ : ℝ) (i j : Fin N) :
    sampleEst x δ i - sampleEst x δ j =
      sampleCoeff N δ • (outerProd (centered x i) - outerProd (centered x j)) := by
  rw [sampleEst_eq_decomp hN x δ i, sampleEst_eq_decomp hN x δ j, smul_sub]
  abel

/-- Entrywise pairwise difference: the `(g, h)` entry of `est δ i - est δ j` depends
only on `d i g * d i h - d j g * d j h`. -/
theorem sampleEst_sub_entry {N : ℕ} {G : Type*} (hN : 3 ≤ N)
    (x : Fin N → (G → ℝ)) (δ : ℝ) (i j : Fin N) (g h : G) :
    (sampleEst x δ i - sampleEst x δ j) g h =
      sampleCoeff N δ * (centered x i g * centered x i h - centered x j g * centered x j h) := by
  rw [sampleEst_sub_eq hN x δ i j]
  simp only [Matrix.smul_apply, Matrix.sub_apply, outerProd_apply, smul_eq_mul]

/-- Auxiliary rank bound: if every column of `A` lies in a submodule `W`, then
`A.rank ≤ finrank ℝ W`. -/
theorem rank_le_finrank_of_cols_mem {G : Type*} [Fintype G]
    (A : Matrix G G ℝ) (W : Submodule ℝ (G → ℝ)) (hW : ∀ h : G, A.col h ∈ W) :
    A.rank ≤ Module.finrank ℝ W := by
  rw [Matrix.rank_eq_finrank_span_cols]
  refine Submodule.finrank_mono ?_
  rw [Submodule.span_le]
  rintro _ ⟨h, rfl⟩
  exact hW h

/-- For any two samples `i, j` and shared weight `δ`, the difference matrix
`sampleEst x δ i - sampleEst x δ j` has rank at most `2`. -/
theorem rank_sampleEst_sub_le_two {N : ℕ} {G : Type*} [Fintype G] (hN : 3 ≤ N)
    (x : Fin N → (G → ℝ)) (δ : ℝ) (i j : Fin N) :
    (sampleEst x δ i - sampleEst x δ j).rank ≤ 2 := by
  classical
  let s : Finset (G → ℝ) := {centered x i, centered x j}
  have hcols : ∀ h : G,
      (sampleEst x δ i - sampleEst x δ j).col h ∈ Submodule.span ℝ (s : Set (G → ℝ)) := by
    intro h
    have hcol_eq :
        (sampleEst x δ i - sampleEst x δ j).col h =
          (sampleCoeff N δ * centered x i h) • centered x i -
            (sampleCoeff N δ * centered x j h) • centered x j := by
      ext g
      simp only [Matrix.col_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [sampleEst_sub_entry hN x δ i j g h]
      ring
    rw [hcol_eq]
    refine Submodule.sub_mem _ ?_ ?_
    · refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      simp [s]
    · refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      simp [s]
  calc (sampleEst x δ i - sampleEst x δ j).rank
      ≤ Module.finrank ℝ (Submodule.span ℝ (s : Set (G → ℝ))) :=
        rank_le_finrank_of_cols_mem _ _ hcols
    _ ≤ s.card := finrank_span_finset_le_card s
    _ ≤ 2 := Finset.card_le_two

end Unification.StatAudit
end
