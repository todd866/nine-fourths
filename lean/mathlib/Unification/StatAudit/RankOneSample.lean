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

/-! ### Item 4: Blind spot for distinguishing underlying sample covariances -/

/-- A finite data-generating description for `N` samples in `G → ℝ` together with a realized
dataset. Each sample `i` has an underlying discrete probability law `pmf i` on `Ω` whose
realized outcome `realized i` occurs with strictly positive probability. -/
structure SampleSystem (N : ℕ) (G Ω : Type*) [Fintype Ω] where
  /-- Coordinate vector assigned to each elementary outcome. -/
  outcome : Ω → (G → ℝ)
  /-- Underlying probability mass function for each sample `i`. -/
  pmf : Fin N → Ω → ℝ
  /-- Every probability mass is nonnegative. -/
  pmf_nonneg : ∀ i ω, 0 ≤ pmf i ω
  /-- Each sample's probability mass sums to one. -/
  pmf_sum_one : ∀ i, ∑ ω : Ω, pmf i ω = 1
  /-- Realized elementary outcome for each sample `i`. -/
  realized : Fin N → Ω
  /-- Every realized sample has strictly positive probability under its generating law. -/
  realized_pos : ∀ i, 0 < pmf i (realized i)

/-- Realized sample vectors `x i = outcome (realized i)` produced by a `SampleSystem`. -/
def obs {N : ℕ} {G Ω : Type*} [Fintype Ω] (s : SampleSystem N G Ω) : Fin N → (G → ℝ) :=
  fun i => s.outcome (s.realized i)

/-- Family of per-sample covariance estimates `{est δ i}` at weight `δ` evaluated on the
realized samples of `s`. -/
def sampleEstFamily {N : ℕ} {G Ω : Type*} [Fintype Ω] (δ : ℝ)
    (s : SampleSystem N G Ω) : Fin N → Matrix G G ℝ :=
  fun i => sampleEst (obs s) δ i

/-- Entire parameterized family `(δ, i) ↦ est δ i` across all weights `δ : ℝ`. -/
def allSampleEstFamilies {N : ℕ} {G Ω : Type*} [Fintype Ω]
    (s : SampleSystem N G Ω) : ℝ → Fin N → Matrix G G ℝ :=
  fun δ i => sampleEst (obs s) δ i

/-- True underlying mean vector of sample `i` under its generating law `s.pmf i`. -/
def trueMean {N : ℕ} {G Ω : Type*} [Fintype Ω]
    (s : SampleSystem N G Ω) (i : Fin N) : G → ℝ :=
  fun g => ∑ ω : Ω, s.pmf i ω * s.outcome ω g

/-- True underlying covariance matrix of sample `i` under its generating law `s.pmf i`. -/
def trueCov {N : ℕ} {G Ω : Type*} [Fintype Ω]
    (s : SampleSystem N G Ω) (i : Fin N) : Matrix G G ℝ :=
  Matrix.of fun g h =>
    ∑ ω : Ω, s.pmf i ω * (s.outcome ω g - trueMean s i g) * (s.outcome ω h - trueMean s i h)

/-- Property: at least two samples have different underlying covariances. -/
def HasDifferentUnderlyingCov {N : ℕ} {G Ω : Type*} [Fintype Ω]
    (s : SampleSystem N G Ω) : Prop :=
  ∃ i j : Fin N, trueCov s i ≠ trueCov s j

/-- Property: all samples share one common underlying covariance matrix. -/
def SharedUnderlyingCov {N : ℕ} {G Ω : Type*} [Fintype Ω]
    (s : SampleSystem N G Ω) : Prop :=
  ∀ i j : Fin N, trueCov s i = trueCov s j

/-- Sign encoding `true ↦ +1`, `false ↦ -1`. -/
def signVal (b : Bool) : ℝ :=
  if b then 1 else -1

/-- Four-point outcome map on `{-1, +1}^2` indexed by `Bool × Bool`. -/
def twoCoordOutcome (ω : Bool × Bool) : Fin 2 → ℝ :=
  fun g => if g = 0 then signVal ω.1 else signVal ω.2

/-- Uniform uncorrelated law on `{-1, +1}^2` (probability `1 / 4` on each corner). -/
def indPmf (_ : Bool × Bool) : ℝ := (1 : ℝ) / 4

/-- Positively correlated law on `{-1, +1}^2` (probability `3 / 8` on diagonal corners,
`1 / 8` on off-diagonal corners). -/
def corrPmf (ω : Bool × Bool) : ℝ :=
  if ω.1 = ω.2 then (3 : ℝ) / 8 else (1 : ℝ) / 8

/-- Shared realized sequence of `N ≥ 3` outcomes in `{-1, +1}^2`:
sample `0` is `(+1, +1)`, sample `1` is `(+1, -1)`, and all remaining samples are `(-1, -1)`. -/
def witnessRealized (N : ℕ) (hN : 3 ≤ N) (i : Fin N) : Bool × Bool :=
  if i = ⟨0, by omega⟩ then (true, true)
  else if i = ⟨1, by omega⟩ then (true, false)
  else (false, false)

theorem indPmf_sum_one : ∑ ω : Bool × Bool, indPmf ω = 1 := by
  simp [indPmf]

theorem corrPmf_sum_one : ∑ ω : Bool × Bool, corrPmf ω = 1 := by
  simp [corrPmf, Fintype.sum_prod_type]
  norm_num

/-- Witness where all `N` samples share the same uncorrelated underlying law `indPmf`. -/
def sharedCovSystem (N : ℕ) (hN : 3 ≤ N) : SampleSystem N (Fin 2) (Bool × Bool) where
  outcome := twoCoordOutcome
  pmf := fun _ => indPmf
  pmf_nonneg := fun _ _ => by norm_num [indPmf]
  pmf_sum_one := fun _ => indPmf_sum_one
  realized := witnessRealized N hN
  realized_pos := fun _ => by norm_num [indPmf]

/-- Witness where sample `0` has correlated underlying law `corrPmf` (off-diagonal covariance `1 / 2`)
while all other samples have uncorrelated underlying law `indPmf` (off-diagonal covariance `0`),
producing the exact same realized samples as `sharedCovSystem`. -/
def varyingCovSystem (N : ℕ) (hN : 3 ≤ N) : SampleSystem N (Fin 2) (Bool × Bool) where
  outcome := twoCoordOutcome
  pmf := fun i => if i = ⟨0, by omega⟩ then corrPmf else indPmf
  pmf_nonneg := fun i ω => by
    by_cases hi : i = ⟨0, by omega⟩
    · simp only [hi, ↓reduceIte, corrPmf]
      split_ifs <;> norm_num
    · simp only [hi, ↓reduceIte, indPmf]
      norm_num
  pmf_sum_one := fun i => by
    by_cases hi : i = ⟨0, by omega⟩
    · simp only [hi, ↓reduceIte]
      exact corrPmf_sum_one
    · simp only [hi, ↓reduceIte]
      exact indPmf_sum_one
  realized := witnessRealized N hN
  realized_pos := fun i => by
    by_cases hi : i = ⟨0, by omega⟩
    · simp only [hi, ↓reduceIte, corrPmf]
      split_ifs <;> norm_num
    · simp only [hi, ↓reduceIte, indPmf]
      norm_num

theorem witness_same_obs {N : ℕ} (hN : 3 ≤ N) :
    obs (varyingCovSystem N hN) = obs (sharedCovSystem N hN) := rfl

theorem witness_same_sampleEstFamily {N : ℕ} (hN : 3 ≤ N) (δ : ℝ) :
    sampleEstFamily δ (varyingCovSystem N hN) = sampleEstFamily δ (sharedCovSystem N hN) := rfl

theorem witness_same_allSampleEstFamilies {N : ℕ} (hN : 3 ≤ N) :
    allSampleEstFamilies (varyingCovSystem N hN) = allSampleEstFamilies (sharedCovSystem N hN) :=
  rfl

theorem indPmf_mean_zero (g : Fin 2) :
    ∑ ω : Bool × Bool, indPmf ω * twoCoordOutcome ω g = 0 := by
  fin_cases g <;> simp [indPmf, twoCoordOutcome, signVal, Fintype.sum_prod_type]

theorem corrPmf_mean_zero (g : Fin 2) :
    ∑ ω : Bool × Bool, corrPmf ω * twoCoordOutcome ω g = 0 := by
  fin_cases g
  · simp [corrPmf, twoCoordOutcome, signVal, Fintype.sum_prod_type]
    norm_num
  · simp [corrPmf, twoCoordOutcome, signVal, Fintype.sum_prod_type]

theorem indPmf_cov_01 :
    ∑ ω : Bool × Bool, indPmf ω * twoCoordOutcome ω 0 * twoCoordOutcome ω 1 = 0 := by
  simp [indPmf, twoCoordOutcome, signVal, Fintype.sum_prod_type]

theorem corrPmf_cov_01 :
    ∑ ω : Bool × Bool, corrPmf ω * twoCoordOutcome ω 0 * twoCoordOutcome ω 1 = 1 / 2 := by
  simp [corrPmf, twoCoordOutcome, signVal, Fintype.sum_prod_type]
  norm_num

theorem sharedCovSystem_shared {N : ℕ} (hN : 3 ≤ N) :
    SharedUnderlyingCov (sharedCovSystem N hN) := by
  intro i j
  rfl

theorem sharedCovSystem_not_different {N : ℕ} (hN : 3 ≤ N) :
    ¬ HasDifferentUnderlyingCov (sharedCovSystem N hN) := by
  rintro ⟨i, j, hne⟩
  exact hne (sharedCovSystem_shared hN i j)

theorem varyingCovSystem_cov_0_1_ne {N : ℕ} (hN : 3 ≤ N) :
    trueCov (varyingCovSystem N hN) ⟨0, by omega⟩ ≠
      trueCov (varyingCovSystem N hN) ⟨1, by omega⟩ := by
  intro heq
  have hentry :
      trueCov (varyingCovSystem N hN) ⟨0, by omega⟩ 0 1 =
        trueCov (varyingCovSystem N hN) ⟨1, by omega⟩ 0 1 := by
    rw [heq]
  have h10 : (⟨1, by omega⟩ : Fin N) ≠ ⟨0, by omega⟩ := by
    intro h
    exact absurd (congrArg Fin.val h) (by norm_num)
  have hm0 : ∀ g : Fin 2, trueMean (varyingCovSystem N hN) ⟨0, by omega⟩ g = 0 := by
    intro g
    simpa [trueMean, varyingCovSystem] using corrPmf_mean_zero g
  have hm1 : ∀ g : Fin 2, trueMean (varyingCovSystem N hN) ⟨1, by omega⟩ g = 0 := by
    intro g
    simpa [trueMean, varyingCovSystem, h10] using indPmf_mean_zero g
  have hc0 : trueCov (varyingCovSystem N hN) ⟨0, by omega⟩ 0 1 = 1 / 2 := by
    simp only [trueCov, Matrix.of_apply, hm0, sub_zero]
    simpa [varyingCovSystem] using corrPmf_cov_01
  have hc1 : trueCov (varyingCovSystem N hN) ⟨1, by omega⟩ 0 1 = 0 := by
    simp only [trueCov, Matrix.of_apply, hm1, sub_zero]
    simpa [varyingCovSystem, h10] using indPmf_cov_01
  linarith

theorem varyingCovSystem_different {N : ℕ} (hN : 3 ≤ N) :
    HasDifferentUnderlyingCov (varyingCovSystem N hN) :=
  ⟨⟨0, by omega⟩, ⟨1, by omega⟩, varyingCovSystem_cov_0_1_ne hN⟩

theorem varyingCovSystem_not_shared {N : ℕ} (hN : 3 ≤ N) :
    ¬ SharedUnderlyingCov (varyingCovSystem N hN) := by
  intro hsh
  exact varyingCovSystem_cov_0_1_ne hN (hsh ⟨0, by omega⟩ ⟨1, by omega⟩)

/-- Even on `sharedCovSystem`, where all samples share one common underlying covariance,
the per-sample estimates for samples `0` and `1` are distinct whenever `sampleCoeff N δ ≠ 0`. -/
theorem sharedCovSystem_estimates_differ {N : ℕ} (hN : 3 ≤ N) (δ : ℝ)
    (hb : sampleCoeff N δ ≠ 0) :
    sampleEst (obs (sharedCovSystem N hN)) δ ⟨0, by omega⟩ ≠
      sampleEst (obs (sharedCovSystem N hN)) δ ⟨1, by omega⟩ := by
  let x := obs (sharedCovSystem N hN)
  let i0 : Fin N := ⟨0, by omega⟩
  let i1 : Fin N := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by
    intro h
    exact absurd (congrArg Fin.val h) (by norm_num)
  have hi1_mem : i1 ∈ (Finset.univ : Finset (Fin N)).erase i0 :=
    Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i1⟩
  have hN_ge : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN0 : (N : ℝ) ≠ 0 := by linarith
  have hcard_rest : (((Finset.univ.erase i0).erase i1).card : ℝ) = (N : ℝ) - 2 := by
    rw [Finset.card_erase_of_mem hi1_mem, Finset.card_erase_of_mem (Finset.mem_univ i0),
      Finset.card_univ, Fintype.card_fin]
    have h2 : 2 ≤ N := by omega
    have h1 : 1 ≤ N := by omega
    have hsub : N - 1 - 1 = N - 2 := by omega
    rw [hsub, Nat.cast_sub h2, Nat.cast_ofNat]
  have hx00 : x i0 0 = 1 := by simp [x, obs, sharedCovSystem, witnessRealized, twoCoordOutcome, signVal, i0]
  have hx01 : x i0 1 = 1 := by simp [x, obs, sharedCovSystem, witnessRealized, twoCoordOutcome, signVal, i0]
  have hx10 : x i1 0 = 1 := by
    simp [x, obs, sharedCovSystem, witnessRealized, twoCoordOutcome, signVal, i0, i1, h01.symm]
  have hx11 : x i1 1 = -1 := by
    simp [x, obs, sharedCovSystem, witnessRealized, twoCoordOutcome, signVal, i0, i1, h01.symm]
  have hsum0 : ∑ k : Fin N, x k 0 = 4 - (N : ℝ) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
      ← Finset.add_sum_erase _ _ hi1_mem]
    have hrest : ∑ k ∈ (Finset.univ.erase i0).erase i1, x k 0 =
        ∑ _k ∈ (Finset.univ.erase i0).erase i1, (-1 : ℝ) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk1 : k ≠ i1 := (Finset.mem_erase.mp hk).1
      have hk0 : k ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [x, obs, sharedCovSystem, witnessRealized, twoCoordOutcome, signVal, i0, i1, hk0, hk1]
    rw [hrest, Finset.sum_const, nsmul_eq_mul, hcard_rest, hx00, hx10]
    ring
  have hsum1 : ∑ k : Fin N, x k 1 = 2 - (N : ℝ) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
      ← Finset.add_sum_erase _ _ hi1_mem]
    have hrest : ∑ k ∈ (Finset.univ.erase i0).erase i1, x k 1 =
        ∑ _k ∈ (Finset.univ.erase i0).erase i1, (-1 : ℝ) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk1 : k ≠ i1 := (Finset.mem_erase.mp hk).1
      have hk0 : k ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [x, obs, sharedCovSystem, witnessRealized, twoCoordOutcome, signVal, i0, i1, hk0, hk1]
    rw [hrest, Finset.sum_const, nsmul_eq_mul, hcard_rest, hx01, hx11]
    ring
  have hdiff_outer :
      centered x i0 0 * centered x i0 1 - centered x i1 0 * centered x i1 1 =
        4 * ((N : ℝ) - 2) / (N : ℝ) := by
    simp only [centered, sampleMean, hx00, hx01, hx10, hx11, hsum0, hsum1]
    field_simp [hN0]
    ring
  intro heq
  have heq' : sampleEst x δ i0 = sampleEst x δ i1 := heq
  have hsub0 : (sampleEst x δ i0 - sampleEst x δ i1) 0 1 = 0 := by
    rw [heq', sub_self]
    rfl
  rw [sampleEst_sub_entry hN x δ i0 i1 0 1, hdiff_outer] at hsub0
  have hpos : (0 : ℝ) < 4 * ((N : ℝ) - 2) / (N : ℝ) := by
    apply div_pos <;> linarith
  have hmul := mul_eq_zero.mp hsub0
  rcases hmul with h | h
  · exact hb h
  · linarith

/-- Blind spot: for any `N ≥ 3` and weight `δ`, the family of per-sample covariance estimates
`{est δ i}` cannot decide whether two samples have different underlying covariances. -/
theorem rankOneSample_blindSpot {N : ℕ} (hN : 3 ≤ N) (δ : ℝ) :
    BlindSpot
      (sampleEstFamily (N := N) (G := Fin 2) (Ω := Bool × Bool) δ)
      HasDifferentUnderlyingCov :=
  BlindSpot.ofPair
    (varyingCovSystem N hN)
    (sharedCovSystem N hN)
    (witness_same_sampleEstFamily hN δ)
    (varyingCovSystem_different hN)
    (sharedCovSystem_not_different hN)

/-- Blind spot (complementary form): `{est δ i}` cannot decide whether all samples share a
single underlying covariance matrix. -/
theorem rankOneSample_sharedCov_blindSpot {N : ℕ} (hN : 3 ≤ N) (δ : ℝ) :
    BlindSpot
      (sampleEstFamily (N := N) (G := Fin 2) (Ω := Bool × Bool) δ)
      SharedUnderlyingCov :=
  BlindSpot.ofPair
    (sharedCovSystem N hN)
    (varyingCovSystem N hN)
    (witness_same_sampleEstFamily hN δ).symm
    (sharedCovSystem_shared hN)
    (varyingCovSystem_not_shared hN)

/-- Stronger blind spot: even observing the full parameterized family `(δ, i) ↦ est δ i`
across every weight `δ : ℝ` simultaneously cannot decide whether samples have different
underlying covariances. -/
theorem rankOneSample_allWeights_blindSpot {N : ℕ} (hN : 3 ≤ N) :
    BlindSpot
      (allSampleEstFamilies (N := N) (G := Fin 2) (Ω := Bool × Bool))
      HasDifferentUnderlyingCov :=
  BlindSpot.ofPair
    (varyingCovSystem N hN)
    (sharedCovSystem N hN)
    (witness_same_allSampleEstFamilies hN)
    (varyingCovSystem_different hN)
    (sharedCovSystem_not_different hN)

/-- Corollary: no predicate on the family of per-sample estimates `{est δ i}` decides
whether two samples have different underlying covariances. -/
theorem rankOneSample_not_decidable {N : ℕ} (hN : 3 ≤ N) (δ : ℝ) :
    ¬ ∃ g : (Fin N → Matrix (Fin 2) (Fin 2) ℝ) → Prop,
      ∀ s : SampleSystem N (Fin 2) (Bool × Bool),
        g (sampleEstFamily δ s) ↔ HasDifferentUnderlyingCov s :=
  (rankOneSample_blindSpot hN δ).not_decidable_by_stat

/-! ### Item 5: Rank bounds and singularity when coordinates are at least sample size -/

/-- After subtracting the scaled pooled covariance `pooledCoeff N δ • S`, the remaining
sample-specific term `sampleEst x δ i - pooledCoeff N δ • S` has rank at most `1`. -/
theorem rank_sampleEst_sub_pooled_le_one {N : ℕ} {G : Type*} [Fintype G] (hN : 3 ≤ N)
    (x : Fin N → (G → ℝ)) (δ : ℝ) (i : Fin N) :
    (sampleEst x δ i - pooledCoeff N δ • sampleCov x).rank ≤ 1 := by
  have hsub :
      sampleEst x δ i - pooledCoeff N δ • sampleCov x =
        Matrix.vecMulVec (sampleCoeff N δ • centered x i) (centered x i) := by
    rw [sampleEst_eq_decomp hN x δ i, add_sub_cancel_left]
    ext g h
    simp [outerProd, Matrix.vecMulVec_apply, smul_eq_mul, mul_assoc]
  rw [hsub]
  exact Matrix.rank_vecMulVec_le _ _

/-- Every per-sample covariance estimate `sampleEst x δ i` has rank at most `N - 1`
(for any real weight `δ`, and in particular for `0 ≤ δ ≤ 1`), because all columns lie in
the span of the `N` centered vectors `d k`, which satisfy `∑ k, d k = 0`. -/
theorem rank_sampleEst_le {N : ℕ} {G : Type*} [Fintype G] (hN : 3 ≤ N)
    (x : Fin N → (G → ℝ)) (δ : ℝ) (i : Fin N) :
    (sampleEst x δ i).rank ≤ N - 1 := by
  classical
  let k0 : Fin N := ⟨0, by omega⟩
  let s : Finset (G → ℝ) := (Finset.univ.erase k0).image (centered x)
  have hmem : ∀ k : Fin N, centered x k ∈ Submodule.span ℝ (s : Set (G → ℝ)) := by
    intro k
    by_cases hk : k = k0
    · rw [hk]
      have hneg : centered x k0 = - ∑ j ∈ Finset.univ.erase k0, centered x j := by
        ext g
        simp only [Pi.neg_apply, Finset.sum_apply]
        linarith [sum_erase_centered (by omega) x k0 g]
      rw [hneg]
      refine Submodule.neg_mem _ (Submodule.sum_mem _ fun j hj => Submodule.subset_span ?_)
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem (centered x) hj)
    · refine Submodule.subset_span (Finset.mem_coe.mpr ?_)
      exact Finset.mem_image_of_mem (centered x) (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)
  have hcols : ∀ h : G, (sampleEst x δ i).col h ∈ Submodule.span ℝ (s : Set (G → ℝ)) := by
    intro h
    have hcol_eq :
        (sampleEst x δ i).col h =
          (∑ k : Fin N, (pooledCoeff N δ * ((N : ℝ) - 1)⁻¹ * centered x k h) • centered x k) +
            (sampleCoeff N δ * centered x i h) • centered x i := by
      ext g
      simp only [Matrix.col_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [sampleEst_eq_decomp_entry hN x δ i g h]
      simp only [sampleCov, Matrix.of_apply, outerProd_apply]
      rw [Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun k _ => by ring
      · ring
    rw [hcol_eq]
    refine Submodule.add_mem _ ?_ ?_
    · exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hmem k)
    · exact Submodule.smul_mem _ _ (hmem i)
  calc (sampleEst x δ i).rank
      ≤ Module.finrank ℝ (Submodule.span ℝ (s : Set (G → ℝ))) :=
        rank_le_finrank_of_cols_mem _ _ hcols
    _ ≤ s.card := finrank_span_finset_le_card s
    _ ≤ (Finset.univ.erase k0).card := Finset.card_image_le
    _ = N - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ k0), Finset.card_univ, Fintype.card_fin]

/-- Whenever the number of coordinates is at least the sample size (`N ≤ Fintype.card G`),
every per-sample covariance estimate `sampleEst x δ i` is singular (`det = 0`). -/
theorem det_sampleEst_eq_zero {N : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
    (hN : 3 ≤ N) (hG : N ≤ Fintype.card G)
    (x : Fin N → (G → ℝ)) (δ : ℝ) (i : Fin N) :
    (sampleEst x δ i).det = 0 := by
  by_contra hdet
  have hfull : (sampleEst x δ i).rank = Fintype.card G :=
    Matrix.rank_of_det_ne_zero hdet
  have hle := rank_sampleEst_le hN x δ i
  omega

/-- Whenever `N ≤ Fintype.card G`, `sampleEst x δ i` is not invertible (`¬ IsUnit`). -/
theorem not_isUnit_sampleEst {N : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
    (hN : 3 ≤ N) (hG : N ≤ Fintype.card G)
    (x : Fin N → (G → ℝ)) (δ : ℝ) (i : Fin N) :
    ¬ IsUnit (sampleEst x δ i) := by
  intro hu
  have hfull : (sampleEst x δ i).rank = Fintype.card G :=
    Matrix.rank_of_isUnit _ hu
  have hle := rank_sampleEst_le hN x δ i
  omega

end Unification.StatAudit
end
