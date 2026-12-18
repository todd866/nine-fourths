/-
Vendored unchanged from google-deepmind/formal-papers (PaperLib), Apache License 2.0,
path `PaperLib/Analysis/AlmostPeriodic/Basic.lean`, retrieved 2026-12-10.
No changes were needed to build it here.
-/
/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.Instances.NNReal.Lemmas

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.LeftRight
import Mathlib.Topology.UniformSpace.Compact

/-!
# Bohr Almost Periodic and Asymptotically Almost Periodic Functions on Metric Spaces

Foundational theory of relatively dense subsets of `ℝ` and `ℝ≥0`, translation and restriction
operators on `BoundedContinuousFunction`, Bohr almost periodic functions `ℝ → X`, and
asymptotically almost periodic functions `ℝ≥0 → X` taking values in a metric (or pseudometric)
space `X`, together with periodic extensions of eventually periodic functions on `ℝ≥0`.

## Main declarations

* **Relative density**: `IsRelativelyDense`, `IsRelativelyDenseNonneg`, `isRelativelyDense_univ`,
  `isRelativelyDenseNonneg_univ`, `IsRelativelyDense.mono`, `IsRelativelyDenseNonneg.mono`,
  `isRelativelyDense_zsmul`, `isRelativelyDenseNonneg_nsmul`, `IsRelativelyDenseNonneg.union_neg`.
* **Bounded continuous function shifts and restriction**: `BoundedContinuousFunction.shift`,
  `BoundedContinuousFunction.shiftNonneg`, `BoundedContinuousFunction.restrictNonneg`,
  `BoundedContinuousFunction.dist_shift`, `BoundedContinuousFunction.dist_shift_neg`,
  `BoundedContinuousFunction.lipschitzWith_shift`,
  `BoundedContinuousFunction.lipschitzWith_shiftNonneg`,
  `BoundedContinuousFunction.lipschitzWith_restrictNonneg`,
  `BoundedContinuousFunction.continuous_shift_of_uniformContinuous`,
  `BoundedContinuousFunction.continuous_shiftNonneg_of_uniformContinuous`,
  `BoundedContinuousFunction.isCompact_range_shift_of_periodic`.
* **Bohr almost periodic functions**: `almostPeriods`, `mem_almostPeriods_iff_sSup`,
  `mem_almostPeriods_coe_iff`, `IsAlmostPeriodic`, `IsAlmostPeriodic.uniformContinuous`,
  `IsAlmostPeriodic.totallyBounded_range`, `IsAlmostPeriodic.bddAbove_range_dist`,
  `IsAlmostPeriodic.toBoundedContinuousFunction`, `IsAlmostPeriodic.comp_add_right`,
  `IsAlmostPeriodic.of_tendstoUniformly`, `IsAlmostPeriodic.exists_mem_almostPeriods_ge`,
  `IsAlmostPeriodic.exists_seq_tendsto_atTop`, `IsAlmostPeriodic.exists_seq_tendstoUniformly`,
  `Function.Periodic.isAlmostPeriodic`.
* **Asymptotically almost periodic functions and periodic extensions**:
  `IsAsymptoticallyAlmostPeriodic`, `IsAsymptoticallyAlmostPeriodic.uniformContinuous`,
  `IsAsymptoticallyAlmostPeriodic.bddAbove_range_dist`,
  `IsAsymptoticallyAlmostPeriodic.toBoundedContinuousFunction`,
  `IsAlmostPeriodic.restrictNonneg_isAsymptoticallyAlmostPeriodic`, `periodicExtension`,
  `periodicExtension_periodic`, `periodicExtension_eq_of_le`, `periodicExtension_unique`,
  `periodicExtension_continuous`, `periodicExtension_isAlmostPeriodic`,
  `isAsymptoticallyAlmostPeriodic_of_eventually_periodic`.
-/

@[expose] public section

open Filter Metric Set Topology

open scoped BoundedContinuousFunction NNReal

/-! ### 1. Relative Density on `ℝ` and `ℝ≥0` -/

section RelativeDensity

/-- A subset `D ⊆ ℝ` is **relatively dense** if there exists `ℓ > 0` such that every closed
interval `[α, α + ℓ]` meets `D`. -/
def IsRelativelyDense (D : Set ℝ) : Prop :=
  ∃ ℓ > 0, ∀ α : ℝ, (D ∩ Set.Icc α (α + ℓ)).Nonempty

/-- Definitional unfolding of `IsRelativelyDense`. -/
theorem isRelativelyDense_def (D : Set ℝ) :
    IsRelativelyDense D = (∃ ℓ > 0, ∀ α : ℝ, (D ∩ Set.Icc α (α + ℓ)).Nonempty) := rfl

/-- Characterization of `IsRelativelyDense`. -/
@[grind =]
theorem isRelativelyDense_iff {D : Set ℝ} :
    IsRelativelyDense D ↔ ∃ ℓ > 0, ∀ α : ℝ, (D ∩ Set.Icc α (α + ℓ)).Nonempty := Iff.rfl

/-- A subset `D ⊆ ℝ≥0` is **relatively dense in `ℝ≥0`** if there exists `ℓ > 0` in `ℝ≥0` such
that every closed interval `[α, α + ℓ]` in `ℝ≥0` meets `D`. -/
def IsRelativelyDenseNonneg (D : Set ℝ≥0) : Prop :=
  ∃ ℓ : ℝ≥0, 0 < ℓ ∧ ∀ α : ℝ≥0, (D ∩ Set.Icc α (α + ℓ)).Nonempty

/-- Definitional unfolding of `IsRelativelyDenseNonneg`. -/
theorem isRelativelyDenseNonneg_def (D : Set ℝ≥0) :
    IsRelativelyDenseNonneg D =
      (∃ ℓ : ℝ≥0, 0 < ℓ ∧ ∀ α : ℝ≥0, (D ∩ Set.Icc α (α + ℓ)).Nonempty) := rfl

/-- Characterization of `IsRelativelyDenseNonneg`. -/
@[grind =]
theorem isRelativelyDenseNonneg_iff {D : Set ℝ≥0} :
    IsRelativelyDenseNonneg D ↔
      ∃ ℓ : ℝ≥0, 0 < ℓ ∧ ∀ α : ℝ≥0, (D ∩ Set.Icc α (α + ℓ)).Nonempty := Iff.rfl

/-- The whole real line is relatively dense in `ℝ`. -/
@[simp]
theorem isRelativelyDense_univ : IsRelativelyDense (Set.univ : Set ℝ) :=
  ⟨1, zero_lt_one, fun α ↦ ⟨α, trivial, le_rfl, by linarith⟩⟩

/-- All of `ℝ≥0` is relatively dense in `ℝ≥0`. -/
@[simp]
theorem isRelativelyDenseNonneg_univ : IsRelativelyDenseNonneg (Set.univ : Set ℝ≥0) :=
  ⟨1, zero_lt_one, fun α ↦ ⟨α, trivial, le_rfl, le_self_add⟩⟩

/-- Relative density in `ℝ` is monotone under set inclusion. -/
theorem IsRelativelyDense.mono {D₁ D₂ : Set ℝ} (hD : IsRelativelyDense D₁) (hsub : D₁ ⊆ D₂) :
    IsRelativelyDense D₂ :=
  let ⟨ℓ, hℓ, h⟩ := hD
  ⟨ℓ, hℓ, fun α ↦ (h α).mono (Set.inter_subset_inter_left _ hsub)⟩

/-- Relative density in `ℝ≥0` is monotone under set inclusion. -/
theorem IsRelativelyDenseNonneg.mono {D₁ D₂ : Set ℝ≥0} (hD : IsRelativelyDenseNonneg D₁)
    (hsub : D₁ ⊆ D₂) : IsRelativelyDenseNonneg D₂ :=
  let ⟨ℓ, hℓ, h⟩ := hD
  ⟨ℓ, hℓ, fun α ↦ (h α).mono (Set.inter_subset_inter_left _ hsub)⟩

/-- Integer multiples of any positive period `ω > 0` form a relatively dense subset of `ℝ`. -/
theorem isRelativelyDense_zsmul {ω : ℝ} (hω : 0 < ω) :
    IsRelativelyDense {t : ℝ | ∃ n : ℤ, t = n * ω} := by
  refine ⟨ω, hω, fun α ↦ ⟨(⌈α / ω⌉ : ℝ) * ω, ⟨⌈α / ω⌉, rfl⟩, ?_, ?_⟩⟩
  · simpa [div_mul_cancel₀ _ hω.ne'] using mul_le_mul_of_nonneg_right (Int.le_ceil (α / ω)) hω.le
  · have hmul := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one (α / ω)) hω
    rw [add_mul, div_mul_cancel₀ _ hω.ne', one_mul] at hmul
    exact hmul.le

/-- Natural multiples of any positive period `ω : ℝ≥0` form a relatively dense subset of `ℝ≥0`. -/
theorem isRelativelyDenseNonneg_nsmul {ω : ℝ≥0} (hω : 0 < ω) :
    IsRelativelyDenseNonneg {t : ℝ≥0 | ∃ n : ℕ, t = n • ω} := by
  have hω_pos : (0 : ℝ) < ω := NNReal.coe_pos.mpr hω
  refine ⟨ω, hω, fun α ↦ ?_⟩
  let n : ℕ := ⌈(α : ℝ) / (ω : ℝ)⌉₊
  refine ⟨n • ω, ⟨n, rfl⟩, NNReal.coe_le_coe.1 ?_, NNReal.coe_le_coe.1 ?_⟩
  · simp only [nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast]
    simpa [div_mul_cancel₀ _ hω_pos.ne'] using
      mul_le_mul_of_nonneg_right (Nat.le_ceil ((α : ℝ) / (ω : ℝ))) hω_pos.le
  · simp only [NNReal.coe_add, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast]
    have hmul :=
      mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg α.coe_nonneg hω_pos.le)) hω_pos
    rw [add_mul, div_mul_cancel₀ _ hω_pos.ne', one_mul] at hmul
    exact hmul.le

/-- Symmetrizing a relatively dense subset `D ⊆ ℝ≥0` by adjoining `-D` yields a relatively dense
subset of `ℝ` (with inclusion length `2 * ℓ`). -/
theorem IsRelativelyDenseNonneg.union_neg {D : Set ℝ≥0} (hD : IsRelativelyDenseNonneg D) :
    IsRelativelyDense
      ((fun t : ℝ≥0 ↦ (t : ℝ)) '' D ∪ (fun t : ℝ≥0 ↦ -(t : ℝ)) '' D) := by
  obtain ⟨ℓ, hℓ, h⟩ := hD
  have hℓ_pos : (0 : ℝ) < ℓ := NNReal.coe_pos.mpr hℓ
  refine ⟨2 * (ℓ : ℝ), by positivity, fun α ↦ ?_⟩
  rcases le_total 0 α with hα0 | hα0
  · obtain ⟨t, htD, ht_ge, ht_le⟩ := h ⟨α, hα0⟩
    have ht_le' : (t : ℝ) ≤ α + (ℓ : ℝ) := NNReal.coe_le_coe.mpr ht_le
    exact ⟨(t : ℝ), Or.inl ⟨t, htD, rfl⟩, NNReal.coe_le_coe.mpr ht_ge, by linarith⟩
  · rcases le_total (-2 * (ℓ : ℝ)) α with hα2 | hα2
    · obtain ⟨t, htD, _, ht_le⟩ := h 0
      have ht_le' : (t : ℝ) ≤ (ℓ : ℝ) := by simpa using NNReal.coe_le_coe.mpr ht_le
      rcases le_total (-(ℓ : ℝ)) α with hα1 | hα1
      · exact ⟨(t : ℝ), Or.inl ⟨t, htD, rfl⟩, hα0.trans t.coe_nonneg, by linarith⟩
      · exact ⟨-(t : ℝ), Or.inr ⟨t, htD, rfl⟩, by linarith, by linarith [t.coe_nonneg]⟩
    · obtain ⟨t, htD, ht_ge, ht_le⟩ := h ⟨-α - 2 * (ℓ : ℝ), by linarith⟩
      have ht_ge' : -α - 2 * (ℓ : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr ht_ge
      have ht_le' : (t : ℝ) ≤ -α - 2 * (ℓ : ℝ) + (ℓ : ℝ) := NNReal.coe_le_coe.mpr ht_le
      exact ⟨-(t : ℝ), Or.inr ⟨t, htD, rfl⟩, by linarith, by linarith⟩

end RelativeDensity

/-! ### 2. Translation and Restriction on `BoundedContinuousFunction` -/

section WrappingHelpers

private lemma sub_floor_div_mul_mem_Ico (a : ℝ) {ω : ℝ} (hω : 0 < ω) (x : ℝ) :
    x - (⌊(x - a) / ω⌋ : ℝ) * ω ∈ Set.Ico a (a + ω) := by
  have h1 : (⌊(x - a) / ω⌋ : ℝ) * ω ≤ x - a := by
    simpa [div_mul_cancel₀ _ hω.ne'] using
      mul_le_mul_of_nonneg_right (Int.floor_le ((x - a) / ω)) hω.le
  have h2 : x - a < ((⌊(x - a) / ω⌋ : ℝ) + 1) * ω := by
    simpa [div_mul_cancel₀ _ hω.ne'] using
      mul_lt_mul_of_pos_right (Int.lt_floor_add_one ((x - a) / ω)) hω
  exact ⟨by linarith, by linarith⟩

private lemma floor_div_eq_zero_of_mem_Ico {a ω x : ℝ} (hω : 0 < ω) (hx : x ∈ Set.Ico a (a + ω)) :
    ⌊(x - a) / ω⌋ = 0 := by
  rw [Int.floor_eq_iff, Int.cast_zero, zero_add]
  exact ⟨div_nonneg (sub_nonneg.2 hx.1) hω.le, (div_lt_one hω).2 (by linarith [hx.2])⟩

end WrappingHelpers

namespace BoundedContinuousFunction

section ShiftAndRestrict

variable {X : Type*} [PseudoMetricSpace X]

/-- Right translation `(shift τ u) t = u (t + τ)` on `ℝ →ᵇ X`. -/
def shift (τ : ℝ) (u : ℝ →ᵇ X) : ℝ →ᵇ X :=
  u.compContinuous ⟨(· + τ), continuous_id.add continuous_const⟩

/-- Definitional unfolding of `BoundedContinuousFunction.shift`. -/
theorem shift_def (τ : ℝ) (u : ℝ →ᵇ X) :
    shift τ u = u.compContinuous ⟨(· + τ), continuous_id.add continuous_const⟩ := rfl

/-- Evaluation of `BoundedContinuousFunction.shift`. -/
@[simp, grind =]
theorem shift_apply (τ : ℝ) (u : ℝ →ᵇ X) (t : ℝ) : shift τ u t = u (t + τ) := rfl

/-- Shifting by `0` on `ℝ →ᵇ X` is the identity. -/
@[simp]
theorem shift_zero (u : ℝ →ᵇ X) : shift 0 u = u := by ext t; simp

/-- Shifting by `τ₁ + τ₂` on `ℝ →ᵇ X` equals iterated shifting. -/
theorem shift_add (τ₁ τ₂ : ℝ) (u : ℝ →ᵇ X) : shift (τ₁ + τ₂) u = shift τ₁ (shift τ₂ u) := by
  ext t; simp [add_assoc]

/-- Right translation `(shiftNonneg τ u) t = u (t + τ)` on `ℝ≥0 →ᵇ X`. -/
def shiftNonneg (τ : ℝ≥0) (u : ℝ≥0 →ᵇ X) : ℝ≥0 →ᵇ X :=
  u.compContinuous ⟨(· + τ), continuous_id.add continuous_const⟩

/-- Definitional unfolding of `BoundedContinuousFunction.shiftNonneg`. -/
theorem shiftNonneg_def (τ : ℝ≥0) (u : ℝ≥0 →ᵇ X) :
    shiftNonneg τ u = u.compContinuous ⟨(· + τ), continuous_id.add continuous_const⟩ := rfl

/-- Evaluation of `BoundedContinuousFunction.shiftNonneg`. -/
@[simp, grind =]
theorem shiftNonneg_apply (τ : ℝ≥0) (u : ℝ≥0 →ᵇ X) (t : ℝ≥0) :
    shiftNonneg τ u t = u (t + τ) := rfl

/-- Shifting by `0` on `ℝ≥0 →ᵇ X` is the identity. -/
@[simp]
theorem shiftNonneg_zero (u : ℝ≥0 →ᵇ X) : shiftNonneg 0 u = u := by ext t; simp

/-- Shifting by `τ₁ + τ₂` on `ℝ≥0 →ᵇ X` equals iterated shifting. -/
theorem shiftNonneg_add (τ₁ τ₂ : ℝ≥0) (u : ℝ≥0 →ᵇ X) :
    shiftNonneg (τ₁ + τ₂) u = shiftNonneg τ₁ (shiftNonneg τ₂ u) := by
  ext t; simp [add_assoc]

/-- Restriction of a bounded continuous function `ℝ →ᵇ X` to `ℝ≥0 →ᵇ X`. -/
def restrictNonneg (u : ℝ →ᵇ X) : ℝ≥0 →ᵇ X :=
  u.compContinuous ⟨NNReal.toReal, continuous_subtype_val⟩

/-- Definitional unfolding of `BoundedContinuousFunction.restrictNonneg`. -/
theorem restrictNonneg_def (u : ℝ →ᵇ X) :
    restrictNonneg u = u.compContinuous ⟨NNReal.toReal, continuous_subtype_val⟩ := rfl

/-- Evaluation of `BoundedContinuousFunction.restrictNonneg`. -/
@[simp, grind =]
theorem restrictNonneg_apply (u : ℝ →ᵇ X) (t : ℝ≥0) : restrictNonneg u t = u t := rfl

/-- Restriction to `ℝ≥0` intertwines nonnegative shifts on `ℝ →ᵇ X` and `ℝ≥0 →ᵇ X`. -/
theorem restrictNonneg_shift (τ : ℝ≥0) (u : ℝ →ᵇ X) :
    restrictNonneg (shift τ u) = shiftNonneg τ (restrictNonneg u) := by ext t; simp

/-- Translation invariance of the uniform metric between shifts on `ℝ →ᵇ X`. -/
theorem dist_shift (τ₁ τ₂ : ℝ) (u : ℝ →ᵇ X) :
    dist (shift τ₁ u) (shift τ₂ u) = dist (shift (τ₁ - τ₂) u) u := by
  rw [dist_eq_iSup, dist_eq_iSup]
  refine Eq.trans ?_
    ((Equiv.addRight τ₂).iSup_comp (g := fun s ↦ dist (u (s + (τ₁ - τ₂))) (u s)))
  exact iSup_congr fun t ↦ by simp [add_assoc, add_sub_cancel]

/-- Negating both shift parameters preserves the uniform distance between shifts on `ℝ →ᵇ X`. -/
theorem dist_shift_neg (τ₁ τ₂ : ℝ) (u : ℝ →ᵇ X) :
    dist (shift (-τ₁) u) (shift (-τ₂) u) = dist (shift τ₁ u) (shift τ₂ u) := by
  rw [dist_shift, neg_sub_neg, ← dist_shift, dist_comm]

/-- For each `τ : ℝ`, `shift τ` is `1`-Lipschitz on `ℝ →ᵇ X`. -/
theorem lipschitzWith_shift (τ : ℝ) : LipschitzWith 1 (shift τ : (ℝ →ᵇ X) → ℝ →ᵇ X) :=
  lipschitz_compContinuous ⟨(· + τ), continuous_id.add continuous_const⟩

/-- For each `τ : ℝ≥0`, `shiftNonneg τ` is `1`-Lipschitz on `ℝ≥0 →ᵇ X`. -/
theorem lipschitzWith_shiftNonneg (τ : ℝ≥0) :
    LipschitzWith 1 (shiftNonneg τ : (ℝ≥0 →ᵇ X) → ℝ≥0 →ᵇ X) :=
  lipschitz_compContinuous ⟨(· + τ), continuous_id.add continuous_const⟩

/-- Restriction `restrictNonneg : (ℝ →ᵇ X) → ℝ≥0 →ᵇ X` is `1`-Lipschitz. -/
theorem lipschitzWith_restrictNonneg :
    LipschitzWith 1 (restrictNonneg : (ℝ →ᵇ X) → ℝ≥0 →ᵇ X) :=
  lipschitz_compContinuous ⟨NNReal.toReal, continuous_subtype_val⟩

/-- Restriction `restrictNonneg : (ℝ →ᵇ X) → ℝ≥0 →ᵇ X` is continuous. -/
theorem continuous_restrictNonneg : Continuous (restrictNonneg : (ℝ →ᵇ X) → ℝ≥0 →ᵇ X) :=
  (lipschitzWith_restrictNonneg (X := X)).continuous

/-- If `u : ℝ →ᵇ X` is uniformly continuous, then the orbit map `τ ↦ shift τ u` is continuous. -/
theorem continuous_shift_of_uniformContinuous {u : ℝ →ᵇ X} (hu : UniformContinuous u) :
    Continuous (fun τ : ℝ ↦ shift τ u) := by
  rw [Metric.continuous_iff]
  intro τ₀ ε hε
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.1 hu (ε / 2) (half_pos hε)
  exact ⟨δ, hδ, fun τ hτ ↦ lt_of_le_of_lt
    ((dist_le (half_pos hε).le).2 fun t ↦ (huc (by simpa [Real.dist_eq] using hτ)).le)
    (half_lt_self hε)⟩

/-- If `u : ℝ≥0 →ᵇ X` is uniformly continuous, then `τ ↦ shiftNonneg τ u` is continuous. -/
theorem continuous_shiftNonneg_of_uniformContinuous {u : ℝ≥0 →ᵇ X} (hu : UniformContinuous u) :
    Continuous (fun τ : ℝ≥0 ↦ shiftNonneg τ u) := by
  rw [Metric.continuous_iff]
  intro τ₀ ε hε
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.1 hu (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun τ hτ ↦ lt_of_le_of_lt ((dist_le (half_pos hε).le).2 fun t ↦ ?_)
    (half_lt_self hε)⟩
  have hdist : dist (t + τ) (t + τ₀) = dist τ τ₀ := by
    rw [NNReal.dist_eq, NNReal.dist_eq, NNReal.coe_add, NNReal.coe_add, add_sub_add_left_eq_sub]
  exact (huc (hdist.trans_lt hτ)).le

private lemma uniformContinuous_of_periodic {f : ℝ → X} {ω : ℝ} (hω : 0 < ω)
    (hper : Function.Periodic f ω) (hf : Continuous f) : UniformContinuous f := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, huc⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc : IsCompact (Set.Icc (-1 : ℝ) (ω + 1))).uniformContinuousOn_of_continuous
      hf.continuousOn) ε hε
  refine ⟨min 1 δ₁, lt_min zero_lt_one hδ₁, fun t₁ t₂ ht ↦ ?_⟩
  let k : ℤ := ⌊t₁ / ω⌋
  have hy₁ : t₁ - (k : ℝ) * ω ∈ Set.Ico 0 ω := by simpa using sub_floor_div_mul_mem_Ico 0 hω t₁
  have habs : |(t₁ - (k : ℝ) * ω) - (t₂ - (k : ℝ) * ω)| < 1 := by
    simpa [Real.dist_eq] using ht.trans_le (min_le_left 1 δ₁)
  obtain ⟨_, _⟩ := abs_lt.1 habs
  rw [← hper.sub_int_mul_eq (x := t₁) k, ← hper.sub_int_mul_eq (x := t₂) k]
  exact huc _ ⟨by linarith [hy₁.1], by linarith [hy₁.2]⟩ _
    ⟨by linarith [hy₁.1], by linarith [hy₁.2]⟩
    (by simpa [Real.dist_eq] using ht.trans_le (min_le_right 1 δ₁))

private lemma range_shift_eq_image_Icc_of_periodic {u : ℝ →ᵇ X} {ω : ℝ} (hω : 0 < ω)
    (hper : Function.Periodic u ω) :
    Set.range (fun τ : ℝ ↦ shift τ u) = (fun τ : ℝ ↦ shift τ u) '' Set.Icc 0 ω := by
  refine Set.Subset.antisymm ?_ (Set.image_subset_range _ _)
  rintro _ ⟨τ, rfl⟩
  let k : ℤ := ⌊τ / ω⌋
  have hmem : τ - (k : ℝ) * ω ∈ Set.Ico 0 ω := by simpa using sub_floor_div_mul_mem_Ico 0 hω τ
  refine ⟨τ - (k : ℝ) * ω, ⟨hmem.1, hmem.2.le⟩, ?_⟩
  ext t
  have harg : t + (τ - (k : ℝ) * ω) = (t + τ) - (k : ℝ) * ω := by ring
  simpa [shift_apply, harg] using hper.sub_int_mul_eq (x := t + τ) k

/-- For a periodic function `u : ℝ →ᵇ X` of period `ω > 0`, the full translation orbit
`Set.range (fun τ : ℝ ↦ shift τ u)` is compact. -/
theorem isCompact_range_shift_of_periodic {u : ℝ →ᵇ X} {ω : ℝ} (hω : 0 < ω)
    (hper : Function.Periodic u ω) : IsCompact (Set.range (fun τ : ℝ ↦ shift τ u)) := by
  rw [range_shift_eq_image_Icc_of_periodic hω hper]
  exact isCompact_Icc.image
    (continuous_shift_of_uniformContinuous (uniformContinuous_of_periodic hω hper u.continuous))

/-- For a periodic function `u : ℝ →ᵇ X` of period `ω > 0`, the forward translation orbit
`(fun τ : ℝ ↦ shift τ u) '' Set.Ici 0` is compact. -/
theorem isCompact_image_shift_Ici_of_periodic {u : ℝ →ᵇ X} {ω : ℝ} (hω : 0 < ω)
    (hper : Function.Periodic u ω) :
    IsCompact ((fun τ : ℝ ↦ shift τ u) '' Set.Ici 0) := by
  have heq : (fun τ : ℝ ↦ shift τ u) '' Set.Ici 0 = (fun τ : ℝ ↦ shift τ u) '' Set.Icc 0 ω := by
    refine Set.Subset.antisymm ?_ (Set.image_mono Set.Icc_subset_Ici_self)
    rw [← range_shift_eq_image_Icc_of_periodic hω hper]
    exact Set.image_subset_range _ _
  rw [heq]
  exact isCompact_Icc.image
    (continuous_shift_of_uniformContinuous (uniformContinuous_of_periodic hω hper u.continuous))

end ShiftAndRestrict

end BoundedContinuousFunction

/-! ### 3. Bohr Almost Periodic Functions -/

section BohrAlmostPeriodic

variable {X : Type*} [PseudoMetricSpace X]

/-- The set of `ε`-almost periods of `u : ℝ → X`: all `τ : ℝ` such that
`dist (u (t + τ)) (u t) ≤ ε` for every `t : ℝ`. -/
def almostPeriods (u : ℝ → X) (ε : ℝ) : Set ℝ :=
  {τ : ℝ | ∀ t : ℝ, dist (u (t + τ)) (u t) ≤ ε}

/-- Definitional unfolding of `almostPeriods`. -/
theorem almostPeriods_def (u : ℝ → X) (ε : ℝ) :
    almostPeriods u ε = {τ : ℝ | ∀ t : ℝ, dist (u (t + τ)) (u t) ≤ ε} := rfl

/-- Membership characterization for `almostPeriods`. -/
@[simp, grind =]
theorem mem_almostPeriods_iff {u : ℝ → X} {ε τ : ℝ} :
    τ ∈ almostPeriods u ε ↔ ∀ t : ℝ, dist (u (t + τ)) (u t) ≤ ε := Iff.rfl

/-- Supremum characterization of `almostPeriods u ε` when the displacement range is bounded
above. -/
theorem mem_almostPeriods_iff_sSup {u : ℝ → X} {ε τ : ℝ}
    (hbdd : BddAbove (Set.range (fun t : ℝ ↦ dist (u (t + τ)) (u t)))) :
    τ ∈ almostPeriods u ε ↔
      sSup (Set.range (fun t : ℝ ↦ dist (u (t + τ)) (u t))) ≤ ε := by
  rw [mem_almostPeriods_iff, csSup_le_iff hbdd (Set.range_nonempty _), Set.forall_mem_range]

/-- For `u : ℝ →ᵇ X` and `0 ≤ ε`, `τ` is an `ε`-almost period of `u` if and only if
`dist (BoundedContinuousFunction.shift τ u) u ≤ ε`. -/
theorem mem_almostPeriods_coe_iff (u : ℝ →ᵇ X) {ε : ℝ} (hε : 0 ≤ ε) (τ : ℝ) :
    τ ∈ almostPeriods (u : ℝ → X) ε ↔
      dist (BoundedContinuousFunction.shift τ u) u ≤ ε :=
  (BoundedContinuousFunction.dist_le (f := BoundedContinuousFunction.shift τ u) (g := u) hε).symm

/-- A function `u : ℝ → X` is **Bohr almost periodic** if it is continuous and for every `ε > 0`,
its set of `ε`-almost periods `almostPeriods u ε` is relatively dense in `ℝ`. -/
def IsAlmostPeriodic (u : ℝ → X) : Prop :=
  Continuous u ∧ ∀ ε > 0, IsRelativelyDense (almostPeriods u ε)

/-- Definitional unfolding of `IsAlmostPeriodic`. -/
theorem isAlmostPeriodic_def (u : ℝ → X) :
    IsAlmostPeriodic u = (Continuous u ∧ ∀ ε > 0, IsRelativelyDense (almostPeriods u ε)) := rfl

/-- Characterization of `IsAlmostPeriodic`. -/
@[grind =]
theorem isAlmostPeriodic_iff {u : ℝ → X} :
    IsAlmostPeriodic u ↔ Continuous u ∧ ∀ ε > 0, IsRelativelyDense (almostPeriods u ε) := Iff.rfl

/-- Every Bohr almost periodic function is continuous. -/
theorem IsAlmostPeriodic.continuous {u : ℝ → X} (hu : IsAlmostPeriodic u) : Continuous u := hu.1

/-- Constant functions on `ℝ` are Bohr almost periodic. -/
@[simp]
theorem isAlmostPeriodic_const (x : X) : IsAlmostPeriodic (fun _ : ℝ ↦ x) :=
  ⟨continuous_const, fun _ hε ↦ isRelativelyDense_univ.mono fun _ _ _ ↦ by simpa using hε.le⟩

/-- Every Bohr almost periodic function `ℝ → X` is uniformly continuous. -/
theorem IsAlmostPeriodic.uniformContinuous {u : ℝ → X} (hu : IsAlmostPeriodic u) :
    UniformContinuous u := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨ℓ, _, hrel⟩ := hu.2 (ε / 3) (by positivity)
  obtain ⟨δ₁, hδ₁, huc⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc : IsCompact (Set.Icc (-1 : ℝ) (ℓ + 1))).uniformContinuousOn_of_continuous
      hu.1.continuousOn) (ε / 3) (by positivity)
  refine ⟨min 1 δ₁, lt_min zero_lt_one hδ₁, fun t₁ t₂ ht ↦ ?_⟩
  obtain ⟨τ, hτ, hτ_ge, hτ_le⟩ := hrel (-t₁)
  have habs : |(t₁ + τ) - (t₂ + τ)| < 1 := by
    simpa [Real.dist_eq] using ht.trans_le (min_le_left 1 δ₁)
  obtain ⟨_, _⟩ := abs_lt.1 habs
  have hdist12 : dist (t₁ + τ) (t₂ + τ) < δ₁ := by
    simpa [Real.dist_eq] using ht.trans_le (min_le_right 1 δ₁)
  calc
    dist (u t₁) (u t₂)
        ≤ dist (u t₁) (u (t₁ + τ)) + (dist (u (t₁ + τ)) (u (t₂ + τ)) + dist (u (t₂ + τ)) (u t₂)) :=
          (dist_triangle _ _ _).trans (add_le_add le_rfl (dist_triangle _ _ _))
    _ < ε / 3 + (ε / 3 + ε / 3) :=
        add_lt_add_of_le_of_lt (by rw [dist_comm]; exact hτ t₁)
          (add_lt_add_of_lt_of_le
            (huc _ ⟨by linarith, by linarith⟩ _ ⟨by linarith, by linarith⟩ hdist12) (hτ t₂))
    _ = ε := by ring

/-- The range of a Bohr almost periodic function `ℝ → X` is totally bounded. -/
theorem IsAlmostPeriodic.totallyBounded_range {u : ℝ → X} (hu : IsAlmostPeriodic u) :
    TotallyBounded (Set.range u) := by
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨ℓ, _, hrel⟩ := hu.2 (ε / 2) (by positivity)
  obtain ⟨s, hs_fin, hs_cov⟩ := Metric.totallyBounded_iff.1
    ((isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) ℓ)).image hu.1).totallyBounded
    (ε / 2) (by positivity)
  refine ⟨s, hs_fin, ?_⟩
  rintro _ ⟨t, rfl⟩
  obtain ⟨τ, hτ, hτ_ge, hτ_le⟩ := hrel (-t)
  obtain ⟨c, hc_mem, hc_ball⟩ :=
    Set.mem_iUnion₂.1 (hs_cov ⟨t + τ, ⟨by linarith, by linarith⟩, rfl⟩)
  refine Set.mem_iUnion₂.2 ⟨c, hc_mem, ?_⟩
  rw [Metric.mem_ball] at hc_ball ⊢
  have hdt : dist (u t) (u (t + τ)) ≤ ε / 2 := by rw [dist_comm]; exact hτ t
  exact (dist_triangle (u t) (u (t + τ)) c).trans_lt
    (by simpa [add_halves] using add_lt_add_of_le_of_lt hdt hc_ball)

/-- Every Bohr almost periodic function `ℝ → X` has bounded pairwise distance range. -/
theorem IsAlmostPeriodic.bddAbove_range_dist {u : ℝ → X} (hu : IsAlmostPeriodic u) :
    ∃ C, ∀ t₁ t₂ : ℝ, dist (u t₁) (u t₂) ≤ C :=
  Metric.isBounded_range_iff.1 hu.totallyBounded_range.isBounded

/-- Canonical lift of a Bohr almost periodic function `ℝ → X` to `ℝ →ᵇ X`. -/
def IsAlmostPeriodic.toBoundedContinuousFunction {u : ℝ → X} (hu : IsAlmostPeriodic u) :
    ℝ →ᵇ X :=
  ⟨⟨u, hu.continuous⟩, hu.bddAbove_range_dist⟩

/-- Evaluation of `IsAlmostPeriodic.toBoundedContinuousFunction`. -/
@[simp, grind =]
theorem IsAlmostPeriodic.toBoundedContinuousFunction_apply {u : ℝ → X}
    (hu : IsAlmostPeriodic u) (t : ℝ) : hu.toBoundedContinuousFunction t = u t := rfl

/-- Right translation preserves Bohr almost periodicity. -/
theorem IsAlmostPeriodic.comp_add_right {u : ℝ → X} (hu : IsAlmostPeriodic u) (τ : ℝ) :
    IsAlmostPeriodic (fun t : ℝ ↦ u (t + τ)) :=
  ⟨hu.continuous.comp (continuous_id.add continuous_const), fun ε hε ↦ (hu.2 ε hε).mono
    fun σ hσ t ↦ by simpa [add_right_comm] using hσ (t + τ)⟩

/-- A uniform limit of Bohr almost periodic functions along a nontrivial filter is Bohr almost
periodic. -/
theorem IsAlmostPeriodic.of_tendstoUniformly {ι : Type*} {F : ι → ℝ → X} {u : ℝ → X}
    {l : Filter ι} [l.NeBot] (hF : ∀ᶠ n in l, IsAlmostPeriodic (F n))
    (hu : TendstoUniformly F u l) : IsAlmostPeriodic u := by
  refine ⟨hu.continuous (hF.frequently.mono fun _ hn ↦ hn.continuous), fun ε hε ↦ ?_⟩
  obtain ⟨n, hn_ap, hn_close⟩ :=
    (hF.and (Metric.tendstoUniformly_iff.1 hu (ε / 3) (by positivity))).exists
  refine (hn_ap.2 (ε / 3) (by positivity)).mono fun τ hτ t ↦ ?_
  calc
    dist (u (t + τ)) (u t)
        ≤ dist (u (t + τ)) (F n (t + τ)) + (dist (F n (t + τ)) (F n t) + dist (F n t) (u t)) :=
          (dist_triangle _ _ _).trans (add_le_add le_rfl (dist_triangle _ _ _))
    _ ≤ ε / 3 + (ε / 3 + ε / 3) :=
        add_le_add (hn_close (t + τ)).le
          (add_le_add (hτ t) (by rw [dist_comm]; exact (hn_close t).le))
    _ = ε := by ring

/-- Uniform recurrence: every Bohr almost periodic function admits arbitrarily large `ε`-almost
periods. -/
theorem IsAlmostPeriodic.exists_mem_almostPeriods_ge {u : ℝ → X} (hu : IsAlmostPeriodic u)
    {ε : ℝ} (hε : 0 < ε) (M : ℝ) : ∃ τ ≥ M, τ ∈ almostPeriods u ε :=
  let ⟨_, _, hrel⟩ := hu.2 ε hε
  let ⟨τ, hτ, hτ_ge, _⟩ := hrel M
  ⟨τ, hτ_ge, hτ⟩

/-- Uniform sequential recurrence: for every Bohr almost periodic function `u : ℝ → X`, there
exists `τ : ℕ → ℝ` with `τ n → +∞` such that `u (t + τ n) → u t` uniformly on `ℝ`. -/
theorem IsAlmostPeriodic.exists_seq_tendstoUniformly {u : ℝ → X} (hu : IsAlmostPeriodic u) :
    ∃ τ : ℕ → ℝ, Filter.Tendsto τ Filter.atTop Filter.atTop ∧
      TendstoUniformly (fun n t ↦ u (t + τ n)) u Filter.atTop := by
  have hstep : ∀ n : ℕ, ∃ r : ℝ, (n : ℝ) ≤ r ∧ r ∈ almostPeriods u (1 / ((n : ℝ) + 1)) :=
    fun n ↦ hu.exists_mem_almostPeriods_ge (by positivity) n
  choose τ hτ_ge hτ_mem using hstep
  refine ⟨τ, tendsto_atTop_mono hτ_ge tendsto_natCast_atTop_atTop, ?_⟩
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine Filter.eventually_atTop.2 ⟨N, fun n hn t ↦ ?_⟩
  rw [dist_comm]
  have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
  exact (hτ_mem n t).trans_lt (hle.trans_lt hN)

/-- Sequential recurrence: for every Bohr almost periodic function `u : ℝ → X`, there exists a
sequence `τ : ℕ → ℝ` tending to `+∞` such that `u (t + τ n) → u t` for every `t : ℝ`. -/
theorem IsAlmostPeriodic.exists_seq_tendsto_atTop {u : ℝ → X} (hu : IsAlmostPeriodic u) :
    ∃ τ : ℕ → ℝ, Filter.Tendsto τ Filter.atTop Filter.atTop ∧
      ∀ t : ℝ, Filter.Tendsto (fun n ↦ u (t + τ n)) Filter.atTop (𝓝 (u t)) :=
  let ⟨τ, hτ, hunif⟩ := hu.exists_seq_tendstoUniformly
  ⟨τ, hτ, fun t ↦ hunif.tendsto_at t⟩

/-- Every continuous periodic function `ℝ → X` with positive period `ω > 0` is Bohr almost
periodic. -/
theorem Function.Periodic.isAlmostPeriodic {u : ℝ → X} {ω : ℝ}
    (hper : Function.Periodic u ω) (hω : 0 < ω) (hcont : Continuous u) :
    IsAlmostPeriodic u := by
  refine ⟨hcont, fun ε hε ↦ (isRelativelyDense_zsmul hω).mono ?_⟩
  rintro _ ⟨n, rfl⟩ t
  rw [hper.int_mul n t, dist_self]
  exact hε.le

end BohrAlmostPeriodic

/-! ### 4. Asymptotically Almost Periodic Functions and Periodic Extensions -/

section AsymptoticallyAlmostPeriodic

variable {X : Type*} [PseudoMetricSpace X]

/-- A function `u : ℝ≥0 → X` is **asymptotically almost periodic** if it is continuous and there
exists a Bohr almost periodic function `v : ℝ → X` such that `dist (u t) (v t) → 0` as
`t → ∞`. -/
def IsAsymptoticallyAlmostPeriodic (u : ℝ≥0 → X) : Prop :=
  Continuous u ∧
    ∃ v : ℝ → X, IsAlmostPeriodic v ∧
      Filter.Tendsto (fun t : ℝ≥0 ↦ dist (u t) (v t)) Filter.atTop (𝓝 0)

/-- Definitional unfolding of `IsAsymptoticallyAlmostPeriodic`. -/
theorem isAsymptoticallyAlmostPeriodic_def (u : ℝ≥0 → X) :
    IsAsymptoticallyAlmostPeriodic u =
      (Continuous u ∧
        ∃ v : ℝ → X, IsAlmostPeriodic v ∧
          Filter.Tendsto (fun t : ℝ≥0 ↦ dist (u t) (v t)) Filter.atTop (𝓝 0)) := rfl

/-- Characterization of `IsAsymptoticallyAlmostPeriodic`. -/
@[grind =]
theorem isAsymptoticallyAlmostPeriodic_iff {u : ℝ≥0 → X} :
    IsAsymptoticallyAlmostPeriodic u ↔
      Continuous u ∧
        ∃ v : ℝ → X, IsAlmostPeriodic v ∧
          Filter.Tendsto (fun t : ℝ≥0 ↦ dist (u t) (v t)) Filter.atTop (𝓝 0) := Iff.rfl

/-- Every asymptotically almost periodic function is continuous. -/
theorem IsAsymptoticallyAlmostPeriodic.continuous {u : ℝ≥0 → X}
    (hu : IsAsymptoticallyAlmostPeriodic u) : Continuous u := hu.1

/-- Constant functions on `ℝ≥0` are asymptotically almost periodic. -/
@[simp]
theorem isAsymptoticallyAlmostPeriodic_const (x : X) :
    IsAsymptoticallyAlmostPeriodic (fun _ : ℝ≥0 ↦ x) :=
  ⟨continuous_const, fun _ ↦ x, isAlmostPeriodic_const x, by simp⟩

/-- Restricting a Bohr almost periodic function `v : ℝ → X` to `ℝ≥0` yields an asymptotically
almost periodic function. -/
theorem IsAlmostPeriodic.restrictNonneg_isAsymptoticallyAlmostPeriodic {v : ℝ → X}
    (hv : IsAlmostPeriodic v) : IsAsymptoticallyAlmostPeriodic (fun t : ℝ≥0 ↦ v t) :=
  ⟨hv.continuous.comp NNReal.continuous_coe, v, hv, by simp⟩

private lemma mem_Icc_add_one_of_le_of_dist_lt {s t T : ℝ≥0} (hsT : s ≤ T) (hst : dist s t < 1) :
    s ∈ Set.Icc (0 : ℝ≥0) (T + 1) ∧ t ∈ Set.Icc (0 : ℝ≥0) (T + 1) := by
  refine ⟨⟨bot_le, hsT.trans le_self_add⟩, ⟨bot_le, NNReal.coe_le_coe.1 ?_⟩⟩
  have hst_abs : |(s : ℝ) - (t : ℝ)| < 1 := by rw [← NNReal.dist_eq]; exact hst
  have hsT' : (s : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.2 hsT
  have hT1 : ((T + 1 : ℝ≥0) : ℝ) = (T : ℝ) + 1 := by simp
  linarith [(abs_lt.1 hst_abs).1, hT1]

/-- Every asymptotically almost periodic function `ℝ≥0 → X` is uniformly continuous. -/
theorem IsAsymptoticallyAlmostPeriodic.uniformContinuous {u : ℝ≥0 → X}
    (hu : IsAsymptoticallyAlmostPeriodic u) : UniformContinuous u := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨v, hv, hlim⟩ := hu.2
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.1 hlim (ε / 3) (by positivity)
  obtain ⟨δ₁, hδ₁, huc_v⟩ := Metric.uniformContinuous_iff.1 hv.uniformContinuous (ε / 3)
    (by positivity)
  obtain ⟨δ₂, hδ₂, huc_u⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hu.1.continuousOn) ε hε
  refine ⟨min 1 (min δ₁ δ₂), lt_min zero_lt_one (lt_min hδ₁ hδ₂), fun s t hst ↦ ?_⟩
  have hst1 : dist s t < 1 := hst.trans_le (min_le_left 1 (min δ₁ δ₂))
  have hst2 : dist s t < δ₂ := hst.trans_le ((min_le_right 1 _).trans (min_le_right δ₁ δ₂))
  rcases le_total s T with hsT | hTs
  · obtain ⟨hs_mem, ht_mem⟩ := mem_Icc_add_one_of_le_of_dist_lt hsT hst1
    exact huc_u s hs_mem t ht_mem hst2
  · rcases le_total t T with htT | hTt
    · obtain ⟨ht_mem, hs_mem⟩ := mem_Icc_add_one_of_le_of_dist_lt htT (dist_comm s t ▸ hst1)
      exact huc_u s hs_mem t ht_mem hst2
    · have hsv : dist (u s) (v s) < ε / 3 := by simpa [Real.dist_eq] using hT s hTs
      have htv : dist (u t) (v t) < ε / 3 := by simpa [Real.dist_eq] using hT t hTt
      have hvv : dist (v s) (v t) < ε / 3 := by
        refine huc_v ?_
        rw [Real.dist_eq, ← NNReal.dist_eq]
        exact hst.trans_le ((min_le_right 1 _).trans (min_le_left δ₁ δ₂))
      calc
        dist (u s) (u t) ≤ dist (u s) (v s) + (dist (v s) (v t) + dist (v t) (u t)) :=
          (dist_triangle _ _ _).trans (add_le_add le_rfl (dist_triangle _ _ _))
        _ < ε / 3 + (ε / 3 + ε / 3) :=
          add_lt_add hsv (add_lt_add hvv (by rw [dist_comm]; exact htv))
        _ = ε := by ring

/-- Every asymptotically almost periodic function `ℝ≥0 → X` has bounded pairwise distance
range. -/
theorem IsAsymptoticallyAlmostPeriodic.bddAbove_range_dist {u : ℝ≥0 → X}
    (hu : IsAsymptoticallyAlmostPeriodic u) : ∃ C, ∀ t₁ t₂ : ℝ≥0, dist (u t₁) (u t₂) ≤ C := by
  obtain ⟨v, hv, hlim⟩ := hu.2
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.1 hlim 1 zero_lt_one
  obtain ⟨Cv, hCv⟩ := hv.bddAbove_range_dist
  obtain ⟨Cu, hCu⟩ := Metric.isBounded_iff.1 (isCompact_Icc.image hu.1).isBounded
  have hpoint : ∀ t : ℝ≥0, dist (u t) (u T) ≤ max Cu (Cv + 2) := by
    intro t
    rcases le_total t T with htT | hTt
    · exact (hCu ⟨t, ⟨bot_le, htT⟩, rfl⟩ ⟨T, ⟨bot_le, le_rfl⟩, rfl⟩).trans (le_max_left _ _)
    · have hut : dist (u t) (v t) ≤ 1 := by simpa [Real.dist_eq] using (hT t hTt).le
      have huT : dist (v T) (u T) ≤ 1 := by
        rw [dist_comm]
        simpa [Real.dist_eq] using (hT T le_rfl).le
      have htri : dist (u t) (u T) ≤ dist (u t) (v t) + (dist (v t) (v T) + dist (v T) (u T)) :=
        (dist_triangle _ _ _).trans (add_le_add le_rfl (dist_triangle _ _ _))
      exact (htri.trans (add_le_add hut (add_le_add (hCv t T) huT))).trans
        (by linarith [le_max_right Cu (Cv + 2)])
  refine ⟨2 * max Cu (Cv + 2), fun t₁ t₂ ↦ ?_⟩
  calc
    dist (u t₁) (u t₂) ≤ dist (u t₁) (u T) + dist (u T) (u t₂) := dist_triangle _ _ _
    _ ≤ max Cu (Cv + 2) + max Cu (Cv + 2) :=
        add_le_add (hpoint t₁) (by rw [dist_comm]; exact hpoint t₂)
    _ = 2 * max Cu (Cv + 2) := (two_mul _).symm

/-- Canonical lift of an asymptotically almost periodic function `ℝ≥0 → X` to `ℝ≥0 →ᵇ X`. -/
def IsAsymptoticallyAlmostPeriodic.toBoundedContinuousFunction {u : ℝ≥0 → X}
    (hu : IsAsymptoticallyAlmostPeriodic u) : ℝ≥0 →ᵇ X :=
  ⟨⟨u, hu.continuous⟩, hu.bddAbove_range_dist⟩

/-- Evaluation of `IsAsymptoticallyAlmostPeriodic.toBoundedContinuousFunction`. -/
@[simp, grind =]
theorem IsAsymptoticallyAlmostPeriodic.toBoundedContinuousFunction_apply {u : ℝ≥0 → X}
    (hu : IsAsymptoticallyAlmostPeriodic u) (t : ℝ≥0) :
    hu.toBoundedContinuousFunction t = u t := rfl

end AsymptoticallyAlmostPeriodic

/-! ### 5. Periodic Extensions of Eventually Periodic Functions on `ℝ≥0` -/

section PeriodicExtension

/-- Nonnegativity of the wrapped argument in `periodicExtension`. -/
theorem periodicExtension_arg_nonneg (t₀ : ℝ≥0) {ω : ℝ≥0} (hω : 0 < ω) (t : ℝ) :
    0 ≤ t - (⌊(t - (t₀ : ℝ)) / (ω : ℝ)⌋ : ℝ) * (ω : ℝ) :=
  t₀.coe_nonneg.trans (sub_floor_div_mul_mem_Ico (t₀ : ℝ) (NNReal.coe_pos.mpr hω) t).1

/-- Periodic extension of `u : ℝ≥0 → X` from `[t₀, t₀ + ω)` to `ℝ` with period `ω > 0`. -/
noncomputable def periodicExtension {X : Type*} (u : ℝ≥0 → X) (t₀ ω : ℝ≥0) (hω : 0 < ω)
    (t : ℝ) : X :=
  u (NNReal.mk (t - (⌊(t - (t₀ : ℝ)) / (ω : ℝ)⌋ : ℝ) * (ω : ℝ))
    (periodicExtension_arg_nonneg t₀ hω t))

/-- Definitional unfolding of `periodicExtension`. -/
theorem periodicExtension_def {X : Type*} (u : ℝ≥0 → X) (t₀ ω : ℝ≥0) (hω : 0 < ω) (t : ℝ) :
    periodicExtension u t₀ ω hω t =
      u (NNReal.mk (t - (⌊(t - (t₀ : ℝ)) / (ω : ℝ)⌋ : ℝ) * (ω : ℝ))
        (periodicExtension_arg_nonneg t₀ hω t)) := rfl

/-- Evaluation of `periodicExtension`. -/
@[simp, grind =]
theorem periodicExtension_apply {X : Type*} (u : ℝ≥0 → X) (t₀ ω : ℝ≥0) (hω : 0 < ω) (t : ℝ) :
    periodicExtension u t₀ ω hω t =
      u (NNReal.mk (t - (⌊(t - (t₀ : ℝ)) / (ω : ℝ)⌋ : ℝ) * (ω : ℝ))
        (periodicExtension_arg_nonneg t₀ hω t)) := rfl

private lemma periodicExtension_arg_add_period (t₀ : ℝ≥0) {ω : ℝ≥0} (hω : 0 < ω) (t : ℝ) :
    (t + (ω : ℝ)) - (⌊((t + (ω : ℝ)) - (t₀ : ℝ)) / (ω : ℝ)⌋ : ℝ) * (ω : ℝ) =
      t - (⌊(t - (t₀ : ℝ)) / (ω : ℝ)⌋ : ℝ) * (ω : ℝ) := by
  have hω_pos : (0 : ℝ) < ω := NNReal.coe_pos.mpr hω
  have hdiv : (t + (ω : ℝ) - (t₀ : ℝ)) / (ω : ℝ) = (t - (t₀ : ℝ)) / (ω : ℝ) + 1 := by
    field_simp
    ring
  rw [hdiv, Int.floor_add_one, Int.cast_add, Int.cast_one]
  ring

/-- `periodicExtension u t₀ ω hω` is `(ω : ℝ)`-periodic on `ℝ`. -/
theorem periodicExtension_periodic {X : Type*} (u : ℝ≥0 → X) (t₀ : ℝ≥0) {ω : ℝ≥0}
    (hω : 0 < ω) : Function.Periodic (periodicExtension u t₀ ω hω) (ω : ℝ) := by
  intro t
  simp only [periodicExtension_apply]
  congr 1
  exact NNReal.coe_inj.1 (periodicExtension_arg_add_period t₀ hω t)

/-- On `[t₀, t₀ + ω)`, `periodicExtension u t₀ ω hω` agrees with `u`. -/
theorem periodicExtension_eq_self_of_mem_Ico {X : Type*} (u : ℝ≥0 → X) {t₀ ω : ℝ≥0}
    (hω : 0 < ω) {t : ℝ≥0} (ht₀ : t₀ ≤ t) (htω : t < t₀ + ω) :
    periodicExtension u t₀ ω hω t = u t := by
  have hfl : ⌊((t : ℝ) - (t₀ : ℝ)) / (ω : ℝ)⌋ = 0 :=
    floor_div_eq_zero_of_mem_Ico (NNReal.coe_pos.mpr hω)
      ⟨NNReal.coe_le_coe.2 ht₀, NNReal.coe_lt_coe.2 htω⟩
  rw [periodicExtension_apply]
  congr 1
  rw [← NNReal.coe_inj, NNReal.coe_mk, hfl, Int.cast_zero, zero_mul, sub_zero]

private lemma eq_add_nsmul_of_eventually_periodic {X : Type*} {u : ℝ≥0 → X} {t₀ ω : ℝ≥0}
    (hper : ∀ s : ℝ≥0, t₀ ≤ s → u (s + ω) = u s) {s : ℝ≥0} (hs : t₀ ≤ s) (n : ℕ) :
    u (s + n • ω) = u s := by
  induction n with
  | zero => simp
  | succ k ih => rw [add_nsmul, one_nsmul, ← add_assoc, hper _ (hs.trans le_self_add), ih]

/-- If `u : ℝ≥0 → X` is `ω`-periodic on `[t₀, ∞)`, then `periodicExtension u t₀ ω hω` agrees
with `u` on `[t₀, ∞)`. -/
theorem periodicExtension_eq_of_le {X : Type*} {u : ℝ≥0 → X} {t₀ ω : ℝ≥0} (hω : 0 < ω)
    (hper : ∀ s : ℝ≥0, t₀ ≤ s → u (s + ω) = u s) {t : ℝ≥0} (ht : t₀ ≤ t) :
    periodicExtension u t₀ ω hω t = u t := by
  have hω_pos : (0 : ℝ) < ω := NNReal.coe_pos.mpr hω
  let k : ℤ := ⌊((t : ℝ) - (t₀ : ℝ)) / (ω : ℝ)⌋
  have hk_nonneg : 0 ≤ k := Int.floor_nonneg.2 (div_nonneg (sub_nonneg.2 ht) hω_pos.le)
  let n : ℕ := k.toNat
  have hn_cast : (n : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hk_nonneg
  let s : ℝ≥0 :=
    NNReal.mk ((t : ℝ) - (k : ℝ) * (ω : ℝ)) (periodicExtension_arg_nonneg t₀ hω t)
  have hs_ge : t₀ ≤ s :=
    NNReal.coe_le_coe.1 (sub_floor_div_mul_mem_Ico (t₀ : ℝ) hω_pos (t : ℝ)).1
  have ht_eq : t = s + n • ω := by
    rw [← NNReal.coe_inj, NNReal.coe_add, NNReal.coe_mk, nsmul_eq_mul, NNReal.coe_mul,
      NNReal.coe_natCast, hn_cast]
    ring
  rw [periodicExtension_apply]
  have harg : NNReal.mk ((t : ℝ) - (k : ℝ) * (ω : ℝ)) (periodicExtension_arg_nonneg t₀ hω t) = s :=
    rfl
  rw [harg, ht_eq]
  exact (eq_add_nsmul_of_eventually_periodic hper hs_ge n).symm

/-- Uniqueness of the `ω`-periodic extension: any `ω`-periodic function `v : ℝ → X` agreeing with
`u` on `[t₀, ∞)` equals `periodicExtension u t₀ ω hω`. -/
theorem periodicExtension_unique {X : Type*} {u : ℝ≥0 → X} {t₀ ω : ℝ≥0} (hω : 0 < ω)
    {v : ℝ → X} (hv_per : Function.Periodic v (ω : ℝ))
    (hv_eq : ∀ t : ℝ≥0, t₀ ≤ t → v t = u t) :
    v = periodicExtension u t₀ ω hω := by
  ext x
  have hω_pos : (0 : ℝ) < ω := NNReal.coe_pos.mpr hω
  let k : ℤ := ⌊(x - (t₀ : ℝ)) / (ω : ℝ)⌋
  let s : ℝ≥0 := NNReal.mk (x - (k : ℝ) * (ω : ℝ)) (periodicExtension_arg_nonneg t₀ hω x)
  have hs_ge : t₀ ≤ s :=
    NNReal.coe_le_coe.1 (sub_floor_div_mul_mem_Ico (t₀ : ℝ) hω_pos x).1
  have hx_eq : (s : ℝ) + (k : ℝ) * (ω : ℝ) = x := sub_add_cancel x ((k : ℝ) * (ω : ℝ))
  rw [periodicExtension_apply, ← hv_eq s hs_ge, ← hx_eq, hv_per.int_mul k (s : ℝ)]

private lemma periodicExtension_eq_toNNReal_of_mem_Ico {X : Type*} (u : ℝ≥0 → X) {t₀ ω : ℝ≥0}
    (hω : 0 < ω) {z : ℝ} (hz : z ∈ Set.Ico (t₀ : ℝ) ((t₀ : ℝ) + (ω : ℝ))) :
    periodicExtension u t₀ ω hω z = u z.toNNReal := by
  have hfl : ⌊(z - (t₀ : ℝ)) / (ω : ℝ)⌋ = 0 :=
    floor_div_eq_zero_of_mem_Ico (NNReal.coe_pos.mpr hω) hz
  rw [periodicExtension_apply]
  congr 1
  rw [← NNReal.coe_inj, NNReal.coe_mk, hfl, Int.cast_zero, zero_mul, sub_zero,
    Real.coe_toNNReal z (t₀.coe_nonneg.trans hz.1)]

/-- Continuity of `periodicExtension u t₀ ω hω` when `u` is continuous and satisfies the
gluing compatibility condition `u (t₀ + ω) = u t₀`. -/
theorem periodicExtension_continuous {X : Type*} [TopologicalSpace X]
    {u : ℝ≥0 → X} {t₀ ω : ℝ≥0} (hω : 0 < ω) (hu : Continuous u)
    (hmatch : u (t₀ + ω) = u t₀) :
    Continuous (periodicExtension u t₀ ω hω) := by
  have hω_pos : (0 : ℝ) < ω := NNReal.coe_pos.mpr hω
  have hF_per : Function.Periodic (periodicExtension u t₀ ω hω) (ω : ℝ) :=
    periodicExtension_periodic u t₀ hω
  have hbase : ∀ y ∈ Set.Ico (t₀ : ℝ) ((t₀ : ℝ) + (ω : ℝ)),
      ContinuousAt (periodicExtension u t₀ ω hω) y := by
    intro y hy
    rcases lt_or_eq_of_le hy.1 with hy_gt | rfl
    · refine (hu.comp continuous_real_toNNReal).continuousAt.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hy_gt hy.2] with z hz
      exact periodicExtension_eq_toNNReal_of_mem_Ico u hω ⟨hz.1.le, hz.2⟩
    · have hF0 : periodicExtension u t₀ ω hω (t₀ : ℝ) = u t₀ :=
        periodicExtension_eq_self_of_mem_Ico u hω le_rfl (lt_add_of_pos_right t₀ hω)
      rw [ContinuousAt, ← nhdsLT_sup_nhdsGE (t₀ : ℝ), Filter.tendsto_sup]
      refine ⟨?_, ?_⟩
      · have hg2_val : u ((t₀ : ℝ) + (ω : ℝ)).toNNReal =
            periodicExtension u t₀ ω hω (t₀ : ℝ) := by
          have hnn : ((t₀ : ℝ) + (ω : ℝ)).toNNReal = t₀ + ω := by
            rw [← NNReal.coe_inj, Real.coe_toNNReal _ (by positivity), NNReal.coe_add]
          rw [hnn, hmatch, hF0]
        have hg2 : Filter.Tendsto (fun z : ℝ ↦ u (z + (ω : ℝ)).toNNReal)
            (𝓝 (t₀ : ℝ)) (𝓝 (periodicExtension u t₀ ω hω (t₀ : ℝ))) := by
          rw [← hg2_val]
          exact (hu.comp
            (continuous_real_toNNReal.comp (continuous_id.add continuous_const))).continuousAt
        refine hg2.mono_left nhdsWithin_le_nhds |>.congr' ?_
        filter_upwards [Ico_mem_nhdsLT (by linarith : (t₀ : ℝ) - (ω : ℝ) < t₀)] with z hz
        rw [← hF_per z, periodicExtension_eq_toNNReal_of_mem_Ico u hω
          ⟨by linarith [hz.1], by linarith [hz.2]⟩]
      · have hg1_val : u (t₀ : ℝ).toNNReal = periodicExtension u t₀ ω hω (t₀ : ℝ) := by
          rw [Real.toNNReal_coe, hF0]
        have hg1 : Filter.Tendsto (fun z : ℝ ↦ u z.toNNReal)
            (𝓝 (t₀ : ℝ)) (𝓝 (periodicExtension u t₀ ω hω (t₀ : ℝ))) := by
          rw [← hg1_val]
          exact (hu.comp continuous_real_toNNReal).continuousAt
        refine hg1.mono_left nhdsWithin_le_nhds |>.congr' ?_
        filter_upwards [Ico_mem_nhdsGE (by linarith : (t₀ : ℝ) < (t₀ : ℝ) + (ω : ℝ))] with z hz
        exact (periodicExtension_eq_toNNReal_of_mem_Ico u hω hz).symm
  rw [continuous_iff_continuousAt]
  intro x
  let k : ℤ := ⌊(x - (t₀ : ℝ)) / (ω : ℝ)⌋
  have hy : ContinuousAt (periodicExtension u t₀ ω hω) (x - (k : ℝ) * (ω : ℝ)) :=
    hbase _ (sub_floor_div_mul_mem_Ico (t₀ : ℝ) hω_pos x)
  have hsub : ContinuousAt (fun t : ℝ ↦ t - (k : ℝ) * (ω : ℝ)) x :=
    continuousAt_id.sub continuousAt_const
  refine (hy.comp_of_eq hsub rfl).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ (hF_per.sub_int_mul_eq (x := t) k).symm)

/-- `periodicExtension u t₀ ω hω` is Bohr almost periodic whenever `u` is continuous and
satisfies `u (t₀ + ω) = u t₀`. -/
theorem periodicExtension_isAlmostPeriodic {X : Type*} [PseudoMetricSpace X]
    {u : ℝ≥0 → X} {t₀ ω : ℝ≥0} (hω : 0 < ω) (hu : Continuous u)
    (hmatch : u (t₀ + ω) = u t₀) :
    IsAlmostPeriodic (periodicExtension u t₀ ω hω) :=
  (periodicExtension_periodic u t₀ hω).isAlmostPeriodic (NNReal.coe_pos.mpr hω)
    (periodicExtension_continuous hω hu hmatch)

/-- Every continuous eventually periodic function on `ℝ≥0` (with positive period `ω > 0`) is
asymptotically almost periodic. -/
theorem isAsymptoticallyAlmostPeriodic_of_eventually_periodic {X : Type*} [PseudoMetricSpace X]
    {u : ℝ≥0 → X} {t₀ ω : ℝ≥0} (hω : 0 < ω) (hu : Continuous u)
    (hper : ∀ t : ℝ≥0, t₀ ≤ t → u (t + ω) = u t) :
    IsAsymptoticallyAlmostPeriodic u := by
  refine ⟨hu, periodicExtension u t₀ ω hω,
    periodicExtension_isAlmostPeriodic hω hu (hper t₀ le_rfl), ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop t₀] with t ht
  rw [periodicExtension_eq_of_le hω hper ht, dist_self]

end PeriodicExtension

/-! ### 6. Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- `Real.cos` is Bohr almost periodic. -/
theorem isAlmostPeriodic_cos : IsAlmostPeriodic Real.cos :=
  Real.cos_periodic.isAlmostPeriodic Real.two_pi_pos Real.continuous_cos

/-- `t ↦ Real.cos t + 1 / (t + 1)` on `ℝ≥0` is asymptotically almost periodic. -/
theorem isAsymptoticallyAlmostPeriodic_cos_add_inv :
    IsAsymptoticallyAlmostPeriodic (fun t : ℝ≥0 ↦ Real.cos t + 1 / ((t : ℝ) + 1)) := by
  have hcont : Continuous (fun t : ℝ≥0 ↦ Real.cos t + 1 / ((t : ℝ) + 1)) :=
    (Real.continuous_cos.comp NNReal.continuous_coe).add
      (continuous_const.div (NNReal.continuous_coe.add continuous_const) fun t ↦ by positivity)
  refine ⟨hcont, Real.cos, isAlmostPeriodic_cos, ?_⟩
  have hdist : (fun t : ℝ≥0 ↦ dist (Real.cos t + 1 / ((t : ℝ) + 1)) (Real.cos t)) =
      fun t : ℝ≥0 ↦ 1 / ((t : ℝ) + 1) := by
    ext t; rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
  rw [hdist]
  exact (tendsto_const_nhds.div_atTop (tendsto_id.atTop_add tendsto_const_nhds)).comp
    (Filter.tendsto_atTop_atTop.2 fun b ↦ ⟨⟨max b 0, le_max_right b 0⟩,
      fun x hx ↦ (le_max_left b 0).trans (NNReal.coe_le_coe.2 hx)⟩)

/-- The identity function on `ℝ` is continuous yet not Bohr almost periodic. -/
theorem not_isAlmostPeriodic_id : ¬ IsAlmostPeriodic (fun t : ℝ ↦ t) := by
  intro hid
  obtain ⟨C, hC⟩ := hid.bddAbove_range_dist
  have hle : |max C 0 + 1 - 0| ≤ C := hC (max C 0 + 1) 0
  rw [sub_zero, abs_of_nonneg (by positivity)] at hle
  linarith [le_max_left C 0]

/-- Non-periodic transient-to-cycle witness: `u t = t * (1 - t)` on `ℝ≥0` satisfies
`u (0 + 1) = u 0`, so its `1`-periodic extension from `[0, 1)` is Bohr almost periodic. -/
theorem periodicExtension_quadRamp_isAlmostPeriodic :
    IsAlmostPeriodic
      (periodicExtension (fun t : ℝ≥0 ↦ (t : ℝ) * (1 - (t : ℝ))) 0 1 zero_lt_one) :=
  periodicExtension_isAlmostPeriodic zero_lt_one
    (NNReal.continuous_coe.mul (continuous_const.sub NNReal.continuous_coe)) (by simp)

/-- Sharpness witness for the gluing compatibility condition in `periodicExtension_continuous`:
extending `u t = t` from `[0, 1)` with period `1` fails continuity at `1`. -/
theorem not_continuous_periodicExtension_id :
    ¬ Continuous (periodicExtension (fun t : ℝ≥0 ↦ (t : ℝ)) 0 1 zero_lt_one) := by
  let F : ℝ → ℝ := periodicExtension (fun t : ℝ≥0 ↦ (t : ℝ)) 0 1 zero_lt_one
  intro hF
  have hF1 : F 1 = 0 := by
    have hper0 := periodicExtension_periodic (fun t : ℝ≥0 ↦ (t : ℝ)) 0 zero_lt_one 0
    have h0 : F 0 = 0 := periodicExtension_eq_self_of_mem_Ico (fun t : ℝ≥0 ↦ (t : ℝ)) zero_lt_one
      (le_rfl : (0 : ℝ≥0) ≤ 0) (by simp : (0 : ℝ≥0) < 0 + 1)
    have h1 : ((1 : ℝ≥0) : ℝ) = 1 := rfl
    rw [h1, zero_add] at hper0
    exact hper0.trans h0
  have hlim : Filter.Tendsto F (𝓝[<] 1) (𝓝 0) := by
    have hlim' : Filter.Tendsto F (𝓝[<] 1) (𝓝 (F 1)) :=
      (hF.continuousAt (x := 1)).continuousWithinAt.tendsto
    rwa [hF1] at hlim'
  have hagree : Filter.Tendsto (fun x : ℝ ↦ x) (𝓝[<] 1) (𝓝 0) := by
    refine hlim.congr' ?_
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with x hx
    let xnn : ℝ≥0 := ⟨x, hx.1⟩
    have hx_lt : xnn < (0 : ℝ≥0) + 1 := by rw [zero_add]; exact NNReal.coe_lt_coe.1 hx.2
    exact periodicExtension_eq_self_of_mem_Ico (fun t : ℝ≥0 ↦ (t : ℝ)) zero_lt_one
      (bot_le : (0 : ℝ≥0) ≤ xnn) hx_lt
  have h01 : (0 : ℝ) = 1 :=
    tendsto_nhds_unique hagree continuousAt_id.continuousWithinAt.tendsto
  norm_num at h01

end Witnesses
