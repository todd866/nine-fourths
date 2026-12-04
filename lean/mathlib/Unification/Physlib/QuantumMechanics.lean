/-
Copyright (c) 2026 Gregory J. Loges, Matteo Cipollina, Krystian Nowakowski, Tom Ole Diem.
All rights reserved.
Released under Apache 2.0 license, reproduced in Bridges/PHYSLIB.md.
Authors: Adam Bornemann, Gregory J. Loges, Matteo Cipollina, Krystian Nowakowski, Tom Ole Diem
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.LinearPMap
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Unification.Physlib.QuantumInfo
import Unification.Physlib.Bridges
import Unification.Quantum.Effects
import Unification.Quantum.TomographyUncertainty
import Unification.WriteRate

/-!
# Port of Physlib's Hilbert-space observable uncertainty and effect-valued Born measures

Provenance (ported from Physlib and PhyslibAlpha):
* `Physlib/QuantumMechanics/Operators/Symmetric.lean` — `LinearPMap.IsSymmetric`,
  `LinearPMap.isSymmetric_def`;
* `Physlib/QuantumMechanics/Operators/StateObservables/IsEigenvector.lean` —
  `LinearPMap.IsEigenvector`;
* `Physlib/QuantumMechanics/Operators/StateObservables/ExpectedValue.lean` —
  `LinearPMap.expectedValue`, `LinearPMap.expectedValue_eq_inner`, `LinearPMap.centered`,
  `LinearPMap.centered_eq_zero_iff`, `LinearPMap.inner_state_centered_eq_zero`;
* `Physlib/QuantumMechanics/Operators/StateObservables/Variance.lean` —
  `LinearPMap.variance`, `LinearPMap.variance_eq_norm_sq_sub_expectedValue_sq`,
  `LinearPMap.variance_nonneg`, `LinearPMap.variance_eq_zero_iff_isEigenvector`,
  `LinearPMap.standardDeviation`, `LinearPMap.standardDeviation_sq`;
* `Physlib/QuantumMechanics/Operators/Covariance.lean` —
  `LinearPMap.covariance`, `LinearPMap.covariance_comm`,
  `LinearPMap.covariance_eq_re_symm_centered`, `LinearPMap.covariance_self_eq_variance`;
* `Physlib/QuantumMechanics/Operators/Uncertainty.lean` —
  `LinearPMap.inner_im_of_commutator_eq`,
  `LinearPMap.inner_norm_sq_eq_re_sq_add_commutator_half_sq`,
  `LinearPMap.centeredCommutatorExpectation`, `LinearPMap.rawCommutatorExpectation`,
  `LinearPMap.state_uncertainty_squared_of_centered_commutator`,
  `LinearPMap.state_uncertainty_squared_with_covariance_of_centered_commutator`,
  `LinearPMap.state_uncertainty_of_centered_commutator`;
* `PhyslibAlpha/ProbabilisticTheory/Measurement/EffectValuedMeasure.lean` &
  `PhyslibAlpha/ProbabilisticTheory/Measurement/BornRule.lean` —
  `RealEffectValuedMeasure`, `EffectValuedMeasure`, `EffectValuedMeasure.atomSum`,
  `EffectValuedMeasure.ofFintype`, `EffectValuedMeasure.map_union_of_disjoint`,
  `EffectValuedMeasure.coe_apply_eq_atomSum`, `EffectValuedMeasure.probabilityLaw`,
  `EffectValuedMeasure.probabilityLaw_apply`.

Upstream: https://github.com/leanprover-community/physlib, commit
`1b49d81f276190985bdbfa272af364e2db43965d` (3 December 2026), Lean `v4.36.0`, Mathlib `v4.36.0`.
Adapted to Lean `v4.34.1` and Mathlib commit `d13f23b7`.

Adaptations:
* every declaration lives under `Unification.Physlib`;
* `EffectValuedMeasure` is specialized from abstract `OrderUnitSpace` to the finite-dimensional
  effect interval `Quantum.Effect ι = Set.Icc (0 : Matrix ι ι ℂ) 1` and scalar interval `Prob`,
  pushed forward along Busch `Quantum.EffectProbability ι` functionals to a genuine
  `MeasureTheory.ProbabilityMeasure Ω`;
* Section C bridges `LinearPMap` expectations, variances and covariances on `EuclideanSpace ℂ ι`
  to `Quantum.obsMean`, `Quantum.obsVariance`, `Quantum.obsCovariance` and
  `WriteRate.energySpread`, and bridges `EffectValuedMeasure.probabilityLaw` to `POVM.measure`
  and `Quantum.EffectProbability.born_rule`.
-/

namespace Unification.Physlib

open Matrix MeasureTheory Function
open scoped ComplexOrder MatrixOrder BigOperators InnerProductSpace NNReal

noncomputable section

/-! ## A. Hilbert-space observables, covariance and Robertson–Schrödinger uncertainty -/

namespace QuantumOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- An unbounded/partial operator `T : H →ₗ.[ℂ] H` is symmetric if `⟪T x, y⟫_ℂ = ⟪x, T y⟫_ℂ`
on its domain. Upstream: `LinearPMap.IsSymmetric`. -/
def IsSymmetric (T : H →ₗ.[ℂ] H) : Prop :=
  ∀ x y : T.domain, ⟪T x, (y : H)⟫_ℂ = ⟪(x : H), T y⟫_ℂ

/-- A nonzero domain vector satisfying `T ψ = μ • ψ`. Upstream: `LinearPMap.IsEigenvector`. -/
def IsEigenvector (T : H →ₗ.[ℂ] H) (ψ : T.domain) (μ : ℂ) : Prop :=
  T ψ = μ • (ψ : H) ∧ (ψ : H) ≠ 0

lemma conj_inner_apply_self_eq_of_isSymmetric (T : H →ₗ.[ℂ] H) (hT : IsSymmetric T)
    (ψ : T.domain) :
    (starRingEnd ℂ) ⟪(ψ : H), T ψ⟫_ℂ = ⟪(ψ : H), T ψ⟫_ℂ := by
  rw [inner_conj_symm]
  exact hT ψ ψ

/-- Real expectation value `Re ⟪ψ, T ψ⟫_ℂ`. Upstream: `LinearPMap.expectedValue`. -/
def expectedValue (T : H →ₗ.[ℂ] H) (ψ : T.domain) : ℝ :=
  (⟪(ψ : H), T ψ⟫_ℂ).re

/-- For symmetric `T`, `⟪ψ, T ψ⟫_ℂ = (expectedValue T ψ : ℂ)`.
Upstream: `LinearPMap.expectedValue_eq_inner`. -/
lemma expectedValue_eq_inner (T : H →ₗ.[ℂ] H) (hT : IsSymmetric T) (ψ : T.domain) :
    ⟪(ψ : H), T ψ⟫_ℂ = (expectedValue T ψ : ℂ) := by
  have hre : ((⟪(ψ : H), T ψ⟫_ℂ).re : ℂ) = ⟪(ψ : H), T ψ⟫_ℂ :=
    Complex.conj_eq_iff_re.mp (conj_inner_apply_self_eq_of_isSymmetric T hT ψ)
  exact hre.symm

/-- Centered vector `T ψ - ⟨T⟩_ψ • ψ`. Upstream: `LinearPMap.centered`. -/
def centered (T : H →ₗ.[ℂ] H) (ψ : T.domain) : H :=
  T ψ - (expectedValue T ψ : ℂ) • (ψ : H)

lemma centered_eq_zero_iff (T : H →ₗ.[ℂ] H) (ψ : T.domain) :
    centered T ψ = 0 ↔ T ψ = (expectedValue T ψ : ℂ) • (ψ : H) := by
  unfold centered
  exact sub_eq_zero

/-- Upstream: `LinearPMap.inner_state_centered_eq_zero`. -/
lemma inner_state_centered_eq_zero (T : H →ₗ.[ℂ] H) (hT : IsSymmetric T)
    (ψ : T.domain) (hψ_norm : ‖(ψ : H)‖ = 1) :
    ⟪(ψ : H), centered T ψ⟫_ℂ = 0 := by
  unfold centered
  rw [inner_sub_right, inner_smul_right, expectedValue_eq_inner T hT ψ,
    inner_self_eq_norm_sq_to_K, hψ_norm]
  simp

/-- Variance `‖T ψ - ⟨T⟩_ψ ψ‖²`. Upstream: `LinearPMap.variance`. -/
def variance (T : H →ₗ.[ℂ] H) (ψ : T.domain) : ℝ :=
  ‖centered T ψ‖ ^ 2

lemma variance_nonneg (T : H →ₗ.[ℂ] H) (ψ : T.domain) : 0 ≤ variance T ψ :=
  sq_nonneg _

/-- For symmetric `T` and `‖ψ‖ = 1`, `variance T ψ = ‖T ψ‖² - ⟨T⟩_ψ²`.
Upstream: `LinearPMap.variance_eq_norm_sq_sub_expectedValue_sq`. -/
lemma variance_eq_norm_sq_sub_expectedValue_sq (T : H →ₗ.[ℂ] H) (hT : IsSymmetric T)
    (ψ : T.domain) (hψ_norm : ‖(ψ : H)‖ = 1) :
    variance T ψ = ‖T ψ‖ ^ 2 - expectedValue T ψ ^ 2 := by
  let μ := expectedValue T ψ
  let a : H := T ψ
  have hμ_right : ⟪(ψ : H), a⟫_ℂ = (μ : ℂ) := expectedValue_eq_inner T hT ψ
  have hμ_left : ⟪a, (ψ : H)⟫_ℂ = (μ : ℂ) := by
    simpa [inner_conj_symm] using congrArg star hμ_right
  have hre : (⟪a, (μ : ℂ) • (ψ : H)⟫_ℂ).re = μ ^ 2 := by
    rw [inner_smul_right, hμ_left]
    simp [sq]
  have hsmul : ‖(μ : ℂ) • (ψ : H)‖ ^ 2 = μ ^ 2 := by
    rw [norm_smul, hψ_norm]
    simp
  have hsub : ‖a - (μ : ℂ) • (ψ : H)‖ ^ 2 =
      ‖a‖ ^ 2 - 2 * (⟪a, (μ : ℂ) • (ψ : H)⟫_ℂ).re + ‖(μ : ℂ) • (ψ : H)‖ ^ 2 := by
    simpa using (norm_sub_sq (𝕜 := ℂ) a ((μ : ℂ) • (ψ : H)))
  unfold variance centered
  change ‖a - (μ : ℂ) • (ψ : H)‖ ^ 2 = ‖a‖ ^ 2 - μ ^ 2
  rw [hsub, hre, hsmul]
  ring

/-- Upstream: `LinearPMap.variance_eq_zero_iff_isEigenvector`. -/
lemma variance_eq_zero_iff_isEigenvector (T : H →ₗ.[ℂ] H)
    (ψ : T.domain) (hψ_norm : ‖(ψ : H)‖ = 1) :
    variance T ψ = 0 ↔ IsEigenvector T ψ (expectedValue T ψ : ℂ) := by
  unfold variance IsEigenvector
  rw [sq_eq_zero_iff, norm_eq_zero, centered_eq_zero_iff]
  refine ⟨fun h => ⟨h, fun h0 => ?_⟩, fun h => h.1⟩
  rw [h0, norm_zero] at hψ_norm
  norm_num at hψ_norm

/-- Standard deviation `√(variance T ψ)`. Upstream: `LinearPMap.standardDeviation`. -/
def standardDeviation (T : H →ₗ.[ℂ] H) (ψ : T.domain) : ℝ :=
  Real.sqrt (variance T ψ)

lemma standardDeviation_nonneg (T : H →ₗ.[ℂ] H) (ψ : T.domain) :
    0 ≤ standardDeviation T ψ :=
  Real.sqrt_nonneg _

@[simp]
lemma standardDeviation_sq (T : H →ₗ.[ℂ] H) (ψ : T.domain) :
    standardDeviation T ψ ^ 2 = variance T ψ :=
  Real.sq_sqrt (variance_nonneg T ψ)

/-- Covariance `Re ⟪centered A ψ, centered B ψ⟫_ℂ`. Upstream: `LinearPMap.covariance`. -/
def covariance (A B : H →ₗ.[ℂ] H) (ψ : A.domain) (hψB : (ψ : H) ∈ B.domain) : ℝ :=
  (⟪centered A ψ, centered B ⟨ψ, hψB⟩⟫_ℂ).re

/-- Upstream: `LinearPMap.covariance_comm`. -/
lemma covariance_comm (A B : H →ₗ.[ℂ] H) (ψ : A.domain) (hψB : (ψ : H) ∈ B.domain) :
    covariance A B ψ hψB = covariance B A ⟨ψ, hψB⟩ ψ.2 := by
  unfold covariance
  rw [← inner_conj_symm (centered B ⟨ψ, hψB⟩) (centered A ψ), Complex.conj_re]

/-- Upstream: `LinearPMap.covariance_eq_re_symm_centered`. -/
lemma covariance_eq_re_symm_centered (A B : H →ₗ.[ℂ] H)
    (ψ : A.domain) (hψB : (ψ : H) ∈ B.domain) :
    covariance A B ψ hψB =
      ((⟪centered A ψ, centered B ⟨ψ, hψB⟩⟫_ℂ +
        ⟪centered B ⟨ψ, hψB⟩, centered A ψ⟫_ℂ).re) / 2 := by
  let z : ℂ := ⟪centered A ψ, centered B ⟨ψ, hψB⟩⟫_ℂ
  have hz : ⟪centered B ⟨ψ, hψB⟩, centered A ψ⟫_ℂ = star z := by
    simp [z, inner_conj_symm]
  unfold covariance
  rw [hz]
  change z.re = (z + star z).re / 2
  simp [Complex.add_re, Complex.conj_re, add_self_div_two]

/-- Upstream: `LinearPMap.covariance_self_eq_variance`. -/
@[simp]
lemma covariance_self_eq_variance (A : H →ₗ.[ℂ] H) (ψ : A.domain) :
    covariance A A ψ ψ.2 = variance A ψ := by
  unfold covariance variance
  rw [inner_self_eq_norm_sq_to_K]
  simp [sq]

/-- Upstream: `LinearPMap.inner_im_of_commutator_eq`. -/
lemma inner_im_of_commutator_eq {u v : H} {c : ℝ}
    (h_comm : ⟪u, v⟫_ℂ - ⟪v, u⟫_ℂ = Complex.I * c) :
    (⟪u, v⟫_ℂ).im = c / 2 := by
  have hconj : (⟪v, u⟫_ℂ).im = -(⟪u, v⟫_ℂ).im := by
    rw [← inner_conj_symm v u, Complex.conj_im]
  have him := congrArg Complex.im h_comm
  simp only [Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, zero_add] at him
  rw [hconj] at him
  linarith

/-- Upstream: `LinearPMap.inner_norm_sq_eq_re_sq_add_commutator_half_sq`. -/
lemma inner_norm_sq_eq_re_sq_add_commutator_half_sq {u v : H} {c : ℝ}
    (h_comm : ⟪u, v⟫_ℂ - ⟪v, u⟫_ℂ = Complex.I * c) :
    ‖⟪u, v⟫_ℂ‖ ^ 2 = (⟪u, v⟫_ℂ).re ^ 2 + (c / 2) ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, inner_im_of_commutator_eq h_comm]
  ring

/-- Scalar commutator of the centered vectors. Upstream: `LinearPMap.centeredCommutatorExpectation`. -/
def centeredCommutatorExpectation (A B : H →ₗ.[ℂ] H)
    (ψ : A.domain) (hψB : (ψ : H) ∈ B.domain) : ℂ :=
  ⟪centered A ψ, centered B ⟨ψ, hψB⟩⟫_ℂ - ⟪centered B ⟨ψ, hψB⟩, centered A ψ⟫_ℂ

/-- Expectation of the raw commutator `[A, B]` in state `ψ`.
Upstream: `LinearPMap.rawCommutatorExpectation`. -/
def rawCommutatorExpectation (A B : H →ₗ.[ℂ] H)
    (ψ : A.domain) (hψB : (ψ : H) ∈ B.domain)
    (hBA : A ψ ∈ B.domain) (hAB : B ⟨ψ, hψB⟩ ∈ A.domain) : ℂ :=
  ⟪(ψ : H), A ⟨B ⟨ψ, hψB⟩, hAB⟩ - B ⟨A ψ, hBA⟩⟫_ℂ

/-- Squared Robertson uncertainty bound from a centered commutator identity.
Upstream: `LinearPMap.state_uncertainty_squared_of_centered_commutator`. -/
theorem state_uncertainty_squared_of_centered_commutator
    (A B : H →ₗ.[ℂ] H) (ψ : A.domain) (hψB : (ψ : H) ∈ B.domain) {c : ℝ}
    (h_centered : centeredCommutatorExpectation A B ψ hψB = Complex.I * c) :
    (|c| / 2) ^ 2 ≤ variance A ψ * variance B ⟨ψ, hψB⟩ := by
  unfold variance
  have him : |(⟪centered A ψ, centered B ⟨ψ, hψB⟩⟫_ℂ).im| ≤
      ‖centered A ψ‖ * ‖centered B ⟨ψ, hψB⟩‖ :=
    (Complex.abs_im_le_norm _).trans (norm_inner_le_norm _ _)
  rw [inner_im_of_commutator_eq h_centered, abs_div, Nat.abs_ofNat] at him
  nlinarith [abs_nonneg c, norm_nonneg (centered A ψ), norm_nonneg (centered B ⟨ψ, hψB⟩)]

/-- Strengthened Robertson–Schrödinger uncertainty bound with covariance.
Upstream: `LinearPMap.state_uncertainty_squared_with_covariance_of_centered_commutator`. -/
theorem state_uncertainty_squared_with_covariance_of_centered_commutator
    (A B : H →ₗ.[ℂ] H) (ψ : A.domain) (hψB : (ψ : H) ∈ B.domain) {c : ℝ}
    (h_centered : centeredCommutatorExpectation A B ψ hψB = Complex.I * c) :
    (covariance A B ψ hψB) ^ 2 + (c / 2) ^ 2 ≤ variance A ψ * variance B ⟨ψ, hψB⟩ := by
  unfold variance covariance
  rw [← inner_norm_sq_eq_re_sq_add_commutator_half_sq h_centered]
  have hcs := norm_inner_le_norm (𝕜 := ℂ) (centered A ψ) (centered B ⟨ψ, hψB⟩)
  nlinarith [norm_nonneg ⟪centered A ψ, centered B ⟨ψ, hψB⟩⟫_ℂ,
    norm_nonneg (centered A ψ), norm_nonneg (centered B ⟨ψ, hψB⟩)]

/-- Standard-deviation Robertson uncertainty bound.
Upstream: `LinearPMap.state_uncertainty_of_centered_commutator`. -/
theorem state_uncertainty_of_centered_commutator
    (A B : H →ₗ.[ℂ] H) (ψ : A.domain) (hψB : (ψ : H) ∈ B.domain) {c : ℝ}
    (h_centered : centeredCommutatorExpectation A B ψ hψB = Complex.I * c) :
    |c| / 2 ≤ standardDeviation A ψ * standardDeviation B ⟨ψ, hψB⟩ := by
  have hsq := state_uncertainty_squared_of_centered_commutator A B ψ hψB h_centered
  have h0 : 0 ≤ |c| / 2 := by positivity
  unfold standardDeviation
  rw [← Real.sqrt_mul (variance_nonneg A ψ), ← Real.sqrt_sq h0]
  exact Real.sqrt_le_sqrt hsq

end QuantumOperators

/-! ## B. Finite-outcome effect-valued measures and Born probability laws -/

/-- A scalar effect-valued measure on `ℝ` (`Prob = unitInterval`).
Upstream: `EffectValuedMeasure Ω ℝ`. -/
structure RealEffectValuedMeasure (Ω : Type*) [MeasurableSpace Ω] where
  toFun : ∀ s : Set Ω, MeasurableSet s → Prob
  map_empty' : toFun ∅ .empty = 0
  map_univ' : toFun .univ .univ = 1
  countably_additive' : ∀ (s : ℕ → Set Ω) (hs : ∀ n, MeasurableSet (s n)),
    Pairwise (Disjoint on s) →
      IsLUB (Set.range fun N => ∑ n ∈ Finset.range N, ((toFun (s n) (hs n) : Prob) : ℝ))
        ((toFun (⋃ n, s n) (.iUnion hs) : Prob) : ℝ)

namespace RealEffectValuedMeasure

variable {Ω : Type*} [MeasurableSpace Ω]

instance : CoeFun (RealEffectValuedMeasure Ω) fun _ => ∀ s : Set Ω, MeasurableSet s → Prob where
  coe ν := ν.toFun

@[simp] lemma map_empty (ν : RealEffectValuedMeasure Ω) : ν ∅ .empty = 0 := ν.map_empty'
@[simp] lemma map_univ (ν : RealEffectValuedMeasure Ω) : ν .univ .univ = 1 := ν.map_univ'

/-- Upstream: `EffectValuedMeasure.ofReal_iUnion`. -/
lemma ofReal_iUnion (ν : RealEffectValuedMeasure Ω) ⦃s : ℕ → Set Ω⦄
    (hs : ∀ n, MeasurableSet (s n)) (hd : Pairwise (Disjoint on s)) :
    ENNReal.ofReal ((ν (⋃ n, s n) (.iUnion hs) : Prob) : ℝ) =
      ∑' n, ENNReal.ofReal ((ν (s n) (hs n) : Prob) : ℝ) := by
  have h0 (n : ℕ) : 0 ≤ ((ν (s n) (hs n) : Prob) : ℝ) := (ν (s n) (hs n)).2.1
  have hsum := (hasSum_iff_tendsto_nat_of_nonneg h0 _).mpr <| tendsto_atTop_isLUB
    ((Finset.sum_mono_set_of_nonneg h0).comp Finset.range_mono) (ν.countably_additive' s hs hd)
  rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg h0 hsum.summable]

/-- Upstream: `EffectValuedMeasure.toMeasure`. -/
def toMeasure (ν : RealEffectValuedMeasure Ω) : Measure Ω :=
  Measure.ofMeasurable (fun s hs => ENNReal.ofReal ((ν s hs : Prob) : ℝ))
    (by simp) ν.ofReal_iUnion

@[simp]
lemma toMeasure_apply (ν : RealEffectValuedMeasure Ω) (s : Set Ω) (hs : MeasurableSet s) :
    ν.toMeasure s = ENNReal.ofReal ((ν s hs : Prob) : ℝ) :=
  Measure.ofMeasurable_apply _ hs

instance isProbabilityMeasure_toMeasure (ν : RealEffectValuedMeasure Ω) :
    IsProbabilityMeasure ν.toMeasure :=
  ⟨by simp [toMeasure_apply _ _ .univ]⟩

/-- Upstream: `EffectValuedMeasure.toProbabilityMeasure`. -/
def toProbabilityMeasure (ν : RealEffectValuedMeasure Ω) : ProbabilityMeasure Ω :=
  ⟨ν.toMeasure, inferInstance⟩

end RealEffectValuedMeasure

/-- A matrix-effect-valued measure with outcomes in `Ω` valued in `Quantum.Effect ι`
(`Set.Icc (0 : Matrix ι ι ℂ) 1`), ordered by Löwner order on `Matrix ι ι ℂ`.
Upstream: `EffectValuedMeasure Ω E`. -/
structure EffectValuedMeasure (Ω : Type*) [MeasurableSpace Ω]
    (ι : Type*) [Fintype ι] [DecidableEq ι] where
  toFun : ∀ s : Set Ω, MeasurableSet s → Quantum.Effect ι
  map_empty' : toFun ∅ .empty = ⟨0, le_rfl, zero_le_one⟩
  map_univ' : toFun .univ .univ = ⟨1, zero_le_one, le_rfl⟩
  countably_additive' : ∀ (s : ℕ → Set Ω) (hs : ∀ n, MeasurableSet (s n)),
    Pairwise (Disjoint on s) →
      IsLUB (Set.range fun N => ∑ n ∈ Finset.range N, (toFun (s n) (hs n) : Matrix ι ι ℂ))
        (toFun (⋃ n, s n) (.iUnion hs) : Matrix ι ι ℂ)

namespace EffectValuedMeasure

section General

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]

instance : CoeFun (EffectValuedMeasure Ω ι)
    fun _ => ∀ s : Set Ω, MeasurableSet s → Quantum.Effect ι where
  coe M := M.toFun

@[simp]
lemma map_empty (M : EffectValuedMeasure Ω ι) :
    (M ∅ .empty : Matrix ι ι ℂ) = 0 := congrArg Subtype.val M.map_empty'

@[simp]
lemma map_univ (M : EffectValuedMeasure Ω ι) :
    (M .univ .univ : Matrix ι ι ℂ) = 1 := congrArg Subtype.val M.map_univ'

/-- Finite additivity on disjoint events. Upstream: `EffectValuedMeasure.map_union_of_disjoint`. -/
lemma map_union_of_disjoint (M : EffectValuedMeasure Ω ι) {s t : Set Ω}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hd : Disjoint s t) :
    (M (s ∪ t) (hs.union ht) : Matrix ι ι ℂ) =
      (M s hs : Matrix ι ι ℂ) + (M t ht : Matrix ι ι ℂ) := by
  let u : ℕ → Set Ω := fun n => if n = 0 then s else if n = 1 then t else ∅
  have hu (n : ℕ) : MeasurableSet (u n) := by unfold u; split_ifs <;> simp [hs, ht]
  have hud : Pairwise (Disjoint on u) := fun i j hij => by
    simp only [Function.onFun, u]; split_ifs <;> simp_all [hd.symm]
  have hU : ⋃ n, u n = s ∪ t := by
    ext x; simp only [Set.mem_iUnion, Set.mem_union, u]
    exact ⟨fun ⟨n, hn⟩ => by split_ifs at hn <;> simp_all,
      fun h => h.elim (fun h => ⟨0, by simpa⟩) fun h => ⟨1, by simpa⟩⟩
  have hsum (n : ℕ) : ∑ k ∈ Finset.range (n + 2), (M (u k) (hu k) : Matrix ι ι ℂ) =
      (M s hs : Matrix ι ι ℂ) + (M t ht : Matrix ι ι ℂ) := by
    induction n with
    | zero => simp [Finset.sum_range_succ, u]
    | succ n ih => simp [Finset.sum_range_succ _ (n + 2), ih, u]
  have hmono : Monotone fun n => ∑ k ∈ Finset.range n, (M (u k) (hu k) : Matrix ι ι ℂ) :=
    (Finset.sum_mono_set_of_nonneg fun k => (M (u k) (hu k)).2.1).comp Finset.range_mono
  have hlub := M.countably_additive' u hu hud
  have heq_union : (M (⋃ n, u n) (.iUnion hu) : Matrix ι ι ℂ) =
      (M (s ∪ t) (hs.union ht) : Matrix ι ι ℂ) := by
    congr 1; exact Subtype.ext (by simp [hU])
  -- Avoid `congr` on `MeasurableSet` proof relevance by using `cases hU`:
  clear heq_union
  have hlub' : IsLUB (Set.range fun N => ∑ n ∈ Finset.range N, (M (u n) (hu n) : Matrix ι ι ℂ))
      (M (s ∪ t) (hs.union ht) : Matrix ι ι ℂ) := by
    have hcongr : M (⋃ n, u n) (.iUnion hu) = M (s ∪ t) (hs.union ht) := by
      congr 1
    simpa [hcongr] using hlub
  exact hlub'.unique (IsGreatest.isLUB ⟨⟨2, hsum 0⟩, Set.forall_mem_range.2 fun n =>
    (hmono (Nat.le_add_right n 2)).trans (hsum n).le⟩)

end General

section FiniteOutcome

variable {Ω ι : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype ι] [DecidableEq ι]

/-- Outcomes of `s` as a `Finset Ω`. Upstream: `EffectValuedMeasure.eventFinset`. -/
def eventFinset (s : Set Ω) : Finset Ω :=
  open Classical in Finset.univ.filter (· ∈ s)

/-- Sum of atomic effects over `s`. Upstream: `EffectValuedMeasure.atomSum`. -/
def atomSum (a : Ω → Quantum.Effect ι) (s : Set Ω) : Matrix ι ι ℂ :=
  ∑ x ∈ eventFinset s, (a x : Matrix ι ι ℂ)

omit [MeasurableSpace Ω] [MeasurableSingletonClass Ω] in
lemma atomSum_nonneg (a : Ω → Quantum.Effect ι) (s : Set Ω) : 0 ≤ atomSum a s :=
  Finset.sum_nonneg fun x _ => (a x).2.1

omit [MeasurableSpace Ω] [MeasurableSingletonClass Ω] in
lemma atomSum_mono (a : Ω → Quantum.Effect ι) {s t : Set Ω} (hst : s ⊆ t) :
    atomSum a s ≤ atomSum a t := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro x hx
    simp only [eventFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hst hx
  · exact fun x _ _ => (a x).2.1

omit [MeasurableSpace Ω] [MeasurableSingletonClass Ω] in
lemma atomSum_univ (a : Ω → Quantum.Effect ι) :
    atomSum a Set.univ = ∑ x : Ω, (a x : Matrix ι ι ℂ) := by
  simp [atomSum, eventFinset]

omit [MeasurableSpace Ω] [MeasurableSingletonClass Ω] in
lemma atomSum_partialSums (a : Ω → Quantum.Effect ι) (s : ℕ → Set Ω)
    (hd : Pairwise (Disjoint on s)) (N : ℕ) :
    (∑ n ∈ Finset.range N, atomSum a (s n)) = atomSum a (⋃ n < N, s n) := by
  classical
  let t : ℕ → Finset Ω := fun n => eventFinset (s n)
  have ht : Set.PairwiseDisjoint (↑(Finset.range N) : Set ℕ) t := by
    intro i _ j _ hij
    change Disjoint (t i) (t j)
    rw [Finset.disjoint_left]
    intro x hxi hxj
    exact Set.disjoint_left.1 (hd hij)
      (by simpa [t, eventFinset] using hxi) (by simpa [t, eventFinset] using hxj)
  unfold atomSum
  rw [← Finset.sum_biUnion ht]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext x
  simp [t, eventFinset]

omit [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Fintype ι] [DecidableEq ι] in
lemma exists_partialUnion_eq_iUnion (s : ℕ → Set Ω) :
    ∃ N, (⋃ n < N, s n) = ⋃ n, s n := by
  let P : ℕ →o Set Ω := ⟨fun N => ⋃ n < N, s n, fun _ _ h =>
    Set.iUnion₂_subset fun n hn => Set.subset_iUnion₂_of_subset n (lt_of_lt_of_le hn h) le_rfl⟩
  obtain ⟨N, hN⟩ := WellFoundedGT.monotone_chain_condition P
  refine ⟨N, (Set.iUnion₂_subset fun n _ => Set.subset_iUnion s n).antisymm
    (Set.iUnion_subset fun n => ?_)⟩
  rw [show (⋃ k < N, s k) = P (max N (n + 1)) from hN _ (le_max_left _ _)]
  exact Set.subset_iUnion₂ (s := fun k (_ : k < max N (n + 1)) => s k) n (by omega)

omit [MeasurableSingletonClass Ω] in
/-- A normalized finite family of atomic effects as an `EffectValuedMeasure`.
Upstream: `EffectValuedMeasure.ofFintype`. -/
def ofFintype (a : Ω → Quantum.Effect ι) (ha : ∑ x : Ω, (a x : Matrix ι ι ℂ) = 1) :
    EffectValuedMeasure Ω ι where
  toFun s _ := ⟨atomSum a s, atomSum_nonneg a s, by
    rw [← ha, ← atomSum_univ]
    exact atomSum_mono a (Set.subset_univ s)⟩
  map_empty' := Subtype.ext (by simp [atomSum, eventFinset])
  map_univ' := Subtype.ext (atomSum_univ a |>.trans ha)
  countably_additive' s _ hd := by
    change IsLUB (Set.range fun n => ∑ k ∈ Finset.range n, atomSum a (s k))
      (atomSum a (⋃ k, s k))
    obtain ⟨N, hN⟩ := exists_partialUnion_eq_iUnion s
    have hpartial (n : ℕ) :
        (∑ k ∈ Finset.range n, atomSum a (s k)) = atomSum a (⋃ k < n, s k) :=
      atomSum_partialSums a s hd n
    refine ⟨Set.forall_mem_range.2 fun n => ?_, fun b hb => ?_⟩
    · rw [hpartial]
      exact atomSum_mono a (Set.iUnion₂_subset fun k _ => Set.subset_iUnion s k)
    · apply hb
      refine ⟨N, ?_⟩
      change (∑ k ∈ Finset.range N, atomSum a (s k)) = atomSum a (⋃ k, s k)
      rw [hpartial, hN]

omit [MeasurableSingletonClass Ω] in
@[simp]
lemma coe_ofFintype_apply (a : Ω → Quantum.Effect ι) (ha : ∑ x : Ω, (a x : Matrix ι ι ℂ) = 1)
    (s : Set Ω) (hs : MeasurableSet s) :
    ((ofFintype a ha) s hs : Matrix ι ι ℂ) = atomSum a s := rfl

omit [MeasurableSingletonClass Ω] in
lemma coe_ofFintype_singleton [DecidableEq Ω] (a : Ω → Quantum.Effect ι)
    (ha : ∑ x : Ω, (a x : Matrix ι ι ℂ) = 1) (x : Ω) (hx : MeasurableSet ({x} : Set Ω)) :
    ((ofFintype a ha) {x} hx : Matrix ι ι ℂ) = a x := by
  rw [coe_ofFintype_apply, atomSum]
  have hev : eventFinset ({x} : Set Ω) = {x} := by
    ext y; simp [eventFinset]
  rw [hev, Finset.sum_singleton]

omit [Fintype Ω] in
lemma coe_apply_finset (M : EffectValuedMeasure Ω ι) (t : Finset Ω) :
    (M t t.measurableSet : Matrix ι ι ℂ) =
      ∑ x ∈ t, (M {x} (measurableSet_singleton x) : Matrix ι ι ℂ) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert x t hxt ih =>
    have hunion := map_union_of_disjoint M (measurableSet_singleton x) t.measurableSet
      (Set.disjoint_singleton_left.2 hxt)
    have hset : (↑(insert x t) : Set Ω) = {x} ∪ (t : Set Ω) :=
      (Finset.coe_insert x t).trans (Set.insert_eq x (t : Set Ω))
    have hcongr : M (↑(insert x t) : Set Ω) (insert x t).measurableSet =
        M ({x} ∪ ↑t) ((measurableSet_singleton x).union t.measurableSet) := by
      congr 1
    rw [Finset.sum_insert hxt, ← ih, ← hunion, hcongr]

/-- Upstream: `EffectValuedMeasure.coe_apply_eq_atomSum`. -/
lemma coe_apply_eq_atomSum (M : EffectValuedMeasure Ω ι) (s : Set Ω) (hs : MeasurableSet s) :
    (M s hs : Matrix ι ι ℂ) = atomSum (fun x => M {x} (measurableSet_singleton x)) s := by
  have hevent : (↑(eventFinset s) : Set Ω) = s := by ext; simp [eventFinset]
  have hcongr : M s hs = M (↑(eventFinset s)) (eventFinset s).measurableSet := by
    congr 1; exact hevent.symm
  rw [atomSum, ← coe_apply_finset, hcongr]

omit [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] in
lemma trace_re_mul_nonneg_of_posSemidef {ρ B : Matrix ι ι ℂ}
    (hρ : ρ.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (ρ * B).trace.re := by
  obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  change B = Cᴴ * C at hC
  have htr : (ρ * B).trace = (C * ρ * Cᴴ).trace := by
    rw [hC, ← Matrix.mul_assoc, Matrix.trace_mul_cycle, Matrix.mul_assoc]
  rw [htr]
  exact (Complex.nonneg_iff.mp (hρ.mul_mul_conjTranspose_same C).trace_nonneg).1

/-- Scalarizing a finite-outcome `EffectValuedMeasure` along a Busch `Quantum.EffectProbability`.
Upstream: `EffectValuedMeasure.scalarize`. -/
def scalarize (M : EffectValuedMeasure Ω ι) (μ : Quantum.EffectProbability ι) :
    RealEffectValuedMeasure Ω where
  toFun s hs := ⟨(μ.prob (M s hs) : ℝ), (μ.prob (M s hs)).2, by
    obtain ⟨ρ, hρ_psd, hρ_tr, hborn⟩ := μ.born_rule
    have hprob : (μ.prob (M s hs) : ℝ) = (ρ * (M s hs : Matrix ι ι ℂ)).trace.re := by
      have := congrArg Complex.re (hborn (M s hs))
      simpa using this
    rw [hprob]
    have hle : (M s hs : Matrix ι ι ℂ) ≤ 1 := (M s hs).2.2
    have hdiff : (1 - (M s hs : Matrix ι ι ℂ)).PosSemidef := Matrix.le_iff.mp hle
    have htr := trace_re_mul_nonneg_of_posSemidef hρ_psd hdiff
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, Complex.sub_re, hρ_tr,
      Complex.one_re] at htr
    linarith⟩
  map_empty' := by
    apply Subtype.ext
    obtain ⟨ρ, _, _, hborn⟩ := μ.born_rule
    have hprob : (μ.prob (M ∅ .empty) : ℝ) = (ρ * (M ∅ .empty : Matrix ι ι ℂ)).trace.re := by
      have := congrArg Complex.re (hborn (M ∅ .empty))
      simpa using this
    change (μ.prob (M ∅ .empty) : ℝ) = 0
    rw [hprob, M.map_empty, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re]
  map_univ' := by
    apply Subtype.ext
    change (μ.prob (M .univ .univ) : ℝ) = 1
    have hu : M .univ .univ = ⟨1, zero_le_one, le_rfl⟩ := M.map_univ'
    rw [hu, μ.normalized]
    exact NNReal.coe_one
  countably_additive' s hs hd := by
    obtain ⟨ρ, hρ_psd, _, hborn⟩ := μ.born_rule
    have hprob (E : Quantum.Effect ι) : (μ.prob E : ℝ) = (ρ * E.val).trace.re := by
      have := congrArg Complex.re (hborn E)
      simpa using this
    obtain ⟨N, hN⟩ := exists_partialUnion_eq_iUnion s
    have hmeas_lt (n : ℕ) : MeasurableSet (⋃ k < n, s k) :=
      MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ => hs k
    have hpartial (n : ℕ) :
        (∑ k ∈ Finset.range n, (μ.prob (M (s k) (hs k)) : ℝ)) =
          (μ.prob (M (⋃ k < n, s k) (hmeas_lt n)) : ℝ) := by
      simp_rw [hprob, ← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum]
      apply congrArg (fun X : Matrix ι ι ℂ => (ρ * X).trace.re)
      rw [coe_apply_eq_atomSum M (⋃ k < n, s k)]
      simp_rw [coe_apply_eq_atomSum M (s _)]
      exact atomSum_partialSums _ s hd n
    have hmono_prob {A B : Quantum.Effect ι} (hAB : (A : Matrix ι ι ℂ) ≤ B) :
        (μ.prob A : ℝ) ≤ (μ.prob B : ℝ) := by
      rw [hprob A, hprob B]
      have hdiff : ((B : Matrix ι ι ℂ) - A).PosSemidef := Matrix.le_iff.mp hAB
      have htr := trace_re_mul_nonneg_of_posSemidef hρ_psd hdiff
      rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at htr
      linarith
    refine ⟨Set.forall_mem_range.2 fun n => ?_, fun b hb => ?_⟩
    · dsimp only
      rw [hpartial n]
      apply hmono_prob
      rw [coe_apply_eq_atomSum, coe_apply_eq_atomSum]
      exact atomSum_mono _ (Set.iUnion₂_subset fun k _ => Set.subset_iUnion s k)
    · apply hb
      refine ⟨N, ?_⟩
      dsimp only
      rw [hpartial N]
      congr 2
      congr 1

/-- Born probability measure on `Ω` induced by `M` in Busch state `μ`.
Upstream: `EffectValuedMeasure.probabilityLaw`. -/
def probabilityLaw (M : EffectValuedMeasure Ω ι) (μ : Quantum.EffectProbability ι) :
    ProbabilityMeasure Ω :=
  (M.scalarize μ).toProbabilityMeasure

/-- Upstream: `EffectValuedMeasure.probabilityLaw_apply`. -/
@[simp]
lemma probabilityLaw_apply (M : EffectValuedMeasure Ω ι) (μ : Quantum.EffectProbability ι)
    (s : Set Ω) (hs : MeasurableSet s) :
    (M.probabilityLaw μ : Measure Ω) s = ENNReal.ofReal (μ.prob (M s hs) : ℝ) :=
  RealEffectValuedMeasure.toMeasure_apply _ s hs

end FiniteOutcome

end EffectValuedMeasure

/-! ## C. Bridges to `Quantum.TomographyUncertainty`, `WriteRate` and `POVM` -/

namespace QuantumMechanicsBridges

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Globally-defined partial linear operator on `EuclideanSpace ℂ ι` induced by a `HermitianMat`. -/
def toLinearPMap (X : HermitianMat ι ℂ) : EuclideanSpace ℂ ι →ₗ.[ℂ] EuclideanSpace ℂ ι where
  domain := ⊤
  toFun :=
    { toFun := fun v => WithLp.toLp 2 (X.mat *ᵥ (v : EuclideanSpace ℂ ι).ofLp)
      map_add' := fun u v => by
        ext i; simp [Matrix.mulVec_add]
      map_smul' := fun c v => by
        ext i; simp [Matrix.mulVec_smul] }

omit [DecidableEq ι] in
@[simp]
lemma toLinearPMap_apply_ofLp (X : HermitianMat ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    ((toLinearPMap X) ⟨ψ, trivial⟩).ofLp = X.mat *ᵥ ψ.ofLp := rfl

omit [DecidableEq ι] in
lemma inner_toLinearPMap_right (X : HermitianMat ι ℂ) (ψ φ : EuclideanSpace ℂ ι) :
    ⟪ψ, (toLinearPMap X) ⟨φ, trivial⟩⟫_ℂ = star ψ.ofLp ⬝ᵥ (X.mat *ᵥ φ.ofLp) := by
  rw [PiLp.inner_apply]
  simp only [toLinearPMap_apply_ofLp, RCLike.inner_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.star_apply, Complex.star_def, mul_comm]

omit [DecidableEq ι] in
lemma toLinearPMap_isSymmetric (X : HermitianMat ι ℂ) :
    QuantumOperators.IsSymmetric (toLinearPMap X) := by
  rintro ⟨x, _⟩ ⟨y, _⟩
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp only [toLinearPMap_apply_ofLp, RCLike.inner_apply]
  change y.ofLp ⬝ᵥ star (X.mat *ᵥ x.ofLp) = (X.mat *ᵥ y.ofLp) ⬝ᵥ star x.ofLp
  rw [dotProduct_comm, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, X.H.eq, dotProduct_comm]

/-- Bridge: On any unit ket `ψ : EuclideanSpace ℂ ι` (`‖ψ‖ = 1`), Physlib's `expectedValue` and
`variance` for `toLinearPMap X` equal `Quantum.obsMean` and `Quantum.obsVariance` on the pure
projector `vecMulVec ψ.ofLp (star ψ.ofLp)`. -/
theorem expectedValue_and_variance_eq_obs (X : HermitianMat ι ℂ)
    (ψ : EuclideanSpace ℂ ι) (hψ : ‖ψ‖ = 1) :
    let ρ := Matrix.vecMulVec ψ.ofLp (star ψ.ofLp)
    QuantumOperators.expectedValue (toLinearPMap X) ⟨ψ, trivial⟩ = Quantum.obsMean ρ X.mat ∧
      QuantumOperators.variance (toLinearPMap X) ⟨ψ, trivial⟩ = Quantum.obsVariance ρ X.mat := by
  intro ρ
  have hnorm_dot : star ψ.ofLp ⬝ᵥ ψ.ofLp = 1 := by
    have h1 : ⟪ψ, ψ⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hψ]
      simp
    rw [PiLp.inner_apply] at h1
    rw [← h1]
    simp only [dotProduct, RCLike.inner_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hmean : QuantumOperators.expectedValue (toLinearPMap X) ⟨ψ, trivial⟩ =
      Quantum.obsMean ρ X.mat := by
    unfold QuantumOperators.expectedValue Quantum.obsMean
    rw [Matrix.trace_mul_comm, Quantum.trace_mul_vecMulVec_self_star]
    change (⟪ψ, (toLinearPMap X) ⟨ψ, trivial⟩⟫_ℂ).re = _
    rw [inner_toLinearPMap_right]
  refine ⟨hmean, ?_⟩
  rw [QuantumOperators.variance_eq_norm_sq_sub_expectedValue_sq _
    (toLinearPMap_isSymmetric X) ⟨ψ, trivial⟩ hψ, hmean]
  unfold Quantum.obsVariance Quantum.obsCentered
  rw [Matrix.trace_mul_comm, Quantum.trace_mul_vecMulVec_self_star]
  have hnorm_T : ‖(toLinearPMap X) ⟨ψ, trivial⟩‖ ^ 2 =
      (star ψ.ofLp ⬝ᵥ ((X.mat ^ 2) *ᵥ ψ.ofLp)).re := by
    have hre : ‖(toLinearPMap X) ⟨ψ, trivial⟩‖ ^ 2 =
        (⟪(toLinearPMap X) ⟨ψ, trivial⟩, (toLinearPMap X) ⟨ψ, trivial⟩⟫_ℂ).re :=
      (inner_self_eq_norm_sq (𝕜 := ℂ) ((toLinearPMap X) ⟨ψ, trivial⟩)).symm
    rw [hre]
    congr 1
    calc ⟪(toLinearPMap X) ⟨ψ, trivial⟩, (toLinearPMap X) ⟨ψ, trivial⟩⟫_ℂ
        = star (X.mat *ᵥ ψ.ofLp) ⬝ᵥ (X.mat *ᵥ ψ.ofLp) := by
            rw [PiLp.inner_apply]
            simp only [toLinearPMap_apply_ofLp, dotProduct, RCLike.inner_apply]
            exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      _ = (star ψ.ofLp ᵥ* X.matᴴ) ⬝ᵥ (X.mat *ᵥ ψ.ofLp) := by rw [Matrix.star_mulVec]
      _ = star ψ.ofLp ⬝ᵥ (X.matᴴ *ᵥ (X.mat *ᵥ ψ.ofLp)) :=
            (Matrix.dotProduct_mulVec _ _ _).symm
      _ = star ψ.ofLp ⬝ᵥ ((X.mat ^ 2) *ᵥ ψ.ofLp) := by
            rw [X.H.eq, Matrix.mulVec_mulVec, sq]
  rw [hnorm_T]
  set μ := Quantum.obsMean ρ X.mat
  have hexp_sq : (X.mat - (μ : ℂ) • (1 : Matrix ι ι ℂ)) ^ 2 =
      X.mat ^ 2 - (2 * μ : ℂ) • X.mat + (μ ^ 2 : ℂ) • (1 : Matrix ι ι ℂ) := by
    have h2 : (2 * μ : ℂ) • X.mat = (μ : ℂ) • X.mat + (μ : ℂ) • X.mat := by
      rw [← add_smul]; congr 1; push_cast; ring
    have hμsq : (μ ^ 2 : ℂ) • (1 : Matrix ι ι ℂ) = (μ : ℂ) • ((μ : ℂ) • (1 : Matrix ι ι ℂ)) := by
      rw [smul_smul]; congr 1; push_cast; ring
    rw [h2, hμsq]
    simp only [sq, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, smul_sub]
    abel
  have hXdot : (star ψ.ofLp ⬝ᵥ (X.mat *ᵥ ψ.ofLp)).re = μ := by
    rw [← hmean]
    change _ = (⟪ψ, (toLinearPMap X) ⟨ψ, trivial⟩⟫_ℂ).re
    rw [inner_toLinearPMap_right]
  rw [hexp_sq, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_add, dotProduct_sub, dotProduct_smul, dotProduct_smul,
    hnorm_dot, smul_eq_mul, smul_eq_mul, mul_one]
  simp only [Complex.add_re, Complex.sub_re]
  have h2μ : ((2 * (μ : ℂ)) * (star ψ.ofLp ⬝ᵥ (X.mat *ᵥ ψ.ofLp))).re = 2 * μ ^ 2 := by
    have hcast : 2 * (μ : ℂ) = ((2 * μ : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hXdot]
    ring
  have hμ2 : (((μ : ℂ) ^ 2)).re = μ ^ 2 := by
    have hcast : (μ : ℂ) ^ 2 = ((μ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.ofReal_re]
  linarith

/-- Coherent superposition `ψ_p(i) = √(p_i)` of a probability distribution `p : ProbDist ι`. -/
def coherentState (p : Landauer.ProbDist ι) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 fun i => (Real.sqrt (p.prob i) : ℂ)

omit [DecidableEq ι] in
lemma coherentState_norm (p : Landauer.ProbDist ι) : ‖coherentState p‖ = 1 := by
  have hsq : ‖coherentState p‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hterm (i : ι) : ‖((coherentState p).ofLp i)‖ ^ 2 = p.prob i := by
      change ‖((Real.sqrt (p.prob i) : ℂ))‖ ^ 2 = p.prob i
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (p.nonneg i)]
    simp_rw [hterm]
    exact p.sum_eq_one
  nlinarith [norm_nonneg (coherentState p)]

/-- Bridge: Physlib's `expectedValue` and `standardDeviation` of a diagonal Hamiltonian
`HermitianMat.diagonal E` in `coherentState p` equal `WriteRate.meanEnergy p E` and
`WriteRate.energySpread p E`. -/
theorem diagonal_standardDeviation_eq_energySpread (p : Landauer.ProbDist ι) (E : ι → ℝ) :
    QuantumOperators.expectedValue (toLinearPMap (HermitianMat.diagonal E))
        ⟨coherentState p, trivial⟩ = WriteRate.meanEnergy p E ∧
      QuantumOperators.standardDeviation (toLinearPMap (HermitianMat.diagonal E))
        ⟨coherentState p, trivial⟩ = WriteRate.energySpread p E := by
  have hmean :
      QuantumOperators.expectedValue (toLinearPMap (HermitianMat.diagonal E))
        ⟨coherentState p, trivial⟩ = WriteRate.meanEnergy p E := by
    unfold QuantumOperators.expectedValue WriteRate.meanEnergy
    change (⟪coherentState p, (toLinearPMap (HermitianMat.diagonal E))
      ⟨coherentState p, trivial⟩⟫_ℂ).re = _
    rw [inner_toLinearPMap_right]
    dsimp only [coherentState]
    simp only [HermitianMat.diagonal_mat,
      Matrix.mulVec_diagonal, dotProduct, Pi.star_apply, Complex.star_def,
      Complex.conj_ofReal, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hreal : Real.sqrt (p.prob i) * (E i * Real.sqrt (p.prob i)) = p.prob i * E i := by
      calc Real.sqrt (p.prob i) * (E i * Real.sqrt (p.prob i))
          = (Real.sqrt (p.prob i) * Real.sqrt (p.prob i)) * E i := by ring
        _ = p.prob i * E i := by rw [Real.mul_self_sqrt (p.nonneg i)]
    have hcast : (Real.sqrt (p.prob i) : ℂ) * ((E i : ℂ) * (Real.sqrt (p.prob i) : ℂ)) =
        ((p.prob i * E i : ℝ) : ℂ) := by exact_mod_cast hreal
    rw [hcast, Complex.ofReal_re]
  refine ⟨hmean, ?_⟩
  unfold QuantumOperators.standardDeviation QuantumOperators.variance
    QuantumOperators.centered WriteRate.energySpread
  rw [hmean]
  congr 1
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [PiLp.sub_apply, PiLp.smul_apply, toLinearPMap_apply_ofLp,
    HermitianMat.diagonal_mat, Matrix.mulVec_diagonal, smul_eq_mul]
  dsimp only [coherentState]
  have hsub : (E i : ℂ) * (Real.sqrt (p.prob i) : ℂ) -
      (WriteRate.meanEnergy p E : ℂ) * (Real.sqrt (p.prob i) : ℂ) =
      ((Real.sqrt (p.prob i) * (E i - WriteRate.meanEnergy p E) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hsub, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (p.nonneg i)]

/-- Every QuantumInfo `POVM` canonically defines a finite-outcome Physlib `EffectValuedMeasure`. -/
def ofPOVM {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (Λ : POVM Ω ι) : EffectValuedMeasure Ω ι :=
  EffectValuedMeasure.ofFintype (Bridges.povmEffect Λ)
    (by
      change (∑ x : Ω, (Λ.mats x).mat) = 1
      rw [← HermitianMat.mat_finset_sum, Λ.normalized, HermitianMat.mat_one])

/-- Bridge: For every Busch `Quantum.EffectProbability`, there is a QuantumInfo `MState` such that
Physlib's `EffectValuedMeasure.probabilityLaw` on `ofPOVM Λ` assigns every singleton `{ω}` the
exact Born probability `ENNReal.ofReal ((Λ.measure ρ ω : Prob) : ℝ)`. -/
theorem probabilityLaw_ofPOVM_singleton (μ : Quantum.EffectProbability ι) :
    ∃ ρ : MState ι, ∀ (Ω : Type) [Fintype Ω] [DecidableEq Ω]
      [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (Λ : POVM Ω ι) (ω : Ω),
      ((ofPOVM Λ).probabilityLaw μ : Measure Ω) {ω} =
        ENNReal.ofReal ((Λ.measure ρ ω : Prob) : ℝ) := by
  obtain ⟨ρ, hρ⟩ := Bridges.busch_povm μ
  refine ⟨ρ, fun Ω _ _ _ _ Λ ω => ?_⟩
  rw [EffectValuedMeasure.probabilityLaw_apply _ _ {ω} (measurableSet_singleton ω)]
  congr 1
  have hsing : ((ofPOVM Λ) {ω} (measurableSet_singleton ω) : Matrix ι ι ℂ) =
      (Bridges.povmEffect Λ ω : Matrix ι ι ℂ) :=
    EffectValuedMeasure.coe_ofFintype_singleton _ _ ω (measurableSet_singleton ω)
  rw [← hρ Ω Λ ω]
  congr 2
  exact Subtype.ext hsing

end QuantumMechanicsBridges

end

end Unification.Physlib

#print axioms Unification.Physlib.QuantumOperators.conj_inner_apply_self_eq_of_isSymmetric
#print axioms Unification.Physlib.QuantumOperators.expectedValue_eq_inner
#print axioms Unification.Physlib.QuantumOperators.centered_eq_zero_iff
#print axioms Unification.Physlib.QuantumOperators.inner_state_centered_eq_zero
#print axioms Unification.Physlib.QuantumOperators.variance_nonneg
#print axioms Unification.Physlib.QuantumOperators.variance_eq_norm_sq_sub_expectedValue_sq
#print axioms Unification.Physlib.QuantumOperators.variance_eq_zero_iff_isEigenvector
#print axioms Unification.Physlib.QuantumOperators.standardDeviation_nonneg
#print axioms Unification.Physlib.QuantumOperators.standardDeviation_sq
#print axioms Unification.Physlib.QuantumOperators.covariance_comm
#print axioms Unification.Physlib.QuantumOperators.covariance_eq_re_symm_centered
#print axioms Unification.Physlib.QuantumOperators.covariance_self_eq_variance
#print axioms Unification.Physlib.QuantumOperators.inner_im_of_commutator_eq
#print axioms Unification.Physlib.QuantumOperators.inner_norm_sq_eq_re_sq_add_commutator_half_sq
#print axioms Unification.Physlib.QuantumOperators.state_uncertainty_squared_of_centered_commutator
#print axioms Unification.Physlib.QuantumOperators.state_uncertainty_squared_with_covariance_of_centered_commutator
#print axioms Unification.Physlib.QuantumOperators.state_uncertainty_of_centered_commutator
#print axioms Unification.Physlib.RealEffectValuedMeasure.map_empty
#print axioms Unification.Physlib.RealEffectValuedMeasure.map_univ
#print axioms Unification.Physlib.RealEffectValuedMeasure.ofReal_iUnion
#print axioms Unification.Physlib.RealEffectValuedMeasure.toMeasure_apply
#print axioms Unification.Physlib.EffectValuedMeasure.map_empty
#print axioms Unification.Physlib.EffectValuedMeasure.map_univ
#print axioms Unification.Physlib.EffectValuedMeasure.map_union_of_disjoint
#print axioms Unification.Physlib.EffectValuedMeasure.atomSum_nonneg
#print axioms Unification.Physlib.EffectValuedMeasure.atomSum_mono
#print axioms Unification.Physlib.EffectValuedMeasure.atomSum_univ
#print axioms Unification.Physlib.EffectValuedMeasure.atomSum_partialSums
#print axioms Unification.Physlib.EffectValuedMeasure.exists_partialUnion_eq_iUnion
#print axioms Unification.Physlib.EffectValuedMeasure.coe_ofFintype_apply
#print axioms Unification.Physlib.EffectValuedMeasure.coe_ofFintype_singleton
#print axioms Unification.Physlib.EffectValuedMeasure.coe_apply_finset
#print axioms Unification.Physlib.EffectValuedMeasure.coe_apply_eq_atomSum
#print axioms Unification.Physlib.EffectValuedMeasure.trace_re_mul_nonneg_of_posSemidef
#print axioms Unification.Physlib.EffectValuedMeasure.probabilityLaw_apply
#print axioms Unification.Physlib.QuantumMechanicsBridges.toLinearPMap_apply_ofLp
#print axioms Unification.Physlib.QuantumMechanicsBridges.inner_toLinearPMap_right
#print axioms Unification.Physlib.QuantumMechanicsBridges.toLinearPMap_isSymmetric
#print axioms Unification.Physlib.QuantumMechanicsBridges.expectedValue_and_variance_eq_obs
#print axioms Unification.Physlib.QuantumMechanicsBridges.coherentState_norm
#print axioms Unification.Physlib.QuantumMechanicsBridges.diagonal_standardDeviation_eq_energySpread
#print axioms Unification.Physlib.QuantumMechanicsBridges.probabilityLaw_ofPOVM_singleton
