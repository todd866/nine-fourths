/-
Copyright (c) 2025-2026 Alex Meiburg. All rights reserved.
Released under Apache 2.0 license, reproduced in Bridges/PHYSLIB.md.
Authors: Alex Meiburg
-/
import Mathlib.Data.EReal.Basic
import Mathlib.InformationTheory.KullbackLeibler.KLFun
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Unification.Physlib.QuantumInfo
import Unification.Physlib.Bridges
import Unification.FeedbackBound
import Unification.GibbsClausius
import Unification.PageCurve

/-!
# Port of QuantumInfo's partial traces, matrix logarithm, relative entropy and mutual information

Provenance (ported from QuantumInfo in Physlib):
* `QuantumInfo/ForMathlib/HermitianMat/Trace.lean` — `HermitianMat.traceLeft`,
  `HermitianMat.traceRight`, `HermitianMat.traceLeft_trace`, `HermitianMat.traceRight_trace`;
* `QuantumInfo/ForMathlib/HermitianMat/Inner.lean` — `HermitianMat.inner_eq_doubly_stochastic_sum`;
* `QuantumInfo/ForMathlib/HermitianMat/CFC.lean` & `LogExp.lean` — spectral functional calculus
  `HermitianMat.spectralMap`, `HermitianMat.log`, `HermitianMat.ker`;
* `QuantumInfo/States/Mixed/MState.lean` — `MState.traceLeft`, `MState.traceRight`,
  `MState.prod`, `MState.swap`;
* `QuantumInfo/Entropy/VonNeumann.lean` — `H₁_nonneg`, `Hₛ_nonneg`, `Hₛ_le_log_d`,
  `Sᵥₙ_nonneg`, `Sᵥₙ_le_log_d`, `Sᵥₙ_eq_neg_trace_log`, `qConditionalEnt`, `qMutualInfo`,
  `qMutualInfo_symm`;
* `QuantumInfo/Entropy/Relative.lean` — `inner_log_sub_log_nonneg` (quantum Klein inequality),
  `qRelativeEnt`, `qRelativeEnt_ker`, `qRelativeEnt_ne_top_iff`, `qRelativeEnt_eq_top_iff`,
  `qRelEntropy_self`.

Upstream: https://github.com/leanprover-community/physlib, commit
`1b49d81f276190985bdbfa272af364e2db43965d` (3 December 2026), Lean `v4.36.0`, Mathlib `v4.36.0`.
Adapted to Lean `v4.34.1` and Mathlib commit `d13f23b7`.

Adaptations:
* every declaration lives under `Unification.Physlib`;
* `HermitianMat.log` is defined directly via `Matrix.IsHermitian.spectral_theorem` (`U diag(log λ) Uᴴ`),
  and `inner_log_sub_log_nonneg` is proved directly from doubly stochastic unitary-overlap weights
  and `InformationTheory.klFun_nonneg` rather than taking the `α → 1` limit of Sandwiched Rényi
  divergences;
* Section E proves bridges connecting `traceLeft`/`traceRight` to `PageCurve.partialTraceLeft`/`Right`
  and `FeedbackBound.fstMarginal`/`sndMarginal`, `qRelativeEnt` on classical states to
  `FeedbackBound.klDiv` and `GibbsClausius.klDiv` (and Gibbs relaxation entropy production), and
  `qMutualInfo` to `FeedbackBound.mutualInfo`.
-/

namespace Unification.Physlib

open Matrix
open scoped ComplexOrder MatrixOrder BigOperators RealInnerProductSpace Kronecker

noncomputable section

/-! ## A. Partial traces, Kronecker product, kernel and spectral logarithm on `HermitianMat` -/

namespace HermitianMat

section PartialTrace

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Partial trace over the left factor (`B`-marginal of an `A × B` Hermitian matrix).
Upstream: `HermitianMat.traceLeft`. -/
def traceLeft (A : HermitianMat (m × n) ℂ) : HermitianMat n ℂ :=
  ⟨PageCurve.partialTraceLeft A.mat, by
    change (PageCurve.partialTraceLeft A.mat)ᴴ = PageCurve.partialTraceLeft A.mat
    ext j₁ j₂
    simp only [PageCurve.partialTraceLeft, conjTranspose_apply, of_apply, star_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simpa [conjTranspose_apply] using congrFun (congrFun A.H.eq (i, j₁)) (i, j₂)⟩

/-- Partial trace over the right factor (`A`-marginal of an `A × B` Hermitian matrix).
Upstream: `HermitianMat.traceRight`. -/
def traceRight (A : HermitianMat (m × n) ℂ) : HermitianMat m ℂ :=
  ⟨PageCurve.partialTraceRight A.mat, by
    change (PageCurve.partialTraceRight A.mat)ᴴ = PageCurve.partialTraceRight A.mat
    ext i₁ i₂
    simp only [PageCurve.partialTraceRight, conjTranspose_apply, of_apply, star_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simpa [conjTranspose_apply] using congrFun (congrFun A.H.eq (i₁, j)) (i₂, j)⟩

@[simp]
lemma traceLeft_mat (A : HermitianMat (m × n) ℂ) :
    A.traceLeft.mat = PageCurve.partialTraceLeft A.mat := rfl

@[simp]
lemma traceRight_mat (A : HermitianMat (m × n) ℂ) :
    A.traceRight.mat = PageCurve.partialTraceRight A.mat := rfl

/-- Upstream: `HermitianMat.traceLeft_trace`. -/
@[simp]
lemma traceLeft_trace [DecidableEq m] [DecidableEq n] (A : HermitianMat (m × n) ℂ) :
    A.traceLeft.trace = A.trace := by
  simp [HermitianMat.trace, PageCurve.partialTraceLeft_trace]

/-- Upstream: `HermitianMat.traceRight_trace`. -/
@[simp]
lemma traceRight_trace [DecidableEq m] [DecidableEq n] (A : HermitianMat (m × n) ℂ) :
    A.traceRight.trace = A.trace := by
  simp [HermitianMat.trace, PageCurve.partialTraceRight_trace]

/-- Kronecker product of two Hermitian matrices. Upstream: `HermitianMat.kronecker`. -/
def kronecker (A : HermitianMat m ℂ) (B : HermitianMat n ℂ) : HermitianMat (m × n) ℂ :=
  ⟨A.mat ⊗ₖ B.mat, by
    change (A.mat ⊗ₖ B.mat)ᴴ = A.mat ⊗ₖ B.mat
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    simp only [conjTranspose_apply, kroneckerMap_apply, star_mul']
    have hA := congrFun (congrFun A.H.eq i₁) i₂
    have hB := congrFun (congrFun B.H.eq j₁) j₂
    simp only [conjTranspose_apply] at hA hB
    rw [hA, hB, mul_comm]⟩

@[simp]
lemma kronecker_mat (A : HermitianMat m ℂ) (B : HermitianMat n ℂ) :
    (A.kronecker B).mat = A.mat ⊗ₖ B.mat := rfl

lemma kronecker_nonneg [DecidableEq m] [DecidableEq n]
    {A : HermitianMat m ℂ} {B : HermitianMat n ℂ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    0 ≤ A.kronecker B := by
  rw [zero_le_iff, kronecker_mat]
  exact (zero_le_iff.mp hA).kronecker (zero_le_iff.mp hB)

lemma kronecker_trace [DecidableEq m] [DecidableEq n]
    (A : HermitianMat m ℂ) (B : HermitianMat n ℂ)
    (hA : A.mat.PosSemidef) (hB : B.mat.PosSemidef) :
    (A.kronecker B).trace = A.trace * B.trace := by
  unfold trace
  rw [kronecker_mat, Matrix.trace_kronecker]
  have hAi : A.mat.trace.im = 0 := (Complex.nonneg_iff.mp hA.trace_nonneg).2.symm
  have hBi : B.mat.trace.im = 0 := (Complex.nonneg_iff.mp hB.trace_nonneg).2.symm
  simp [Complex.mul_re, hAi, hBi]

end PartialTrace

section SpectralLog

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Nullspace `ker A = {v | A *ᵥ v = 0}` as a submodule of `d → ℂ` (equivalent to upstream
`LinearMap.ker A.mat.toEuclideanLin`). Upstream: `HermitianMat.ker`. -/
def ker (A : HermitianMat d ℂ) : Submodule ℂ (d → ℂ) :=
  LinearMap.ker A.mat.mulVecLin

lemma mem_ker_iff (A : HermitianMat d ℂ) (v : d → ℂ) :
    v ∈ A.ker ↔ A.mat *ᵥ v = 0 := Iff.rfl

/-- Spectral functional calculus `U diag(f ∘ λ) Uᴴ` of a Hermitian matrix.
Upstream: `HermitianMat.cfc`. -/
def spectralMap (f : ℝ → ℝ) (A : HermitianMat d ℂ) : HermitianMat d ℂ :=
  ⟨A.H.eigenvectorUnitary.val *
      Matrix.diagonal (fun i => (f (A.H.eigenvalues i) : ℂ)) *
      star A.H.eigenvectorUnitary.val,
    by
      change (A.H.eigenvectorUnitary.val *
          Matrix.diagonal (fun i => (f (A.H.eigenvalues i) : ℂ)) *
          star A.H.eigenvectorUnitary.val)ᴴ = _
      simp [Matrix.conjTranspose_mul, Matrix.star_eq_conjTranspose, Matrix.mul_assoc,
        Matrix.diagonal_conjTranspose, Pi.star_def, Complex.conj_ofReal]⟩

@[simp]
lemma spectralMap_mat (f : ℝ → ℝ) (A : HermitianMat d ℂ) :
    (A.spectralMap f).mat =
      A.H.eigenvectorUnitary.val *
        Matrix.diagonal (fun i => (f (A.H.eigenvalues i) : ℂ)) *
        star A.H.eigenvectorUnitary.val := by
  simp only [spectralMap, mat]

/-- Spectral matrix logarithm (with `Real.log 0 = 0` on the kernel, matching upstream CFC).
Upstream: `HermitianMat.log`. -/
def log (A : HermitianMat d ℂ) : HermitianMat d ℂ :=
  A.spectralMap Real.log

omit [DecidableEq d] in
lemma inner_sub_right_hermitian (A B C : HermitianMat d ℂ) :
    ⟪A, B - C⟫ = ⟪A, B⟫ - ⟪A, C⟫ := by
  simp [inner_def, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]

omit [DecidableEq d] in
lemma inner_zero_right_hermitian (A : HermitianMat d ℂ) :
    ⟪A, 0⟫ = 0 := by
  simp [inner_def]

/-- Doubly stochastic spectral expansion of `⟪A, B.spectralMap g⟫`.
Upstream: `HermitianMat.inner_eq_doubly_stochastic_sum` generalized to `B.spectralMap g`. -/
lemma inner_spectralMap_eq_doubly_stochastic_sum (A B : HermitianMat d ℂ) (g : ℝ → ℝ) :
    let C := star A.H.eigenvectorUnitary.val * B.H.eigenvectorUnitary.val
    ⟪A, B.spectralMap g⟫ = ∑ i : d, ∑ j : d,
      A.H.eigenvalues i * g (B.H.eigenvalues j) * ‖C i j‖ ^ 2 := by
  intro C
  set U : Matrix d d ℂ := A.H.eigenvectorUnitary.val
  set V : Matrix d d ℂ := B.H.eigenvectorUnitary.val
  have hUU : star U * U = 1 := A.H.eigenvectorUnitary.2.1
  have hUU' : U * star U = 1 := A.H.eigenvectorUnitary.2.2
  have hAeq : A.mat = U * Matrix.diagonal (RCLike.ofReal ∘ A.H.eigenvalues) * star U := by
    simpa [Unitary.conjStarAlgAut_apply] using A.H.spectral_theorem
  have hBeq : (B.spectralMap g).mat =
      V * Matrix.diagonal (fun j => (g (B.H.eigenvalues j) : ℂ)) * star V :=
    spectralMap_mat g B
  have hC : C = star U * V := rfl
  have hCH : Cᴴ = star V * U := by
    simp [hC, Matrix.conjTranspose_mul, Matrix.star_eq_conjTranspose]
  have key : A.mat * (B.spectralMap g).mat =
      U * (Matrix.diagonal (RCLike.ofReal ∘ A.H.eigenvalues) * C *
        Matrix.diagonal (fun j => (g (B.H.eigenvalues j) : ℂ)) * Cᴴ) * star U := by
    conv_lhs => rw [hAeq, hBeq]
    rw [hCH, hC]
    simp only [Matrix.mul_assoc, hUU', Matrix.mul_one]
  have hC_norm : ∀ i j, (‖C i j‖ ^ 2 : ℂ) = C i j * star (C i j) := fun i j => by
    simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hC_trace : (Matrix.diagonal (RCLike.ofReal ∘ A.H.eigenvalues) * C *
      Matrix.diagonal (fun j => (g (B.H.eigenvalues j) : ℂ)) * Cᴴ).trace =
      ((∑ i : d, ∑ j : d, A.H.eigenvalues i * g (B.H.eigenvalues j) * ‖C i j‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, hC_norm]
    simp only [Matrix.diagonal_apply, ite_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Function.comp_apply,
      Matrix.conjTranspose_apply]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
      simp only [RCLike.ofReal_eq_complex_ofReal]; ring
  rw [inner_def, key, Matrix.trace_mul_cycle, hUU, Matrix.one_mul, hC_trace]
  exact Complex.ofReal_re _

/-- Upstream: `HermitianMat.inner_eq_doubly_stochastic_sum`. -/
lemma inner_eq_doubly_stochastic_sum (A B : HermitianMat d ℂ) :
    let C := star A.H.eigenvectorUnitary.val * B.H.eigenvectorUnitary.val
    ⟪A, B⟫ = ∑ i : d, ∑ j : d,
      A.H.eigenvalues i * B.H.eigenvalues j * ‖C i j‖ ^ 2 := by
  have hBid : B.spectralMap id = B := by
    ext1
    have hspec : B.mat = B.H.eigenvectorUnitary.val *
        Matrix.diagonal (RCLike.ofReal ∘ B.H.eigenvalues) * star B.H.eigenvectorUnitary.val := by
      simpa [Unitary.conjStarAlgAut_apply] using B.H.spectral_theorem
    rw [spectralMap_mat]
    exact hspec.symm
  simpa [hBid] using inner_spectralMap_eq_doubly_stochastic_sum A B id

lemma inner_self_spectralMap (A : HermitianMat d ℂ) (g : ℝ → ℝ) :
    ⟪A, A.spectralMap g⟫ = ∑ i : d, A.H.eigenvalues i * g (A.H.eigenvalues i) := by
  rw [inner_spectralMap_eq_doubly_stochastic_sum A A g]
  have hUU : star A.H.eigenvectorUnitary.val * A.H.eigenvectorUnitary.val = 1 :=
    A.H.eigenvectorUnitary.2.1
  simp_rw [hUU, Matrix.one_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [hji.symm]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- On a real diagonal matrix, `spectralMap g` acts entrywise on the diagonal even in the presence
of degenerate or zero eigenvalues. -/
lemma diagonal_spectralMap (f : d → ℝ) (g : ℝ → ℝ) :
    (diagonal f).spectralMap g = diagonal (fun k => g (f k)) := by
  ext k l
  set D := diagonal f
  set U : Matrix d d ℂ := D.H.eigenvectorUnitary.val
  set lam := D.H.eigenvalues
  have hUU : star U * U = 1 := D.H.eigenvectorUnitary.2.1
  have hUU' : U * star U = 1 := D.H.eigenvectorUnitary.2.2
  have hspec : D.mat = U * Matrix.diagonal (RCLike.ofReal ∘ lam) * star U := by
    simpa [Unitary.conjStarAlgAut_apply] using D.H.spectral_theorem
  have hDU : D.mat * U = U * Matrix.diagonal (RCLike.ofReal ∘ lam) := by
    calc D.mat * U = U * Matrix.diagonal (RCLike.ofReal ∘ lam) * (star U * U) := by
            conv_lhs => rw [hspec]
            simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (RCLike.ofReal ∘ lam) := by rw [hUU, Matrix.mul_one]
  have heig (m i : d) (hUmi : U m i ≠ 0) : f m = lam i := by
    have hent := congrFun (congrFun hDU m) i
    simp only [D, diagonal_mat, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Function.comp_apply, RCLike.ofReal_eq_complex_ofReal] at hent
    have hzero : ((f m - lam i : ℝ) : ℂ) * U m i = 0 := by
      push_cast; linear_combination hent
    rcases mul_eq_zero.mp hzero with hdiff | hU0
    · exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp hdiff)
    · exact (hUmi hU0).elim
  have hterm (i : d) :
      U k i * (g (lam i) : ℂ) * star (U l i) = (g (f k) : ℂ) * (U k i * star (U l i)) := by
    by_cases h0 : U k i = 0
    · simp [h0]
    · rw [heig k i h0]; ring
  calc (D.spectralMap g).mat k l
      = ∑ i : d, U k i * (g (lam i) : ℂ) * star (U l i) := by
          rw [spectralMap_mat, Matrix.mul_apply]
          simp only [Matrix.mul_diagonal, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
          rfl
    _ = (g (f k) : ℂ) * ∑ i : d, U k i * star (U l i) := by
          simp_rw [hterm, ← Finset.mul_sum]
    _ = (g (f k) : ℂ) * (U * star U) k l := by
          simp [Matrix.mul_apply, Matrix.star_eq_conjTranspose]
    _ = (diagonal fun m => g (f m)).mat k l := by
          rw [hUU', Matrix.one_apply, diagonal_mat, Matrix.diagonal_apply]
          split_ifs <;> simp

@[simp]
lemma diagonal_log (f : d → ℝ) :
    (diagonal f).log = diagonal (fun k => Real.log (f k)) :=
  diagonal_spectralMap f Real.log

lemma unitary_row_sum_norm_sq {U : Matrix d d ℂ} (hU : U * star U = 1) (i : d) :
    (∑ j : d, ‖U i j‖ ^ 2) = 1 := by
  have hent := congrArg Complex.re (congrFun (congrFun hU i) i)
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Matrix.one_apply_eq, Complex.re_sum, Complex.one_re] at hent
  rw [← hent]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

lemma unitary_col_sum_norm_sq {U : Matrix d d ℂ} (hU : star U * U = 1) (j : d) :
    (∑ i : d, ‖U i j‖ ^ 2) = 1 := by
  have hent := congrArg Complex.re (congrFun (congrFun hU j) j)
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Matrix.one_apply_eq, Complex.re_sum, Complex.one_re] at hent
  rw [← hent]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

end SpectralLog

end HermitianMat

/-! ## B. Bipartite `MState` operations (`traceLeft`, `traceRight`, `prod`, `swap`) -/

namespace MState

variable {d d₁ d₂ : Type*} [Fintype d] [DecidableEq d]
  [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]

/-- Left partial trace `Tr_A ρ` of a bipartite mixed state on `d₁ × d₂`.
Upstream: `MState.traceLeft`. -/
def traceLeft (ρ : MState (d₁ × d₂)) : MState d₂ where
  M := ρ.M.traceLeft
  nonneg := HermitianMat.zero_le_iff.mpr (PageCurve.partialTraceLeft_posSemidef ρ.psd)
  tr := by rw [HermitianMat.traceLeft_trace, ρ.tr]

/-- Right partial trace `Tr_B ρ` of a bipartite mixed state on `d₁ × d₂`.
Upstream: `MState.traceRight`. -/
def traceRight (ρ : MState (d₁ × d₂)) : MState d₁ where
  M := ρ.M.traceRight
  nonneg := HermitianMat.zero_le_iff.mpr (PageCurve.partialTraceRight_posSemidef ρ.psd)
  tr := by rw [HermitianMat.traceRight_trace, ρ.tr]

/-- Tensor (Kronecker) product `ρ₁ ⊗ᴹ ρ₂` of two mixed states. Upstream: `MState.prod`. -/
def prod (ρ₁ : MState d₁) (ρ₂ : MState d₂) : MState (d₁ × d₂) where
  M := ρ₁.M.kronecker ρ₂.M
  nonneg := HermitianMat.kronecker_nonneg ρ₁.nonneg ρ₂.nonneg
  tr := by rw [HermitianMat.kronecker_trace ρ₁.M ρ₂.M ρ₁.psd ρ₂.psd, ρ₁.tr, ρ₂.tr, mul_one]

/-- Relabeling of a mixed state along `e : d₁ ≃ d₂`. Upstream: `MState.relabel`. -/
def relabel (ρ : MState d₂) (e : d₁ ≃ d₂) : MState d₁ where
  M := ⟨ρ.m.submatrix e e, ρ.M.H.submatrix e⟩
  nonneg := HermitianMat.zero_le_iff.mpr (ρ.psd.submatrix e)
  tr := by
    unfold HermitianMat.trace HermitianMat.mat
    have htr : (ρ.m.submatrix e e).trace = ρ.m.trace := by
      simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
      exact Equiv.sum_comp e fun k => ρ.m k k
    rw [htr]
    exact ρ.tr

/-- Factor swap on `d₁ × d₂`. Upstream: `MState.swap`. -/
def swap (ρ : MState (d₁ × d₂)) : MState (d₂ × d₁) :=
  ρ.relabel (Equiv.prodComm d₂ d₁)

@[simp]
lemma swap_traceLeft (ρ : MState (d₁ × d₂)) : ρ.swap.traceLeft = ρ.traceRight := by
  ext i₁ i₂
  simp [swap, relabel, traceLeft, traceRight, HermitianMat.traceLeft, HermitianMat.traceRight,
    PageCurve.partialTraceLeft, PageCurve.partialTraceRight, MState.m, HermitianMat.mat]

@[simp]
lemma swap_traceRight (ρ : MState (d₁ × d₂)) : ρ.swap.traceRight = ρ.traceLeft := by
  ext j₁ j₂
  simp [swap, relabel, traceLeft, traceRight, HermitianMat.traceLeft, HermitianMat.traceRight,
    PageCurve.partialTraceLeft, PageCurve.partialTraceRight, MState.m, HermitianMat.mat]

end MState

/-! ## C. Von Neumann entropy bounds, conditional entropy and quantum mutual information -/

section VonNeumannAndMutualInfo

variable {d dA dB : Type*} [Fintype d] [DecidableEq d]
  [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]

/-- Upstream: `H₁_nonneg`. -/
lemma H₁_nonneg (x : Prob) : 0 ≤ H₁ x :=
  Real.negMulLog_nonneg x.2.1 x.2.2

/-- Upstream: `Hₛ_nonneg`. -/
theorem Hₛ_nonneg (p : ProbDistribution d) : 0 ≤ Hₛ p :=
  Finset.sum_nonneg fun i _ => H₁_nonneg (p i)

/-- Upstream: `Hₛ_le_log_d`. -/
theorem Hₛ_le_log_d (p : ProbDistribution d) :
    Hₛ p ≤ Real.log (Fintype.card d) := by
  have hne : Nonempty d := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    have hs := p.sum_eq_one
    simp at hs
  set N : ℝ := (Fintype.card d : ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hkl : 0 ≤ ∑ i : d, (1 / N) * InformationTheory.klFun (((p i : Prob) : ℝ) / (1 / N)) :=
    Finset.sum_nonneg fun i _ =>
      mul_nonneg (div_nonneg zero_le_one hN.le)
        (InformationTheory.klFun_nonneg (div_nonneg (p i).2.1 (div_nonneg zero_le_one hN.le)))
  have hpoint (i : d) :
      (1 / N) * InformationTheory.klFun (((p i : Prob) : ℝ) / (1 / N)) =
        -H₁ (p i) + ((p i : Prob) : ℝ) * Real.log N + 1 / N - ((p i : Prob) : ℝ) := by
    unfold InformationTheory.klFun H₁ Real.negMulLog
    by_cases hp0 : ((p i : Prob) : ℝ) = 0
    · simp [hp0]
    · have hdiv : ((p i : Prob) : ℝ) / (1 / N) = ((p i : Prob) : ℝ) * N := by field_simp [hN.ne']
      rw [hdiv, Real.log_mul hp0 hN.ne']
      field_simp [hN.ne']
  simp_rw [hpoint, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    ← Finset.sum_mul, p.sum_eq_one, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hkl
  have hNcancel : (Fintype.card d : ℝ) * (1 / N) = 1 := by
    change N * (1 / N) = 1
    field_simp [hN.ne']
  rw [hNcancel] at hkl
  change 0 ≤ -Hₛ p + Real.log N + 1 - 1 at hkl
  linarith

/-- Von Neumann entropy is nonnegative. Upstream: `Sᵥₙ_nonneg`. -/
theorem Sᵥₙ_nonneg (ρ : MState d) : 0 ≤ Sᵥₙ ρ :=
  Hₛ_nonneg ρ.spectrum

/-- Von Neumann entropy is at most `log |d|`. Upstream: `Sᵥₙ_le_log_d`. -/
theorem Sᵥₙ_le_log_d (ρ : MState d) : Sᵥₙ ρ ≤ Real.log (Fintype.card d) :=
  Hₛ_le_log_d ρ.spectrum

/-- `Sᵥₙ ρ = -⟪ρ.M, ρ.M.log⟫`. Upstream: `Sᵥₙ_eq_neg_trace_log`. -/
lemma Sᵥₙ_eq_neg_trace_log (ρ : MState d) : Sᵥₙ ρ = -⟪ρ.M, ρ.M.log⟫ := by
  unfold Sᵥₙ Hₛ H₁ Real.negMulLog HermitianMat.log
  rw [HermitianMat.inner_self_spectralMap, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change -(ρ.M.H.eigenvalues i) * Real.log (ρ.M.H.eigenvalues i) = _
  ring

/-- Quantum conditional entropy `S(A|B) = S(ρ_AB) - S(ρ_B)`.
Upstream: `qConditionalEnt`. -/
def qConditionalEnt (ρ : MState (dA × dB)) : ℝ :=
  Sᵥₙ ρ - Sᵥₙ ρ.traceLeft

/-- Quantum mutual information `I(A:B) = S(ρ_B) + S(ρ_A) - S(ρ_AB)`.
Upstream: `qMutualInfo`. -/
def qMutualInfo (ρ : MState (dA × dB)) : ℝ :=
  Sᵥₙ ρ.traceLeft + Sᵥₙ ρ.traceRight - Sᵥₙ ρ

lemma Sᵥₙ_relabel (ρ : MState dB) (e : dA ≃ dB) : Sᵥₙ (ρ.relabel e) = Sᵥₙ ρ := by
  have hchar : (ρ.relabel e).M.mat.charpoly = ρ.M.mat.charpoly :=
    Matrix.charpoly_reindex e.symm ρ.m
  have hr1 := (ρ.relabel e).M.H.roots_charpoly_eq_eigenvalues
  have hr2 := ρ.M.H.roots_charpoly_eq_eigenvalues
  rw [hchar, hr2] at hr1
  have hre := congrArg (Multiset.map Complex.re) hr1
  simp only [Multiset.map_map, Function.comp_def] at hre
  have hsum := congrArg (fun s => (s.map Real.negMulLog).sum) hre
  simp only [Multiset.map_map, Function.comp_def] at hsum
  simp only [Sᵥₙ, Hₛ, H₁, MState.spectrum, Finset.sum_eq_multiset_sum]
  exact hsum.symm

/-- Quantum mutual information is symmetric under swapping subsystems.
Upstream: `qMutualInfo_symm`. -/
theorem qMutualInfo_symm (ρ : MState (dA × dB)) :
    qMutualInfo ρ.swap = qMutualInfo ρ := by
  unfold qMutualInfo
  rw [MState.swap_traceLeft, MState.swap_traceRight, MState.swap, Sᵥₙ_relabel]
  ring

end VonNeumannAndMutualInfo

/-! ## D. Quantum Klein inequality and Umegaki quantum relative entropy (`qRelativeEnt`) -/

section QuantumRelativeEntropy

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Quantum Klein inequality: `0 ≤ ⟪ρ.M, ρ.M.log - σ.M.log⟫` whenever `ker σ.M ≤ ker ρ.M`.
Upstream: `inner_log_sub_log_nonneg`. -/
theorem inner_log_sub_log_nonneg {ρ σ : MState d} (h : σ.M.ker ≤ ρ.M.ker) :
    0 ≤ ⟪ρ.M, ρ.M.log - σ.M.log⟫ := by
  set U : Matrix d d ℂ := ρ.M.H.eigenvectorUnitary.val
  set V : Matrix d d ℂ := σ.M.H.eigenvectorUnitary.val
  set C : Matrix d d ℂ := star U * V
  set p := ρ.M.H.eigenvalues
  set q := σ.M.H.eigenvalues
  have hUU : star U * U = 1 := ρ.M.H.eigenvectorUnitary.2.1
  have hUU' : U * star U = 1 := ρ.M.H.eigenvectorUnitary.2.2
  have hVV : star V * V = 1 := σ.M.H.eigenvectorUnitary.2.1
  have hVV' : V * star V = 1 := σ.M.H.eigenvectorUnitary.2.2
  have hC_row (i : d) : (∑ j : d, ‖C i j‖ ^ 2) = 1 := by
    apply HermitianMat.unitary_row_sum_norm_sq
    calc C * star C = star U * (V * star V) * U := by
            simp [C, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hVV', Matrix.mul_one, hUU]
  have hC_col (j : d) : (∑ i : d, ‖C i j‖ ^ 2) = 1 := by
    apply HermitianMat.unitary_col_sum_norm_sq
    calc star C * C = star V * (U * star U) * V := by
            simp [C, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hUU', Matrix.mul_one, hVV]
  have hp_nonneg (i : d) : 0 ≤ p i := ρ.psd.eigenvalues_nonneg i
  have hq_nonneg (j : d) : 0 ≤ q j := σ.psd.eigenvalues_nonneg j
  have hp_sum : (∑ i : d, p i) = 1 := ρ.spectrum.sum_eq_one
  have hq_sum : (∑ j : d, q j) = 1 := σ.spectrum.sum_eq_one
  have hker_entry (i j : d) (hq0 : q j = 0) : p i * ‖C i j‖ ^ 2 = 0 := by
    have hspec_σ : σ.M.mat = V * Matrix.diagonal (RCLike.ofReal ∘ q) * star V := by
      simpa [Unitary.conjStarAlgAut_apply] using σ.M.H.spectral_theorem
    have hspec_ρ : ρ.M.mat = U * Matrix.diagonal (RCLike.ofReal ∘ p) * star U := by
      simpa [Unitary.conjStarAlgAut_apply] using ρ.M.H.spectral_theorem
    let vj : d → ℂ := fun k => V k j
    have hvj_σ : σ.M.mat *ᵥ vj = 0 := by
      have hSV : σ.M.mat * V = V * Matrix.diagonal (RCLike.ofReal ∘ q) := by
        calc σ.M.mat * V = V * Matrix.diagonal (RCLike.ofReal ∘ q) * (star V * V) := by
                conv_lhs => rw [hspec_σ]
                simp only [Matrix.mul_assoc]
          _ = V * Matrix.diagonal (RCLike.ofReal ∘ q) := by rw [hVV, Matrix.mul_one]
      ext k
      have hent := congrFun (congrFun hSV k) j
      simpa [Matrix.mulVec, dotProduct, vj, Matrix.mul_apply, Matrix.diagonal_apply, hq0] using hent
    have hvj_ρ : ρ.M.mat *ᵥ vj = 0 := h hvj_σ
    have hUρ : star U * ρ.M.mat = Matrix.diagonal (RCLike.ofReal ∘ p) * star U := by
      calc star U * ρ.M.mat = (star U * U) * Matrix.diagonal (RCLike.ofReal ∘ p) * star U := by
              conv_lhs => rw [hspec_ρ]
              simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (RCLike.ofReal ∘ p) * star U := by rw [hUU, Matrix.one_mul]
    have hzero_c : (p i : ℂ) * C i j = 0 := by
      have h1 : (star U *ᵥ (ρ.M.mat *ᵥ vj)) i = 0 := by simp [hvj_ρ]
      rw [Matrix.mulVec_mulVec, hUρ] at h1
      simp only [Matrix.mulVec, dotProduct, Matrix.diagonal_mul] at h1
      simpa [C, vj, Matrix.mul_apply, Finset.mul_sum, mul_assoc] using h1
    rcases mul_eq_zero.mp hzero_c with hp0 | hC0
    · rw [Complex.ofReal_eq_zero.mp hp0, zero_mul]
    · simp [hC0]
  rw [HermitianMat.inner_sub_right_hermitian]
  have h1 : ⟪ρ.M, ρ.M.log⟫ = ∑ i : d, ∑ j : d, (p i * Real.log (p i)) * ‖C i j‖ ^ 2 := by
    rw [HermitianMat.log, HermitianMat.inner_self_spectralMap]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum, hC_row i, mul_one]
  have h2 : ⟪ρ.M, σ.M.log⟫ = ∑ i : d, ∑ j : d, p i * Real.log (q j) * ‖C i j‖ ^ 2 :=
    HermitianMat.inner_spectralMap_eq_doubly_stochastic_sum ρ.M σ.M Real.log
  have hsum_p : (∑ i : d, ∑ j : d, p i * ‖C i j‖ ^ 2) = 1 := by
    simp_rw [← Finset.mul_sum, hC_row, mul_one, hp_sum]
  have hsum_q : (∑ i : d, ∑ j : d, q j * ‖C i j‖ ^ 2) = 1 := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hC_col, mul_one, hq_sum]
  have hrewrite :
      ⟪ρ.M, ρ.M.log⟫ - ⟪ρ.M, σ.M.log⟫ =
        ∑ i : d, ∑ j : d,
          ‖C i j‖ ^ 2 * (p i * Real.log (p i) - p i * Real.log (q j) + q j - p i) := by
    rw [h1, h2]
    have hzero : (∑ i : d, ∑ j : d, q j * ‖C i j‖ ^ 2) -
        (∑ i : d, ∑ j : d, p i * ‖C i j‖ ^ 2) = 0 := by rw [hsum_q, hsum_p, sub_self]
    calc (∑ i : d, ∑ j : d, p i * Real.log (p i) * ‖C i j‖ ^ 2) -
            (∑ i : d, ∑ j : d, p i * Real.log (q j) * ‖C i j‖ ^ 2)
        = ((∑ i : d, ∑ j : d, p i * Real.log (p i) * ‖C i j‖ ^ 2) -
            (∑ i : d, ∑ j : d, p i * Real.log (q j) * ‖C i j‖ ^ 2)) +
            ((∑ i : d, ∑ j : d, q j * ‖C i j‖ ^ 2) -
              (∑ i : d, ∑ j : d, p i * ‖C i j‖ ^ 2)) := by rw [hzero, add_zero]
      _ = _ := by
          simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hrewrite]
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  by_cases hq0 : q j = 0
  · rcases mul_eq_zero.mp (hker_entry i j hq0) with hp0 | hw0
    · simp [hq0, hp0]
    · simp [hw0]
  · by_cases hp0 : p i = 0
    · simp only [hp0, zero_mul, sub_zero, zero_add]
      exact mul_nonneg (sq_nonneg _) (hq_nonneg j)
    · have hkl : p i * Real.log (p i) - p i * Real.log (q j) + q j - p i =
          q j * InformationTheory.klFun (p i / q j) := by
        unfold InformationTheory.klFun
        rw [Real.log_div hp0 hq0]
        field_simp [hq0]
      rw [hkl]
      exact mul_nonneg (sq_nonneg _)
        (mul_nonneg (hq_nonneg j)
          (InformationTheory.klFun_nonneg (div_nonneg (hp_nonneg i) (hq_nonneg j))))

/-- Umegaki quantum relative entropy `𝐃(ρ‖σ) = Tr[ρ (log ρ - log σ)]` when `ker σ ≤ ker ρ`,
and `⊤` otherwise. Upstream: `qRelativeEnt`. -/
def qRelativeEnt (ρ σ : MState d) : ENNReal :=
  open Classical in
  if σ.M.ker ≤ ρ.M.ker then ENNReal.ofReal ⟪ρ.M, ρ.M.log - σ.M.log⟫ else ⊤

/-- Upstream: `qRelativeEnt_ker`. -/
theorem qRelativeEnt_ker {ρ σ : MState d} (h : σ.M.ker ≤ ρ.M.ker) :
    (qRelativeEnt ρ σ).toEReal = (⟪ρ.M, ρ.M.log - σ.M.log⟫ : EReal) := by
  simp only [qRelativeEnt, h, ↓reduceIte]
  rw [EReal.coe_ennreal_ofReal, max_eq_left (inner_log_sub_log_nonneg h)]

theorem qRelativeEnt_toReal_of_ker {ρ σ : MState d} (h : σ.M.ker ≤ ρ.M.ker) :
    (qRelativeEnt ρ σ).toReal = ⟪ρ.M, ρ.M.log - σ.M.log⟫ := by
  simp only [qRelativeEnt, h, ↓reduceIte]
  exact ENNReal.toReal_ofReal (inner_log_sub_log_nonneg h)

/-- Upstream: `qRelativeEnt_ne_top_iff`. -/
theorem qRelativeEnt_ne_top_iff {ρ σ : MState d} :
    qRelativeEnt ρ σ ≠ ⊤ ↔ σ.M.ker ≤ ρ.M.ker := by
  unfold qRelativeEnt
  split_ifs with h <;> simp [h]

/-- Upstream: `qRelativeEnt_eq_top_iff`. -/
theorem qRelativeEnt_eq_top_iff {ρ σ : MState d} :
    qRelativeEnt ρ σ = ⊤ ↔ ¬ σ.M.ker ≤ ρ.M.ker := by
  simpa using (qRelativeEnt_ne_top_iff (ρ := ρ) (σ := σ)).not

/-- Upstream: `qRelEntropy_self`. -/
@[simp]
theorem qRelEntropy_self (ρ : MState d) : qRelativeEnt ρ ρ = 0 := by
  simp [qRelativeEnt, HermitianMat.inner_zero_right_hermitian]

end QuantumRelativeEntropy

/-! ## E. Bridges to `PageCurve`, `FeedbackBound` and `GibbsClausius` -/

namespace RelativeEntropyBridges

/-- Bridge: QuantumInfo's `MState.traceRight` and `MState.traceLeft` have the exact underlying
matrices `PageCurve.partialTraceRight` and `PageCurve.partialTraceLeft`. -/
theorem mstate_partialTrace_eq_pageCurve {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (ρ : MState (A × B)) :
    ρ.traceRight.m = PageCurve.partialTraceRight ρ.m ∧
      ρ.traceLeft.m = PageCurve.partialTraceLeft ρ.m :=
  ⟨rfl, rfl⟩

/-- Bridge: `MState.traceRight` on a classical joint state equals the classical state of
`FeedbackBound.fstMarginal`. -/
theorem ofClassical_traceRight_eq_fstMarginal {X M : Type*} [Fintype X] [DecidableEq X]
    [Fintype M] [DecidableEq M] (p : Landauer.ProbDist (X × M)) :
    (MState.ofClassical (Bridges.probEquiv p)).traceRight =
      MState.ofClassical (Bridges.probEquiv (FeedbackBound.fstMarginal p)) := by
  apply MState.m_inj
  ext x₁ x₂
  simp only [MState.traceRight, MState.ofClassical, MState.m, HermitianMat.traceRight_mat,
    PageCurve.partialTraceRight, Matrix.of_apply, HermitianMat.diagonal_mat, Matrix.diagonal_apply,
    Prod.mk.injEq, Bridges.probEquiv_apply, FeedbackBound.fstMarginal]
  by_cases hx : x₁ = x₂
  · subst hx
    simp [Complex.ofReal_sum]
  · simp [hx]

/-- Bridge: `MState.traceLeft` on a classical joint state equals the classical state of
`FeedbackBound.sndMarginal`. -/
theorem ofClassical_traceLeft_eq_sndMarginal {X M : Type*} [Fintype X] [DecidableEq X]
    [Fintype M] [DecidableEq M] (p : Landauer.ProbDist (X × M)) :
    (MState.ofClassical (Bridges.probEquiv p)).traceLeft =
      MState.ofClassical (Bridges.probEquiv (FeedbackBound.sndMarginal p)) := by
  apply MState.m_inj
  ext m₁ m₂
  simp only [MState.traceLeft, MState.ofClassical, MState.m, HermitianMat.traceLeft_mat,
    PageCurve.partialTraceLeft, Matrix.of_apply, HermitianMat.diagonal_mat, Matrix.diagonal_apply,
    Prod.mk.injEq, Bridges.probEquiv_apply, FeedbackBound.sndMarginal]
  by_cases hm : m₁ = m₂
  · subst hm
    simp [Complex.ofReal_sum]
  · simp [hm]

/-- Bridge: `MState.prod` on classical states equals the classical state of `ProbDist.prod`. -/
theorem ofClassical_prod_eq_probDist_prod {X M : Type*} [Fintype X] [DecidableEq X]
    [Fintype M] [DecidableEq M] (pX : Landauer.ProbDist X) (pM : Landauer.ProbDist M) :
    (MState.ofClassical (Bridges.probEquiv pX)).prod
        (MState.ofClassical (Bridges.probEquiv pM)) =
      MState.ofClassical (Bridges.probEquiv (pX.prod pM)) := by
  apply MState.m_inj
  ext ⟨x₁, m₁⟩ ⟨x₂, m₂⟩
  simp only [MState.prod, MState.ofClassical, MState.m, HermitianMat.kronecker_mat,
    HermitianMat.diagonal_mat, Matrix.kroneckerMap_apply, Matrix.diagonal_apply,
    Prod.mk.injEq, Bridges.probEquiv_apply, Landauer.ProbDist.prod]
  by_cases hx : x₁ = x₂ <;> by_cases hm : m₁ = m₂ <;> simp [hx, hm]

/-- Support-inclusion equivalence on classical diagonal states: `ker σ ≤ ker ρ ↔ p ≪ q`. -/
theorem ofClassical_ker_le_iff {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (p q : Landauer.ProbDist Ω) :
    (MState.ofClassical (Bridges.probEquiv q)).M.ker ≤
        (MState.ofClassical (Bridges.probEquiv p)).M.ker ↔
      (∀ ω : Ω, q.prob ω = 0 → p.prob ω = 0) := by
  constructor
  · intro hle ω hq0
    have hmem : Pi.single ω (1 : ℂ) ∈ (MState.ofClassical (Bridges.probEquiv q)).M.ker := by
      rw [HermitianMat.mem_ker_iff]
      ext k
      simp only [MState.ofClassical, HermitianMat.diagonal_mat, Matrix.diagonal_mulVec_single,
        Bridges.probEquiv_apply, hq0, Complex.ofReal_zero, zero_mul, Pi.single_zero, Pi.zero_apply]
    have hp := hle hmem
    rw [HermitianMat.mem_ker_iff] at hp
    have hent := congrFun hp ω
    simpa [MState.ofClassical, HermitianMat.diagonal_mat, Matrix.diagonal_mulVec_single,
      Bridges.probEquiv_apply] using hent
  · intro habs v hv
    rw [HermitianMat.mem_ker_iff] at hv ⊢
    ext ω
    have hent := congrFun hv ω
    simp only [MState.ofClassical, HermitianMat.diagonal_mat, Matrix.mulVec_diagonal,
      Bridges.probEquiv_apply, Pi.zero_apply, mul_eq_zero, Complex.ofReal_eq_zero] at hent ⊢
    rcases hent with hq0 | hv0
    · exact Or.inl (habs ω hq0)
    · exact Or.inr hv0

/-- Bridge: On classical states satisfying `p ≪ q`, QuantumInfo's `qRelativeEnt` equals
`ENNReal.ofReal (FeedbackBound.klDiv p q)`. -/
theorem qRelativeEnt_ofClassical_eq_klDiv {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {p q : Landauer.ProbDist Ω} (habs : ∀ ω : Ω, q.prob ω = 0 → p.prob ω = 0) :
    qRelativeEnt (MState.ofClassical (Bridges.probEquiv p))
        (MState.ofClassical (Bridges.probEquiv q)) =
      ENNReal.ofReal (FeedbackBound.klDiv p q) := by
  have hker := (ofClassical_ker_le_iff p q).mpr habs
  simp only [qRelativeEnt, hker, ↓reduceIte]
  congr 1
  simp only [MState.ofClassical, HermitianMat.diagonal_log, HermitianMat.inner_def,
    HermitianMat.mat_sub, HermitianMat.diagonal_mat, Bridges.probEquiv_apply]
  have hmat :
      (Matrix.diagonal (fun ω : Ω => (p.prob ω : ℂ)) *
          (Matrix.diagonal (fun ω : Ω => (Real.log (p.prob ω) : ℂ)) -
            Matrix.diagonal (fun ω : Ω => (Real.log (q.prob ω) : ℂ)))).trace =
        ((FeedbackBound.klDiv p q : ℝ) : ℂ) := by
    rw [Matrix.mul_sub, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
      Matrix.trace_sub, Matrix.trace_diagonal, Matrix.trace_diagonal, ← Finset.sum_sub_distrib]
    unfold FeedbackBound.klDiv
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hp0 : p.prob ω = 0
    · simp [hp0]
    · have hq0 : q.prob ω ≠ 0 := fun h0 => hp0 (habs ω h0)
      rw [Real.log_div hp0 hq0]
      push_cast
      ring
  rw [hmat, Complex.ofReal_re]

/-- Bridge: QuantumInfo's `qMutualInfo` on the classical joint state of `p : ProbDist (X × M)`
equals `FeedbackBound.mutualInfo p` AND equals `(qRelativeEnt ρ (ρ_A ⊗ ρ_B)).toReal`. -/
theorem qMutualInfo_ofClassical_eq_mutualInfo {X M : Type*} [Fintype X] [DecidableEq X]
    [Fintype M] [DecidableEq M] (p : Landauer.ProbDist (X × M)) :
    qMutualInfo (MState.ofClassical (Bridges.probEquiv p)) = FeedbackBound.mutualInfo p ∧
      (qRelativeEnt (MState.ofClassical (Bridges.probEquiv p))
          ((MState.ofClassical (Bridges.probEquiv p)).traceRight.prod
            (MState.ofClassical (Bridges.probEquiv p)).traceLeft)).toReal =
        FeedbackBound.mutualInfo p := by
  refine ⟨?_, ?_⟩
  · unfold qMutualInfo FeedbackBound.mutualInfo
    rw [ofClassical_traceRight_eq_fstMarginal, ofClassical_traceLeft_eq_sndMarginal,
      ← Bridges.shannonEntropy_eq_Sᵥₙ, ← Bridges.shannonEntropy_eq_Sᵥₙ,
      ← Bridges.shannonEntropy_eq_Sᵥₙ]
    ring
  · rw [ofClassical_traceRight_eq_fstMarginal, ofClassical_traceLeft_eq_sndMarginal,
      ofClassical_prod_eq_probDist_prod]
    have habs : ∀ z : X × M,
        ((FeedbackBound.fstMarginal p).prod (FeedbackBound.sndMarginal p)).prob z = 0 →
          p.prob z = 0 := by
      rintro ⟨x, m⟩ h0
      rcases mul_eq_zero.mp h0 with hx | hm
      · exact FeedbackBound.prob_eq_zero_of_fstMarginal_eq_zero p x m hx
      · exact FeedbackBound.prob_eq_zero_of_sndMarginal_eq_zero p x m hm
    rw [qRelativeEnt_ofClassical_eq_klDiv habs,
      ENNReal.toReal_ofReal (FeedbackBound.klDiv_nonneg habs),
      ← FeedbackBound.mutualInfo_eq_klDiv]

/-- Bridge: QuantumInfo's `qRelativeEnt` between any distribution `p` and the Gibbs state
`WriteFluctuation.gibbs bath E` equals `GibbsClausius.klDiv p (gibbs bath E).prob`, and the
Gibbs relaxation entropy production equals `bath.k * (qRelativeEnt ...).toReal`. -/
theorem gibbsClausius_relaxation_eq_qRelativeEnt {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [Nonempty Ω] (bath : Landauer.ThermalBath) (p : Landauer.ProbDist Ω) (E : Ω → ℝ) :
    (qRelativeEnt (MState.ofClassical (Bridges.probEquiv p))
        (MState.ofClassical (Bridges.probEquiv (WriteFluctuation.gibbs bath E)))).toReal =
      GibbsClausius.klDiv p (WriteFluctuation.gibbs bath E).prob ∧
    Landauer.gibbsEntropy bath.k (WriteFluctuation.gibbs bath E) -
        Landauer.gibbsEntropy bath.k p +
        bath.entropyChange (GibbsClausius.stateEnergy p E -
          GibbsClausius.stateEnergy (WriteFluctuation.gibbs bath E) E) =
      bath.k * (qRelativeEnt (MState.ofClassical (Bridges.probEquiv p))
        (MState.ofClassical (Bridges.probEquiv (WriteFluctuation.gibbs bath E)))).toReal := by
  have habs : ∀ ω : Ω, (WriteFluctuation.gibbs bath E).prob ω = 0 → p.prob ω = 0 := by
    intro ω h0
    have hpos : 0 < (WriteFluctuation.gibbs bath E).prob ω :=
      div_pos (Real.exp_pos _) (WriteFluctuation.partition_pos bath E)
    exact absurd h0 hpos.ne'
  have hrel :
      (qRelativeEnt (MState.ofClassical (Bridges.probEquiv p))
          (MState.ofClassical (Bridges.probEquiv (WriteFluctuation.gibbs bath E)))).toReal =
        GibbsClausius.klDiv p (WriteFluctuation.gibbs bath E).prob := by
    rw [qRelativeEnt_ofClassical_eq_klDiv habs,
      ENNReal.toReal_ofReal (FeedbackBound.klDiv_nonneg habs)]
    rfl
  exact ⟨hrel, by rw [hrel, GibbsClausius.relaxation_production_eq_kl]⟩

end RelativeEntropyBridges

end

end Unification.Physlib

#print axioms Unification.Physlib.HermitianMat.traceLeft_mat
#print axioms Unification.Physlib.HermitianMat.traceRight_mat
#print axioms Unification.Physlib.HermitianMat.traceLeft_trace
#print axioms Unification.Physlib.HermitianMat.traceRight_trace
#print axioms Unification.Physlib.HermitianMat.kronecker_mat
#print axioms Unification.Physlib.HermitianMat.kronecker_nonneg
#print axioms Unification.Physlib.HermitianMat.kronecker_trace
#print axioms Unification.Physlib.HermitianMat.mem_ker_iff
#print axioms Unification.Physlib.HermitianMat.spectralMap_mat
#print axioms Unification.Physlib.HermitianMat.inner_sub_right_hermitian
#print axioms Unification.Physlib.HermitianMat.inner_zero_right_hermitian
#print axioms Unification.Physlib.HermitianMat.inner_spectralMap_eq_doubly_stochastic_sum
#print axioms Unification.Physlib.HermitianMat.inner_eq_doubly_stochastic_sum
#print axioms Unification.Physlib.HermitianMat.inner_self_spectralMap
#print axioms Unification.Physlib.HermitianMat.diagonal_spectralMap
#print axioms Unification.Physlib.HermitianMat.diagonal_log
#print axioms Unification.Physlib.HermitianMat.unitary_row_sum_norm_sq
#print axioms Unification.Physlib.HermitianMat.unitary_col_sum_norm_sq
#print axioms Unification.Physlib.MState.swap_traceLeft
#print axioms Unification.Physlib.MState.swap_traceRight
#print axioms Unification.Physlib.H₁_nonneg
#print axioms Unification.Physlib.Hₛ_nonneg
#print axioms Unification.Physlib.Hₛ_le_log_d
#print axioms Unification.Physlib.Sᵥₙ_nonneg
#print axioms Unification.Physlib.Sᵥₙ_le_log_d
#print axioms Unification.Physlib.Sᵥₙ_eq_neg_trace_log
#print axioms Unification.Physlib.Sᵥₙ_relabel
#print axioms Unification.Physlib.qMutualInfo_symm
#print axioms Unification.Physlib.inner_log_sub_log_nonneg
#print axioms Unification.Physlib.qRelativeEnt_ker
#print axioms Unification.Physlib.qRelativeEnt_toReal_of_ker
#print axioms Unification.Physlib.qRelativeEnt_ne_top_iff
#print axioms Unification.Physlib.qRelativeEnt_eq_top_iff
#print axioms Unification.Physlib.qRelEntropy_self
#print axioms Unification.Physlib.RelativeEntropyBridges.mstate_partialTrace_eq_pageCurve
#print axioms Unification.Physlib.RelativeEntropyBridges.ofClassical_traceRight_eq_fstMarginal
#print axioms Unification.Physlib.RelativeEntropyBridges.ofClassical_traceLeft_eq_sndMarginal
#print axioms Unification.Physlib.RelativeEntropyBridges.ofClassical_prod_eq_probDist_prod
#print axioms Unification.Physlib.RelativeEntropyBridges.ofClassical_ker_le_iff
#print axioms Unification.Physlib.RelativeEntropyBridges.qRelativeEnt_ofClassical_eq_klDiv
#print axioms Unification.Physlib.RelativeEntropyBridges.qMutualInfo_ofClassical_eq_mutualInfo
#print axioms Unification.Physlib.RelativeEntropyBridges.gibbsClausius_relaxation_eq_qRelativeEnt
