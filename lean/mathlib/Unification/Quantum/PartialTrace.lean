import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Partial traces, purity, and Rényi-2 entropy of finite complex matrices

Tracing out either factor of a finite bipartite matrix preserves trace and positive
semidefiniteness. Matrix purity `γ(ρ) = Re Tr(ρᴴ ρ)` (reducing to `Re Tr(ρ²)` for Hermitian
matrices) and Rényi-2 entropy `S₂(ρ) = -ln γ(ρ)` are invariant under unitary conjugation.
-/

namespace Unification.Quantum

open Matrix
open scoped ComplexOrder BigOperators

noncomputable section

/-- Partial trace of a general mixed matrix on `A × B` over the right factor `B`, yielding a
marginal matrix on `A`. -/
def partialTraceRight {A B : Type*} [Fintype B]
    (ρ : Matrix (A × B) (A × B) ℂ) : Matrix A A ℂ :=
  Matrix.of fun i₁ i₂ => ∑ j : B, ρ (i₁, j) (i₂, j)

/-- Partial trace of a general mixed matrix on `A × B` over the left factor `A`, yielding a
marginal matrix on `B`. -/
def partialTraceLeft {A B : Type*} [Fintype A]
    (ρ : Matrix (A × B) (A × B) ℂ) : Matrix B B ℂ :=
  Matrix.of fun j₁ j₂ => ∑ i : A, ρ (i, j₁) (i, j₂)

/-- `partialTraceRight` preserves the full matrix trace: `Tr_A(Tr_B ρ) = Tr(ρ)`. -/
theorem partialTraceRight_trace {A B : Type*} [Fintype A] [Fintype B]
    (ρ : Matrix (A × B) (A × B) ℂ) :
    (partialTraceRight ρ).trace = ρ.trace := by
  simp only [Matrix.trace, Matrix.diag, partialTraceRight, Matrix.of_apply]
  symm
  exact Fintype.sum_prod_type _

/-- `partialTraceLeft` preserves the full matrix trace: `Tr_B(Tr_A ρ) = Tr(ρ)`. -/
theorem partialTraceLeft_trace {A B : Type*} [Fintype A] [Fintype B]
    (ρ : Matrix (A × B) (A × B) ℂ) :
    (partialTraceLeft ρ).trace = ρ.trace := by
  simp only [Matrix.trace, Matrix.diag, partialTraceLeft, Matrix.of_apply]
  rw [Finset.sum_comm]
  symm
  exact Fintype.sum_prod_type _

/-- `partialTraceRight` preserves positive semidefiniteness (`ρ ≥ 0 → Tr_B ρ ≥ 0`). -/
theorem partialTraceRight_posSemidef {A B : Type*} [Fintype A] [Fintype B]
    {ρ : Matrix (A × B) (A × B) ℂ} (hρ : ρ.PosSemidef) :
    (partialTraceRight ρ).PosSemidef := by
  have heq : partialTraceRight ρ =
      ∑ j : B, ρ.submatrix (fun i : A => (i, j)) (fun i : A => (i, j)) := by
    ext i₁ i₂
    simp [partialTraceRight, Matrix.sum_apply, Matrix.submatrix_apply]
  rw [heq]
  exact posSemidef_sum Finset.univ fun j _ => hρ.submatrix (fun i => (i, j))

/-- `partialTraceLeft` preserves positive semidefiniteness (`ρ ≥ 0 → Tr_A ρ ≥ 0`). -/
theorem partialTraceLeft_posSemidef {A B : Type*} [Fintype A] [Fintype B]
    {ρ : Matrix (A × B) (A × B) ℂ} (hρ : ρ.PosSemidef) :
    (partialTraceLeft ρ).PosSemidef := by
  have heq : partialTraceLeft ρ =
      ∑ i : A, ρ.submatrix (fun j : B => (i, j)) (fun j : B => (i, j)) := by
    ext j₁ j₂
    simp [partialTraceLeft, Matrix.sum_apply, Matrix.submatrix_apply]
  rw [heq]
  exact posSemidef_sum Finset.univ fun i _ => hρ.submatrix (fun j => (i, j))

/-- Purity `γ(ρ) = Re Tr(ρᴴ ρ)` of a complex square matrix `ρ` (Hilbert–Schmidt squared norm,
reducing to `Re Tr(ρ²)` whenever `ρ` is Hermitian). -/
def purity {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) : ℝ :=
  (ρᴴ * ρ).trace.re

/-- Rényi-2 fine-grained entropy `S₂(ρ) = -ln γ(ρ)` in nats. -/
def renyiTwo {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) : ℝ :=
  -Real.log (purity ρ)

/-- Entrywise expansion of purity as the sum of squared moduli `∑_{i, j} |ρ_{ij}|²`. -/
theorem purity_eq_sum_normSq {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) :
    purity ρ = ∑ i : ι, ∑ j : ι, Complex.normSq (ρ i j) := by
  unfold purity
  have htr : (ρᴴ * ρ).trace = ∑ j : ι, ∑ i : ι, (Complex.normSq (ρ i j) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj]
  rw [htr, Finset.sum_comm]
  simp

/-- Entrywise expansion of purity in terms of complex norms: `γ(ρ) = ∑_{i, j} ‖ρ i j‖²`. -/
theorem purity_eq_sum_norm_sq {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) :
    purity ρ = ∑ i : ι, ∑ j : ι, ‖ρ i j‖ ^ 2 := by
  rw [purity_eq_sum_normSq]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact Complex.normSq_eq_norm_sq (ρ i j)

/-- The complex trace `Tr(ρᴴ ρ)` equals `(purity ρ : ℂ)` with vanishing imaginary part. -/
theorem trace_conjTranspose_mul_self_eq_purity {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) :
    (ρᴴ * ρ).trace = (purity ρ : ℂ) := by
  rw [purity_eq_sum_normSq]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.ofReal_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj]

/-- Purity is nonnegative for every complex matrix. -/
theorem purity_nonneg {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) :
    0 ≤ purity ρ := by
  rw [purity_eq_sum_normSq]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _

/-- Purity vanishes if and only if the matrix is identically zero. -/
theorem purity_eq_zero_iff {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) :
    purity ρ = 0 ↔ ρ = 0 := by
  rw [purity_eq_sum_normSq]
  constructor
  · intro hz
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg (ρ i j))).mp hz
    ext i j
    have hj := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => Complex.normSq_nonneg (ρ i j))).mp (hi i (Finset.mem_univ i))
    exact Complex.normSq_eq_zero.mp (hj j (Finset.mem_univ j))
  · rintro rfl
    simp

/-- Every nonzero matrix has strictly positive purity. -/
theorem purity_pos_of_ne_zero {ι : Type*} [Fintype ι] {ρ : Matrix ι ι ℂ} (h : ρ ≠ 0) :
    0 < purity ρ :=
  (purity_nonneg ρ).lt_of_ne' (mt (purity_eq_zero_iff ρ).mp h)

/-- For a Hermitian matrix `ρ`, `purity ρ = Re Tr(ρ²)`. -/
theorem purity_of_isHermitian {ι : Type*} [Fintype ι] {ρ : Matrix ι ι ℂ} (h : ρ.IsHermitian) :
    purity ρ = (ρ * ρ).trace.re := by
  unfold purity
  rw [h.eq]

/-- Purity is invariant under conjugate transposition. -/
theorem purity_conjTranspose {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) :
    purity ρᴴ = purity ρ := by
  unfold purity
  rw [conjTranspose_conjTranspose, Matrix.trace_mul_comm]

/-- Purity is invariant under conjugation by any left-unitary matrix (`Uᴴ * U = 1`). -/
theorem purity_unitary_conj_of_left_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : Uᴴ * U = 1) (ρ : Matrix ι ι ℂ) :
    purity (U * ρ * Uᴴ) = purity ρ := by
  unfold purity
  have hgram : (U * ρ * Uᴴ)ᴴ * (U * ρ * Uᴴ) = U * (ρᴴ * ρ) * Uᴴ := by
    calc
      (U * ρ * Uᴴ)ᴴ * (U * ρ * Uᴴ) = U * ρᴴ * (Uᴴ * U) * ρ * Uᴴ := by
        rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
        simp only [Matrix.mul_assoc]
      _ = U * (ρᴴ * ρ) * Uᴴ := by
        rw [hU, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
  rw [hgram, Matrix.trace_mul_cycle, hU, Matrix.one_mul]

/-- Purity is invariant under unitary conjugation `ρ ↦ U ρ Uᴴ`. -/
theorem purity_unitary_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix ι ι ℂ) {U : Matrix ι ι ℂ} (hU : U ∈ unitary (Matrix ι ι ℂ)) :
    purity (U * ρ * Uᴴ) = purity ρ :=
  purity_unitary_conj_of_left_inv (Unitary.mem_iff.mp hU).1 ρ

/-- Rényi-2 entropy is invariant under unitary conjugation `ρ ↦ U ρ Uᴴ`. -/
theorem renyiTwo_unitary_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix ι ι ℂ) {U : Matrix ι ι ℂ} (hU : U ∈ unitary (Matrix ι ι ℂ)) :
    renyiTwo (U * ρ * Uᴴ) = renyiTwo ρ := by
  unfold renyiTwo
  rw [purity_unitary_conj ρ hU]

end

end Unification.Quantum

#print axioms Unification.Quantum.partialTraceRight_trace
#print axioms Unification.Quantum.partialTraceRight_posSemidef
#print axioms Unification.Quantum.partialTraceLeft_trace
#print axioms Unification.Quantum.partialTraceLeft_posSemidef
#print axioms Unification.Quantum.purity_eq_sum_normSq
#print axioms Unification.Quantum.purity_eq_sum_norm_sq
#print axioms Unification.Quantum.trace_conjTranspose_mul_self_eq_purity
#print axioms Unification.Quantum.purity_nonneg
#print axioms Unification.Quantum.purity_eq_zero_iff
#print axioms Unification.Quantum.purity_pos_of_ne_zero
#print axioms Unification.Quantum.purity_of_isHermitian
#print axioms Unification.Quantum.purity_conjTranspose
#print axioms Unification.Quantum.purity_unitary_conj_of_left_inv
#print axioms Unification.Quantum.purity_unitary_conj
#print axioms Unification.Quantum.renyiTwo_unitary_conj
