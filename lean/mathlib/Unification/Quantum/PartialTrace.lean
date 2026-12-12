import Mathlib.Analysis.Matrix.PosDef

/-! # Partial traces of finite bipartite matrices

Tracing out either factor preserves the trace and positive semidefiniteness.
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

end

end Unification.Quantum

#print axioms Unification.Quantum.partialTraceRight_trace
#print axioms Unification.Quantum.partialTraceRight_posSemidef
#print axioms Unification.Quantum.partialTraceLeft_trace
#print axioms Unification.Quantum.partialTraceLeft_posSemidef
