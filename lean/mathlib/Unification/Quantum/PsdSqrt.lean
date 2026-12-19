import Unification.MeasurementAsErasure

/-!
# A Hermitian square root of a positive semidefinite matrix

`MeasurementAsErasure.spectralMap` already applies a real function to a Hermitian
matrix through its eigendecomposition. Taking that function to be `Real.sqrt` gives
a Hermitian `√X` with `√X * √X = X`, which is what is needed to realise an abstract
family of vectors in coordinates: a positive semidefinite matrix is the Gram matrix
of the columns of its own square root.

This is the one ingredient the oscillator's mixed case needs beyond
`CellBio.OscillatorRegister`'s Gram construction, and it is general matrix algebra,
so it lives here. Mathlib at this version has no `Matrix.PosSemidef.sqrt`.
-/

noncomputable section
namespace Unification.Quantum

open Unification.MeasurementAsErasure Matrix
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The Hermitian square root** of a positive semidefinite matrix. -/
def psdSqrt {X : Matrix ι ι ℂ} (hX : X.PosSemidef) : Matrix ι ι ℂ :=
  spectralMap hX.isHermitian Real.sqrt

theorem psdSqrt_isHermitian {X : Matrix ι ι ℂ} (hX : X.PosSemidef) :
    (psdSqrt hX).IsHermitian := by
  set U : Matrix ι ι ℂ := hX.isHermitian.eigenvectorUnitary.val with hU
  have hD : (Matrix.diagonal
      (fun i => ((Real.sqrt (hX.isHermitian.eigenvalues i) : ℝ) : ℂ)))ᴴ
      = Matrix.diagonal (fun i => ((Real.sqrt (hX.isHermitian.eigenvalues i) : ℝ) : ℂ)) := by
    rw [Matrix.diagonal_conjTranspose]
    congr 1
  show (U * Matrix.diagonal
      (fun i => ((Real.sqrt (hX.isHermitian.eigenvalues i) : ℝ) : ℂ)) * star U).IsHermitian
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose, hD,
    Matrix.mul_assoc, ← Matrix.star_eq_conjTranspose]

/-- **It is a square root.** -/
theorem psdSqrt_mul_self {X : Matrix ι ι ℂ} (hX : X.PosSemidef) :
    psdSqrt hX * psdSqrt hX = X := by
  set U : Matrix ι ι ℂ := hX.isHermitian.eigenvectorUnitary.val with hU
  set lam := hX.isHermitian.eigenvalues with hlam
  have hUU : star U * U = 1 := hX.isHermitian.eigenvectorUnitary.2.1
  have hspec : X = U * Matrix.diagonal (RCLike.ofReal ∘ lam) * star U := by
    simpa [Unitary.conjStarAlgAut_apply] using hX.isHermitian.spectral_theorem
  have hD : Matrix.diagonal (fun i => ((Real.sqrt (lam i) : ℝ) : ℂ))
        * Matrix.diagonal (fun i => ((Real.sqrt (lam i) : ℝ) : ℂ))
      = Matrix.diagonal (RCLike.ofReal ∘ lam) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    show ((Real.sqrt (lam i) : ℝ) : ℂ) * ((Real.sqrt (lam i) : ℝ) : ℂ)
        = ((lam i : ℝ) : ℂ)
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hX.eigenvalues_nonneg i)]
  show (U * Matrix.diagonal (fun i => ((Real.sqrt (lam i) : ℝ) : ℂ)) * star U)
      * (U * Matrix.diagonal (fun i => ((Real.sqrt (lam i) : ℝ) : ℂ)) * star U) = X
  calc (U * Matrix.diagonal (fun i => ((Real.sqrt (lam i) : ℝ) : ℂ)) * star U)
        * (U * Matrix.diagonal (fun i => ((Real.sqrt (lam i) : ℝ) : ℂ)) * star U)
      = U * (Matrix.diagonal (fun i => ((Real.sqrt (lam i) : ℝ) : ℂ))
          * ((star U * U) * (Matrix.diagonal (fun i => ((Real.sqrt (lam i) : ℝ) : ℂ))
            * star U))) := by simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal (fun i => ((Real.sqrt (lam i) : ℝ) : ℂ))
          * (Matrix.diagonal (fun i => ((Real.sqrt (lam i) : ℝ) : ℂ))
            * star U)) := by rw [hUU, Matrix.one_mul]
    _ = U * ((Matrix.diagonal (fun i => ((Real.sqrt (lam i) : ℝ) : ℂ))
          * Matrix.diagonal (fun i => ((Real.sqrt (lam i) : ℝ) : ℂ)))
            * star U) := by simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal (RCLike.ofReal ∘ lam) * star U) := by rw [hD]
    _ = X := by rw [hspec]; simp only [Matrix.mul_assoc]

end Unification.Quantum
end

section Audit
#print axioms Unification.Quantum.psdSqrt_isHermitian
#print axioms Unification.Quantum.psdSqrt_mul_self
end Audit
