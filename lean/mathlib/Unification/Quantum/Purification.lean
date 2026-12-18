import Unification.Quantum.Subadditivity
import Unification.EntanglementSharedStructure

/-!
# Purification

Every state is the marginal of a pure state on a doubled system. The construction
is the spectral decomposition written as a vector: with `ρ = U diag(λ) Uᴴ`, put

`M i k = U i k * sqrt (λ k)`,

so that `M Mᴴ = ρ` and the pure state `|M><M|` on `ι × ι` has `ρ` as its left
marginal.

The construction is chosen so that the *complementary* marginal is not merely
isospectral with `ρ` but literally diagonal:
`purifyMat_partialTraceLeft` gives `Tr_A |M><M| = diag(λ)`. This matters. The
general fact that a pure state's two marginals carry the same entropy is a Schmidt
decomposition statement and is not proved here; for the purification built in this
file it is not needed, because the complementary marginal's spectrum can be read
off, and `vonNeumannEntropy_purifyRight` gives `S(C) = S(ρ)` from
`vonNeumannEntropy_diagonal` alone.

What this supplies for Araki-Lieb is therefore the `S(AB) = S(C)` half. The other
half, `S(A) = S(BC)` for a different bipartition of the same pure state, does need
the general Schmidt statement, which this file does not prove;
`Unification.Quantum.Isospectral` does, as
`vonNeumannEntropy_reducedLeft_eq_reducedRight`.
-/

namespace Unification.Quantum

open Unification.MeasurementAsErasure Matrix
open scoped Kronecker ComplexOrder MatrixOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The canonical purification of `ρ`, as a coefficient matrix on `ι × ι`:
`M i k = U i k * sqrt (λ k)` for the spectral data of `ρ`. -/
noncomputable def purifyMat (ρ : DensityMatrix ι) : Matrix ι ι ℂ :=
  Matrix.of fun i k => ρ.isHermitian.eigenvectorUnitary.val i k
    * ((Real.sqrt (ρ.isHermitian.eigenvalues k) : ℝ) : ℂ)

/-- `sqrt (λ k) * sqrt (λ k) = λ k`, in `ℂ`: the eigenvalues of a state are
nonnegative. -/
private theorem sqrt_mul_sqrt_eigenvalue (ρ : DensityMatrix ι) (k : ι) :
    ((Real.sqrt (ρ.isHermitian.eigenvalues k) : ℝ) : ℂ)
      * ((Real.sqrt (ρ.isHermitian.eigenvalues k) : ℝ) : ℂ)
      = ((ρ.isHermitian.eigenvalues k : ℝ) : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (ρ.posSemidef.eigenvalues_nonneg k)]

/-- **`M Mᴴ = ρ`**: the left marginal of the purification is the state itself. -/
theorem purifyMat_mul_conjTranspose (ρ : DensityMatrix ι) :
    purifyMat ρ * (purifyMat ρ)ᴴ = ρ.mat := by
  have hspec : ρ.mat = ρ.isHermitian.eigenvectorUnitary.val
      * Matrix.diagonal (fun k => ((ρ.isHermitian.eigenvalues k : ℝ) : ℂ))
      * star ρ.isHermitian.eigenvectorUnitary.val := by
    simpa [Unitary.conjStarAlgAut_apply, Function.comp_def] using ρ.isHermitian.spectral_theorem
  ext i j
  rw [hspec]
  simp only [purifyMat, Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply,
    Matrix.star_eq_conjTranspose, Matrix.diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, star_mul', RCLike.star_def, Complex.conj_ofReal,
    ite_true]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← sqrt_mul_sqrt_eigenvalue ρ k]
  ring

/-- **`Mᵀ (Mᵀ)ᴴ = diag(λ)`**: the complementary marginal is diagonal, carrying the
state's own spectrum. This is what makes the Schmidt decomposition unnecessary for
the purification built here. -/
theorem purifyMat_transpose_mul_conjTranspose (ρ : DensityMatrix ι) :
    (purifyMat ρ)ᵀ * ((purifyMat ρ)ᵀ)ᴴ
      = Matrix.diagonal (fun k => ((ρ.isHermitian.eigenvalues k : ℝ) : ℂ)) := by
  have hUU : star ρ.isHermitian.eigenvectorUnitary.val
      * ρ.isHermitian.eigenvectorUnitary.val = 1 := ρ.isHermitian.eigenvectorUnitary.2.1
  ext k m
  have hcol : ∑ i : ι, (starRingEnd ℂ) (ρ.isHermitian.eigenvectorUnitary.val i m)
      * ρ.isHermitian.eigenvectorUnitary.val i k = if m = k then 1 else 0 := by
    have h := congrFun (congrFun hUU m) k
    simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.one_apply] using h
  simp only [purifyMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Matrix.conjTranspose_apply, Matrix.transpose_apply, Matrix.diagonal_apply, star_mul',
    RCLike.star_def, Complex.conj_ofReal]
  calc ∑ i : ι, ρ.isHermitian.eigenvectorUnitary.val i k
          * ((Real.sqrt (ρ.isHermitian.eigenvalues k) : ℝ) : ℂ)
          * ((starRingEnd ℂ) (ρ.isHermitian.eigenvectorUnitary.val i m)
            * ((Real.sqrt (ρ.isHermitian.eigenvalues m) : ℝ) : ℂ))
      = (((Real.sqrt (ρ.isHermitian.eigenvalues k) : ℝ) : ℂ)
          * ((Real.sqrt (ρ.isHermitian.eigenvalues m) : ℝ) : ℂ))
        * ∑ i : ι, (starRingEnd ℂ) (ρ.isHermitian.eigenvectorUnitary.val i m)
            * ρ.isHermitian.eigenvectorUnitary.val i k := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ = if k = m then ((ρ.isHermitian.eigenvalues k : ℝ) : ℂ) else 0 := by
        rw [hcol]
        by_cases h : m = k
        · subst h
          simp only [ite_true, mul_one]
          rw [sqrt_mul_sqrt_eigenvalue]
        · simp [h, Ne.symm h]

/-- The purification is a unit vector. -/
theorem purifyMat_isPureState (ρ : DensityMatrix ι) :
    EntanglementSharedStructure.IsPureState (purifyMat ρ) := by
  unfold EntanglementSharedStructure.IsPureState
  rw [purifyMat_mul_conjTranspose]
  exact ρ.trace_eq_one

/-- The purification's left marginal *is* `ρ`, as a density matrix. -/
theorem purify_reducedLeft (ρ : DensityMatrix ι) :
    EntanglementSharedStructure.reducedLeft (purifyMat ρ) (purifyMat_isPureState ρ) = ρ :=
  DensityMatrix.ext (by
    rw [EntanglementSharedStructure.reducedLeft_mat, purifyMat_mul_conjTranspose])

/-- The complementary marginal as a density matrix. -/
noncomputable def purifyRight (ρ : DensityMatrix ι) : DensityMatrix ι :=
  EntanglementSharedStructure.reducedRight (purifyMat ρ) (purifyMat_isPureState ρ)

/-- **`S(C) = S(ρ)`.** The purification's complementary marginal carries exactly
the entropy of the state purified, read off its diagonal -- no Schmidt
decomposition needed. -/
theorem vonNeumannEntropy_purifyRight (ρ : DensityMatrix ι) :
    vonNeumannEntropy (purifyRight ρ) = vonNeumannEntropy ρ := by
  have hdiag : (purifyRight ρ).mat
      = Matrix.diagonal (fun k => ((ρ.isHermitian.eigenvalues k : ℝ) : ℂ)) := by
    rw [purifyRight, EntanglementSharedStructure.reducedRight_mat,
      purifyMat_transpose_mul_conjTranspose]
  rw [EntanglementSharedStructure.vonNeumannEntropy_diagonal (purifyRight ρ)
    (fun k => ρ.isHermitian.eigenvalues k) hdiag]
  rfl

end Unification.Quantum

section Audit
open Unification.Quantum
#print axioms Unification.Quantum.purifyMat_mul_conjTranspose
#print axioms Unification.Quantum.purifyMat_isPureState
#print axioms Unification.Quantum.purifyMat_transpose_mul_conjTranspose
#print axioms Unification.Quantum.purify_reducedLeft
#print axioms Unification.Quantum.vonNeumannEntropy_purifyRight
end Audit
