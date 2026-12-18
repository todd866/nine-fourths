import Unification.Quantum.KroneckerKernel

/-!
# Subadditivity with no faithfulness hypothesis

`Unification.Quantum.Subadditivity` proves `S(ρ_AB) ≤ S(ρ_A) + S(ρ_B)` for a joint
state whose marginals are *faithful*, and says so. The hypothesis was never part of
the physics: a readout's dilation is an isometry into a larger space, so its
marginals are singular by construction, and every use of subadditivity in the cell
cycle argument is of exactly that kind. This file removes it.

Two things needed faithfulness.

* **Klein's kernel hypothesis.** Supplied in general by
  `mulVec_eq_zero_of_kroneckerMarginals`.
* **The Kronecker logarithm.** `matrixLog_kronecker` needs positive definiteness
  because `log (a b) = log a + log b` fails at a zero eigenvalue: with Mathlib's
  `log 0 = 0`, the two sides of that identity differ exactly on the eigenvalue
  pairs where `a_j = 0` or `b_k = 0`. The matrices really do differ there, so the
  identity cannot be rescued. What survives is the only thing the entropy argument
  uses: the *trace against the joint state* is the same either way, because the
  joint state has no weight on those pairs. That is
  `trace_mul_matrixLog_kroneckerMarginals`, proved here by reading both logarithms
  in the Kronecker eigenbasis and killing term by term -- an eigenvalue pair with
  `a_j b_k = 0` gives a basis vector in `ker (ρ_A ⊗ ρ_B)`, hence in `ker ρ_AB`.

With both in hand the identity `S(ρ_A) + S(ρ_B) - S(ρ_AB) = D(ρ_AB ‖ ρ_A ⊗ ρ_B)`
and subadditivity itself hold for every joint state, with equality exactly for a
product state.
-/

namespace Unification.Quantum

open Unification.MeasurementAsErasure Matrix
open scoped Kronecker ComplexOrder MatrixOrder

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-! ### Reading a Kronecker product in the product eigenbasis -/

/-- The Kronecker product of the two eigenvector unitaries diagonalises `A ⊗ₖ B`,
with the products of eigenvalues on the diagonal. Hermitian is enough; the
positive definite case is `matrixLog_kronecker`'s first step. -/
theorem kronecker_spectral {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    A ⊗ₖ B
      = (hA.eigenvectorUnitary.val ⊗ₖ hB.eigenvectorUnitary.val)
        * Matrix.diagonal
            (fun r : ι × κ => ((hA.eigenvalues r.1 * hB.eigenvalues r.2 : ℝ) : ℂ))
        * star (hA.eigenvectorUnitary.val ⊗ₖ hB.eigenvectorUnitary.val) := by
  set U : Matrix ι ι ℂ := hA.eigenvectorUnitary.val with hUdef
  set V : Matrix κ κ ℂ := hB.eigenvectorUnitary.val with hVdef
  have hAs : A = U * Matrix.diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) * star U := by
    simpa [hUdef, Unitary.conjStarAlgAut_apply, Function.comp_def] using hA.spectral_theorem
  have hBs : B = V * Matrix.diagonal (fun j => ((hB.eigenvalues j : ℝ) : ℂ)) * star V := by
    simpa [hVdef, Unitary.conjStarAlgAut_apply, Function.comp_def] using hB.spectral_theorem
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker]
  rw [show Matrix.diagonal
        (fun r : ι × κ => ((hA.eigenvalues r.1 * hB.eigenvalues r.2 : ℝ) : ℂ))
      = Matrix.diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ))
          ⊗ₖ Matrix.diagonal (fun j => ((hB.eigenvalues j : ℝ) : ℂ)) by
    rw [Matrix.diagonal_kronecker_diagonal]; push_cast; rfl]
  conv_lhs => rw [hAs, hBs]
  simp only [Matrix.mul_kronecker_mul, Matrix.star_eq_conjTranspose]

/-- `log (A ⊗ B)`, read in the product eigenbasis: the logarithm of the product of
eigenvalues sits on the diagonal. -/
theorem matrixLog_kronecker_eq_diagonal {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    matrixLog (isHermitian_kronecker hA hB)
      = (hA.eigenvectorUnitary.val ⊗ₖ hB.eigenvectorUnitary.val)
        * Matrix.diagonal
            (fun r : ι × κ => ((Real.log (hA.eigenvalues r.1 * hB.eigenvalues r.2) : ℝ) : ℂ))
        * star (hA.eigenvectorUnitary.val ⊗ₖ hB.eigenvectorUnitary.val) :=
  matrixLog_eq_of_spectral _
    (unitary_kronecker hA.eigenvectorUnitary.2 hB.eigenvectorUnitary.2)
    (kronecker_spectral hA hB)

/-- `log A ⊗ 1 + 1 ⊗ log B`, read in the same basis: the *sum* of the logarithms of
the eigenvalues sits on the diagonal. Comparing with
`matrixLog_kronecker_eq_diagonal` localises the whole discrepancy to the diagonal
entries where an eigenvalue vanishes. -/
theorem kronecker_logSum_eq_diagonal {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    matrixLog hA ⊗ₖ (1 : Matrix κ κ ℂ) + (1 : Matrix ι ι ℂ) ⊗ₖ matrixLog hB
      = (hA.eigenvectorUnitary.val ⊗ₖ hB.eigenvectorUnitary.val)
        * Matrix.diagonal
            (fun r : ι × κ =>
              ((Real.log (hA.eigenvalues r.1) + Real.log (hB.eigenvalues r.2) : ℝ) : ℂ))
        * star (hA.eigenvectorUnitary.val ⊗ₖ hB.eigenvectorUnitary.val) := by
  set U : Matrix ι ι ℂ := hA.eigenvectorUnitary.val with hUdef
  set V : Matrix κ κ ℂ := hB.eigenvectorUnitary.val with hVdef
  have hUmem : U ∈ unitary (Matrix ι ι ℂ) := hA.eigenvectorUnitary.2
  have hVmem : V ∈ unitary (Matrix κ κ ℂ) := hB.eigenvectorUnitary.2
  have hAs : A = U * Matrix.diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) * star U := by
    simpa [hUdef, Unitary.conjStarAlgAut_apply, Function.comp_def] using hA.spectral_theorem
  have hBs : B = V * Matrix.diagonal (fun j => ((hB.eigenvalues j : ℝ) : ℂ)) * star V := by
    simpa [hVdef, Unitary.conjStarAlgAut_apply, Function.comp_def] using hB.spectral_theorem
  have hsplit : Matrix.diagonal
        (fun r : ι × κ =>
          ((Real.log (hA.eigenvalues r.1) + Real.log (hB.eigenvalues r.2) : ℝ) : ℂ))
      = Matrix.diagonal (fun i => ((Real.log (hA.eigenvalues i) : ℝ) : ℂ))
          ⊗ₖ (1 : Matrix κ κ ℂ)
        + (1 : Matrix ι ι ℂ)
          ⊗ₖ Matrix.diagonal (fun j => ((Real.log (hB.eigenvalues j) : ℝ) : ℂ)) := by
    rw [show (1 : Matrix κ κ ℂ) = Matrix.diagonal (fun _ : κ => (1 : ℂ)) by simp,
      show (1 : Matrix ι ι ℂ) = Matrix.diagonal (fun _ : ι => (1 : ℂ)) by simp,
      Matrix.diagonal_kronecker_diagonal, Matrix.diagonal_kronecker_diagonal,
      Matrix.diagonal_add]
    refine congrArg Matrix.diagonal (funext fun r => ?_)
    push_cast
    ring
  rw [hsplit, Matrix.mul_add, Matrix.add_mul]
  congr 1
  · rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
      show (1 : Matrix κ κ ℂ) = (1 : Matrix κ κ ℂ) * 1 from (Matrix.one_mul _).symm,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    rw [matrixLog_eq_of_spectral hA hUmem hAs]
    simp only [Matrix.mul_one, Matrix.star_eq_conjTranspose]
    rw [show V * Vᴴ = 1 from hVmem.2]
  · rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
      show (1 : Matrix ι ι ℂ) = (1 : Matrix ι ι ℂ) * 1 from (Matrix.one_mul _).symm,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    rw [matrixLog_eq_of_spectral hB hVmem hBs]
    simp only [Matrix.mul_one, Matrix.star_eq_conjTranspose]
    rw [show U * Uᴴ = 1 from hUmem.2]

/-! ### A trace against a conjugated diagonal is a sum of quadratic forms -/

/-- `Tr(ρ W D Wᴴ) = ∑ r, D r r ⟪w_r, ρ w_r⟫`, where `w_r` is the `r`-th column of
`W`. No unitarity is needed: this is just the trace written out. -/
theorem trace_mul_conj_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    (ρ W : Matrix n n ℂ) (e : n → ℂ) :
    (ρ * (W * Matrix.diagonal e * star W)).trace
      = ∑ r : n, e r * (star (fun p => W p r) ⬝ᵥ (ρ *ᵥ (fun p => W p r))) := by
  have h1 : (ρ * (W * Matrix.diagonal e * star W)).trace
      = (star W * ρ * W * Matrix.diagonal e).trace := by
    rw [show ρ * (W * Matrix.diagonal e * star W) = (ρ * W * Matrix.diagonal e) * star W by
      simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have h2 : ∀ r : n, (star W * ρ * W) r r
      = star (fun p => W p r) ⬝ᵥ (ρ *ᵥ (fun p => W p r)) := by
    intro r
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      dotProduct, Pi.star_apply, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
    ring
  rw [h1, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_diagonal]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [h2 r, mul_comm]

/-! ### The discrepancy sits where the joint state has no weight -/

/-- A basis vector of the product eigenbasis whose eigenvalue product vanishes is
killed by the joint state. -/
theorem mulVec_eigenvectorBasis_eq_zero_of_eigenvalue_eq_zero
    {ρ : Matrix (ι × κ) (ι × κ) ℂ} (hρ : ρ.PosSemidef)
    (hA : (partialTraceRight ρ).IsHermitian) (hB : (partialTraceLeft ρ).IsHermitian)
    {j : ι} {k : κ} (h : hA.eigenvalues j * hB.eigenvalues k = 0) :
    ρ *ᵥ (fun p : ι × κ =>
        (⇑(hA.eigenvectorBasis j)) p.1 * (⇑(hB.eigenvectorBasis k)) p.2) = 0 := by
  classical
  refine mulVec_eq_zero_of_kroneckerMarginals hρ ?_
  rw [kronecker_mulVec_eigenvectorBasis hA hB j k, h]
  simp

/-- **The joint state cannot tell the two logarithms apart.** For any joint state,
`Tr(ρ log(ρ_A ⊗ ρ_B)) = Tr(ρ (log ρ_A ⊗ 1 + 1 ⊗ log ρ_B))`, with no faithfulness
assumption -- even though the two matrices differ whenever a marginal is singular.
The discrepancy is diagonal in the product eigenbasis and supported exactly on the
pairs with `a_j b_k = 0`, and there the basis vector lies in `ker ρ`. -/
theorem trace_mul_matrixLog_kroneckerMarginals
    {ρ : Matrix (ι × κ) (ι × κ) ℂ} (hρ : ρ.PosSemidef)
    (hA : (partialTraceRight ρ).IsHermitian) (hB : (partialTraceLeft ρ).IsHermitian) :
    (ρ * matrixLog (isHermitian_kronecker hA hB)).trace
      = (ρ * (matrixLog hA ⊗ₖ (1 : Matrix κ κ ℂ)
          + (1 : Matrix ι ι ℂ) ⊗ₖ matrixLog hB)).trace := by
  classical
  set U : Matrix ι ι ℂ := hA.eigenvectorUnitary.val with hUdef
  set V : Matrix κ κ ℂ := hB.eigenvectorUnitary.val with hVdef
  set W : Matrix (ι × κ) (ι × κ) ℂ := U ⊗ₖ V with hWdef
  have hAps : (partialTraceRight ρ).PosSemidef := partialTraceRight_posSemidef hρ
  have hBps : (partialTraceLeft ρ).PosSemidef := partialTraceLeft_posSemidef hρ
  have hcol : ∀ r : ι × κ, (fun p : ι × κ => W p r)
      = fun p : ι × κ => (⇑(hA.eigenvectorBasis r.1)) p.1 * (⇑(hB.eigenvectorBasis r.2)) p.2 := by
    intro r; funext p
    rw [hWdef]
    rfl
  rw [matrixLog_kronecker_eq_diagonal hA hB, kronecker_logSum_eq_diagonal hA hB,
    ← hUdef, ← hVdef, ← hWdef, trace_mul_conj_diagonal, trace_mul_conj_diagonal]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hab : hA.eigenvalues r.1 * hB.eigenvalues r.2 = 0
  · -- the basis vector is in the kernel, so both terms vanish
    have hz : ρ *ᵥ (fun p : ι × κ => W p r) = 0 := by
      rw [hcol r]
      exact mulVec_eigenvectorBasis_eq_zero_of_eigenvalue_eq_zero hρ hA hB hab
    rw [hz, dotProduct_zero, mul_zero, mul_zero]
  · -- both eigenvalues are nonzero, so the logarithms agree
    have ha : hA.eigenvalues r.1 ≠ 0 := fun h => hab (by rw [h, zero_mul])
    have hb : hB.eigenvalues r.2 ≠ 0 := fun h => hab (by rw [h, mul_zero])
    rw [Real.log_mul ha hb]

/-! ### Subadditivity, unconditionally -/

/-- **The gap is a relative entropy, for every joint state.**
`S(ρ_A) + S(ρ_B) - S(ρ_AB) = D(ρ_AB ‖ ρ_A ⊗ ρ_B)`, with no faithfulness
hypothesis. -/
theorem vonNeumann_add_sub_eq_relEnt_marginals (ρ : DensityMatrix (ι × κ)) :
    vonNeumannEntropy (marginalLeft ρ) + vonNeumannEntropy (marginalRight ρ)
        - vonNeumannEntropy ρ
      = quantumRelEnt ρ (kroneckerDensity (marginalLeft ρ) (marginalRight ρ)) := by
  set a := marginalLeft ρ with hadef
  set b := marginalRight ρ with hbdef
  set σ := kroneckerDensity a b with hsdef
  have hkey : (ρ.mat * matrixLog σ.isHermitian).trace
      = (ρ.mat * (matrixLog a.isHermitian ⊗ₖ (1 : Matrix κ κ ℂ)
          + (1 : Matrix ι ι ℂ) ⊗ₖ matrixLog b.isHermitian)).trace :=
    trace_mul_matrixLog_kroneckerMarginals ρ.posSemidef a.isHermitian b.isHermitian
  have hcross : ((ρ.mat * matrixLog σ.isHermitian).trace).re
      = ((a.mat * matrixLog a.isHermitian).trace).re
        + ((b.mat * matrixLog b.isHermitian).trace).re := by
    rw [hkey, Matrix.mul_add, Matrix.trace_add, Complex.add_re,
      trace_mul_kronecker_one, trace_mul_one_kronecker]
    rfl
  rw [quantumRelEnt, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, hcross,
    vonNeumannEntropy_eq_neg_trace_log ρ, vonNeumannEntropy_eq_neg_trace_log a,
    vonNeumannEntropy_eq_neg_trace_log b]
  ring

/-- Klein's kernel hypothesis for a joint state against the product of its
marginals, in the form the relative entropy results take it. -/
theorem kroneckerMarginals_kernel_le (ρ : DensityMatrix (ι × κ)) :
    ∀ v : ι × κ → ℂ,
      (kroneckerDensity (marginalLeft ρ) (marginalRight ρ)).mat *ᵥ v = 0 → ρ.mat *ᵥ v = 0 :=
  fun _ hv => mulVec_eq_zero_of_kroneckerMarginals ρ.posSemidef hv

/-- **Subadditivity.** `S(ρ_AB) ≤ S(ρ_A) + S(ρ_B)` for every joint state. -/
theorem vonNeumannEntropy_le_add_marginals' (ρ : DensityMatrix (ι × κ)) :
    vonNeumannEntropy ρ
      ≤ vonNeumannEntropy (marginalLeft ρ) + vonNeumannEntropy (marginalRight ρ) := by
  have hklein := (quantumRelEnt_nonneg_and_eq_zero_iff (kroneckerMarginals_kernel_le ρ)).1
  have hid := vonNeumann_add_sub_eq_relEnt_marginals ρ
  linarith

/-- **Equality exactly for a product state**, for every joint state. -/
theorem vonNeumannEntropy_eq_add_marginals_iff' (ρ : DensityMatrix (ι × κ)) :
    vonNeumannEntropy ρ
        = vonNeumannEntropy (marginalLeft ρ) + vonNeumannEntropy (marginalRight ρ)
      ↔ ρ = kroneckerDensity (marginalLeft ρ) (marginalRight ρ) := by
  have hzero := (quantumRelEnt_nonneg_and_eq_zero_iff (kroneckerMarginals_kernel_le ρ)).2
  have hid := vonNeumann_add_sub_eq_relEnt_marginals ρ
  constructor
  · intro heq; exact hzero.mp (by linarith)
  · intro heq
    have : quantumRelEnt ρ (kroneckerDensity (marginalLeft ρ) (marginalRight ρ)) = 0 :=
      hzero.mpr heq
    linarith

end Unification.Quantum

section Audit
open Unification.Quantum
#print axioms Unification.Quantum.kronecker_spectral
#print axioms Unification.Quantum.matrixLog_kronecker_eq_diagonal
#print axioms Unification.Quantum.kronecker_logSum_eq_diagonal
#print axioms Unification.Quantum.trace_mul_conj_diagonal
#print axioms Unification.Quantum.mulVec_eigenvectorBasis_eq_zero_of_eigenvalue_eq_zero
#print axioms Unification.Quantum.trace_mul_matrixLog_kroneckerMarginals
#print axioms Unification.Quantum.vonNeumann_add_sub_eq_relEnt_marginals
#print axioms Unification.Quantum.vonNeumannEntropy_le_add_marginals'
#print axioms Unification.Quantum.vonNeumannEntropy_eq_add_marginals_iff'
end Audit
