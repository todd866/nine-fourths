import Unification.Quantum.Isospectral

/-!
# The support of a marginal controls the support of the joint state

Subadditivity as proved in `Subadditivity` assumes faithful marginals, because the
logarithm of a singular state is not well behaved under the Kronecker splitting and
because Klein's inequality carries a support hypothesis. The dilation of a readout
is never faithful -- it is an isometry into a larger space -- so that assumption has
to go if step 5 of the BioSystems draft's Appendix D is to be reached for a coarse
cut.

This file supplies the geometric fact the removal rests on: a vector killed by a
marginal kills the joint state along its whole fibre.

`mulVec_eq_zero_of_partialTraceRight_mulVec_eq_zero`: if `(Tr_B ρ) u = 0` then
`ρ (u ⊗ v) = 0` for every `v`, and symmetrically on the other factor.

The argument is the standard one and needs no spectral theory. For positive
semidefinite `ρ`, the quadratic form at `u ⊗ e_k`, summed over `k`, is exactly the
quadratic form of `Tr_B ρ` at `u`. Each term is nonnegative, so if the total
vanishes every term does, and for a positive semidefinite matrix a vanishing
quadratic form means a vanishing image (`PosSemidef.dotProduct_mulVec_zero_iff`).
Linearity in the second factor finishes it.
-/

namespace Unification.Quantum

open Unification.MeasurementAsErasure Matrix
open scoped Kronecker ComplexOrder MatrixOrder

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- `u` tensored with the `k`-th basis vector of the second factor. -/
def tensorBasisRight (u : ι → ℂ) (k : κ) : ι × κ → ℂ :=
  fun p => u p.1 * (if p.2 = k then 1 else 0)

omit [Fintype ι] [DecidableEq ι] [Fintype κ] in
@[simp]
theorem tensorBasisRight_apply (u : ι → ℂ) (k : κ) (p : ι × κ) :
    tensorBasisRight u k p = u p.1 * (if p.2 = k then 1 else 0) := rfl

omit [DecidableEq ι] in
/-- `ρ` applied to `u ⊗ e_k`, entrywise. -/
theorem mulVec_tensorBasisRight (ρ : Matrix (ι × κ) (ι × κ) ℂ) (u : ι → ℂ) (k : κ)
    (p : ι × κ) : (ρ *ᵥ tensorBasisRight u k) p = ∑ j : ι, ρ p (j, k) * u j := by
  classical
  simp only [Matrix.mulVec, dotProduct, tensorBasisRight_apply, Fintype.sum_prod_type,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

omit [DecidableEq ι] in
/-- The quadratic form of `ρ` at `u ⊗ e_k`, expanded. -/
private theorem quadratic_tensorBasisRight (ρ : Matrix (ι × κ) (ι × κ) ℂ) (u : ι → ℂ) (k : κ) :
    star (tensorBasisRight u k) ⬝ᵥ ρ *ᵥ (tensorBasisRight u k)
      = ∑ i : ι, ∑ j : ι, (starRingEnd ℂ) (u i) * (ρ (i, k) (j, k) * u j) := by
  classical
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, tensorBasisRight_apply,
    mulVec_tensorBasisRight, Fintype.sum_prod_type, apply_ite, map_zero,
    ite_mul, zero_mul, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_one]
  simp only [Finset.mul_sum]

omit [DecidableEq ι] [DecidableEq κ] in
/-- The quadratic form of `Tr_B ρ` at `u`, expanded. -/
private theorem quadratic_partialTraceRight (ρ : Matrix (ι × κ) (ι × κ) ℂ) (u : ι → ℂ) :
    star u ⬝ᵥ (partialTraceRight ρ) *ᵥ u
      = ∑ i : ι, ∑ j : ι, ∑ k : κ, (starRingEnd ℂ) (u i) * (ρ (i, k) (j, k) * u j) := by
  classical
  simp only [dotProduct, Matrix.mulVec, partialTraceRight, Matrix.of_apply, Pi.star_apply,
    RCLike.star_def, Finset.sum_mul, Finset.mul_sum]

omit [DecidableEq ι] in
/-- The quadratic form of `Tr_B ρ` at `u` is the sum over `k` of the quadratic
forms of `ρ` at `u ⊗ e_k`. -/
theorem dotProduct_partialTraceRight_eq_sum (ρ : Matrix (ι × κ) (ι × κ) ℂ) (u : ι → ℂ) :
    star u ⬝ᵥ (partialTraceRight ρ) *ᵥ u
      = ∑ k : κ, star (tensorBasisRight u k) ⬝ᵥ ρ *ᵥ (tensorBasisRight u k) := by
  rw [quadratic_partialTraceRight]
  simp only [quadratic_tensorBasisRight]
  have hswap : ∀ i : ι,
      (∑ j : ι, ∑ k : κ, (starRingEnd ℂ) (u i) * (ρ (i, k) (j, k) * u j))
        = ∑ k : κ, ∑ j : ι, (starRingEnd ℂ) (u i) * (ρ (i, k) (j, k) * u j) :=
    fun i => Finset.sum_comm
  simp only [hswap]
  rw [Finset.sum_comm]

omit [DecidableEq ι] in
/-- **A vector killed by the left marginal kills the joint state along its fibre.** -/
theorem mulVec_eq_zero_of_partialTraceRight_mulVec_eq_zero
    {ρ : Matrix (ι × κ) (ι × κ) ℂ} (hρ : ρ.PosSemidef) {u : ι → ℂ}
    (hu : partialTraceRight ρ *ᵥ u = 0) (v : κ → ℂ) :
    ρ *ᵥ (fun p : ι × κ => u p.1 * v p.2) = 0 := by
  classical
  have hPT : (partialTraceRight ρ).PosSemidef := partialTraceRight_posSemidef hρ
  have hq : star u ⬝ᵥ (partialTraceRight ρ) *ᵥ u = 0 :=
    hPT.dotProduct_mulVec_zero_iff.mpr hu
  rw [dotProduct_partialTraceRight_eq_sum] at hq
  have hnonneg : ∀ k ∈ (Finset.univ : Finset κ),
      0 ≤ star (tensorBasisRight u k) ⬝ᵥ ρ *ᵥ (tensorBasisRight u k) :=
    fun k _ => hρ.dotProduct_mulVec_nonneg _
  have hk : ∀ k : κ, ρ *ᵥ (tensorBasisRight u k) = 0 := fun k =>
    hρ.dotProduct_mulVec_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hq k (Finset.mem_univ k))
  funext p
  have hterm : ∀ k : κ, ∑ j : ι, ρ p (j, k) * u j = 0 := by
    intro k
    have h := congrFun (hk k) p
    rwa [mulVec_tensorBasisRight, Pi.zero_apply] at h
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  calc ∑ i : ι, ∑ k : κ, ρ p (i, k) * (u i * v k)
      = ∑ k : κ, v k * ∑ j : ι, ρ p (j, k) * u j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ = 0 := Finset.sum_eq_zero fun k _ => by rw [hterm k, mul_zero]

omit [DecidableEq ι] [DecidableEq κ] [Fintype κ] in
/-- `Tr_A ρ` is `Tr_B` of `ρ` with its factors swapped. -/
theorem partialTraceRight_swap (ρ : Matrix (ι × κ) (ι × κ) ℂ) :
    partialTraceRight (ρ.submatrix Prod.swap Prod.swap) = partialTraceLeft ρ := by
  ext k₁ k₂
  simp [partialTraceRight, partialTraceLeft, Matrix.submatrix_apply]

omit [DecidableEq κ] in
/-- **The same on the other factor.** -/
theorem mulVec_eq_zero_of_partialTraceLeft_mulVec_eq_zero
    {ρ : Matrix (ι × κ) (ι × κ) ℂ} (hρ : ρ.PosSemidef) {v : κ → ℂ}
    (hv : partialTraceLeft ρ *ᵥ v = 0) (u : ι → ℂ) :
    ρ *ᵥ (fun p : ι × κ => u p.1 * v p.2) = 0 := by
  classical
  have hps : (ρ.submatrix Prod.swap Prod.swap).PosSemidef := hρ.submatrix Prod.swap
  have hv' : partialTraceRight (ρ.submatrix Prod.swap Prod.swap) *ᵥ v = 0 := by
    rw [partialTraceRight_swap]; exact hv
  have h := mulVec_eq_zero_of_partialTraceRight_mulVec_eq_zero hps hv' u
  funext q
  have hq := congrFun h (q.2, q.1)
  rw [Pi.zero_apply] at hq
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Prod.swap_prod_mk,
    Fintype.sum_prod_type] at hq ⊢
  rw [Pi.zero_apply]
  rw [Finset.sum_comm] at hq
  rw [← hq]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring


end Unification.Quantum

section Audit
open Unification.Quantum
#print axioms Unification.Quantum.mulVec_tensorBasisRight
#print axioms Unification.Quantum.dotProduct_partialTraceRight_eq_sum
#print axioms Unification.Quantum.mulVec_eq_zero_of_partialTraceRight_mulVec_eq_zero
#print axioms Unification.Quantum.partialTraceRight_swap
#print axioms Unification.Quantum.mulVec_eq_zero_of_partialTraceLeft_mulVec_eq_zero
end Audit
