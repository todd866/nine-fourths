import Unification.Quantum.MarginalSupport

/-!
# The joint state vanishes on the kernel of the product of its marginals

`MarginalSupport` gives Klein's kernel hypothesis on *product* vectors. This file
removes that restriction, which is what Klein's inequality actually needs:

`mulVec_eq_zero_of_kroneckerMarginals`: if `(ρ_A ⊗ ρ_B) w = 0` then `ρ w = 0`, for
any vector `w` and any positive semidefinite `ρ` with those marginals.

The step is the spanning argument. The Kronecker product of the two eigenvector
unitaries diagonalises `ρ_A ⊗ ρ_B`, with eigenvalues `a_j b_k`, so expanding `w` in
that basis the coefficient at `(j, k)` can be nonzero only where `a_j b_k = 0` --
that is, only where one factor's eigenvector is killed by its own marginal. There
`MarginalSupport` applies, because the basis vector is a product.
-/

namespace Unification.Quantum

open Unification.MeasurementAsErasure Matrix
open scoped Kronecker ComplexOrder MatrixOrder

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [DecidableEq ι] [DecidableEq κ] in
/-- A Kronecker product acts factorwise on a product vector. -/
theorem kronecker_mulVec_prod (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) (u : ι → ℂ) (v : κ → ℂ) :
    (A ⊗ₖ B) *ᵥ (fun p : ι × κ => u p.1 * v p.2)
      = fun p : ι × κ => (A *ᵥ u) p.1 * (B *ᵥ v) p.2 := by
  funext p
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- **The product eigenvectors.** `A ⊗ₖ B` sends the product of an eigenvector of
`A` and one of `B` to the product of the two eigenvalues times itself. -/
theorem kronecker_mulVec_eigenvectorBasis {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (j : ι) (k : κ) :
    (A ⊗ₖ B) *ᵥ (fun p : ι × κ => (⇑(hA.eigenvectorBasis j)) p.1 * (⇑(hB.eigenvectorBasis k)) p.2)
      = ((hA.eigenvalues j * hB.eigenvalues k : ℝ) : ℂ) •
          fun p : ι × κ => (⇑(hA.eigenvectorBasis j)) p.1 * (⇑(hB.eigenvectorBasis k)) p.2 := by
  rw [kronecker_mulVec_prod, hA.mulVec_eigenvectorBasis, hB.mulVec_eigenvectorBasis]
  funext p
  simp only [Pi.smul_apply, smul_eq_mul, RCLike.real_smul_eq_coe_mul, Complex.ofReal_mul,
    RCLike.ofReal_eq_complex_ofReal]
  ring

/-- For a Hermitian matrix, `⟪x, M y⟫ = ⟪M x, y⟫`. -/
private theorem dotProduct_hermitian_comm {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.IsHermitian) (x y : n → ℂ) :
    star x ⬝ᵥ (M *ᵥ y) = star (M *ᵥ x) ⬝ᵥ y := by
  rw [dotProduct_mulVec, star_mulVec, hM.eq]

/-- **The joint state is killed by every vector the product of its marginals
kills.** -/
theorem mulVec_eq_zero_of_kroneckerMarginals
    {ρ : Matrix (ι × κ) (ι × κ) ℂ} (hρ : ρ.PosSemidef) {w : ι × κ → ℂ}
    (hw : ((partialTraceRight ρ) ⊗ₖ (partialTraceLeft ρ)) *ᵥ w = 0) :
    ρ *ᵥ w = 0 := by
  classical
  have hAps : (partialTraceRight ρ).PosSemidef := partialTraceRight_posSemidef hρ
  have hBps : (partialTraceLeft ρ).PosSemidef := partialTraceLeft_posSemidef hρ
  have hA : (partialTraceRight ρ).IsHermitian := hAps.isHermitian
  have hB : (partialTraceLeft ρ).IsHermitian := hBps.isHermitian
  set U : Matrix ι ι ℂ := hA.eigenvectorUnitary.val with hUdef
  set V : Matrix κ κ ℂ := hB.eigenvectorUnitary.val with hVdef
  set W : Matrix (ι × κ) (ι × κ) ℂ := U ⊗ₖ V with hWdef
  have hWmem : W ∈ unitary (Matrix (ι × κ) (ι × κ) ℂ) :=
    unitary_kronecker hA.eigenvectorUnitary.2 hB.eigenvectorUnitary.2
  -- the columns of `W` are the product eigenvectors
  have hcol : ∀ r : ι × κ, (fun p : ι × κ => W p r)
      = fun p : ι × κ => (⇑(hA.eigenvectorBasis r.1)) p.1 * (⇑(hB.eigenvectorBasis r.2)) p.2 := by
    intro r; funext p
    rw [hWdef]
    rfl
  have heig : ∀ r : ι × κ,
      ((partialTraceRight ρ) ⊗ₖ (partialTraceLeft ρ)) *ᵥ (fun p : ι × κ => W p r)
        = ((hA.eigenvalues r.1 * hB.eigenvalues r.2 : ℝ) : ℂ) • (fun p : ι × κ => W p r) := by
    intro r
    rw [hcol r]
    exact kronecker_mulVec_eigenvectorBasis hA hB r.1 r.2
  -- the coefficient of `w` at a basis vector with nonzero eigenvalue vanishes
  set c : ι × κ → ℂ := fun r => star (fun p : ι × κ => W p r) ⬝ᵥ w with hcdef
  have hkill : ∀ r : ι × κ,
      ((hA.eigenvalues r.1 * hB.eigenvalues r.2 : ℝ) : ℂ) * c r = 0 := by
    intro r
    have h0 : star (fun p : ι × κ => W p r)
        ⬝ᵥ (((partialTraceRight ρ) ⊗ₖ (partialTraceLeft ρ)) *ᵥ w) = 0 := by
      rw [hw, dotProduct_zero]
    rw [dotProduct_hermitian_comm (isHermitian_kronecker hA hB), heig r] at h0
    rwa [star_smul, smul_dotProduct, smul_eq_mul, RCLike.star_def,
      Complex.conj_ofReal] at h0
  -- `ρ` kills every basis vector whose coefficient can be nonzero
  have hbasis : ∀ r : ι × κ, c r ≠ 0 → ρ *ᵥ (fun p : ι × κ => W p r) = 0 := by
    intro r hc
    have hab : (hA.eigenvalues r.1 : ℝ) * hB.eigenvalues r.2 = 0 := by
      have := hkill r
      rcases mul_eq_zero.mp this with h | h
      · exact_mod_cast h
      · exact absurd h hc
    rw [hcol r]
    rcases mul_eq_zero.mp hab with h | h
    · refine mulVec_eq_zero_of_partialTraceRight_mulVec_eq_zero hρ ?_ _
      rw [hA.mulVec_eigenvectorBasis, h]
      simp
    · refine mulVec_eq_zero_of_partialTraceLeft_mulVec_eq_zero hρ ?_ _
      rw [hB.mulVec_eigenvectorBasis, h]
      simp
  -- expand `w` in the basis and conclude
  have hwexp : ∀ p : ι × κ, w p = ∑ r : ι × κ, W p r * c r := by
    intro p
    have hid : W * star W = 1 := hWmem.2
    have : (W *ᵥ (star W *ᵥ w)) p = w p := by
      rw [Matrix.mulVec_mulVec, hid, Matrix.one_mulVec]
    rw [← this]
    simp only [Matrix.mulVec, dotProduct, hcdef, Pi.star_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply]
  funext q
  rw [Pi.zero_apply]
  have hterm : ∀ r : ι × κ, c r * (ρ *ᵥ (fun p : ι × κ => W p r)) q = 0 := by
    intro r
    by_cases hc : c r = 0
    · rw [hc, zero_mul]
    · rw [hbasis r hc, Pi.zero_apply, mul_zero]
  calc (ρ *ᵥ w) q = ∑ p : ι × κ, ρ q p * w p := rfl
    _ = ∑ p : ι × κ, ∑ r : ι × κ, ρ q p * (W p r * c r) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [hwexp p, Finset.mul_sum]
    _ = ∑ r : ι × κ, ∑ p : ι × κ, ρ q p * (W p r * c r) := Finset.sum_comm
    _ = ∑ r : ι × κ, c r * (ρ *ᵥ (fun p : ι × κ => W p r)) q := by
        refine Finset.sum_congr rfl fun r _ => ?_
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        ring
    _ = 0 := Finset.sum_eq_zero fun r _ => hterm r

end Unification.Quantum

section Audit
open Unification.Quantum
#print axioms Unification.Quantum.kronecker_mulVec_prod
#print axioms Unification.Quantum.kronecker_mulVec_eigenvectorBasis
#print axioms Unification.Quantum.mulVec_eq_zero_of_kroneckerMarginals
end Audit
