import Unification.Quantum.Purification

/-!
# `N Nᴴ` and `Nᴴ N` carry the same entropy

The last gap on the way to the Araki-Lieb triangle inequality, and so to step 5 of
the BioSystems draft's Appendix D for a coarse readout.

For rectangular `N`, the two products `N Nᴴ` and `Nᴴ N` live on different spaces
and have different numbers of eigenvalues, but their *nonzero* spectra agree. The
proof needs no singular value decomposition. Mathlib's `charpoly_mul_comm'` gives

`X^|κ| * (N Nᴴ).charpoly = X^|ι| * (Nᴴ N).charpoly`,

so the two root multisets agree once padded with zeros, and `Real.negMulLog`
vanishes at `0`, so the padding contributes nothing to the entropy sum. That is the
whole argument.

The consequence is `vonNeumannEntropy_reducedLeft_eq_reducedRight`: the two
marginals of a pure state carry equal entropy, for *any* bipartition -- the Schmidt
statement that `Purification` deliberately avoided needing, now available in the
generality Araki-Lieb requires.
-/

namespace Unification.Quantum

open Unification.MeasurementAsErasure Matrix
open scoped Kronecker ComplexOrder MatrixOrder

/-- The entropy sum of a Hermitian matrix read off its characteristic
polynomial's roots. -/
theorem sum_negMulLog_eigenvalues_eq_roots {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A.IsHermitian) :
    (A.charpoly.roots.map fun z => Real.negMulLog z.re).sum
      = ∑ i : α, Real.negMulLog (hA.eigenvalues i) := by
  rw [hA.roots_charpoly_eq_eigenvalues, Multiset.map_map]
  simp only [Function.comp_def, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_re]
  rw [Finset.sum_eq_multiset_sum]

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- **The nonzero spectra agree, as far as the entropy can see.** For rectangular
`N`, `N Nᴴ` and `Nᴴ N` give the same `∑ negMulLog` over their eigenvalues. -/
theorem sum_negMulLog_eigenvalues_comm (N : Matrix ι κ ℂ) :
    ∑ i : ι, Real.negMulLog ((Matrix.isHermitian_mul_conjTranspose_self N).eigenvalues i)
      = ∑ k : κ, Real.negMulLog ((Matrix.isHermitian_conjTranspose_mul_self N).eigenvalues k) := by
  classical
  have hchar := Matrix.charpoly_mul_comm' N Nᴴ
  have hm1 : (N * Nᴴ).charpoly.Monic := Matrix.charpoly_monic _
  have hm2 : (Nᴴ * N).charpoly.Monic := Matrix.charpoly_monic _
  have hXne : ((Polynomial.X : Polynomial ℂ)) ≠ 0 := Polynomial.X_ne_zero
  have hne1 : ((Polynomial.X : Polynomial ℂ) ^ Fintype.card κ) ≠ 0 := pow_ne_zero _ hXne
  have hne2 : ((Polynomial.X : Polynomial ℂ) ^ Fintype.card ι) ≠ 0 := pow_ne_zero _ hXne
  have hroots := congrArg Polynomial.roots hchar
  rw [Polynomial.roots_mul (mul_ne_zero hne1 hm1.ne_zero),
    Polynomial.roots_mul (mul_ne_zero hne2 hm2.ne_zero),
    Polynomial.roots_pow, Polynomial.roots_pow, Polynomial.roots_X] at hroots
  have hsum := congrArg (fun s : Multiset ℂ => (s.map fun z => Real.negMulLog z.re).sum) hroots
  simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_nsmul, Multiset.sum_nsmul,
    Multiset.map_singleton, Multiset.sum_singleton, Complex.zero_re, Real.negMulLog_zero,
    smul_zero, zero_add] at hsum
  rw [sum_negMulLog_eigenvalues_eq_roots (Matrix.isHermitian_mul_conjTranspose_self N),
    sum_negMulLog_eigenvalues_eq_roots (Matrix.isHermitian_conjTranspose_mul_self N)] at hsum
  exact hsum

/-- The transpose of a Hermitian matrix has the same entropy sum. -/
theorem sum_negMulLog_eigenvalues_transpose {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (hAT : (Aᵀ).IsHermitian) :
    ∑ i : ι, Real.negMulLog (hAT.eigenvalues i)
      = ∑ i : ι, Real.negMulLog (hA.eigenvalues i) := by
  rw [← sum_negMulLog_eigenvalues_eq_roots hAT, ← sum_negMulLog_eigenvalues_eq_roots hA,
    Matrix.charpoly_transpose]

/-- `(Mᵀ)ᴴ Mᵀ = (M Mᴴ)ᵀ`. -/
theorem conjTranspose_transpose_mul_transpose {A B : Type*} [Fintype A] [Fintype B]
    (M : Matrix A B ℂ) : (Mᵀ)ᴴ * Mᵀ = (M * Mᴴ)ᵀ := by
  ext b₁ b₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

/-- **Both marginals of a pure state carry the same entropy**, for any
bipartition. This is the Schmidt statement, and it is what Araki-Lieb needs for the
cut that `Purification` could not settle by construction. -/
theorem vonNeumannEntropy_reducedLeft_eq_reducedRight {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (M : Matrix A B ℂ)
    (hM : EntanglementSharedStructure.IsPureState M) :
    vonNeumannEntropy (EntanglementSharedStructure.reducedLeft M hM)
      = vonNeumannEntropy (EntanglementSharedStructure.reducedRight M hM) := by
  classical
  have hherm : (M * Mᴴ).IsHermitian := Matrix.isHermitian_mul_conjTranspose_self M
  have hRherm : ((Mᵀ) * (Mᵀ)ᴴ).IsHermitian := Matrix.isHermitian_mul_conjTranspose_self (Mᵀ)
  have hL : vonNeumannEntropy (EntanglementSharedStructure.reducedLeft M hM)
      = ∑ a : A, Real.negMulLog (hherm.eigenvalues a) := rfl
  have hR : vonNeumannEntropy (EntanglementSharedStructure.reducedRight M hM)
      = ∑ b : B, Real.negMulLog (hRherm.eigenvalues b) := rfl
  have hback : ∑ a : A,
        Real.negMulLog ((Matrix.isHermitian_conjTranspose_mul_self (Mᵀ)).eigenvalues a)
      = ∑ a : A, Real.negMulLog (hherm.eigenvalues a) := by
    rw [← sum_negMulLog_eigenvalues_eq_roots (Matrix.isHermitian_conjTranspose_mul_self (Mᵀ)),
      ← sum_negMulLog_eigenvalues_eq_roots hherm, conjTranspose_transpose_mul_transpose M,
      Matrix.charpoly_transpose]
  rw [hL, hR, ← hback, ← sum_negMulLog_eigenvalues_comm (Mᵀ)]

end Unification.Quantum

section Audit
open Unification.Quantum
#print axioms Unification.Quantum.sum_negMulLog_eigenvalues_eq_roots
#print axioms Unification.Quantum.sum_negMulLog_eigenvalues_comm
#print axioms Unification.Quantum.sum_negMulLog_eigenvalues_transpose
#print axioms Unification.Quantum.conjTranspose_transpose_mul_transpose
#print axioms Unification.Quantum.vonNeumannEntropy_reducedLeft_eq_reducedRight
end Audit
