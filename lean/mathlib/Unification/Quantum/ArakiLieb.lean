import Unification.Quantum.KroneckerLog

/-!
# The Araki-Lieb triangle inequality

`S(ρ_B) ≤ S(ρ_A) + S(ρ_AB)` for every bipartite state. Subadditivity bounds the
joint entropy by the marginals; this bounds a *marginal* by the joint entropy and
the other marginal, and it is the direction the registration argument needs,
because a readout's dilation has more entropy in a part than in the whole.

The proof is the standard one and needs nothing new beyond what is already here.
Purify `ρ_AB` on `AB ⊗ C`. The pure state has a coefficient matrix `N` with
`N Nᴴ = ρ_AB`, and regrouping its indices as `B : (A × C)` -- which costs nothing,
since a pure state is a single matrix and regrouping is a relabelling of its
entries -- gives a coefficient matrix `arakiMat` for the *same* pure state read
across the cut `B : AC`. Then

* both marginals of a pure state carry the same entropy
  (`vonNeumannEntropy_reducedLeft_eq_reducedRight`), so `S(ρ_B) = S(ρ_AC)`;
* `ρ_AC` has marginals `ρ_A` and a state isospectral with `ρ_AB`;
* subadditivity on the cut `A : C` of `ρ_AC` gives
  `S(ρ_AC) ≤ S(ρ_A) + S(ρ_AB)`.

The subadditivity step is why this had to wait: `ρ_AC` is a marginal of a pure
state on a doubled space, so its own marginals are singular whenever `ρ_AB` is not
of full rank, and the faithful version of subadditivity says nothing about it.
`KroneckerLog` removed that hypothesis.
-/

namespace Unification.Quantum

open Unification.MeasurementAsErasure Matrix
open scoped Kronecker ComplexOrder MatrixOrder

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [DecidableEq ι] [DecidableEq κ] in
/-- The entropy depends only on the matrix. -/
theorem vonNeumannEntropy_congr {α : Type*} [Fintype α] [DecidableEq α]
    {ρ τ : DensityMatrix α} (h : ρ.mat = τ.mat) :
    vonNeumannEntropy ρ = vonNeumannEntropy τ :=
  congrArg vonNeumannEntropy (DensityMatrix.ext h)

/-! ### The same pure state, read across the other cut -/

/-- The purification of `ρ_AB`, regrouped as a coefficient matrix for the cut
`B : (A × C)`. Its entries are those of `purifyMat ρ_AB`, relabelled. -/
noncomputable def arakiMat (σ : DensityMatrix (ι × κ)) : Matrix κ (ι × (ι × κ)) ℂ :=
  Matrix.of fun b p => purifyMat σ (p.1, b) p.2

/-- Across the cut `B : AC`, the `B` marginal is still `Tr_A ρ_AB`. -/
theorem arakiMat_mul_conjTranspose (σ : DensityMatrix (ι × κ)) :
    arakiMat σ * (arakiMat σ)ᴴ = partialTraceLeft σ.mat := by
  ext b b'
  conv_rhs => rw [← purifyMat_mul_conjTranspose σ]
  simp only [arakiMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    partialTraceLeft, Fintype.sum_prod_type]

/-- The regrouped coefficient matrix is still a pure state. -/
theorem arakiMat_isPureState (σ : DensityMatrix (ι × κ)) :
    EntanglementSharedStructure.IsPureState (arakiMat σ) := by
  unfold EntanglementSharedStructure.IsPureState
  rw [arakiMat_mul_conjTranspose, partialTraceLeft_trace]
  exact σ.trace_eq_one

/-- The state on `A × C` complementary to `B` in the purification of `ρ_AB`. -/
noncomputable def arakiPartner (σ : DensityMatrix (ι × κ)) : DensityMatrix (ι × (ι × κ)) :=
  EntanglementSharedStructure.reducedRight (arakiMat σ) (arakiMat_isPureState σ)

/-- Its `A` marginal is `ρ_A`: both are `Tr_{BC}` of the same pure state. -/
theorem marginalLeft_arakiPartner (σ : DensityMatrix (ι × κ)) :
    (marginalLeft (arakiPartner σ)).mat = (marginalLeft σ).mat := by
  ext i i'
  show partialTraceRight ((arakiMat σ)ᵀ * ((arakiMat σ)ᵀ)ᴴ) i i' = partialTraceRight σ.mat i i'
  conv_rhs => rw [← purifyMat_mul_conjTranspose σ]
  simp only [arakiMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply,
    Matrix.of_apply, partialTraceRight, Fintype.sum_prod_type]
  conv_lhs => enter [2, y]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

/-- Its `C` marginal is the complementary marginal of the purification of `ρ_AB`,
hence isospectral with `ρ_AB` itself. -/
theorem marginalRight_arakiPartner (σ : DensityMatrix (ι × κ)) :
    (marginalRight (arakiPartner σ)).mat
      = (purifyMat σ)ᵀ * ((purifyMat σ)ᵀ)ᴴ := by
  ext c c'
  show partialTraceLeft ((arakiMat σ)ᵀ * ((arakiMat σ)ᵀ)ᴴ) c c'
    = ((purifyMat σ)ᵀ * ((purifyMat σ)ᵀ)ᴴ) c c'
  simp only [arakiMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply,
    Matrix.of_apply, partialTraceLeft, Fintype.sum_prod_type]

/-! ### The three entropies -/

/-- `S(ρ_AC) = S(ρ_B)`. -/
theorem vonNeumannEntropy_arakiPartner (σ : DensityMatrix (ι × κ)) :
    vonNeumannEntropy (arakiPartner σ) = vonNeumannEntropy (marginalRight σ) := by
  rw [arakiPartner, ← vonNeumannEntropy_reducedLeft_eq_reducedRight (arakiMat σ)
    (arakiMat_isPureState σ)]
  refine vonNeumannEntropy_congr ?_
  rw [EntanglementSharedStructure.reducedLeft_mat, arakiMat_mul_conjTranspose]
  rfl

/-- `S(ρ_C) = S(ρ_AB)`: the purification's complementary marginal carries the
entropy of the state purified. -/
theorem vonNeumannEntropy_marginalRight_arakiPartner (σ : DensityMatrix (ι × κ)) :
    vonNeumannEntropy (marginalRight (arakiPartner σ)) = vonNeumannEntropy σ := by
  have hN := purifyMat_isPureState σ
  have h1 : vonNeumannEntropy (marginalRight (arakiPartner σ))
      = vonNeumannEntropy (EntanglementSharedStructure.reducedRight (purifyMat σ) hN) :=
    vonNeumannEntropy_congr (by
      rw [marginalRight_arakiPartner, EntanglementSharedStructure.reducedRight_mat])
  have h2 : vonNeumannEntropy (EntanglementSharedStructure.reducedLeft (purifyMat σ) hN)
      = vonNeumannEntropy σ :=
    vonNeumannEntropy_congr (by
      rw [EntanglementSharedStructure.reducedLeft_mat, purifyMat_mul_conjTranspose])
  rw [h1, ← vonNeumannEntropy_reducedLeft_eq_reducedRight (purifyMat σ) hN, h2]

/-! ### The inequality -/

/-- **Araki-Lieb.** `S(ρ_B) ≤ S(ρ_A) + S(ρ_AB)` for every bipartite state, with no
faithfulness or rank hypothesis. -/
theorem vonNeumannEntropy_marginalRight_le_add (σ : DensityMatrix (ι × κ)) :
    vonNeumannEntropy (marginalRight σ)
      ≤ vonNeumannEntropy (marginalLeft σ) + vonNeumannEntropy σ := by
  have hsub := vonNeumannEntropy_le_add_marginals' (arakiPartner σ)
  rw [vonNeumannEntropy_arakiPartner, vonNeumannEntropy_marginalRight_arakiPartner,
    vonNeumannEntropy_congr (marginalLeft_arakiPartner σ)] at hsub
  exact hsub

/-! ### The other direction, and the triangle inequality

The same construction with the two factors exchanged. Nothing is reused by
symmetry: swapping the factors of a joint state is a reindexing, and proving that
reindexing leaves the entropy alone costs as much as repeating the four
computations, which is what is done here. -/

/-- The purification of `ρ_AB`, regrouped for the cut `A : (B × C)`. -/
noncomputable def arakiMatSwap (σ : DensityMatrix (ι × κ)) : Matrix ι (κ × (ι × κ)) ℂ :=
  Matrix.of fun a p => purifyMat σ (a, p.1) p.2

/-- Across the cut `A : BC`, the `A` marginal is still `Tr_B ρ_AB`. -/
theorem arakiMatSwap_mul_conjTranspose (σ : DensityMatrix (ι × κ)) :
    arakiMatSwap σ * (arakiMatSwap σ)ᴴ = partialTraceRight σ.mat := by
  ext a a'
  conv_rhs => rw [← purifyMat_mul_conjTranspose σ]
  simp only [arakiMatSwap, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    partialTraceRight, Fintype.sum_prod_type]

theorem arakiMatSwap_isPureState (σ : DensityMatrix (ι × κ)) :
    EntanglementSharedStructure.IsPureState (arakiMatSwap σ) := by
  unfold EntanglementSharedStructure.IsPureState
  rw [arakiMatSwap_mul_conjTranspose, partialTraceRight_trace]
  exact σ.trace_eq_one

/-- The state on `B × C` complementary to `A`. -/
noncomputable def arakiPartnerSwap (σ : DensityMatrix (ι × κ)) :
    DensityMatrix (κ × (ι × κ)) :=
  EntanglementSharedStructure.reducedRight (arakiMatSwap σ) (arakiMatSwap_isPureState σ)

theorem marginalLeft_arakiPartnerSwap (σ : DensityMatrix (ι × κ)) :
    (marginalLeft (arakiPartnerSwap σ)).mat = (marginalRight σ).mat := by
  ext b b'
  show partialTraceRight ((arakiMatSwap σ)ᵀ * ((arakiMatSwap σ)ᵀ)ᴴ) b b'
    = partialTraceLeft σ.mat b b'
  conv_rhs => rw [← purifyMat_mul_conjTranspose σ]
  simp only [arakiMatSwap, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply,
    Matrix.of_apply, partialTraceLeft, partialTraceRight, Fintype.sum_prod_type]
  conv_lhs => enter [2, y]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

theorem marginalRight_arakiPartnerSwap (σ : DensityMatrix (ι × κ)) :
    (marginalRight (arakiPartnerSwap σ)).mat = (purifyMat σ)ᵀ * ((purifyMat σ)ᵀ)ᴴ := by
  ext c c'
  show partialTraceLeft ((arakiMatSwap σ)ᵀ * ((arakiMatSwap σ)ᵀ)ᴴ) c c'
    = ((purifyMat σ)ᵀ * ((purifyMat σ)ᵀ)ᴴ) c c'
  simp only [arakiMatSwap, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply,
    Matrix.of_apply, partialTraceLeft, Fintype.sum_prod_type]
  rw [Finset.sum_comm]

theorem vonNeumannEntropy_arakiPartnerSwap (σ : DensityMatrix (ι × κ)) :
    vonNeumannEntropy (arakiPartnerSwap σ) = vonNeumannEntropy (marginalLeft σ) := by
  rw [arakiPartnerSwap, ← vonNeumannEntropy_reducedLeft_eq_reducedRight (arakiMatSwap σ)
    (arakiMatSwap_isPureState σ)]
  refine vonNeumannEntropy_congr ?_
  rw [EntanglementSharedStructure.reducedLeft_mat, arakiMatSwap_mul_conjTranspose]
  rfl

theorem vonNeumannEntropy_marginalRight_arakiPartnerSwap (σ : DensityMatrix (ι × κ)) :
    vonNeumannEntropy (marginalRight (arakiPartnerSwap σ)) = vonNeumannEntropy σ := by
  have hN := purifyMat_isPureState σ
  have h1 : vonNeumannEntropy (marginalRight (arakiPartnerSwap σ))
      = vonNeumannEntropy (EntanglementSharedStructure.reducedRight (purifyMat σ) hN) :=
    vonNeumannEntropy_congr (by
      rw [marginalRight_arakiPartnerSwap, EntanglementSharedStructure.reducedRight_mat])
  have h2 : vonNeumannEntropy (EntanglementSharedStructure.reducedLeft (purifyMat σ) hN)
      = vonNeumannEntropy σ :=
    vonNeumannEntropy_congr (by
      rw [EntanglementSharedStructure.reducedLeft_mat, purifyMat_mul_conjTranspose])
  rw [h1, ← vonNeumannEntropy_reducedLeft_eq_reducedRight (purifyMat σ) hN, h2]

/-- **Araki-Lieb, the other way round.** `S(ρ_A) ≤ S(ρ_B) + S(ρ_AB)`. -/
theorem vonNeumannEntropy_marginalLeft_le_add (σ : DensityMatrix (ι × κ)) :
    vonNeumannEntropy (marginalLeft σ)
      ≤ vonNeumannEntropy (marginalRight σ) + vonNeumannEntropy σ := by
  have hsub := vonNeumannEntropy_le_add_marginals' (arakiPartnerSwap σ)
  rw [vonNeumannEntropy_arakiPartnerSwap, vonNeumannEntropy_marginalRight_arakiPartnerSwap,
    vonNeumannEntropy_congr (marginalLeft_arakiPartnerSwap σ)] at hsub
  exact hsub

/-- **The triangle inequality.** `|S(ρ_A) - S(ρ_B)| ≤ S(ρ_AB)`. -/
theorem abs_sub_vonNeumannEntropy_marginals_le (σ : DensityMatrix (ι × κ)) :
    |vonNeumannEntropy (marginalLeft σ) - vonNeumannEntropy (marginalRight σ)|
      ≤ vonNeumannEntropy σ := by
  have h1 := vonNeumannEntropy_marginalLeft_le_add σ
  have h2 := vonNeumannEntropy_marginalRight_le_add σ
  rw [abs_sub_le_iff]
  exact ⟨by linarith, by linarith⟩

end Unification.Quantum

section Audit
open Unification.Quantum
#print axioms Unification.Quantum.vonNeumannEntropy_congr
#print axioms Unification.Quantum.arakiMat_mul_conjTranspose
#print axioms Unification.Quantum.arakiMat_isPureState
#print axioms Unification.Quantum.marginalLeft_arakiPartner
#print axioms Unification.Quantum.marginalRight_arakiPartner
#print axioms Unification.Quantum.vonNeumannEntropy_arakiPartner
#print axioms Unification.Quantum.vonNeumannEntropy_marginalRight_arakiPartner
#print axioms Unification.Quantum.vonNeumannEntropy_marginalRight_le_add
#print axioms Unification.Quantum.arakiMatSwap_mul_conjTranspose
#print axioms Unification.Quantum.marginalLeft_arakiPartnerSwap
#print axioms Unification.Quantum.marginalRight_arakiPartnerSwap
#print axioms Unification.Quantum.vonNeumannEntropy_marginalLeft_le_add
#print axioms Unification.Quantum.abs_sub_vonNeumannEntropy_marginals_le
end Audit
