import Unification.Quantum.ArakiLieb
import Unification.CellBio.RegisterCycle

/-!
# Step 5 for a coarse readout

A registrar that reads which *block* a state is in, not which basis vector, pays at
least `k_B T` times the entropy it produces. In the draft's numbering this is step 5 of
Appendix D, and until now it was proved here only for a readout in a basis
(`RegisterCycle.production_le_outcomeEntropy`) and for a state already diagonal
(`heat_ge_production_of_diagonal`). The general statement is

`S(P(ρ)) - S(ρ) ≤ H(p)`,

where `P` is the pinch along the blocks and `p` the distribution of block labels,
and the registration cycle's own bound `kT H(p) ≤ Q` then pays for the production.

The route is the standard dilation of a readout, now that the quantum pieces are in
place. The block projectors stack into an isometry `V : H → K ⊗ H`,
`V = ∑_b |b⟩ ⊗ Π_b` -- the label factor first, as the index type `β × ι` has it --
and `V ρ Vᴴ` is a joint state whose

* marginal on `H` is the pinch `P(ρ)` -- by construction, since tracing out the
  label adds up `Π_b ρ Π_b`;
* marginal on `K` is the label distribution `p`, diagonal because the projectors
  are orthogonal;
* own entropy is `S(ρ)`, because conjugating by an isometry changes no eigenvalue
  that the entropy can see (`vonNeumannEntropy_conjIsometry`).

Araki-Lieb applied to that joint state is exactly `S(P(ρ)) ≤ H(p) + S(ρ)`. The
dilation is never faithful -- an isometry into a larger space never is -- which is
why this had to wait for `KroneckerLog` and `ArakiLieb`.
-/

namespace Unification.CellBio

open Unification.MeasurementAsErasure Unification.Landauer Unification.Quantum Matrix
open scoped ComplexOrder MatrixOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Conjugating a state by an isometry -/

section Isometry

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [Fintype α] [DecidableEq α] in
/-- `V ρ Vᴴ` is positive semidefinite, for any `V` at all. -/
theorem posSemidef_conj (ρ : DensityMatrix ι) (V : Matrix α ι ℂ) :
    (V * ρ.mat * Vᴴ).PosSemidef := by
  rw [← purifyMat_mul_conjTranspose ρ,
    show V * (purifyMat ρ * (purifyMat ρ)ᴴ) * Vᴴ = (V * purifyMat ρ) * (V * purifyMat ρ)ᴴ by
      rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]]
  exact Matrix.posSemidef_self_mul_conjTranspose _

omit [DecidableEq α] in
/-- An isometry preserves the trace of a conjugated state. -/
theorem trace_conj_isometry (ρ : DensityMatrix ι) {V : Matrix α ι ℂ} (hV : Vᴴ * V = 1) :
    (V * ρ.mat * Vᴴ).trace = 1 := by
  rw [Matrix.trace_mul_comm (V * ρ.mat) Vᴴ, ← Matrix.mul_assoc, hV, Matrix.one_mul]
  exact ρ.trace_eq_one

/-- The state `V ρ Vᴴ` on the larger space. -/
noncomputable def conjIsometry (ρ : DensityMatrix ι) {V : Matrix α ι ℂ} (hV : Vᴴ * V = 1) :
    DensityMatrix α where
  mat := V * ρ.mat * Vᴴ
  posSemidef := posSemidef_conj ρ V
  trace_eq_one := trace_conj_isometry ρ hV

/-- The entropy sum depends only on the matrix, not on the proof that it is
Hermitian: both sides are read off the characteristic polynomial. -/
theorem sum_negMulLog_eigenvalues_congr {A B : Matrix α α ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (h : A = B) :
    ∑ i : α, Real.negMulLog (hA.eigenvalues i)
      = ∑ i : α, Real.negMulLog (hB.eigenvalues i) := by
  rw [← sum_negMulLog_eigenvalues_eq_roots hA, ← sum_negMulLog_eigenvalues_eq_roots hB, h]

/-- **An isometry does not change the entropy.** `S(V ρ Vᴴ) = S(ρ)`: writing
`ρ = R Rᴴ`, the dilated state is `(V R)(V R)ᴴ`, and `(V R)ᴴ (V R) = Rᴴ R`, so the
two states have the same nonzero spectrum by `sum_negMulLog_eigenvalues_comm`. -/
theorem vonNeumannEntropy_conjIsometry (ρ : DensityMatrix ι) {V : Matrix α ι ℂ}
    (hV : Vᴴ * V = 1) :
    vonNeumannEntropy (conjIsometry ρ hV) = vonNeumannEntropy ρ := by
  set R := purifyMat ρ with hRdef
  set N := V * R with hNdef
  have hNN : N * Nᴴ = V * ρ.mat * Vᴴ := by
    rw [hNdef, Matrix.conjTranspose_mul, ← purifyMat_mul_conjTranspose ρ]
    simp only [Matrix.mul_assoc]
    rw [hRdef]
  have hNpure : EntanglementSharedStructure.IsPureState N := by
    unfold EntanglementSharedStructure.IsPureState
    rw [hNN]
    exact trace_conj_isometry ρ hV
  have hRpure : EntanglementSharedStructure.IsPureState R := purifyMat_isPureState ρ
  have hNRN : Nᴴ * N = Rᴴ * R := by
    rw [hNdef, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ V R, hV,
      Matrix.one_mul]
  have h1 : vonNeumannEntropy (conjIsometry ρ hV)
      = vonNeumannEntropy (EntanglementSharedStructure.reducedLeft N hNpure) :=
    vonNeumannEntropy_congr (by
      rw [EntanglementSharedStructure.reducedLeft_mat, hNN]
      rfl)
  have h2 : vonNeumannEntropy (EntanglementSharedStructure.reducedLeft R hRpure)
      = vonNeumannEntropy ρ :=
    vonNeumannEntropy_congr (by
      rw [EntanglementSharedStructure.reducedLeft_mat, purifyMat_mul_conjTranspose])
  have hL : vonNeumannEntropy (EntanglementSharedStructure.reducedLeft N hNpure)
      = ∑ a : α, Real.negMulLog ((Matrix.isHermitian_mul_conjTranspose_self N).eigenvalues a) :=
    rfl
  have hR' : vonNeumannEntropy (EntanglementSharedStructure.reducedLeft R hRpure)
      = ∑ i : ι, Real.negMulLog ((Matrix.isHermitian_mul_conjTranspose_self R).eigenvalues i) :=
    rfl
  rw [h1, hL, sum_negMulLog_eigenvalues_comm N,
    sum_negMulLog_eigenvalues_congr (Matrix.isHermitian_conjTranspose_mul_self N)
      (Matrix.isHermitian_conjTranspose_mul_self R) hNRN,
    ← sum_negMulLog_eigenvalues_comm R, ← hR', h2]

end Isometry

/-! ### The dilation of a block readout -/

variable {β : Type*} [Fintype β] [DecidableEq β]

/-- The block projectors stacked into one isometry `V : H → K ⊗ H`, with
`V ((b, i), k) = (Π_b) i k`. -/
def readoutIsometry (blk : ι → β) : Matrix (β × ι) ι ℂ :=
  Matrix.of fun p k => blockProj blk p.1 p.2 k

/-- It is an isometry: `Vᴴ V = ∑_b Π_b = 1`. -/
theorem readoutIsometry_conjTranspose_mul_self (blk : ι → β) :
    (readoutIsometry blk)ᴴ * readoutIsometry blk = 1 := by
  have h : (readoutIsometry blk)ᴴ * readoutIsometry blk
      = ∑ b : β, (blockProj blk b)ᴴ * blockProj blk b := by
    ext k l
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, readoutIsometry, Matrix.of_apply,
      Fintype.sum_prod_type, Matrix.sum_apply]
  rw [h]
  simp only [blockProj_conjTranspose, blockProj_mul_same]
  exact sum_blockProj blk

/-- The dilation of the readout: the joint state of system and label. -/
noncomputable def dilateReadout (blk : ι → β) (ρ : DensityMatrix ι) : DensityMatrix (β × ι) :=
  conjIsometry ρ (readoutIsometry_conjTranspose_mul_self blk)

/-- Tracing out the label gives the pinch: this is what the pinch *is*. -/
theorem marginalRight_dilateReadout (blk : ι → β) (ρ : DensityMatrix ι) :
    (marginalRight (dilateReadout blk ρ)).mat = (pinchDensity blk ρ).mat := by
  have h : (marginalRight (dilateReadout blk ρ)).mat
      = ∑ b : β, blockProj blk b * ρ.mat * (blockProj blk b)ᴴ := by
    ext i j
    simp only [marginalRight, Unification.Quantum.partialTraceLeft, Matrix.of_apply,
      dilateReadout, conjIsometry,
      readoutIsometry, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sum_apply]
  rw [h]
  simp only [blockProj_conjTranspose]
  rw [pinchDensity_mat]
  rfl

/-- Tracing out the system gives the label distribution, diagonal because the
projectors are orthogonal. -/
theorem marginalLeft_dilateReadout (blk : ι → β) (ρ : DensityMatrix ι) :
    (marginalLeft (dilateReadout blk ρ)).mat
      = Matrix.diagonal (fun b => (((labelDist blk ρ).prob b : ℝ) : ℂ)) := by
  classical
  have h : ∀ b b' : β, (marginalLeft (dilateReadout blk ρ)).mat b b'
      = (blockProj blk b * ρ.mat * (blockProj blk b')ᴴ).trace := by
    intro b b'
    simp only [marginalLeft, Unification.Quantum.partialTraceRight, Matrix.of_apply,
      dilateReadout, conjIsometry,
      readoutIsometry, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.trace, Matrix.diag]
  ext b b'
  rw [h b b', blockProj_conjTranspose, Matrix.trace_mul_comm (blockProj blk b * ρ.mat),
    ← Matrix.mul_assoc, blockProj_mul]
  have hdiag : (blockProj blk b * ρ.mat).trace = (((labelDist blk ρ).prob b : ℝ) : ℂ) := by
    show _ = ((∑ i ∈ Finset.univ.filter (fun i => blk i = b), (ρ.mat i i).re : ℝ) : ℂ)
    rw [Complex.ofReal_sum, Finset.sum_filter]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, blockProj_apply, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hb
    · exact (ρ.diag_eq_ofReal i).symm
    · rfl
  split_ifs with hbb
  · subst hbb
    rw [Matrix.diagonal_apply_eq]
    exact hdiag
  · rw [Matrix.zero_mul, Matrix.trace_zero,
      Matrix.diagonal_apply_ne _ (fun hx => hbb hx.symm)]

/-- `S(V ρ Vᴴ) = S(ρ)` for this dilation. -/
theorem vonNeumannEntropy_dilateReadout (blk : ι → β) (ρ : DensityMatrix ι) :
    vonNeumannEntropy (dilateReadout blk ρ) = vonNeumannEntropy ρ :=
  vonNeumannEntropy_conjIsometry ρ (readoutIsometry_conjTranspose_mul_self blk)

/-- The label marginal's entropy is the Shannon entropy of the label. -/
theorem vonNeumannEntropy_marginalLeft_dilateReadout (blk : ι → β) (ρ : DensityMatrix ι) :
    vonNeumannEntropy (marginalLeft (dilateReadout blk ρ)) = shannonEntropy (labelDist blk ρ) :=
  EntanglementSharedStructure.vonNeumannEntropy_diagonal _ _ (marginalLeft_dilateReadout blk ρ)

/-! ### Step 5 -/

/-- **Step 5 for a coarse readout.** `S(P(ρ)) ≤ H(p) + S(ρ)`: pinching along the
blocks produces no more entropy than the label distribution carries, for *every*
state, with no diagonality and no faithfulness assumption. -/
theorem vonNeumannEntropy_pinch_le_add (blk : ι → β) (ρ : DensityMatrix ι) :
    vonNeumannEntropy (pinchDensity blk ρ)
      ≤ shannonEntropy (labelDist blk ρ) + vonNeumannEntropy ρ := by
  have h := vonNeumannEntropy_marginalRight_le_add (dilateReadout blk ρ)
  rw [vonNeumannEntropy_congr (marginalRight_dilateReadout blk ρ),
    vonNeumannEntropy_marginalLeft_dilateReadout, vonNeumannEntropy_dilateReadout] at h
  exact h

/-- The same statement as a bound on the entropy produced by the readout. -/
theorem production_le_labelEntropy (blk : ι → β) (ρ : DensityMatrix ι) :
    vonNeumannEntropy (pinchDensity blk ρ) - vonNeumannEntropy ρ
      ≤ shannonEntropy (labelDist blk ρ) := by
  have h := vonNeumannEntropy_pinch_le_add blk ρ
  linarith

/-- **The heat pays for the entropy produced, for a coarse readout of any state.**
This is the inequality `heat_ge_production_of_diagonal` could only reach for a
state already diagonal in the readout basis. -/
theorem heat_ge_production_of_blocks {bath : ThermalBath} (blk : ι → β) (ρ : DensityMatrix ι)
    (cycle : RegistrationCycle bath (labelDist blk ρ)) :
    bath.kT * (vonNeumannEntropy (pinchDensity blk ρ) - vonNeumannEntropy ρ)
      ≤ cycle.totalHeat :=
  le_trans (mul_le_mul_of_nonneg_left (production_le_labelEntropy blk ρ) bath.kT_pos.le)
    cycle.totalHeat_ge

end Unification.CellBio

section Audit
open Unification.CellBio
#print axioms Unification.CellBio.vonNeumannEntropy_conjIsometry
#print axioms Unification.CellBio.readoutIsometry_conjTranspose_mul_self
#print axioms Unification.CellBio.marginalRight_dilateReadout
#print axioms Unification.CellBio.marginalLeft_dilateReadout
#print axioms Unification.CellBio.vonNeumannEntropy_dilateReadout
#print axioms Unification.CellBio.vonNeumannEntropy_pinch_le_add
#print axioms Unification.CellBio.production_le_labelEntropy
#print axioms Unification.CellBio.heat_ge_production_of_blocks
end Audit
