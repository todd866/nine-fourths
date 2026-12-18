import Unification.Quantum.SpectralCalculus

/-!
# Subadditivity of the von Neumann entropy

`S(ρ_AB) ≤ S(ρ_A) + S(ρ_B)`, for a joint state whose marginals are faithful.

The content is an identity, not an inequality: the gap is exactly the relative
entropy between the joint state and the product of its marginals,

`S(ρ_A) + S(ρ_B) - S(ρ_AB) = D(ρ_AB ‖ ρ_A ⊗ ρ_B)`,

and Klein's inequality -- already proved here as
`MeasurementAsErasure.quantumRelEnt_nonneg_and_eq_zero_iff` -- does the rest, with
equality exactly when the state is a product. Getting the identity needs two
things: `matrixLog_kronecker`, so that `log(ρ_A ⊗ ρ_B)` splits, and the trace
pairings `Tr(ρ_AB (X ⊗ 1)) = Tr(ρ_A X)` and `Tr(ρ_AB (1 ⊗ Y)) = Tr(ρ_B Y)`, which
say that an operator on one factor alone sees only that factor's marginal. Both
pairings are proved here from the definition of the partial trace.

Faithfulness of the marginals is needed, and only there: `log` of a singular state
is not defined, and Klein's inequality carries its own support hypothesis. A
non-faithful marginal is handled in the usual way by restricting to its support,
which is not done here.
-/

namespace Unification.Quantum

open Unification.MeasurementAsErasure Matrix
open scoped Kronecker ComplexOrder MatrixOrder

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-! ### An operator on one factor sees only that factor's marginal -/

omit [DecidableEq ι] in
/-- `Tr(ρ (X ⊗ 1)) = Tr((Tr_B ρ) X)`. -/
theorem trace_mul_kronecker_one (ρ : Matrix (ι × κ) (ι × κ) ℂ) (X : Matrix ι ι ℂ) :
    (ρ * (X ⊗ₖ (1 : Matrix κ κ ℂ))).trace = (partialTraceRight ρ * X).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, partialTraceRight, Matrix.of_apply,
    Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

omit [DecidableEq κ] in
/-- `Tr(ρ (1 ⊗ Y)) = Tr((Tr_A ρ) Y)`. -/
theorem trace_mul_one_kronecker (ρ : Matrix (ι × κ) (ι × κ) ℂ) (Y : Matrix κ κ ℂ) :
    (ρ * ((1 : Matrix ι ι ℂ) ⊗ₖ Y)).trace = (partialTraceLeft ρ * Y).trace := by
  have hL : (ρ * ((1 : Matrix ι ι ℂ) ⊗ₖ Y)).trace
      = ∑ i : ι, ∑ j : κ, ∑ l : κ, ρ (i, j) (i, l) * Y l j := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type,
      Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    simp
  have hR : (partialTraceLeft ρ * Y).trace
      = ∑ j : κ, ∑ l : κ, ∑ i : ι, ρ (i, j) (i, l) * Y l j := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, partialTraceLeft, Matrix.of_apply,
      Finset.sum_mul]
  rw [hL, hR, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]

/-! ### Marginals and products as density matrices -/

/-- The left marginal `Tr_B ρ` of a joint state. -/
def marginalLeft (ρ : DensityMatrix (ι × κ)) : DensityMatrix ι where
  mat := partialTraceRight ρ.mat
  posSemidef := partialTraceRight_posSemidef ρ.posSemidef
  trace_eq_one := by rw [partialTraceRight_trace]; exact ρ.trace_eq_one

/-- The right marginal `Tr_A ρ` of a joint state. -/
def marginalRight (ρ : DensityMatrix (ι × κ)) : DensityMatrix κ where
  mat := partialTraceLeft ρ.mat
  posSemidef := partialTraceLeft_posSemidef ρ.posSemidef
  trace_eq_one := by rw [partialTraceLeft_trace]; exact ρ.trace_eq_one

/-- The product state `ρ_A ⊗ ρ_B`. -/
def kroneckerDensity (ρ : DensityMatrix ι) (σ : DensityMatrix κ) : DensityMatrix (ι × κ) where
  mat := ρ.mat ⊗ₖ σ.mat
  posSemidef := ρ.posSemidef.kronecker σ.posSemidef
  trace_eq_one := by rw [Matrix.trace_kronecker, ρ.trace_eq_one, σ.trace_eq_one, one_mul]

/-! ### The identity, and subadditivity -/

/-- **The gap is a relative entropy.** For faithful marginals,
`S(ρ_A) + S(ρ_B) - S(ρ_AB) = D(ρ_AB ‖ ρ_A ⊗ ρ_B)`. -/
theorem vonNeumann_add_sub_eq_relEnt_kronecker (ρ : DensityMatrix (ι × κ))
    (hA : (marginalLeft ρ).mat.PosDef) (hB : (marginalRight ρ).mat.PosDef) :
    vonNeumannEntropy (marginalLeft ρ) + vonNeumannEntropy (marginalRight ρ)
        - vonNeumannEntropy ρ
      = quantumRelEnt ρ (kroneckerDensity (marginalLeft ρ) (marginalRight ρ)) := by
  set a := marginalLeft ρ with hadef
  set b := marginalRight ρ with hbdef
  set σ := kroneckerDensity a b with hsdef
  -- `log (a ⊗ b)` splits, so the cross term is a sum of two one-factor pairings
  have hsplit : matrixLog σ.isHermitian
      = matrixLog hA.isHermitian ⊗ₖ (1 : Matrix κ κ ℂ)
        + (1 : Matrix ι ι ℂ) ⊗ₖ matrixLog hB.isHermitian :=
    matrixLog_kronecker hA hB
  have hcross : ((ρ.mat * matrixLog σ.isHermitian).trace).re
      = ((a.mat * matrixLog a.isHermitian).trace).re
        + ((b.mat * matrixLog b.isHermitian).trace).re := by
    rw [hsplit, Matrix.mul_add, Matrix.trace_add, Complex.add_re,
      trace_mul_kronecker_one, trace_mul_one_kronecker]
    rfl
  rw [quantumRelEnt, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, hcross,
    vonNeumannEntropy_eq_neg_trace_log ρ, vonNeumannEntropy_eq_neg_trace_log a,
    vonNeumannEntropy_eq_neg_trace_log b]
  ring

/-- **Subadditivity.** `S(ρ_AB) ≤ S(ρ_A) + S(ρ_B)` whenever the marginals are
faithful. -/
theorem vonNeumannEntropy_le_add_marginals (ρ : DensityMatrix (ι × κ))
    (hA : (marginalLeft ρ).mat.PosDef) (hB : (marginalRight ρ).mat.PosDef) :
    vonNeumannEntropy ρ
      ≤ vonNeumannEntropy (marginalLeft ρ) + vonNeumannEntropy (marginalRight ρ) := by
  have hker : ∀ v : ι × κ → ℂ,
      (kroneckerDensity (marginalLeft ρ) (marginalRight ρ)).mat *ᵥ v = 0 → ρ.mat *ᵥ v = 0 := by
    intro v hv
    have hpd : ((marginalLeft ρ).mat ⊗ₖ (marginalRight ρ).mat).PosDef := hA.kronecker hB
    have hv0 : v = 0 := Matrix.eq_zero_of_mulVec_eq_zero hpd.det_pos.ne' hv
    rw [hv0, Matrix.mulVec_zero]
  have hklein := (quantumRelEnt_nonneg_and_eq_zero_iff hker).1
  have hid := vonNeumann_add_sub_eq_relEnt_kronecker ρ hA hB
  linarith

/-- **Equality exactly for a product state.** -/
theorem vonNeumannEntropy_eq_add_marginals_iff (ρ : DensityMatrix (ι × κ))
    (hA : (marginalLeft ρ).mat.PosDef) (hB : (marginalRight ρ).mat.PosDef) :
    vonNeumannEntropy ρ
        = vonNeumannEntropy (marginalLeft ρ) + vonNeumannEntropy (marginalRight ρ)
      ↔ ρ = kroneckerDensity (marginalLeft ρ) (marginalRight ρ) := by
  have hker : ∀ v : ι × κ → ℂ,
      (kroneckerDensity (marginalLeft ρ) (marginalRight ρ)).mat *ᵥ v = 0 → ρ.mat *ᵥ v = 0 := by
    intro v hv
    have hpd : ((marginalLeft ρ).mat ⊗ₖ (marginalRight ρ).mat).PosDef := hA.kronecker hB
    have hv0 : v = 0 := Matrix.eq_zero_of_mulVec_eq_zero hpd.det_pos.ne' hv
    rw [hv0, Matrix.mulVec_zero]
  have hzero := (quantumRelEnt_nonneg_and_eq_zero_iff hker).2
  have hid := vonNeumann_add_sub_eq_relEnt_kronecker ρ hA hB
  constructor
  · intro heq; exact hzero.mp (by linarith)
  · intro heq
    have : quantumRelEnt ρ (kroneckerDensity (marginalLeft ρ) (marginalRight ρ)) = 0 :=
      hzero.mpr heq
    linarith

end Unification.Quantum

section Audit
open Unification.Quantum
#print axioms Unification.Quantum.trace_mul_kronecker_one
#print axioms Unification.Quantum.trace_mul_one_kronecker
#print axioms Unification.Quantum.marginalLeft
#print axioms Unification.Quantum.kroneckerDensity
#print axioms Unification.Quantum.vonNeumann_add_sub_eq_relEnt_kronecker
#print axioms Unification.Quantum.vonNeumannEntropy_le_add_marginals
#print axioms Unification.Quantum.vonNeumannEntropy_eq_add_marginals_iff
end Audit
