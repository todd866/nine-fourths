import Unification.CodeShadow
import Unification.Quantum.States

/-! A preparation from H1. On a finite complex slice space with its given inner product,
choose the squared separating-test operator and normalize it by its trace. H1 supplies the
nonzero denominator. This constructs one preparation. The choice of preparation law is not
determined uniquely by H1. -/

namespace Unification.Quantum

open Matrix CodeShadow
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℂ

/-- Normalize the Gram matrix of the whole's triangle obstruction. -/
noncomputable def triangleDensity (W : SliceTriple ι ℂ) : M :=
  let S := triangleObstruction W
  (Sᴴ * S).trace⁻¹ • (Sᴴ * S)

/-- H1 makes the Gram trace nonzero, hence the chosen preparation is a density matrix. -/
theorem triangle_preparation {W : SliceTriple ι ℂ} (hW : HasTriangleContent W) :
    (triangleDensity W).PosSemidef ∧ (triangleDensity W).trace = 1 := by
  let S := triangleObstruction W
  have ht : (Sᴴ * S).trace ≠ 0 := mt trace_conjTranspose_mul_self_eq_zero_iff.mp hW
  have hp := posSemidef_conjTranspose_mul_self S
  have hn := Complex.nonneg_iff.mp hp.trace_nonneg
  refine ⟨hp.smul ?_, ?_⟩
  · change 0 ≤ (Sᴴ * S).trace⁻¹
    have hreal : ((Sᴴ * S).trace.re : ℂ) = (Sᴴ * S).trace := Complex.ext rfl hn.2
    rw [← hreal, ← Complex.ofReal_inv]
    exact_mod_cast inv_nonneg.mpr hn.1
  · exact (trace_smul ..).trans (inv_mul_cancel₀ ht)

/-- The H1 preparation produces an explicitly represented positive, normalized record state. -/
theorem triangle_record {W : SliceTriple ι ℂ} (hW : HasTriangleContent W) :
    ∃ ω : RecordFunctional ι, ∀ A, ω.expectation A = (triangleDensity W * A).trace :=
  density_defines_record (triangle_preparation hW).1 (triangle_preparation hW).2

/-- Simultaneous unitary conjugation takes the separating test to its conjugate, including
when the distinguished slice is singular. -/
theorem triangleObstruction_conjugate (W : SliceTriple ι ℂ) {U : M} (hU : U ∈ unitary M) :
    triangleObstruction (fun i => U * W i * Uᴴ) = U * triangleObstruction W * Uᴴ := by
  have hu : Uᴴ * U = 1 := (Unitary.mem_iff.mp hU).1
  have hd : U.det * Uᴴ.det = 1 := by
    rw [mul_comm, ← det_mul, hu, det_one]
  have sandwich (A B C : M) :
      (U * A * Uᴴ) * (U * B * Uᴴ).adjugate * (U * C * Uᴴ) =
        U * (A * B.adjugate * C) * Uᴴ := by
    rw [adjugate_mul_distrib, adjugate_mul_distrib]
    calc
      _ = U * A * (Uᴴ * Uᴴ.adjugate) * B.adjugate * (U.adjugate * U) * C * Uᴴ := by
        simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [mul_adjugate, adjugate_mul]
        simp only [Matrix.mul_smul, Matrix.smul_mul, mul_one, smul_smul, hd,
          one_smul, Matrix.mul_assoc]
  unfold triangleObstruction Whole.separatingTest
  rw [sandwich, sandwich, Matrix.mul_sub, Matrix.sub_mul]

/-- The preparation respects the same change of basis as the slices. -/
theorem triangleDensity_conjugate (W : SliceTriple ι ℂ) {U : M} (hU : U ∈ unitary M) :
    triangleDensity (fun i => U * W i * Uᴴ) = U * triangleDensity W * Uᴴ := by
  have hu : Uᴴ * U = 1 := (Unitary.mem_iff.mp hU).1
  let S := triangleObstruction W
  have gram : (U * S * Uᴴ)ᴴ * (U * S * Uᴴ) = U * (Sᴴ * S) * Uᴴ := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
    calc
      _ = U * Sᴴ * (Uᴴ * U) * S * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hu, mul_one]; simp only [Matrix.mul_assoc]
  unfold triangleDensity
  rw [triangleObstruction_conjugate W hU]
  dsimp only
  rw [gram, trace_mul_cycle, hu, one_mul,
    Matrix.mul_smul, Matrix.smul_mul]

/-- Transporting an observable with the slices leaves its prepared expectation invariant. -/
theorem triangle_expectation_conjugate (W : SliceTriple ι ℂ) (A : M)
    {U : M} (hU : U ∈ unitary M) :
    (triangleDensity (fun i => U * W i * Uᴴ) * (U * A * Uᴴ)).trace =
      (triangleDensity W * A).trace := by
  have hu : Uᴴ * U = 1 := (Unitary.mem_iff.mp hU).1
  rw [triangleDensity_conjugate W hU]
  calc
    _ = (U * triangleDensity W * (Uᴴ * U) * A * Uᴴ).trace := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hu, mul_one, Matrix.mul_assoc U (triangleDensity W) A, trace_mul_cycle, hu, one_mul]

end Unification.Quantum

#print axioms Unification.Quantum.triangle_preparation
#print axioms Unification.Quantum.triangle_record
#print axioms Unification.Quantum.triangleObstruction_conjugate
#print axioms Unification.Quantum.triangleDensity_conjugate
#print axioms Unification.Quantum.triangle_expectation_conjugate
