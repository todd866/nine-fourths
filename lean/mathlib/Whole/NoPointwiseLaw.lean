import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace Whole

open Matrix

abbrev Vec3 := Fin 3 → ℝ
abbrev SL3 := SpecialLinearGroup (Fin 3) ℝ

/-- A diagonal operator scales a coordinate vector by its own weight. -/
theorem weight_single {I K : Type*} [DecidableEq I] [Field K] (w : I → K) (i : I) :
    w * Pi.single i 1 = w i • Pi.single i (1 : K) := by
  ext j
  by_cases h : j = i <;> simp [h]

/-- In coordinate bases, a bilinear intertwiner vanishes if no product of
input weights occurs among the output weights. One diagonal operator suffices. -/
theorem bilinear_zero_of_weights {I J O K : Type*} [Field K]
    [Fintype I] [Fintype J] (u : I → K) (v : J → K) (w : O → K)
    (L : (I → K) →ₗ[K] (J → K) →ₗ[K] (O → K))
    (equivariance : ∀ a b, L (u * a) (v * b) = w * L a b)
    (mismatch : ∀ i j k, u i * v j ≠ w k) : L = 0 := by
  classical  -- Decidable equality on the two indices for Pi.single.
  apply (Pi.basisFun K I).ext
  intro i
  apply (Pi.basisFun K J).ext
  intro j
  funext k
  simp only [Pi.basisFun_apply, LinearMap.zero_apply, Pi.zero_apply]
  have h := congrFun (equivariance (Pi.single i 1) (Pi.single j 1)) k
  simp only [weight_single, map_smul, LinearMap.smul_apply, Pi.smul_apply,
    smul_eq_mul, Pi.mul_apply, ← mul_assoc] at h
  rw [mul_comm (v j) (u i)] at h
  exact (mul_eq_zero.mp ((sub_mul ..).trans (sub_eq_zero.mpr h))).resolve_left
    (sub_ne_zero.mpr (mismatch i j k))

noncomputable def torusWeights : Fin 3 → ℝ := ![2, 2, 1/4]

noncomputable def torusElement : SL3 :=
  ⟨diagonal torusWeights, by norm_num [det_diagonal, Fin.prod_univ_three, torusWeights]⟩

/-- Equivariance of a pointwise bilinear law under volume-preserving linear changes. -/
def PointwiseEquivariant (B : Vec3 →ₗ[ℝ] Vec3 →ₗ[ℝ] Vec3) : Prop :=
  ∀ (g : SL3) u v, B ((g : Matrix _ _ ℝ).mulVec u) ((g : Matrix _ _ ℝ).mulVec v) =
    (g : Matrix _ _ ℝ).mulVec (B u v)

theorem no_pointwise_law (B : Vec3 →ₗ[ℝ] Vec3 →ₗ[ℝ] Vec3)
    (h : PointwiseEquivariant B) : B = 0 := by
  apply bilinear_zero_of_weights torusWeights torusWeights torusWeights B
  · intro u v
    simpa only [torusElement, SpecialLinearGroup.coe_mk, funext (mulVec_diagonal torusWeights _), Pi.mul_def] using h torusElement u v
  · intro i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [torusWeights]

theorem scalar_product_relabelling {X Y S : Type*} [Mul S] (f g : Y → S) (φ : X → Y) :
    (f * g) ∘ φ = (f ∘ φ) * (g ∘ φ) := rfl

end Whole
