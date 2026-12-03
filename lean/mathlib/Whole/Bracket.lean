import Whole.FirstOrderLaw
import Mathlib.Analysis.Calculus.VectorField

namespace Whole

open VectorField

/-- The bracket of differentiable fields is a field of vectors. Its output
can have less regularity than its inputs. -/
def differentiableFields : Submodule ℝ (Vec3 → Vec3) where
  carrier := {V | Differentiable ℝ V}
  zero_mem' := differentiable_const _
  add_mem' := fun hV hW => hV.add hW
  smul_mem' := fun c _ hV => hV.const_smul c

noncomputable def bracketLaw :
    differentiableFields →ₗ[ℝ] differentiableFields →ₗ[ℝ] (Vec3 → Vec3) :=
  LinearMap.mk₂ ℝ (fun V W => lieBracket ℝ V.val W.val)
    (fun V V' _ => funext fun x => lieBracket_add_left (V.property x) (V'.property x))
    (fun _ V _ => funext fun x => lieBracket_const_smul_left (V.property x))
    (fun _ W W' => funext fun x => lieBracket_add_right (W.property x) (W'.property x))
    (fun _ _ W => funext fun x => lieBracket_const_smul_right (W.property x))

theorem bracketLaw_apply (V W : differentiableFields) :
    bracketLaw V W = lieBracket ℝ V.val W.val := rfl

/-- In particular this applies to the forward map of every C² diffeomorphism. -/
theorem bracket_relabelling (φ : Vec3 → Vec3) (hφ : ContDiff ℝ 2 φ)
    (V W : differentiableFields) :
    pullback ℝ φ (bracketLaw V W) =
      lieBracket ℝ (pullback ℝ φ V.val) (pullback ℝ φ W.val) := by
  funext x
  exact pullback_lieBracket (by simp) hφ.contDiffAt (V.property (φ x)) (W.property (φ x))

theorem bracket_constant (a : Vec3) (V : Vec3 → Vec3) (x : Vec3) :
    lieBracket ℝ (fun _ => a) V x = fderiv ℝ V x a := by
  simp [lieBracket]

theorem bracket_constant_matrix (a : Vec3) (V : Vec3 → Vec3) (x : Vec3) :
    lieBracket ℝ (fun _ => a) V x = (fderiv ℝ V x).toLinearMap.toMatrix'.mulVec a := by
  rw [bracket_constant, LinearMap.toMatrix'_mulVec]
  rfl

end Whole
