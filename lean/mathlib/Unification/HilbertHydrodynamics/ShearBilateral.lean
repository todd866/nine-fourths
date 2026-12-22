import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Bilateral shear band

The sites j ∈ ℤ index the waves (0, 1, 2j). Translation reindexes the
entire square-summable family, so its adjoint is exactly the reverse shift.
The skew difference has zero quadratic form without a boundary term.
-/

noncomputable section
namespace HilbertSpine.ShearSector

abbrev Band := lp (fun _ : ℤ => ℝ) 2

def bandRead (j : ℤ) : Band →L[ℝ] ℝ := lp.evalCLM ℝ (fun _ : ℤ => ℝ) 2 j

@[simp]
theorem bandRead_apply (j : ℤ) (x : Band) : bandRead j x = x j := rfl

def bandIso (d : ℤ) : Band →ₗᵢ[ℝ] Band where
  toFun x := ⟨fun j => x (j + d), memℓp_gen <|
    (Equiv.addRight d).summable_iff.mpr ((lp.memℓp x).summable (by norm_num))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num) x]
    exact congrArg (fun a : ℝ => a ^ (1 / (2 : ENNReal).toReal))
      ((Equiv.addRight d).tsum_eq (fun j => ‖x j‖ ^ (2 : ENNReal).toReal))

def bandShift (d : ℤ) : Band →L[ℝ] Band := (bandIso d).toContinuousLinearMap

@[simp]
theorem bandShift_apply (d : ℤ) (x : Band) (j : ℤ) :
    bandShift d x j = x (j + d) := rfl

@[simp]
theorem bandShift_norm (d : ℤ) (x : Band) :
    ‖bandShift d x‖ = ‖x‖ := (bandIso d).norm_map x

theorem bandShift_isometry (d : ℤ) : Isometry (bandShift d) := (bandIso d).isometry

theorem bandShift_adjoint (d : ℤ) (x y : Band) :
    inner ℝ x (bandShift d y) = inner ℝ (bandShift (-d) x) y := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  conv_rhs => rw [← (Equiv.addRight d).tsum_eq]
  simp

theorem band_skew (x : Band) :
    inner ℝ x (bandShift (-1) x - bandShift 1 x) = 0 := by
  rw [inner_sub_right, bandShift_adjoint 1 x x, real_inner_comm x (bandShift (-1) x), sub_self]

def tooth : Band := lp.single 2 1 1

theorem tooth_at (j : ℤ) : tooth j = if j = 1 then 1 else 0 := by
  simp [tooth, lp.single_apply, Pi.single_apply]

@[simp]
theorem inner_tooth (x : Band) : inner ℝ x tooth = x 1 := by
  rw [tooth, lp.inner_single_right]
  simp

end HilbertSpine.ShearSector

#print axioms HilbertSpine.ShearSector.bandRead_apply
#print axioms HilbertSpine.ShearSector.bandShift_apply
#print axioms HilbertSpine.ShearSector.bandShift_norm
#print axioms HilbertSpine.ShearSector.bandShift_isometry
#print axioms HilbertSpine.ShearSector.bandShift_adjoint
#print axioms HilbertSpine.ShearSector.band_skew
#print axioms HilbertSpine.ShearSector.tooth_at
#print axioms HilbertSpine.ShearSector.inner_tooth
