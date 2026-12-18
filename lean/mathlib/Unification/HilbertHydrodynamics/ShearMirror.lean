import Unification.HilbertHydrodynamics.ShearBilateral

/-!
# Staggered reflection about the coupled mode

Reflection reverses the two shifts. Alternating signs reverse the difference
once more, so the combined isometry commutes with the shear generator.
Its odd subspace contains independent pairs supported arbitrarily far away.
-/

noncomputable section
namespace HilbertSpine.ShearSector

def mirrorIndex : Equiv.Perm ℤ where
  toFun j := 2 - j
  invFun j := 2 - j
  left_inv j := sub_sub_cancel 2 j
  right_inv j := sub_sub_cancel 2 j

def mirrorSign (j : ℤ) : ℝ := if Even (j - 1) then 1 else -1

theorem mirrorSign_norm (j : ℤ) : ‖mirrorSign j‖ = 1 := by
  unfold mirrorSign
  split <;> simp

def mirrorIso : Band →ₗᵢ[ℝ] Band where
  toFun x := ⟨fun j => mirrorSign j * x (2 - j), memℓp_gen (by
    simp only [norm_mul, mirrorSign_norm, one_mul]
    exact mirrorIndex.summable_iff.mpr ((lp.memℓp x).summable (by norm_num)))⟩
  map_add' x y := by
    apply lp.ext
    funext j
    exact mul_add (mirrorSign j) (x (2 - j)) (y (2 - j))
  map_smul' r x := by
    apply lp.ext
    funext j
    exact mul_left_comm (mirrorSign j) r (x (2 - j))
  norm_map' x := by
    rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num) x]
    change (∑' j : ℤ, ‖mirrorSign j * x (2 - j)‖ ^ (2 : ENNReal).toReal) ^ _ = _
    simp only [norm_mul, mirrorSign_norm, one_mul]
    exact congrArg (fun a : ℝ => a ^ (1 / (2 : ENNReal).toReal))
      (mirrorIndex.tsum_eq (fun j => ‖x j‖ ^ (2 : ENNReal).toReal))

def bandMirror : Band →L[ℝ] Band := mirrorIso.toContinuousLinearMap

theorem bandMirror_apply (x : Band) (j : ℤ) :
    bandMirror x j = (if Even (j - 1) then 1 else -1) * x (2 - j) := rfl

@[simp]
theorem bandMirror_norm (x : Band) : ‖bandMirror x‖ = ‖x‖ := mirrorIso.norm_map x

theorem bandMirror_isometry : Isometry bandMirror := mirrorIso.isometry

@[simp]
theorem bandMirror_involutive (x : Band) : bandMirror (bandMirror x) = x := by
  apply lp.ext
  funext j
  rw [bandMirror_apply, bandMirror_apply, sub_sub_cancel,
    show 2 - j - 1 = -(j - 1) by omega]
  simp only [even_neg]
  split <;> simp

@[simp]
theorem bandMirror_one (x : Band) : bandMirror x 1 = x 1 := by
  rw [bandMirror_apply, show (2 : ℤ) - 1 = 1 by decide]
  simp

@[simp]
theorem bandMirror_tooth : bandMirror tooth = tooth := by
  apply lp.ext
  funext j
  by_cases h : j = 1
  · subst j
    exact bandMirror_one tooth
  · simp [bandMirror_apply, tooth_at, h, show 2 - j ≠ 1 by omega]

theorem bandMirror_commute (x : Band) :
    bandMirror (bandShift (-1) x - bandShift 1 x) =
      bandShift (-1) (bandMirror x) - bandShift 1 (bandMirror x) := by
  apply lp.ext
  funext j
  simp only [bandMirror_apply, lp.coeFn_sub, Pi.sub_apply, bandShift_apply]
  rw [show 2 - (j + -1) = 2 - j + 1 by omega,
    show 2 - (j + 1) = 2 - j + -1 by omega]
  simp only [Int.even_iff]
  split_ifs <;> first | omega | ring

def blindVector (K : ℕ) : Band :=
  let u : Band := lp.single 2 (1 + ((K : ℤ) + 1)) 1
  u - bandMirror u

theorem blindVector_odd (K : ℕ) : bandMirror (blindVector K) = -blindVector K := by
  simp only [blindVector, map_sub, bandMirror_involutive, neg_sub]

theorem blindVector_off (K : ℕ) (j : ℤ) (hp : j ≠ 1 + ((K : ℤ) + 1))
    (hm : j ≠ 1 - ((K : ℤ) + 1)) : blindVector K j = 0 := by
  have h : 2 - j ≠ 1 + ((K : ℤ) + 1) := by omega
  simp [blindVector, bandMirror_apply, lp.single_apply, hp, h]

theorem blindVector_at (K L : ℕ) :
    blindVector K (1 + ((L : ℤ) + 1)) = if K = L then 1 else 0 := by
  by_cases h : K = L
  · subst L
    have hn : 2 - (1 + ((K : ℤ) + 1)) ≠ 1 + ((K : ℤ) + 1) := by omega
    simp [blindVector, bandMirror_apply, lp.single_apply, hn]
  · rw [ite_eq_right h]
    exact blindVector_off _ _ (by omega) (by omega)

theorem blind_pair (K : ℕ) :
    ∃ x : Band, x ≠ 0 ∧ bandMirror x = -x ∧
      (∀ j : ℤ, |j - 1| ≤ (K : ℤ) → x j = 0) ∧
      (∀ j : ℤ, j ≠ 1 + ((K : ℤ) + 1) → j ≠ 1 - ((K : ℤ) + 1) → x j = 0) := by
  refine ⟨blindVector K, ?_, blindVector_odd K, ?_, blindVector_off K⟩
  · intro h
    have he := blindVector_at K K
    simp [h] at he
  · intro j hj
    rw [abs_le] at hj
    exact blindVector_off _ _ (by omega) (by omega)

theorem blind_independent : LinearIndependent ℝ blindVector := by
  rw [linearIndependent_iff']
  intro s a h k hk
  have he := congrArg (bandRead (1 + ((k : ℤ) + 1))) h
  simp only [map_sum, map_smul, bandRead_apply, blindVector_at, map_zero, smul_eq_mul] at he
  simpa [hk] using he

end HilbertSpine.ShearSector

#print axioms HilbertSpine.ShearSector.mirrorSign_norm
#print axioms HilbertSpine.ShearSector.bandMirror_apply
#print axioms HilbertSpine.ShearSector.bandMirror_norm
#print axioms HilbertSpine.ShearSector.bandMirror_isometry
#print axioms HilbertSpine.ShearSector.bandMirror_involutive
#print axioms HilbertSpine.ShearSector.bandMirror_one
#print axioms HilbertSpine.ShearSector.bandMirror_tooth
#print axioms HilbertSpine.ShearSector.bandMirror_commute
#print axioms HilbertSpine.ShearSector.blindVector_odd
#print axioms HilbertSpine.ShearSector.blindVector_off
#print axioms HilbertSpine.ShearSector.blindVector_at
#print axioms HilbertSpine.ShearSector.blind_pair
#print axioms HilbertSpine.ShearSector.blind_independent
