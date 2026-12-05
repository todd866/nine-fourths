import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The finite-dimensional Tsirelson bound

The CHSH operator for two pairs of Hermitian involutions has expectation of
magnitude at most `2 * Real.sqrt 2` in every unit vector. The product basis
may have any finite size.

**Reading.** Separable records of the whole have CHSH magnitude at most 2
(`Unification.RecordRank.chsh_record_bound`). Intersections of the whole in
this model have magnitude at most `2 * Real.sqrt 2`. The Bell-state
intersection attains the bound (`Unification.RecordRank.bell_chsh_value`).

* B. S. Tsirelson (Cirel'son), *Quantum generalizations of Bell's inequality*,
  Lett. Math. Phys. 4 (1980), 93–100. https://doi.org/10.1007/BF00417500
* L. J. Landau, *On the violation of Bell's inequality in quantum theory*,
  Phys. Lett. A 120 (1987), 54–56. https://doi.org/10.1016/0375-9601(87)90075-2
-/

namespace Unification.TsirelsonBound

open Matrix
open scoped ComplexInnerProductSpace Kronecker Matrix.Norms.L2Operator

noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The CHSH operator in the product basis. -/
def chshOperator (A₀ A₁ : Matrix ι ι ℂ) (B₀ B₁ : Matrix κ κ ℂ) :
    Matrix (ι × κ) (ι × κ) ℂ :=
  A₀ ⊗ₖ (B₀ + B₁) + A₁ ⊗ₖ (B₀ - B₁)

/-- Landau's identity, using only the four involution equations. -/
theorem landau_identity (A₀ A₁ : Matrix ι ι ℂ) (B₀ B₁ : Matrix κ κ ℂ)
    (hA₀ : A₀ * A₀ = 1) (hA₁ : A₁ * A₁ = 1)
    (hB₀ : B₀ * B₀ = 1) (hB₁ : B₁ * B₁ = 1) :
    chshOperator A₀ A₁ B₀ B₁ ^ 2 = 4 - ⁅A₀, A₁⁆ ⊗ₖ ⁅B₀, B₁⁆ := by
  let S := B₀ + B₁
  let T := B₀ - B₁
  let D := ⁅B₀, B₁⁆
  have hsum : S * S + T * T = 4 := by
    simp only [S, T, add_mul, sub_mul, mul_add, mul_sub, hB₀, hB₁]
    noncomm_ring
    simp
  have hST : S * T = -D := by
    simp only [S, T, D, Ring.lie_def, add_mul, mul_sub, hB₀, hB₁]
    abel
  have hTS : T * S = D := by
    simp only [S, T, D, Ring.lie_def, sub_mul, mul_add, hB₀, hB₁]
    abel
  change (A₀ ⊗ₖ S + A₁ ⊗ₖ T) ^ 2 = 4 - ⁅A₀, A₁⁆ ⊗ₖ D
  simp only [pow_two, add_mul, mul_add, ← mul_kronecker_mul, hA₀, hA₁, hST, hTS]
  calc
    _ = (1 : Matrix ι ι ℂ) ⊗ₖ (S * S + T * T) - ⁅A₀, A₁⁆ ⊗ₖ D := by
      ext ⟨i, k⟩ ⟨j, l⟩
      simp only [Ring.lie_def, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
        kronecker_apply]
      ring
    _ = _ := by
      rw [hsum]
      have hfour : (1 : Matrix ι ι ℂ) ⊗ₖ (4 : Matrix κ κ ℂ) = 4 := by
        simpa only [Nat.cast_one, one_mul, Nat.cast_ofNat] using
          (natCast_kronecker_natCast (α := ℂ) (m := ι) (n := κ) 1 4)
      rw [hfour]

private theorem norm_matrix_one_le {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := by
  rw [cstar_norm_def, map_one]
  exact ContinuousLinearMap.norm_id_le

private theorem norm_le_one_of_involution (A : Matrix ι ι ℂ)
    (hA : A.IsHermitian) (hA₂ : A * A = 1) : ‖A‖ ≤ 1 := by
  have h := l2_opNorm_conjTranspose_mul_self A
  rw [hA.eq, hA₂] at h
  apply (sq_le_sq₀ (norm_nonneg A) zero_le_one).mp
  simpa only [pow_two, one_mul, ← h] using norm_matrix_one_le (ι := ι)

/-- The Euclidean operator norm of the commutator of two Hermitian involutions is at most 2. -/
theorem commutator_norm_le_two (A₀ A₁ : Matrix ι ι ℂ)
    (hA₀ : A₀.IsHermitian) (hA₁ : A₁.IsHermitian)
    (hA₀₂ : A₀ * A₀ = 1) (hA₁₂ : A₁ * A₁ = 1) : ‖⁅A₀, A₁⁆‖ ≤ 2 := by
  have h₀ := norm_le_one_of_involution A₀ hA₀ hA₀₂
  have h₁ := norm_le_one_of_involution A₁ hA₁ hA₁₂
  have hmul : ‖A₀‖ * ‖A₁‖ ≤ 1 := by
    simpa only [mul_one] using mul_le_mul h₀ h₁ (norm_nonneg A₁) zero_le_one
  rw [Ring.lie_def]
  calc
    ‖A₀ * A₁ - A₁ * A₀‖ ≤ ‖A₀ * A₁‖ + ‖A₁ * A₀‖ := norm_sub_le _ _
    _ ≤ ‖A₀‖ * ‖A₁‖ + ‖A₁‖ * ‖A₀‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ ≤ 2 := by rw [mul_comm ‖A₁‖ ‖A₀‖]; linarith

/-- The Kronecker product of the commutators is the product of the commutators
of the local observables lifted to the joint space. -/
private theorem kronecker_commutators (A₀ A₁ : Matrix ι ι ℂ) (B₀ B₁ : Matrix κ κ ℂ) :
    ⁅A₀, A₁⁆ ⊗ₖ ⁅B₀, B₁⁆ =
      ⁅A₀ ⊗ₖ (1 : Matrix κ κ ℂ), A₁ ⊗ₖ (1 : Matrix κ κ ℂ)⁆ *
      ⁅(1 : Matrix ι ι ℂ) ⊗ₖ B₀, (1 : Matrix ι ι ℂ) ⊗ₖ B₁⁆ := by
  let K : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ →ₗ[ℂ] Matrix (ι × κ) (ι × κ) ℂ :=
    kroneckerBilinear
  have hleft : ⁅A₀ ⊗ₖ (1 : Matrix κ κ ℂ), A₁ ⊗ₖ (1 : Matrix κ κ ℂ)⁆ =
      ⁅A₀, A₁⁆ ⊗ₖ (1 : Matrix κ κ ℂ) := by
    simp only [Ring.lie_def, ← mul_kronecker_mul, mul_one]
    exact ((K.flip (1 : Matrix κ κ ℂ)).map_sub _ _).symm
  have hright : ⁅(1 : Matrix ι ι ℂ) ⊗ₖ B₀, (1 : Matrix ι ι ℂ) ⊗ₖ B₁⁆ =
      (1 : Matrix ι ι ℂ) ⊗ₖ ⁅B₀, B₁⁆ := by
    simp only [Ring.lie_def, ← mul_kronecker_mul, mul_one]
    exact ((K (1 : Matrix ι ι ℂ)).map_sub _ _).symm
  rw [hleft, hright, ← mul_kronecker_mul, mul_one, one_mul]

variable {A₀ A₁ : Matrix ι ι ℂ} {B₀ B₁ : Matrix κ κ ℂ}
variable (hA₀ : A₀.IsHermitian) (hA₁ : A₁.IsHermitian)
variable (hB₀ : B₀.IsHermitian) (hB₁ : B₁.IsHermitian)
variable (hA₀₂ : A₀ * A₀ = 1) (hA₁₂ : A₁ * A₁ = 1)
variable (hB₀₂ : B₀ * B₀ = 1) (hB₁₂ : B₁ * B₁ = 1)

include hA₀ hA₁ hB₀ hB₁ hA₀₂ hA₁₂ hB₀₂ hB₁₂ in
/-- The square of the CHSH operator has Euclidean operator norm at most 8. -/
theorem chsh_square_norm_le_eight : ‖chshOperator A₀ A₁ B₀ B₁ ^ 2‖ ≤ 8 := by
  let I := (1 : Matrix ι ι ℂ)
  let J := (1 : Matrix κ κ ℂ)
  have left (A : Matrix ι ι ℂ) (hA : A.IsHermitian) (hA₂ : A * A = 1) :
      (A ⊗ₖ J).IsHermitian ∧ (A ⊗ₖ J) * (A ⊗ₖ J) = 1 := by
    constructor
    · change (A ⊗ₖ J)ᴴ = _
      rw [conjTranspose_kronecker, hA.eq, show Jᴴ = J from conjTranspose_one]
    · rw [← mul_kronecker_mul, hA₂, show J * J = 1 from mul_one _, one_kronecker_one]
  have right (B : Matrix κ κ ℂ) (hB : B.IsHermitian) (hB₂ : B * B = 1) :
      (I ⊗ₖ B).IsHermitian ∧ (I ⊗ₖ B) * (I ⊗ₖ B) = 1 := by
    constructor
    · change (I ⊗ₖ B)ᴴ = _
      rw [conjTranspose_kronecker, hB.eq, show Iᴴ = I from conjTranspose_one]
    · rw [← mul_kronecker_mul, hB₂, show I * I = 1 from mul_one _, one_kronecker_one]
  obtain ⟨hL₀, hL₀₂⟩ := left A₀ hA₀ hA₀₂
  obtain ⟨hL₁, hL₁₂⟩ := left A₁ hA₁ hA₁₂
  obtain ⟨hR₀, hR₀₂⟩ := right B₀ hB₀ hB₀₂
  obtain ⟨hR₁, hR₁₂⟩ := right B₁ hB₁ hB₁₂
  have hL := commutator_norm_le_two _ _ hL₀ hL₁ hL₀₂ hL₁₂
  have hR := commutator_norm_le_two _ _ hR₀ hR₁ hR₀₂ hR₁₂
  have hcomm : ‖⁅A₀, A₁⁆ ⊗ₖ ⁅B₀, B₁⁆‖ ≤ 4 := by
    rw [kronecker_commutators]
    refine (norm_mul_le _ _).trans ?_
    exact (mul_le_mul hL hR (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have hfour : ‖(4 : Matrix (ι × κ) (ι × κ) ℂ)‖ ≤ 4 := by
    have hs : (4 : Matrix (ι × κ) (ι × κ) ℂ) =
        (4 : ℂ) • (1 : Matrix (ι × κ) (ι × κ) ℂ) := by
      rw [Algebra.smul_def, mul_one]
      exact (map_natCast (algebraMap ℂ (Matrix (ι × κ) (ι × κ) ℂ)) 4).symm
    rw [hs, norm_smul, Complex.norm_ofNat]
    linarith [norm_matrix_one_le (ι := ι × κ)]
  rw [landau_identity A₀ A₁ B₀ B₁ hA₀₂ hA₁₂ hB₀₂ hB₁₂]
  exact (norm_sub_le _ _).trans ((add_le_add hfour hcomm).trans (by norm_num))

include hA₀ hA₁ hB₀ hB₁ hA₀₂ hA₁₂ hB₀₂ hB₁₂ in
/-- The CHSH operator has Euclidean operator norm at most `2 * Real.sqrt 2`. -/
theorem chsh_norm_le : ‖chshOperator A₀ A₁ B₀ B₁‖ ≤ 2 * Real.sqrt 2 := by
  let C := chshOperator A₀ A₁ B₀ B₁
  have hC : Cᴴ = C := by
    simp only [C, chshOperator, conjTranspose_add, conjTranspose_sub, conjTranspose_kronecker,
      hA₀.eq, hA₁.eq, hB₀.eq, hB₁.eq]
  have hsq : ‖C‖ ^ 2 = ‖C ^ 2‖ := by
    simp only [pow_two, ← l2_opNorm_conjTranspose_mul_self C, hC]
  have hbound := chsh_square_norm_le_eight hA₀ hA₁ hB₀ hB₁ hA₀₂ hA₁₂ hB₀₂ hB₁₂
  change ‖C ^ 2‖ ≤ 8 at hbound
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [hsq]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

include hA₀ hA₁ hB₀ hB₁ hA₀₂ hA₁₂ hB₀₂ hB₁₂ in
/-- Tsirelson's inequality for the CHSH expectation in any finite-dimensional unit vector. -/
theorem tsirelson (ψ : EuclideanSpace ℂ (ι × κ)) (hψ : ‖ψ‖ = 1) :
    ‖⟪ψ, (EuclideanSpace.equiv (ι × κ) ℂ).symm (chshOperator A₀ A₁ B₀ B₁ *ᵥ ψ)⟫‖ ≤
      2 * Real.sqrt 2 := by
  let C := chshOperator A₀ A₁ B₀ B₁
  calc
    _ ≤ ‖ψ‖ * ‖(EuclideanSpace.equiv (ι × κ) ℂ).symm (C *ᵥ ψ)‖ := norm_inner_le_norm _ _
    _ ≤ ‖C‖ := by
      simpa only [hψ, one_mul, mul_one] using C.l2_opNorm_mulVec ψ
    _ ≤ _ := chsh_norm_le hA₀ hA₁ hB₀ hB₁ hA₀₂ hA₁₂ hB₀₂ hB₁₂

include hA₀ hA₁ hB₀ hB₁ hA₀₂ hA₁₂ hB₀₂ hB₁₂ in
/-- The absolute value of the real CHSH expectation obeys the same bound. -/
theorem tsirelson_real (ψ : EuclideanSpace ℂ (ι × κ)) (hψ : ‖ψ‖ = 1) :
    |(⟪ψ, (EuclideanSpace.equiv (ι × κ) ℂ).symm (chshOperator A₀ A₁ B₀ B₁ *ᵥ ψ)⟫).re| ≤
      2 * Real.sqrt 2 :=
  (RCLike.abs_re_le_norm _).trans (tsirelson hA₀ hA₁ hB₀ hB₁ hA₀₂ hA₁₂ hB₀₂ hB₁₂ ψ hψ)

end

end Unification.TsirelsonBound

#print axioms Unification.TsirelsonBound.landau_identity
#print axioms Unification.TsirelsonBound.commutator_norm_le_two
#print axioms Unification.TsirelsonBound.chsh_square_norm_le_eight
#print axioms Unification.TsirelsonBound.chsh_norm_le
#print axioms Unification.TsirelsonBound.tsirelson
#print axioms Unification.TsirelsonBound.tsirelson_real
