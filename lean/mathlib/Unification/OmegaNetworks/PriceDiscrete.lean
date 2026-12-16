-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local tensor and price definitions.
import Unification.OmegaNetworks.PriceFiltration
import Unification.OmegaNetworks.PriceTags
import Mathlib.Tactic.FinCases

open Unification.OmegaNetworks.Circuit Unification.OmegaNetworks.States

/-!
# Heterogeneous shared-first-leg tensors

Padding a branch adds only zero coordinates. The extra uniform labels used by
the separation construction are removed by actual independent local maps.
The first leg is shared throughout. No direct-sum additivity is used here.
-/

noncomputable section

open scoped BigOperators
open Unification.OmegaNetworks.Triples

namespace Unification.OmegaNetworks.Circuit.Upper.TagHeterogeneous

variable {X Y Z Y₀ Z₀ Y₁ Z₁ Y₂ Z₂ : Type*}

/-- Two heterogeneous branches with one common first coordinate. -/
def sharedTwo (T : Tensor Coeff X Y₀ Z₀) (S : Tensor Coeff X Y₁ Z₁) :
    Tensor Coeff X (Y₀ ⊕ Y₁) (Z₀ ⊕ Z₁)
  | x, .inl y, .inl z => T x y z
  | x, .inr y, .inr z => S x y z
  | _, _, _ => 0

/-- Zero extension into the left summand on the last two legs. -/
def padLeft (T : Tensor Coeff X Y₀ Z₀) : Tensor Coeff X (Y₀ ⊕ Y₁) (Z₀ ⊕ Z₁)
  | x, .inl y, .inl z => T x y z
  | _, _, _ => 0

/-- Zero extension into the right summand on the last two legs. -/
def padRight (T : Tensor Coeff X Y₁ Z₁) : Tensor Coeff X (Y₀ ⊕ Y₁) (Z₀ ⊕ Z₁)
  | x, .inr y, .inr z => T x y z
  | _, _, _ => 0

section Padding

variable [Fintype X] [Fintype Y₀] [Fintype Z₀]
variable [Fintype Y₁] [Fintype Z₁]

/-- Zero padding is an equivalence under mutual actual restriction. -/
theorem ofTensor_padLeft (T : Tensor Coeff X Y₀ Z₀) :
    TensorClass.ofTensor (padLeft (Y₁ := Y₁) (Z₁ := Z₁) T) =
      TensorClass.ofTensor T := by
  classical
  apply TensorClass.ofTensor_eq
  · have h := CoefficientTensor.Restricts.pullback
      (padLeft (Y₁ := Y₁) (Z₁ := Z₁) T) id Sum.inl Sum.inl
    exact h
  · refine ⟨(fun x i => if i = x then 1 else 0),
      (fun y j => match y with
        | .inl v => if j = v then 1 else 0
        | .inr _ => 0),
      (fun z k => match z with
        | .inl v => if k = v then 1 else 0
        | .inr _ => 0), ?_⟩
    funext x y z
    cases y <;> cases z <;>
      simp [padLeft, Tensor.restrict, ite_mul, mul_ite]

/-- Right zero padding also has explicit inclusion and projection maps. -/
theorem ofTensor_padRight (T : Tensor Coeff X Y₁ Z₁) :
    TensorClass.ofTensor (padRight (Y₀ := Y₀) (Z₀ := Z₀) T) =
      TensorClass.ofTensor T := by
  classical
  apply TensorClass.ofTensor_eq
  · have h := CoefficientTensor.Restricts.pullback
      (padRight (Y₀ := Y₀) (Z₀ := Z₀) T) id Sum.inr Sum.inr
    exact h
  · refine ⟨(fun x i => if i = x then 1 else 0),
      (fun y j => match y with
        | .inl _ => 0
        | .inr v => if j = v then 1 else 0),
      (fun z k => match z with
        | .inl _ => 0
        | .inr v => if k = v then 1 else 0), ?_⟩
    funext x y z
    cases y <;> cases z <;>
      simp [padRight, Tensor.restrict, ite_mul, mul_ite]

end Padding

/-- Keep just one matched pair of sectors in a common ambient tensor. -/
def maskedFamily {M : ℕ} (ly : Y → Fin M) (lz : Z → Fin M)
    (T : Tensor Coeff X Y Z) (h : Fin M) : Tensor Coeff X Y Z :=
  fun x y z => if ly y = h ∧ lz z = h then T x y z else 0

section Labels

variable [Fintype X] [Fintype Y] [Fintype Z]

/-- Redundant labels are removed by selecting each coordinate's own sector;
the reverse maps are the corresponding zero extensions. -/
theorem ofTensor_shared_maskedFamily {M : ℕ}
    (ly : Y → Fin M) (lz : Z → Fin M) (T : Tensor Coeff X Y Z)
    (hcross : ∀ x y z, ly y ≠ lz z → T x y z = 0) :
    TensorClass.ofTensor (Separation.shared (maskedFamily ly lz T)) =
      TensorClass.ofTensor T := by
  classical
  apply TensorClass.ofTensor_eq
  · have hp : Tensor.pullback id (fun y => (ly y, y)) (fun z => (lz z, z))
        (Separation.shared (maskedFamily ly lz T)) = T := by
      funext x y z
      by_cases h : ly y = lz z
      · simp [Tensor.pullback, Separation.shared, maskedFamily, h]
      · simp [Tensor.pullback, Separation.shared, h, hcross x y z h]
    simpa only [hp] using
      (CoefficientTensor.Restricts.pullback (Separation.shared (maskedFamily ly lz T))
        id (fun y => (ly y, y)) (fun z => (lz z, z)))
  · refine ⟨(fun x i => if i = x then 1 else 0),
      (fun y j => if j = y.2 then if ly y.2 = y.1 then 1 else 0 else 0),
      (fun z k => if k = z.2 then if lz z.2 = z.1 then 1 else 0 else 0), ?_⟩
    funext x y z
    by_cases h : y.1 = z.1
    · simp [Tensor.restrict, Separation.shared, maskedFamily, h,
        ite_mul, mul_ite]
      split_ifs <;> simp_all
    · by_cases hy : ly y.2 = y.1
      · by_cases hz : lz z.2 = z.1
        · have hc : T x y.2 z.2 = 0 := hcross _ _ _ (by simpa [hy, hz] using h)
          simp [Tensor.restrict, Separation.shared, h, hy, hz,
            hc, ite_mul, mul_ite]
        · simp [Tensor.restrict, Separation.shared, h, hy, hz,
            mul_ite]
      · simp [Tensor.restrict, Separation.shared, h, hy,
          mul_ite]

end Labels

/-- A two-sector label independent of the coordinate inside the sector. -/
def twoLabel : Y₀ ⊕ Y₁ → Fin 2
  | .inl _ => 0
  | .inr _ => 1

/-- Both branches now use the same ambient last two legs. -/
def twoFamily (T : Tensor Coeff X Y₀ Z₀) (S : Tensor Coeff X Y₁ Z₁) :
    Fin 2 → Tensor Coeff X (Y₀ ⊕ Y₁) (Z₀ ⊕ Z₁) :=
  ![padLeft T, padRight S]

theorem twoFamily_eq_maskedFamily
    (T : Tensor Coeff X Y₀ Z₀) (S : Tensor Coeff X Y₁ Z₁) :
    twoFamily T S = maskedFamily twoLabel twoLabel (sharedTwo T S) := by
  funext h x y z
  fin_cases h <;> cases y <;> cases z <;>
    simp [twoFamily, maskedFamily, twoLabel, sharedTwo, padLeft, padRight]

theorem ofTensor_shared_twoFamily
    [Fintype X] [Fintype Y₀] [Fintype Z₀] [Fintype Y₁] [Fintype Z₁]
    (T : Tensor Coeff X Y₀ Z₀) (S : Tensor Coeff X Y₁ Z₁) :
    TensorClass.ofTensor (Separation.shared (twoFamily T S)) =
      TensorClass.ofTensor (sharedTwo T S) := by
  rw [twoFamily_eq_maskedFamily]
  apply ofTensor_shared_maskedFamily
  intro x y z h
  cases y <;> cases z <;> simp_all [sharedTwo, twoLabel]

theorem ofTensor_twoFamily
    [Fintype X] [Fintype Y₀] [Fintype Z₀] [Fintype Y₁] [Fintype Z₁]
    (T : Tensor Coeff X Y₀ Z₀) (S : Tensor Coeff X Y₁ Z₁) (h : Fin 2) :
    TensorClass.ofTensor (twoFamily T S h) =
      ![TensorClass.ofTensor T, TensorClass.ofTensor S] h := by
  fin_cases h <;> simp [twoFamily, ofTensor_padLeft, ofTensor_padRight]

/-- Three heterogeneous branches, still sharing one first leg. -/
def sharedThree (T : Tensor Coeff X Y₀ Z₀) (S : Tensor Coeff X Y₁ Z₁)
    (U : Tensor Coeff X Y₂ Z₂) :
    Tensor Coeff X (Y₀ ⊕ (Y₁ ⊕ Y₂)) (Z₀ ⊕ (Z₁ ⊕ Z₂)) :=
  sharedTwo T (sharedTwo S U)

def threeLabel : Y₀ ⊕ (Y₁ ⊕ Y₂) → Fin 3
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

/-- The three padded branches used by the uniform tag theorem. -/
def threeFamily (T : Tensor Coeff X Y₀ Z₀) (S : Tensor Coeff X Y₁ Z₁)
    (U : Tensor Coeff X Y₂ Z₂) :
    Fin 3 → Tensor Coeff X (Y₀ ⊕ (Y₁ ⊕ Y₂)) (Z₀ ⊕ (Z₁ ⊕ Z₂)) :=
  ![padLeft T, padRight (padLeft S), padRight (padRight U)]

theorem threeFamily_eq_maskedFamily
    (T : Tensor Coeff X Y₀ Z₀) (S : Tensor Coeff X Y₁ Z₁)
    (U : Tensor Coeff X Y₂ Z₂) :
    threeFamily T S U = maskedFamily threeLabel threeLabel (sharedThree T S U) := by
  funext h x y z
  fin_cases h <;> rcases y with y | (y | y) <;> rcases z with z | (z | z) <;>
    simp [threeFamily, maskedFamily, threeLabel, sharedThree, sharedTwo, padLeft, padRight]

theorem ofTensor_shared_threeFamily
    [Fintype X] [Fintype Y₀] [Fintype Z₀] [Fintype Y₁] [Fintype Z₁]
    [Fintype Y₂] [Fintype Z₂]
    (T : Tensor Coeff X Y₀ Z₀) (S : Tensor Coeff X Y₁ Z₁)
    (U : Tensor Coeff X Y₂ Z₂) :
    TensorClass.ofTensor (Separation.shared (threeFamily T S U)) =
      TensorClass.ofTensor (sharedThree T S U) := by
  rw [threeFamily_eq_maskedFamily]
  apply ofTensor_shared_maskedFamily
  intro x y z h
  rcases y with y | (y | y) <;> rcases z with z | (z | z) <;>
    simp_all [sharedThree, sharedTwo, threeLabel]

theorem ofTensor_threeFamily
    [Fintype X] [Fintype Y₀] [Fintype Z₀] [Fintype Y₁] [Fintype Z₁]
    [Fintype Y₂] [Fintype Z₂]
    (T : Tensor Coeff X Y₀ Z₀) (S : Tensor Coeff X Y₁ Z₁)
    (U : Tensor Coeff X Y₂ Z₂) (h : Fin 3) :
    TensorClass.ofTensor (threeFamily T S U h) =
      ![TensorClass.ofTensor T, TensorClass.ofTensor S, TensorClass.ofTensor U] h := by
  fin_cases h <;> simp [threeFamily, ofTensor_padLeft, ofTensor_padRight]

/-- The middle polynomial branch keeps its original first-leg reversal. -/
def triplingMiddleTensor (a h : ℕ) :
    Tensor Coeff (Fin a) (Fin (a + h - 1)) (Fin h) :=
  fun x k j => polynomialTensor a h (triplingReverse x) j k

/-- The actual polynomial sector assembly is exactly a heterogeneous shared
tensor. In particular all six mismatched sector blocks remain zero. -/
theorem triplingSectorTensor_eq_sharedThree (a h : ℕ) :
    triplingSectorTensor a h = sharedThree (polynomialTensor a h)
      (triplingMiddleTensor a h) (polynomialTensor a h) := by
  funext x y z
  rcases y with y | (y | y) <;> rcases z with z | (z | z) <;> rfl

/-- This is the exact uniform-tag input representing the three-sector
polynomial degeneration, with a literal common first-input space. -/
theorem ofTensor_tripling_uniform (a h : ℕ) :
    TensorClass.ofTensor (Separation.shared
      (threeFamily (polynomialTensor a h) (triplingMiddleTensor a h)
        (polynomialTensor a h))) = TensorClass.ofTensor (triplingSectorTensor a h) := by
  rw [ofTensor_shared_threeFamily, triplingSectorTensor_eq_sharedThree]

end Unification.OmegaNetworks.Circuit.Upper.TagHeterogeneous

open Unification.OmegaNetworks.Circuit Unification.OmegaNetworks.States

noncomputable section

/-!
# Positivity and rank bounds for polynomial character values

The constant input monomials witness nonvanishing.  The upper bound uses the
actual evaluation/interpolation rank decomposition of ordinary convolution.
-/

open Unification.OmegaNetworks.Triples

namespace Unification.OmegaNetworks.Circuit.Upper

theorem polynomialTensor_ne_zero {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    polynomialTensor a b ≠ 0 := by
  intro heq
  let i : Fin a := ⟨0, by omega⟩
  let j : Fin b := ⟨0, by omega⟩
  let k : Fin (a + b - 1) := ⟨0, by omega⟩
  have h := congrFun (congrFun (congrFun heq i) j) k
  norm_num [polynomialTensor, i, j, k] at h

namespace TensorClass

theorem Character.polynomial_value_pos (f : Character) (a b : ℕ)
    (ha : 1 ≤ a) (hb : 1 ≤ b) :
    0 < (f (ofTensor (polynomialTensor a b)) : ℝ) := by
  have h := f.one_le_of_tensor_ne_zero _ (polynomialTensor_ne_zero ha hb)
  have hr : (1 : ℝ) ≤ f (ofTensor (polynomialTensor a b)) := by exact_mod_cast h
  linarith

theorem Character.polynomial_value_le (f : Character) (a b : ℕ)
    (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (f (ofTensor (polynomialTensor a b)) : ℝ) ≤ (a : ℝ) + (b : ℝ) - 1 := by
  have hRank : rank (ofTensor (polynomialTensor a b)) ≤ a + b - 1 := by
    rw [rank_ofTensor]
    exact (CoefficientTensor.rank_le_iff _ _).mpr (polynomialTensor_rankAtMost a b)
  have hnn : f (ofTensor (polynomialTensor a b)) ≤ (a + b - 1 : ℕ) :=
    (f.le_rank _).trans (Nat.cast_le.mpr hRank)
  have hr : (f (ofTensor (polynomialTensor a b)) : ℝ) ≤ ((a + b - 1 : ℕ) : ℝ) := by
    exact_mod_cast hnn
  have hab : 1 ≤ a + b := by omega
  simpa only [Nat.cast_sub hab, Nat.cast_add, Nat.cast_one] using hr

end TensorClass
end Unification.OmegaNetworks.Circuit.Upper

open Unification.OmegaNetworks.Circuit Unification.OmegaNetworks.States

/-!
# Polynomial branches in the heterogeneous tag construction

The determinant branches retain their actual output coordinates. Finite
coordinate equivalences identify their classes with polynomial multiplication.
The middle tripling branch is a last-two-leg swap followed by the stated
invertible reversal of the shared first coordinate.
-/

noncomputable section

open Unification.OmegaNetworks.Triples

namespace Unification.OmegaNetworks.Circuit.Upper.TagHeterogeneous

/-- The larger retained branch of the determinant filtration. -/
def determinantQuotientTensor (a b : ℕ) :
    Tensor Coeff (Fin (a + 1)) (Fin (b + 3)) (Fin (a + b + 3)) :=
  fun i j k => if i.val + j.val = k.val then 1 else 0

/-- The smaller retained branch of the determinant filtration. -/
def determinantKernelTensor (a b : ℕ) :
    Tensor Coeff (Fin (a + 1)) (Fin (b + 1)) (Fin (a + b + 1)) :=
  fun i j k => if i.val + j.val = k.val then 1 else 0

theorem determinantGradedTensor_eq_sharedTwo (a b : ℕ) :
    determinantGradedTensor a b =
      sharedTwo (determinantQuotientTensor a b) (determinantKernelTensor a b) := by
  funext i j k
  cases j <;> cases k <;> rfl

theorem ofTensor_determinantQuotient (a b : ℕ) :
    TensorClass.ofTensor (determinantQuotientTensor a b) =
      TensorClass.ofTensor (polynomialTensor (a + 1) (b + 3)) := by
  let e : Fin (a + b + 3) ≃ Fin (a + 1 + (b + 3) - 1) := finCongr (by omega)
  have heq : determinantQuotientTensor a b =
      Tensor.pullback (Equiv.refl _) (Equiv.refl _) e
        (polynomialTensor (a + 1) (b + 3)) := by
    funext i j k
    rfl
  rw [heq]
  exact TensorClass.ofTensor_pullback_equiv _ _ _ _

theorem ofTensor_determinantKernel (a b : ℕ) :
    TensorClass.ofTensor (determinantKernelTensor a b) =
      TensorClass.ofTensor (polynomialTensor (a + 1) (b + 1)) := by
  let e : Fin (a + b + 1) ≃ Fin (a + 1 + (b + 1) - 1) := finCongr (by omega)
  have heq : determinantKernelTensor a b =
      Tensor.pullback (Equiv.refl _) (Equiv.refl _) e
        (polynomialTensor (a + 1) (b + 1)) := by
    funext i j k
    rfl
  rw [heq]
  exact TensorClass.ofTensor_pullback_equiv _ _ _ _

/-- The uniform separation input is the whole graded determinant tensor. -/
theorem ofTensor_determinant_uniform (a b : ℕ) :
    TensorClass.ofTensor (Separation.shared
      (twoFamily (determinantQuotientTensor a b) (determinantKernelTensor a b))) =
      TensorClass.ofTensor (determinantGradedTensor a b) := by
  rw [ofTensor_shared_twoFamily, determinantGradedTensor_eq_sharedTwo]

/-- Both original polynomial branches survive zero padding exactly. -/
theorem ofTensor_determinant_family (a b : ℕ) (j : Fin 2) :
    TensorClass.ofTensor
      (twoFamily (determinantQuotientTensor a b) (determinantKernelTensor a b) j) =
      ![TensorClass.ofTensor (polynomialTensor (a + 1) (b + 3)),
        TensorClass.ofTensor (polynomialTensor (a + 1) (b + 1))] j := by
  rw [ofTensor_twoFamily, ofTensor_determinantQuotient, ofTensor_determinantKernel]

/-- This reversal is an actual equivalence, including the empty finite type. -/
def triplingReverseEquiv (a : ℕ) : Fin a ≃ Fin a where
  toFun := triplingReverse
  invFun := triplingReverse
  left_inv := triplingReverse_involutive
  right_inv := triplingReverse_involutive

/-- The middle branch is evaluated using the permuted character. Its
first-coordinate reversal is removed only by an invertible local map. -/
theorem ofTensor_triplingMiddle (a h : ℕ) :
    TensorClass.ofTensor (triplingMiddleTensor a h) =
      TensorClass.swapYZ (TensorClass.ofTensor (polynomialTensor a h)) := by
  have heq : triplingMiddleTensor a h =
      Tensor.pullback (triplingReverseEquiv a) (Equiv.refl _) (Equiv.refl _)
        (CoefficientTensor.swapYZ (polynomialTensor a h)) := rfl
  rw [heq, TensorClass.ofTensor_pullback_equiv, TensorClass.swapYZ_ofTensor]

theorem ofTensor_tripling_family (a h : ℕ) (j : Fin 3) :
    TensorClass.ofTensor
      (threeFamily (polynomialTensor a h) (triplingMiddleTensor a h)
        (polynomialTensor a h) j) =
      ![TensorClass.ofTensor (polynomialTensor a h),
        TensorClass.swapYZ (TensorClass.ofTensor (polynomialTensor a h)),
        TensorClass.ofTensor (polynomialTensor a h)] j := by
  rw [ofTensor_threeFamily, ofTensor_triplingMiddle]

/-- Positivity for every padded determinant branch follows from the already
established positive polynomial character values. -/
theorem determinant_family_value_pos (f : TensorClass.Character) (a b : ℕ) (j : Fin 2) :
    0 < (f (TensorClass.ofTensor
      (twoFamily (determinantQuotientTensor a b) (determinantKernelTensor a b) j)) : ℝ) := by
  rw [ofTensor_determinant_family]
  fin_cases j <;> simp only
  · exact f.polynomial_value_pos _ _ (by omega) (by omega)
  · exact f.polynomial_value_pos _ _ (by omega) (by omega)

/-- The positive middle value uses the actual permuted character. -/
theorem tripling_middle_value_pos (f : TensorClass.Character) (a h : ℕ)
    (ha : 1 ≤ a) (hh : 1 ≤ h) :
    0 < (f (TensorClass.ofTensor (triplingMiddleTensor a h)) : ℝ) := by
  rw [ofTensor_triplingMiddle]
  have hp := (f.permuted 2).polynomial_value_pos a h ha hh
  simpa [TensorClass.Character.permuted_apply, TensorClass.permute,
    TensorClass.permuteHom, TensorClass.swapYZHom] using hp

/-- These strict positive values are the hypotheses of the uniform tag
inequality, including the padded and reversed middle branch. -/
theorem tripling_family_value_pos (f : TensorClass.Character) (a h : ℕ)
    (ha : 1 ≤ a) (hh : 1 ≤ h) (j : Fin 3) :
    0 < (f (TensorClass.ofTensor
      (threeFamily (polynomialTensor a h) (triplingMiddleTensor a h)
        (polynomialTensor a h) j)) : ℝ) := by
  rw [ofTensor_threeFamily]
  fin_cases j <;> simp only
  · exact f.polynomial_value_pos _ _ ha hh
  · exact tripling_middle_value_pos f a h ha hh
  · exact f.polynomial_value_pos _ _ ha hh

end Unification.OmegaNetworks.Circuit.Upper.TagHeterogeneous

/-!
# The weighted growth bound for actual tensor characters

Use the optimized tag inequality on the determinant and tripling
degenerations for each leg permutation separately.
-/

noncomputable section
namespace Unification.OmegaNetworks.Circuit.Rectangle
open Upper Upper.TensorClass Upper.TagHeterogeneous

private def poly (f : Character) (m n : ℕ) : ℝ :=
  f (ofTensor (polynomialTensor (m + 1) (n + 1)))

private theorem poly_pos (f : Character) (m n : ℕ) : 0 < poly f m n :=
  f.polynomial_value_pos _ _ (by omega) (by omega)

private theorem root_le {a b p : ℝ} (hp : 0 < p) (ha : 0 ≤ a) (h : a ^ p ≤ b) :
    a ≤ b ^ (1 / p) := by
  have ht := Real.rpow_le_rpow (Real.rpow_nonneg ha p) h (by positivity : 0 ≤ 1 / p)
  rwa [← Real.rpow_mul ha, mul_one_div_cancel hp.ne', Real.rpow_one] at ht

private theorem concave (f : Character) (hp : 0 < f.pX) (m n : ℕ) :
    poly f m (n + 2) ^ (1 / f.pX) + poly f m n ^ (1 / f.pX) ≤
      2 * poly f m (n + 1) ^ (1 / f.pX) := by
  have h := f.shared_tag_optimized_of_pos (by decide : 0 < 2) _
    (determinant_family_value_pos f m n) hp
  rw [ofTensor_determinant_uniform] at h
  have ht := h.trans (f.determinant_graded_le m n)
  simp only [ofTensor_determinant_family, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one] at ht
  change (poly f m (n + 2) ^ (1 / f.pX) + poly f m n ^ (1 / f.pX)) ^ f.pX ≤
    (2 : ℝ) ^ f.pX * poly f m (n + 1) at ht
  have h₁ := poly_pos f m n
  have h₂ := poly_pos f m (n + 2)
  have he := root_le hp (by positivity) ht
  rwa [Real.mul_rpow (by positivity) (poly_pos f _ _).le, ← Real.rpow_mul (by norm_num),
    mul_one_div_cancel hp.ne', Real.rpow_one] at he

theorem poly_row (f : Character) (hp : 0 < f.pX) (m : ℕ) :
    Row (fun n => poly f m n ^ (1 / f.pX))
      (fun n => (f (swapYZ (ofTensor (polynomialTensor (m + 1) (n + 1)))) : ℝ) ^ (1 / f.pX)) m := by
  refine ⟨fun n => Real.rpow_pos_of_pos (poly_pos f _ _) _, ?_, ?_⟩
  · apply antitone_nat_of_succ_le
    intro n
    simp only [States.rowDifference, Nat.add_assoc, Nat.reduceAdd]
    linarith only [concave f hp m n]
  · intro n
    have h := f.shared_tag_optimized_of_pos (by decide : 0 < 3) _
      (tripling_family_value_pos f (m + 1) (n + 1) (by omega) (by omega)) hp
    rw [ofTensor_tripling_uniform] at h
    have ht := h.trans (f.tripling_graded_le (m + 1) (n + 1) (by omega) (by omega))
    simp only [ofTensor_tripling_family, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at ht
    rw [show 3 * (n + 1) + (m + 1) - 1 = (3 * n + m + 2) + 1 by omega] at ht
    have he := root_le hp (by positivity) ht
    unfold poly
    linarith only [he]

private def price (f : Character) (i : Fin 6) (m n : ℕ) : ℝ :=
  Real.log (poly (f.permuted i) m n)

private theorem price_bound (f : Character) (i : Fin 6) : LogBound (price f i) := by
  intro m n
  apply Real.log_le_log (poly_pos _ _ _)
  have h := (f.permuted i).polynomial_value_le (m + 1) (n + 1) (by omega) (by omega)
  push_cast at h
  unfold poly
  linarith

private theorem price_swap (f : Character) (i : Fin 6) :
    Function.swap (price f i) = price f (permuteSwapXY i) := by
  funext m n
  unfold Function.swap price poly
  rw [← swapXY_polynomialTensor (m + 1) (n + 1), f.permuted_swapXY]

private theorem paired_prices (f : Character) (i j : Fin 6) {d : ℝ}
    (hd : 0 < d) (hi : (f.permuted i).pX = d) (hj : (f.permuted j).pX = d)
    (hij : permuteSwapYZ i = j) (hji : permuteSwapYZ j = i) :
    Increments (price f i) (price f j) d := by
  apply increments_of_rows hd (poly_pos _) (poly_pos _)
  · intro m
    have h := poly_row (f.permuted i) (hi.symm ▸ hd) m
    simp only [hi, f.permuted_swapYZ, hij] at h
    exact h
  · intro m
    have h := poly_row (f.permuted j) (hj.symm ▸ hd) m
    simp only [hj, f.permuted_swapYZ, hji] at h
    exact h

theorem character_bound (f : Character) (A B C : ℕ) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) :
    4 * (f.pX * B * C + f.pY * A * C + f.pZ * A * B) ≤ ((A : ℝ) + B + C) ^ 2 := by
  have h (x : ℝ) (hx : x ≤ 1) (i j : ℕ) : x * i * j ≤ (i : ℝ) * j :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (by positivity) hx) (by positivity)
  have h₁ := h _ f.pX_le_one B C
  have h₂ := h _ f.pY_le_one A C
  have h₃ := h _ f.pZ_le_one A B
  rcases eq_or_lt_of_le f.pX_nonneg with hx | hx
  · rw [← hx]
    linarith only [h₂, h₃, sq_nonneg ((A : ℝ) - B - C)]
  rcases eq_or_lt_of_le f.pY_nonneg with hy | hy
  · rw [← hy]
    linarith only [h₁, h₃, sq_nonneg ((B : ℝ) - A - C)]
  rcases eq_or_lt_of_le f.pZ_nonneg with hz | hz
  · rw [← hz]
    linarith only [h₁, h₂, sq_nonneg ((C : ℝ) - A - B)]
  refine weighted_growth hx.le hy.le hz.le ?_ ?_ ?_
    (price_bound f 0) (price_bound f 2) (price_bound f 3) hA hB hC
  · exact paired_prices f 0 2 hx (by rw [f.permuted_pX]; rfl) (by rw [f.permuted_pX]; rfl)
      rfl rfl
  · rw [price_swap]
    exact paired_prices f 1 3 hy (by rw [f.permuted_pX]; rfl) (by rw [f.permuted_pX]; rfl)
      rfl rfl
  · rw [price_swap, price_swap]
    exact paired_prices f 4 5 hz (by rw [f.permuted_pX]; rfl) (by rw [f.permuted_pX]; rfl)
      rfl rfl

end Unification.OmegaNetworks.Circuit.Rectangle

/-! # Interpreting the three-leg tensor semiring on labelled sites -/

noncomputable section
namespace Unification.OmegaNetworks.Circuit.Rectangle.Profile
open Upper Compression.Spectral

local notation "CT" => Unification.OmegaNetworks.Triples.Tensor
variable {X Y Z U V W : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V] [Fintype W]

private theorem restricts {A : CT Coeff X Y Z} {B : CT Coeff U V W}
    (h : CoefficientTensor.Restricts A B) : (triple A).Restricts (triple B) := by
  obtain ⟨a, b, c, rfl⟩ := h
  exact restricts_triple _ _ a b c fun _ _ _ => rfl

private def interp : TensorClass → Tensor Coeff Site :=
  Quotient.lift (fun A : TensorRep => Tensor.ofRaw (triple A.coeff))
    (fun _ _ h => Tensor.ofRaw_eq ⟨restricts h.1, restricts h.2⟩)

private theorem interp_tensor (T : CT Coeff X Y Z) :
    interp (TensorClass.ofTensor T) = Tensor.ofRaw (triple T) :=
  Tensor.ofRaw_eq ⟨restricts (TensorRep.ofTensor_restricts T), restricts (TensorRep.restricts_ofTensor T)⟩

private theorem read_mul (A B : Raw Coeff Site) :
    read (A * B) = Unification.OmegaNetworks.Triples.Tensor.product (read A) (read B) := by
  funext x y z
  rw [read, Raw.coeff_mul]
  unfold Unification.OmegaNetworks.Triples.Tensor.product read
  congr 2 <;> funext s <;> rcases s with _ | (_ | _) <;> rfl

private theorem read_add (A B : Raw Coeff Site) :
    read (A + B) = CoefficientTensor.blockSum (read A) (read B) := by
  funext x y z
  rw [read_apply]
  change (∑ i : A.term ⊕ B.term, (A + B).factor i (some false) x *
    (A + B).factor i (some true) y * (A + B).factor i none z) = _
  have h₁ (l : A.term) s (u : A.leg s ⊕ B.leg s) :
      (A + B).factor (.inl l) s u = Sum.elim (A.factor l s) (fun _ => 0) u := rfl
  have h₂ (l : B.term) s (u : A.leg s ⊕ B.leg s) :
      (A + B).factor (.inr l) s u = Sum.elim (fun _ => 0) (B.factor l s) u := rfl
  rw [Fintype.sum_sum_type]
  change A.leg (some false) ⊕ B.leg (some false) at x
  change A.leg (some true) ⊕ B.leg (some true) at y
  change A.leg none ⊕ B.leg none at z
  rcases x with x | x <;> rcases y with y | y <;> rcases z with z | z <;>
    simp [h₁, h₂, CoefficientTensor.blockSum, read_apply]

def interpret : TensorClass →+* Tensor Coeff Site where
  toFun := interp
  map_zero' := by
    change interp (TensorClass.ofTensor TensorClass.emptyTensor) = 0
    rw [interp_tensor, Tensor.ofRaw_eq_zero]
    exact fun x => Empty.elim (x none)
  map_one' := by
    change interp (TensorClass.ofTensor TensorClass.unitTensor) = Tensor.ofRaw 1
    rw [interp_tensor, ← triple_read (1 : Raw Coeff Site)]
    have he : read (1 : Raw Coeff Site) = TensorClass.unitTensor := by
      funext x y z
      change (∑ _ : Unit, ∏ _ : Site, (1 : Coeff)) = 1
      simp
    rw [he]
  map_mul' X Y := by
    refine Quotient.inductionOn₂ X Y fun A B => ?_
    change interp (TensorClass.ofTensor (Unification.OmegaNetworks.Triples.Tensor.product A.coeff B.coeff)) =
      Tensor.ofRaw (triple A.coeff * triple B.coeff)
    rw [interp_tensor, ← triple_read (triple A.coeff * triple B.coeff), read_mul,
      read_triple, read_triple]
    rfl
  map_add' X Y := by
    refine Quotient.inductionOn₂ X Y fun A B => ?_
    change interp (TensorClass.ofTensor (CoefficientTensor.blockSum A.coeff B.coeff)) =
      Tensor.ofRaw (triple A.coeff + triple B.coeff)
    rw [interp_tensor, ← triple_read (triple A.coeff + triple B.coeff), read_add,
      read_triple, read_triple]
    rfl

theorem interpret_tensor (T : CT Coeff X Y Z) :
    interpret (TensorClass.ofTensor T) = Tensor.ofRaw (triple T) := interp_tensor T

theorem interpret_mono : Monotone interpret :=
  fun X Y => Quotient.inductionOn₂ X Y fun _ _ h => restricts h

end Unification.OmegaNetworks.Circuit.Rectangle.Profile
end

/-! # Determinant and tripling for spectral points on labelled sites -/

noncomputable section
namespace Unification.OmegaNetworks.Circuit.Rectangle.Profile
open Upper Upper.TensorClass Compression.Spectral

private theorem interpret_dot :
    interpret (dotX 2) = Tensor.wire Coeff (some true) none 2 := by
  let W := Raw.wire Coeff (some true) none 2
  let T (x y z : Fin 2) : Coeff := if x = 0 ∧ y = z then 1 else 0
  have he : read W = T := by
    funext x y z
    change Fin 2 at x y z
    refine (read_apply W x y z).trans ?_
    change (∑ i : Fin 2, (if x = 0 then (1 : Coeff) else 0) *
      (if y = i then 1 else 0) * (if z = i then 1 else 0)) = T x y z
    by_cases he : x = 0 <;> simp [T, he, mul_ite]
  rw [dotX, interpret_tensor]
  change _ = Tensor.ofRaw W
  rw [← triple_read W, he]
  change Tensor.ofRaw (triple (CoefficientTensor.dotXCoeff 2)) = Tensor.ofRaw (triple T)
  let δ (x y : Fin 2) : Coeff := if x = y then 1 else 0
  apply Tensor.ofRaw_eq
  constructor
  · refine restricts_triple _ _ (fun x _ => δ x 0) δ δ fun x y z => ?_
    fin_cases x <;> fin_cases y <;> fin_cases z <;> simp [δ, T, CoefficientTensor.dotXCoeff]
  · refine restricts_triple _ _ (fun _ x => δ x 0) δ δ fun x y z => ?_
    fin_cases y <;> fin_cases z <;> simp [δ, T, CoefficientTensor.dotXCoeff, Fin.sum_univ_two]

theorem coeff_binary : BinaryLaw Coeff := by
  intro f hf p hp he m
  let g : Character := ⟨f.comp interpret, hf.comp interpret_mono⟩
  have hg : g.pX = p := by
    apply (Real.rpow_right_inj (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)).mp
    have hd := g.dotXValue_eq_rpow 2 (by decide)
    change (f (interpret (dotX 2)) : ℝ) = (2 : ℝ) ^ g.pX at hd
    rw [interpret_dot, he] at hd
    exact hd.symm
  have h := poly_row g (hg.symm ▸ hp) m
  rw [hg] at h
  change Row (fun n => (f (interpret (ofTensor (polynomialTensor (m + 1) (n + 1)))) : ℝ) ^ (1 / p))
    (fun n => (f (interpret (swapYZ (ofTensor (polynomialTensor (m + 1) (n + 1))))) : ℝ) ^ (1 / p)) m at h
  simp only [swapYZ_ofTensor, interpret_tensor] at h
  exact h

end Unification.OmegaNetworks.Circuit.Rectangle.Profile
end
