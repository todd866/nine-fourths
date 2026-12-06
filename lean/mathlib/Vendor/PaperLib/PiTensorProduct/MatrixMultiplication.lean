/-
Copyright (c) 2026 Google LLC / The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Adapted from Google DeepMind `formal-papers` (`PaperLib`): `PaperLib/LinearAlgebra/PiTensorProduct/MatrixMultiplication.lean`.
Modifications: stripped `module`/`public` syntax and prefixed namespace under `Vendor.PaperLib`.
-/

import Vendor.PaperLib.PiTensorProduct.AsymptoticRank
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Matrix Multiplication Tensors, Exponent `ω`, and Schönhage's Asymptotic Sum Inequality

This module defines the coordinate matrix multiplication tensor
`PaperLib.PiTensorProduct.matMulTensor` (`⟨a, b, c⟩`), characterizes its coordinate rank `triRank`
via bilinear decompositions of rectangular matrix multiplication, defines the matrix multiplication
exponent `PaperLib.PiTensorProduct.matMulExp` (`ω`), proves `2 ≤ ω ≤ 3` and
`ω = logb q (asymptoticTriRank F ⟨q, q, q⟩)` for all `q ≥ 2`, establishes Schönhage's copy-sum
bound `M * N ^ ω ≤ asymptoticTriRank F (M ⊙ ⟨N, N, N⟩)`, and gives a complete proof of Schönhage's
Asymptotic Sum Inequality (`schonhage_asymptotic_sum_inequality`) under standard Lean axioms.

## Main definitions

* `PaperLib.PiTensorProduct.matMulTensor`: coordinate `(a, b, c)` matrix multiplication 3-tensor.
* `PaperLib.PiTensorProduct.matMulExp`: matrix multiplication exponent `ω` over a field `F`.

## Main results

* `PaperLib.PiTensorProduct.hasTriRankAtMost_matMulTensor_iff_exists_bilinear_decomp`,
  `PaperLib.PiTensorProduct.triRank_matMulTensor_le`: equivalence between coordinate tensor rank of
  `matMulTensor R a b c` and `r`-term bilinear algorithms for `(a, b, c)` matrix multiplication,
  together with the schoolbook `a * b * c` rank upper bound.
* `PaperLib.PiTensorProduct.triIso_matMulTensor_triRotate`,
  `PaperLib.PiTensorProduct.triIso_matMulTensor_triKron`,
  `PaperLib.PiTensorProduct.triIso_matMulTensor_triTensorPow`,
  `PaperLib.PiTensorProduct.triRestrictsTo_matMulTensor_of_le`,
  `PaperLib.PiTensorProduct.mul_le_triRank_matMulTensor`: rotation, Kronecker product and power,
  size-monotonicity restriction, and flattening lower bounds.
* `PaperLib.PiTensorProduct.matMulExp_eq_logb_asymptoticTriRank`,
  `PaperLib.PiTensorProduct.two_le_matMulExp`, `PaperLib.PiTensorProduct.matMulExp_le_three`,
  `PaperLib.PiTensorProduct.rpow_matMulExp_le_triRank`,
  `PaperLib.PiTensorProduct.rpow_matMulExp_le_asymptoticTriRank`,
  `PaperLib.PiTensorProduct.mul_rpow_matMulExp_le_asymptoticTriRank_triCopySum`: characterizations
  of `ω` and copy-sum lower bounds.
* `PaperLib.PiTensorProduct.matMulExp_le_three_mul_of_sum_rpow_eq`,
  `PaperLib.PiTensorProduct.schonhage_asymptotic_sum_inequality`: Schönhage's Asymptotic Sum
  Inequality.

## References

* A. Schönhage, *Partial and total matrix multiplication*, SIAM J. Comput. **10** (1981), no. 3,
  434–455 (`doi:10.1137/0210032`).
* V. Strassen, *Relative bilinear complexity and matrix multiplication*, J. Reine Angew. Math.
  **375/376** (1987), 406–443 (`doi:10.1515/crll.1987.375-376.406`).
* P. Bürgisser, M. Clausen, and M. A. Shokrollahi, *Algebraic Complexity Theory*, Grundlehren der
  mathematischen Wissenschaften, vol. 315, Springer, 1997, Ch. 15 (ISBN 978-3-540-60582-9).
-/


open Filter Topology

namespace Vendor.PaperLib.PiTensorProduct

/-! ### Coordinate matrix multiplication tensors -/

section MatMulTensor

/-- The `(a, b, c)` matrix multiplication coordinate 3-tensor `⟨a, b, c⟩` over
`(Fin a × Fin b) × (Fin b × Fin c) × (Fin c × Fin a) → R`. -/
def matMulTensor (R : Type*) [Zero R] [One R] (a b c : ℕ) :
    (Fin a × Fin b) × (Fin b × Fin c) × (Fin c × Fin a) → R :=
  fun p ↦ if p.1.2 = p.2.1.1 ∧ p.2.1.2 = p.2.2.1 ∧ p.2.2.2 = p.1.1 then 1 else 0

@[simp]
theorem matMulTensor_apply (R : Type*) [Zero R] [One R] (a b c : ℕ)
    (i : Fin a) (j j' : Fin b) (k k' : Fin c) (i' : Fin a) :
    matMulTensor R a b c ((i, j), (j', k), (k', i')) =
      if j = j' ∧ k = k' ∧ i' = i then (1 : R) else 0 := by rfl

private def stdMat (R : Type*) [Zero R] [One R] (m n : ℕ) (i : Fin m) (j : Fin n) :
    Matrix (Fin m) (Fin n) R :=
  Matrix.of fun i' j' ↦ if i' = i ∧ j' = j then 1 else 0

private lemma stdMat_mul_apply (R : Type*) [Semiring R] (a b c : ℕ)
    (i i' : Fin a) (j j' : Fin b) (k k' : Fin c) :
    (stdMat R a b i j * stdMat R b c j' k) i' k' =
      matMulTensor R a b c ((i, j), (j', k), (k', i')) := by
  rw [Matrix.mul_apply, matMulTensor_apply]
  dsimp only [stdMat, Matrix.of_apply]
  by_cases hjj : j = j'
  · subst hjj
    rw [Finset.sum_eq_single j]
    · simp only [and_true, ite_mul, one_mul, zero_mul]
      by_cases hkk : k = k' <;> by_cases hii : i' = i <;>
        simp [hkk, hii, eq_comm]
    · intro m _ hm
      simp [hm]
    · intro hm
      exact absurd (Finset.mem_univ j) hm
  · rw [Finset.sum_eq_zero]
    · simp [hjj]
    · intro m _
      split_ifs with h1 h2
      · exact absurd (h1.2.symm.trans h2.1) hjj
      · exact mul_zero _
      · exact zero_mul _
      · exact zero_mul _

/-- Equivalence between `HasTriRankAtMost R r (matMulTensor R a b c)` and the existence of an
`r`-multiplication bilinear algorithm computing `(a, b, c)` matrix multiplication. -/
theorem hasTriRankAtMost_matMulTensor_iff_exists_bilinear_decomp (R : Type*) [CommSemiring R]
    (a b c r : ℕ) :
    HasTriRankAtMost R r (matMulTensor R a b c) ↔
      ∃ (U : Fin r → Matrix (Fin a) (Fin b) R →ₗ[R] R)
        (V : Fin r → Matrix (Fin b) (Fin c) R →ₗ[R] R)
        (W : Fin r → Matrix (Fin a) (Fin c) R),
        ∀ (A : Matrix (Fin a) (Fin b) R) (B : Matrix (Fin b) (Fin c) R),
          A * B = ∑ t : Fin r, (U t A * V t B) • W t := by
  rw [hasTriRankAtMost_iff]
  constructor
  · rintro ⟨u, v, w, hT⟩
    refine ⟨fun t ↦ {
        toFun := fun A ↦ ∑ i : Fin a, ∑ j : Fin b, u t (i, j) * A i j
        map_add' := fun A₁ A₂ ↦ by
          simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun s A ↦ by
          simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring },
      fun t ↦ {
        toFun := fun B ↦ ∑ j : Fin b, ∑ k : Fin c, v t (j, k) * B j k
        map_add' := fun B₁ B₂ ↦ by
          simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun s B ↦ by
          simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring },
      fun t ↦ Matrix.of fun i k ↦ w t (k, i), fun A B ↦ ?_⟩
    ext i₀ k₀
    rw [Matrix.mul_apply, Matrix.sum_apply]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, LinearMap.coe_mk, AddHom.coe_mk]
    symm
    calc
      ∑ t : Fin r, (∑ i : Fin a, ∑ j : Fin b, u t (i, j) * A i j) *
          (∑ j' : Fin b, ∑ k : Fin c, v t (j', k) * B j' k) * w t (k₀, i₀)
          = ∑ t : Fin r, ∑ i : Fin a, ∑ j : Fin b, ∑ j' : Fin b, ∑ k : Fin c,
              A i j * B j' k * (u t (i, j) * v t (j', k) * w t (k₀, i₀)) := by
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j' _ ↦ ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ i : Fin a, ∑ j : Fin b, ∑ j' : Fin b, ∑ k : Fin c,
            A i j * B j' k * (∑ t : Fin r, u t (i, j) * v t (j', k) * w t (k₀, i₀)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j' _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum]
      _ = ∑ i : Fin a, ∑ j : Fin b, ∑ j' : Fin b, ∑ k : Fin c,
            A i j * B j' k * matMulTensor R a b c ((i, j), (j', k), (k₀, i₀)) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
            Finset.sum_congr rfl fun j' _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← hT (i, j) (j', k) (k₀, i₀)]
      _ = ∑ j : Fin b, A i₀ j * B j k₀ := by
          rw [Finset.sum_eq_single i₀]
          · refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_eq_single j]
            · rw [Finset.sum_eq_single k₀]
              · simp
              · intro k _ hk
                rw [matMulTensor_apply]
                exact mul_eq_zero_of_right _ (ite_eq_right_iff.mpr fun h ↦ absurd h.2.1 hk)
              · intro hk; exact absurd (Finset.mem_univ k₀) hk
            · intro j' _ hj'
              exact Finset.sum_eq_zero fun k _ ↦ by
                rw [matMulTensor_apply]
                exact mul_eq_zero_of_right _ (ite_eq_right_iff.mpr fun h ↦ absurd h.1 hj'.symm)
            · intro hj; exact absurd (Finset.mem_univ j) hj
          · intro i _ hi
            exact Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun j' _ ↦
              Finset.sum_eq_zero fun k _ ↦ by
                rw [matMulTensor_apply]
                exact mul_eq_zero_of_right _ (ite_eq_right_iff.mpr fun h ↦ absurd h.2.2.symm hi)
          · intro hi; exact absurd (Finset.mem_univ i₀) hi
  · rintro ⟨U, V, W, hUV⟩
    refine ⟨fun t p ↦ U t (stdMat R a b p.1 p.2),
      fun t q ↦ V t (stdMat R b c q.1 q.2),
      fun t s ↦ W t s.2 s.1, fun ⟨i, j⟩ ⟨j', k⟩ ⟨k', i'⟩ ↦ ?_⟩
    dsimp only
    have hmat := congrFun (congrFun (hUV (stdMat R a b i j) (stdMat R b c j' k)) i') k'
    rw [stdMat_mul_apply, Matrix.sum_apply] at hmat
    refine hmat.trans (Finset.sum_congr rfl fun t _ ↦ ?_)
    simp [Matrix.smul_apply, smul_eq_mul, mul_assoc]

/-- Trivial schoolbook rank upper bound `triRank R (matMulTensor R a b c) ≤ a * b * c`. -/
theorem triRank_matMulTensor_le (R : Type*) [Semiring R] (a b c : ℕ) :
    triRank R (matMulTensor R a b c) ≤ a * b * c := by
  let e : (Fin a × Fin b) × Fin c ≃ Fin (a * b * c) :=
    (finProdFinEquiv.prodCongr (Equiv.refl (Fin c))).trans finProdFinEquiv
  refine (triRank_le_iff R).mpr ((hasTriRankAtMost_iff R).mpr
    ⟨fun t p ↦ if p = (e.symm t).1 then 1 else 0,
     fun t q ↦ if q = ((e.symm t).1.2, (e.symm t).2) then 1 else 0,
     fun t s ↦ if s = ((e.symm t).2, (e.symm t).1.1) then 1 else 0,
     fun ⟨i, j⟩ ⟨j', k⟩ ⟨k', i'⟩ ↦ ?_⟩)
  dsimp only
  rw [Fintype.sum_equiv e.symm _
    (fun p : (Fin a × Fin b) × Fin c ↦
      ((if (i, j) = p.1 then (1 : R) else 0) *
        if (j', k) = (p.1.2, p.2) then 1 else 0) *
        if (k', i') = (p.2, p.1.1) then 1 else 0) (fun _ ↦ rfl),
    Fintype.sum_prod_type, Fintype.sum_prod_type, matMulTensor_apply]
  by_cases h : j = j' ∧ k = k' ∧ i' = i
  · rcases h with ⟨rfl, rfl, hii⟩
    subst i'
    rw [ite_eq_left ⟨rfl, rfl, rfl⟩, Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single k]
        · simp
        · intro k₀ _ hk₀; simp [hk₀.symm]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      · intro j₀ _ hj₀; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hj₀.symm]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · intro i₀ _ hi₀
      exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hi₀.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · rw [ite_eq_right h]
    symm
    refine Finset.sum_eq_zero fun i₀ _ ↦ Finset.sum_eq_zero fun j₀ _ ↦
      Finset.sum_eq_zero fun k₀ _ ↦ ?_
    split_ifs with h1 h2 h3
    · exfalso
      exact h ⟨(Prod.mk.inj h1).2.trans (Prod.mk.inj h2).1.symm,
        (Prod.mk.inj h2).2.trans (Prod.mk.inj h3).1.symm,
        (Prod.mk.inj h3).2.trans (Prod.mk.inj h1).1.symm⟩
    all_goals simp

/-- Cyclic rotation symmetry `⟨a, b, c⟩^r ≡ ⟨b, c, a⟩`. -/
theorem triIso_matMulTensor_triRotate (R : Type*) [Zero R] [One R] (a b c : ℕ) :
    TriIso (triRotate (matMulTensor R a b c)) (matMulTensor R b c a) :=
  triIso_iff.mpr ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _,
    fun ⟨j, j'⟩ ⟨k, k'⟩ ⟨i, i'⟩ ↦ by
      by_cases h₁ : j' = k <;> by_cases h₂ : k' = i <;> by_cases h₃ : i' = j <;>
        simp [triRotate_apply, h₁, h₂, h₃]⟩

private def kronMatEquiv (a₁ a₂ b₁ b₂ : ℕ) :
    (Fin a₁ × Fin b₁) × (Fin a₂ × Fin b₂) ≃ Fin (a₁ * a₂) × Fin (b₁ * b₂) :=
  (Equiv.prodProdProdComm (Fin a₁) (Fin b₁) (Fin a₂) (Fin b₂)).trans
    (finProdFinEquiv.prodCongr finProdFinEquiv)

/-- Kronecker product identity `⟨a₁, b₁, c₁⟩ ⊗ ⟨a₂, b₂, c₂⟩ ≡ ⟨a₁ * a₂, b₁ * b₂, c₁ * c₂⟩`. -/
theorem triIso_matMulTensor_triKron (R : Type*) [CommSemiring R]
    (a₁ b₁ c₁ a₂ b₂ c₂ : ℕ) :
    TriIso (triKron (matMulTensor R a₁ b₁ c₁) (matMulTensor R a₂ b₂ c₂))
      (matMulTensor R (a₁ * a₂) (b₁ * b₂) (c₁ * c₂)) := by
  refine triIso_iff.mpr ⟨kronMatEquiv a₁ a₂ b₁ b₂, kronMatEquiv b₁ b₂ c₁ c₂,
    kronMatEquiv c₁ c₂ a₁ a₂, fun ⟨⟨i₁, j₁⟩, ⟨i₂, j₂⟩⟩ ⟨⟨j₁', k₁⟩, ⟨j₂', k₂⟩⟩
      ⟨⟨k₁', i₁'⟩, ⟨k₂', i₂'⟩⟩ ↦ ?_⟩
  rw [triKron_apply, matMulTensor_apply, matMulTensor_apply]
  dsimp only [matMulTensor]
  by_cases h₁ : j₁ = j₁' ∧ k₁ = k₁' ∧ i₁' = i₁
  · by_cases h₂ : j₂ = j₂' ∧ k₂ = k₂' ∧ i₂' = i₂
    · rcases h₁ with ⟨rfl, rfl, rfl⟩
      rcases h₂ with ⟨rfl, rfl, rfl⟩
      have he1 : (kronMatEquiv a₁ a₂ b₁ b₂ ((i₁', j₁), (i₂', j₂))).2 =
          (kronMatEquiv b₁ b₂ c₁ c₂ ((j₁, k₁), (j₂, k₂))).1 := by
        simp [kronMatEquiv]
      have he2 : (kronMatEquiv b₁ b₂ c₁ c₂ ((j₁, k₁), (j₂, k₂))).2 =
          (kronMatEquiv c₁ c₂ a₁ a₂ ((k₁, i₁'), (k₂, i₂'))).1 := by
        simp [kronMatEquiv]
      have he3 : (kronMatEquiv c₁ c₂ a₁ a₂ ((k₁, i₁'), (k₂, i₂'))).2 =
          (kronMatEquiv a₁ a₂ b₁ b₂ ((i₁', j₁), (i₂', j₂))).1 := by
        simp [kronMatEquiv]
      simp [he1, he2, he3]
    · simp only [h₁, h₂, ↓reduceIte, mul_zero]
      refine (ite_eq_right_iff.mpr fun h ↦ False.elim (h₂ ?_)).symm
      exact ⟨(Prod.mk.inj (finProdFinEquiv.injective h.1)).2,
        (Prod.mk.inj (finProdFinEquiv.injective h.2.1)).2,
        (Prod.mk.inj (finProdFinEquiv.injective h.2.2)).2⟩
  · simp only [h₁, ↓reduceIte, zero_mul]
    refine (ite_eq_right_iff.mpr fun h ↦ False.elim (h₁ ?_)).symm
    exact ⟨(Prod.mk.inj (finProdFinEquiv.injective h.1)).1,
      (Prod.mk.inj (finProdFinEquiv.injective h.2.1)).1,
      (Prod.mk.inj (finProdFinEquiv.injective h.2.2)).1⟩

/-- Kronecker power identity `⟨a, b, c⟩^{\otimes n} ≡ ⟨a^n, b^n, c^n⟩`. -/
theorem triIso_matMulTensor_triTensorPow (R : Type*) [CommSemiring R] (a b c n : ℕ) :
    TriIso (triTensorPow (matMulTensor R a b c) n) (matMulTensor R (a ^ n) (b ^ n) (c ^ n)) := by
  induction n with
  | zero =>
    let e0 : ∀ x y : ℕ, (Fin 0 → Fin x × Fin y) ≃ Fin (x ^ 0) × Fin (y ^ 0) := fun x y ↦
      { toFun := fun _ ↦ (⟨0, by simp⟩, ⟨0, by simp⟩)
        invFun := fun _ ↦ Fin.elim0
        left_inv := fun f ↦ funext fun i ↦ i.elim0
        right_inv := fun p ↦ Prod.ext
          (Fin.ext (by
            have h := p.1.isLt; simp only [pow_zero, Nat.lt_one_iff] at h; exact h.symm))
          (Fin.ext (by
            have h := p.2.isLt; simp only [pow_zero, Nat.lt_one_iff] at h; exact h.symm)) }
    refine triIso_iff.mpr ⟨e0 a b, e0 b c, e0 c a, fun x y z ↦ ?_⟩
    have hx : e0 a b x = (⟨0, by simp⟩, ⟨0, by simp⟩) := rfl
    have hy : e0 b c y = (⟨0, by simp⟩, ⟨0, by simp⟩) := rfl
    have hz : e0 c a z = (⟨0, by simp⟩, ⟨0, by simp⟩) := rfl
    rw [triTensorPow_zero_apply, hx, hy, hz, matMulTensor_apply]
    simp
  | succ n ih =>
    have hadd : TriIso (triTensorPow (matMulTensor R a b c) (n + 1))
        (triKron (triTensorPow (matMulTensor R a b c) n) (matMulTensor R a b c)) :=
      triIso_triTensorPow_add (matMulTensor R a b c) n 1 |>.trans
        ((TriIso.refl _).triKron (triIso_triTensorPow_one (matMulTensor R a b c)))
    have hkron := ih.triKron (TriIso.refl (matMulTensor R a b c))
    have hmm := triIso_matMulTensor_triKron R (a ^ n) (b ^ n) (c ^ n) a b c
    have hiso_pow : TriIso (matMulTensor R (a ^ n * a) (b ^ n * b) (c ^ n * c))
        (matMulTensor R (a ^ (n + 1)) (b ^ (n + 1)) (c ^ (n + 1))) := by
      have ha : a ^ n * a = a ^ (n + 1) := (pow_succ a n).symm
      have hb : b ^ n * b = b ^ (n + 1) := (pow_succ b n).symm
      have hc : c ^ n * c = c ^ (n + 1) := (pow_succ c n).symm
      rw [ha, hb, hc]
      exact TriIso.refl _
    exact hadd.trans (hkron.trans (hmm.trans hiso_pow))

/-- Size monotonicity `⟨a', b', c'⟩ ≤ ⟨a, b, c⟩` whenever `a' ≤ a`, `b' ≤ b`, `c' ≤ c`. -/
theorem triRestrictsTo_matMulTensor_of_le (R : Type*) [CommSemiring R]
    {a' b' c' a b c : ℕ} (ha : a' ≤ a) (hb : b' ≤ b) (hc : c' ≤ c) :
    TriRestrictsTo R (matMulTensor R a' b' c') (matMulTensor R a b c) := by
  rw [triRestrictsTo_iff]
  let fX : Fin a' × Fin b' → Fin a × Fin b := fun p ↦ (Fin.castLE ha p.1, Fin.castLE hb p.2)
  let fY : Fin b' × Fin c' → Fin b × Fin c := fun p ↦ (Fin.castLE hb p.1, Fin.castLE hc p.2)
  let fZ : Fin c' × Fin a' → Fin c × Fin a := fun p ↦ (Fin.castLE hc p.1, Fin.castLE ha p.2)
  refine ⟨fun x x' ↦ if x = fX x' then 1 else 0,
    fun y y' ↦ if y = fY y' then 1 else 0,
    fun z z' ↦ if z = fZ z' then 1 else 0, fun x' y' z' ↦ ?_⟩
  rw [Finset.sum_eq_single (fX x')]
  · rw [Finset.sum_eq_single (fY y')]
    · rw [Finset.sum_eq_single (fZ z')]
      · rcases x' with ⟨i, j⟩; rcases y' with ⟨j', k⟩; rcases z' with ⟨k', i'⟩
        simp only [↓reduceIte, mul_one, fX, fY, fZ, matMulTensor_apply]
        congr 1
        refine propext ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · exact ⟨congrArg (Fin.castLE hb) h.1, congrArg (Fin.castLE hc) h.2.1,
            congrArg (Fin.castLE ha) h.2.2⟩
        · exact ⟨Fin.castLE_injective hb h.1, Fin.castLE_injective hc h.2.1,
            Fin.castLE_injective ha h.2.2⟩
      · intro z _ hz; simp [hz]
      · intro hz; exact absurd (Finset.mem_univ (fZ z')) hz
    · intro y _ hy; exact Finset.sum_eq_zero fun z _ ↦ by simp [hy]
    · intro hy; exact absurd (Finset.mem_univ (fY y')) hy
  · intro x _ hx
    exact Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun z _ ↦ by simp [hx]
  · intro hx; exact absurd (Finset.mem_univ (fX x')) hx

/-- Flattening lower bound over any field `F`: when `0 < c`, `a * b ≤ triRank F ⟨a, b, c⟩`. -/
theorem mul_le_triRank_matMulTensor (F : Type*) [Field F] {a b c : ℕ} (hc : 0 < c) :
    a * b ≤ triRank F (matMulTensor F a b c) := by
  refine le_triRank_of_diag_submatrix
    (fun p : Fin (a * b) ↦ finProdFinEquiv.symm p)
    (fun q : Fin (a * b) ↦ (((finProdFinEquiv.symm q).2, ⟨0, hc⟩),
      (⟨0, hc⟩, (finProdFinEquiv.symm q).1)))
    fun p q ↦ ?_
  rw [matMulTensor_apply]
  have hpq : (finProdFinEquiv.symm p).2 = (finProdFinEquiv.symm q).2 ∧
      (⟨0, hc⟩ : Fin c) = ⟨0, hc⟩ ∧
      (finProdFinEquiv.symm q).1 = (finProdFinEquiv.symm p).1 ↔ p = q := by
    constructor
    · rintro ⟨h2, -, h1⟩
      exact finProdFinEquiv.symm.injective (Prod.ext h1.symm h2)
    · rintro rfl; exact ⟨rfl, rfl, rfl⟩
  rw [if_congr hpq rfl rfl]

/-- Flattening lower bound for the `b * c` mode product when `0 < a`. -/
theorem mul_le_triRank_matMulTensor_bc (F : Type*) [Field F] {a b c : ℕ} (ha : 0 < a) :
    b * c ≤ triRank F (matMulTensor F a b c) := by
  have h1 := mul_le_triRank_matMulTensor F (a := b) (b := c) ha
  rw [← (triIso_matMulTensor_triRotate F a b c).triRank_eq, triRank_triRotate] at h1
  exact h1

/-- Flattening lower bound for the `c * a` mode product when `0 < b`. -/
theorem mul_le_triRank_matMulTensor_ca (F : Type*) [Field F] {a b c : ℕ} (hb : 0 < b) :
    c * a ≤ triRank F (matMulTensor F a b c) := by
  have h1 := mul_le_triRank_matMulTensor_bc F (a := b) (b := c) (c := a) hb
  rw [← (triIso_matMulTensor_triRotate F a b c).triRank_eq, triRank_triRotate] at h1
  exact h1

/-- Quadratic lower bound `q ^ 2 ≤ triRank F (matMulTensor F q q q)` over any field `F`. -/
theorem sq_le_triRank_matMulTensor (F : Type*) [Field F] (q : ℕ) :
    q ^ 2 ≤ triRank F (matMulTensor F q q q) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  · simpa [pow_two] using mul_le_triRank_matMulTensor F (a := q) (b := q) hq

/-- Quadratic lower bound `(q : ℝ) ^ 2 ≤ asymptoticTriRank F (matMulTensor F q q q)`. -/
theorem sq_le_asymptoticTriRank_matMulTensor (F : Type*) [Field F] (q : ℕ) :
    (q : ℝ) ^ 2 ≤ asymptoticTriRank F (matMulTensor F q q q) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp [asymptoticTriRank_nonneg]
  · refine ge_of_tendsto (tendsto_asymptoticTriRank F (matMulTensor F q q q)) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hle : ((q ^ 2 : ℕ) : ℝ) ^ n ≤
        (triRank F (triTensorPow (matMulTensor F q q q) n) : ℝ) := by
      rw [(triIso_matMulTensor_triTensorPow F q q q n).triRank_eq]
      have hsq : (q ^ n) ^ 2 ≤ triRank F (matMulTensor F (q ^ n) (q ^ n) (q ^ n)) :=
        sq_le_triRank_matMulTensor F (q ^ n)
      rw [← pow_mul, mul_comm n 2, pow_mul] at hsq
      exact_mod_cast hsq
    have hpow : (q : ℝ) ^ 2 = (((q ^ 2 : ℕ) : ℝ) ^ n) ^ (n : ℝ)⁻¹ := by
      push_cast
      rw [← Real.rpow_natCast ((q : ℝ) ^ 2) n,
        ← Real.rpow_mul (pow_nonneg (Nat.cast_nonneg q) 2),
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
    rw [hpow]
    exact Real.rpow_le_rpow (by positivity) hle (inv_nonneg.mpr (Nat.cast_nonneg n))

end MatMulTensor

/-! ### Exponent of matrix multiplication `ω` and copy-sum lower bound -/

section MatMulExponent

/-- The matrix multiplication exponent `ω := ⨅ q ≥ 2, logb q (triRank F ⟨q, q, q⟩)` over a
field `F`. -/
noncomputable def matMulExp (F : Type*) [Field F] : ℝ :=
  ⨅ q : {q : ℕ // 2 ≤ q}, Real.logb (q.1 : ℝ) (triRank F (matMulTensor F q.1 q.1 q.1) : ℝ)

private lemma two_le_logb_triRank (F : Type*) [Field F] (q : {q : ℕ // 2 ≤ q}) :
    2 ≤ Real.logb (q.1 : ℝ) (triRank F (matMulTensor F q.1 q.1 q.1) : ℝ) := by
  have hq1 : (1 : ℝ) < (q.1 : ℝ) := by exact_mod_cast (by omega : 1 < q.1)
  have hsq_nat : q.1 ^ 2 ≤ triRank F (matMulTensor F q.1 q.1 q.1) :=
    sq_le_triRank_matMulTensor F q.1
  have hpos : (0 : ℝ) < (triRank F (matMulTensor F q.1 q.1 q.1) : ℝ) := by
    have h4 : 4 ≤ q.1 ^ 2 := by
      have : 2 ≤ q.1 := q.2
      nlinarith
    exact_mod_cast lt_of_lt_of_le (by omega : 0 < 4) (h4.trans hsq_nat)
  have hsq : (q.1 : ℝ) ^ (2 : ℝ) ≤ (triRank F (matMulTensor F q.1 q.1 q.1) : ℝ) := by
    exact_mod_cast hsq_nat
  exact (Real.le_logb_iff_rpow_le hq1 hpos).mpr hsq

/-- Lower bound `2 ≤ matMulExp F` over any field `F`. -/
theorem two_le_matMulExp (F : Type*) [Field F] : 2 ≤ matMulExp F :=
  le_ciInf fun q ↦ two_le_logb_triRank F q

/-- Upper bound `matMulExp F ≤ 3` over any field `F`. -/
theorem matMulExp_le_three (F : Type*) [Field F] : matMulExp F ≤ 3 := by
  have hle : matMulExp F ≤
      Real.logb ((⟨2, le_rfl⟩ : {q : ℕ // 2 ≤ q}).1 : ℝ)
        (triRank F (matMulTensor F 2 2 2) : ℝ) :=
    ciInf_le (f := fun q : {q : ℕ // 2 ≤ q} ↦
        Real.logb (q.1 : ℝ) (triRank F (matMulTensor F q.1 q.1 q.1) : ℝ))
      ⟨2, fun _ ⟨q, hq⟩ ↦ hq ▸ two_le_logb_triRank F q⟩ ⟨2, le_rfl⟩
  have htr : (triRank F (matMulTensor F 2 2 2) : ℝ) ≤ (2 : ℝ) ^ (3 : ℝ) := by
    exact_mod_cast (triRank_matMulTensor_le F 2 2 2).trans_eq (by norm_num)
  have hpos : (0 : ℝ) < (triRank F (matMulTensor F 2 2 2) : ℝ) := by
    have hsq := sq_le_triRank_matMulTensor F 2
    exact_mod_cast (by omega : 0 < triRank F (matMulTensor F 2 2 2))
  exact hle.trans ((Real.logb_le_iff_le_rpow (by norm_num) hpos).mpr htr)

private lemma submultiplicative_triRank_pow_le (R : Type*) [CommSemiring R] {X Y Z : Type*}
    [Finite X] [Finite Y] [Finite Z] (T : X × Y × Z → R) (m : ℕ) :
    triRank R (triTensorPow T m) ≤ triRank R T ^ m := by
  induction m with
  | zero =>
    have hiso : TriIso (triTensorPow T 0) (fun _ : Unit × Unit × Unit ↦ (1 : R)) :=
      triIso_iff.mpr ⟨Equiv.equivPUnit _, Equiv.equivPUnit _, Equiv.equivPUnit _,
        fun _ _ _ ↦ by simp [triTensorPow_apply]⟩
    rw [hiso.triRank_eq, pow_zero]
    exact (triRank_le_iff R).mpr ((hasTriRankAtMost_iff R).mpr
      ⟨fun _ _ ↦ 1, fun _ _ ↦ 1, fun _ _ ↦ 1, fun _ _ _ ↦ by simp⟩)
  | succ m ih =>
    have hadd : triRank R (triTensorPow T (m + 1)) ≤
        triRank R (triTensorPow T m) * triRank R T := by
      have h1 := (triIso_triTensorPow_add T m 1).trans
        ((TriIso.refl _).triKron (triIso_triTensorPow_one T))
      rw [h1.triRank_eq]
      exact triRank_triKron_le _ _
    exact hadd.trans (by rw [pow_succ]; exact Nat.mul_le_mul_right _ ih)

/-- Characterization `ω = log_q (asymptoticTriRank F ⟨q, q, q⟩)` for every fixed integer
`q ≥ 2`. -/
theorem matMulExp_eq_logb_asymptoticTriRank (F : Type*) [Field F] {q : ℕ} (hq : 2 ≤ q) :
    matMulExp F = Real.logb (q : ℝ) (asymptoticTriRank F (matMulTensor F q q q)) := by
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hqpos : (0 : ℝ) < (q : ℝ) := by linarith
  have hasym_pos : 0 < asymptoticTriRank F (matMulTensor F q q q) := by
    have hsq : (4 : ℝ) ≤ (q : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      nlinarith
    exact lt_of_lt_of_le (by positivity) (hsq.trans (sq_le_asymptoticTriRank_matMulTensor F q))
  have hbdd : BddBelow (Set.range fun q' : {q' : ℕ // 2 ≤ q'} ↦
      Real.logb (q'.1 : ℝ) (triRank F (matMulTensor F q'.1 q'.1 q'.1) : ℝ)) :=
    ⟨2, fun _ ⟨q', hq'⟩ ↦ hq' ▸ two_le_logb_triRank F q'⟩
  refine le_antisymm ?_ ?_
  · have htend : Tendsto
        (fun n : ℕ ↦ Real.logb (q : ℝ)
          ((triRank F (triTensorPow (matMulTensor F q q q) n) : ℝ) ^ (n : ℝ)⁻¹))
        atTop (𝓝 (Real.logb (q : ℝ) (asymptoticTriRank F (matMulTensor F q q q)))) := by
      have hlog : ContinuousAt (Real.logb (q : ℝ))
          (asymptoticTriRank F (matMulTensor F q q q)) :=
        Real.continuousAt_logb hasym_pos.ne'
      exact hlog.tendsto.comp (tendsto_asymptoticTriRank F (matMulTensor F q q q))
    refine ge_of_tendsto htend ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hqn : 2 ≤ q ^ n := le_trans hq (Nat.le_self_pow (by omega) q)
    have hci := ciInf_le hbdd ⟨q ^ n, hqn⟩
    have hrk_pos : 0 < (triRank F (triTensorPow (matMulTensor F q q q) n) : ℝ) := by
      rw [(triIso_matMulTensor_triTensorPow F q q q n).triRank_eq]
      have hsq := sq_le_triRank_matMulTensor F (q ^ n)
      have h4 : 4 ≤ (q ^ n) ^ 2 := by
        have h2 : 2 ≤ q ^ n := hqn
        nlinarith
      exact_mod_cast lt_of_lt_of_le (by omega : 0 < 4) (h4.trans hsq)
    have hlog_eq : Real.logb ((q ^ n : ℕ) : ℝ)
        (triRank F (matMulTensor F (q ^ n) (q ^ n) (q ^ n)) : ℝ) =
        Real.logb (q : ℝ)
          ((triRank F (triTensorPow (matMulTensor F q q q) n) : ℝ) ^ (n : ℝ)⁻¹) := by
      rw [← (triIso_matMulTensor_triTensorPow F q q q n).triRank_eq, Nat.cast_pow]
      simp only [Real.logb, Real.log_pow]
      rw [Real.log_rpow hrk_pos]
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
    exact hci.trans_eq hlog_eq
  · refine le_ciInf fun q₀ ↦ ?_
    set ω₀ := Real.logb (q₀.1 : ℝ) (triRank F (matMulTensor F q₀.1 q₀.1 q₀.1) : ℝ)
    have hq₀1_nat : 1 < q₀.1 := lt_of_lt_of_le (by omega) q₀.2
    have hq₀1 : (1 : ℝ) < (q₀.1 : ℝ) := by exact_mod_cast hq₀1_nat
    have hq₀pos : (0 : ℝ) < (q₀.1 : ℝ) := by linarith
    have hq₀ne : (q₀.1 : ℝ) ≠ 1 := hq₀1.ne'
    have hr₀_pos : 0 < (triRank F (matMulTensor F q₀.1 q₀.1 q₀.1) : ℝ) := by
      have hsq := sq_le_triRank_matMulTensor F q₀.1
      have h4 : 4 ≤ q₀.1 ^ 2 := by
        have h2 : 2 ≤ q₀.1 := q₀.2
        nlinarith
      exact_mod_cast lt_of_lt_of_le (by omega : 0 < 4) (h4.trans hsq)
    have hr₀_eq : (triRank F (matMulTensor F q₀.1 q₀.1 q₀.1) : ℝ) = (q₀.1 : ℝ) ^ ω₀ :=
      (Real.rpow_logb hq₀pos hq₀ne hr₀_pos).symm
    have hω₀0 : 0 ≤ ω₀ := le_trans (by norm_num) (two_le_logb_triRank F q₀)
    have hasym_le : asymptoticTriRank F (matMulTensor F q q q) ≤ (q : ℝ) ^ ω₀ := by
      have htend : Tendsto
          (fun k : ℕ ↦ ((q₀.1 : ℝ) ^ ω₀) ^ (k : ℝ)⁻¹ * (q : ℝ) ^ ω₀)
          atTop (𝓝 (1 * (q : ℝ) ^ ω₀)) := by
        refine Tendsto.mul ?_ tendsto_const_nhds
        have h0 := (Real.continuousAt_const_rpow (b := (0 : ℝ))
          (Real.rpow_pos_of_pos hq₀pos ω₀).ne').tendsto
        rw [Real.rpow_zero] at h0
        exact h0.comp (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      have hlim : asymptoticTriRank F (matMulTensor F q q q) ≤ 1 * (q : ℝ) ^ ω₀ := by
        refine le_of_tendsto_of_tendsto (tendsto_asymptoticTriRank F (matMulTensor F q q q))
          htend ?_
        filter_upwards [eventually_ge_atTop 1] with k hk
        have hexm : ∃ m : ℕ, q ^ k ≤ q₀.1 ^ m :=
          ⟨q ^ k, Nat.le_of_lt (Nat.lt_pow_self hq₀1_nat)⟩
        classical
        let m := Nat.find hexm
        have hm : q ^ k ≤ q₀.1 ^ m := Nat.find_spec hexm
        have hmpos : 0 < m := by
          by_contra hm0
          have hm0' : m = 0 := by omega
          rw [hm0', pow_zero] at hm
          have : 2 ≤ q ^ k := le_trans hq (Nat.le_self_pow (by omega) q)
          omega
        have hmprev : q₀.1 ^ (m - 1) < q ^ k :=
          not_le.mp (Nat.find_min hexm (Nat.sub_lt hmpos zero_lt_one))
        have hqm_lt : (q₀.1 ^ m : ℝ) ≤ (q₀.1 : ℝ) * (q : ℝ) ^ k := by
          have : q₀.1 ^ m = q₀.1 * q₀.1 ^ (m - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hmpos, pow_succ']
          rw [← Nat.cast_pow, this]
          push_cast
          have : (q₀.1 : ℝ) ^ (m - 1) ≤ (q : ℝ) ^ k := by exact_mod_cast hmprev.le
          gcongr
        have hrk : (triRank F (triTensorPow (matMulTensor F q q q) k) : ℝ) ≤
            (q₀.1 : ℝ) ^ ω₀ * ((q : ℝ) ^ ω₀) ^ k := by
          have h1 := (triIso_matMulTensor_triTensorPow F q q q k).triRank_eq
          have h2 : triRank F (matMulTensor F (q ^ k) (q ^ k) (q ^ k)) ≤
              triRank F (matMulTensor F (q₀.1 ^ m) (q₀.1 ^ m) (q₀.1 ^ m)) :=
            triRank_le_of_triRestrictsTo (triRestrictsTo_matMulTensor_of_le F hm hm hm)
          have h3 := (triIso_matMulTensor_triTensorPow F q₀.1 q₀.1 q₀.1 m).triRank_eq
          have h4 := submultiplicative_triRank_pow_le F (matMulTensor F q₀.1 q₀.1 q₀.1) m
          have h14 : (triRank F (triTensorPow (matMulTensor F q q q) k) : ℝ) ≤
              (triRank F (matMulTensor F q₀.1 q₀.1 q₀.1) : ℝ) ^ m := by
            rw [h1]
            exact_mod_cast h2.trans (h3 ▸ h4)
          calc
            (triRank F (triTensorPow (matMulTensor F q q q) k) : ℝ) ≤
                ((q₀.1 : ℝ) ^ ω₀) ^ m := hr₀_eq ▸ h14
            _ = ((q₀.1 : ℝ) ^ m) ^ ω₀ := by
              rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hq₀pos.le,
                ← Real.rpow_mul hq₀pos.le, mul_comm]
            _ ≤ ((q₀.1 : ℝ) * (q : ℝ) ^ k) ^ ω₀ :=
              Real.rpow_le_rpow (by positivity) hqm_lt hω₀0
            _ = (q₀.1 : ℝ) ^ ω₀ * ((q : ℝ) ^ k) ^ ω₀ :=
              Real.mul_rpow hq₀pos.le (by positivity)
            _ = (q₀.1 : ℝ) ^ ω₀ * ((q : ℝ) ^ ω₀) ^ k := by
              congr 1
              rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hqpos.le,
                ← Real.rpow_mul hqpos.le, mul_comm]
        calc
          (triRank F (triTensorPow (matMulTensor F q q q) k) : ℝ) ^ (k : ℝ)⁻¹ ≤
              ((q₀.1 : ℝ) ^ ω₀ * ((q : ℝ) ^ ω₀) ^ k) ^ (k : ℝ)⁻¹ :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hrk (inv_nonneg.mpr (Nat.cast_nonneg _))
          _ = ((q₀.1 : ℝ) ^ ω₀) ^ (k : ℝ)⁻¹ * (((q : ℝ) ^ ω₀) ^ k) ^ (k : ℝ)⁻¹ :=
            Real.mul_rpow (by positivity) (by positivity)
          _ = ((q₀.1 : ℝ) ^ ω₀) ^ (k : ℝ)⁻¹ * (q : ℝ) ^ ω₀ := by
            congr 1
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
              mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
      simpa only [one_mul] using hlim
    exact (Real.logb_le_iff_le_rpow hq1 hasym_pos).mpr hasym_le

/-- Lower bound `(q : ℝ) ^ matMulExp F ≤ asymptoticTriRank F (matMulTensor F q q q)` for `q ≥ 1`. -/
theorem rpow_matMulExp_le_asymptoticTriRank (F : Type*) [Field F] {q : ℕ} (hq : 1 ≤ q) :
    (q : ℝ) ^ matMulExp F ≤ asymptoticTriRank F (matMulTensor F q q q) := by
  rcases eq_or_lt_of_le hq with rfl | hq2
  · simp only [Nat.cast_one, Real.one_rpow]
    simpa only [Nat.cast_one, one_pow] using sq_le_asymptoticTriRank_matMulTensor F 1
  · have hq2' : 2 ≤ q := hq2
    have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
    have hqne : (q : ℝ) ≠ 1 := by exact_mod_cast (by omega : q ≠ 1)
    have hasym_pos : 0 < asymptoticTriRank F (matMulTensor F q q q) := by
      have hsq : (4 : ℝ) ≤ (q : ℝ) ^ 2 := by
        have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2'
        nlinarith
      exact lt_of_lt_of_le (by positivity) (hsq.trans (sq_le_asymptoticTriRank_matMulTensor F q))
    rw [matMulExp_eq_logb_asymptoticTriRank F hq2', Real.rpow_logb hqpos hqne hasym_pos]

/-- Lower bound `(q : ℝ) ^ matMulExp F ≤ triRank F (matMulTensor F q q q)` for `q ≥ 1`. -/
theorem rpow_matMulExp_le_triRank (F : Type*) [Field F] {q : ℕ} (hq : 1 ≤ q) :
    (q : ℝ) ^ matMulExp F ≤ (triRank F (matMulTensor F q q q) : ℝ) :=
  (rpow_matMulExp_le_asymptoticTriRank F hq).trans (asymptoticTriRank_le_triRank F _)

/-- **Schönhage's copy-sum lower bound**: for any `M, N ≥ 1`,
`M * N ^ ω ≤ asymptoticTriRank F (M ⊙ ⟨N, N, N⟩)`. -/
theorem mul_rpow_matMulExp_le_asymptoticTriRank_triCopySum (F : Type*) [Field F]
    {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) :
    (M : ℝ) * (N : ℝ) ^ matMulExp F ≤
      asymptoticTriRank F (triCopySum (matMulTensor F N N N) M) := by
  set R₀ := asymptoticTriRank F (triCopySum (matMulTensor F N N N) M)
  set ω := matMulExp F
  have hωpos : 0 < ω := lt_of_lt_of_le (by norm_num) (two_le_matMulExp F)
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hsub : ∀ δ : ℝ, 0 < δ → (M : ℝ) ^ (ω / (ω + δ)) * (N : ℝ) ^ ω ≤ R₀ := by
    intro δ hδ
    have hlt_inf : matMulExp F < ω + δ := lt_add_of_pos_right _ hδ
    obtain ⟨q₀, hq₀⟩ := exists_lt_of_ciInf_lt hlt_inf
    set L₀ := triRank F (matMulTensor F q₀.1 q₀.1 q₀.1)
    have hq₀1 : (1 : ℝ) < (q₀.1 : ℝ) := by exact_mod_cast (by omega : 1 < q₀.1)
    have hq₀pos : (0 : ℝ) < (q₀.1 : ℝ) := by linarith
    have hL₀ge4 : 4 ≤ L₀ := by
      have : 2 ^ 2 ≤ q₀.1 ^ 2 := Nat.pow_le_pow_left q₀.2 2
      exact (by norm_num : 4 ≤ 2 ^ 2).trans (this.trans (sq_le_triRank_matMulTensor F q₀.1))
    have hL₀pos : (0 : ℝ) < (L₀ : ℝ) := by positivity
    have hL₀_lt : (L₀ : ℝ) < (q₀.1 : ℝ) ^ (ω + δ) :=
      (Real.logb_lt_iff_lt_rpow hq₀1 hL₀pos).mp hq₀
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
      ((tendsto_asymptoticTriRank F (triCopySum (matMulTensor F N N N) M)).eventually
        (gt_mem_nhds (lt_add_of_pos_right R₀ hε)))
    have hR₀0 : 0 ≤ R₀ + ε := add_nonneg (asymptoticTriRank_nonneg F _) hε.le
    have hKbound : ∀ K : ℕ, max K₀ 1 ≤ K →
        ((M : ℝ) ^ (ω / (ω + δ)) * (N : ℝ) ^ ω) ^ K ≤ (L₀ : ℝ) * (R₀ + ε) ^ K := fun K hK ↦ by
      have hK1 : 1 ≤ K := le_trans (le_max_right _ _) hK
      have hexs : ∃ s : ℕ, 1 ≤ s ∧ M ^ K ≤ L₀ ^ s :=
        ⟨M ^ K, Nat.one_le_pow K M hM,
          (Nat.lt_two_pow_self (n := M ^ K)).le.trans
            (Nat.pow_le_pow_left (by omega : 2 ≤ L₀) _)⟩
      classical
      let s := Nat.find hexs
      have hs1 : 1 ≤ s := (Nat.find_spec hexs).1
      have hsM : M ^ K ≤ L₀ ^ s := (Nat.find_spec hexs).2
      have hs_le : L₀ ^ s ≤ L₀ * M ^ K := by
        rcases eq_or_lt_of_le hs1 with hs_eq1 | hs_gt1
        · rw [← hs_eq1, pow_one]
          exact Nat.le_mul_of_pos_right L₀ (Nat.one_le_pow K M hM)
        · have hprev : ¬ (1 ≤ s - 1 ∧ M ^ K ≤ L₀ ^ (s - 1)) :=
            Nat.find_min hexs (Nat.sub_lt hs1 zero_lt_one)
          have hprev1 : 1 ≤ s - 1 := by omega
          have hlt_prev : L₀ ^ (s - 1) < M ^ K := by
            by_contra hge
            exact hprev ⟨hprev1, not_lt.mp hge⟩
          have hs_eq : L₀ ^ s = L₀ * L₀ ^ (s - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hs1, pow_succ']
          rw [hs_eq]
          exact Nat.mul_le_mul_left L₀ hlt_prev.le
      have hhas : HasTriRankAtMost F (L₀ ^ s)
          (matMulTensor F (q₀.1 ^ s) (q₀.1 ^ s) (q₀.1 ^ s)) := by
        have htri := submultiplicative_triRank_pow_le F (matMulTensor F q₀.1 q₀.1 q₀.1) s
        rw [(triIso_matMulTensor_triTensorPow F q₀.1 q₀.1 q₀.1 s).triRank_eq] at htri
        exact (hasTriRankAtMost_triRank F _).mono htri
      have hres1 : TriRestrictsTo F (matMulTensor F (q₀.1 ^ s) (q₀.1 ^ s) (q₀.1 ^ s))
          (triCopySum (fun _ : Unit × Unit × Unit ↦ (1 : F)) (L₀ * M ^ K)) :=
        (hasTriRankAtMost_iff_triRestrictsTo_unit F _ _).mp (hhas.mono hs_le)
      have hres2 : TriRestrictsTo F
          (triKron (matMulTensor F (q₀.1 ^ s) (q₀.1 ^ s) (q₀.1 ^ s))
            (matMulTensor F (N ^ K) (N ^ K) (N ^ K)))
          (triKron (triCopySum (fun _ : Unit × Unit × Unit ↦ (1 : F)) (L₀ * M ^ K))
            (matMulTensor F (N ^ K) (N ^ K) (N ^ K))) :=
        hres1.triKron (TriRestrictsTo.refl _ _)
      have hres3 : TriRestrictsTo F
          (matMulTensor F (q₀.1 ^ s * N ^ K) (q₀.1 ^ s * N ^ K) (q₀.1 ^ s * N ^ K))
          (triCopySum (matMulTensor F (N ^ K) (N ^ K) (N ^ K)) (L₀ * M ^ K)) := by
        have hisoL := (triIso_matMulTensor_triKron F (q₀.1 ^ s) (q₀.1 ^ s) (q₀.1 ^ s)
          (N ^ K) (N ^ K) (N ^ K)).symm
        have hisoR1 := triIso_triCopySum_triKron
          (fun _ : Unit × Unit × Unit ↦ (1 : F)) (matMulTensor F (N ^ K) (N ^ K) (N ^ K))
          (L₀ * M ^ K)
        have hisoR2 : TriIso (triCopySum (triKron (fun _ : Unit × Unit × Unit ↦ (1 : F))
            (matMulTensor F (N ^ K) (N ^ K) (N ^ K))) (L₀ * M ^ K))
            (triCopySum (matMulTensor F (N ^ K) (N ^ K) (N ^ K)) (L₀ * M ^ K)) :=
          triIso_iff.mpr ⟨Equiv.prodCongr (Equiv.refl _) (Equiv.punitProd _),
            Equiv.prodCongr (Equiv.refl _) (Equiv.punitProd _),
            Equiv.prodCongr (Equiv.refl _) (Equiv.punitProd _),
            fun ⟨a, x⟩ ⟨b, y⟩ ⟨c, z⟩ ↦ by
              simp only [triCopySum_apply, Equiv.prodCongr_apply, Prod.map_apply,
                Equiv.refl_apply, Equiv.punitProd_apply]
              split_ifs
              · rw [triKron_apply, one_mul]
              · rfl⟩
        exact (hisoL.triRestrictsTo.trans hres2).trans
          ((hisoR1.trans hisoR2).triRestrictsTo)
      have hrk_copy : triRank F (triCopySum (matMulTensor F (N ^ K) (N ^ K) (N ^ K))
          (L₀ * M ^ K)) ≤
          L₀ * triRank F (triTensorPow (triCopySum (matMulTensor F N N N) M) K) := by
        have hiso_mul : TriIso (triCopySum (matMulTensor F (N ^ K) (N ^ K) (N ^ K)) (L₀ * M ^ K))
            (triCopySum (triCopySum (matMulTensor F (N ^ K) (N ^ K) (N ^ K)) (M ^ K)) L₀) := by
          refine triIso_iff.mpr ⟨?_, ?_, ?_, fun ⟨a, x⟩ ⟨b, y⟩ ⟨c, z⟩ ↦ ?_⟩
          · exact (Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl _)).trans
              (Equiv.prodAssoc (Fin L₀) (Fin (M ^ K)) _)
          · exact (Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl _)).trans
              (Equiv.prodAssoc (Fin L₀) (Fin (M ^ K)) _)
          · exact (Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl _)).trans
              (Equiv.prodAssoc (Fin L₀) (Fin (M ^ K)) _)
          · simp only [triCopySum_apply, Equiv.trans_apply, Equiv.prodCongr_apply,
              Prod.map_apply, Equiv.refl_apply, Equiv.prodAssoc_apply]
            by_cases h₁ : a = b ∧ b = c
            · have h12 := congrArg finProdFinEquiv.symm h₁.1
              have h23 := congrArg finProdFinEquiv.symm h₁.2
              have hL1 : (finProdFinEquiv.symm a).1 = (finProdFinEquiv.symm b).1 :=
                congrArg Prod.fst h12
              have hL2 : (finProdFinEquiv.symm b).1 = (finProdFinEquiv.symm c).1 :=
                congrArg Prod.fst h23
              have hM1 : (finProdFinEquiv.symm a).2 = (finProdFinEquiv.symm b).2 :=
                congrArg Prod.snd h12
              have hM2 : (finProdFinEquiv.symm b).2 = (finProdFinEquiv.symm c).2 :=
                congrArg Prod.snd h23
              rw [ite_eq_left_iff.mpr fun h ↦ absurd h₁ h,
                ite_eq_left_iff.mpr fun h ↦ absurd ⟨hL1, hL2⟩ h,
                ite_eq_left_iff.mpr fun h ↦ absurd ⟨hM1, hM2⟩ h]
            · simp only [h₁, ↓reduceIte]
              split_ifs with h₂ h₃
              · exact absurd ⟨finProdFinEquiv.symm.injective (Prod.ext h₂.1 h₃.1),
                  finProdFinEquiv.symm.injective (Prod.ext h₂.2 h₃.2)⟩ h₁
              · rfl
              · rfl
        have hiso_pow1 := triIso_triCopySum_triTensorPow (matMulTensor F N N N) M K
        have hiso_pow2 : TriIso (triCopySum (triTensorPow (matMulTensor F N N N) K) (M ^ K))
            (triCopySum (matMulTensor F (N ^ K) (N ^ K) (N ^ K)) (M ^ K)) := by
          rcases triIso_iff.mp (triIso_matMulTensor_triTensorPow F N N N K) with ⟨eX, eY, eZ, he⟩
          refine triIso_iff.mpr ⟨Equiv.prodCongr (Equiv.refl _) eX,
            Equiv.prodCongr (Equiv.refl _) eY, Equiv.prodCongr (Equiv.refl _) eZ,
            fun ⟨a, x⟩ ⟨b, y⟩ ⟨c, z⟩ ↦ ?_⟩
          simp only [triCopySum_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply]
          split_ifs with h₁ <;> [exact he x y z; rfl]
        rw [hiso_mul.triRank_eq, (hiso_pow1.trans hiso_pow2).triRank_eq]
        exact triRank_triCopySum_le _ L₀
      have hRK : (triRank F (triTensorPow (triCopySum (matMulTensor F N N N) M) K) : ℝ) ≤
          (R₀ + ε) ^ K := by
        have hlt := hK₀ K (le_trans (le_max_left _ _) hK)
        have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        calc
          (triRank F (triTensorPow (triCopySum (matMulTensor F N N N) M) K) : ℝ) =
              ((triRank F (triTensorPow (triCopySum (matMulTensor F N N N) M) K) : ℝ) ^
                (K : ℝ)⁻¹) ^ (K : ℝ) := by
            rw [← Real.rpow_mul (Nat.cast_nonneg _), inv_mul_cancel₀ hK0, Real.rpow_one]
          _ ≤ (R₀ + ε) ^ (K : ℝ) := Real.rpow_le_rpow
              (Real.rpow_nonneg (Nat.cast_nonneg _) _) hlt.le (Nat.cast_nonneg K)
          _ = (R₀ + ε) ^ K := Real.rpow_natCast _ _
      have hqNK : 1 ≤ q₀.1 ^ s * N ^ K :=
        Left.one_le_mul (Nat.one_le_pow s q₀.1 (by omega)) (Nat.one_le_pow K N hN)
      have hLHS_le : ((q₀.1 ^ s * N ^ K : ℕ) : ℝ) ^ ω ≤ (L₀ : ℝ) * (R₀ + ε) ^ K := by
        refine (rpow_matMulExp_le_triRank F hqNK).trans ?_
        refine (Nat.cast_le.mpr ((triRank_le_of_triRestrictsTo hres3).trans hrk_copy)).trans ?_
        push_cast
        exact mul_le_mul_of_nonneg_left hRK (Nat.cast_nonneg _)
      have hq₀s_ge : (M : ℝ) ^ ((K : ℝ) * ω / (ω + δ)) ≤ ((q₀.1 ^ s : ℕ) : ℝ) ^ ω := by
        have hM_le_q : (M : ℝ) ^ (K : ℝ) ≤ ((q₀.1 : ℝ) ^ (s : ℝ)) ^ (ω + δ) := by
          have h1 : (M : ℝ) ^ (K : ℝ) ≤ (L₀ : ℝ) ^ (s : ℝ) := by
            exact_mod_cast hsM
          have h2 : (L₀ : ℝ) ^ (s : ℝ) ≤ ((q₀.1 : ℝ) ^ (ω + δ)) ^ (s : ℝ) :=
            Real.rpow_le_rpow hL₀pos.le hL₀_lt.le (Nat.cast_nonneg s)
          refine h1.trans (h2.trans_eq ?_)
          rw [← Real.rpow_mul hq₀pos.le, ← Real.rpow_mul hq₀pos.le, mul_comm]
        have hωd_pos : 0 < ω + δ := add_pos hωpos hδ
        have hroot : ((M : ℝ) ^ (K : ℝ)) ^ (ω + δ)⁻¹ ≤ (q₀.1 : ℝ) ^ (s : ℝ) := by
          calc
            ((M : ℝ) ^ (K : ℝ)) ^ (ω + δ)⁻¹ ≤ (((q₀.1 : ℝ) ^ (s : ℝ)) ^ (ω + δ)) ^ (ω + δ)⁻¹ :=
              Real.rpow_le_rpow (by positivity) hM_le_q (inv_nonneg.mpr hωd_pos.le)
            _ = (q₀.1 : ℝ) ^ (s : ℝ) := by
              rw [← Real.rpow_mul (by positivity), mul_inv_cancel₀ hωd_pos.ne', Real.rpow_one]
        calc
          (M : ℝ) ^ ((K : ℝ) * ω / (ω + δ)) =
              (((M : ℝ) ^ (K : ℝ)) ^ (ω + δ)⁻¹) ^ ω := by
            rw [← Real.rpow_mul hMpos.le, ← Real.rpow_mul (by positivity)]
            congr 1; ring
          _ ≤ ((q₀.1 : ℝ) ^ (s : ℝ)) ^ ω := Real.rpow_le_rpow (by positivity) hroot hωpos.le
          _ = ((q₀.1 ^ s : ℕ) : ℝ) ^ ω := by rw [Nat.cast_pow, Real.rpow_natCast]
      have hLHS_ge : ((M : ℝ) ^ (ω / (ω + δ)) * (N : ℝ) ^ ω) ^ K ≤
          ((q₀.1 ^ s * N ^ K : ℕ) : ℝ) ^ ω := by
        have hNpow : ((N : ℝ) ^ ω) ^ K = ((N ^ K : ℕ) : ℝ) ^ ω := by
          rw [← Real.rpow_natCast ((N : ℝ) ^ ω) K, ← Real.rpow_mul hNpos.le, Nat.cast_pow,
            ← Real.rpow_natCast (N : ℝ) K, ← Real.rpow_mul hNpos.le, mul_comm]
        rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), mul_pow,
          ← Real.rpow_natCast ((M : ℝ) ^ _), ← Real.rpow_mul hMpos.le, hNpow,
          mul_comm (ω / (ω + δ)) (K : ℝ), ← mul_div_assoc]
        exact mul_le_mul_of_nonneg_right hq₀s_ge (by positivity)
      exact hLHS_ge.trans hLHS_le
    have hKroot : ∀ K : ℕ, max K₀ 1 ≤ K →
        (M : ℝ) ^ (ω / (ω + δ)) * (N : ℝ) ^ ω ≤ (L₀ : ℝ) ^ (K : ℝ)⁻¹ * (R₀ + ε) := fun K hK ↦ by
      have hK1 : 1 ≤ K := le_trans (le_max_right _ _) hK
      have hK0' : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h1 := Real.rpow_le_rpow (by positivity) (hKbound K hK)
        (inv_nonneg.mpr (Nat.cast_nonneg K))
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_inv_cancel₀ hK0',
        Real.rpow_one, Real.mul_rpow hL₀pos.le (pow_nonneg hR₀0 K), ← Real.rpow_natCast (R₀ + ε),
        ← Real.rpow_mul hR₀0, mul_inv_cancel₀ hK0', Real.rpow_one] at h1
      exact h1
    have htend : Tendsto (fun K : ℕ ↦ (L₀ : ℝ) ^ (K : ℝ)⁻¹ * (R₀ + ε))
        atTop (𝓝 (1 * (R₀ + ε))) := by
      refine Tendsto.mul ?_ tendsto_const_nhds
      have h0 := (Real.continuousAt_const_rpow (b := (0 : ℝ)) hL₀pos.ne').tendsto
      rw [Real.rpow_zero] at h0
      exact h0.comp (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    have hlim := ge_of_tendsto htend (eventually_atTop.mpr ⟨max K₀ 1, hKroot⟩)
    simpa only [one_mul] using hlim
  have htendδ : Tendsto (fun δ : ℝ ↦ (M : ℝ) ^ (ω / (ω + δ)) * (N : ℝ) ^ ω)
      (𝓝[>] 0) (𝓝 ((M : ℝ) * (N : ℝ) ^ ω)) := by
    have hpow : Tendsto (fun δ : ℝ ↦ (M : ℝ) ^ (ω / (ω + δ))) (𝓝 0) (𝓝 ((M : ℝ) ^ (1 : ℝ))) := by
      have hc : ContinuousAt (fun δ : ℝ ↦ (M : ℝ) ^ (ω / (ω + δ))) 0 :=
        ((Real.continuousAt_const_rpow hMpos.ne').comp
          (continuousAt_const.div (continuousAt_const.add continuousAt_id)
            (by change ω + 0 ≠ 0; rw [add_zero]; exact hωpos.ne')))
      simpa [div_self hωpos.ne'] using hc.tendsto
    simpa [Real.rpow_one] using (hpow.mono_left nhdsWithin_le_nhds).mul tendsto_const_nhds
  exact le_of_tendsto htendδ (eventually_nhdsWithin_of_forall fun δ hδ ↦ hsub δ hδ)

end MatMulExponent

/-! ### Schönhage's Asymptotic Sum Inequality -/

section Schonhage

private def hist {m n : ℕ} (f : Fin n → Fin m) (i : Fin m) : ℕ :=
  (Finset.univ.filter fun l ↦ f l = i).card

private lemma sum_hist {m n : ℕ} (f : Fin n → Fin m) :
    ∑ i : Fin m, hist f i = n := by
  simp only [hist]
  rw [← Finset.card_biUnion]
  · have huniv : Finset.univ.biUnion (fun i : Fin m ↦ Finset.univ.filter fun l ↦ f l = i) =
        Finset.univ := by
      ext l; simp
    rw [huniv, Finset.card_univ, Fintype.card_fin]
  · intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro l hl1 hl2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl1 hl2
    exact hij (hl1.symm.trans hl2)

private lemma prod_eq_prod_pow_hist {m n : ℕ} (f : Fin n → Fin m) (g : Fin m → ℕ) :
    (∏ l : Fin n, g (f l)) = ∏ i : Fin m, g i ^ hist f i := by
  have hpart := Finset.prod_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Fin n))) (t := (Finset.univ : Finset (Fin m)))
    (g := f) (fun _ _ ↦ Finset.mem_univ _) (fun l ↦ g (f l))
  rw [← hpart]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hcon : (∏ l ∈ Finset.univ.filter (fun l ↦ f l = i), g (f l)) =
      ∏ _l ∈ Finset.univ.filter (fun l ↦ f l = i), g i :=
    Finset.prod_congr rfl fun l hl ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
      rw [hl]
  rw [hcon, Finset.prod_const, hist]

private lemma prod_real_eq_prod_pow_hist {m n : ℕ} (f : Fin n → Fin m) (g : Fin m → ℝ) :
    (∏ l : Fin n, g (f l)) = ∏ i : Fin m, g i ^ hist f i := by
  have hpart := Finset.prod_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Fin n))) (t := (Finset.univ : Finset (Fin m)))
    (g := f) (fun _ _ ↦ Finset.mem_univ _) (fun l ↦ g (f l))
  rw [← hpart]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hcon : (∏ l ∈ Finset.univ.filter (fun l ↦ f l = i), g (f l)) =
      ∏ _l ∈ Finset.univ.filter (fun l ↦ f l = i), g i :=
    Finset.prod_congr rfl fun l hl ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
      rw [hl]
  rw [hcon, Finset.prod_const, hist]

private lemma finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ) (y : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) : (∏ i ∈ s, f i) ^ y = ∏ i ∈ s, f i ^ y := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma triRestrictsTo_fiber_triCopySum (F : Type*) [Field F] {m n : ℕ}
    (a b c : Fin m → ℕ) (k : Fin m → ℕ) :
    let fiber := Finset.univ.filter fun f : Fin n → Fin m ↦ hist f = k
    let Ak := ∏ i : Fin m, a i ^ k i
    let Bk := ∏ i : Fin m, b i ^ k i
    let Ck := ∏ i : Fin m, c i ^ k i
    TriRestrictsTo F (triCopySum (matMulTensor F Ak Bk Ck) fiber.card)
      (triTensorPow (triSigmaDirectSum fun i ↦ matMulTensor F (a i) (b i) (c i)) n) := by
  classical
  intro fiber Ak Bk Ck
  let T := triSigmaDirectSum fun i ↦ matMulTensor F (a i) (b i) (c i)
  let eFib : fiber ≃ Fin fiber.card := Fintype.equivFinOfCardEq (Fintype.card_coe fiber)
  have hA : ∀ f : fiber, Ak = ∏ l : Fin n, a (f.1 l) := fun f ↦ by
    have hk : hist f.1 = k := (Finset.mem_filter.mp f.2).2
    rw [prod_eq_prod_pow_hist f.1 a, hk]
  have hB : ∀ f : fiber, Bk = ∏ l : Fin n, b (f.1 l) := fun f ↦ by
    have hk : hist f.1 = k := (Finset.mem_filter.mp f.2).2
    rw [prod_eq_prod_pow_hist f.1 b, hk]
  have hC : ∀ f : fiber, Ck = ∏ l : Fin n, c (f.1 l) := fun f ↦ by
    have hk : hist f.1 = k := (Finset.mem_filter.mp f.2).2
    rw [prod_eq_prod_pow_hist f.1 c, hk]
  let eA : ∀ f : fiber, Fin Ak ≃ ∀ l : Fin n, Fin (a (f.1 l)) := fun f ↦
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_pi]; simp [hA f])
  let eB : ∀ f : fiber, Fin Bk ≃ ∀ l : Fin n, Fin (b (f.1 l)) := fun f ↦
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_pi]; simp [hB f])
  let eC : ∀ f : fiber, Fin Ck ≃ ∀ l : Fin n, Fin (c (f.1 l)) := fun f ↦
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_pi]; simp [hC f])
  let φX : Fin fiber.card × (Fin Ak × Fin Bk) →
      (Fin n → Σ i : Fin m, Fin (a i) × Fin (b i)) := fun ⟨idx, p, q⟩ l ↦
    let f := eFib.symm idx
    ⟨f.1 l, (eA f p l, eB f q l)⟩
  let φY : Fin fiber.card × (Fin Bk × Fin Ck) →
      (Fin n → Σ i : Fin m, Fin (b i) × Fin (c i)) := fun ⟨idx, q, s⟩ l ↦
    let f := eFib.symm idx
    ⟨f.1 l, (eB f q l, eC f s l)⟩
  let φZ : Fin fiber.card × (Fin Ck × Fin Ak) →
      (Fin n → Σ i : Fin m, Fin (c i) × Fin (a i)) := fun ⟨idx, s, p⟩ l ↦
    let f := eFib.symm idx
    ⟨f.1 l, (eC f s l, eA f p l)⟩
  rw [triRestrictsTo_iff]
  refine ⟨fun x x' ↦ if x = φX x' then 1 else 0,
    fun y y' ↦ if y = φY y' then 1 else 0,
    fun z z' ↦ if z = φZ z' then 1 else 0,
    fun ⟨idx₁, p₁, q₁⟩ ⟨idx₂, q₂, s₂⟩ ⟨idx₃, s₃, p₃⟩ ↦ ?_⟩
  rw [Finset.sum_eq_single (φX (idx₁, p₁, q₁))]
  · rw [Finset.sum_eq_single (φY (idx₂, q₂, s₂))]
    · rw [Finset.sum_eq_single (φZ (idx₃, s₃, p₃))]
      · simp only [↓reduceIte, mul_one, triCopySum_apply, matMulTensor_apply, triTensorPow_apply]
        by_cases hidx : idx₁ = idx₂ ∧ idx₂ = idx₃
        · rcases hidx with ⟨rfl, rfl⟩
          set f := eFib.symm idx₁
          by_cases hpqs : q₁ = q₂ ∧ s₂ = s₃ ∧ p₃ = p₁
          · rcases hpqs with ⟨rfl, rfl, rfl⟩
            simp only [and_self, ↓reduceIte]
            symm
            refine Finset.prod_eq_one fun l _ ↦ ?_
            simp [φX, φY, φZ, triSigmaDirectSum_same]
          · simp only [hpqs, ↓reduceIte]
            symm
            have hex : ∃ l₀ : Fin n, ¬ (eB f q₁ l₀ = eB f q₂ l₀ ∧
                eC f s₂ l₀ = eC f s₃ l₀ ∧ eA f p₃ l₀ = eA f p₁ l₀) := by
              by_contra hall
              push Not at hall
              exact hpqs ⟨(eB f).injective (funext fun l ↦ (hall l).1),
                (eC f).injective (funext fun l ↦ (hall l).2.1),
                (eA f).injective (funext fun l ↦ (hall l).2.2)⟩
            obtain ⟨l₀, hl₀⟩ := hex
            refine Finset.prod_eq_zero (Finset.mem_univ l₀) ?_
            simp only [φX, φY, φZ, triSigmaDirectSum_same, matMulTensor_apply]
            exact ite_eq_right_iff.mpr fun h ↦ absurd h hl₀
        · simp only [hidx, ↓reduceIte]
          symm
          have hex : ∃ l₀ : Fin n,
              ¬ ((eFib.symm idx₁).1 l₀ = (eFib.symm idx₂).1 l₀ ∧
                (eFib.symm idx₁).1 l₀ = (eFib.symm idx₃).1 l₀) := by
            by_contra hall
            push Not at hall
            have he12 : idx₁ = idx₂ := eFib.symm.injective
              (Subtype.ext (funext fun l ↦ (hall l).1))
            have he23 : idx₂ = idx₃ := eFib.symm.injective
              (Subtype.ext (funext fun l ↦ (hall l).1.symm.trans (hall l).2))
            exact hidx ⟨he12, he23⟩
          obtain ⟨l₀, hl₀⟩ := hex
          refine Finset.prod_eq_zero (Finset.mem_univ l₀) ?_
          dsimp only [φX, φY, φZ, T]
          exact triSigmaDirectSum_of_ne _ _ _ _ hl₀
      · intro z _ hz; simp [hz]
      · intro hz; exact absurd (Finset.mem_univ (φZ (idx₃, s₃, p₃))) hz
    · intro y _ hy; exact Finset.sum_eq_zero fun z _ ↦ by simp [hy]
    · intro hy; exact absurd (Finset.mem_univ (φY (idx₂, q₂, s₂))) hy
  · intro x _ hx
    exact Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun z _ ↦ by simp [hx]
  · intro hx; exact absurd (Finset.mem_univ (φX (idx₁, p₁, q₁))) hx

private lemma card_cube_mul_rpow_le_of_triRestrictsTo (F : Type*) [Field F] {m n r : ℕ}
    (a b c : Fin m → ℕ) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hc : ∀ i, 0 < c i)
    (hR : asymptoticTriRank F (triSigmaDirectSum fun i ↦ matMulTensor F (a i) (b i) (c i)) ≤ r)
    (k : Fin m → ℕ) :
    let fiber := Finset.univ.filter fun f : Fin n → Fin m ↦ hist f = k
    let Nk := ∏ i : Fin m, (a i * b i * c i) ^ k i
    (fiber.card : ℝ) * (Nk : ℝ) ^ (matMulExp F / 3) ≤ (r : ℝ) ^ n := by
  classical
  intro fiber Nk
  rcases Nat.eq_zero_or_pos fiber.card with hcard0 | hcard_pos
  · simp [hcard0]
  let T := triSigmaDirectSum fun i ↦ matMulTensor F (a i) (b i) (c i)
  let Ak := ∏ i : Fin m, a i ^ k i
  let Bk := ∏ i : Fin m, b i ^ k i
  let Ck := ∏ i : Fin m, c i ^ k i
  have hNk_eq : Nk = Ak * Bk * Ck := by
    simp only [Nk, Ak, Bk, Ck, mul_pow, Finset.prod_mul_distrib]
  have hAk_pos : 0 < Ak := Finset.prod_pos fun i _ ↦ pow_pos (ha i) (k i)
  have hBk_pos : 0 < Bk := Finset.prod_pos fun i _ ↦ pow_pos (hb i) (k i)
  have hCk_pos : 0 < Ck := Finset.prod_pos fun i _ ↦ pow_pos (hc i) (k i)
  have hNk_pos : 1 ≤ Nk := hNk_eq ▸ Left.one_le_mul (Left.one_le_mul hAk_pos hBk_pos) hCk_pos
  have hres0 := triRestrictsTo_fiber_triCopySum F a b c k (n := n)
  have hres1 : TriRestrictsTo F (triCopySum (matMulTensor F Bk Ck Ak) fiber.card)
      (triTensorPow (triRotate T) n) := by
    have hr := hres0.triRotate
    rcases triIso_iff.mp (triIso_matMulTensor_triRotate F Ak Bk Ck) with ⟨eX, eY, eZ, he⟩
    have hisoL : TriIso (triCopySum (matMulTensor F Bk Ck Ak) fiber.card)
        (triRotate (triCopySum (matMulTensor F Ak Bk Ck) fiber.card)) :=
      (triIso_iff.mpr ⟨Equiv.prodCongr (Equiv.refl _) eX.symm,
        Equiv.prodCongr (Equiv.refl _) eY.symm,
        Equiv.prodCongr (Equiv.refl _) eZ.symm,
        fun ⟨i₁, x⟩ ⟨i₂, y⟩ ⟨i₃, z⟩ ↦ by
          simp only [Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, triCopySum_apply]
          split_ifs
          · simpa using (he (eX.symm x) (eY.symm y) (eZ.symm z)).symm
          · rfl⟩).trans (triIso_triCopySum_triRotate (matMulTensor F Ak Bk Ck) fiber.card).symm
    have hisoR := triIso_triTensorPow_triRotate T n
    exact (hisoL.triRestrictsTo.trans hr).trans hisoR.symm.triRestrictsTo
  have hres2 : TriRestrictsTo F (triCopySum (matMulTensor F Ck Ak Bk) fiber.card)
      (triTensorPow (triRotate (triRotate T)) n) := by
    have hr := hres1.triRotate
    rcases triIso_iff.mp (triIso_matMulTensor_triRotate F Bk Ck Ak) with ⟨eX, eY, eZ, he⟩
    have hisoL : TriIso (triCopySum (matMulTensor F Ck Ak Bk) fiber.card)
        (triRotate (triCopySum (matMulTensor F Bk Ck Ak) fiber.card)) :=
      (triIso_iff.mpr ⟨Equiv.prodCongr (Equiv.refl _) eX.symm,
        Equiv.prodCongr (Equiv.refl _) eY.symm,
        Equiv.prodCongr (Equiv.refl _) eZ.symm,
        fun ⟨i₁, x⟩ ⟨i₂, y⟩ ⟨i₃, z⟩ ↦ by
          simp only [Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, triCopySum_apply]
          split_ifs
          · simpa using (he (eX.symm x) (eY.symm y) (eZ.symm z)).symm
          · rfl⟩).trans (triIso_triCopySum_triRotate (matMulTensor F Bk Ck Ak) fiber.card).symm
    have hisoR := triIso_triTensorPow_triRotate (triRotate T) n
    exact (hisoL.triRestrictsTo.trans hr).trans hisoR.symm.triRestrictsTo
  have hkron : TriRestrictsTo F (triCopySum (matMulTensor F Nk Nk Nk) (fiber.card ^ 3))
      (triTensorPow (triKron T (triKron (triRotate T) (triRotate (triRotate T)))) n) := by
    have h012 := hres0.triKron (hres1.triKron hres2)
    have hisoL1 := triIso_triCopySum_triCopySum_triKron
      (matMulTensor F Bk Ck Ak) (matMulTensor F Ck Ak Bk) fiber.card fiber.card
    have hisoL2 := (TriIso.refl (triCopySum (matMulTensor F Ak Bk Ck) fiber.card)).triKron hisoL1
    have hisoL3 := triIso_triCopySum_triCopySum_triKron
      (matMulTensor F Ak Bk Ck)
      (triKron (matMulTensor F Bk Ck Ak) (matMulTensor F Ck Ak Bk))
      fiber.card (fiber.card * fiber.card)
    have hisoL4 : TriIso (triCopySum (triKron (matMulTensor F Ak Bk Ck)
          (triKron (matMulTensor F Bk Ck Ak) (matMulTensor F Ck Ak Bk)))
          (fiber.card * (fiber.card * fiber.card)))
        (triCopySum (matMulTensor F Nk Nk Nk) (fiber.card ^ 3)) := by
      have hisoM := (TriIso.refl (matMulTensor F Ak Bk Ck)).triKron
        (triIso_matMulTensor_triKron F Bk Ck Ak Ck Ak Bk) |>.trans
        (triIso_matMulTensor_triKron F Ak Bk Ck (Bk * Ck) (Ck * Ak) (Ak * Bk))
      have hcard3 : fiber.card * (fiber.card * fiber.card) = fiber.card ^ 3 := by ring
      have hNkA : Ak * (Bk * Ck) = Nk := by rw [hNk_eq]; ring
      have hNkB : Bk * (Ck * Ak) = Nk := by rw [hNk_eq]; ring
      have hNkC : Ck * (Ak * Bk) = Nk := by rw [hNk_eq]; ring
      have hisoFin : TriIso (matMulTensor F (Ak * (Bk * Ck)) (Bk * (Ck * Ak)) (Ck * (Ak * Bk)))
          (matMulTensor F Nk Nk Nk) := by
        rw [hNkA, hNkB, hNkC]; exact TriIso.refl _
      rcases triIso_iff.mp (hisoM.trans hisoFin) with ⟨eX', eY', eZ', he'⟩
      refine triIso_iff.mpr ⟨Equiv.prodCongr (finCongr hcard3) eX',
        Equiv.prodCongr (finCongr hcard3) eY',
        Equiv.prodCongr (finCongr hcard3) eZ', fun ⟨a₁, x⟩ ⟨b₁, y⟩ ⟨c₁, z⟩ ↦ ?_⟩
      simp only [triCopySum_apply, Equiv.prodCongr_apply, Prod.map_apply]
      have hab : a₁ = b₁ ↔ finCongr hcard3 a₁ = finCongr hcard3 b₁ :=
        (finCongr hcard3).injective.eq_iff.symm
      have hbc : b₁ = c₁ ↔ finCongr hcard3 b₁ = finCongr hcard3 c₁ :=
        (finCongr hcard3).injective.eq_iff.symm
      split_ifs with h₁ h₂ h₃
      · exact he' x y z
      · exact absurd ⟨hab.mp h₁.1, hbc.mp h₁.2⟩ h₂
      · exact absurd ⟨hab.mpr h₃.1, hbc.mpr h₃.2⟩ h₁
      · rfl
    have hisoR := ((TriIso.refl (triTensorPow T n)).triKron
        (triIso_triTensorPow_triKron (triRotate T) (triRotate (triRotate T)) n).symm).trans
      (triIso_triTensorPow_triKron T
        (triKron (triRotate T) (triRotate (triRotate T))) n).symm
    exact ((hisoL2.trans hisoL3).trans hisoL4).symm.triRestrictsTo.trans
      (h012.trans hisoR.triRestrictsTo)
  have hS_le : asymptoticTriRank F
      (triTensorPow (triKron T (triKron (triRotate T) (triRotate (triRotate T)))) n) ≤
      (r : ℝ) ^ (3 * n) := by
    have hpow := (asymptoticTriRank_triKron_le F T
      (triKron (triRotate T) (triRotate (triRotate T)))).trans
      (mul_le_mul_of_nonneg_left (asymptoticTriRank_triKron_le F (triRotate T)
        (triRotate (triRotate T))) (asymptoticTriRank_nonneg F T))
    simp only [asymptoticTriRank_triRotate] at hpow
    have hpow' : asymptoticTriRank F
        (triKron T (triKron (triRotate T) (triRotate (triRotate T)))) ≤ (r : ℝ) ^ 3 :=
      hpow.trans (by
        calc
          asymptoticTriRank F T * (asymptoticTriRank F T * asymptoticTriRank F T) ≤
              (r : ℝ) * ((r : ℝ) * (r : ℝ)) :=
            mul_le_mul hR (mul_le_mul hR hR (asymptoticTriRank_nonneg F T) (Nat.cast_nonneg r))
              (mul_nonneg (asymptoticTriRank_nonneg F T) (asymptoticTriRank_nonneg F T))
              (Nat.cast_nonneg r)
          _ = (r : ℝ) ^ 3 := by ring)
    rcases eq_or_ne n 0 with rfl | hn0
    · simp only [mul_zero, pow_zero]
      have htri : triRank F (triTensorPow
          (triKron T (triKron (triRotate T) (triRotate (triRotate T)))) 0) ≤ 1 := by
        have hiso : TriIso (triTensorPow
            (triKron T (triKron (triRotate T) (triRotate (triRotate T)))) 0)
            (fun _ : Unit × Unit × Unit ↦ (1 : F)) :=
          triIso_iff.mpr ⟨Equiv.equivPUnit _, Equiv.equivPUnit _, Equiv.equivPUnit _,
            fun _ _ _ ↦ by simp [triTensorPow_apply]⟩
        rw [hiso.triRank_eq]
        exact (triRank_le_iff F).mpr ((hasTriRankAtMost_iff F).mpr
          ⟨fun _ _ ↦ 1, fun _ _ ↦ 1, fun _ _ ↦ 1, fun _ _ _ ↦ by simp⟩)
      exact (asymptoticTriRank_le_triRank F _).trans (by exact_mod_cast htri)
    · rw [asymptoticTriRank_triTensorPow F _ hn0]
      have hpow_eq : ((r : ℝ) ^ (3 : ℕ)) ^ n = (r : ℝ) ^ (3 * n) := (pow_mul (r : ℝ) 3 n).symm
      rw [← hpow_eq]
      exact pow_le_pow_left₀ (asymptoticTriRank_nonneg F _) hpow' n
  have hcopy_le : ((fiber.card ^ 3 : ℕ) : ℝ) * (Nk : ℝ) ^ matMulExp F ≤ (r : ℝ) ^ (3 * n) :=
    (mul_rpow_matMulExp_le_asymptoticTriRank_triCopySum F
      (Nat.pow_pos hcard_pos) hNk_pos).trans
      ((asymptoticTriRank_le_of_triRestrictsTo F hkron).trans hS_le)
  have hcube : ((fiber.card : ℝ) * (Nk : ℝ) ^ (matMulExp F / 3)) ^ (3 : ℕ) ≤
      ((r : ℝ) ^ n) ^ (3 : ℕ) := by
    calc
      ((fiber.card : ℝ) * (Nk : ℝ) ^ (matMulExp F / 3)) ^ (3 : ℕ) =
          ((fiber.card ^ 3 : ℕ) : ℝ) * ((Nk : ℝ) ^ (matMulExp F / 3)) ^ (3 : ℝ) := by
        rw [mul_pow, Nat.cast_pow, ← Real.rpow_natCast ((Nk : ℝ) ^ _)]
        rfl
      _ = ((fiber.card ^ 3 : ℕ) : ℝ) * (Nk : ℝ) ^ matMulExp F := by
        congr 1
        rw [← Real.rpow_mul (Nat.cast_nonneg _), div_mul_cancel₀ _ (by norm_num)]
      _ ≤ (r : ℝ) ^ (3 * n) := hcopy_le
      _ = ((r : ℝ) ^ n) ^ (3 : ℕ) := by rw [← pow_mul, mul_comm n 3]
  exact le_of_pow_le_pow_left₀ (by norm_num) (pow_nonneg (Nat.cast_nonneg r) n) hcube

/-- Unconstrained form of **Schönhage's Asymptotic Sum Inequality** without requiring
`τ ∈ [2/3, 1]` explicitly (implied automatically when `m < r`). -/
theorem matMulExp_le_three_mul_of_sum_rpow_eq (F : Type*) [Field F] {m r : ℕ}
    (hmr : m < r) (a b c : Fin m → ℕ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hc : ∀ i, 0 < c i)
    (hR : asymptoticTriRank F (triSigmaDirectSum fun i ↦ matMulTensor F (a i) (b i) (c i)) ≤ r)
    {τ : ℝ} (hτeq : ∑ i : Fin m, ((a i * b i * c i : ℕ) : ℝ) ^ τ = (r : ℝ)) :
    matMulExp F ≤ 3 * τ := by
  classical
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm0' : m = 0 := by omega
    subst hm0'
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hτeq
    have : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hmr
    linarith
  have hex_ge2 : ∃ i₀ : Fin m, 2 ≤ a i₀ * b i₀ * c i₀ := by
    by_contra hle1
    push Not at hle1
    have h1 : ∀ i : Fin m, a i * b i * c i = 1 := fun i ↦
      le_antisymm (Nat.lt_succ_iff.mp (hle1 i))
        (Left.one_le_mul (Left.one_le_mul (ha i) (hb i)) (hc i))
    have hsum_eq : ∑ i : Fin m, ((a i * b i * c i : ℕ) : ℝ) ^ τ = (m : ℝ) := by
      simp [h1]
    rw [hsum_eq] at hτeq
    have : (m : ℝ) < (r : ℝ) := by exact_mod_cast hmr
    linarith
  set τ' := matMulExp F / 3
  have hsum_le : ∑ i : Fin m, ((a i * b i * c i : ℕ) : ℝ) ^ τ' ≤ (r : ℝ) := by
    set S := ∑ i : Fin m, ((a i * b i * c i : ℕ) : ℝ) ^ τ'
    have hS_pow : ∀ n : ℕ, 1 ≤ n →
        S ^ n ≤ ((n + 1 : ℝ) ^ m) * (r : ℝ) ^ n := fun n hn ↦ by
      let img : Finset (Fin m → ℕ) := Finset.univ.image (hist (m := m) (n := n))
      have hpow_eq : S ^ n = ∑ k ∈ img,
          ((Finset.univ.filter fun f : Fin n → Fin m ↦ hist f = k).card : ℝ) *
            ((∏ i : Fin m, (a i * b i * c i) ^ k i : ℕ) : ℝ) ^ τ' := by
        dsimp only [S]
        rw [Finset.sum_pow']
        have hpi : (Fintype.piFinset fun _ : Fin n ↦ (Finset.univ : Finset (Fin m))) =
            Finset.univ := by
          ext f; simp
        rw [hpi, ← Finset.sum_fiberwise_of_maps_to
          (s := (Finset.univ : Finset (Fin n → Fin m))) (t := img) (g := hist)
          (fun f _ ↦ Finset.mem_image_of_mem hist (Finset.mem_univ f))]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hterm : ∀ f ∈ Finset.univ.filter (fun f : Fin n → Fin m ↦ hist f = k),
            (∏ l : Fin n, ((a (f l) * b (f l) * c (f l) : ℕ) : ℝ) ^ τ') =
              ((∏ i : Fin m, (a i * b i * c i) ^ k i : ℕ) : ℝ) ^ τ' := by
          intro f hf
          have hfk : hist f = k := (Finset.mem_filter.mp hf).2
          rw [prod_real_eq_prod_pow_hist f (fun i ↦ ((a i * b i * c i : ℕ) : ℝ) ^ τ'), hfk]
          push_cast
          rw [finset_prod_rpow _ _ _ (fun i _ ↦ by positivity)]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
            ← Real.rpow_mul (by positivity), mul_comm τ' (k i : ℝ)]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      have hcard_img : (img.card : ℝ) ≤ (n + 1 : ℝ) ^ m := by
        have hsub : img ⊆ Fintype.piFinset fun _ : Fin m ↦ Finset.range (n + 1) := by
          intro k hk
          rcases Finset.mem_image.mp hk with ⟨f, -, rfl⟩
          rw [Fintype.mem_piFinset]
          intro i
          rw [Finset.mem_range, Nat.lt_succ_iff]
          have hsum := sum_hist f
          calc
            hist f i ≤ ∑ j : Fin m, hist f j :=
              Finset.single_le_sum (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ i)
            _ = n := hsum
        have hle := Finset.card_le_card hsub
        rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_range,
          Finset.card_univ, Fintype.card_fin] at hle
        exact_mod_cast hle
      rw [hpow_eq]
      calc
        ∑ k ∈ img, ((Finset.univ.filter fun f : Fin n → Fin m ↦ hist f = k).card : ℝ) *
            ((∏ i : Fin m, (a i * b i * c i) ^ k i : ℕ) : ℝ) ^ τ' ≤
            ∑ _k ∈ img, (r : ℝ) ^ n :=
          Finset.sum_le_sum fun k _ ↦ card_cube_mul_rpow_le_of_triRestrictsTo F a b c ha hb hc hR k
        _ = (img.card : ℝ) * (r : ℝ) ^ n := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (n + 1 : ℝ) ^ m * (r : ℝ) ^ n :=
          mul_le_mul_of_nonneg_right hcard_img (pow_nonneg (Nat.cast_nonneg r) n)
    have hS_n : ∀ n : ℕ, 1 ≤ n →
        S ≤ ((n + 1 : ℝ) ^ (n : ℝ)⁻¹) ^ m * (r : ℝ) := fun n hn ↦ by
      have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ by positivity
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h1 := Real.rpow_le_rpow (pow_nonneg hS0 n) (hS_pow n hn)
        (inv_nonneg.mpr (Nat.cast_nonneg n))
      rw [← Real.rpow_natCast S n, ← Real.rpow_mul hS0, mul_inv_cancel₀ hn0, Real.rpow_one,
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast ((r : ℝ)) n, ← Real.rpow_mul (Nat.cast_nonneg r),
        mul_inv_cancel₀ hn0, Real.rpow_one,
        ← Real.rpow_natCast (n + 1 : ℝ) m, ← Real.rpow_mul (by positivity),
        mul_comm (m : ℝ) (n : ℝ)⁻¹, Real.rpow_mul (by positivity), Real.rpow_natCast] at h1
      exact h1
    have htend_root : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ) ^ (n : ℝ)⁻¹) ^ m * (r : ℝ))
        atTop (𝓝 ((1 : ℝ) ^ m * (r : ℝ))) := by
      refine Tendsto.mul (Tendsto.pow ?_ m) tendsto_const_nhds
      have hlog : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (n + 1 : ℝ)) atTop (𝓝 0) := by
        have hzero : Tendsto (fun _n : ℕ ↦ (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
        have hup : Tendsto (fun n : ℕ ↦ (2 * Real.sqrt 2 : ℝ) * (Real.sqrt (n : ℝ))⁻¹)
            atTop (𝓝 0) := by
          have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop :=
            Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
          simpa using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hsqrt)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hzero hup ?_ ?_
        · filter_upwards [eventually_ge_atTop 1] with n hn
          exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
            (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n + 1)))
        · filter_upwards [eventually_ge_atTop 1] with n hn
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
          have hlog_sq : Real.log ((n : ℝ) + 1) = 2 * Real.log (Real.sqrt ((n : ℝ) + 1)) := by
            rw [← Real.log_rpow (Real.sqrt_pos.mpr (by positivity)),
              show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
              Real.sq_sqrt (by positivity)]
          have hlog_le : Real.log (Real.sqrt ((n : ℝ) + 1)) ≤ Real.sqrt ((n : ℝ) + 1) :=
            (Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by positivity))).trans (by linarith)
          have hsq_le : Real.sqrt ((n : ℝ) + 1) ≤ Real.sqrt 2 * Real.sqrt (n : ℝ) := by
            have hn1 : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
              have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
              linarith
            calc
              Real.sqrt ((n : ℝ) + 1) ≤ Real.sqrt (2 * (n : ℝ)) := Real.sqrt_le_sqrt hn1
              _ = Real.sqrt 2 * Real.sqrt (n : ℝ) := Real.sqrt_mul (by norm_num) _
          have hdiv : (n : ℝ)⁻¹ * (2 * Real.sqrt 2 * Real.sqrt (n : ℝ)) =
              2 * Real.sqrt 2 * (Real.sqrt (n : ℝ))⁻¹ := by
            have hnsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
              Real.mul_self_sqrt hn_pos.le
            have hsr0 : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
            calc
              (n : ℝ)⁻¹ * (2 * Real.sqrt 2 * Real.sqrt (n : ℝ)) =
                  (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ))⁻¹ *
                    (2 * Real.sqrt 2 * Real.sqrt (n : ℝ)) := by rw [hnsq]
              _ = 2 * Real.sqrt 2 * (Real.sqrt (n : ℝ))⁻¹ := by field_simp
          calc
            (n : ℝ)⁻¹ * Real.log ((n : ℝ) + 1) =
                (n : ℝ)⁻¹ * (2 * Real.log (Real.sqrt ((n : ℝ) + 1))) := by rw [hlog_sq]
            _ ≤ (n : ℝ)⁻¹ * (2 * Real.sqrt ((n : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hn_pos.le)
            _ ≤ (n : ℝ)⁻¹ * (2 * (Real.sqrt 2 * Real.sqrt (n : ℝ))) :=
              mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hn_pos.le)
            _ = (n : ℝ)⁻¹ * (2 * Real.sqrt 2 * Real.sqrt (n : ℝ)) := by ring_nf
            _ = 2 * Real.sqrt 2 * (Real.sqrt (n : ℝ))⁻¹ := hdiv
      have hexp := Real.continuous_exp.continuousAt.tendsto.comp hlog
      rw [Real.exp_zero] at hexp
      refine hexp.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
      dsimp only [Function.comp_def]
      rw [Real.rpow_def_of_pos (by positivity), mul_comm]
    have hlim := ge_of_tendsto htend_root (eventually_atTop.mpr ⟨1, hS_n⟩)
    simpa only [one_pow, one_mul] using hlim
  have hτ_le : τ' ≤ τ := by
    by_contra hlt
    push Not at hlt
    obtain ⟨i₀, hi₀⟩ := hex_ge2
    have hlt_strict : ((a i₀ * b i₀ * c i₀ : ℕ) : ℝ) ^ τ <
        ((a i₀ * b i₀ * c i₀ : ℕ) : ℝ) ^ τ' :=
      Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast (by omega : 1 < a i₀ * b i₀ * c i₀)) hlt
    have hle_all : ∀ i : Fin m, ((a i * b i * c i : ℕ) : ℝ) ^ τ ≤
        ((a i * b i * c i : ℕ) : ℝ) ^ τ' := fun i ↦
      Real.rpow_le_rpow_of_exponent_le
        (by exact_mod_cast Left.one_le_mul (Left.one_le_mul (ha i) (hb i)) (hc i)) hlt.le
    have hsum_strict : ∑ i : Fin m, ((a i * b i * c i : ℕ) : ℝ) ^ τ <
        ∑ i : Fin m, ((a i * b i * c i : ℕ) : ℝ) ^ τ' :=
      Finset.sum_lt_sum (fun i _ ↦ hle_all i) ⟨i₀, Finset.mem_univ i₀, hlt_strict⟩
    linarith
  have hdiv : matMulExp F / 3 ≤ τ := hτ_le
  linarith

/-- **Schönhage's Asymptotic Sum Inequality** (Schönhage 1981, Theorem 7.1):
if `m < r`, `a_i, b_i, c_i ≥ 1`, `asymptoticTriRank F (⨁ i, ⟨a_i, b_i, c_i⟩) ≤ r`, and
`τ ∈ [2/3, 1]` satisfies `∑ i, (a_i * b_i * c_i) ^ τ = r`, then `matMulExp F ≤ 3 * τ`. -/
theorem schonhage_asymptotic_sum_inequality (F : Type*) [Field F] {m r : ℕ}
    (hmr : m < r) (a b c : Fin m → ℕ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hc : ∀ i, 0 < c i)
    (hR : asymptoticTriRank F (triSigmaDirectSum fun i ↦ matMulTensor F (a i) (b i) (c i)) ≤ r)
    {τ : ℝ} (_ : τ ∈ Set.Icc (2 / 3 : ℝ) 1)
    (hτeq : ∑ i : Fin m, ((a i * b i * c i : ℕ) : ℝ) ^ τ = (r : ℝ)) :
    matMulExp F ≤ 3 * τ :=
  matMulExp_le_three_mul_of_sum_rpow_eq F hmr a b c ha hb hc hR hτeq

end Schonhage

end Vendor.PaperLib.PiTensorProduct
