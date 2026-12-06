/-
Copyright (c) 2026 Google LLC / The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Adapted from Google DeepMind `formal-papers` (`PaperLib`): `PaperLib/LinearAlgebra/PiTensorProduct/AsymptoticRank.lean`.
Modifications: stripped `module`/`public` syntax and prefixed namespace under `Vendor.PaperLib`.
-/

import Vendor.PaperLib.PiTensorProduct.CoordinateTriTensor
import Mathlib.Analysis.Subadditive

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Finset.Powerset

/-!
# Asymptotic Tensor Rank for Coordinate 3-Tensors

This module develops Strassen's asymptotic tensor rank `PaperLib.PiTensorProduct.asymptoticTriRank`
for coordinate 3-tensors `X × Y × Z → R` over finite coordinate sets and commutative semirings via
Fekete's lemma (`Submultiplicative.lim`) under standard Lean axioms, establishing:

1. Convergence `tendsto_asymptoticTriRank` and bounds `(triRank R (T^{\otimes m}))^(1/m)`.
2. Invariance under coordinate isomorphism `TriIso` and cyclic rotation `triRotate`,
   submultiplicativity under Kronecker products `triKron`, homogeneity
   `asymptoticTriRank_triTensorPow`, monotonicity under Strassen restriction `TriRestrictsTo`,
   copy-sum scaling `asymptoticTriRank_triCopySum_le`, and direct-sum subadditivity
   `asymptoticTriRank_triDirectSum_le`.
3. Nonzero lower bound `1 ≤ asymptoticTriRank R T` over nontrivial domains without zero divisors,
   and exact evaluation `asymptoticTriRank F (M ⊙ ⟨1,1,1⟩) = M` over fields.

## Main definitions

* `PaperLib.PiTensorProduct.asymptoticTriRank`: Strassen's asymptotic tensor rank
  `lim_{n → ∞} R(T^{\otimes n})^{1/n}` defined via Fekete's lemma.

## Main results

* `PaperLib.PiTensorProduct.submultiplicative_triRank`: submultiplicativity of
  `n ↦ triRank R (T^{\otimes n})`.
* `PaperLib.PiTensorProduct.tendsto_asymptoticTriRank`,
  `PaperLib.PiTensorProduct.asymptoticTriRank_le_triRank_rpow`,
  `PaperLib.PiTensorProduct.asymptoticTriRank_le_triRank`: convergence and finite-power upper
  bounds.
* `PaperLib.PiTensorProduct.TriIso.asymptoticTriRank_eq`,
  `PaperLib.PiTensorProduct.asymptoticTriRank_triRotate`,
  `PaperLib.PiTensorProduct.asymptoticTriRank_triKron_le`,
  `PaperLib.PiTensorProduct.asymptoticTriRank_triTensorPow`,
  `PaperLib.PiTensorProduct.asymptoticTriRank_le_of_triRestrictsTo`: invariance and algebraic
  properties.
* `PaperLib.PiTensorProduct.asymptoticTriRank_triCopySum_le`,
  `PaperLib.PiTensorProduct.asymptoticTriRank_triDirectSum_le`,
  `PaperLib.PiTensorProduct.one_le_asymptoticTriRank_of_ne_zero`,
  `PaperLib.PiTensorProduct.asymptoticTriRank_triCopySum_unit`: direct-sum subadditivity and lower
  bounds.

## References

* V. Strassen, *Relative bilinear complexity and matrix multiplication*, J. Reine Angew. Math.
  **375/376** (1987), 406–443 (`doi:10.1515/crll.1987.375-376.406`).
* V. Strassen, *The asymptotic spectrum of tensors*, J. Reine Angew. Math. **384** (1988), 102–152
  (`doi:10.1515/crll.1988.384.102`).
* P. Bürgisser, M. Clausen, and M. A. Shokrollahi, *Algebraic Complexity Theory*, Grundlehren der
  mathematischen Wissenschaften, vol. 315, Springer, 1997, Ch. 15 (ISBN 978-3-540-60582-9).
-/


open Filter Topology

namespace Vendor.PaperLib.PiTensorProduct

/-! ### Asymptotic tensor rank via Fekete's lemma -/

section AsymptoticTriRank

/-- Submultiplicativity of `n ↦ triRank R (T^{\otimes n})` over any commutative semiring `R`. -/
theorem submultiplicative_triRank (R : Type*) [CommSemiring R] {X Y Z : Type*}
    [Finite X] [Finite Y] [Finite Z] (T : X × Y × Z → R) :
    Submultiplicative (fun n : ℕ ↦ (triRank R (triTensorPow T n) : ℝ)) := by
  intro m n
  have h1 : triRank R (triTensorPow T (m + n)) =
      triRank R (triKron (triTensorPow T m) (triTensorPow T n)) :=
    (triIso_triTensorPow_add T m n).triRank_eq
  have h2 := triRank_triKron_le (R := R) (triTensorPow T m) (triTensorPow T n)
  rw [← Nat.cast_mul]
  exact Nat.cast_le.mpr (h1 ▸ h2)

/-- The asymptotic rank `lim_{n → ∞} R(T^{\otimes n})^{1/n}` defined via Fekete's lemma. -/
noncomputable def asymptoticTriRank (R : Type*) [CommSemiring R] {X Y Z : Type*}
    [Finite X] [Finite Y] [Finite Z] (T : X × Y × Z → R) : ℝ :=
  (submultiplicative_triRank R T).lim

/-- Asymptotic rank is always nonnegative. -/
theorem asymptoticTriRank_nonneg (R : Type*) [CommSemiring R] {X Y Z : Type*}
    [Finite X] [Finite Y] [Finite Z] (T : X × Y × Z → R) :
    0 ≤ asymptoticTriRank R T := by
  refine Real.sInf_nonneg ?_
  rintro - ⟨n, -, rfl⟩
  exact Real.rpow_nonneg (Nat.cast_nonneg _) _

/-- Convergence of `R(T^{\otimes n})^{1/n}` to `asymptoticTriRank R T` by Fekete's lemma. -/
theorem tendsto_asymptoticTriRank (R : Type*) [CommSemiring R] {X Y Z : Type*}
    [Finite X] [Finite Y] [Finite Z] (T : X × Y × Z → R) :
    Tendsto (fun n : ℕ ↦ (triRank R (triTensorPow T n) : ℝ) ^ (n : ℝ)⁻¹)
      atTop (𝓝 (asymptoticTriRank R T)) :=
  (submultiplicative_triRank R T).tendsto_lim fun _ ↦ Nat.cast_nonneg _

/-- For every `m ≠ 0`, `asymptoticTriRank R T ≤ (triRank R (T^{\otimes m})) ^ (m⁻¹)`. -/
theorem asymptoticTriRank_le_triRank_rpow (R : Type*) [CommSemiring R] {X Y Z : Type*}
    [Finite X] [Finite Y] [Finite Z] (T : X × Y × Z → R) {m : ℕ} (hm : m ≠ 0) :
    asymptoticTriRank R T ≤ (triRank R (triTensorPow T m) : ℝ) ^ (m : ℝ)⁻¹ :=
  (submultiplicative_triRank R T).lim_le_rpow (fun _ ↦ Nat.cast_nonneg _) hm

/-- Asymptotic rank is at most tensor rank: `asymptoticTriRank R T ≤ triRank R T`. -/
theorem asymptoticTriRank_le_triRank (R : Type*) [CommSemiring R] {X Y Z : Type*}
    [Finite X] [Finite Y] [Finite Z] (T : X × Y × Z → R) :
    asymptoticTriRank R T ≤ (triRank R T : ℝ) := by
  have h := asymptoticTriRank_le_triRank_rpow R T one_ne_zero
  rwa [(triIso_triTensorPow_one T).triRank_eq, Nat.cast_one, inv_one, Real.rpow_one] at h

@[simp]
theorem asymptoticTriRank_zero (R : Type*) [CommSemiring R] {X Y Z : Type*}
    [Finite X] [Finite Y] [Finite Z] :
    asymptoticTriRank R (0 : X × Y × Z → R) = 0 := by
  have hle : asymptoticTriRank R (0 : X × Y × Z → R) ≤ 0 := by
    simpa using asymptoticTriRank_le_triRank R (0 : X × Y × Z → R)
  exact le_antisymm hle (asymptoticTriRank_nonneg R 0)

/-- Isomorphic coordinate 3-tensors have equal asymptotic rank. -/
theorem TriIso.asymptoticTriRank_eq {R : Type*} [CommSemiring R]
    {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Type*}
    [Finite X₁] [Finite Y₁] [Finite Z₁] [Finite X₂] [Finite Y₂] [Finite Z₂]
    {T₁ : X₁ × Y₁ × Z₁ → R} {T₂ : X₂ × Y₂ × Z₂ → R} (h : TriIso T₁ T₂) :
    asymptoticTriRank R T₁ = asymptoticTriRank R T₂ := by
  have heq : (fun n : ℕ ↦
        (triRank R (_root_.Vendor.PaperLib.PiTensorProduct.triTensorPow T₁ n) : ℝ) ^ (n : ℝ)⁻¹) =
      (fun n : ℕ ↦
        (triRank R (_root_.Vendor.PaperLib.PiTensorProduct.triTensorPow T₂ n) : ℝ) ^ (n : ℝ)⁻¹) := by
    ext n; rw [(TriIso.triTensorPow h n).triRank_eq]
  exact tendsto_nhds_unique (tendsto_asymptoticTriRank R T₁)
    (heq ▸ tendsto_asymptoticTriRank R T₂)

@[simp]
theorem asymptoticTriRank_triRotate (R : Type*) [CommSemiring R] {X Y Z : Type*}
    [Finite X] [Finite Y] [Finite Z] (T : X × Y × Z → R) :
    asymptoticTriRank R (triRotate T) = asymptoticTriRank R T := by
  have heq : (fun n : ℕ ↦ (triRank R (triTensorPow (triRotate T) n) : ℝ) ^ (n : ℝ)⁻¹) =
      (fun n : ℕ ↦ (triRank R (triTensorPow T n) : ℝ) ^ (n : ℝ)⁻¹) := by
    ext n; rw [(triIso_triTensorPow_triRotate T n).triRank_eq, triRank_triRotate]
  exact tendsto_nhds_unique (tendsto_asymptoticTriRank R (triRotate T))
    (heq ▸ tendsto_asymptoticTriRank R T)

/-- Submultiplicativity of asymptotic rank under Kronecker products. -/
theorem asymptoticTriRank_triKron_le (R : Type*) [CommSemiring R]
    {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Type*}
    [Finite X₁] [Finite Y₁] [Finite Z₁] [Finite X₂] [Finite Y₂] [Finite Z₂]
    (T₁ : X₁ × Y₁ × Z₁ → R) (T₂ : X₂ × Y₂ × Z₂ → R) :
    asymptoticTriRank R (triKron T₁ T₂) ≤ asymptoticTriRank R T₁ * asymptoticTriRank R T₂ := by
  refine le_of_tendsto_of_tendsto (tendsto_asymptoticTriRank R (triKron T₁ T₂))
    ((tendsto_asymptoticTriRank R T₁).mul (tendsto_asymptoticTriRank R T₂)) ?_
  filter_upwards with n
  have hrk : (triRank R (triTensorPow (triKron T₁ T₂) n) : ℝ) ≤
      (triRank R (triTensorPow T₁ n) : ℝ) * (triRank R (triTensorPow T₂ n) : ℝ) := by
    rw [(triIso_triTensorPow_triKron T₁ T₂ n).triRank_eq, ← Nat.cast_mul]
    exact Nat.cast_le.mpr (triRank_triKron_le _ _)
  calc
    (triRank R (triTensorPow (triKron T₁ T₂) n) : ℝ) ^ (n : ℝ)⁻¹ ≤
        ((triRank R (triTensorPow T₁ n) : ℝ) *
          (triRank R (triTensorPow T₂ n) : ℝ)) ^ (n : ℝ)⁻¹ :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hrk (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = _ := Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Homogeneity of asymptotic rank under positive Kronecker powers. -/
theorem asymptoticTriRank_triTensorPow (R : Type*) [CommSemiring R] {X Y Z : Type*}
    [Finite X] [Finite Y] [Finite Z] (T : X × Y × Z → R) {m : ℕ} (hm : m ≠ 0) :
    asymptoticTriRank R (triTensorPow T m) = (asymptoticTriRank R T) ^ m := by
  have hmul : Tendsto (fun k : ℕ ↦ m * k) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦
      ⟨b, fun x hx ↦ hx.trans (Nat.le_mul_of_pos_left x (Nat.pos_of_ne_zero hm))⟩
  have hsub : Tendsto (fun k : ℕ ↦ (triRank R (triTensorPow T (m * k)) : ℝ) ^ ((m * k : ℕ) : ℝ)⁻¹)
      atTop (𝓝 (asymptoticTriRank R T)) :=
    (tendsto_asymptoticTriRank R T).comp hmul
  refine tendsto_nhds_unique (tendsto_asymptoticTriRank R (triTensorPow T m)) ?_
  refine (hsub.pow m).congr' ((eventually_ne_atTop 0).mono fun k hk ↦ ?_)
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  dsimp only
  rw [(triIso_triTensorPow_mul T m k).triRank_eq, ← Real.rpow_natCast,
    ← Real.rpow_mul (Nat.cast_nonneg _)]
  congr 1; push_cast; field_simp

/-- Monotonicity of asymptotic rank under Strassen restriction. -/
theorem asymptoticTriRank_le_of_triRestrictsTo (R : Type*) [CommSemiring R]
    {X Y Z X' Y' Z' : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    [Finite X'] [Finite Y'] [Finite Z']
    {T' : X' × Y' × Z' → R} {T : X × Y × Z → R} (h : TriRestrictsTo R T' T) :
    asymptoticTriRank R T' ≤ asymptoticTriRank R T := by
  refine le_of_tendsto_of_tendsto (tendsto_asymptoticTriRank R T')
    (tendsto_asymptoticTriRank R T) ?_
  filter_upwards with n
  exact Real.rpow_le_rpow (Nat.cast_nonneg _)
    (Nat.cast_le.mpr (triRank_le_of_triRestrictsTo (h.triTensorPow n)))
    (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- Asymptotic rank of `M ⊙ T` is at most `M * asymptoticTriRank R T`. -/
theorem asymptoticTriRank_triCopySum_le (R : Type*) [CommSemiring R] {X Y Z : Type*}
    [Finite X] [Finite Y] [Finite Z] (T : X × Y × Z → R) (M : ℕ) :
    asymptoticTriRank R (triCopySum T M) ≤ (M : ℝ) * asymptoticTriRank R T := by
  have hconst : Tendsto (fun n : ℕ ↦ (M : ℝ) * (triRank R (triTensorPow T n) : ℝ) ^ (n : ℝ)⁻¹)
      atTop (𝓝 ((M : ℝ) * asymptoticTriRank R T)) :=
    tendsto_const_nhds.mul (tendsto_asymptoticTriRank R T)
  refine le_of_tendsto_of_tendsto (tendsto_asymptoticTriRank R (triCopySum T M)) hconst ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hle : (triRank R (triTensorPow (triCopySum T M) n) : ℝ) ≤
      (M : ℝ) ^ n * (triRank R (triTensorPow T n) : ℝ) := by
    rw [(triIso_triCopySum_triTensorPow T M n).triRank_eq]
    exact_mod_cast triRank_triCopySum_le (R := R) (triTensorPow T n) (M ^ n)
  calc
    (triRank R (triTensorPow (triCopySum T M) n) : ℝ) ^ (n : ℝ)⁻¹ ≤
        ((M : ℝ) ^ n * (triRank R (triTensorPow T n) : ℝ)) ^ (n : ℝ)⁻¹ :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hle (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = ((M : ℝ) ^ n) ^ (n : ℝ)⁻¹ * (triRank R (triTensorPow T n) : ℝ) ^ (n : ℝ)⁻¹ :=
      Real.mul_rpow (pow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)
    _ = (M : ℝ) * (triRank R (triTensorPow T n) : ℝ) ^ (n : ℝ)⁻¹ := by
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]

private def getLeft {A B : Type*} : ∀ s : A ⊕ B, s.isLeft → A
  | Sum.inl a, _ => a
  | Sum.inr _, h => False.elim (by simp at h)

private lemma inl_getLeft {A B : Type*} (s : A ⊕ B) (hs : s.isLeft) :
    Sum.inl (getLeft s hs) = s := by
  cases s with
  | inl a => rfl
  | inr b => simp at hs

private def getRight {A B : Type*} : ∀ s : A ⊕ B, ¬ s.isLeft → B
  | Sum.inl _, h => False.elim (by simp at h)
  | Sum.inr b, _ => b

private lemma inr_getRight {A B : Type*} (s : A ⊕ B) (hs : ¬ s.isLeft) :
    Sum.inr (getRight s hs) = s := by
  cases s with
  | inl a => simp at hs
  | inr b => rfl

private def projLeft {A B : Type*} {n : ℕ} (S : Finset (Fin n)) (eS : S ≃ Fin S.card)
    (f : Fin n → A ⊕ B) (hf : ∀ l : Fin n, l ∈ S ↔ (f l).isLeft) (i : Fin S.card) : A :=
  getLeft (f (eS.symm i).1) ((hf _).mp (eS.symm i).2)

private lemma projLeft_apply {A B : Type*} {n : ℕ} (S : Finset (Fin n)) (eS : S ≃ Fin S.card)
    (f : Fin n → A ⊕ B) (hf : ∀ l : Fin n, l ∈ S ↔ (f l).isLeft) (l : Fin n) (hl : l ∈ S) :
    Sum.inl (projLeft S eS f hf (eS ⟨l, hl⟩)) = f l :=
  (inl_getLeft _ _).trans (congrArg (fun p : S ↦ f p.1) (eS.symm_apply_apply ⟨l, hl⟩))

private def projRight {A B : Type*} {n : ℕ} (S : Finset (Fin n))
    (eSc : {l : Fin n // l ∉ S} ≃ Fin (n - S.card))
    (f : Fin n → A ⊕ B) (hf : ∀ l : Fin n, l ∈ S ↔ (f l).isLeft)
    (i : Fin (n - S.card)) : B :=
  getRight (f (eSc.symm i).1) (fun h ↦ (eSc.symm i).2 ((hf _).mpr h))

private lemma projRight_apply {A B : Type*} {n : ℕ} (S : Finset (Fin n))
    (eSc : {l : Fin n // l ∉ S} ≃ Fin (n - S.card))
    (f : Fin n → A ⊕ B) (hf : ∀ l : Fin n, l ∈ S ↔ (f l).isLeft) (l : Fin n) (hl : l ∉ S) :
    Sum.inr (projRight S eSc f hf (eSc ⟨l, hl⟩)) = f l :=
  (inr_getRight _ _).trans
    (congrArg (fun p : {l : Fin n // l ∉ S} ↦ f p.1) (eSc.symm_apply_apply ⟨l, hl⟩))

private lemma triTensorPow_triDirectSum_eq_zero {R X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Type*} [CommSemiring R]
    (T₁ : X₁ × Y₁ × Z₁ → R) (T₂ : X₂ × Y₂ × Z₂ → R) (n : ℕ) (S : Finset (Fin n))
    (x : Fin n → X₁ ⊕ X₂) (y : Fin n → Y₁ ⊕ Y₂) (z : Fin n → Z₁ ⊕ Z₂)
    (hcond : ∀ l : Fin n, l ∈ S ↔ (x l).isLeft ∧ (y l).isLeft ∧ (z l).isLeft)
    (hnot : ¬ ((∀ l, l ∈ S ↔ (x l).isLeft) ∧ (∀ l, l ∈ S ↔ (y l).isLeft) ∧
      (∀ l, l ∈ S ↔ (z l).isLeft))) :
    triTensorPow (triDirectSum T₁ T₂) n (x, y, z) = 0 := by
  have hex : ∃ l₀ : Fin n, ¬ (l₀ ∈ S ↔ (x l₀).isLeft) ∨ ¬ (l₀ ∈ S ↔ (y l₀).isLeft) ∨
      ¬ (l₀ ∈ S ↔ (z l₀).isLeft) := by
    by_contra h; push Not at h
    exact hnot ⟨fun l ↦ (h l).1, fun l ↦ (h l).2.1, fun l ↦ (h l).2.2⟩
  obtain ⟨l₀, hl₀⟩ := hex
  rw [triTensorPow_apply]
  refine Finset.prod_eq_zero (Finset.mem_univ l₀) ?_
  have hcl := hcond l₀
  refine triDirectSum_of_not_same T₁ T₂ (x l₀) (y l₀) (z l₀) ?_
  rcases hx : x l₀ with x₀ | x₀ <;> rcases hy : y l₀ with y₀ | y₀ <;>
    rcases hz : z l₀ with z₀ | z₀ <;> simp_all

private lemma triRank_ind_le {R : Type*} [CommSemiring R] {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Type*}
    [Finite X₁] [Finite Y₁] [Finite Z₁] [Finite X₂] [Finite Y₂] [Finite Z₂]
    (T₁ : X₁ × Y₁ × Z₁ → R) (T₂ : X₂ × Y₂ × Z₂ → R) (n : ℕ) (S : Finset (Fin n)) :
    triRank R (fun p : (Fin n → X₁ ⊕ X₂) × (Fin n → Y₁ ⊕ Y₂) × (Fin n → Z₁ ⊕ Z₂) ↦
      if ∀ l : Fin n, l ∈ S ↔ (p.1 l).isLeft ∧ (p.2.1 l).isLeft ∧ (p.2.2 l).isLeft then
        triTensorPow (triDirectSum T₁ T₂) n p
      else 0) ≤
      triRank R (triTensorPow T₁ S.card) * triRank R (triTensorPow T₂ (n - S.card)) := by
  classical
  obtain ⟨u₁, v₁, w₁, hT₁⟩ := (hasTriRankAtMost_iff R).mp
    (hasTriRankAtMost_triRank R (triTensorPow T₁ S.card))
  obtain ⟨u₂, v₂, w₂, hT₂⟩ := (hasTriRankAtMost_iff R).mp
    (hasTriRankAtMost_triRank R (triTensorPow T₂ (n - S.card)))
  let eS : S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  let eSc : {l : Fin n // l ∉ S} ≃ Fin (n - S.card) :=
    Fintype.equivFinOfCardEq
      (by rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe])
  let e : Fin (triRank R (triTensorPow T₁ S.card)) ×
      Fin (triRank R (triTensorPow T₂ (n - S.card))) ≃
      Fin (triRank R (triTensorPow T₁ S.card) * triRank R (triTensorPow T₂ (n - S.card))) :=
    finProdFinEquiv
  refine (triRank_le_iff R).mpr ((hasTriRankAtMost_iff R).mpr
    ⟨fun t x ↦ if hx : ∀ l, l ∈ S ↔ (x l).isLeft then
        u₁ (e.symm t).1 (projLeft S eS x hx) * u₂ (e.symm t).2 (projRight S eSc x hx)
      else 0,
    fun t y ↦ if hy : ∀ l, l ∈ S ↔ (y l).isLeft then
        v₁ (e.symm t).1 (projLeft S eS y hy) * v₂ (e.symm t).2 (projRight S eSc y hy)
      else 0,
    fun t z ↦ if hz : ∀ l, l ∈ S ↔ (z l).isLeft then
        w₁ (e.symm t).1 (projLeft S eS z hz) * w₂ (e.symm t).2 (projRight S eSc z hz)
      else 0, fun x y z ↦ ?_⟩)
  by_cases hxyz : (∀ l, l ∈ S ↔ (x l).isLeft) ∧ (∀ l, l ∈ S ↔ (y l).isLeft) ∧
      (∀ l, l ∈ S ↔ (z l).isLeft)
  · rcases hxyz with ⟨hx, hy, hz⟩
    have hcond : ∀ l : Fin n, l ∈ S ↔ (x l).isLeft ∧ (y l).isLeft ∧ (z l).isLeft :=
      fun l ↦ ⟨fun hl ↦ ⟨(hx l).mp hl, (hy l).mp hl, (hz l).mp hl⟩,
        fun h ↦ (hx l).mpr h.1⟩
    dsimp only
    rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hcond hnot, triTensorPow_apply,
      ← e.sum_comp, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply]
    calc
      (∏ l : Fin n, triDirectSum T₁ T₂ (x l, y l, z l))
          = (∏ l : {l : Fin n // l ∈ S}, triDirectSum T₁ T₂ (x l.1, y l.1, z l.1)) *
              (∏ l : {l : Fin n // l ∉ S}, triDirectSum T₁ T₂ (x l.1, y l.1, z l.1)) := by
            rw [← (Equiv.sumCompl (· ∈ S)).prod_comp, Fintype.prod_sum_type]
            rfl
      _ = (∏ i : Fin S.card, T₁ (projLeft S eS x hx i, projLeft S eS y hy i,
              projLeft S eS z hz i)) *
            (∏ i : Fin (n - S.card), T₂ (projRight S eSc x hx i, projRight S eSc y hy i,
              projRight S eSc z hz i)) := by
            congr 1
            · rw [← eS.prod_comp]
              refine Finset.prod_congr rfl fun l _ ↦ ?_
              rw [← projLeft_apply S eS x hx l.1 l.2, ← projLeft_apply S eS y hy l.1 l.2,
                ← projLeft_apply S eS z hz l.1 l.2]
              exact triDirectSum_inl _ _ _ _ _
            · rw [← eSc.prod_comp]
              refine Finset.prod_congr rfl fun l _ ↦ ?_
              rw [← projRight_apply S eSc x hx l.1 l.2, ← projRight_apply S eSc y hy l.1 l.2,
                ← projRight_apply S eSc z hz l.1 l.2]
              exact triDirectSum_inr _ _ _ _ _
      _ = (∑ a, u₁ a (projLeft S eS x hx) * v₁ a (projLeft S eS y hy) *
              w₁ a (projLeft S eS z hz)) *
            (∑ b, u₂ b (projRight S eSc x hx) * v₂ b (projRight S eSc y hy) *
              w₂ b (projRight S eSc z hz)) := by
            rw [← triTensorPow_apply T₁ S.card, ← triTensorPow_apply T₂ (n - S.card), hT₁, hT₂]
      _ = _ := by
            rw [Finset.sum_mul_sum]
            refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
            split_ifs
            ring
  · have hsum0 : (∑ t,
        (if hx : ∀ l, l ∈ S ↔ (x l).isLeft then
          u₁ (e.symm t).1 (projLeft S eS x hx) * u₂ (e.symm t).2 (projRight S eSc x hx)
        else 0) *
        (if hy : ∀ l, l ∈ S ↔ (y l).isLeft then
          v₁ (e.symm t).1 (projLeft S eS y hy) * v₂ (e.symm t).2 (projRight S eSc y hy)
        else 0) *
        (if hz : ∀ l, l ∈ S ↔ (z l).isLeft then
          w₁ (e.symm t).1 (projLeft S eS z hz) * w₂ (e.symm t).2 (projRight S eSc z hz)
        else 0)) = 0 := by
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      by_cases hx : ∀ l, l ∈ S ↔ (x l).isLeft
      · by_cases hy : ∀ l, l ∈ S ↔ (y l).isLeft
        · have hz : ¬ ∀ l, l ∈ S ↔ (z l).isLeft := fun hz ↦ hxyz ⟨hx, hy, hz⟩
          simp [hz]
        · simp [hy]
      · simp [hx]
    rw [hsum0]
    split_ifs with hcond
    · exact triTensorPow_triDirectSum_eq_zero T₁ T₂ n S x y z hcond hxyz
    · rfl

private lemma triRank_triTensorPow_triDirectSum_le {R : Type*} [CommSemiring R]
    {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Type*}
    [Finite X₁] [Finite Y₁] [Finite Z₁] [Finite X₂] [Finite Y₂] [Finite Z₂]
    (T₁ : X₁ × Y₁ × Z₁ → R) (T₂ : X₂ × Y₂ × Z₂ → R) (n : ℕ) :
    triRank R (triTensorPow (triDirectSum T₁ T₂) n) ≤
      ∑ S : Finset (Fin n), triRank R (triTensorPow T₁ S.card) *
        triRank R (triTensorPow T₂ (n - S.card)) := by
  classical
  let ind (S : Finset (Fin n))
      (p : (Fin n → X₁ ⊕ X₂) × (Fin n → Y₁ ⊕ Y₂) × (Fin n → Z₁ ⊕ Z₂)) : R :=
    if ∀ l : Fin n, l ∈ S ↔ (p.1 l).isLeft ∧ (p.2.1 l).isLeft ∧ (p.2.2 l).isLeft then
      triTensorPow (triDirectSum T₁ T₂) n p
    else 0
  have hsum : triTensorPow (triDirectSum T₁ T₂) n = ∑ S : Finset (Fin n), ind S := by
    ext ⟨x, y, z⟩
    rw [Finset.sum_apply]
    by_cases hvalid : ∀ l : Fin n,
        ((x l).isLeft ∧ (y l).isLeft ∧ (z l).isLeft) ∨
          ((x l).isRight ∧ (y l).isRight ∧ (z l).isRight)
    · let S₀ : Finset (Fin n) :=
        Finset.univ.filter fun l ↦ (x l).isLeft ∧ (y l).isLeft ∧ (z l).isLeft
      rw [Finset.sum_eq_single S₀]
      · simp [ind, S₀]
      · intro S _ hne
        have hnot : ¬ ∀ l, l ∈ S ↔ (x l).isLeft ∧ (y l).isLeft ∧ (z l).isLeft := fun h ↦
          hne (Finset.ext fun l ↦ by simp [S₀, h l])
        simp [ind, hnot]
      · intro h; exact absurd (Finset.mem_univ S₀) h
    · push Not at hvalid
      obtain ⟨l₀, hl₀⟩ := hvalid
      have hT0 : triTensorPow (triDirectSum T₁ T₂) n (x, y, z) = 0 := by
        rw [triTensorPow_apply]
        refine Finset.prod_eq_zero (Finset.mem_univ l₀) ?_
        exact triDirectSum_of_not_same T₁ T₂ (x l₀) (y l₀) (z l₀)
          (by cases hx : x l₀ <;> cases hy : y l₀ <;> cases hz : z l₀ <;> simp_all)
      rw [hT0]
      symm
      refine Finset.sum_eq_zero fun S _ ↦ ?_
      dsimp only [ind]
      split_ifs <;> [exact hT0; rfl]
  have hrank_sum : ∀ s : Finset (Finset (Fin n)),
      triRank R (∑ S ∈ s, ind S) ≤ ∑ S ∈ s, triRank R (ind S) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s has ih =>
      rw [Finset.sum_insert has, Finset.sum_insert has]
      exact (triRank_add_le _ _).trans (Nat.add_le_add_left ih _)
  exact hsum ▸ (hrank_sum Finset.univ).trans
    (Finset.sum_le_sum fun S _ ↦ triRank_ind_le T₁ T₂ n S)

private lemma exists_const_triRank_pow_le {R X Y Z : Type*} [CommSemiring R]
    [Finite X] [Finite Y] [Finite Z] (T : X × Y × Z → R) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, (triRank R (triTensorPow T k) : ℝ) ≤
      C * (asymptoticTriRank R T + ε) ^ k := by
  set r := asymptoticTriRank R T
  have hrpos : 0 < r + ε := add_pos_of_nonneg_of_pos (asymptoticTriRank_nonneg R T) hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((tendsto_asymptoticTriRank R T).eventually (gt_mem_nhds (lt_add_of_pos_right r hε)))
  let M := max N 1
  let C : ℝ := 1 + ∑ j ∈ Finset.range M, (triRank R (triTensorPow T j) : ℝ) / (r + ε) ^ j
  have hC1 : 1 ≤ C :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ by positivity)
  refine ⟨C, by linarith, fun k ↦ ?_⟩
  by_cases hk : M ≤ k
  · have hlt : (triRank R (triTensorPow T k) : ℝ) ^ (k : ℝ)⁻¹ < r + ε :=
      hN k (le_trans (le_max_left _ _) hk)
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpow : (triRank R (triTensorPow T k) : ℝ) ≤ (r + ε) ^ k := by
      calc
        (triRank R (triTensorPow T k) : ℝ) =
            ((triRank R (triTensorPow T k) : ℝ) ^ (k : ℝ)⁻¹) ^ (k : ℝ) := by
          rw [← Real.rpow_mul (Nat.cast_nonneg _), inv_mul_cancel₀ hk0, Real.rpow_one]
        _ ≤ (r + ε) ^ (k : ℝ) := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _)
            hlt.le (Nat.cast_nonneg k)
        _ = (r + ε) ^ k := Real.rpow_natCast _ _
    exact hpow.trans (le_mul_of_one_le_left (pow_nonneg hrpos.le k) hC1)
  · have hjk : k ∈ Finset.range M := Finset.mem_range.mpr (Nat.lt_of_not_ge hk)
    have hsingle : (triRank R (triTensorPow T k) : ℝ) / (r + ε) ^ k ≤
        ∑ j ∈ Finset.range M, (triRank R (triTensorPow T j) : ℝ) / (r + ε) ^ j :=
      Finset.single_le_sum
        (f := fun j ↦ (triRank R (triTensorPow T j) : ℝ) / (r + ε) ^ j)
        (fun j _ ↦ div_nonneg (Nat.cast_nonneg _) (pow_nonneg hrpos.le j)) hjk
    have hdiv : (triRank R (triTensorPow T k) : ℝ) / (r + ε) ^ k ≤ C := by
      dsimp [C]; linarith
    exact (div_le_iff₀ (pow_pos hrpos k)).mp hdiv

/-- Subadditivity of asymptotic rank under binary direct sums:
`asymptoticTriRank R (triDirectSum T₁ T₂) ≤ asymptoticTriRank R T₁ + asymptoticTriRank R T₂`. -/
theorem asymptoticTriRank_triDirectSum_le {R : Type*} [CommSemiring R]
    {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Type*}
    [Finite X₁] [Finite Y₁] [Finite Z₁] [Finite X₂] [Finite Y₂] [Finite Z₂]
    (T₁ : X₁ × Y₁ × Z₁ → R) (T₂ : X₂ × Y₂ × Z₂ → R) :
    asymptoticTriRank R (triDirectSum T₁ T₂) ≤
      asymptoticTriRank R T₁ + asymptoticTriRank R T₂ := by
  refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
  set ε := δ / 4 with hεdef
  have hε : 0 < ε := by positivity
  obtain ⟨C₁, hC₁pos, hB₁⟩ := exists_const_triRank_pow_le T₁ hε
  obtain ⟨C₂, hC₂pos, hB₂⟩ := exists_const_triRank_pow_le T₂ hε
  set a := asymptoticTriRank R T₁ + ε
  set b := asymptoticTriRank R T₂ + ε
  have ha0 : 0 ≤ a := add_nonneg (asymptoticTriRank_nonneg R T₁) hε.le
  have hb0 : 0 ≤ b := add_nonneg (asymptoticTriRank_nonneg R T₂) hε.le
  have hpow : ∀ n : ℕ, 1 ≤ n →
      (triRank R (triTensorPow (triDirectSum T₁ T₂) n) : ℝ) ^ (n : ℝ)⁻¹ ≤
        (C₁ * C₂) ^ (n : ℝ)⁻¹ * (a + b) := fun n hn ↦ by
    have hsum : (triRank R (triTensorPow (triDirectSum T₁ T₂) n) : ℝ) ≤
        (C₁ * C₂) * (a + b) ^ n := by
      calc
        (triRank R (triTensorPow (triDirectSum T₁ T₂) n) : ℝ) ≤
            ∑ S : Finset (Fin n), (triRank R (triTensorPow T₁ S.card) : ℝ) *
              (triRank R (triTensorPow T₂ (n - S.card)) : ℝ) := by
          exact_mod_cast triRank_triTensorPow_triDirectSum_le T₁ T₂ n
        _ ≤ ∑ S : Finset (Fin n), (C₁ * a ^ S.card) * (C₂ * b ^ (n - S.card)) := by
          refine Finset.sum_le_sum fun S _ ↦ mul_le_mul (hB₁ S.card) (hB₂ (n - S.card))
            (Nat.cast_nonneg _) (mul_nonneg hC₁pos.le (pow_nonneg ha0 _))
        _ = (C₁ * C₂) * ∑ S : Finset (Fin n), a ^ S.card * b ^ (n - S.card) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = (C₁ * C₂) * (a + b) ^ n := by
          congr 1
          rw [← Finset.powerset_univ]
          simpa [Finset.card_univ, Fintype.card_fin] using
            Finset.sum_pow_mul_eq_add_pow a b (Finset.univ : Finset (Fin n))
    calc
      (triRank R (triTensorPow (triDirectSum T₁ T₂) n) : ℝ) ^ (n : ℝ)⁻¹ ≤
          ((C₁ * C₂) * (a + b) ^ n) ^ (n : ℝ)⁻¹ :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hsum (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = (C₁ * C₂) ^ (n : ℝ)⁻¹ * ((a + b) ^ n) ^ (n : ℝ)⁻¹ :=
        Real.mul_rpow (mul_nonneg hC₁pos.le hC₂pos.le) (pow_nonneg (add_nonneg ha0 hb0) n)
      _ = (C₁ * C₂) ^ (n : ℝ)⁻¹ * (a + b) := by
        congr 1
        rw [← Real.rpow_natCast, ← Real.rpow_mul (add_nonneg ha0 hb0),
          mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
  have htend : Tendsto (fun n : ℕ ↦ (C₁ * C₂) ^ (n : ℝ)⁻¹ * (a + b)) atTop (𝓝 (1 * (a + b))) := by
    refine Tendsto.mul ?_ tendsto_const_nhds
    have h0 := (Real.continuousAt_const_rpow (b := (0 : ℝ))
      (mul_ne_zero hC₁pos.ne' hC₂pos.ne')).tendsto
    rw [Real.rpow_zero] at h0
    exact h0.comp (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have hle : asymptoticTriRank R (triDirectSum T₁ T₂) ≤ 1 * (a + b) := by
    refine le_of_tendsto_of_tendsto (tendsto_asymptoticTriRank R (triDirectSum T₁ T₂)) htend ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact hpow n hn
  linarith

/-- Any nonzero coordinate 3-tensor over a nontrivial commutative semiring without zero divisors
has asymptotic rank at least `1`. -/
theorem one_le_asymptoticTriRank_of_ne_zero {R : Type*} [CommSemiring R]
    [NoZeroDivisors R] {X Y Z : Type*} [Finite X] [Finite Y] [Finite Z]
    {T : X × Y × Z → R} (hT : T ≠ 0) :
    1 ≤ asymptoticTriRank R T := by
  have hex : ∃ p : X × Y × Z, T p ≠ 0 := by
    by_contra h; push Not at h; exact hT (funext h)
  obtain ⟨⟨x₀, y₀, z₀⟩, hp⟩ := hex
  have h1 : ∀ n : ℕ, 1 ≤ triRank R (triTensorPow T n) := fun n ↦ by
    refine Nat.pos_of_ne_zero ?_
    rw [ne_eq, triRank_eq_zero_iff]
    intro h0
    have hev := congrFun h0 (fun _ ↦ x₀, fun _ ↦ y₀, fun _ ↦ z₀)
    simp only [triTensorPow_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Pi.zero_apply] at hev
    exact pow_ne_zero n hp hev
  refine ge_of_tendsto (tendsto_asymptoticTriRank R T) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hr : (1 : ℝ) ≤ (triRank R (triTensorPow T n) : ℝ) := by exact_mod_cast h1 n
  simpa using Real.rpow_le_rpow zero_le_one hr (inv_nonneg.mpr (Nat.cast_nonneg n))

/-- Exact asymptotic rank `M` of the `M`-fold diagonal unit tensor `M ⊙ ⟨1,1,1⟩` over any field. -/
theorem asymptoticTriRank_triCopySum_unit (F : Type*) [Field F] (M : ℕ) :
    asymptoticTriRank F (triCopySum (fun _ : Unit × Unit × Unit ↦ (1 : F)) M) = (M : ℝ) := by
  have heq : ∀ n : ℕ, 1 ≤ n →
      (triRank F (triTensorPow (triCopySum (fun _ : Unit × Unit × Unit ↦ (1 : F)) M) n) : ℝ) ^
        (n : ℝ)⁻¹ = (M : ℝ) := fun n hn ↦ by
    have hiso1 := triIso_triCopySum_triTensorPow (fun _ : Unit × Unit × Unit ↦ (1 : F)) M n
    have hiso3 : TriIso (triCopySum (triTensorPow (fun _ : Unit × Unit × Unit ↦ (1 : F)) n)
        (M ^ n)) (triCopySum (fun _ : Unit × Unit × Unit ↦ (1 : F)) (M ^ n)) :=
      triIso_iff.mpr ⟨Equiv.prodCongr (Equiv.refl _) (Equiv.equivPUnit _),
        Equiv.prodCongr (Equiv.refl _) (Equiv.equivPUnit _),
        Equiv.prodCongr (Equiv.refl _) (Equiv.equivPUnit _),
        fun ⟨a, x⟩ ⟨b, y⟩ ⟨c, z⟩ ↦ by simp [triCopySum_apply, triTensorPow_apply]⟩
    have hrank : triRank F (triTensorPow
        (triCopySum (fun _ : Unit × Unit × Unit ↦ (1 : F)) M) n) = M ^ n := by
      rw [hiso1.triRank_eq, hiso3.triRank_eq, triRank_triCopySum_unit]
    rw [hrank, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg M),
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
  refine tendsto_nhds_unique (tendsto_asymptoticTriRank F _) ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (heq n hn).symm

end AsymptoticTriRank

end Vendor.PaperLib.PiTensorProduct
