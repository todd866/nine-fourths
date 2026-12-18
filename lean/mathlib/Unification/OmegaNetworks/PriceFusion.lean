-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local tensor and price definitions.
import Unification.OmegaNetworks.PriceLevels
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Algebra.Basic

section
/-!
# Weighted slot selection

A test can pair only with its target or a strictly heavier slot. If the
available weight cannot exceed the target weight, every test in a
nonzero pairing monomial must occupy its target.
-/

namespace Unification.OmegaNetworks.Compression.Sphere

variable {α β R : Type*} [CommRing R]

theorem contract_skip (f : α → R) (P : List α → R) (s : β → α) (b : List β)
    (l : List α) (h : ∀ p y q, b = p ++ y :: q → f (s y) * P ((p ++ q).map s ++ l) = 0) :
    contract f P (b.map s ++ l) =
      (-1 : R) ^ b.length * contract f (fun xs => P (b.map s ++ xs)) l := by
  induction b generalizing P with
  | nil => simp
  | cons y b ih =>
    have hz := h [] y b rfl
    simp only [List.nil_append] at hz
    have e := ih (fun xs => P (s y :: xs))
      (fun p z q he => h (y :: p) z q (congrArg (y :: ·) he))
    simp only [List.map_cons, List.cons_append, contract_cons, hz, zero_sub, e,
      List.length_cons, pow_succ, mul_neg_one, neg_mul]

variable [DecidableEq β] (k : α → α → R) (t s : β → α) (w : β → ℝ) (valid : β → Prop)
    (hw : ∀ x, valid x → 0 < w x) (ht : ∀ x y, k (t x) (t y) = 0)
    (hp : ∀ x y, valid x → valid y → w y ≤ w x → k (t x) (s y) = if x = y then 1 else 0)

omit [DecidableEq β] in
include ht in
private theorem pairSum_test (x : β) (a b : List β) :
    pairSum k ((x :: a).map t ++ b.map s) =
      (-1 : R) ^ a.length * contract (k (t x)) (fun u => pairSum k (a.map t ++ u)) (b.map s) := by
  rw [List.map_cons, List.cons_append, pairSum_cons]
  exact contract_skip _ _ t a _ (fun _ _ _ _ => by rw [ht, zero_mul])

include hw ht hp in
private theorem nonzero_perm (a b : List β) (va : ∀ x ∈ a, valid x) (vb : ∀ x ∈ b, valid x)
    (le : (b.map w).sum ≤ (a.map w).sum) (ne : pairSum k (a.map t ++ b.map s) ≠ 0) :
    a.Perm b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons y b =>
      have hy := hw y (vb y (by simp))
      have h : 0 ≤ (b.map w).sum := List.sum_nonneg (by
        simp only [List.forall_mem_map]
        exact fun z hz => (hw z (vb _ (by simp [hz]))).le)
      simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil] at le
      linarith
  | cons x a ih =>
    by_contra hn
    apply ne
    rw [pairSum_test k t s ht]
    have v : ∀ p y q, b = p ++ y :: q →
        k (t x) (s y) * pairSum k (a.map t ++ (p ++ q).map s) = 0 := by
      intro p y q e
      have perm : b.Perm (y :: (p ++ q)) := by rw [e]; exact List.perm_middle
      have bound : w y + ((p ++ q).map w).sum ≤ w x + (a.map w).sum := by
        rw [(perm.map w).sum_eq] at le
        exact le
      have vx := va x (by simp)
      have vy := vb y (perm.mem_iff.mpr (by simp))
      by_cases h : w y < w x
      · have he : x ≠ y := by rintro rfl; exact h.false
        rw [hp x y vx vy h.le, ite_eq_right he, zero_mul]
      by_cases h' : pairSum k (a.map t ++ (p ++ q).map s) = 0
      · rw [h', mul_zero]
      have e' : a.Perm (p ++ q) := ih _ (fun z hz => va z (by simp [hz]))
        (fun z hz => vb z (perm.mem_iff.mpr (by simp [hz]))) (by linarith) h'
      have he : x ≠ y := by
        rintro rfl
        exact hn ((e'.cons x).trans perm.symm)
      rw [hp x y vx vy (by linarith [(e'.map w).sum_eq]), ite_eq_right he, zero_mul]
    have h := contract_skip (k (t x)) (fun u => pairSum k (a.map t ++ u)) s b []
      (by simpa only [List.append_nil] using v)
    simp only [List.append_nil, contract_nil, mul_zero] at h
    rw [h, mul_zero]

include hw ht hp in
private theorem pairSum_diag (a : List β) (va : ∀ x ∈ a, valid x) (ha : a.Nodup) :
    pairSum k (a.map t ++ a.reverse.map s) = 1 := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    rw [List.nodup_cons] at ha
    rw [List.forall_mem_cons] at va
    rw [pairSum_test k t s ht, List.reverse_cons, List.map_append, List.map_singleton]
    have v : ∀ p y q, a.reverse = p ++ y :: q →
        k (t x) (s y) * pairSum k (a.map t ++ ((p ++ q).map s ++ [s x])) = 0 := by
      intro p y q e
      have perm : a.Perm (y :: (p ++ q)) := by
        apply (List.reverse_perm a).symm.trans
        rw [e]
        exact List.perm_middle
      have hy : y ∈ a := perm.mem_iff.mpr (by simp)
      by_cases h : w y ≤ w x
      · have he : x ≠ y := fun e => ha.1 (e ▸ hy)
        rw [hp x y va.1 (va.2 y hy) h, ite_eq_right he, zero_mul]
      let b := (p ++ q) ++ [x]
      have vb : ∀ z ∈ b, valid z := by
        intro z hz
        rcases List.mem_append.mp hz with h₁ | h₂
        · exact va.2 z (perm.mem_iff.mpr (.tail _ h₁))
        · exact (List.mem_singleton.mp h₂).symm ▸ va.1
      have bound : (b.map w).sum ≤ (a.map w).sum := by
        rw [(perm.map w).sum_eq]
        simp only [b, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
          List.map_nil, List.sum_nil]
        linarith
      have z : pairSum k (a.map t ++ b.map s) = 0 := by
        by_contra he
        have e' := nonzero_perm k t s w valid hw ht hp a b va.2 vb bound he
        exact ha.1 (e'.mem_iff.mpr (by simp [b]))
      simpa only [b, List.map_append, List.map_singleton, mul_zero] using congrArg (k (t x) (s y) * ·) z
    rw [contract_skip _ _ _ _ _ v, List.length_reverse, contract_cons, contract_nil,
      sub_zero, List.append_nil, hp x x va.1 va.1 le_rfl, ite_eq_left rfl, ih va.2 ha.2]
    simp [← mul_pow]

include hw ht hp in
/-- Under a total weight budget, triangular pairings select precisely
the target slot list. Reversing the tests cancels the pairing signs. -/
theorem pairSum_pivot (a b : List β) (va : ∀ x ∈ a, valid x) (vb : ∀ x ∈ b, valid x)
    (ha : a.Nodup) (hc : a.Perm b → a = b) (le : (b.map w).sum ≤ (a.map w).sum) :
    pairSum k (a.reverse.map t ++ b.map s) = if a = b then 1 else 0 := by
  have vr : ∀ x ∈ a.reverse, valid x := by simpa using va
  by_cases he : a = b
  · subst b
    simpa using pairSum_diag k t s w valid hw ht hp a.reverse vr ((List.reverse_perm a).nodup_iff.mpr ha)
  rw [ite_eq_right he]
  by_contra hn
  have e := nonzero_perm k t s w valid hw ht hp a.reverse b vr vb (by simpa using le) hn
  exact he (hc ((List.reverse_perm a).symm.trans e))

end Unification.OmegaNetworks.Compression.Sphere
end

section
/-!
# Wedge duality

Reversing the second list of modes gives the ordinary coordinate pairing
on the ordered wedge basis.
-/

namespace Unification.OmegaNetworks.Compression.Sphere

variable {α R : Type*} [CommRing R] {r : ℕ} {k : α → α → R}

private theorem contract_last (f : α → R) (P : List α → R) (p : List α) (y : α)
    (h : ∀ z ∈ p, f z = 0) :
    contract f P (p ++ [y]) = (-1 : R) ^ p.length * (f y * P p) := by
  induction p generalizing P with
  | nil => simp [contract_cons]
  | cons x p ih =>
    simp only [List.forall_mem_cons] at h
    rw [List.cons_append, contract_cons, h.1, zero_mul, zero_sub, ih _ h.2,
      List.length_cons, pow_succ, mul_neg_one, neg_mul]

/-- Only the last position can pair with the first. An odd residual
length contributes zero, so no sign survives. -/
theorem pairSum_last (x y : α) (p : List α) (h : ∀ z ∈ p, k x z = 0) :
    pairSum k (x :: (p ++ [y])) = k x y * pairSum k p := by
  rw [pairSum_cons, contract_last _ _ _ _ h]
  by_cases he : p.length % 2 = 1
  · rw [pairSum_odd he, mul_zero, mul_zero]
  · have e : Even p.length := ⟨p.length / 2, by omega⟩
    rw [e.neg_one_pow, one_mul]

theorem pairSum_unpaired (skew : ∀ x y, k y x = -k x y)
    (p s : List α) (x : α) (h : ∀ y ∈ p ++ s, k x y = 0) :
    pairSum k (p ++ x :: s) = 0 := by
  have e := pairSum_swap_blocks skew [] p [x] s
  simp only [List.nil_append, List.append_assoc, List.singleton_append] at e
  rw [e, List.cons_append, pairSum_cons, contract_vanish _ _ _ h, mul_zero]

theorem pairSum_dual (skew : ∀ x y, k y x = -k x y) (A B : Mode r → α)
    (hA : ∀ x y, k (A x) (A y) = 0) (hB : ∀ x y, k (B x) (B y) = 0)
    (hAB : ∀ x y, k (A x) (B y) = if x = y then 1 else 0)
    (a b : Wedge r) :
    pairSum k (a.val.map A ++ b.val.reverse.map B) = if a.val = b.val then 1 else 0 := by
  have left (x : Mode r) (a b : List (Mode r)) (hx : x ∉ b) :
      ∀ z ∈ a.map A ++ b.reverse.map B, k (A x) z = 0 := by
    simp only [List.forall_mem_append, List.forall_mem_map, List.mem_reverse]
    refine ⟨fun z _ => hA _ _, fun z hz => ?_⟩
    rw [hAB, ite_eq_right (show x ≠ z from fun e => hx (e ▸ hz))]
  have right (y : Mode r) (a b : List (Mode r)) (hy : y ∉ a) :
      pairSum k (a.map A ++ (y :: b).reverse.map B) = 0 := by
    rw [List.reverse_cons, List.map_append, List.map_singleton, ← List.append_assoc]
    apply pairSum_unpaired skew
    simp only [List.append_nil, List.forall_mem_append, List.forall_mem_map, List.mem_reverse]
    refine ⟨fun z hz => ?_, fun z _ => hB _ _⟩
    rw [skew, hAB, ite_eq_right (show z ≠ y from fun e => hy (e ▸ hz)), neg_zero]
  obtain ⟨a, ha⟩ := a
  obtain ⟨b, hb⟩ := b
  change pairSum k (a.map A ++ b.reverse.map B) = if a = b then 1 else 0
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simp
    | cons y b => rw [right _ _ _ (by simp)]; simp
  | cons x a ih =>
    cases b with
    | nil =>
      rw [List.map_cons, List.cons_append, pairSum_cons, contract_vanish _ _ _ (left _ _ _ (by simp))]
      simp
    | cons y b =>
      rw [List.pairwise_cons] at ha hb
      rcases lt_trichotomy (toLex x) (toLex y) with h | h | h
      · have hx : x ∉ y :: b := by
          simp only [List.mem_cons, not_or]
          exact ⟨fun e => h.ne (congrArg toLex e), fun e => h.asymm (hb.1 _ e)⟩
        rw [List.map_cons, List.cons_append, pairSum_cons, contract_vanish _ _ _ (left _ _ _ hx)]
        simp [show x ≠ y from fun e => hx (by simp [e])]
      · have h' := toLex.injective h
        subst y
        have hx : x ∉ b := fun e => (hb.1 _ e).false
        rw [List.map_cons, List.cons_append, List.reverse_cons, List.map_append, ← List.append_assoc,
          List.map_singleton, pairSum_last _ _ _ (left _ _ _ hx), hAB, ite_eq_left rfl, one_mul, ih ha.2 b hb.2]
        simp
      · have hy : y ∉ x :: a := by
          simp only [List.mem_cons, not_or]
          exact ⟨fun e => h.ne (congrArg toLex e), fun e => h.asymm (ha.1 _ e)⟩
        rw [right _ _ _ hy]
        simp [show x ≠ y from fun e => hy (by simp [e])]

end Unification.OmegaNetworks.Compression.Sphere
end

section
namespace Unification.OmegaNetworks.Compression.Sphere

/-- A pair of independent wires splits as a sum across the two other cuts. -/
def Crossing (K : Type*) [Field K] (a b p q : ℕ) : Prop :=
  ∃ (A B : Fin a → Fin b → Fin p → K) (C D : Fin a → Fin b → Fin q → K),
    ∀ i i' j j', (if i = i' ∧ j = j' then 1 else 0) =
      (∑ z, A i j z * B i' j' z) + (∑ z, C i j' z * D i' j z)

/-- The growth rates can trade off across the two cuts. -/
def ShiftedCrossing (K : Type*) [Field K] : Prop :=
  ∀ t u α β : ℝ, 0 < t → 0 < u → 0 < α → 0 < β → 2 * (t ^ 2 + u ^ 2) < α ^ 2 + β ^ 2 →
    ∀ N : ℝ, ∃ (n : ℝ) (a b p q : ℕ),
      N ≤ n ∧ 0 < p ∧ 0 < q ∧ Real.exp (t * n) ≤ a ∧ Real.exp (u * n) ≤ b ∧
      (p : ℝ) ≤ Real.exp (α * n) ∧ (q : ℝ) ≤ Real.exp (β * n) ∧ Crossing K a b p q

end Unification.OmegaNetworks.Compression.Sphere
end

/-!
# A colliding cluster and its residual modes

Internal contractions use the site offsets. Every uncontracted generator
is translated to its center. Pairing with a reversed output wedge gives
the coefficient at that wedge.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere

variable {F R : Type*} [Field F] [CommRing R] [Algebra F R] {r : ℕ}

/-- Translation by the offset of a site. -/
def translate (x : Site F r) (y : Mode r) : F :=
  if x.2.1 = y.1 then y.2.choose x.2.2 * x.1 ^ (y.2 - x.2.2) else 0

def blockPair : Site F r ⊕ Mode r → Site F r ⊕ Mode r → F
  | .inl x, .inl y => fieldKernel x y
  | .inl x, .inr y => translate x y
  | .inr x, .inl y => -translate y x
  | .inr _, .inr _ => 0

def blockCoeff (xs : List (Site F r)) (b : Wedge r) : F :=
  pairSum blockPair (xs.map Sum.inl ++ b.val.reverse.map Sum.inr)

namespace Cluster

/-- A site still in motion, a fused generator, or a dual coordinate test. -/
inductive Leg (F : Type*) (r : ℕ) where
  | moving (c : F) (x : Site F r)
  | fused (x : Site F r)
  | test (center : F) (x : Mode r)

def weight (u : R) (x : Mode r) : R := u ^ (2 * x.2 + 1)

def sep (u : R) (N : ℕ) (c d a b : F) : R :=
  shifted u (algebraMap F R (d - c)⁻¹) (algebraMap F R (a - b)) N

open Classical in
def dualCoeff (x : Site F r) (c : F) (y : Mode r) : R :=
  if x.1 = c then (if x.2 = y then 1 else 0)
  else algebraMap F R (translate (x.1 - c, x.2) y)

open Classical in
def movingDual (u : R) (N : ℕ) (c : F) (x : Site F r) (d : F) (y : Mode r) : R :=
  if c = d then weight u y * algebraMap F R (translate x y)
  else ∑ f ∈ Finset.range N,
    (u ^ (2 * f + 1) * (f.choose x.2.2 : R) * algebraMap F R x.1 ^ (f - x.2.2)) *
      dualCoeff (c, x.2.1, f) d y

open Classical in
def pair (u : R) (N : ℕ) : Leg F r → Leg F r → R
  | .moving c x, .moving d y =>
      if c = d then algebraMap F R (fieldKernel x y) else
      weight u x.2 * weight u y.2 * coeff x.2 y.2 (sep u N c d x.1 y.1)
  | .moving c x, .fused y => weight u x.2 * coeff x.2 y.2 (sep u N c y.1 x.1 0)
  | .fused x, .moving d y => weight u y.2 * coeff x.2 y.2 (sep u N x.1 d 0 y.1)
  | .fused x, .fused y => algebraMap F R (fieldKernel x y)
  | .moving c x, .test d y => movingDual u N c x d y
  | .test d x, .moving c y => -movingDual u N c y d x
  | .fused x, .test d y => dualCoeff x d y
  | .test d x, .fused y => -dualCoeff y d x
  | .test _ _, .test _ _ => 0

variable (u : R) (N : ℕ)

private theorem sep_skew (c d a b : F) : sep u N d c b a = -sep u N c d a b := by
  unfold sep shifted
  rw [← neg_sub d c, ← neg_sub a b, inv_neg, map_neg, map_neg]
  simp only [neg_mul, mul_neg, neg_neg]

theorem pair_skew (x y : Leg F r) : pair u N y x = -pair u N x y := by
  classical
  rcases x with ⟨c, x⟩|x|⟨_, x⟩ <;> rcases y with ⟨d, y⟩|y|⟨_, y⟩ <;> simp only [pair, neg_neg, neg_zero]
  · by_cases h : c = d
    · simp only [ite_eq_left h, ite_eq_left h.symm, fieldKernel_skew x y, map_neg]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h), sep_skew u N c d, coeff_skew, mul_neg, mul_comm (weight u y.2)]
  · rw [sep_skew u N c y.1, coeff_skew, mul_neg]
  · rw [sep_skew u N x.1 d, coeff_skew, mul_neg]
  · rw [fieldKernel_skew x y, map_neg]

theorem pair_self (x : Leg F r) : pair u N x x = 0 := by
  cases x <;> simp [pair, fieldKernel_self]

theorem field_map (x y : Site F r) :
    algebraMap F R (fieldKernel x y) = coeff x.2 y.2 (algebraMap F R (y.1 - x.1)⁻¹) := by
  unfold fieldKernel coeff
  split_ifs <;> simp only [map_mul, map_pow, map_neg, map_one, map_natCast, map_zero]

variable (c : F)

def belongs : Leg F r → Prop
  | .moving d _ => c = d
  | _ => False

open Classical in
private def external (x y : Leg F r) :=
  if belongs c x ∧ belongs c y then 0 else pair u N x y

private theorem external_skew (x y : Leg F r) :
    external u N c y x = -external u N c x y := by
  by_cases h : belongs c x ∧ belongs c y
  · simp [external, h]
  · have ht : ¬ (belongs c y ∧ belongs c x) := fun hy => h hy.symm
    simp only [external, h, ht, ↓reduceIte, pair_skew u N x y]

private theorem external_self (x : Leg F r) : external u N c x x = 0 := by
  simp [external, pair_self]

private theorem translate_row (hu : u ^ N = 0) (x : Site F r) (y : Leg F r) :
    external u N c (.moving c x) y = ∑ f ∈ Finset.range N,
      (u ^ (2 * f + 1) * (f.choose x.2.2 : R) * algebraMap F R x.1 ^ (f - x.2.2)) *
        external u N c (.fused (c, x.2.1, f)) y := by
  classical
  cases y with
  | test d y =>
    by_cases hd : c = d
    swap
    · simp only [external, belongs, and_false, ↓reduceIte, pair, movingDual, ite_eq_right hd]
    subst d
    obtain ⟨i, b⟩ := y
    simp only [external, belongs, and_false, ↓reduceIte, pair, movingDual, dualCoeff, translate, weight, Prod.mk.injEq]
    by_cases hi : x.2.1 = i
    · simp only [hi, ↓reduceIte, true_and, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_range, map_mul, map_pow, map_natCast]
      split_ifs with hb
      · exact (mul_assoc _ _ _).symm
      · rw [pow_eq_zero_of_le (by omega : N ≤ 2 * b + 1) hu, zero_mul]
    · simp [hi]
  | fused y =>
    simp only [external, belongs, and_false, ↓reduceIte, pair, field_map, sep, sub_zero, weight]
    exact coeff_shifted _ _ _ _ hu _ _
  | moving d y =>
    simp only [external, belongs, true_and, false_and, ↓reduceIte, pair]
    by_cases h : c = d
    · subst d
      simp [sep, shifted, coeff]
    · simp only [ite_eq_right h]
      have sep_eq : sep u N c d x.1 y.1 =
          shifted u (sep u N c d 0 y.1) (algebraMap F R x.1) N := by
        unfold sep
        rw [shifted_add _ _ _ _ _ hu, ← map_add, zero_sub, neg_add_eq_sub]
      rw [sep_eq, mul_comm (weight u x.2), mul_assoc, weight, weight,
        coeff_shifted _ _ _ _ hu, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

private theorem weight_prod (xs : List (Mode r)) :
    (xs.map (weight u)).prod = u ^ energy xs := by
  induction xs with
  | nil => simp [energy]
  | cons x xs ih =>
    rw [List.map_cons, List.prod_cons, ih, weight, ← pow_add]
    rfl

private theorem probe (xs : List (Site F r)) (b : Wedge r) :
    pairSum (pair u N) (xs.map (Leg.moving c) ++ b.val.reverse.map (Leg.test c)) =
      u ^ energy b.val * algebraMap F R (blockCoeff xs b) := by
  let label : Site F r ⊕ Mode r → Leg F r := Sum.elim (Leg.moving c) (Leg.test c)
  let s : Site F r ⊕ Mode r → R := Sum.elim (fun _ => 1) (weight u)
  have e (x y : Site F r ⊕ Mode r) :
      pair u N (label x) (label y) = s x * s y * algebraMap F R (blockPair x y) := by
    cases x <;> cases y <;> simp [label, pair, movingDual, s, blockPair]
  let z := xs.map Sum.inl ++ b.val.reverse.map Sum.inr
  have he : z.map label = xs.map (Leg.moving c) ++ b.val.reverse.map (Leg.test c) := by
    simp [z, label, Function.comp_def]
  rw [← he, pairSum_map]
  simp only [e, pairSum_scale_rows, ← pairSum_hom]
  congr 1
  simpa [z, s, Function.comp_def] using weight_prod u b.val

private theorem center_probe (a b : Wedge r) :
    pairSum (pair u N) (a.val.map (fun i => .fused (c, i)) ++ b.val.reverse.map (Leg.test c)) =
      if a.val = b.val then 1 else 0 := by
  apply pairSum_dual (pair_skew u N)
  · intro x y
    simp [pair, fieldKernel, coeff]
  · intro x y; rfl
  · intro x y; simp only [pair, dualCoeff, ↓reduceIte]

private theorem factor (hu : u ^ N = 0) (xs : List (Site F r)) :
    ∃ v : Wedge r →₀ R,
      ∀ ys : List (Leg F r), (∀ y ∈ ys, ¬ belongs c y) →
      pairSum (pair u N) (xs.map (Leg.moving c) ++ ys) =
        ∑ b ∈ v.support, v b * pairSum (pair u N) (b.val.map (fun i => .fused (c, i)) ++ ys) := by
  let internal (x y : Leg F r) := pair u N x y - external u N c x y
  obtain ⟨v, hv⟩ := pairSum_factor internal (external_skew u N c) (external_self u N c)
    (fun i => .fused (c, i)) (xs.map (Leg.moving c)) (by
      simp only [List.forall_mem_map]
      intro x _
      exact ⟨Finset.range N, _, _, translate_row u N c hu x⟩)
  refine ⟨v, fun ys hy => ?_⟩
  have h := hv ys (fun x y h => by simp [internal, external, hy y h])
  have e (b : Wedge r) :
      pairSum (external u N c) (b.val.map (fun i => .fused (c, i)) ++ ys) =
        pairSum (pair u N) (b.val.map (fun i => .fused (c, i)) ++ ys) := by
    apply pairSum_eq_on
    have hm : ∀ z ∈ b.val.map (fun i => Leg.fused (c, i)) ++ ys, ¬ belongs c z := by
      simp only [List.forall_mem_append, List.forall_mem_map]
      exact ⟨fun _ _ => not_false, hy⟩
    exact fun x hx y _ => by simp [external, hm x hx]
  simpa only [internal, sub_add_cancel, e] using h

private theorem block_front (hu : u ^ N = 0) (xs : List (Site F r))
    (ys : List (Leg F r)) (hy : ∀ y ∈ ys, ¬ belongs c y) :
    pairSum (pair u N) (xs.map (Leg.moving c) ++ ys) =
      ∑ b : LevelLE r N, u ^ energy b.val.val * algebraMap F R (blockCoeff xs b.val) *
        pairSum (pair u N) (b.val.val.map (fun i => .fused (c, i)) ++ ys) := by
  classical
  obtain ⟨v, hv⟩ := factor u N c hu xs
  have val (b : Wedge r) : v b = u ^ energy b.val * algebraMap F R (blockCoeff xs b) := by
    have h := hv (b.val.reverse.map (Leg.test c)) (by simp only [List.forall_mem_map, belongs, not_false_eq_true, implies_true])
    simp only [probe, center_probe] at h
    have eq (z : Wedge r) : z.val = b.val ↔ z = b := Subtype.ext_iff.symm
    simp only [eq, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq'] at h
    by_cases hb : b ∈ v.support <;> simpa [hb, Finsupp.notMem_support_iff.mp] using h.symm
  have sub : v.support ⊆ Finset.univ.image (fun b : LevelLE r N => b.val) := by
    intro b hb
    have he : energy b.val ≤ N := by
      by_contra hn
      rw [Finsupp.mem_support_iff, val, pow_eq_zero_of_le (by omega : N ≤ energy b.val) hu,
        zero_mul] at hb
      exact hb rfl
    exact Finset.mem_image_of_mem _ (Finset.mem_univ (⟨b, he⟩ : LevelLE r N))
  rw [hv ys hy, Finset.sum_subset sub (fun b _ hb => by rw [Finsupp.notMem_support_iff.mp hb, zero_mul]),
    Finset.sum_image Subtype.val_injective.injOn]
  simp only [val]

theorem blockCoeff_parity (xs : List (Site F r)) (b : Wedge r)
    (h : blockCoeff xs b ≠ 0) : xs.length % 2 = b.val.length % 2 := by
  by_contra hn
  apply h
  apply pairSum_odd
  simp only [List.length_append, List.length_map, List.length_reverse]
  omega

/-- Fuse one cluster in place. Only equal-parity output blocks contribute,
so moving the cluster past the preceding sites creates no net sign. -/
theorem block (hu : u ^ N = 0) (xs : List (Site F r)) (pre post : List (Leg F r))
    (hpre : ∀ y ∈ pre, ¬ belongs c y) (hpost : ∀ y ∈ post, ¬ belongs c y) :
    pairSum (pair u N) (pre ++ xs.map (Leg.moving c) ++ post) =
      ∑ b : LevelLE r N, u ^ energy b.val.val * algebraMap F R (blockCoeff xs b.val) *
        pairSum (pair u N) (pre ++ b.val.val.map (fun i => .fused (c, i)) ++ post) := by
  classical
  have move (s : List (Leg F r)) :
      pairSum (pair u N) (pre ++ s ++ post) =
        (-1 : R) ^ (s.length * pre.length) * pairSum (pair u N) (s ++ (pre ++ post)) := by
    simpa only [List.nil_append, List.append_assoc, Nat.mul_comm] using
      pairSum_swap_blocks (pair_skew u N) [] pre s post
  rw [move, block_front u N c hu xs _ (List.forall_mem_append.mpr ⟨hpre, hpost⟩), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hb : blockCoeff xs b.val = 0
  · simp [hb]
  · have sign : (-1 : R) ^ xs.length = (-1 : R) ^ b.val.val.length := by
      rw [neg_one_pow_eq_pow_mod_two xs.length, blockCoeff_parity xs b.val hb,
        ← neg_one_pow_eq_pow_mod_two]
    rw [move]
    simp only [List.length_map, pow_mul, sign]
    exact mul_left_comm _ _ _

end Cluster
end Unification.OmegaNetworks.Compression.Sphere
end

/-!
# Fusion width

At fixed input and output energies, a bounded-energy combination of
states at the first site realizes each matrix unit. The proof works
over the integers and over every field.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere

variable (R : Type*) [CommRing R]

/-- Twice the single-species cutoff at doubled energies `e,g`. -/
def width (e g : ℕ) : ℝ := (Real.sqrt e + Real.sqrt g) ^ 2 + (Real.sqrt e + Real.sqrt g)

namespace Width

variable (w : Bool → ℝ)

private abbrev Label := Slot ⊕ Mark 1

private def K : Label → Label → R
  | .inl _, .inl _ => 0
  | .inl x, .inr y => test R (start w x) (order w x) y
  | .inr x, .inl y => -test R (start w y) (order w y) x
  | .inr x, .inr y => pairing R x y

private theorem skew (x y : Label) : K R w y x = -K R w x y := by
  cases x <;> cases y <;> simp only [K, neg_zero, neg_neg]
  exact pairing_skew R _ _

private theorem diag (x : Label) : K R w x x = 0 := by
  cases x <;> simp [K, pairing_self]

private def source (i : Mode 1) : Label := .inr (.origin, i)

private def dest (i : Slot) : Label := .inr (mark i)

private theorem evaluate (c a b : Wedge 1) :
    pairSum (K R w) (c.val.map source ++ (slots a b).map dest) =
      fusion R c.val a.val b.val := by
  have he : c.val.map source ++ (slots a b).map dest =
      (marks .origin c.val ++ marks .middle a.val ++ marks .infinity b.val.reverse).map Sum.inr := by
    simp [slots, source, dest, mark, marks, Function.comp_def]
  rw [he, pairSum_map]
  rfl

private theorem tests (xs : List Slot) :
    ∃ v : Wedge 1 →₀ R, (∀ y ∈ v.support, energy y.val ≤ (xs.map (cost w)).sum ∧
      y.val.length = xs.length) ∧
      ∀ a b : Wedge 1,
        Finsupp.linearCombination R (fun t => fusion R t.val a.val b.val) v =
          pairSum (K R w) (xs.map Sum.inl ++ (slots a b).map dest) := by
  obtain ⟨v, hv, he⟩ := substitute_modes (skew R w) (diag R w) Sum.inl source (cost w) (by
    intro x
    refine ⟨Finset.range (order w x + 1), fun i => (-1) ^ i * (order w x).choose i,
      fun i => (0, start w x + i), ?_, ?_⟩
    · simp only [Finset.mem_range, cost]
      omega
    · rintro (y | y)
      · simp [K, source, test_origin]
      · rfl) xs []
  refine ⟨v, fun y hy => ?_, fun a b => ?_⟩
  · simpa [energy] using hv y hy
  · simpa only [List.nil_append, List.map_nil, evaluate] using
      (he [] ((slots a b).map dest)).symm

end Width

open Width Classical

/-- Matrix units can be realized keeping the total number of generators. -/
theorem fusion_width_length (a b : Wedge 1) :
    ∃ v : Wedge 1 →₀ R,
      (∀ t ∈ v.support, (energy t.val : ℝ) ≤ width (energy a.val) (energy b.val) ∧
        t.val.length = a.val.length + b.val.length) ∧
      ∀ a' b' : Wedge 1, energy a'.val = energy a.val → energy b'.val = energy b.val →
        Finsupp.linearCombination R (fun t => fusion R t.val a'.val b'.val) v =
          if a = a' ∧ b = b' then 1 else 0 := by
  let w (s : Bool) := if s then Real.sqrt (energy b.val) else Real.sqrt (energy a.val)
  obtain ⟨v, hv, he⟩ := tests R w (slots a b).reverse
  refine ⟨v, ?_, ?_⟩
  · intro t ht
    obtain ⟨h, hlen⟩ := hv t ht
    rw [List.map_reverse, List.sum_reverse] at h
    exact ⟨(Nat.cast_le.mpr h).trans (slots_cost w a b rfl rfl), by simpa [slots, Nat.add_comm] using hlen⟩
  · intro a' b' ha hb
    have wa : w false = Real.sqrt (energy a'.val) := by rw [ha]; rfl
    have wb : w true = Real.sqrt (energy b'.val) := by rw [hb]; rfl
    have hp (h : (slots a b).Perm (slots a' b')) := slots_inj h
    have hc : slots a b = slots a' b' ↔ a = a' ∧ b = b' :=
      ⟨fun h => hp (by rw [h]), fun ⟨h, i⟩ => by rw [h, i]⟩
    rw [he]
    have h := pairSum_pivot (K R w) Sum.inl dest (Width.weight w) (fun x => 0 < w x.1)
      (fun _ hx => weight_pos w hx) (fun _ _ => rfl) (test_pivot R w)
      (slots a b) (slots a' b') (slots_valid w a b rfl rfl) (slots_valid w a' b' wa wb)
      (slots_nodup a b) (fun h => hc.mpr (hp h))
      (by rw [slots_weight w a b rfl rfl, slots_weight w a' b' wa wb])
    simpa only [hc] using h

/-- The input and output basis indices of the desired matrix unit are
`a,b`. A single state realizes it on the entire pair of levels. -/
theorem fusion_width (a b : Wedge 1) :
    ∃ v : Wedge 1 →₀ R,
      (∀ t ∈ v.support, (energy t.val : ℝ) ≤ width (energy a.val) (energy b.val)) ∧
      ∀ a' b' : Wedge 1, energy a'.val = energy a.val → energy b'.val = energy b.val →
        Finsupp.linearCombination R (fun t => fusion R t.val a'.val b'.val) v =
          if a = a' ∧ b = b' then 1 else 0 := by
  obtain ⟨v, hv, he⟩ := fusion_width_length R a b
  exact ⟨v, fun t ht => (hv t ht).1, he⟩

end Unification.OmegaNetworks.Compression.Sphere

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere

variable {F R : Type*} [Field F] [CommRing R] [Algebra F R] {r : ℕ}

def offsets (F : Type*) [Field F] (a x : List (Mode r)) : List (Site F r) :=
  a.map (0, ·) ++ x.map (1, ·)

private def place (F : Type*) [Field F] : Mark r → Site F r ⊕ Mode r
  | (.origin, x) => .inl (0, x)
  | (.middle, x) => .inl (1, x)
  | (_, x) => .inr x

theorem translate_zero (x y : Mode r) :
    translate ((0 : F), x) y = if x = y then 1 else 0 := by
  unfold translate
  by_cases hs : x.1 = y.1
  · simp only [Prod.ext_iff, hs, true_and, ↓reduceIte]
    rcases lt_trichotomy x.2 y.2 with h | h | h
    · simp [h.ne, zero_pow (Nat.sub_ne_zero_of_lt h)]
    · simp [h]
    · simp [h.ne', Nat.choose_eq_zero_of_lt h]
  · simp [Prod.ext_iff, hs]

private theorem block_place (x y : Mark r) (hx : x.1 ≠ .dual) (hy : y.1 ≠ .dual) :
    blockPair (place F x) (place F y) = pairing F x y := by
  obtain ⟨s, x⟩ := x
  obtain ⟨t, y⟩ := y
  cases s <;> cases t <;> try contradiction
  all_goals
    simp only [place, blockPair, translate_zero]
  case middle.origin =>
    rw [fieldKernel_skew (0, y) (1, x), pairing_skew F (.origin, y) (.middle, x)]
    simp [fieldKernel, coeff, pairing]
    rfl
  all_goals
    by_cases h : x.1 = y.1 <;>
      simp [fieldKernel, coeff, translate, pairing, Prod.ext_iff, h, eq_comm, pow_succ]
  all_goals rfl

theorem blockCoeff_offsets (a x : List (Mode r)) (b : Wedge r) :
    blockCoeff (offsets F a x) b = fusion F a x b.val := by
  let xs := marks .origin a ++ marks .middle x ++ marks .infinity b.val.reverse
  have h : ∀ z ∈ xs, z.1 ≠ .dual := by
    simp only [xs, marks, List.forall_mem_append, List.forall_mem_map]
    simp
  have e : (offsets F a x).map Sum.inl ++ b.val.reverse.map Sum.inr = xs.map (place F) := by
    simp [xs, marks, offsets, List.map_map, Function.comp_def, place]
  unfold blockCoeff fusion
  rw [e, pairSum_map]
  exact pairSum_eq_on _ _ _ (fun z hz t ht => block_place z t (h z hz) (h t ht))

end Unification.OmegaNetworks.Compression.Sphere
end
