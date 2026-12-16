-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local tensor and price definitions.
import Unification.OmegaNetworks.PriceRectangles
import Unification.OmegaNetworks.PriceSectors
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.InformationTheory.Hamming
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.RingTheory.HahnSeries.Summable
import Mathlib.RingTheory.HahnSeries.Valuation
import Mathlib.Algebra.Field.Subfield.Basic

open Unification.OmegaNetworks.Circuit

/-! Sparse matrix approximation with an explicit factorization of the error. -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Prices.Motion

open Finset
open scoped Classical

variable {F X Y Z : Type} [Field F]

def Low (M : Matrix X Y F) (b : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I), Fintype.card I ≤ b ∧
    ∃ P : Matrix X I F, ∃ Q : Matrix I Y F, M = P * Q

theorem Low.zero : Low (0 : Matrix X Y F) 0 :=
  ⟨Empty, inferInstance, by simp, 0, 0, by simp⟩

theorem Low.mono {M : Matrix X Y F} {b c : ℝ} (h : Low M b) (he : b ≤ c) : Low M c := by
  obtain ⟨I, _, hb, H⟩ := h
  exact ⟨I, inferInstance, hb.trans he, H⟩

theorem Low.add {M N : Matrix X Y F} {b c : ℝ} (h : Low M b) (h' : Low N c) :
    Low (M + N) (b + c) := by
  obtain ⟨I, _, hi, P, Q, rfl⟩ := h
  obtain ⟨J, _, hj, R, S, rfl⟩ := h'
  refine ⟨I ⊕ J, inferInstance, by simpa using add_le_add hi hj,
    fun x => Sum.elim (P x) (R x), Sum.elim Q S, ?_⟩
  ext x y
  change (∑ i, P x i * Q i y) + (∑ j, R x j * S j y) =
    ∑ k, Sum.elim (P x) (R x) k * (Sum.elim Q S k) y
  rw [Fintype.sum_sum_type]
  rfl

theorem Low.left [Fintype X] {M : Matrix X Y F} {b : ℝ} (h : Low M b) (N : Matrix Z X F) :
    Low (N * M) b := by
  obtain ⟨I, _, hi, P, Q, rfl⟩ := h
  exact ⟨I, inferInstance, hi, N * P, Q, (Matrix.mul_assoc _ _ _).symm⟩

theorem Low.right [Fintype Y] {M : Matrix X Y F} {b : ℝ} (h : Low M b) (N : Matrix Y Z F) :
    Low (M * N) b := by
  obtain ⟨I, _, hi, P, Q, rfl⟩ := h
  exact ⟨I, inferInstance, hi, P, Q * N, Matrix.mul_assoc _ _ _⟩

theorem Low.full [Fintype Y] (M : Matrix X Y F) : Low M (Fintype.card Y) :=
  ⟨Y, inferInstance, le_rfl, M, 1, by simp⟩

theorem Low.sub {M N : Matrix X Y F} {r s : ℝ} (h : Low M r) (h' : Low N s) :
    Low (M - N) (r + s) := by
  obtain ⟨I, _, hi, P, Q, rfl⟩ := h'
  rw [sub_eq_add_neg]
  exact h.add ⟨I, inferInstance, hi, -P, Q, by simp⟩

theorem approx_mul [Fintype X] {M N P Q : Matrix X X F} {r s : ℝ}
    (hp : Low (M - P) r) (hq : Low (N - Q) s) : Low (M * N - P * Q) (r + s) := by
  rw [show M * N - P * Q = (M - P) * N + P * (N - Q) by rw [sub_mul, mul_sub]; abel]
  exact (hp.right _).add (hq.left _)

/-- Upper bound the coordinatewise displacement on all but the active
register. -/
abbrev Bits (m : ℕ) := Fin m → Bool
abbrev Registers (n m : ℕ) := Fin (n + 1) → Bits m

variable {n m : ℕ}

def Near (M : Matrix (Registers n m) (Registers n m) F) (t b : ℝ) : Prop :=
  ∃ N, Low (M - N) b ∧ ∀ x y, N x y ≠ 0 → ∀ j ≠ 0, (hammingDist (x j) (y j) : ℝ) ≤ t

variable {M N : Matrix (Registers n m) (Registers n m) F} {a b c d : ℝ}

theorem Near.exact (hM : ∀ x y, M x y ≠ 0 → ∀ j ≠ 0, x j = y j) : Near M 0 0 :=
  ⟨M, by rw [sub_self]; exact Low.zero, fun x y h j hj => by simp [hM x y h j hj]⟩

theorem Near.mul (h : Near M a b) (h' : Near N c d) : Near (M * N) (a + c) (b + d) := by
  obtain ⟨P, hp, hp'⟩ := h
  obtain ⟨Q, hq, hq'⟩ := h'
  refine ⟨P * Q, ?_, fun x y hxy j hj => ?_⟩
  · exact approx_mul hp hq
  · obtain ⟨z, _, hz⟩ := exists_ne_zero_of_sum_ne_zero (show (∑ z, P x z * Q z y) ≠ 0 from hxy)
    calc
      _ ≤ (hammingDist (x j) (z j) : ℝ) + hammingDist (z j) (y j) := by
        exact_mod_cast hammingDist_triangle (x j) (z j) (y j)
      _ ≤ _ := add_le_add (hp' _ _ (left_ne_zero_of_mul hz) j hj)
        (hq' _ _ (right_ne_zero_of_mul hz) j hj)

theorem Near.mono (h : Near M a b) (h₁ : a ≤ c) (h₂ : b ≤ d) : Near M c d := by
  obtain ⟨P, hp, hp'⟩ := h
  exact ⟨P, hp.mono h₂, fun x y h j hj => (hp' x y h j hj).trans h₁⟩

theorem diag_low [DecidableEq X] (u : Finset X) :
    Low (Matrix.diagonal (fun x : X => if x ∈ u then (1 : F) else 0)) u.card := by
  refine ⟨↥u, inferInstance, by simp, fun x j => if x = j.val then 1 else 0,
    fun j y => if y = j.val then 1 else 0, ?_⟩
  ext x y
  change _ = ∑ j : u, (if x = j.val then (1 : F) else 0) * (if y = j.val then 1 else 0)
  rw [sum_coe_sort u (fun j => (if x = j then (1 : F) else 0) * (if y = j then 1 else 0))]
  by_cases h : x = y <;> simp [h]

/-- Delete rows and columns in an exceptional set. -/
theorem Near.crop (u : Finset (Registers n m))
    (h : ∀ x ∉ u, ∀ y ∉ u, M x y ≠ 0 → ∀ j ≠ 0, (hammingDist (x j) (y j) : ℝ) ≤ a) :
    Near M a (2 * u.card) := by
  let P := Matrix.diagonal (fun x => if x ∈ u then (1 : F) else 0)
  let Q := Matrix.diagonal (fun x => if x ∈ u then (0 : F) else 1)
  have hq : P = 1 - Q := by
    ext x y
    by_cases he : x = y <;> by_cases hx : y ∈ u <;> simp [P, Q, he, hx]
  refine ⟨Q * M * Q, ?_, fun x y hxy => ?_⟩
  · have hp : Low P u.card := diag_low u
    rw [show M - Q * M * Q = P * M + Q * M * P by rw [hq, sub_mul, mul_sub, one_mul, mul_one]; abel, two_mul]
    exact (hp.right M).add (hp.left _)
  · simp [Q, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_ite, ite_mul] at hxy
    exact h x hxy.2.1 y hxy.1 hxy.2.2

end Unification.OmegaNetworks.Compression.Prices.Motion
end

section
/-!
# Binary words within a fixed distance

Weight each mismatch by a factor in `(0,1)`. The total mass factors by
coordinate. Two choices of the factor bound small balls and both tails
outside a fixed neighborhood of half the word length.
-/

namespace Unification.OmegaNetworks.Compression.Prices.Motion

open Finset Real

private theorem mass {m : ℕ} (x : Fin m → Bool) (r : ℝ) :
    ∑ y, r ^ hammingDist x y = (1 + r) ^ m := by
  let f (i : Fin m) (b : Bool) := if x i ≠ b then r else 1
  have hy (y : Fin m → Bool) : r ^ hammingDist x y = ∏ i, f i (y i) := by
    simp only [f, prod_ite, prod_const, one_pow, mul_one, hammingDist]
  have hi (i : Fin m) : ∑ b, f i b = 1 + r := by
    unfold f
    cases x i <;> simp [add_comm]
  simp_rw [hy]
  rw [← Fintype.prod_sum f]
  simp only [hi, prod_const, card_univ, Fintype.card_fin]

private theorem weighted_ball {m : ℕ} (x : Fin m → Bool) {r a d : ℝ}
    (hr : 0 < r) (hr' : r ≤ 1) (hd : log (1 + r) - a * log r ≤ d * log 2) :
    (#{y | (hammingDist x y : ℝ) ≤ a * m} : ℝ) ≤ (2 : ℝ) ^ (d * m) := by
  let S := (univ : Finset (Fin m → Bool)).filter fun y => (hammingDist x y : ℝ) ≤ a * m
  apply (mul_le_mul_iff_left₀ (exp_pos (log r * (a * m)))).mp
  calc
    _ = ∑ _ ∈ S, exp (log r * (a * m)) := by simp [S]
    _ ≤ ∑ y ∈ S, r ^ hammingDist x y := by
      apply sum_le_sum
      intro y hy
      rw [← rpow_natCast, rpow_def_of_pos hr]
      exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left (mem_filter.mp hy).2 (log_nonpos hr.le hr'))
    _ ≤ ∑ y, r ^ hammingDist x y :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
    _ = (1 + r) ^ m := mass x r
    _ ≤ _ := by
      rw [← rpow_natCast, rpow_def_of_pos (by positivity), rpow_def_of_pos (by norm_num), ← exp_add]
      apply exp_le_exp.mpr
      linarith only [mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg m)]

theorem ball_bound {δ : ℝ} (hd : 0 < δ) :
    ∃ t : ℝ, 0 < t ∧ ∀ m : ℕ, ∀ x : Fin m → Bool,
      (#{y | (hammingDist x y : ℝ) ≤ t * m} : ℝ) ≤ (2 : ℝ) ^ (δ * m) := by
  let b := δ * log 2 / 2
  have hb : 0 < b := by unfold b; positivity
  let r := min b (1 / 2)
  have hr : 0 < r := lt_min hb (by norm_num)
  have hr' : r < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hk : log r < 0 := log_neg hr hr'
  refine ⟨-b / log r, div_pos_of_neg_of_neg (neg_neg_of_pos hb) hk, fun _ x => weighted_ball x hr hr'.le ?_⟩
  rw [div_mul_cancel₀ _ hk.ne]
  have he := log_le_sub_one_of_pos (show 0 < 1 + r by positivity)
  have hl : r ≤ b := min_le_left _ _
  unfold b at hl ⊢
  linarith

private theorem below_half {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1 / 2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ m : ℕ, ∀ x : Fin m → Bool,
      (#{y | (hammingDist x y : ℝ) ≤ a * m} : ℝ) ≤ (2 : ℝ) ^ ((1 - δ) * m) := by
  let r := a + 1 / 2
  have hr : 0 < r := by unfold r; linarith
  have hr' : r < 1 := by unfold r; linarith
  have h₁ := log_le_sub_one_of_pos (show 0 < (1 + r) / 2 by positivity)
  rw [log_div (by positivity) (by norm_num)] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (inv_pos.mpr hr)) hr.le
  rw [log_inv, mul_sub, mul_inv_cancel₀ hr.ne', mul_one] at h₂
  have h₃ := mul_lt_mul_of_neg_right (show a < r / 2 by unfold r; linarith) (log_neg hr hr')
  have hl : log (1 + r) - a * log r < log 2 := by linarith
  have hp : 0 < log 2 := by positivity
  refine ⟨1 - (log (1 + r) - a * log r) / log 2,
    sub_pos.mpr ((div_lt_one hp).mpr hl), fun _ x => weighted_ball x hr hr'.le ?_⟩
  rw [sub_sub_cancel, div_mul_cancel₀ _ hp.ne']

private theorem opposite {m : ℕ} (x : Fin m → Bool) :
    hammingDist (fun _ => false) x + hammingDist (fun _ => true) x = m := by
  have he : (univ.filter (fun i => true ≠ x i)) = univ.filter (fun i => ¬false ≠ x i) := by
    ext i
    simp only [mem_filter, mem_univ, true_and]
    cases x i <;> simp
  rw [hammingDist, hammingDist, he, card_filter_add_card_filter_not]
  simp

theorem tail_bound {t : ℝ} (ht : 0 < t) : ∃ δ : ℝ, 0 < δ ∧ ∀ m : ℕ,
    (#{x : Fin m → Bool | t * m < |(hammingDist (fun _ => false) x : ℝ) - (m : ℝ) / 2|} : ℝ) ≤
      2 * (2 : ℝ) ^ ((1 - δ) * m) := by
  let a := max 0 (1 / 2 - t)
  obtain ⟨δ, hd, hb⟩ := below_half (le_max_left _ _) (show a < 1 / 2 from max_lt (by norm_num) (by linarith))
  refine ⟨δ, hd, fun m => ?_⟩
  let S (b : Bool) := (univ : Finset (Fin m → Bool)).filter
    fun x => (hammingDist (fun _ => b) x : ℝ) ≤ a * m
  have h : ({x : Fin m → Bool | t * m < |(hammingDist (fun _ => false) x : ℝ) - (m : ℝ) / 2|} : Finset _) ⊆
      S false ∪ S true := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and, lt_abs] at hx
    simp only [S, mem_union, mem_filter, mem_univ, true_and]
    have he : (hammingDist (fun _ => false) x : ℝ) + hammingDist (fun _ => true) x = m :=
      by exact_mod_cast opposite x
    have ha := mul_le_mul_of_nonneg_right (show 1 / 2 - t ≤ a from le_max_right _ _) (Nat.cast_nonneg m)
    rcases hx with hx | hx
    · right; linarith
    · left; linarith
  have hh := (card_le_card h).trans (card_union_le _ _)
  calc
    _ ≤ ((S false).card : ℝ) + (S true).card := by exact_mod_cast hh
    _ ≤ _ := by rw [two_mul]; exact add_le_add (hb m _) (hb m _)

end Unification.OmegaNetworks.Compression.Prices.Motion
end

/-! Binary register swap as three shears followed by a sign change. -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Prices.Motion
open Finset
open scoped Classical

variable {F X I : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype X]

def matPower (M : I → Matrix X X F) : Matrix (I → X) (I → X) F :=
  fun x y => ∏ i, M i (x i) (y i)

theorem matPower_mul (M N : I → Matrix X X F) :
    matPower (fun i => M i * N i) = matPower M * matPower N := by
  ext x y
  simp only [matPower, Matrix.mul_apply, Fintype.prod_sum, prod_mul_distrib]

variable {n m : ℕ}

abbrev Col (n : ℕ) := Fin (n + 1) → Bool
abbrev Op (F : Type) (n m : ℕ) := Matrix (Registers n m) (Registers n m) F

def swap (i : Fin (n + 1)) (x : Fin (n + 1) → X) := x ∘ Equiv.swap 0 i

omit [Fintype X] in
@[simp] theorem swap_swap (i : Fin (n + 1)) (x : Fin (n + 1) → X) : swap i (swap i x) = x :=
  funext fun _ => congrArg x (Equiv.swap_apply_self _ _ _)

def exchange (F X : Type) [Field F] [DecidableEq X] (i : Fin (n + 1)) :
    Matrix (Fin (n + 1) → X) (Fin (n + 1) → X) F := fun x y => if y = swap i x then 1 else 0

def column (x : Registers n m) (b : Fin m) : Col n := fun i => x i b

def parallel (m : ℕ) (A : Matrix (Col n) (Col n) F) : Op F n m :=
  fun x y => ∏ b, A (column x b) (column y b)

theorem parallel_mul (A B : Matrix (Col n) (Col n) F) :
    parallel m (A * B) = parallel m A * parallel m B := by
  ext x y
  simp only [parallel, Matrix.mul_apply, Fintype.prod_sum, prod_mul_distrib]
  let e := Equiv.piComm (fun (_ : Fin (n + 1)) (_ : Fin m) => Bool)
  exact (e.sum_comp _).symm

theorem parallel_exchange (i : Fin (n + 1)) :
    parallel m (exchange F Bool i) = exchange F (Bits m) i := by
  ext x y
  change (∏ b, if column y b = swap i (column x b) then (1 : F) else 0) =
    if y = swap i x then 1 else 0
  by_cases h : y = swap i x
  · rw [ite_eq_left h]
    exact prod_eq_one (fun _ _ => ite_eq_left (by rw [h]; rfl))
  · rw [ite_eq_right h]
    obtain ⟨a, b, he⟩ : ∃ a b, y a b ≠ swap i x a b := by simpa [funext_iff] using h
    exact prod_eq_zero (mem_univ b) (ite_eq_right fun e => he (congrFun e a))

def starts (i : Fin (n + 1)) (b : Bool) (x : Col n) : Prop := x 0 = b ∧ x i ≠ b

def shear (i : Fin (n + 1)) (b : Bool) (v : F) : Matrix (Col n) (Col n) F :=
  fun x y => (if y = x then 1 else 0) +
    if starts i b x then (if y = swap i x then v else 0) else 0

private theorem shear_mul (i : Fin (n + 1)) (b : Bool) (v : F)
    (A : Matrix (Col n) (Col n) F) (x y : Col n) :
    (shear i b v * A) x y = A x y + if starts i b x then v * A (swap i x) y else 0 := by
  by_cases h : starts i b x <;> simp [Matrix.mul_apply, shear, h, add_mul, sum_add_distrib, ite_mul]

def signs (F : Type) [Field F] (i : Fin (n + 1)) : Matrix (Col n) (Col n) F :=
  Matrix.diagonal fun x => if starts i false x then -1 else 1

theorem exchange_shears (i : Fin (n + 1)) :
    exchange F Bool i = shear i false 1 * (shear i true (-1) * (shear i false 1 * signs F i)) := by
  ext x y
  simp only [shear_mul, swap_swap, one_mul, neg_one_mul, exchange]
  have h₁ : swap i x 0 = x i := by simp [swap]
  have h₂ : swap i x i = x 0 := by simp [swap]
  have hsame (h : x 0 = x i) : swap i x = x := by
    funext a
    simp only [swap, Function.comp_apply, Equiv.swap_apply_def]
    split_ifs <;> simp_all
  have hd (a : Col n) : signs F i a y =
      if y = a then (if starts i false a then -1 else 1) else 0 := by
    simp only [signs, Matrix.diagonal_apply, eq_comm (a := a)]
  simp only [hd, starts, h₁, h₂]
  rcases Bool.dichotomy (x 0) with h₀|h₀ <;> rcases Bool.dichotomy (x i) with hi|hi <;> simp [h₀, hi] at hsame ⊢ <;>
    first | rw [hsame] | split_ifs <;> ring

theorem near_signs (i : Fin (n + 1)) : Near (parallel m (signs F i)) 0 0 := by
  apply Near.exact
  intro x y h j _
  funext b
  have hb := prod_ne_zero_iff.mp h b (mem_univ b)
  by_contra he
  exact hb (Matrix.diagonal_apply_ne _ (fun he' => he (congrFun he' j)))

end Unification.OmegaNetworks.Compression.Prices.Motion
end

/-!
# Restricting shear stages to typical words

In a shear every changed bit moves the active register in the same
direction. If both endpoints have typical weight, few bits can change.
The exceptional rows and columns have exponentially small relative size.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Prices.Motion
open Finset
open scoped Classical

variable {F : Type} [Field F] {n m : ℕ}

private def weight (x : Registers n m) : ℝ := hammingDist (fun _ => false) (x 0)

private theorem count_dist (x y : Bits m) :
    (hammingDist x y : ℝ) = ∑ b, if x b = y b then 0 else 1 := by
  simp [hammingDist, sum_ite]

private theorem shear_dist (i : Fin (n + 1)) (b : Bool) (v : F) (x y : Registers n m)
    (h : parallel m (shear i b v) x y ≠ 0) (j : Fin (n + 1)) :
    (hammingDist (x j) (y j) : ℝ) ≤ |weight y - weight x| := by
  let s : ℝ := if b then -1 else 1
  have step (u w : Col n) (h : shear i b v u w ≠ 0) :
      (if u j = w j then (0 : ℝ) else 1) ≤
        s * ((if false = w 0 then 0 else 1) - (if false = u 0 then 0 else 1)) := by
    by_cases he : w = u
    · simp [he]
    have hh : starts i b u ∧ w = swap i u := by
      by_contra hh
      by_cases h' : starts i b u <;> simp_all [shear]
    have h₀ : u 0 = b := hh.1.1
    have h₁ : w 0 ≠ b := by simpa [hh.2, swap] using hh.1.2
    cases b <;> simp [s, h₀, h₁] <;> split_ifs <;> norm_num
  have hs : (hammingDist (x j) (y j) : ℝ) ≤ s * (weight y - weight x) := by
    simp only [weight, count_dist, ← sum_sub_distrib, mul_sum]
    exact sum_le_sum fun k hk => step _ _ (prod_ne_zero_iff.mp h k hk)
  cases b
  · exact hs.trans (by simpa [s] using le_abs_self (weight y - weight x))
  · exact hs.trans (by simpa [s] using neg_le_abs (weight y - weight x))

private def bad (n m : ℕ) (t : ℝ) : Finset (Registers n m) :=
  {x | t * m < |weight x - (m : ℝ) / 2|}

private theorem near_shear (i : Fin (n + 1)) (t : ℝ) (b : Bool) (v : F) :
    Near (parallel m (shear i b v)) (2 * (t * m)) (2 * (bad n m t).card) := by
  apply Near.crop
  intro x hx y hy h j _
  simp only [bad, mem_filter, mem_univ, true_and, not_lt] at hx hy
  refine (shear_dist i b v x y h j).trans ?_
  rw [abs_le] at hx hy ⊢
  constructor <;> linarith

private theorem bad_count (n m : ℕ) (t : ℝ) :
    (bad n m t).card ≤
      #{x : Bits m | t * m < |(hammingDist (fun _ => false) x : ℝ) - (m : ℝ) / 2|} * 2 ^ (m * n) := by
  let S : Finset (Bits m) :=
    {x | t * m < |(hammingDist (fun _ => false) x : ℝ) - (m : ℝ) / 2|}
  let e := (Fin.consEquiv (fun _ : Fin (n + 1) => Bits m)).symm
  have h : (bad n m t).image e ⊆ S ×ˢ univ := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2⟩, mem_univ _⟩
  simpa [card_image_of_injective _ e.injective, Bits, S, pow_mul] using card_le_card h

theorem near_exchange (n : ℕ) {t : ℝ} (ht : 0 < t) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ (m : ℕ) (i : Fin (n + 1)),
      Near (exchange F (Bits m) i) (6 * (t * m)) (12 * (2 : ℝ) ^ (((n : ℝ) + 1 - c) * m)) := by
  obtain ⟨δ, hδ, h⟩ := tail_bound ht
  let c := min 1 δ
  refine ⟨c, lt_min zero_lt_one hδ, min_le_left _ _, fun m i => ?_⟩
  have he : ((bad n m t).card : ℝ) ≤ 2 * (2 : ℝ) ^ (((n : ℝ) + 1 - c) * m) := calc
    _ ≤ (#{x : Bits m | t * m < |(hammingDist (fun _ => false) x : ℝ) - (m : ℝ) / 2|} : ℝ) *
      (2 : ℝ) ^ (m * n) := by exact_mod_cast bad_count n m t
    _ ≤ 2 * (2 : ℝ) ^ ((1 - δ) * m) * (2 : ℝ) ^ (m * n) := mul_le_mul_of_nonneg_right (h m) (by positivity)
    _ ≤ _ := by
      rw [mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), Nat.cast_mul]
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) (by norm_num)
      nlinarith only [mul_le_mul_of_nonneg_right (show c ≤ δ from min_le_right _ _) (Nat.cast_nonneg m)]
  rw [← parallel_exchange, exchange_shears, parallel_mul, parallel_mul, parallel_mul]
  have hf := near_shear (m := m) i t false (1 : F)
  have hg := near_shear (m := m) i t true (-1 : F)
  exact (hf.mul (hg.mul (hf.mul (near_signs i)))).mono (by linarith) (by linarith)

end Unification.OmegaNetworks.Compression.Prices.Motion
end

/-!
# One active register

Conjugate the single-register matrix by a swap, so that all dense
operations act on register zero. Only a fixed number of approximate
swaps is needed, independently of the size of the base matrix.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Prices.Motion
open Finset
open scoped Classical

variable {F : Type} [Field F] {n m : ℕ}

private def applyAt (B : Matrix (Bits m) (Bits m) F) (i : Fin (n + 1)) : Op F n m :=
  matPower (fun j => if j = i then B else 1)

private theorem conjugate (B : Matrix (Bits m) (Bits m) F) (i : Fin (n + 1)) :
    applyAt B i = exchange F (Bits m) i * applyAt B 0 * exchange F (Bits m) i := by
  ext x y
  have h (z : Registers n m) : y = swap i z ↔ z = swap i y := by
    constructor <;> rintro rfl <;> simp
  simp only [Matrix.mul_apply, exchange, h, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero]
  simp only [sum_ite_eq', mem_univ, ite_true]
  unfold applyAt matPower
  rw [← Equiv.prod_comp (Equiv.swap 0 i)]
  refine prod_congr rfl fun j _ => ?_
  have hj : Equiv.swap 0 i j = i ↔ j = 0 := by
    rw [← (Equiv.swap 0 i).injective.eq_iff (a := j), Equiv.swap_apply_left]
  simp [swap, hj]

private theorem local_exact (B : Matrix (Bits m) (Bits m) F) :
    Near (applyAt B (0 : Fin (n + 1))) 0 0 := by
  apply Near.exact
  intro x y h j hj
  unfold applyAt matPower at h
  have hn := prod_ne_zero_iff.mp h j (mem_univ _)
  simpa [hj, Matrix.one_apply] using hn

private theorem parallel_near (B : Matrix (Bits m) (Bits m) F) {a b : ℝ}
    (h : ∀ i : Fin (n + 1), Near (exchange F (Bits m) i) a b) :
    Near (matPower (fun _ : Fin (n + 1) => B)) (2 * (n + 1) * a) (2 * (n + 1) * b) := by
  let T (s : Finset (Fin (n + 1))) := matPower (fun i => if i ∈ s then B else 1)
  have go (s : Finset (Fin (n + 1))) : Near (T s) (2 * s.card * a) (2 * s.card * b) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [card_empty, Nat.cast_zero, mul_zero, zero_mul]
      apply Near.exact
      intro x y h j _
      have hn := prod_ne_zero_iff.mp h j (mem_univ _)
      simpa [Matrix.one_apply] using hn
    | @insert i s hi ih =>
      have eq : T (insert i s) = applyAt B i * T s := by
        unfold T applyAt
        rw [← matPower_mul]
        congr 1
        funext j
        by_cases he : j = i <;> simp [he, hi]
      rw [eq, conjugate, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
      exact ((((h i).mul (local_exact B)).mul (h i)).mul ih).mono (by linarith) (by linarith)
  simpa [T] using go univ

private theorem row_size (n m : ℕ) (x : Registers n m) (t : ℝ)
    (S : Finset (Registers n m))
    (h : ∀ y ∈ S, ∀ i ≠ 0, (hammingDist (x i) (y i) : ℝ) ≤ t * m)
    (hb : ∀ u : Bits m, (#{v | (hammingDist u v : ℝ) ≤ t * m} : ℝ) ≤
      (2 : ℝ) ^ ((1 / ((n : ℝ) + 1)) * m)) : S.card ≤ 2 ^ (2 * m) := by
  let B (i : Fin (n + 1)) : Finset (Bits m) :=
    if i = 0 then univ else univ.filter fun v => (hammingDist (x i) v : ℝ) ≤ t * m
  have hsub : S ⊆ Fintype.piFinset B := by
    intro y hy
    refine Fintype.mem_piFinset.mpr fun i => ?_
    by_cases hi : i = 0
    · simp [B, hi]
    · simpa [B, hi] using h y hy i hi
  have hcard := card_le_card hsub
  rw [Fintype.card_piFinset, Fin.prod_univ_succ] at hcard
  have hz : (B 0).card = 2 ^ m := by simp [B, Bits]
  have htail : (∏ i : Fin n, ((B i.succ).card : ℝ)) ≤ (2 : ℝ) ^ m := calc
    _ ≤ ∏ _i : Fin n, (2 : ℝ) ^ ((1 / ((n : ℝ) + 1)) * m) := by
      refine prod_le_prod₀ (by intros; positivity) fun i _ => ?_
      simpa [B] using hb (x i.succ)
    _ ≤ _ := by
      simp only [prod_const, card_univ, Fintype.card_fin]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      rw [show 1 / ((n : ℝ) + 1) * m * n = (m * n) / ((n : ℝ) + 1) by ring, div_le_iff₀ (by positivity)]
      nlinarith only [Nat.cast_nonneg (α := ℝ) m]
  have ht : ∏ i : Fin n, (B i.succ).card ≤ 2 ^ m := by exact_mod_cast htail
  rw [hz] at hcard
  rw [two_mul, pow_add]
  exact hcard.trans (Nat.mul_le_mul_left _ ht)

theorem sparse_power (n : ℕ) : ∃ c C : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 ≤ C ∧
    ∀ m (B : Matrix (Bits m) (Bits m) F), ∃ D : Op F n m,
      Low (matPower (fun _ : Fin (n + 1) => B) - D) (C * (2 : ℝ) ^ (((n : ℝ) + 1 - c) * m)) ∧
      ∀ x, #{y | D x y ≠ 0} ≤ 2 ^ (2 * m) := by
  obtain ⟨t, ht, hb⟩ := ball_bound (by positivity : 0 < 1 / ((n : ℝ) + 1))
  let u := t / (12 * ((n : ℝ) + 1))
  obtain ⟨c, hc, hc', he⟩ := near_exchange (F := F) n (show 0 < u by positivity)
  refine ⟨c, 24 * ((n : ℝ) + 1), hc, hc', by positivity, fun m B => ?_⟩
  obtain ⟨D, hd, hD⟩ := parallel_near B (he m)
  refine ⟨D, hd.mono (by linarith), fun x => row_size n m x t _ ?_ (hb m)⟩
  intro y hy i hi
  refine (hD x y (mem_filter.mp hy).2 i hi).trans_eq ?_
  unfold u
  field_simp
  ring

end Unification.OmegaNetworks.Compression.Prices.Motion
end

/-!
# Sparse products with a common error space

Each output of a rectangular multiplication uses private simple
products and a linear combination of common bilinear forms.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Prices.Motion

open Spectral Finset
open scoped Classical

abbrev Out (s : ℕ) := Fin s × Fin s
abbrev Leg (s j : ℕ) := Fin s × Fin j

variable {s j r p : ℕ}

def entry (F : Type) [Field F] (e : Out s) (x y : Leg s j) : F :=
  if (x.1, y.1) = e ∧ x.2 = y.2 then 1 else 0

def short (F : Type) [Field F] (u v : Out s → Fin p → Leg s j → F) (e : Out s) (x y : Leg s j) :=
  ∑ t, u e t x * v e t y

def Decodes (F : Type) [Field F] (s j r p : ℕ) : Prop :=
  ∃ (u v : Out s → Fin p → Leg s j → F) (c : Out s → Fin r → F)
    (b : Fin r → Leg s j → Leg s j → F),
    ∀ e x y, entry F e x y = short F u v e x y + ∑ t, c e t * b t x y

end Unification.OmegaNetworks.Compression.Prices.Motion
end

section
namespace Unification.OmegaNetworks.Compression.Prices.Motion

/-- Sparse private products and shared error coordinates from a finite rank formula. -/
def SparseApprox (F : Type) [Field F] : Prop :=
  ∀ n : ℕ, ∃ c C : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 ≤ C ∧ ∀ s j r b : ℕ,
    r ≤ 2 ^ b → s * s ≤ 2 ^ b → Rectangle.RankLE F s s j r →
    ∃ t : ℕ, 0 < t ∧ (t : ℝ) ≤ C * (2 : ℝ) ^ (((n : ℝ) + 1 - c) * b) ∧
      Decodes F (s ^ (n + 1)) (j ^ (n + 1)) t (2 ^ (2 * b))

end Unification.OmegaNetworks.Compression.Prices.Motion
end

/-!
# Binary padding of rectangular tensor powers

Use zero for every unused column of the common factor matrix. The same
matrix on each register acts independently on each digit of every
matrix-product index.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Prices.Motion
open Finset Classical

variable {F : Type} [Field F] {s j r m : ℕ}

private theorem padded (hr : r ≤ 2 ^ m) (hs : s * s ≤ 2 ^ m) (h : Rectangle.RankLE F s s j r) :
    ∃ (M : Matrix (Bits m) (Bits m) F) (row : Out s → Bits m)
      (u v : Bits m → Leg s j → F), ∀ e x y,
      entry F e x y = ∑ t, M (row e) t * (u t x * v t y) := by
  obtain ⟨a, b, c, h⟩ := h
  let row : Out s ↪ Bits m := Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa [Out, Bits] using hs))
  let col : Fin r ↪ Bits m := Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa [Bits] using hr))
  let pad (z : Fin r → F) := Function.extend col z (fun _ => 0)
  let M := Function.extend row (fun e => pad (fun t => c t e)) (fun _ _ => 0)
  refine ⟨M, row, fun t x => pad (fun i => a i x) t, fun t y => pad (fun i => b i y.swap) t,
    fun e x y => ?_⟩
  unfold M
  rw [row.injective.extend_apply]
  let f (t : Bits m) := pad (fun i => c i e) t *
    (pad (fun i => a i x) t * pad (fun i => b i y.swap) t)
  change entry F e x y = ∑ t, f t
  calc
    _ = ∑ i, a i x * b i y.swap * c i e := by
      rw [h]
      simp [entry, Prod.ext_iff, and_assoc, and_comm]
    _ = ∑ t ∈ univ.image col, f t := by
      rw [sum_image col.injective.injOn]
      simp only [f, pad, col.injective.extend_apply, mul_comm]
    _ = _ := by
      apply sum_subset (subset_univ _)
      intro t _ ht
      have hn : ¬ ∃ i, col i = t := by simpa using ht
      simp [f, pad, Function.extend, hn]

private def digit (s k : ℕ) : Fin (s ^ k) ≃ (Fin k → Fin s) :=
  Fintype.equivOfCardEq (by simp)

private def split {k : ℕ} (x : Leg (s ^ k) (j ^ k)) (i : Fin k) : Leg s j :=
  (digit s k x.1 i, digit j k x.2 i)

private theorem entry_prod {k : ℕ} (e : Out (s ^ k)) (x y : Leg (s ^ k) (j ^ k)) :
    entry F e x y = ∏ i, entry F (split e i) (split x i) (split y i) := by
  unfold entry
  by_cases h : (x.1, y.1) = e ∧ x.2 = y.2
  · obtain ⟨rfl, he⟩ := h
    simp [split, he]
  · rw [ite_eq_right h]
    have hn : ∃ i, ¬ (((split x i).1, (split y i).1) = split e i ∧
        (split x i).2 = (split y i).2) := by
      by_contra! h'
      apply h
      refine ⟨Prod.ext ?_ ?_, (digit j k).injective (funext fun i => (h' i).2)⟩
      · exact (digit s k).injective (funext fun i => congrArg Prod.fst (h' i).1)
      · exact (digit s k).injective (funext fun i => congrArg Prod.snd (h' i).1)
    obtain ⟨i, hi⟩ := hn
    exact (prod_eq_zero (mem_univ i) (ite_eq_right hi)).symm

theorem padded_power (n : ℕ) (hr : r ≤ 2 ^ m) (hs : s * s ≤ 2 ^ m)
    (h : Rectangle.RankLE F s s j r) :
    ∃ (M : Matrix (Bits m) (Bits m) F) (row : Out (s ^ (n + 1)) → Registers n m)
      (u v : Registers n m → Leg (s ^ (n + 1)) (j ^ (n + 1)) → F), ∀ e x y,
      entry F e x y = ∑ t, (matPower (fun _ : Fin (n + 1) => M)) (row e) t * (u t x * v t y) := by
  obtain ⟨M, row, u, v, he⟩ := padded hr hs h
  refine ⟨M, fun e i => row (split e i), fun t x => ∏ i, u (t i) (split x i),
    fun t y => ∏ i, v (t i) (split y i), fun e x y => ?_⟩
  rw [entry_prod]
  simp only [he, Fintype.prod_sum, prod_mul_distrib, matPower]

end Unification.OmegaNetworks.Compression.Prices.Motion
end

/-!
# One-sided short output sums

Duplicate the output at sites 0 and 1 while the inputs are on 2 and 3.
The resulting tensor contains two overlapping three-site labels and
an inner wire. The error space is transmitted only once across the cut.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Prices.Motion

open Spectral Finset
open scoped Classical

variable {F : Type} [Field F] {s j r p : ℕ}

abbrev Both (s j : ℕ) := Out s × Fin j

private def left (x : Both s j) : Leg s j := (x.1.1, x.2)
private def right (x : Both s j) : Leg s j := (x.1.2, x.2)

private def oneSide (A : Out s → Leg s j → Leg s j → F) (x : Fin 4 → Both s j) :=
  if (x 0).1 = (x 1).1 then A (x 0).1 (left (x 2)) (right (x 3)) else 0

def label (F : Type) [Field F] (i : Fin 4) (n : ℕ) : Tensor F (Fin 4) :=
  Tensor.shared F {i, 0, 1} n
local notation "wire" => Tensor.wire (S := Fin 4) F

private theorem oneSide_lower [NeZero s] [NeZero j] :
    label F 2 s * label F 3 s * wire 2 3 j ≤
      Tensor.array (oneSide (s := s) (j := j) (entry F)) := by
  let a := Raw.port (n := s) ({2, 0, 1} : Finset (Fin 4))
  let b := Raw.port (n := s) ({3, 0, 1} : Finset (Fin 4))
  let c := Raw.port (n := j) ({2, 3} : Finset (Fin 4))
  let g (i : Fin 4) (t : Both s j) : Both s j := ((a i t.1.1, b i t.1.2), c i t.2)
  have hg : Tensor.signals F g = label F 2 s * label F 3 s * wire 2 3 j := by
    rw [show Tensor.signals F g = _ from
      Tensor.signals_mul (fun i (t : Out s) => (a i t.1, b i t.2)) c, Tensor.signals_mul a b]
    rfl
  rw [← hg]
  let P := Raw.ofTable (fun _ : Fin 4 => Both s j) (oneSide (entry F))
  let v (i : Fin 4) (t : Both s j) : F := if t = g i t then 1 else 0
  let L (i : Fin 4) (x y : Both s j) := if y = x then v i x else 0
  refine ⟨L, fun x => ?_⟩
  change Fin 4 → Both s j at x
  change (∑ t : Both s j, ∏ i, if x i = g i t then (1 : F) else 0) =
    ∑ t : P.term, ∏ i, ∑ y : Both s j, (if y = x i then v i (x i) else 0) * P.factor t i y
  have hv (t : P.term) (i : Fin 4) :
      (∑ y : Both s j, (if y = x i then v i (x i) else 0) * P.factor t i y) =
        v i (x i) * P.factor t i (x i) := by
    rw [Fintype.sum_eq_single (x i)]
    · simp
    · intro y h; simp [h]
  simp only [hv, prod_mul_distrib, ← mul_sum]
  rw [show (∑ t : P.term, ∏ i, P.factor t i (x i)) = _ from Raw.coeff_ofTable _ _ x]
  rw [Fintype.sum_eq_single ((x 0).1, (x 2).2)]
  · simp [oneSide, entry, left, right, v, g, a, b, c, Raw.port, Fin.prod_univ_four, Prod.ext_iff]
    grind
  · intro t ht
    by_cases he : x 0 = g 0 t
    · apply prod_eq_zero (mem_univ 2)
      refine ite_eq_right fun h => ht (Prod.ext ?_ ?_)
      · simpa [g, a, b, Raw.port] using (congrArg Prod.fst he).symm
      · simpa [g, c, Raw.port] using (congrArg Prod.snd h).symm
    · exact prod_eq_zero (mem_univ 0) (ite_eq_right he)

private theorem short_le (u v : Out s → Fin p → Leg s j → F) :
    Tensor.array (oneSide (short F u v)) ≤ ((s * s : ℕ) : Tensor F (Fin 4)) * wire 2 3 p := by
  let g (i : Fin 4) (y : Both s p) : Both s p := (y.1, Raw.port {2, 3} i y.2)
  have hg : Tensor.signals F g = ((s * s : ℕ) : Tensor F (Fin 4)) * wire 2 3 p := by
    rw [show Tensor.signals F g = _ from
      Tensor.signals_mul (fun (_ : Fin 4) (e : Out s) => e) (Raw.port (n := p) {2, 3})]
    change Tensor.ofRaw (Raw.diag F (Fin 4) (Out s)) * _ = _
    rw [Tensor.diag_eq_natCast, Fintype.card_prod, Fintype.card_fin]
    rfl
  rw [← hg]
  let M (i : Fin 4) (x : Both s j) (y : Both s p) : F :=
    ![if x.1 = y.1 then 1 else 0, if x.1 = y.1 then 1 else 0,
      u y.1 y.2 (left x), v y.1 y.2 (right x)] i
  refine ⟨M, fun x => ?_⟩
  change Fin 4 → Both s j at x
  rw [Raw.coeff_ofTable]
  change oneSide _ _ = ∑ t : Both s p, ∏ i, ∑ y : Both s p,
    M i (x i) y * if y = g i t then 1 else 0
  have delta (i) (t : Both s p) :
      (∑ y : Both s p, M i (x i) y * if y = g i t then 1 else 0) = M i (x i) (g i t) := by
    rw [Fintype.sum_eq_single (g i t)]
    · simp
    · intro y hy; simp [hy]
  simp_rw [delta, Fin.prod_univ_four]
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single (x 0).1]
  · by_cases h : (x 1).1 = (x 0).1
    · simp [oneSide, short, g, Raw.port, M, h]
    · simp [oneSide, g, M, h, Ne.symm h]
  · intro e he
    simp [g, M, Ne.symm he]

theorem Decodes.one_side (h : Decodes F s j r p) (hs : 0 < s) (hj : 0 < j) :
    label F 2 s * label F 3 s * wire 2 3 j ≤
      ((s * s : ℕ) : Tensor F (Fin 4)) * wire 2 3 p +
        wire 0 2 r * wire 0 1 (s * s * j) * wire 2 3 (s * s * j) := by
  have : NeZero s := ⟨hs.ne'⟩
  have : NeZero j := ⟨hj.ne'⟩
  obtain ⟨u, v, c, b, he⟩ := h
  let L t (x : Fin 4 → Both s j) := if (x 0).1 = (x 1).1 then c (x 0).1 t else 0
  let R t (x : Fin 4 → Both s j) := b t (left (x 2)) (right (x 3))
  let err x := ∑ t, L t x * R t x
  let g (i : Fin 4) : Fin 4 := if i.val < 2 then 0 else 2
  let E := Raw.ofTable (fun _ => Both s j) err
  have hcut : Tensor.place g (Tensor.ofRaw E) ≤ wire 0 2 r := by
    have h := Tensor.separated_le (fun _ => Both s j) err (fun i => i.val < 2) L R
      (fun _ => rfl) (fun t x y h => by unfold L; rw [h 0 (by decide), h 1 (by decide)])
      (fun t x y h => by unfold R; rw [h 2 (by decide), h 3 (by decide)]) (0 : Fin 4) 2
    rwa [Fintype.card_fin] at h
  have hg := Tensor.transport E g id
  rw [Tensor.place_id, Fin.prod_univ_four] at hg
  have hc (i : Fin 4) : Fintype.card (E.leg i) = s * s * j := by change Fintype.card (Both s j) = _; simp
  simp [hc, show g 0 = 0 from rfl, show g 1 = 0 from rfl, show g 2 = 2 from rfl, show g 3 = 2 from rfl,
    Tensor.wire_self F _ (by positivity : 0 < s * s * j)] at hg
  have herr : Tensor.array err ≤ wire 0 2 r * wire 0 1 (s * s * j) * wire 2 3 (s * s * j) := by
    rw [mul_assoc]
    apply hg.trans
    rw [mul_comm (Tensor.place _ _), mul_comm (wire 0 2 r)]
    exact Tensor.mul_le_mul_left _ _ _ hcut
  refine oneSide_lower.trans ?_
  rw [show oneSide (entry F) = fun x => oneSide (short F u v) x + err x by
    funext x
    by_cases h : (x 0).1 = (x 1).1 <;> simp [oneSide, L, R, err, h, he]]
  refine (Tensor.array_sum _ _).trans ((Tensor.add_le_add_right _ _ _ (short_le u v)).trans ?_)
  rw [add_comm _ (Tensor.array err), add_comm _ (wire 0 2 r * wire 0 1 (s * s * j) * wire 2 3 (s * s * j))]
  exact Tensor.add_le_add_right _ _ _ herr

end Unification.OmegaNetworks.Compression.Prices.Motion
end

/-! The one-sided test bounds the sum of two three-terminal label rates. -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Prices.Motion

open Spectral
variable {F : Type} [Field F] {a h ε δ : ℝ}
local notation "wire" => Tensor.wire (S := Fin 4) F

private theorem label_rate (f : Tensor F (Fin 4) →+* ℝ) (hf : Monotone f) (i : Fin 4)
    {n : ℕ} (hn : 0 < n) :
    f (label F i n) = (n : ℝ) ^ Tensor.values 1 f (label F i 2) := by
  have hm : Monotone (label F i) := fun _ _ h => Tensor.shared_mono F {i, 0, 1} (by simp) h
  have hu (s : ℕ) (hs : 0 < s) : 1 ≤ f (label F i s) ∧ f (label F i s) ≤ (s : ℝ) := by
    constructor
    · simpa [label, Tensor.shared_one] using hf (hm hs)
    · have he := Tensor.shared_subset F (Finset.subset_univ ({i, 0, 1} : Finset (Fin 4))) s
      rw [Tensor.shared_all] at he
      simpa [label] using hf he
  obtain ⟨p, _, _, he⟩ := States.exists_power_of_monotone_multiplicative (fun n => f (label F i n))
    (fun _ _ _ _ => (congrArg f (Tensor.shared_mul F _ _ _)).trans (f.map_mul _ _))
    (fun _ _ _ h => hf (hm h)) hu
  have hp : Tensor.values 1 f (label F i 2) = p := by
    rw [Tensor.values, one_mul, he 2 (by decide), Nat.cast_ofNat, Real.log_rpow (by norm_num),
      mul_div_cancel_right₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  rw [hp, he n hn]

private theorem logs {L R E : ℝ} (hl : 0 < L) (hr : 0 < R) (he : 0 < E) (h : L ≤ R + E) :
    Real.log L ≤ Real.log 2 + Real.log R ∨ Real.log L ≤ Real.log 2 + Real.log E := by
  rcases le_total E R with h' | h'
  · left
    rw [← Real.log_mul (by norm_num) hr.ne']
    exact Real.log_le_log hl (by linarith)
  · right
    rw [← Real.log_mul (by norm_num) he.ne']
    exact Real.log_le_log hl (by linarith)

private theorem finite_cost {s j r p : ℕ} (hs : 0 < s) (hj : 0 < j) (hr : 0 < r) (hp : 0 < p)
    (H : Decodes F s j r p) {D : ℝ} {P : Tensor F (Fin 4) → ℝ}
    (hP : P ∈ Tensor.ordinary F (Fin 4) D) (ha : P (wire 0 2 2) = a)
    (hh : P (wire 0 1 2) = h) (hh' : P (wire 2 3 2) = h) :
    let L := (P (label F 2 2) + P (label F 3 2)) * Real.log s + h * Real.log j
    L ≤ P 2 * (Real.log 2 + 2 * Real.log s) + h * Real.log p ∨
      L ≤ P 2 * Real.log 2 + a * Real.log r + 2 * h * (2 * Real.log s + Real.log j) := by
  obtain ⟨d, hd, f, hf, rfl⟩ := hP
  have ht := hf (H.one_side hs hj)
  rw [f.map_add, f.map_mul, f.map_mul, f.map_mul, f.map_mul, f.map_mul, map_natCast f] at ht
  simp only [label_rate f hf _ hs, Tensor.price_wire f hf _ _ hj,
    Tensor.price_wire f hf _ _ hp, Tensor.price_wire f hf _ _ hr,
    Tensor.price_wire f hf _ _ (by positivity : 0 < s * s * j), Nat.cast_mul] at ht
  have he := logs (by positivity) (by positivity) (by positivity) ht
  simp (disch := positivity) only [Real.log_mul, Real.log_rpow] at he
  have htwo : Tensor.values d f 2 = d := by
    rw [Tensor.values, map_ofNat, div_self (Real.log_pos (by norm_num)).ne', mul_one]
  change d * Tensor.dist f 0 2 = a at ha
  change d * Tensor.dist f 0 1 = h at hh
  change d * Tensor.dist f 2 3 = h at hh'
  have hm (i : Fin 4) : d * Tensor.values 1 f (label F i 2) = Tensor.values d f (label F i 2) := by
    simp [Tensor.values]
  dsimp only
  rw [htwo]
  rcases he with he | he
  all_goals
    have he' := mul_le_mul_of_nonneg_left he hd.1
    simp only [mul_add, ← mul_assoc, hm, ha, hh, hh'] at he'
  · exact .inl (by linarith only [he'])
  · exact .inr (by linarith only [he'])

theorem one_rate
    (H : ∀ n : ℕ, ∃ s j r p : ℕ, n ≤ s ∧ 0 < r ∧ 0 < p ∧ (s : ℝ) ^ (1 / 2 - ε) * p ≤ j ∧
      (r : ℝ) ≤ (s : ℝ) ^ (2 - δ) ∧ j ≤ s ^ 3 ∧ Decodes F s j r p)
    {D : ℝ} {P : Tensor F (Fin 4) → ℝ} (hP : P ∈ Tensor.ordinary F (Fin 4) D)
    (ha : P (wire 0 2 2) = a) (hh : P (wire 0 1 2) = h) (hh' : P (wire 2 3 2) = h)
    (ha' : 0 ≤ a) (hh₀ : 0 ≤ h) (hgap : 7 * h < a * δ)
    (hlo : 2 * a ≤ P (label F 2 2) + P (label F 3 2)) :
    P (label F 2 2) + P (label F 3 2) + (1 / 2 - ε) * h ≤ 2 * P 2 := by
  by_contra! bad
  let L := P (label F 2 2) + P (label F 3 2) + (1 / 2 - ε) * h - 2 * P 2
  have h₁ : 0 < L := sub_pos.mpr bad
  have h₂ := sub_pos.mpr hgap
  let B := P 2 * Real.log 2
  let M := max (B / L) (B / (a * δ - 7 * h))
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.exp M)
  obtain ⟨s, j, r, p, hs, hr, hp, hj, hr', hc, hd⟩ := H n
  have hm := hn.trans_le (Nat.cast_le.mpr hs : (n : ℝ) ≤ s)
  have hs' := (Real.exp_pos M).trans hm
  have he : 0 < (s : ℝ) ^ (1 / 2 - ε) * p := by positivity
  have hj' := he.trans_le hj
  have hl := (Real.lt_log_iff_exp_lt hs').mpr hm
  have hL := (div_lt_iff₀ h₁).mp ((le_max_left _ _).trans_lt hl)
  have hR := (div_lt_iff₀ h₂).mp ((le_max_right _ _).trans_lt hl)
  rcases finite_cost (Nat.cast_pos.mp hs') (Nat.cast_pos.mp hj') hr hp hd hP ha hh hh' with h | h
  · have hv := Real.log_le_log he hj
    rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hs'] at hv
    unfold L B at hL
    linarith only [h, hL, mul_le_mul_of_nonneg_left hv hh₀]
  · have ht := Real.log_le_log (Nat.cast_pos.mpr hr) hr'
    have hu := Real.log_le_log hj' (show (j : ℝ) ≤ (s : ℝ) ^ 3 by exact_mod_cast hc)
    rw [Real.log_pow, Nat.cast_ofNat] at hu
    rw [Real.log_rpow hs'] at ht
    unfold B at hR
    linarith only [h, hR, mul_le_mul_of_nonneg_left hu hh₀, mul_le_mul_of_nonneg_left ht ha',
      mul_le_mul_of_nonneg_right hlo (show 0 ≤ Real.log (s : ℝ) by positivity)]

end Unification.OmegaNetworks.Compression.Prices.Motion
end

section
/-!
# Parameters for private products

First fix the power count to amortize the two index strings per private
output. Then take the rank slack small compared with the sparse saving.
Rounding up to a binary length and the fixed multiplicative constant
each consume at most one further rank slack.
-/

namespace Unification.OmegaNetworks.Compression.Prices.Motion
open Real Filter

private theorem natpower (x : ℝ) (hx : 0 < x) (k : ℕ) :
    x ^ k = exp (log x * k) := by rw [← rpow_natCast, rpow_def_of_pos hx]

theorem private_at_rate {F : Type} [Field F] (h : SparseApprox F)
    {x ε : ℝ} (he : 0 < ε)
    (hrank : ∀ δ : ℝ, 0 < δ → ∀ n : ℕ, ∃ s j r : ℕ, n ≤ s ∧
      (s : ℝ) ^ (x + ε) ≤ j ∧ (r : ℝ) ≤ (s : ℝ) ^ (2 + δ) ∧ Rectangle.RankLE F s s j r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ m : ℕ, ∃ s j r p : ℕ, m ≤ s ∧ 0 < r ∧ 0 < p ∧
      (s : ℝ) ^ (x + δ) * p ≤ j ∧ (r : ℝ) ≤ (s : ℝ) ^ (2 - δ) ∧ j ≤ s ^ 3 ∧
        Decodes F s j r p := by
  obtain ⟨n, hn⟩ := exists_nat_gt (12 / ε)
  obtain ⟨c, C, hc, hc', hC, happrox⟩ := h n
  let k := (n : ℝ) + 1
  have hk : 1 ≤ k := by unfold k; simp
  have hek : 12 ≤ k * ε := by unfold k; rw [div_lt_iff₀ he] at hn; linarith
  let δ := min (ε / 2) (c / (4 * k))
  have hd : 0 < δ := lt_min (half_pos he) (by positivity)
  have hd' : δ ≤ ε / 2 := min_le_left _ _
  have hdc : δ * (4 * k) ≤ c := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hd₁ : δ ≤ 1 / 4 := by nlinarith
  have hcost : δ + (k - c) * (2 + 2 * δ) ≤ k * (2 - δ) := by nlinarith
  have hshort : k * (x + δ) + 2 * (2 + 2 * δ) ≤ k * (x + ε) := by nlinarith
  have hlog₂ : 0 < log 2 := by positivity
  obtain ⟨S, hS⟩ := eventually_atTop.mp ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    |>.eventually_ge_atTop ((max (log C) (log 2)) / δ))
  refine ⟨δ, hd, fun m => ?_⟩
  obtain ⟨s, j, r, hs, hj, hr, hdec⟩ := hrank δ hd (max 2 (max S m))
  have hs' : 1 ≤ (s : ℝ) := by exact_mod_cast (show 1 ≤ s by omega)
  have hs₀ : 0 < (s : ℝ) := zero_lt_one.trans_le hs'
  let L := log s
  have hL : 0 ≤ L := log_nonneg hs'
  have hbig : max (log C) (log 2) ≤ L * δ := (div_le_iff₀ hd).mp (hS s (by omega))
  let b := ⌈L * (2 + δ) / log 2⌉₊
  have hb₁ : L * (2 + δ) ≤ b * log 2 := (div_le_iff₀ hlog₂).mp (Nat.le_ceil _)
  have hb₂ : (b : ℝ) * log 2 ≤ L * (2 + 2 * δ) := by
    have ht := Nat.ceil_lt_add_one (show 0 ≤ L * (2 + δ) / log 2 by positivity)
    have ht' := mul_lt_mul_of_pos_right ht hlog₂
    rw [add_mul, div_mul_cancel₀ _ hlog₂.ne', one_mul] at ht'
    exact ht'.le.trans (by linarith [le_max_right (log C) (log 2)])
  have hcap : (s : ℝ) ^ (2 + δ) ≤ (2 : ℝ) ^ b := by
    rw [rpow_def_of_pos hs₀, natpower _ (by norm_num), exp_le_exp, mul_comm (log 2)]
    exact hb₁
  have hsq : (s : ℝ) * s ≤ (s : ℝ) ^ (2 + δ) := by
    rw [← pow_two, ← rpow_two]
    exact rpow_le_rpow_of_exponent_le hs' (by linarith)
  obtain ⟨t, ht, hbound, hdecode⟩ := happrox s j r b (by exact_mod_cast hr.trans hcap)
    (by exact_mod_cast hsq.trans hcap) hdec
  refine ⟨s ^ (n + 1), j ^ (n + 1), t, 2 ^ (2 * b), (show m ≤ s by omega).trans (Nat.le_self_pow (by omega) _),
    ht, by positivity, ?_, ?_, ?_, hdecode⟩
  · push_cast
    apply le_trans _ (pow_le_pow_left₀ (by positivity) hj (n + 1))
    rw [← rpow_natCast_mul hs₀.le, ← rpow_mul_natCast hs₀.le, rpow_def_of_pos hs₀,
      rpow_def_of_pos hs₀, natpower _ (by norm_num), ← exp_add, exp_le_exp]
    push_cast
    unfold L at hb₂ hL
    unfold k at hshort
    linarith only [hb₂, mul_le_mul_of_nonneg_left hshort hL]
  · have hC' : C ≤ exp (L * δ) := le_exp_of_log_le ((le_max_left _ _).trans hbig)
    refine hbound.trans ((mul_le_mul_of_nonneg_right hC' (by positivity)).trans ?_)
    rw [Nat.cast_pow, ← rpow_natCast_mul hs₀.le, rpow_def_of_pos hs₀,
      rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← exp_add, exp_le_exp]
    push_cast
    have h₁ := mul_le_mul_of_nonneg_left hcost hL
    have h₂ := mul_le_mul_of_nonneg_left hb₂ (by linarith : 0 ≤ k - c)
    unfold k L at h₁ h₂
    unfold L
    linarith only [h₁, h₂]
  · have hpos : 0 < s := by omega
    have harea := hdec.cycle.area hpos
    have hj' : j ≤ r := le_trans (by simpa using Nat.mul_le_mul_right j hpos) harea
    have hpow : (r : ℝ) ≤ (s : ℝ) ^ (3 : ℕ) := by
      rw [← rpow_natCast]
      exact hr.trans (rpow_le_rpow_of_exponent_le hs' (by norm_num; linarith))
    rw [← pow_mul, mul_comm (n + 1), pow_mul]
    exact Nat.pow_le_pow_left (hj'.trans (by exact_mod_cast hpow)) _

end Unification.OmegaNetworks.Compression.Prices.Motion
end

/-!
# Short output sums from a strict dual threshold

A sparse row is evaluated by a short list of products specific to that
output. Each rank-one summand in the error matrix contributes just one
common bilinear form. The two within-pair wires pay for the short lists,
so the four-site obstruction does not need one private product per output.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Prices.Motion

open Finset
open scoped Classical

variable {F X Y I : Type} [Field F] [Fintype I] {s j p : ℕ}

private theorem pad_sum (L : I → X → F) (R : I → Y → F) (h : Fintype.card I ≤ p) :
    ∃ (U : Fin p → X → F) (V : Fin p → Y → F), ∀ x y,
      ∑ i, L i x * R i y = ∑ t, U t x * V t y := by
  let e : Fin p ≃ I ⊕ Fin (p - Fintype.card I) := Fintype.equivOfCardEq (by simp; omega)
  let u := Sum.elim L (fun _ : Fin (p - Fintype.card I) => 0)
  let v := Sum.elim R (fun _ : Fin (p - Fintype.card I) => 0)
  refine ⟨u ∘ e, v ∘ e, fun x y => ?_⟩
  simp only [Function.comp_apply]
  rw [e.sum_comp (fun i => u i x * v i y), Fintype.sum_sum_type]
  simp [u, v]

private theorem decode {R : ℝ} (M D : Matrix I I F) (hl : Low (M - D) R)
    (hs : ∀ x, #{y | D x y ≠ 0} ≤ p)
    (row : Out s → I) (u v : I → Leg s j → F)
    (he : ∀ e x y, entry F e x y = ∑ t, M (row e) t * (u t x * v t y)) :
    ∃ t : ℕ, 0 < t ∧ (t : ℝ) ≤ R + 1 ∧ Decodes F s j t p := by
  let T (e : Out s) : Finset I := {t | D (row e) t ≠ 0}
  have hshort (e : Out s) :
      ∃ a b : Fin p → Leg s j → F, ∀ x y, ∑ t, D (row e) t * (u t x * v t y) =
        ∑ l, a l x * b l y := by
    obtain ⟨a, b, h⟩ := pad_sum (fun (t : T e) x => D (row e) t * u t x) (fun (t : T e) => v t)
      (show Fintype.card ↥(T e) ≤ p by rw [Fintype.card_coe]; exact hs _)
    refine ⟨a, b, fun x y => ?_⟩
    rw [← h x y]
    simp_rw [mul_assoc]
    rw [sum_coe_sort (T e) (fun t => D (row e) t * (u t x * v t y))]
    symm
    apply sum_subset (subset_univ _)
    intro k _ hk
    have hz : D (row e) k = 0 := by simpa [T] using hk
    simp [hz]
  choose a b hab using hshort
  obtain ⟨J, _, hJ, L, U, hLU⟩ := hl
  let E (t : J) (x : Leg s j × Leg s j) := ∑ l, U t l * (u l x.1 * v l x.2)
  obtain ⟨c, d, hcd⟩ := pad_sum (fun t e => L (row e) t) E (Nat.le_succ _)
  refine ⟨Fintype.card J + 1, by omega, by simpa using add_le_add_left hJ 1, a, b,
    fun e t => c t e, fun t x y => d t (x, y), fun e x y => ?_⟩
  have eqn (t : I) : M (row e) t = D (row e) t + ∑ k, L (row e) k * U k t := by
    have h := congrArg (fun P : Matrix I I F => P (row e) t) hLU
    exact sub_eq_iff_eq_add'.mp h
  rw [he, short, ← hab, ← hcd e (x, y)]
  simp only [eqn, add_mul, sum_add_distrib, sum_mul, E, mul_sum, mul_assoc]
  rw [sum_comm]

theorem sparseApprox (F : Type) [Field F] : SparseApprox F := by
  intro n
  obtain ⟨c, C, hc, hc', hC, h⟩ := sparse_power (F := F) n
  refine ⟨c, C + 1, hc, hc', by linarith, fun s j r m hr hs hk => ?_⟩
  obtain ⟨M, row, u, v, he⟩ := padded_power n hr hs hk
  obtain ⟨D, hl, hD⟩ := h m M
  obtain ⟨t, ht, hbound, hdec⟩ := decode _ D hl hD row u v he
  refine ⟨t, ht, hbound.trans ?_, hdec⟩
  rw [add_mul, one_mul]
  exact add_le_add_right (Real.one_le_rpow (by norm_num) (mul_nonneg (by linarith) (by positivity))) _

end Unification.OmegaNetworks.Compression.Prices.Motion
end
