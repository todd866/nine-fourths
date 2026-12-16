-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local network namespace and list estimates.
import Unification.OmegaNetworks.Network
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Ring

/-!
# A single-list distinctness network

Bitonic sorting followed by a test of adjacent entries gives a network of
size at most `2000 * bits w * w ^ 2` for every positive width over any field.

## Testing a sorted list for duplicates

Each internal node checks the boundary between its two sublists. Even
copying the input at every level costs only a logarithmic factor.
-/

namespace Unification.OmegaNetworks

variable {a : Wire}

theorem wd_tree (w : ℕ) (a : Wire) : wd (tree w a) = 2 ^ w * wd a := by
  induction w with
  | zero => simp [tree]
  | succ w ih =>
    change wd (tree w a) + wd (tree w a) = _
    rw [ih, pow_succ]
    ring

private def edge (right : Bool) : (w : ℕ) → Val (tree w a) → Val a
  | 0, x => x
  | w + 1, x => edge right w (if right then x.2 else x.1)

private theorem edge_net (F : Type) [Field F] (right : Bool) (w : ℕ) :
    DNet F (tree w a) a (edge right w) (2 * wd (tree w a)) := by
  induction w with
  | zero => exact (DNet.id F a).mono (by change wd a ≤ 2 * wd a; omega)
  | succ w ih =>
    have h : DNet F (tree (w + 1) a) (tree w a)
        (fun x => if right then x.2 else x.1) (wd (tree (w + 1) a)) := by
      cases right
      · exact DNet.fst F _ _
      · exact DNet.snd F _ _
    apply (h.comp ih).mono
    change _ + 2 * wd (tree w a) ≤ 2 * (wd (tree w a) + wd (tree w a))
    simp only [wd]
    omega

variable [LinearOrder (Val a)]

private theorem edges (w : ℕ) (x : Val (tree w a))
    (hs : (flatten w x).Pairwise (· ≤ ·)) :
    edge false w x ∈ flatten w x ∧ edge true w x ∈ flatten w x ∧
      ∀ z ∈ flatten w x, edge false w x ≤ z ∧ z ≤ edge true w x := by
  induction w with
  | zero => simp [edge, flatten]
  | succ w ih =>
    obtain ⟨hl, hr, hcross⟩ := List.pairwise_append.mp hs
    obtain ⟨hmin, _, hb⟩ := ih x.1 hl
    obtain ⟨_, hmax, hc⟩ := ih x.2 hr
    refine ⟨List.mem_append_left _ hmin, List.mem_append_right _ hmax, ?_⟩
    intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact ⟨(hb z hz).1, hcross _ hz _ hmax⟩
    · exact ⟨hcross _ hmin _ hz, (hc z hz).2⟩

def adjacent : (w : ℕ) → Val (tree w a) → Bool
  | 0, _ => true
  | w + 1, x => (adjacent w x.1 && adjacent w x.2) &&
      decide (edge true w x.1 < edge false w x.2)

theorem adjacent_iff (w : ℕ) (x : Val (tree w a))
    (hs : (flatten w x).Pairwise (· ≤ ·)) :
    adjacent w x = true ↔ (flatten w x).Nodup := by
  induction w with
  | zero => simp [adjacent, flatten]
  | succ w ih =>
    obtain ⟨hl, hr, hcross⟩ := List.pairwise_append.mp hs
    obtain ⟨_, hmax, hb⟩ := edges w x.1 hl
    obtain ⟨hmin, _, hc⟩ := edges w x.2 hr
    rw [adjacent, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, ih _ hl, ih _ hr,
      flatten, List.nodup_append, and_assoc]
    apply and_congr_right'
    apply and_congr_right'
    constructor
    · intro h z hz y hy
      exact ne_of_lt (((hb z hz).2.trans_lt h).trans_le (hc y hy).1)
    · intro h
      exact lt_of_le_of_ne (hcross _ hmax _ hmin) (h _ hmax _ hmin)

theorem adjacent_net {F : Type} [Field F] {k : ℕ}
    (h : DNet F (.pair a a) .bit (fun x => decide (x.1 < x.2)) k) (w : ℕ) :
    DNet F (tree w a) .bit (adjacent w) (2 ^ w * (w + 1) * (8 * wd a + k + 4)) := by
  induction w with
  | zero =>
    apply ((DNet.discard F a).comp (DNet.table F .unit .bit (fun _ => true) (by decide))).mono
    simp
    omega
  | succ w ih =>
    let gate := DNet.table F (.pair .bit .bit) .bit (fun x => x.1 && x.2) (by decide)
    have children := (ih.par ih).comp gate
    have boundary := ((edge_net (a := a) F true w).par (edge_net F false w)).comp h
    apply ((children.pair boundary).comp gate).mono
    simp only [wd, wd_tree, pow_succ]
    have hp : 1 ≤ 2 ^ w := Nat.one_le_pow _ _ (by decide)
    nlinarith [Nat.mul_le_mul_right k hp]

end Unification.OmegaNetworks

/-! # Bitonic sorting network on balanced arrays -/

namespace Unification.OmegaNetworks

def reverseTree {a : Wire} : (w : ℕ) → Val (tree w a) → Val (tree w a)
  | 0, x => x
  | w + 1, x => (reverseTree w x.2, reverseTree w x.1)

theorem flatten_reverseTree {a : Wire} (w : ℕ) (x : Val (tree w a)) :
    flatten w (reverseTree w x) = (flatten w x).reverse := by
  induction w with
  | zero => rfl
  | succ w ih => simp only [reverseTree, flatten, List.reverse_append, ih]

variable {a : Wire} [LinearOrder (Val a)]

/-- Compare opposite entries, putting the smaller one in the left subtree. -/
def splitTree : (w : ℕ) → Val (tree (w + 1) a) → Val (tree (w + 1) a)
  | 0, x => (min x.1 x.2, max x.1 x.2)
  | w + 1, x =>
    let p := splitTree w (x.1.1, x.2.1)
    let q := splitTree w (x.1.2, x.2.2)
    ((p.1, q.1), (p.2, q.2))

def mergeTree : (w : ℕ) → Val (tree w a) → Val (tree w a)
  | 0, x => x
  | w + 1, x =>
    let p := splitTree w x
    (mergeTree w p.1, mergeTree w p.2)

def sortTree : (w : ℕ) → Val (tree w a) → Val (tree w a)
  | 0, x => x
  | w + 1, x =>
    mergeTree (w + 1) (sortTree w x.1, reverseTree w (sortTree w x.2))

private theorem perm_swap_middle {α : Type} (l₁ l₂ l₃ l₄ : List α) :
    ((l₁ ++ l₂) ++ (l₃ ++ l₄)).Perm ((l₁ ++ l₃) ++ (l₂ ++ l₄)) := by
  simpa only [List.append_assoc] using
    (List.perm_append_comm_assoc l₂ l₃ l₄).append_left l₁

theorem splitTree_perm (w : ℕ) (x : Val (tree (w + 1) a)) :
    (flatten (w + 1) (splitTree w x)).Perm (flatten (w + 1) x) := by
  induction w with
  | zero =>
    change [min x.1 x.2, max x.1 x.2].Perm [x.1, x.2]
    rcases le_total x.1 x.2 with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h]
      exact List.Perm.swap ..
  | succ w ih =>
    let p := splitTree w (x.1.1, x.2.1)
    let q := splitTree w (x.1.2, x.2.2)
    exact (perm_swap_middle (flatten w p.1) (flatten w q.1)
      (flatten w p.2) (flatten w q.2)).trans
      (((ih (x.1.1, x.2.1)).append (ih (x.1.2, x.2.2))).trans
        (perm_swap_middle (flatten w x.1.1) (flatten w x.2.1)
          (flatten w x.1.2) (flatten w x.2.2)))

theorem mergeTree_perm (w : ℕ) (x : Val (tree w a)) :
    (flatten w (mergeTree w x)).Perm (flatten w x) := by
  induction w with
  | zero => exact List.Perm.refl _
  | succ w ih =>
    exact ((ih (splitTree w x).1).append (ih (splitTree w x).2)).trans (splitTree_perm w x)

theorem sortTree_perm (w : ℕ) (x : Val (tree w a)) :
    (flatten w (sortTree w x)).Perm (flatten w x) := by
  induction w with
  | zero => exact List.Perm.refl _
  | succ w ih =>
    apply (mergeTree_perm (w + 1) (sortTree w x.1, reverseTree w (sortTree w x.2))).trans
    simp only [flatten, flatten_reverseTree]
    exact (ih x.1).append ((List.reverse_perm _).trans (ih x.2))

end Unification.OmegaNetworks

/-!
# Trivalent realization of the sorting network

Splitting applies one layer of comparators to corresponding records.
Merging adds at most one such layer per level. Sorting merges at every level.
The cost includes identities on single records. Reversals and the
permutations between layers only relabel ports.
-/

namespace Unification.OmegaNetworks

private theorem rewire_reverseTree (w : ℕ) (a : Wire) :
    Rewire (tree w a) (tree w a) (reverseTree w) := by
  induction w with
  | zero => exact Rewire.id a
  | succ w ih => exact (Rewire.swap _ _).comp (ih.par ih)

variable {F : Type} [Field F] {a : Wire} [LinearOrder (Val a)] {k : ℕ}
    (h : DNet F (.pair a a) (.pair a a) (fun x => (min x.1 x.2, max x.1 x.2)) k)

include h

private theorem splitTree_net (w : ℕ) :
    DNet F (tree (w + 1) a) (tree (w + 1) a) (splitTree w) (2 ^ w * k) := by
  induction w with
  | zero => rw [pow_zero, one_mul]; exact h
  | succ w ih =>
    have hm := Rewire.middle (tree w a) (tree w a) (tree w a) (tree w a)
    rw [show 2 ^ (w + 1) * k = 2 ^ w * k + 2 ^ w * k by ring]
    exact ((ih.par ih).pre hm).post hm

private theorem mergeTree_net (w : ℕ) :
    DNet F (tree w a) (tree w a) (mergeTree w) (2 ^ w * (w * k + wd a)) := by
  induction w with
  | zero =>
    rw [pow_zero, one_mul, zero_mul, zero_add]
    exact DNet.id F a
  | succ w ih =>
    refine ((splitTree_net h w).comp (ih.par ih)).mono ?_
    ring_nf
    omega

theorem sortTree_net (w : ℕ) :
    DNet F (tree w a) (tree w a) (sortTree w) (2 ^ w * (w + 1) ^ 2 * (k + wd a)) := by
  induction w with
  | zero => exact (DNet.id F a).mono (by simp)
  | succ w ih =>
    have hp := ih.par (ih.post (rewire_reverseTree w a))
    refine (hp.comp (mergeTree_net h (w + 1))).mono ?_
    ring_nf
    omega

end Unification.OmegaNetworks

/-!
# A linear-size compare-and-exchange network on words

Comparison folds a single bit of state up the word. Selection copies that bit
to all positions, then multiplexes them in parallel. This avoids paying for
identity on a shrinking word at each step of a sequential selection.
-/

namespace Unification.OmegaNetworks

@[simp] theorem wd_word (n : ℕ) : wd (word n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [wd, ih, Nat.add_comm]

/-- Lexicographic order with the first bit most significant. -/
instance wordOrder : (n : ℕ) → LinearOrder (Val (word n))
  | 0 => inferInstanceAs (LinearOrder Unit)
  | n + 1 => @Prod.Lex.instLinearOrder Bool (Val (word n)) _ (wordOrder n)

private theorem word_lt_succ (n : ℕ) (x y : Val (word (n + 1))) :
    @LT.lt _ (wordOrder (n + 1)).toLT x y ↔ x.1 < y.1 ∨ x.1 = y.1 ∧ x.2 < y.2 := by
  exact Prod.Lex.toLex_lt_toLex (x := x) (y := y)

variable (F : Type) [Field F]

private abbrev two := Wire.pair .bit .bit

private theorem selectBit :
    DNet F (.pair two .bit) .bit (fun x => if x.2 then x.1.1 else x.1.2) 6 := by
  have dup := ((DNet.id F two).par (DNet.dup F .bit)).post (.middle .bit .bit .bit .bit)
  have yes := DNet.table F two .bit (fun x => x.1 && x.2) (by decide)
  have no := DNet.table F two .bit (fun x => x.1 && !x.2) (by decide)
  have join := DNet.table F two .bit (fun x => x.1 || x.2) (by decide)
  convert (dup.comp (yes.par no)).comp join using 1 <;> try rfl
  funext ⟨⟨p, q⟩, b⟩
  cases b <;> simp

/-- Evaluate both two-input branches and select with the third bit. -/
private theorem ternary (f : Val (.pair two .bit) → Bool) :
    DNet F (.pair two .bit) .bit f 11 := by
  have branch (b : Bool) := DNet.table F two .bit (fun x => f (x, b)) (by decide)
  convert (((branch true).pair (branch false)).par (DNet.id F .bit)).comp (selectBit F) using 1 <;> try rfl
  funext ⟨x, b⟩
  cases b <;> rfl

/-- A strict comparator using a linear number of trivalent vertices. -/
theorem compare_lt (n : ℕ) :
    DNet F (.pair (word n) (word n)) .bit (fun x => decide (x.1 < x.2)) (100 * (n + 1)) := by
  induction n with
  | zero => exact (DNet.table F _ _ _ (by decide)).mono (by decide)
  | succ n ih =>
    have step := ternary F (fun x => decide (x.1.1 < x.1.2 ∨ x.1.1 = x.1.2 ∧ x.2 = true))
    have h := (((DNet.id F two).par ih).pre (.middle .bit (word n) .bit (word n))).comp step
    convert h.mono (n := 100 * (n + 1 + 1)) (by simp only [wd]; omega) using 1
    funext ⟨x, y⟩
    simp only [decide_eq_true_eq, decide_eq_decide]
    exact word_lt_succ n x y

private def repeatBit : (n : ℕ) → Bool → Val (word n)
  | 0, _ => ()
  | n + 1, b => (b, repeatBit n b)

private theorem broadcast (n : ℕ) : DNet F .bit (word n) (repeatBit n) (2 * n + 1) := by
  induction n with
  | zero => exact DNet.discard F .bit
  | succ n ih => exact ((DNet.id F .bit).pair ih).mono (by simp only [wd]; omega)

private def selectBits : (n : ℕ) → Val (word n) → Val (word n) → Val (word n) → Val (word n)
  | 0, _, _, _ => ()
  | n + 1, x, y, mask =>
    (if mask.1 then x.1 else y.1, selectBits n x.2 y.2 mask.2)

private theorem selectBits_repeat (n : ℕ) (x y : Val (word n)) (b : Bool) :
    selectBits n x y (repeatBit n b) = if b then x else y := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [selectBits, repeatBit, ih]; cases b <;> rfl

private abbrev inputs (n : ℕ) := Wire.pair (word n) (word n)

private theorem selectParallel (n : ℕ) :
    DNet F (.pair (inputs n) (word n)) (word n)
      (fun x => selectBits n x.1.1 x.1.2 x.2) (6 * n + 1) := by
  induction n with
  | zero => exact DNet.table F _ _ _ (by decide)
  | succ n ih =>
    have r := ((Rewire.middle .bit (word n) .bit (word n)).par (Rewire.id (word (n + 1)))).comp
      (Rewire.middle two (inputs n) .bit (word n))
    exact (((selectBit F).par ih).pre r).mono (by omega)

theorem selectWord (n : ℕ) :
    DNet F (.pair (inputs n) .bit) (word n)
      (fun x => if x.2 then x.1.1 else x.1.2) (10 * n + 2) := by
  have h := ((DNet.id F (inputs n)).par (broadcast F n)).comp (selectParallel F n)
  simpa only [selectBits_repeat] using
    h.mono (n := 10 * n + 2) (by simp only [wd, wd_word]; omega)

/-- Order the two words while retaining both of them. -/
theorem compare_exchange (n : ℕ) :
    DNet F (.pair (word n) (word n)) (.pair (word n) (word n))
      (fun x => (min x.1 x.2, max x.1 x.2)) (200 * (n + 1)) := by
  have compare := (DNet.id F (inputs n)).pair (compare_lt F n)
  have lower := selectWord F n
  have upper := lower.pre ((Rewire.swap (word n) (word n)).par (.id .bit))
  have h := compare.comp (lower.pair upper)
  convert h.mono (n := 200 * (n + 1)) (by simp only [wd, wd_word]; omega) using 1
  funext ⟨x, y⟩
  by_cases hxy : x < y
  · simp [hxy, min_eq_left hxy.le, max_eq_right hxy.le]
  · simp [hxy, min_eq_right (le_of_not_gt hxy), max_eq_left (le_of_not_gt hxy)]

end Unification.OmegaNetworks

/-!
# Bitonic merge

Bitonicity is expressed by forbidding four ordered positions alternating
between the two classes `x ≤ b` and `b < x`, for every threshold `b`.
Opposite-position comparisons separate the two halves and preserve
bitonicity within each half.
-/

namespace Unification.OmegaNetworks

variable {a : Wire}

private def read : (w : ℕ) → Val (tree w a) → ℕ → Val a
  | 0, x, _ => x
  | w + 1, x, i =>
    if i < 2 ^ w then read w x.1 i else read w x.2 (i - 2 ^ w)

private theorem read_left (w : ℕ) (x : Val (tree (w + 1) a)) {i : ℕ} (h : i < 2 ^ w) :
    read (w + 1) x i = read w x.1 i := by
  simp [read, h]

private theorem read_right (w : ℕ) (x : Val (tree (w + 1) a)) (i : ℕ) :
    read (w + 1) x (2 ^ w + i) = read w x.2 i := by
  simp [read]

private theorem mem_flatten (w : ℕ) (x : Val (tree w a)) (y : Val a) :
    y ∈ flatten w x ↔ ∃ i < 2 ^ w, read w x i = y := by
  induction w with
  | zero => simp [read, flatten, eq_comm]
  | succ w ih =>
    rw [flatten, List.mem_append, ih, ih, pow_succ]
    constructor
    · rintro (⟨i, hi, hy⟩ | ⟨i, hi, hy⟩)
      · exact ⟨i, by omega, (read_left w x hi).trans hy⟩
      · exact ⟨2 ^ w + i, by omega, (read_right w x i).trans hy⟩
    · rintro ⟨i, hi, hy⟩
      rw [read] at hy
      split at hy
      · exact .inl ⟨i, by omega, hy⟩
      · exact .inr ⟨i - 2 ^ w, by omega, hy⟩

private theorem read_pairwise (w : ℕ) (x : Val (tree w a)) {R : Val a → Val a → Prop}
    (h : (flatten w x).Pairwise R) {i j : ℕ} (hij : i < j) (hj : j < 2 ^ w) :
    R (read w x i) (read w x j) := by
  induction w generalizing i j with
  | zero => simp at hj; omega
  | succ w ih =>
    rw [flatten, List.pairwise_append] at h
    rw [pow_succ] at hj
    rw [read, read]
    split <;> split
    · exact ih _ h.1 hij (by omega)
    · exact h.2.2 _ ((mem_flatten ..).2 ⟨i, by omega, rfl⟩)
        _ ((mem_flatten ..).2 ⟨j - 2 ^ w, by omega, rfl⟩)
    · omega
    · exact ih _ h.2.1 (by omega) (by omega)

variable [LinearOrder (Val a)]

private theorem read_split (w : ℕ) (x : Val (tree (w + 1) a)) (i : ℕ) :
    read w (splitTree w x).1 i = min (read w x.1 i) (read w x.2 i) ∧
    read w (splitTree w x).2 i = max (read w x.1 i) (read w x.2 i) := by
  induction w generalizing i with
  | zero => exact ⟨rfl, rfl⟩
  | succ w ih =>
    by_cases h : i < 2 ^ w
    · simpa [read, h, splitTree] using ih (x.1.1, x.2.1) i
    · simpa [read, h, splitTree] using ih (x.1.2, x.2.2) (i - 2 ^ w)

private def NoAlt (u v s t : Prop) : Prop :=
  (u → s → v ∨ t) ∧ (v → t → u ∨ s)

private def Bitonic (w : ℕ) (x : Val (tree w a)) : Prop :=
  ∀ i j k l : ℕ, i < j → j < k → k < l → l < 2 ^ w → ∀ b : Val a,
    NoAlt (read w x i ≤ b) (read w x j ≤ b) (read w x k ≤ b) (read w x l ≤ b)

/-- Test the cut at four positions and their four opposites. Six inherited
constraints suffice for the minima (or) and the maxima (and). -/
private theorem split_cuts {p q r s t u v z : Prop}
    (h₁ : NoAlt p q r s) (h₂ : NoAlt p q r z)
    (h₃ : NoAlt s t u v) (h₄ : NoAlt t u v z)
    (h₅ : NoAlt p q v z) (h₆ : NoAlt r s t u) :
    NoAlt (p ∨ t) (q ∨ u) (r ∨ v) (s ∨ z) ∧
    NoAlt (p ∧ t) (q ∧ u) (r ∧ v) (s ∧ z) := by
  unfold NoAlt at *
  grind

private theorem bitonic_split (w : ℕ) (x : Val (tree (w + 1) a)) (hx : Bitonic (w + 1) x) :
    Bitonic w (splitTree w x).1 ∧ Bitonic w (splitTree w x).2 := by
  have both (i j k l : ℕ) (h₁ : i < j) (h₂ : j < k) (h₃ : k < l) (h₄ : l < 2 ^ w)
      (b : Val a) :
      let cut := fun y => NoAlt (read w y i ≤ b) (read w y j ≤ b)
        (read w y k ≤ b) (read w y l ≤ b)
      cut (splitTree w x).1 ∧ cut (splitTree w x).2 := by
    have hi : i < 2 ^ w := by omega
    have hj : j < 2 ^ w := by omega
    have hk : k < 2 ^ w := by omega
    have hw : 2 ^ (w + 1) = 2 ^ w * 2 := pow_succ ..
    have H := split_cuts
      (hx i j k l h₁ h₂ h₃ (by omega) b)
      (hx i j k (2 ^ w + l) h₁ h₂ (by omega) (by omega) b)
      (hx l (2 ^ w + i) (2 ^ w + j) (2 ^ w + k) (by omega) (by omega) (by omega) (by omega) b)
      (hx (2 ^ w + i) (2 ^ w + j) (2 ^ w + k) (2 ^ w + l) (by omega) (by omega) (by omega) (by omega) b)
      (hx i j (2 ^ w + k) (2 ^ w + l) h₁ (by omega) (by omega) (by omega) b)
      (hx k l (2 ^ w + i) (2 ^ w + j) h₃ (by omega) (by omega) (by omega) b)
    simpa only [read_split, min_le_iff, max_le_iff, read_left w x hi, read_left w x hj,
      read_left w x hk, read_left w x h₄, read_right] using H
  exact ⟨fun i j k l h₁ h₂ h₃ h₄ b => (both i j k l h₁ h₂ h₃ h₄ b).1,
    fun i j k l h₁ h₂ h₃ h₄ b => (both i j k l h₁ h₂ h₃ h₄ b).2⟩

private theorem split_le (w : ℕ) (x : Val (tree (w + 1) a)) (hx : Bitonic (w + 1) x)
    (u : Val a) (hu : u ∈ flatten w (splitTree w x).1)
    (v : Val a) (hv : v ∈ flatten w (splitTree w x).2) : u ≤ v := by
  obtain ⟨i, hi, rfl⟩ := (mem_flatten ..).1 hu
  obtain ⟨j, hj, rfl⟩ := (mem_flatten ..).1 hv
  rw [(read_split ..).1, (read_split ..).2, min_le_iff]
  have hw : 2 ^ (w + 1) = 2 ^ w * 2 := pow_succ ..
  rcases lt_trichotomy i j with hij | rfl | hji
  · have h := hx i j (2 ^ w + i) (2 ^ w + j) hij (by omega) (by omega) (by omega)
      (max (read w x.1 j) (read w x.2 j))
    rw [read_left w x hi, read_left w x hj, read_right, read_right] at h
    exact h.2 (le_max_left ..) (le_max_right ..)
  · exact Or.inl (le_max_left ..)
  · have h := hx j i (2 ^ w + j) (2 ^ w + i) hji (by omega) (by omega) (by omega)
      (max (read w x.1 j) (read w x.2 j))
    rw [read_left w x hi, read_left w x hj, read_right, read_right] at h
    exact h.1 (le_max_left ..) (le_max_right ..)

private theorem bitonic_of_pairwise (w : ℕ) (x : Val (tree (w + 1) a))
    (hl : (flatten w x.1).Pairwise (· ≤ ·)) (hr : (flatten w x.2).Pairwise (· ≥ ·)) :
    Bitonic (w + 1) x := by
  intro i j k l h₁ h₂ h₃ h₄ b
  rw [pow_succ] at h₄
  have prevOrNext (p q r : ℕ) (hp : p < q) (hq : q < r) (hr' : r < 2 ^ w * 2)
      (hb : read (w + 1) x q ≤ b) : read (w + 1) x p ≤ b ∨ read (w + 1) x r ≤ b := by
    by_cases hq' : q < 2 ^ w
    · left
      rw [read_left w x hq'] at hb
      rw [read_left w x (by omega : p < 2 ^ w)]
      exact (read_pairwise w x.1 hl hp hq').trans hb
    · right
      rw [read, ite_eq_right hq'] at hb
      rw [read, ite_eq_right (by omega : ¬ r < 2 ^ w)]
      exact (read_pairwise w x.2 hr (by omega : q - 2 ^ w < r - 2 ^ w) (by omega)).trans hb
  exact ⟨fun _ hk => prevOrNext j k l h₂ h₃ h₄ hk,
    fun hj _ => prevOrNext i j k h₁ h₂ (by omega) hj⟩

private theorem mergeTree_sorted (w : ℕ) (x : Val (tree w a)) (hx : Bitonic w x) :
    (flatten w (mergeTree w x)).Pairwise (· ≤ ·) := by
  induction w with
  | zero => simp [flatten]
  | succ w ih =>
    rw [mergeTree, flatten, List.pairwise_append]
    obtain ⟨hl, hr⟩ := bitonic_split w x hx
    refine ⟨ih _ hl, ih _ hr, fun u hu v hv => ?_⟩
    exact split_le w x hx u ((mergeTree_perm ..).mem_iff.mp hu)
      v ((mergeTree_perm ..).mem_iff.mp hv)

theorem sortTree_sorted (w : ℕ) (x : Val (tree w a)) :
    (flatten w (sortTree w x)).Pairwise (· ≤ ·) := by
  induction w with
  | zero => simp [flatten]
  | succ w ih =>
    rw [sortTree]
    apply mergeTree_sorted
    apply bitonic_of_pairwise
    · exact ih _
    · rw [flatten_reverseTree, List.pairwise_reverse]
      exact ih _

end Unification.OmegaNetworks

/-! # Initial exact network for element distinctness -/

namespace Unification.OmegaNetworks

/-- Each bit of each record of each list occupies a separate exterior position. -/
theorem wd_lists (w t : ℕ) : wd (lists w t) = t * OmegaLowerInternal.Lists.bits w := by
  induction t with
  | zero => simp [wd]
  | succ t ih =>
    change wd (tree w (word (2 * w))) + wd (lists w t) = _
    rw [wd_tree, wd_word, ih]
    unfold OmegaLowerInternal.Lists.bits
    ring

variable (F : Type) [Field F]

private theorem pin {a : Wire} {f : Val a → Bool} {m : ℕ} (h : DNet F a .bit f m) :
    ∃ v ≤ m + 1, Net F a .unit (fun x _ => if f x = true then 1 else 0) v := by
  obtain ⟨v, hv, h⟩ := h
  refine ⟨v + 1, Nat.add_le_add_right hv 1, ?_⟩
  have ht := Net.table (F := F) .bit .unit (fun b _ => if b = true then 1 else 0) (by decide)
  simpa only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    using h.comp ht

/-- For every positive width, sorting and checking adjacent words realizes
one list within 2000 times its bit count times the squared width. -/
theorem seed_size (w : ℕ) (hw : 1 ≤ w) :
    ∃ m, Realizes F w 1 m ∧ m ≤ 2000 * OmegaLowerInternal.Lists.bits w * w ^ 2 := by
  have sort := sortTree_net (compare_exchange F (2 * w)) w
  have test := adjacent_net (compare_lt F (2 * w)) w
  obtain ⟨v, hv, h⟩ := pin F (sort.comp test)
  refine ⟨v + OmegaLowerInternal.Lists.bits w, ⟨v, ?_, by simp⟩, ?_⟩
  · have ok (x : Val (tree w (word (2 * w)))) :
        adjacent w (sortTree w x) = true ↔ (flatten w x).Nodup :=
      (adjacent_iff _ _ (sortTree_sorted w x)).trans (sortTree_perm w x).nodup_iff
    simpa only [distinctPower, mul_one, ok] using h.pre (.unit _)
  · refine (Nat.add_le_add_right hv _).trans ?_
    rw [wd_word]
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : w ≠ 0)
    unfold OmegaLowerInternal.Lists.bits
    rw [Nat.succ_eq_add_one, pow_succ 2 j]
    have hp : 0 < 2 ^ j := by positivity
    ring_nf
    omega

/-- The single-list estimate holds over every field. -/
theorem seed : OmegaLowerInternal.Lists.Seed (Realizes F) := by
  refine ⟨2000, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 1] with w hw
  obtain ⟨m, h, hm⟩ := seed_size F w hw
  exact ⟨m, h, by exact_mod_cast hm⟩

end Unification.OmegaNetworks
