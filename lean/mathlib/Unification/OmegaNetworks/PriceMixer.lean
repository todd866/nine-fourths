-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local tensor and price definitions.
import Unification.OmegaNetworks.PriceResetRoutes
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open Unification.OmegaNetworks.Compression.Rounds

section
/-!
# Binary autocorrelations

The unnormalized binary transform doubles at each level under iteration.
It diagonalizes convolution on binary addresses. The identities only
use commutative ring operations, including in characteristic two.
-/

namespace Unification.OmegaNetworks.Compression.Mixer
open Packing Finset

variable {K : Type} [CommRing K] {h : ℕ}

def slice (i : ZMod 2) (f : Cell (h + 1) → K) (x : Cell h) := f (Fin.cons i x)

omit [CommRing K] in
theorem slice_ext {f g : Cell (h + 1) → K} (h₀ : slice 0 f = slice 0 g)
    (h₁ : slice 1 f = slice 1 g) : f = g := by
  funext x
  rw [← Fin.cons_self_tail x]
  have bit : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases bit (x 0) with h | h
  · rw [h]; exact congrFun h₀ _
  · rw [h]; exact congrFun h₁ _

@[simp] theorem slice_add (i) (f g : Cell (h + 1) → K) :
    slice i (f + g) = slice i f + slice i g := rfl

@[simp] theorem slice_sub (i) (f g : Cell (h + 1) → K) :
    slice i (f - g) = slice i f - slice i g := rfl

@[simp] theorem slice_mul (i) (f g : Cell (h + 1) → K) :
    slice i (f * g) = slice i f * slice i g := rfl

omit [CommRing K] in
@[simp] theorem slice_const (i) (z : K) :
    slice (h := h) i (fun _ => z) = fun _ => z := rfl

def binaryTransform : {h : ℕ} → (Cell h → K) → Cell h → K
  | 0, f, x => f x
  | _ + 1, f, x =>
    let a := binaryTransform (slice 0 f) (Fin.tail x)
    let b := binaryTransform (slice 1 f) (Fin.tail x)
    if x 0 = 0 then a + b else a - b

@[simp] theorem slice₀ (f : Cell (h + 1) → K) :
    slice 0 (binaryTransform f) = binaryTransform (slice 0 f) + binaryTransform (slice 1 f) := by
  funext x
  simp [slice, binaryTransform]

@[simp] theorem slice₁ (f : Cell (h + 1) → K) :
    slice 1 (binaryTransform f) = binaryTransform (slice 0 f) - binaryTransform (slice 1 f) := by
  funext x
  simp [slice, binaryTransform]

@[simp] theorem binaryTransform_add (f g : Cell h → K) : binaryTransform (f + g) = binaryTransform f + binaryTransform g := by
  induction h with
  | zero => rfl
  | succ h ih =>
    apply slice_ext <;> simp only [slice₀, slice₁, slice_add, ih] <;>
      funext x <;> simp only [Pi.add_apply, Pi.sub_apply] <;> ring

@[simp] theorem binaryTransform_sub (f g : Cell h → K) : binaryTransform (f - g) = binaryTransform f - binaryTransform g := by
  induction h with
  | zero => rfl
  | succ h ih =>
    apply slice_ext <;> simp only [slice₀, slice₁, slice_sub, ih] <;>
      funext x <;> simp only [Pi.add_apply, Pi.sub_apply] <;> ring

theorem twice (f : Cell h → K) : binaryTransform (binaryTransform f) = (fun _ => (2 : K) ^ h) * f := by
  induction h with
  | zero => funext x; simp [binaryTransform]
  | succ h ih =>
    apply slice_ext <;>
      simp only [slice₀, slice₁, slice_mul, slice_const, binaryTransform_add, binaryTransform_sub, ih] <;>
      funext x <;> simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, pow_succ] <;> ring

def conv (f g : Cell h → K) (z : Cell h) := ∑ x, f x * g (x + z)

private theorem cons_add (i j : ZMod 2) (x y : Cell h) :
    (Fin.cons i x : Cell (h + 1)) + Fin.cons j y = Fin.cons (i + j) (x + y) := by
  funext r
  induction r using Fin.cases <;> simp

theorem split_conv (f g : Cell (h + 1) → K) (i : ZMod 2) :
    slice i (conv f g) = conv (slice 0 f) (slice i g) + conv (slice 1 f) (slice (1 + i) g) := by
  funext z
  let e : ZMod 2 × Cell h ≃ Cell (h + 1) := Fin.consEquiv (fun _ => ZMod 2)
  change (∑ x : Cell (h + 1), f x * g (x + Fin.cons i z)) = _
  rw [← e.sum_comp, Fintype.sum_prod_type]
  change (∑ j : ZMod 2, ∑ x : Cell h, f (Fin.cons j x) * g (Fin.cons j x + Fin.cons i z)) = _
  rw [show (univ : Finset (ZMod 2)) = {0, 1} by decide, sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
  simp only [cons_add, zero_add, Pi.add_apply, conv, slice]

theorem binaryTransform_conv (f g : Cell h → K) : binaryTransform (conv f g) = binaryTransform f * binaryTransform g := by
  induction h with
  | zero =>
    funext x
    unfold binaryTransform conv
    rw [Fintype.sum_eq_single x (fun y hy => (hy (Subsingleton.elim _ _)).elim)]
    rw [show x + x = x from Subsingleton.elim _ _]
    rfl
  | succ h ih =>
    apply slice_ext <;> simp only [slice₀, slice₁, slice_mul, split_conv, add_zero,
      show (1 : ZMod 2) + 1 = 0 by decide, binaryTransform_add, ih] <;>
      funext x <;> simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply] <;> ring

/-- Two butterfly transforms and entrywise squaring compute the
autocorrelation times the number of blocks. -/
theorem autocorrelation (f : Cell h → K) :
    binaryTransform (binaryTransform f * binaryTransform f) = (fun _ => (2 : K) ^ h) * conv f f := by
  rw [← binaryTransform_conv, twice]

end Unification.OmegaNetworks.Compression.Mixer
end

/-!
# Aggregating the reset score by depth and binary difference

Only the uncentered second moments depend on the mixer. Consequently
one array, indexed by depth and by block difference, suffices to
compare all linear mixers. The arrays of the individual positions
and contacts are formed from their autocorrelations.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Mixer
open Packing Finset
open scoped Classical

abbrev Perm (h : ℕ) := Cell h ≃ₗ[ZMod 2] Cell h
abbrev Coeff (h : ℕ) := Fin (h + 1) → Cell h → ℝ

variable {h : ℕ} (p : Perm h)

def eval : Coeff h →ₗ[ℝ] ℝ where
  toFun f := ∑ i : Fin (h + 1), ∑ z, if ancestor i.is_le (p z) = 0 then f i z else 0
  map_add' f g := by
    simp only [Pi.add_apply, ← sum_add_distrib, ite_add_ite, add_zero]
  map_smul' c f := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_sum, mul_ite, mul_zero, RingHom.id_apply]

def atDepth (l : Cell h → ℝ) (i : ℕ) : Coeff h :=
  fun j z => if j.val = i then conv l l z else 0

private theorem moment (l : Cell h → ℝ) {i : ℕ} (hi : i ≤ h) :
    (∑ z, (load l p.toEquiv i z) ^ 2) =
      ∑ z, if ancestor hi (p z) = 0 then conv l l z else 0 := by
  rw [square_load _ _ _ hi]
  have he (z : Cell h) : (if ancestor hi (p z) = 0 then conv l l z else 0) =
      ∑ x, if ancestor hi (p z) = 0 then l x * l (x + z) else 0 := by
    split_ifs <;> simp [conv]
  simp_rw [he]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [← Equiv.sum_comp (Equiv.addLeft x)]
  apply sum_congr rfl
  intro z _
  change (if ancestor hi (p x) = ancestor hi (p (x + z)) then l x * l (x + z) else 0) = _
  rw [map_add, show ancestor hi (p x + p z) = ancestor hi (p x) + ancestor hi (p z) from rfl]
  simp

theorem eval_atDepth (l : Cell h → ℝ) (i : ℕ) :
    eval p (atDepth l i) = ∑ z, (load l p.toEquiv i z) ^ 2 := by
  change (∑ j : Fin (h + 1), ∑ z, if ancestor j.is_le (p z) = 0 then atDepth l i j z else 0) = _
  by_cases hi : i ≤ h
  · rw [Fintype.sum_eq_single (⟨i, by omega⟩ : Fin (h + 1))]
    · simpa only [atDepth, ite_true] using (moment p l hi).symm
    · intro j hj
      have : j.val ≠ i := fun he => hj (Fin.ext he)
      simp [atDepth, this]
  · have hn (j : Fin (h + 1)) : j.val ≠ i := by have := j.isLt; omega
    simp [atDepth, hn, load, hi]

private theorem estimate_diff (q : Perm h) (l : Cell h → ℝ) (k b j : ℕ) :
    estimate l p.toEquiv k b j - estimate l q.toEquiv k b j =
      2 * (eval p - eval q) (atDepth l (b + j)) := by
  rw [LinearMap.sub_apply, eval_atDepth, eval_atDepth]
  unfold estimate
  split_ifs with hi hk
  · rw [variance_eq _ _ _ hi, variance_eq _ _ _ hi]
    ring
  · rw [sum_cross _ _ _ hi, sum_cross _ _ _ hi]
    ring
  · simp [load, hi]

variable {V A : Type} [Fintype V] [Fintype A]
  (base : V → ℕ) (depth : A → ℕ) (l : V → Cell h → ℝ) (y : A → Cell h → ℝ) (g : ℝ)

def coefficients : Coeff h :=
  3 • (∑ v, ∑ j ∈ range (h + 1), (2 * resetWeight j) • atDepth (l v) (base v + j)) +
    4 • ∑ c, g ^ 2 • atDepth (y c) (depth c)

/-- The sign of the cost difference is exactly the sign of the difference
of the two tests on the aggregated array. -/
theorem score_diff (q : Perm h) (hd : ∀ c, depth c ≤ h) (k : ℕ) :
    score base depth l y g p.toEquiv k - score base depth l y g q.toEquiv k =
      (eval p - eval q) (coefficients base depth l y g) := by
  let f := eval p - eval q
  have h₁ (v : V) : f (∑ j ∈ range (h + 1), (2 * resetWeight j) • atDepth (l v) (base v + j)) =
      (∑ j ∈ range (h + 1), resetWeight j * estimate (l v) p.toEquiv k (base v) j) -
      (∑ j ∈ range (h + 1), resetWeight j * estimate (l v) q.toEquiv k (base v) j) := by
    rw [map_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul, ← mul_sub, estimate_diff]
    unfold f
    ring
  have h₂ c : f (g ^ 2 • atDepth (y c) (depth c)) =
      g ^ 2 * variance (y c) p.toEquiv (depth c) - g ^ 2 * variance (y c) q.toEquiv (depth c) := by
    unfold f
    rw [map_smul, smul_eq_mul, LinearMap.sub_apply, eval_atDepth, eval_atDepth,
      variance_eq _ _ _ (hd c), variance_eq _ _ _ (hd c)]
    ring
  change _ = f _
  rw [coefficients, map_add, map_nsmul, map_nsmul, map_sum, map_sum]
  simp only [h₁, h₂, sum_sub_distrib, score, nsmul_eq_mul, Nat.cast_ofNat]
  ring

end Unification.OmegaNetworks.Compression.Mixer
end

/-!
# Butterfly circuits with a fixed dictionary

All arithmetic uses encoded words. One table computes the two butterfly
outputs together. A second table squares a word. The tensor entries of
both tables are zero or one in the network's ground field.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Mixer

open Packing
open scoped Classical

variable {a : Wire}

def read : (h : ℕ) → Val (tree h a) → Cell h → Val a
  | 0, x, _ => x
  | h + 1, x, j => if j 0 = 0 then read h x.1 (Fin.tail j) else read h x.2 (Fin.tail j)

private def rows (s : Val a → Val a) : (h : ℕ) → Val (tree h a) → Val (tree h a)
  | 0, x => s x
  | h + 1, x => (rows s h x.1, rows s h x.2)

private def both (g : Val (.pair a a) → Val (.pair a a)) :
    (h : ℕ) → Val (tree (h + 1) a) → Val (tree (h + 1) a)
  | 0, x => g x
  | h + 1, x =>
    let u := both g h (x.1.1, x.2.1)
    let v := both g h (x.1.2, x.2.2)
    ((u.1, v.1), (u.2, v.2))

private theorem read_rows (s : Val a → Val a) (h : ℕ) (x : Val (tree h a)) (j : Cell h) :
    read h (rows s h x) j = s (read h x j) := by
  induction h with
  | zero => rfl
  | succ h ih => simp only [read, rows]; split_ifs <;> exact ih _ _

private theorem read_both (g : Val (.pair a a) → Val (.pair a a)) (h : ℕ)
    (x : Val (tree (h + 1) a)) (j : Cell h) :
    (read h (both g h x).1 j, read h (both g h x).2 j) = g (read h x.1 j, read h x.2 j) := by
  induction h with
  | zero => rfl
  | succ h ih => simp only [read, both]; split_ifs <;> exact ih _ _

variable {K F : Type} [CommRing K] [Field F] (e : Val a ≃ K)

def step (p : Val (.pair a a)) : Val (.pair a a) :=
  (e.symm (e p.1 + e p.2), e.symm (e p.1 - e p.2))

def square (x : Val a) : Val a := e.symm (e x * e x)

def butterfly : (h : ℕ) → Val (tree h a) → Val (tree h a)
  | 0, x => x
  | h + 1, x => both (step e) h (butterfly h x.1, butterfly h x.2)

def correlation (h : ℕ) (x : Val (tree h a)) :=
  butterfly e h (rows (square e) h (butterfly e h x))

def view (h : ℕ) (x : Val (tree h a)) (j : Cell h) := e (read h x j)

theorem view_butterfly (h : ℕ) (x : Val (tree h a)) :
    view e h (butterfly e h x) = binaryTransform (view e h x) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    have h₀ : slice 0 (view e (h + 1) x) = view e h x.1 := by funext j; simp [view, read, slice]
    have h₁ : slice 1 (view e (h + 1) x) = view e h x.2 := by funext j; simp [view, read, slice]
    funext j
    rw [binaryTransform, h₀, h₁, ← ih, ← ih]
    have hp := read_both (step e) h (butterfly e h x.1, butterfly e h x.2) (Fin.tail j)
    obtain ⟨hl, hr⟩ := Prod.mk.inj hp
    simp only [view, read, butterfly]
    split_ifs <;> simp only [hl, hr, Equiv.apply_symm_apply]

theorem view_correlation (h : ℕ) (x : Val (tree h a)) :
    view e h (correlation e h x) = (fun _ => (2 : K) ^ h) * conv (view e h x) (view e h x) := by
  have sq y : view e h (rows (square e) h y) = view e h y * view e h y := by
    funext j
    simp [view, read_rows, square]
  rw [correlation, view_butterfly, sq, view_butterfly, autocorrelation]

variable {u m : ℕ} {L : Set (Table F)}

private theorem net_rows {s : Val a → Val a} (hs : DWide F u L a a s m) (h : ℕ) :
    DWide F u L (tree h a) (tree h a) (rows s h) (2 ^ h * m) := by
  induction h with
  | zero => simpa [rows] using hs
  | succ h ih => rw [pow_succ', mul_assoc, two_mul]; exact ih.par ih

private theorem net_both {s : Val (.pair a a) → Val (.pair a a)}
    (hs : DWide F u L (.pair a a) (.pair a a) s m) (h : ℕ) :
    DWide F u L (tree (h + 1) a) (tree (h + 1) a) (both s h) (2 ^ h * m) := by
  induction h with
  | zero => simpa [both] using hs
  | succ h ih =>
    rw [pow_succ', mul_assoc, two_mul]
    exact ((ih.par ih).pre (.middle _ _ _ _)).post (.middle _ _ _ _)

private theorem net_butterfly (hu : 3 ≤ u) (hm : 4 * wd a ≤ m)
    (hs : DWide F u L (.pair a a) (.pair a a) (step e) m) (h : ℕ) :
    DWide F u L (tree h a) (tree h a) (butterfly e h) (2 ^ h * (h + 1) * m) := by
  induction h with
  | zero =>
    exact (DWide.of_dnet hu (DNet.id F a)).mono (by simpa using hm)
  | succ h ih =>
    refine ((ih.par ih).comp (net_both hs h)).mono ?_
    rw [pow_succ]
    nlinarith only [Nat.zero_le (2 ^ h * m)]

private def operation (F : Type) [Field F] (b : Wire) (s : Val b → Val b) : Table F :=
  ⟨b, b, fun x y => if s x = y then 1 else 0⟩

def dictionary (F : Type) [Field F] : Finset (Table F) :=
  {operation F (.pair a a) (step e), operation F a (square e)}

theorem dictionary_size : (dictionary e F).card ≤ 2 := Finset.card_le_two

theorem dictionary_arity {t : Table F} (ht : t ∈ dictionary e F) :
    wd t.1 + wd t.2.1 ≤ 4 * wd a := by
  simp only [dictionary, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl <;> simp only [operation, wd] <;> omega

/-- Quasilinear station and port count, independent of the arithmetic
of the encoded ring. -/
theorem correlation_net (h : ℕ) (hu : 3 ≤ u) (hw : 4 * wd a ≤ u) :
    DWide F u (dictionary e F) (tree h a) (tree h a) (correlation e h)
      (2 ^ h * (2 * h + 3) * (1 + 4 * wd a)) := by
  let m := 1 + 4 * wd a
  have table (b : Wire) (s : Val b → Val b) (hb : wd b + wd b ≤ 4 * wd a)
      (ht : operation F b s ∈ dictionary e F) : DWide F u (dictionary e F) b b s m :=
    ⟨_, Nat.add_le_add_left hb _, .table _ _ _ (hb.trans hw) (.inr ht)⟩
  have t := net_butterfly e hu (by unfold m; omega)
    (table (.pair a a) (step e) (by simp only [wd]; omega) (by simp [dictionary])) h
  have b := net_rows (table a (square e) (by omega) (by simp [dictionary])) h
  exact ((t.comp b).comp t).mono (by unfold m; exact le_of_eq (by ring))

end Unification.OmegaNetworks.Compression.Mixer
end

/-!
# Exact integer autocorrelations in bounded binary words

For `2^h` inputs bounded by `2^d` choose `2(h+d)+1` bits per
word. Compute modulo that word size throughout the two transforms.
The final scaled integer is below the modulus. It can therefore be
recovered even though some intermediate operations may wrap.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Mixer

open Packing Finset

def wordCode (n : ℕ) : Val (word n) ≃ ZMod (2 ^ n) :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_congr (bits (word n)), Fintype.card_fun, card_slots, wd_word,
      Fintype.card_bool, ZMod.card])

def write {a : Wire} : (h : ℕ) → (Cell h → Val a) → Val (tree h a)
  | 0, f => f 0
  | h + 1, f => (write h (slice 0 f), write h (slice 1 f))

theorem read_write {a : Wire} (h : ℕ) (f : Cell h → Val a) : read h (write h f) = f := by
  induction h with
  | zero => funext x; exact congrArg f (Subsingleton.elim _ _)
  | succ h ih =>
    apply slice_ext <;> funext x <;> simp [slice, read, write, ih]

def encode (h n : ℕ) (u : Cell h → ℕ) :=
  write h (fun x => (wordCode n).symm (u x : ZMod (2 ^ n)))

theorem exact_correlation (h d : ℕ) (u : Cell h → ℕ) (hu : ∀ x, u x ≤ 2 ^ d) (z : Cell h) :
    let n := 2 * (h + d) + 1
    let e := wordCode n
    (view e h (correlation e h (encode h n u)) z).val = 2 ^ h * ∑ x, u x * u (x + z) := by
  intro n e
  have he : view e h (encode h n u) = fun x => (u x : ZMod (2 ^ n)) := by
    funext x
    simp only [encode, view, read_write, e, Equiv.apply_symm_apply]
  have hlim : 2 ^ h * (∑ x, u x * u (x + z)) < 2 ^ n := calc
    _ ≤ 2 ^ h * ∑ _x : Cell h, 2 ^ d * 2 ^ d :=
      Nat.mul_le_mul_left _ (sum_le_sum fun x _ => Nat.mul_le_mul (hu x) (hu (x + z)))
    _ = 2 ^ (2 * (h + d)) := by
      rw [sum_const, card_univ, card_cell, Nat.nsmul_eq_mul, two_mul]
      simp only [pow_add]
      ring
    _ < _ := Nat.pow_lt_pow_right (by decide) (by unfold n; omega)
  rw [view_correlation, he]
  change ((2 : ZMod (2 ^ n)) ^ h * ∑ x, (u x : ZMod (2 ^ n)) * u (x + z)).val = _
  simpa only [Nat.cast_mul, Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat] using ZMod.val_natCast_of_lt hlim

end Unification.OmegaNetworks.Compression.Mixer
end

/-!
# Applying a single linear mixer in every host row

Decode the permutation once and broadcast it. Each row then uses
a sorting network to gather its own short records. The output separates
the group index from the within-group address.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Mixing
open Coloring Packing
open scoped Classical

variable (h a : ℕ) (ha : a ≤ h)

def merge (b : B a) (z : B (h - a)) : Cell h :=
  (splitCell a ha).symm ((cellIndex _).symm b, (cellIndex _).symm z)

def original (i : B h) (b : B a) (z : B (h - a)) :=
  (menu h i).symm (merge h a ha b z)

variable (A : Format) (m : ℕ)

abbrev Data := Format.vec m (.vec h A)
abbrev Groups := Format.vec m (.vec a (.vec (h - a) A))

def regroup (x : (Format.pair (.addr h) (Data h A m)).obj) : (Groups h a A m).obj :=
  fun j b z => x.2 j (cellIndex h (original h a ha x.1 b z))

private def perm (i : B h) (z : B h) :=
  cellIndex h ((menu h i).symm ((cellIndex h).symm z))

private def permCost := h + Install.localCost h * (2 ^ h * h)

variable {F : Type} [Field F]

private theorem perm_net : Circuit F (.addr h) (Coloring.Perm h) (perm h) (permCost h) := by
  let A := Format.addr h
  let D := Coloring.Perm h
  have he : Install.Depends (D.code ∘ perm h ∘ A.code.symm) h :=
    fun i => ⟨Finset.univ, by simp [A], fun x y e => by
      rw [funext (fun j => e j (Finset.mem_univ _))]⟩
  have hc : Circuit F A D (perm h) (A.width + Install.localCost h * D.width) := he.bnet F
  simpa only [A, D, Coloring.Perm, permCost, Format.width_addr, Format.width_vec] using hc

private abbrev LocalRow := Format.pair (.vec h A) (Coloring.Perm h)

def applyCost :=
  let w := (Data h A m).width
  permCost h + w + (Coloring.Perm h).width + w + 2 * (Format.vec m (LocalRow h A)).width +
    2 ^ m * (2 ^ h * (100 + (h + A.width)) ^ 8) + 3 * w

theorem apply_mixer :
    Circuit F (.pair (.addr h) (Data h A m)) (Groups h a A m)
      (regroup h a ha A m) (applyCost h A m) := by
  let C := Format.pair (Coloring.Perm h) (Data h A m)
  let D := Format.vec m (LocalRow h A)
  have broadcast : Circuit F C D (fun x j => (x.2 j, x.1)) (C.width + 2 * D.width) :=
    Circuit.project (fun p => p.2.elim (fun q => .inr (p.1, q)) .inl)
      (by rintro x ⟨i, q|q⟩ <;> rfl)
  have copy : Circuit F (Data h A m) (Groups h a A m)
      (fun x j b z => x j (cellIndex h (merge h a ha b z)))
      ((Data h A m).width + 2 * (Groups h a A m).width) :=
    Circuit.project (fun p => (p.1, cellIndex h (merge h a ha p.2.1 p.2.2.1), p.2.2.2))
      (fun _ _ => rfl)
  obtain ⟨s, hs, hb⟩ := Cheap.lookup F h (h + A.width) A (by omega) (by omega)
  have row := Circuit.map (A := LocalRow h A) (D := .vec h A) _ (fun _ : B m => hs)
  have start := (perm_net (F := F) h).par (Circuit.id F (Data h A m))
  have all := ((start.comp broadcast).comp row).comp copy
  have he : (Groups h a A m).width = (Data h A m).width := by
    simp only [Groups, Data, Format.width_vec]
    rw [← mul_assoc (2 ^ a), ← pow_add, Nat.add_sub_of_le ha]
  have limit : 2 ^ m * s ≤ 2 ^ m * (2 ^ h * (100 + (h + A.width)) ^ 8) := Nat.mul_le_mul_left _ (by omega)
  rw [show C.width = (Coloring.Perm h).width + (Data h A m).width from Format.width_pair _ _,
    he] at all
  convert all.mono (n := applyCost h A m) (by dsimp only [applyCost, D]; omega) using 1
  funext x j b z
  simp only [regroup, original, Function.comp_apply, perm, Prod.map_fst, Prod.map_snd, id_eq,
    Equiv.symm_apply_apply]

end Unification.OmegaNetworks.Compression.Assembly.Mixing
end

/-! # Reading a butterfly in an indexed record format -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Mixing
open Coloring Packing Mixer

variable {a : Wire}

private def slot : (h : ℕ) → Cell h → slots a → slots (tree h a)
  | 0, _, i => i
  | h + 1, z, i =>
    if z 0 = 0 then .inl (slot h (Fin.tail z) i) else .inr (slot h (Fin.tail z) i)

private theorem read_bit (h : ℕ) (z : Cell h) (x : Val (tree h a)) (i : slots a) :
    bits a (Mixer.read h x z) i = bits (tree h a) x (slot h z i) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    simp only [Mixer.read, slot]
    split_ifs
    · exact ih _ x.1
    · exact ih _ x.2

private def coords (a : Wire) (h : ℕ) : Cell h × slots a ≃ slots (tree h a) :=
  Equiv.ofBijective (Function.uncurry (slot h)) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_, by simp [Fintype.card_prod, wd_tree]⟩
    intro p q eq
    let r z := (bits a).symm (fun j => decide (p = (z, j)))
    have test := congrArg (bits (tree h a) (write h r)) eq
    change bits (tree h a) _ (slot h p.1 p.2) = bits (tree h a) _ (slot h q.1 q.2) at test
    simpa only [← read_bit, read_write, r, Equiv.apply_symm_apply, Prod.mk.eta, decide_true,
      eq_comm (a := true), decide_eq_true_eq] using test)

private def layout (a : Wire) (h : ℕ) : (Format.vec h (.wire a)).pins ≃ slots (tree h a) :=
  ((cellIndex h).symm.prodCongr (.refl _)).trans (coords a h)

private theorem layout_read (h : ℕ) (x : Val (tree h a)) :
    Assembly.view _ (layout a h) x = Mixer.read h x ∘ (cellIndex h).symm := by
  apply (Format.vec h (.wire a)).code.injective
  rw [view_apply, Equiv.apply_symm_apply]
  funext ⟨i, j⟩
  exact (read_bit _ _ _ _).symm

def packed (h : ℕ) (f : Val (tree h a) → Val (tree h a)) (x : B h → Val a) :=
  Mixer.read h (f (write h (x ∘ cellIndex h))) ∘ (cellIndex h).symm

theorem packed_map {F : Type} [Field F] {u m h : ℕ} {L : Set (Table F)}
    {f : Val (tree h a) → Val (tree h a)}
    (hf : DWide F u L (tree h a) (tree h a) f m) :
    Map F u L (.vec h (.wire a)) (.vec h (.wire a)) (packed h f) m := by
  apply Map.of_layout (layout a h) (layout a h) hf
  intro x
  have he : write h (Assembly.view _ (layout a h) x ∘ cellIndex h) = x := by
    apply (Assembly.view _ (layout a h)).injective
    rw [layout_read, read_write]
    funext j
    simp only [Function.comp_apply, Equiv.apply_symm_apply]
  exact (layout_read h _).trans (by unfold packed; rw [he])

end Unification.OmegaNetworks.Compression.Assembly.Mixing
end

/-! # Autocorrelations of binary load words -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Mixing
open Coloring Packing Mixer Finset
open scoped Classical

def graph (F : Type) [Field F] (A B : Format) (f : A.obj → B.obj) : Table F :=
  lookup F A B (fun x y => if f x = y then 1 else 0)

variable {F : Type} [Field F] {u : ℕ} {L : Set (Table F)}

theorem gate {A B : Format} {f : A.obj → B.obj} (hu : A.width + B.width ≤ u)
    (h : graph F A B f ∈ L) : Map F u L A B f (1 + A.width + B.width) :=
  Kernel.lookup hu h

def precision (h d : ℕ) := 2 * (h + d) + 1

def start (d n : ℕ) (q : B d) : Val (word n) := (wordCode n).symm (q.val : ZMod (2 ^ n))

def finish (h n : ℕ) (x : Val (word n)) : B n :=
  ⟨(wordCode n x).val / 2 ^ h, (Nat.div_le_self _ _).trans_lt (ZMod.val_lt _)⟩

def correlate (h d : ℕ) (x : B h → B d) : B h → B (precision h d) :=
  let n := precision h d
  finish h n ∘ packed h (correlation (wordCode n) h) (start d n ∘ x)

theorem correlate_eq (h d : ℕ) (x : B h → B d) (z : Cell h) :
    (correlate h d x (cellIndex h z)).val =
      ∑ i, (x (cellIndex h i)).val * (x (cellIndex h (i + z))).val := by
  let f := fun i => (x (cellIndex h i)).val
  have hb := exact_correlation h d f (fun i => (x _).isLt.le) z
  unfold correlate finish packed
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  change (Mixer.view (wordCode (2 * (h + d) + 1)) h (correlation (wordCode (2 * (h + d) + 1)) h (encode h (2 * (h + d) + 1) f)) z).val / 2 ^ h = _
  rw [hb]
  exact Nat.mul_div_cancel_left _ (by positivity)

def corrKeys (F : Type) [Field F] (h d : ℕ) : Finset (Table F) :=
  let n := precision h d
  insert (graph F (.addr d) (.wire (word n)) (start d n)) <|
    insert (graph F (.wire (word n)) (.addr n) (finish h n)) (dictionary (wordCode n) F)

theorem size_keys (h d : ℕ) : (corrKeys F h d).card ≤ 4 :=
  (card_insert_le _ _).trans (Nat.add_le_add_right
    ((card_insert_le _ _).trans (Nat.add_le_add_right (dictionary_size _) 1)) 1)

def corrCost (h d : ℕ) :=
  let n := precision h d
  2 ^ h * ((1 + d + n) + (2 * h + 3) * (1 + 4 * n) + (1 + n + n))

theorem corr_map (h d : ℕ) (hu : 4 * precision h d ≤ u) (hl : (corrKeys F h d : Set _) ⊆ L) :
    Map F u L (.vec h (.addr d)) (.vec h (.addr (precision h d))) (correlate h d) (corrCost h d) := by
  let n := precision h d
  change 4 * n ≤ u at hu
  have hn : 1 ≤ n ∧ d ≤ n := by unfold n precision; omega
  have hw : (Format.wire (word n)).width = n := by simp [Format.width]
  have lead : Map F u L (.addr d) (.wire (word n)) (start d n) (1 + d + n) := by
    apply Kernel.mono (gate (by rw [Format.width_addr, hw]; omega)
      (hl (by simp [corrKeys, n])))
    rw [Format.width_addr, hw]
  have last : Map F u L (.wire (word n)) (.addr n) (finish h n) (1 + n + n) := by
    apply Kernel.mono (gate (by rw [Format.width_addr]; omega)
      (hl (by simp [corrKeys, n])))
    rw [Format.width_addr]
  have net := correlation_net (wordCode n) h (F := F) (u := u) (by omega) (by rwa [wd_word])
  have hh : (dictionary (wordCode n) F : Set _) ⊆ L :=
    fun k hk => hl (mem_insert_of_mem (mem_insert_of_mem hk))
  have mid := Kernel.widen (packed_map net) le_rfl hh
  rw [wd_word] at mid
  have before := Map.vec (t := h) _ (fun _ => lead)
  have after := Map.vec (t := h) _ (fun _ => last)
  exact ((before.comp mid).comp after).mono (by unfold corrCost; exact le_of_eq (by ring))

end Unification.OmegaNetworks.Compression.Assembly.Mixing
end

/-! # Weighted autocorrelation tables for one processor -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Mixing
open Coloring Finset
open scoped Classical

abbrev Num (h d : ℕ) := Format.vec h (.addr d)
abbrev Input (h k d : ℕ) := Format.pair (Num h d) (Num k d)
abbrev Both (n d : ℕ) := Format.pair (.addr n) (.addr d)
abbrev wordLength (h d : ℕ) := precision h d + d

def times (n d : ℕ) (v : (Both n d).obj) : B (n + d) :=
  ⟨v.1.val * v.2.val, by rw [pow_add]; exact Nat.mul_lt_mul_of_lt_of_lt v.1.isLt v.2.isLt⟩

def pairs (h k n d : ℕ) (v : ((Num h n).pair (Num k d)).obj)
    (i : B (k + h)) : (Both n d).obj :=
  (v.1 (Match.rowIndex k h i).2, v.2 (Match.rowIndex k h i).1)

def products (h k d : ℕ) (x : (Input h k d).obj) (i : B (k + h)) :=
  times (precision h d) d (pairs h k _ _ (correlate h d x.1, x.2) i)

variable {F : Type} [Field F] {L : Set (Table F)} {u : ℕ}

def keys (F : Type) [Field F] (h d : ℕ) :=
  insert (graph F (Both (precision h d) d) (.addr (wordLength h d)) (times _ _)) (corrKeys F h d)

theorem card_keys (h d : ℕ) : (keys F h d).card ≤ 5 :=
  (card_insert_le _ _).trans (Nat.add_le_add_right (size_keys h d) 1)

theorem arity_keys {h d : ℕ} {t : Table F} (ht : t ∈ keys F h d) :
    wd t.1 + wd t.2.1 ≤ 4 * precision h d := by
  have hw : (Format.wire (word (precision h d))).width = precision h d := by
    exact (card_slots _).trans (wd_word _)
  simp only [keys, corrKeys, mem_insert] at ht
  rcases ht with rfl | rfl | rfl | hd
  · simp only [graph, lookup, wd_word, Both, Format.width_pair, Format.width_addr, wordLength]
    unfold precision
    omega
  · simp only [graph, lookup, wd_word, Format.width_addr, hw]
    unfold precision
    omega
  · simp only [graph, lookup, wd_word, hw]
    unfold precision
    omega
  · simpa only [wd_word] using Mixer.dictionary_arity _ hd

def pairCost (h k n d : ℕ) := 2 ^ h * n + 2 ^ k * d + 2 * (2 ^ (k + h) * (n + d))

private theorem pairs_net (h k n d : ℕ) :
    Circuit F ((Num h n).pair (Num k d)) (.vec (k + h) (Both n d)) (pairs h k n d)
      (pairCost h k n d) := by
  let A := (Num h n).pair (Num k d)
  let C := Format.vec (k + h) (Both n d)
  have hp : Circuit F A C (pairs h k n d) (A.width + 2 * C.width) :=
    Circuit.project (fun p => Sum.elim
      (fun j => .inl ((Match.rowIndex k h p.1).2, j))
      (fun j => .inr ((Match.rowIndex k h p.1).1, j)) p.2) (by rintro x ⟨i, j|j⟩ <;> rfl)
  simpa only [A, C, pairCost, Num, Both, Format.width_vec, Format.width_pair, Format.width_addr] using hp

def rowCost (h k d : ℕ) := corrCost h d + 4 * (2 ^ k * d) + 4 * pairCost h k (precision h d) d +
  2 ^ (k + h) * (1 + wordLength h d + wordLength h d)

theorem products_map (h k d : ℕ) (hu : 4 * precision h d ≤ u) (hl : (keys F h d : Set _) ⊆ L) :
    Map F u L (Input h k d) (Num (k + h) (wordLength h d)) (products h k d) (rowCost h k d) := by
  have h₃ : 3 ≤ u := by unfold precision at hu; omega
  have ht : Map F u L (Both (precision h d) d) (.addr (wordLength h d)) (times _ _)
      (1 + wordLength h d + wordLength h d) := by
    apply Kernel.mono (gate ?_ (hl (mem_insert_self _ _)))
    · simp [Both]
    · simp only [Both, Format.width_pair, Format.width_addr, wordLength]
      unfold precision at *
      omega
  have hp := Map.circuit (L := L) h₃ (pairs_net (F := F) h k (precision h d) d)
  have hi := Map.circuit (L := L) h₃ (Circuit.id F (Num k d))
  have hc := corr_map h d hu (fun _ hi => hl (mem_insert_of_mem hi))
  have mult := Map.vec (t := k + h) _ (fun _ => ht)
  refine (((hc.par hi).comp hp).comp mult).mono ?_
  simp only [rowCost, Num, Format.width_vec, Format.width_addr, le_refl]

end Unification.OmegaNetworks.Compression.Assembly.Mixing
end

/-!
# Accumulating coefficients before testing mixers

Sum each column over hosts first. The quadratic-size candidate test
on the resulting single table is paid just once. Only the column
sums and the comparisons use long words.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Mixing

open Coloring Finset
open scoped Classical

variable {m k d z : ℕ} (F : Type) [Field F]

abbrev Matrix (m k d : ℕ) := Format.vec m (Num k d)

def collect (x : B m → B k → B d) (i : B k) := total m d (fun j => x j i)

def collectCost (m k d : ℕ) := 2 ^ k * 2 ^ m * (3 * d + (100 + d) ^ 5)

theorem collect_net (m k d : ℕ) :
    Circuit F (Matrix m k d) (Num k (d + m)) collect (collectCost m k d) := by
  let A := Matrix m k d
  let D := Matrix k m d
  have hp : Circuit F A D (fun x i j => x j i) (A.width + 2 * D.width) :=
    Circuit.project (fun t => (t.2.1, t.1, t.2.2)) (fun _ _ => rfl)
  obtain ⟨c, hc, hh⟩ := cheap_total F m d
  have hs := Circuit.map (A := Num m d) (D := .addr (d + m)) (fun _ : B k => total m d)
    (fun _ => hc)
  refine (hp.comp hs).mono ?_
  have ho : c ≤ 2 ^ m * (100 + d) ^ 5 := by omega
  simp only [A, D, Matrix, Num, Format.width_vec, Format.width_addr, collectCost]
  refine (Nat.add_le_add_left (Nat.mul_le_mul_left _ ho) _).trans_eq (by ring)

variable (p : B z → B k → Prop)

def mask (x : B k → B d) (i : B z) (j : B k) : B d := if p i j then x j else 0

def maskCost (k z d : ℕ) := 2 ^ k * d + Install.localCost 1 * (2 ^ z * (2 ^ k * d))

private theorem mask_net (d : ℕ) :
    Circuit F (Num k d) (Matrix z k d) (mask p) (maskCost k z d) := by
  let A := Num k d
  let D := Matrix z k d
  have hm : Install.Depends (D.code ∘ mask p ∘ A.code.symm) 1 := by
    rintro ⟨i, j, t⟩
    refine ⟨{(j, t)}, by simp, fun x y he => ?_⟩
    change (Format.addr d).code (mask p (A.code.symm x) i j) t =
      (Format.addr d).code (mask p (A.code.symm y) i j) t
    unfold mask
    split_ifs
    · change A.code (A.code.symm x) (j, t) = A.code (A.code.symm y) (j, t)
      simpa using he (j, t) (mem_singleton_self _)
    · rfl
  have h : Circuit F A D (mask p) (A.width + Install.localCost 1 * D.width) := hm.bnet F
  simpa only [A, D, Num, Matrix, Format.width_vec, Format.width_addr, maskCost] using h

def minimize (x : B m → B k → B d) := elect ⊥ (mask p (collect x))

def test (x : B m → B k → B d) (i : B z) :=
  ∑ j, if p i j then ∑ v, (x v j).val else 0

theorem minimize_spec (x : B m → B k → B d) (i : B z) :
    test p x (minimize p x) ≤ test p x i := by
  have he q j : (mask p (collect x) q j).val = if p q j then ∑ v, (x v j).val else 0 := by
    unfold mask
    split_ifs <;> rfl
  have hp q : (∑ j, (mask p (collect x) q j).val) = test p x q := sum_congr rfl (fun j _ => he q j)
  rw [← hp, ← hp]
  exact elect_min (mask p (collect x)) i

def testCost (m k d z : ℕ) := collectCost m k d + maskCost k z (d + m) +
  2 ^ z * (2 ^ k * (100 + (d + m)) ^ 5 + (100 + (z + (d + m + k))) ^ 42)

theorem minimize_net (m d : ℕ) :
    Circuit F (Matrix m k d) (.addr z) (minimize p) (testCost m k d z) :=
  ((collect_net F m k d).comp (mask_net F p _)).comp (election F k z (d + m) ⊥)

end Unification.OmegaNetworks.Compression.Assembly.Mixing
end

/-!
# Computing the least-cost mixer

Each row carries a nonnegative integer load at each block and an
integer weight for each depth. Zero weights disable unused depths.
The circuit returns a single common choice, breaking ties by index.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Mixing

open Coloring Finset Packing
open scoped Classical

variable {m h k d : ℕ}

def location (hk : h < 2 ^ k) : Fin (h + 1) × Cell h ↪ B (k + h) :=
  ((Fin.castLEEmb hk).prodMap (cellIndex h).toEmbedding).trans (Match.rowIndex k h).symm.toEmbedding

def keep (hk : h < 2 ^ k) (i : B h) (u : B (k + h)) : Prop :=
  ∃ z, location hk z = u ∧ ancestor z.1.is_le (menu h i z.2) = 0

abbrev Rows (m h k d : ℕ) := Format.vec m (Input h k d)

def choose (hk : h < 2 ^ k) (x : (Rows m h k d).obj) :=
  minimize (keep hk) (fun j => products h k d (x j))

def coefficients (hk : h < 2 ^ k) (x : (Rows m h k d).obj) : Mixer.Coeff h :=
  fun i z => ∑ j, ((products h k d (x j) (location hk (i, z))).val : ℝ)

theorem product_eq (hk : h < 2 ^ k) (x : (Input h k d).obj) (i : Fin (h + 1)) (z : Cell h) :
    (products h k d x (location hk (i, z))).val = (x.2 (Fin.castLE hk i)).val *
      ∑ j, (x.1 (cellIndex h j)).val * (x.1 (cellIndex h (j + z))).val := by
  have hl : Match.rowIndex k h (location hk (i, z)) = (Fin.castLE hk i, cellIndex h z) :=
    (Match.rowIndex k h).apply_symm_apply _
  simp only [products, pairs, hl, times, correlate_eq, mul_comm]

theorem test_eq (hk : h < 2 ^ k) (x : (Rows m h k d).obj) (i : B h) :
    (test (keep hk) (fun j => products h k d (x j)) i : ℝ) =
      Mixer.eval (menu h i) (coefficients hk x) := by
  unfold test
  rw [← sum_subset (subset_univ (univ.map (location hk))), sum_map, Fintype.sum_prod_type]
  · have eq (u : Fin (h + 1)) z :
        keep hk i (location hk (u, z)) ↔ ancestor u.is_le (menu h i z) = 0 := by
      simp [keep]
    push_cast
    simp only [eq]
    rfl
  · intro v _ hv
    apply ite_eq_right
    rintro ⟨z, he, _⟩
    exact hv (mem_map.mpr ⟨z, mem_univ _, he⟩)

theorem choose_le (hk : h < 2 ^ k) (x : (Rows m h k d).obj) (i : B h) :
    Mixer.eval (menu h (choose hk x)) (coefficients hk x) ≤
      Mixer.eval (menu h i) (coefficients hk x) := by
  rw [← test_eq, ← test_eq, Nat.cast_le]
  exact minimize_spec _ _ _

def cost (m h k d : ℕ) :=
  2 ^ m * rowCost h k d + 4 * testCost m (k + h) (wordLength h d) h

/-- The input-scale work is linear in the number of hosts. The exhaustive
search on the block addresses is done only on the aggregated table. -/
theorem compute {F : Type} [Field F] {u : ℕ} {L : Set (Table F)}
    (hk : h < 2 ^ k) (hu : 4 * precision h d ≤ u) (hl : (keys F h d : Set _) ⊆ L) :
    Map F u L (Rows m h k d) (.addr h) (choose hk) (cost m h k d) := by
  have h₃ : 3 ≤ u := by unfold precision at hu; omega
  have r := Map.vec (t := m) _ (fun _ => products_map h k d hu hl)
  exact r.comp (Map.circuit h₃ (minimize_net F (keep hk) m (wordLength h d)))

end Unification.OmegaNetworks.Compression.Assembly.Mixing
end

/-!
# Recovering the reset estimate from integer records

All loads may carry a common positive scale. Each position or
contact contributes one record, and unused records carry zero weight.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Mixing

open Coloring Finset Packing
open scoped Classical

variable {m h k d : ℕ} {V A : Type} [Fintype V] [Fintype A]
  (base : V → ℕ) (q : A → ℕ) (l : V → Cell h → ℝ) (y : A → Cell h → ℝ) (g : ℝ)

def weight (i : Fin (h + 1)) : V ⊕ A → ℝ
  | .inl v => if base v ≤ i.val then 6 * resetWeight (i.val - base v) else 0
  | .inr c => if i.val = q c then 4 * g ^ 2 else 0

def signal := Sum.elim l y

private theorem contribution (i : Fin (h + 1)) (z : Cell h) :
    Mixer.coefficients base q l y g i z =
      ∑ t, weight base q g i t * Mixer.conv (signal l y t) (signal l y t) z := by
  rw [Fintype.sum_sum_type]
  simp only [Mixer.coefficients, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, nsmul_eq_mul, Pi.mul_apply, Pi.ofNat_apply,
    Nat.cast_ofNat, smul_eq_mul, mul_sum, Mixer.atDepth, weight, signal, Sum.elim_inl, Sum.elim_inr]
  congr 1
  · apply sum_congr rfl
    intro v _
    by_cases hi : base v ≤ i.val
    · rw [ite_eq_left hi, sum_eq_single (i.val - base v)]
      · rw [ite_eq_left (by omega)]
        ring
      · intro j _ hj
        rw [ite_eq_right (by omega), mul_zero, mul_zero]
      · have := i.isLt
        simp only [mem_range]
        omega
    · rw [ite_eq_right hi, zero_mul]
      exact sum_eq_zero (fun j _ => by rw [ite_eq_right (by omega), mul_zero, mul_zero])
  · apply sum_congr rfl
    intro c _
    split_ifs <;> ring

structure Encodes (hk : h < 2 ^ k) (x : (Rows m h k d).obj)
    (pos : V ⊕ A ↪ B m) (scale : ℝ) : Prop where
  loads : ∀ t z, signal l y t z = scale * ((x (pos t)).1 (cellIndex h z)).val
  weights : ∀ (i : Fin (h + 1)) t,
    weight base q g i t = ((x (pos t)).2 (Fin.castLE hk i)).val
  vacant : ∀ (i : Fin (h + 1)) j, j ∉ Set.range pos → ((x j).2 (Fin.castLE hk i)).val = 0 ∨
    ∀ z, ((x j).1 (cellIndex h z)).val = 0

variable {base q l y g} {hk : h < 2 ^ k} {x : (Rows m h k d).obj}
  {pos : V ⊕ A ↪ B m} {scale : ℝ}

theorem Encodes.coefficients_eq (e : Encodes base q l y g hk x pos scale) :
    Mixer.coefficients base q l y g = scale ^ 2 • coefficients hk x := by
  funext i z
  rw [contribution]
  simp only [coefficients, Pi.smul_apply, smul_eq_mul]
  rw [← sum_subset (subset_univ (univ.map pos)), sum_map, mul_sum]
  · refine sum_congr rfl (fun t _ => ?_)
    rw [product_eq, e.weights]
    simp only [Mixer.conv, e.loads, Nat.cast_mul, Nat.cast_sum, mul_sum]
    exact sum_congr rfl (fun _ _ => by ring)
  · intro j _ hj
    rw [product_eq]
    rcases e.vacant i j (by simpa using hj) with h | h <;> simp [h]

theorem Encodes.optimal (e : Encodes base q l y g hk x pos scale)
    (hq : ∀ c, q c ≤ h) (t : ℕ) (i : B h) :
    score base q l y g (menu h (choose hk x)).toEquiv t ≤
      score base q l y g (menu h i).toEquiv t := by
  apply sub_nonpos.mp
  rw [Mixer.score_diff _ _ _ _ _ _ _ hq, e.coefficients_eq,
    map_smul, smul_eq_mul, LinearMap.sub_apply]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg scale) (sub_nonpos.mpr (choose_le hk x i))

/-- Computing the winner from short control words gives the same bound
as averaging over nonzero field multipliers. -/
theorem Encodes.bad (e : Encodes base q l y g hk x pos scale)
    (E : V → Finset V) (delay : V → V → ℕ)
    (ends : (Σ c, Cell (q c)) → Bool → Σ v, Cell (base v)) (t : ℕ)
    (drop : ∀ v u, u ∈ E v → base u ≤ base v + 8 * delay v u)
    (budget : ∀ u, ∑ v, (if u ∈ E v then 1 / (2 : ℝ) ^ (delay v u) else 0) ≤ 1 / 2)
    (hl : ∀ v z, 0 ≤ l v z ∧ l v z ≤ 1 / (2 : ℝ) ^ t)
    (hy : ∀ c z, 0 ≤ y c z ∧ y c z ≤ 1 / (2 : ℝ) ^ t)
    (hb : ∀ v, ∑ z, l v z ≤ (2 : ℝ) ^ (base v))
    (hq : ∀ c, q c ≤ h) (hg : 0 < g) :
    badLoad E delay base q ends l y g (menu h (choose hk x)).toEquiv ≤
      144 * resetWeight t / (2 : ℝ) ^ t * (∑ v, ∑ z, l v z) +
        4 * g ^ 2 / (2 : ℝ) ^ t * (∑ c, ∑ z, y c z) := by
  obtain ⟨i, hi⟩ := exists_score base q l y g hl hy hb hq
  exact (bad_le_score E delay base q ends l y g _ drop budget hl hb hg).trans
    ((e.optimal hq t i).trans hi)

end Unification.OmegaNetworks.Compression.Assembly.Mixing
end

/-!
# From short records to the reset election

A host row carries one header per possible contact and one for its
own load. A header contains a live bit, a contact bit and a depth.
One local record per block suffices to recover all of the loads at
that position. Global host names do not enter the two lookup tables.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Mixing

open Coloring Finset Packing
open scoped Classical

abbrev Header (k : ℕ) := Format.pair .bit (.pair .bit (.addr k))
abbrev Local (e h k s : ℕ) := Format.pair (.vec e (Header k)) (Num h s)
abbrev Records (m e h k s : ℕ) := Format.vec m (Local e h k s)

variable {m e h k s d : ℕ}

def multiplier (g d : ℕ) (r : (Header k).obj) (j : B k) : B d :=
  let i := r.2.2.val
  Fin.ofNat _ (if r.1 then
    if r.2.1 then if j.val = i then 4 * g ^ 2 else 0
    else if i ≤ j.val then 6 * 2 ^ ((j.val - i + 7) / 8) else 0
  else 0)

def header (x : (Records m e h k s).obj) (t : B (m + e)) :=
  (x (Match.rowIndex m e t).1).1 (Match.rowIndex m e t).2

def digit (get : B s → B e → B d) (x : (Records m e h k s).obj) (t : B (m + e)) (z : B h) :=
  get ((x (Match.rowIndex m e t).1).2 z) (Match.rowIndex m e t).2

def rows (g : ℕ) (get : B s → B e → B d) (x : (Records m e h k s).obj) : (Rows (m + e) h k d).obj :=
  fun t => (digit get x t, multiplier g d (header x t))

variable {V A : Type} [Fintype V] [Fintype A] (base : V → ℕ) (q : A → ℕ)
  (l : V → Cell h → ℝ) (y : A → Cell h → ℝ) (g : ℕ) (hk : h < 2 ^ k)
  (get : B s → B e → B d) (x : (Records m e h k s).obj) (pos : V ⊕ A ↪ B (m + e)) (scale : ℝ)

omit [Fintype V] [Fintype A] in
theorem encodes (hb : ∀ v, base v ≤ h) (hq : ∀ c, q c ≤ h)
    (hg : 4 * g ^ 2 < 2 ^ d) (hw : 6 * 2 ^ h < 2 ^ d)
    (heads : ∀ v, header x (pos (.inl v)) = (true, false, ⟨base v, (hb v).trans_lt hk⟩))
    (edges : ∀ c, header x (pos (.inr c)) = (true, true, ⟨q c, (hq c).trans_lt hk⟩))
    (idle : ∀ j, j ∉ Set.range pos → (header x j).1 = false ∨
      ∀ z, (digit get x j (cellIndex h z)).val = 0)
    (loads : ∀ t z, signal l y t z = scale * (digit get x (pos t) (cellIndex h z)).val) :
    Encodes base q l y g hk (rows g get x) pos scale := by
  refine ⟨loads, ?_, ?_⟩
  · intro i t
    rcases t with v | c
    · have ht : 6 * 2 ^ ((i.val - base v + 7) / 8) < 2 ^ d :=
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
          (show (i.val - base v + 7) / 8 ≤ h by have := i.isLt; omega))).trans_lt hw
      by_cases hi : base v ≤ i.val <;> simp [rows, multiplier, heads, weight, hi, resetWeight, Nat.mod_eq_of_lt ht]
    · by_cases hi : i.val = q c <;> simp [rows, multiplier, edges, weight, hi, Nat.mod_eq_of_lt hg]
  · intro i j hj
    rcases idle j hj with h | h
    · left; simp [rows, multiplier, h]
    · exact .inr h

end Unification.OmegaNetworks.Compression.Assembly.Mixing
end

/-! # The load- and weight-extraction network -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Mixing

open Coloring Finset
open scoped Classical

variable {m e h k s d : ℕ} (g : ℕ) (get : B s → B e → B d)

private abbrev Temp (e h k d : ℕ) := Format.pair (Matrix e k d) (Matrix h e d)

private def transpose (x : (Format.vec m (Temp e h k d)).obj) : (Rows (m + e) h k d).obj :=
  fun i => let z := Match.rowIndex m e i
    (fun u => (x z.1).2 u z.2, (x z.1).1 z.2)

def rowKeys (F : Type) [Field F] (h k : ℕ) :=
  insert (graph F (.addr s) (Num e d) get)
    (insert (graph F (Header k) (Num k d) (multiplier g d)) (keys F h d))

theorem rowKeys_size (F : Type) [Field F] (h k : ℕ) : (rowKeys g get F h k).card ≤ 7 :=
  (card_insert_le _ _).trans (Nat.add_le_add_right
    ((card_insert_le _ _).trans (Nat.add_le_add_right (card_keys h d) 1)) 1)

def arity (e h k s d : ℕ) := max (4 * precision h d) (max (s + 2 ^ e * d) (2 + k + 2 ^ k * d))

def extractionCost (m e h k s d : ℕ) :=
  2 ^ m * ((2 ^ e + 2 ^ h) * (1 + arity e h k s d)) +
    4 * ((Format.vec m (Temp e h k d)).width + 2 * (Rows (m + e) h k d).width)

variable {F : Type} [Field F] {u : ℕ} {L : Set (Table F)}

theorem rowKeys_arity {T : Table F} (ht : T ∈ rowKeys g get F h k) :
    wd T.1 + wd T.2.1 ≤ arity e h k s d := by
  unfold arity
  simp only [rowKeys, mem_insert] at ht
  rcases ht with rfl | rfl | ht
  · simp only [graph, lookup, wd_word, Num, Format.width_vec, Format.width_addr]
    omega
  · simp only [graph, lookup, wd_word, Num, Format.width_vec, Format.width_addr, Header, Format.width_pair]
    rw [Format.width_bit]
    omega
  · exact (arity_keys ht).trans (le_max_left _ _)

private theorem transpose_net :
    Circuit F (.vec m (Temp e h k d)) (Rows (m + e) h k d) transpose
      ((Format.vec m (Temp e h k d)).width + 2 * (Rows (m + e) h k d).width) := by
  refine Circuit.project (fun p =>
    ((Match.rowIndex m e p.1).1, p.2.elim
      (fun t => .inr (t.1, (Match.rowIndex m e p.1).2, t.2))
      (fun t => .inl ((Match.rowIndex m e p.1).2, t)))) ?_
  rintro x ⟨i, t|t⟩ <;> rfl

theorem extract (ha : arity e h k s d ≤ u) (hl : (rowKeys g get F h k : Set _) ⊆ L) :
    Map F u L (Records m e h k s) (Rows (m + e) h k d) (rows g get) (extractionCost m e h k s d) := by
  let a := arity e h k s d
  have hu : 3 ≤ u := by unfold arity precision at ha; omega
  have ht (A D : Format) (f : A.obj → D.obj) (hf : graph F A D f ∈ rowKeys g get F h k) :
      Map F u L A D f (1 + a) := by
    have hb : A.width + D.width ≤ a := by
      simpa only [graph, lookup, wd_word] using rowKeys_arity g get hf
    exact (gate (hb.trans ha) (hl hf)).mono (by omega)
  have hd := Map.vec (t := h) _
    (fun _ => ht (.addr s) (Num e d) get (by simp [rowKeys]))
  have hw := Map.vec (t := e) _
    (fun _ => ht (Header k) (Num k d) (multiplier g d) (by simp [rowKeys]))
  have ht' := Map.vec (t := m) _ (fun _ => hw.par hd)
  exact (ht'.comp (Map.circuit hu transpose_net)).mono (by unfold extractionCost; rw [add_mul])

/-- Only the scalar decoder and width parameters enter the seven labels. -/
theorem elect_records (hk : h < 2 ^ k) (ha : arity e h k s d ≤ u)
    (hl : (rowKeys g get F h k : Set _) ⊆ L) :
    Map F u L (Records m e h k s) (.addr h) (choose hk ∘ rows g get)
      (extractionCost m e h k s d + cost (m + e) h k d) :=
  (extract g get ha hl).comp (compute hk ((le_max_left _ _).trans ha)
    (fun _ ht => hl (mem_insert_of_mem (mem_insert_of_mem ht))))

end Unification.OmegaNetworks.Compression.Assembly.Mixing
end

/-!
# Constructing the reset schedule from finite control words

The linear permutation and all base depths are determined from
loads, contact totals and the fixed parameters. No minimization over
completed diagrams is required.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Mixing
open Coloring Packing Finset
open scoped Classical

variable {V A U : Type} [Fintype V] [Fintype A] [Fintype U] {h : ℕ}

def depths (E : V → Finset V) (delay : V → V → ℕ) (a k : ℕ) (l : V → Cell h → ℝ) :=
  baseDepths E delay a (h - k) (fun v => ∑ x, l v x)

theorem depths_spec {E : V → Finset V} {delay : V → V → ℕ} {a t : ℕ}
    (budget : ∀ w, ∑ v, (if w ∈ E v then 1 / (2 : ℝ) ^ (delay v w) else 0) ≤ 1 / 2)
    (gap : a + t ≤ h) (l : V → Cell h → ℝ) (hl : ∀ v z, 0 ≤ l v z ∧ l v z ≤ 1 / (2 : ℝ) ^ t) :
    let base := depths E delay a t l
    (∀ v, a ≤ base v ∧ base v ≤ h - t ∧ (∑ x, l v x) ≤ (2 : ℝ) ^ (base v)) ∧
    (∀ v u, u ∈ E v → base u ≤ base v + 8 * delay v u) ∧
    (∑ v, (2 : ℝ) ^ (base v)) ≤ 2 * Fintype.card V * (2 : ℝ) ^ a + 4 * (∑ v, ∑ x, l v x) := by
  apply baseDepths_spec E delay budget a (h - t) (by omega)
  intro v
  refine ⟨sum_nonneg (fun x _ => (hl v x).1), ?_⟩
  calc
    _ ≤ ∑ _x : Cell h, 1 / (2 : ℝ) ^ t := sum_le_sum (fun x _ => (hl v x).2)
    _ = _ := by simp only [sum_const, card_univ, card_cell, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
      mul_one_div, div_eq_iff (by positivity : (2 : ℝ) ^ t ≠ 0), ← pow_add, Nat.sub_add_cancel (by omega : t ≤ h)]

/-- Any sufficiently large dyadic parameter with the given error margin
works. Both data fields are explicit. The remaining fields certify them. -/
def schedule (T : Demands V A U h) (E : V → Finset V) (delay : V → V → ℕ)
    (a t : ℕ) (l : V → Cell h → ℝ) (u g ε : ℝ)
    {m k d : ℕ} (hk : h < 2 ^ k) (x : (Rows m h k d).obj)
    {pos : V ⊕ A ↪ B m} {scale : ℝ}
    (correct : Encodes (depths E delay a t l) (contactDepth (depths E delay a t l) T.ends)
      l (T.amounts u) g hk x pos scale)
    (budget : ∀ w, ∑ v, (if w ∈ E v then 1 / (2 : ℝ) ^ (delay v w) else 0) ≤ 1 / 2)
    (gap : a + t ≤ h) (hl : ∀ v z, 0 ≤ l v z ∧ l v z ≤ 1 / (2 : ℝ) ^ t)
    (inc : ∀ v z, T.incident u v z ≤ l v z) (hu : 0 < u) (hg : 0 < g)
    (small : 144 * resetWeight t / (2 : ℝ) ^ t + 4 * g ^ 2 / (2 : ℝ) ^ t ≤ ε) :
    Schedule T E delay a t l u g ε := by
  let base := depths E delay a t l
  have props := depths_spec budget gap l hl
  refine ⟨base, menu h (choose hk x), fun v => (props.1 v).1, fun v => (props.1 v).2.1,
    fun v => (props.1 v).2.2, props.2.1, props.2.2, ?_, hl, inc, gap, hu, hg⟩
  have hy c z : 0 ≤ T.amounts u c z ∧ T.amounts u c z ≤ 1 / (2 : ℝ) ^ t :=
    ⟨push_nonneg _ _ (fun _ => hu.le) _,
      ((T.amount_le u hu.le c false z).trans (inc _ z)).trans (hl _ z).2⟩
  have hq := T.contact_le base (fun v => ((props.1 v).2.1).trans (Nat.sub_le _ _))
  refine (correct.bad E delay (contactEnd base T.ends) t props.2.1 budget hl hy
    (fun v => (props.1 v).2.2) hq hg).trans ?_
  have mass : 0 ≤ ∑ v, ∑ z, l v z := sum_nonneg (fun v _ => sum_nonneg fun z _ => (hl v z).1)
  have hs : (∑ c, ∑ z, T.amounts u c z) ≤ ∑ v, ∑ z, l v z := by
    refine le_trans ?_ (sum_le_sum fun v _ => sum_le_sum fun z _ => inc v z)
    unfold Demands.amounts Demands.incident
    rw [← Fintype.sum_prod_type (push T.edge _), ← Fintype.sum_prod_type (push _ _),
      sum_push, sum_push]
    simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul]
    gcongr
    omega
  refine le_trans ?_ (mul_le_mul_of_nonneg_right small mass)
  rw [add_mul]
  exact add_le_add_right (mul_le_mul_of_nonneg_left hs (by positivity)) _

end Unification.OmegaNetworks.Compression.Assembly.Mixing
end
