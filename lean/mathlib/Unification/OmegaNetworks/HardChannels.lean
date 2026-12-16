-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local network namespace and list estimates.
import Unification.OmegaNetworks.HardCalls
import Unification.OmegaNetworks.HardHold
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.GroupTheory.Perm.ViaEmbedding

/-!
# A controlled payload transfer

Local pointers gather bits from a bank into packets. A permutation
of packets at each scale pairs their ends, and the mask pins unused
output bits to zero. Only the packet indices are global addresses.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly

open Coloring

abbrev Fmt.raw (I : Type) [Fintype I] : Format := ⟨I → Bool, I, Equiv.refl _⟩

structure Channels (A D : Format) where
  I : Type
  [fi : Fintype I]
  localWidth : I → ℕ
  bank : ∀ i, B (localWidth i) → Option (A.pins ⊕ D.pins)
  Levels : Type
  [fl : Fintype Levels]
  count : Levels → ℕ
  size : Levels → ℕ
  tap : ∀ k, B (count k) → Fin (size k) → Option (Σ i, B (localWidth i))

attribute [instance] Channels.fi Channels.fl

namespace Channels
variable {A D : Format} (S : Channels A D)

abbrev Index := Σ i, B (S.localWidth i)

abbrev control : Format :=
  .pair (Fmt.pi (fun i => Perm (S.localWidth i)))
    (.pair (Fmt.pi (fun k => Perm (S.count k))) (Fmt.raw D.pins))

def point (q : S.control.obj) (i : S.Index) := S.bank i.1 (q.1 i.1 i.2)

def atPort (q : S.control.obj) (k : S.Levels) (i : B (S.count k)) (b : Fin (S.size k)) :=
  (S.tap k i b).bind (S.point q)

def value (x : A.obj) (y : D.obj) : Option (A.pins ⊕ D.pins) → Bool :=
  fun i => i.elim false (Sum.elim (A.code x) (D.code y))

def Carries (q : S.control.obj) (x : A.obj) (y : D.obj) : Prop :=
  (∀ i, q.2.2 i = true → D.code y i = false) ∧
    ∀ k, Function.Bijective (q.2.1 k) ∧
      ∀ i b, value x y (S.atPort q k i b) = value x y (S.atPort q k (q.2.1 k i) b)

/-- Read the named input bit, or zero for padding. Repetition of an
input name is allowed. -/
def copy (f : D.pins → Option A.pins) (x : A.obj) : D.obj :=
  D.code.symm (fun i => (f i).elim false (A.code x))

private def origin (f : D.pins → Option A.pins) : Option (A.pins ⊕ D.pins) → Option A.pins
  | none => none
  | some (.inl i) => some i
  | some (.inr i) => f i

/-- Check the controls independently of the data values. Unused
destinations are pinned, and every other destination has a source. -/
structure Covers (q : S.control.obj) (f : D.pins → Option A.pins) : Prop where
  pad : ∀ i, q.2.2 i = true ↔ f i = none
  bij : ∀ k, Function.Bijective (q.2.1 k)
  pair : ∀ k i b, origin f (S.atPort q k i b) = origin f (S.atPort q k (q.2.1 k i) b)
  covers : ∀ i j, f i = some j → ∃ k a b,
    S.atPort q k a b = some (.inr i) ∧ S.atPort q k (q.2.1 k a) b = some (.inl j)

theorem carries_iff {q : S.control.obj} {f : D.pins → Option A.pins} (h : S.Covers q f)
    (x : A.obj) (y : D.obj) : S.Carries q x y ↔ y = copy f x := by
  constructor
  · intro hh
    apply D.code.injective
    simp only [copy, Equiv.apply_symm_apply]
    funext i
    cases he : f i with
    | none => exact hh.1 i ((h.pad i).mpr he)
    | some j =>
      obtain ⟨k, a, b, hd, hs⟩ := h.covers i j he
      have := (hh.2 k).2 a b
      rwa [hd, hs] at this
  · rintro rfl
    have he (v : Option (A.pins ⊕ D.pins)) :
        value x (copy f x) v = (origin f v).elim false (A.code x) := by
      rcases v with _ | (i | i) <;> simp [value, origin, copy]
    refine ⟨?_, fun k => ⟨h.bij k, fun i b => by rw [he, he, h.pair]⟩⟩
    intro i hi
    simp [copy, (h.pad i).mp hi]

end Channels
end Unification.OmegaNetworks.Assembly
end

/-!
# Channel slots at variable capacities

A slot of depth `s` participates at every packet width `2^i`
with `i ≤ s`. Each endpoint reserves at most twice its capacity at
each scale, regardless of the number of neighbors. The extra local
address bit allows padding.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly

open Coloring
open scoped Classical

structure Bank (A D : Format) where
  Slot : Type
  [finite : Fintype Slot]
  depth : Slot → ℕ
  atBit : ∀ i, B (depth i) → A.pins ⊕ D.pins

attribute [instance] Bank.finite

namespace Bank
variable {A D : Format} (P : Bank A D) (k d : ℕ)

abbrev AtDepth (i : ℕ) := {s // i ≤ P.depth s}
abbrev lanes (i : ℕ) (s : P.AtDepth i) := min d (2 ^ (P.depth s.val + 1 - i))
abbrev Port (i : ℕ) := Σ s : P.AtDepth i, Fin (P.lanes d i s)
abbrev Level := {i : Fin (k + 1) // Nonempty (P.Port d i)}
abbrev Endpoint := Σ i : P.Level k d, P.AtDepth i.1.val

def count (i : P.Level k d) : ℕ := Nat.clog 2 (Fintype.card (P.Port d i.1.val) + 1)

def index (i : P.Level k d) : P.Port d i.1.val ↪ B (P.count k d i) :=
  (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb
    ((Nat.le_succ _).trans (Nat.le_pow_clog (by decide) _)))

def localWidth (i : P.Endpoint k d) := P.depth i.2.val + 1

def encode {n : ℕ} : Option (B n) → B (n + 1)
  | none => ⟨2 ^ n, by rw [pow_succ]; have := Nat.two_pow_pos n; omega⟩
  | some i => i.castLE (Nat.pow_le_pow_right (by decide) (by omega))

private def decode {n : ℕ} (i : B (n + 1)) : Option (B n) :=
  if h : i.val < 2 ^ n then some ⟨i.val, h⟩ else none

private theorem decode_encode {n : ℕ} (i : Option (B n)) : decode (encode i) = i := by
  cases i <;> simp [decode, encode, Fin.is_lt]

theorem lanes_fit (i : ℕ) (s : P.AtDepth i) :
    P.lanes d i s * 2 ^ i ≤ 2 ^ (P.depth s.val + 1) := by
  calc
    _ ≤ 2 ^ (P.depth s.val + 1 - i) * 2 ^ i := Nat.mul_le_mul_right _ (min_le_right _ _)
    _ = _ := by rw [← pow_add, Nat.sub_add_cancel (Nat.le_succ_of_le s.2)]

def bitIndex (i : P.Endpoint k d) :
    Fin (P.lanes d i.1.1.val i.2) × B i.1.1.val ↪ B (P.localWidth k d i) :=
  finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb (P.lanes_fit d i.1.1.val i.2))

def channels : Channels A D where
  I := P.Endpoint k d
  localWidth := P.localWidth k d
  bank i a := (decode a).map (P.atBit i.2.val)
  Levels := P.Level k d
  count := P.count k d
  size i := 2 ^ i.1.val
  tap i a b := Function.extend (P.index k d i)
    (fun x => some ⟨⟨i, x.1⟩, P.bitIndex k d ⟨i, x.1⟩ (x.2, b)⟩) (fun _ => none) a

/-- Pointers and peers are control data, independent of the bit values. -/
structure Plan where
  peer : ∀ i : P.Level k d, Equiv.Perm (P.Port d i.1.val)
  pointer : ∀ (i : P.Level k d) (e : P.Port d i.1.val),
    B i.1.val → Option (B (P.depth e.1.val))
  pad : D.pins → Bool

variable {P k d} (M : P.Plan k d)

def Plan.control : (P.channels k d).control.obj :=
  (fun i a => encode (Function.extend (P.bitIndex k d i)
    (fun t => M.pointer i.1 ⟨i.2, t.1⟩ t.2) (fun _ => none) a),
   fun i => ⇑((M.peer i).viaEmbedding (P.index k d i)), M.pad)

def Plan.atBit (i : P.Level k d) (e : P.Port d i.1.val) (b : B i.1.val) :=
  (M.pointer i e b).map (P.atBit e.1.val)

theorem Plan.atPort (i : P.Level k d) (e : P.Port d i.1.val) (b : B i.1.val) :
    (P.channels k d).atPort M.control i (P.index k d i e) b = M.atBit i e b := by
  have h : (P.channels k d).tap i (P.index k d i e) b =
      some ⟨⟨i, e.1⟩, P.bitIndex k d ⟨i, e.1⟩ (e.2, b)⟩ := by
    unfold channels
    dsimp only
    exact (P.index k d i).injective.extend_apply _ _ e
  change ((P.channels k d).tap i (P.index k d i e) b).bind _ = _
  rw [h, Option.bind_some]
  change (decode (encode (Function.extend (P.bitIndex k d ⟨i, e.1⟩)
    (fun t => M.pointer i ⟨e.1, t.1⟩ t.2)
    (fun _ => none) (P.bitIndex k d ⟨i, e.1⟩ (e.2, b))))).map (P.atBit e.1.val) = _
  rw [decode_encode, (P.bitIndex k d _).injective.extend_apply]
  rfl

theorem Plan.carries (x : A.obj) (y : D.obj) :
    (P.channels k d).Carries M.control x y ↔
      (∀ i, M.pad i = true → D.code y i = false) ∧
      ∀ i e b, Channels.value x y (M.atBit i e b) = Channels.value x y (M.atBit i (M.peer i e) b) := by
  have he (i : P.Level k d) (e : P.Port d i.1.val) :
      M.control.2.1 i (P.index k d i e) = P.index k d i (M.peer i e) :=
    Equiv.Perm.viaEmbedding_apply _ _ _
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨h₁, fun i e b => ?_⟩
    have h := (h₂ i).2 (P.index k d i e) b
    rwa [he, M.atPort, M.atPort] at h
  · rintro ⟨h₁, h₂⟩
    refine ⟨h₁, fun i => ⟨((M.peer i).viaEmbedding _).bijective, fun e b => ?_⟩⟩
    by_cases hh : e ∈ Set.range (P.index k d i)
    · obtain ⟨a, rfl⟩ := hh
      rw [he i a, M.atPort i a b, M.atPort i (M.peer i a) b]
      exact h₂ _ _ _
    · rw [show M.control.2.1 i e = e from Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ hh]

end Bank
end Unification.OmegaNetworks.Assembly
end

/-!
# Packing disjoint contacts of one size

The length class and ordinal determine the physical lane. Disjoint
use of bits bounds the number of occupied lanes of each size.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Bank

open Coloring
open scoped Classical
variable {A D : Format} (P : Bank A D) (k d : ℕ)

structure Links where
  E : Type
  place : E × Bool ↪ P.Slot × Fin d
  length : E → ℕ
  pointer : ∀ e b, Fin (length e) → B (P.depth (place (e, b)).1)
  small : ∀ e b, length e ≤ 2 ^ P.depth (place (e, b)).1
  bounded : ∀ e b, P.depth (place (e, b)).1 ≤ k
  distinct : ∀ (p q : E × Bool) (i : Fin (length p.1)) (j : Fin (length q.1)),
    (place p).1 = (place q).1 → (pointer p.1 p.2 i).val = (pointer q.1 q.2 j).val →
    p = q ∧ i.val = j.val
  pad : D.pins → Bool

namespace Links
variable {P k d} (L : P.Links k d)

instance : Fintype L.E := by
  have : Finite L.E := Finite.of_injective (fun e => L.place (e, false))
    (fun _ _ h => (Prod.mk.inj (L.place.injective h)).1)
  exact Fintype.ofFinite _

def depth (e : L.E) := Nat.clog 2 (L.length e)

theorem depth_le (e : L.E) (b : Bool) : L.depth e ≤ P.depth (L.place (e, b)).1 :=
  Nat.clog_le_of_le_pow (L.small e b)

theorem fits (e : L.E) : L.length e ≤ 2 ^ L.depth e := Nat.le_pow_clog (by decide) _

def level (e : L.E) : P.Level k d := by
  have hd := (L.place (e, false)).2.isLt
  let t : P.AtDepth (L.depth e) := ⟨_, L.depth_le e false⟩
  exact ⟨⟨L.depth e, Nat.lt_succ_of_le ((L.depth_le e false).trans (L.bounded e false))⟩,
    ⟨⟨t, 0, lt_min (by omega) (by positivity)⟩⟩⟩

abbrev At (i : P.Level k d) := {e // L.level e = i ∧ 0 < L.length e}

def site (i : P.Level k d) (e : L.At i × Bool) : P.AtDepth i.1.val :=
  ⟨(L.place (e.1.val, e.2)).1,
    (congrArg (fun i : P.Level k d => i.1.val) e.1.2.1).symm.le.trans (L.depth_le _ _)⟩

variable (i : P.Level k d) (s : P.AtDepth i.1.val)

abbrev Here := {e : L.At i × Bool // L.site i e = s}

private def item (a : L.Here i s) : L.E × Bool := (a.val.1.val, a.val.2)

private theorem item_inj : Function.Injective (L.item i s) := by
  intro a b h
  exact Subtype.ext (Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Prod.mk.inj h).2)

private theorem here_eq (a : L.Here i s) : (L.place (L.item i s a)).1 = s.val :=
  congrArg Subtype.val a.property

private def serial (a : L.Here i s) := (L.place (L.item i s a)).2

private theorem serial_inj : Function.Injective (L.serial i s) := by
  intro a b h
  exact L.item_inj i s (L.place.injective (Prod.ext ((L.here_eq _ _ _).trans (L.here_eq _ _ _).symm) h))

private theorem total_length : (∑ a : L.Here i s, L.length (L.item i s a).1) ≤ 2 ^ P.depth s.val := by
  let t := L.item i s
  let X := Σ a, Fin (L.length (t a).1)
  let f : X → B (P.depth s.val) := fun p =>
    (L.pointer (t p.1).1 (t p.1).2 p.2).cast (congrArg (fun z => 2 ^ P.depth z) (L.here_eq _ _ _))
  have hi : Function.Injective f := by
    rintro ⟨a, x⟩ ⟨b, y⟩ h
    obtain ⟨he, h'⟩ := L.distinct (t a) (t b) x y ((L.here_eq _ _ a).trans (L.here_eq _ _ b).symm)
      (congrArg Fin.val h)
    have : a = b := L.item_inj i s he
    subst b
    rw [Fin.ext h']
  simpa only [X, t, Fintype.card_sigma, Fintype.card_fin] using Fintype.card_le_of_injective f hi

private theorem strict_round (t : ℕ) (ht : 0 < t) : 2 ^ (Nat.clog 2 t) < 2 * t := by
  cases he : Nat.clog 2 t with
  | zero => simp; omega
  | succ j =>
    rw [pow_succ']
    exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_of_lt_clog (by omega : j < Nat.clog 2 t)) (by decide)

private theorem active_lanes : Fintype.card (L.Here i s) * 2 ^ i.1.val < 2 ^ (P.depth s.val + 1) := by
  cases isEmpty_or_nonempty (L.Here i s) with
  | inl h => simp
  | inr h =>
    rw [pow_succ']
    calc
      _ = ∑ _ : L.Here i s, 2 ^ i.1.val := by simp
      _ < ∑ a : L.Here i s, 2 * L.length (L.item i s a).1 := by
        refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun a _ => ?_
        have he : L.depth (L.item i s a).1 = i.1.val :=
          congrArg (fun j : P.Level k d => j.1.val) a.val.1.2.1
        exact he ▸ strict_round _ a.val.1.2.2
      _ ≤ _ := by rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left 2 (L.total_length i s)

private theorem lanes_enough : Fintype.card (L.Here i s) ≤ P.lanes d i.1.val s := by
  apply le_min
  · simpa using Fintype.card_le_of_injective _ (L.serial_inj i s)
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos i.1.val)
  rw [← pow_add, Nat.sub_add_cancel (Nat.le_succ_of_le s.2)]
  exact (L.active_lanes i s).le

private def lane : L.Here i s ↪ Fin (P.lanes d i.1.val s) :=
  letI : LinearOrder (L.Here i s) := LinearOrder.lift' _ (L.serial_inj i s)
  (Fintype.orderIsoFinOfCardEq _ rfl).symm.toEquiv.toEmbedding.trans
    (Fin.castLEEmb (L.lanes_enough i s))

def location : L.At i × Bool ↪ P.Port d i.1.val :=
  (Equiv.sigmaFiberEquiv (L.site i)).symm.toEmbedding.trans
    (Function.Embedding.sigmaMap (Function.Embedding.refl _) (L.lane i))

/-- The exclusive end of any active lane fits in the address word. -/
theorem lane_end (e : L.At i × Bool) :
    2 ^ i.1.val * ((L.location i e).2.val + 1) < 2 ^ (P.depth (L.site i e).val + 1) := by
  let s := L.site i e
  let a : L.Here i s := ⟨e, rfl⟩
  let : LinearOrder (L.Here i s) := LinearOrder.lift' _ (L.serial_inj i s)
  have h : (L.location i e).2.val < Fintype.card (L.Here i s) :=
    ((Fintype.orderIsoFinOfCardEq (L.Here i s) rfl).symm a).isLt
  rw [mul_comm]
  exact (Nat.mul_le_mul_right (2 ^ i.1.val) (Nat.succ_le_of_lt h)).trans_lt (L.active_lanes i s)

end Links
end Unification.OmegaNetworks.Assembly.Bank
end

/-!
# Reserving a packet for a pair of ports

Round the actual transmission length up to a power of two. The unused packet
positions read zero. Ports outside the pairing match themselves.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Bank

open Coloring
open scoped Classical
variable {A D : Format} (P : Bank A D) (k d : ℕ)

namespace Links
variable {P k d} (L : P.Links k d)

def opposite (i : P.Level k d) : Equiv.Perm (L.At i × Bool) :=
  (Equiv.refl _).prodCongr (Equiv.mk Bool.not Bool.not Bool.not_not Bool.not_not)

private def address (e : L.E) (b : Bool) (j : ℕ) : Option ℕ :=
  if h : j < L.length e then some (L.pointer e b ⟨j, h⟩).val else none

private def limit (w z : ℕ) : Option (B w) := if h : z < 2 ^ w then some ⟨z, h⟩ else none

def plan : P.Plan k d where
  peer i := (L.opposite i).viaEmbedding (L.location i)
  pointer i e b := (Function.extend (L.location i) (fun q => L.address q.1.val q.2 b.val)
    (fun _ => none) e).bind (limit (P.depth e.1.val))
  pad := L.pad

def atBit (e : L.E) (b : Bool) (j : Fin (L.length e)) :=
  P.atBit (L.place (e, b)).1 (L.pointer e b j)

theorem peer_at (i : P.Level k d) (e : L.At i) (b : Bool) :
    L.plan.peer i (L.location i (e, b)) = L.location i (e, !b) :=
  Equiv.Perm.viaEmbedding_apply (L.opposite i) (L.location i) (e, b)

theorem pointer_at (i : P.Level k d) (e : L.At i × Bool) (j : B i.1.val) :
    (encode (L.plan.pointer i (L.location i e) j)).val =
      if h : j.val < L.length e.1.val then (L.pointer e.1.val e.2 ⟨j.val, h⟩).val
      else 2 ^ P.depth (L.place (e.1.val, e.2)).1 := by
  unfold plan
  dsimp only
  rw [(L.location i).injective.extend_apply]
  change (encode ((L.address e.1.val e.2 j.val).bind
    (limit (P.depth (L.place (e.1.val, e.2)).1)))).val = _
  unfold address
  split
  · rename_i hj
    simp only [Option.bind_some, limit, dite_eq_left (L.pointer e.1.val e.2 ⟨j.val, hj⟩).isLt]
    rfl
  · rfl

theorem bit_at (i : P.Level k d) (e : L.At i) (b : Bool) (j : B i.1.val) :
    L.plan.atBit i (L.location i (e, b)) j =
      if h : j.val < L.length e.val then some (L.atBit e.val b ⟨j.val, h⟩) else none := by
  unfold Plan.atBit plan
  dsimp only
  rw [(L.location i).injective.extend_apply]
  change ((L.address e.val b j.val).bind (limit (P.depth (L.place (e.val, b)).1))).map _ = _
  unfold address
  split
  · rename_i hj
    simp only [Option.bind_some, limit, dite_eq_left (L.pointer e.val b ⟨j.val, hj⟩).isLt]
    rfl
  · rfl

def Matches (x : A.obj) (y : D.obj) : Prop :=
  (∀ i, L.pad i = true → D.code y i = false) ∧ ∀ e j,
    Sum.elim (A.code x) (D.code y) (L.atBit e false j) =
      Sum.elim (A.code x) (D.code y) (L.atBit e true j)

theorem carries (x : A.obj) (y : D.obj) :
    (P.channels k d).Carries L.plan.control x y ↔ L.Matches x y := by
  rw [L.plan.carries]
  constructor
  · rintro ⟨hm, h⟩
    refine ⟨hm, fun e j => ?_⟩
    let i := L.level e
    let t : L.At i := ⟨e, rfl, lt_of_le_of_lt (Nat.zero_le _) j.isLt⟩
    let a : B i.1.val := j.castLE (L.fits e)
    have he := h i (L.location i (t, false)) a
    have hj : a.val < L.length t.val := j.isLt
    rw [L.peer_at, L.bit_at, L.bit_at, dite_eq_left hj, dite_eq_left hj] at he
    exact he
  · rintro ⟨hm, h⟩
    refine ⟨hm, fun i t j => ?_⟩
    by_cases ht : t ∈ Set.range (L.location i)
    · obtain ⟨⟨e, b⟩, rfl⟩ := ht
      rw [L.peer_at, L.bit_at, L.bit_at]
      split
      · cases b
        · exact h _ _
        · exact (h _ _).symm
      · rfl
    · rw [show L.plan.peer i t = t from Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ ht]

end Links
end Unification.OmegaNetworks.Assembly.Bank
end

/-!
# Assigning active channel lanes

Unlike payload hosts, empty channels do not take a seat.
The largest address is never a positive length's level, so it can
serve as the bucket for every inactive or padded channel.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly
open Coloring
open scoped Classical

namespace PackRank

variable {p w : ℕ}

def bucket (x : B w) : B w := if 0 < x then code x else ⊤

theorem code_ne_top (x : B w) (hx : 0 < x.val) : code x ≠ ⊤ := by
  have h : x.val ≤ 2 ^ (x.val - 1) := by
    have := Nat.lt_two_pow_self (n := x.val - 1)
    omega
  have he : code x < x := by
    change Nat.clog 2 x.val < x.val
    have := Nat.clog_le_of_le_pow h
    omega
  exact (he.trans_le le_top).ne

theorem bucket_eq (x y : B w) (hy : 0 < y.val) :
    bucket x = bucket y ↔ 0 < x.val ∧ (code x).val = (code y).val := by
  have hy' : 0 < y := hy
  by_cases h : 0 < x
  · simp [bucket, h, hy', show 0 < x.val from h, Fin.ext_iff]
  · simp [bucket, h, hy', show ¬ 0 < x.val from h, Ne.symm (code_ne_top y hy)]

def lanes (x : B p → B w) (i : B p) := (code (x i), groupRank (bucket ∘ x) i)

private theorem cheap_bucket (F : Type) [Field F] (w : ℕ) :
    Cheap F 0 w (.addr w) (.addr w) bucket 20 := by
  have hw : (Format.addr w).width ≤ 2 ^ 0 * (100 + w) ^ 1 := by simp
  have lt := ((Cheap.const F hw hw 0).pair (Cheap.id F hw)).comp (Intervals.cheap_compare F le_rfl)
  have h := (((cheap_code F w).pair (Cheap.const F hw hw ⊤)).pair lt).comp (cheap_select F w)
  convert h.mono (d := 20) (by decide) using 1
  funext x
  by_cases he : 0 < x <;> simp [bucket, he]

theorem cheap_lanes (F : Type) [Field F] (p w : ℕ) :
    Cheap F p (p + w) (.vec p (.addr w)) (.vec p (.pair (.addr w) (.addr p))) lanes 110 := by
  have h : w ≤ p + w := by omega
  have levels := Cheap.map _ (fun _ : B p => (cheap_code F w).widen h)
  have buckets := Cheap.map _ (fun _ : B p => (cheap_bucket F w).widen h)
  exact (levels.pair (buckets.comp (cheap_groupRank F p w))).zip.mono (by decide)

end PackRank

namespace Bank.Links

variable {A D : Format} {P : Bank A D} {k d p w : ℕ} (L : P.Links k d)

def FitsLengths (s : P.Slot) (hd : d ≤ 2 ^ p) (x : B p → B w) : Prop :=
  (∀ e : L.E × Bool, (L.place e).1 = s → (x ((L.place e).2.castLE hd)).val = L.length e.1) ∧
    ∀ i, 0 < (x i).val → ∃ e : L.E × Bool, (L.place e).1 = s ∧ (L.place e).2.castLE hd = i

theorem lanes_correct (i : P.Level k d) (e : L.At i × Bool) {hd : d ≤ 2 ^ p} {x : B p → B w}
    (h : L.FitsLengths (L.site i e).val hd x) :
    (PackRank.lanes x ((L.place (e.1.val, e.2)).2.castLE hd)).1.val = i.1.val ∧
      (PackRank.lanes x ((L.place (e.1.val, e.2)).2.castLE hd)).2.val = (L.location i e).2.val := by
  let s := L.site i e
  let S := L.Here i s
  let e₀ : S := ⟨e, rfl⟩
  let name (a : S) := (a.val.1.val, a.val.2)
  let serial (a : S) := (L.place (name a)).2
  let idx (a : S) := (serial a).castLE hd
  have slot (a : S) : (L.place (name a)).1 = s.val := congrArg Subtype.val a.2
  have length (a : S) : (x (idx a)).val = L.length a.val.1.val := h.1 _ (slot a)
  have pos (a : S) : 0 < (x (idx a)).val := (length a).symm ▸ a.val.1.property.2
  have code (a : S) : (PackRank.code (x (idx a))).val = i.1.val := by
    change Nat.clog 2 (x (idx a)).val = _
    rw [length]
    exact congrArg (fun i : P.Level k d => i.1.val) a.val.1.property.1
  refine ⟨code e₀, ?_⟩
  let z := PackRank.bucket ∘ x
  have eq (a b : S) : z (idx a) = z (idx b) :=
    (PackRank.bucket_eq _ _ (pos b)).mpr ⟨pos a, (code a).trans (code b).symm⟩
  let f (a : S) : {u // z u = z (idx e₀)} := ⟨idx a, eq a e₀⟩
  have onto : Function.Surjective f := by
    rintro ⟨u, hu⟩
    obtain ⟨hp, he⟩ := (PackRank.bucket_eq _ _ (pos e₀)).mp hu
    obtain ⟨a, ha, hidx⟩ := h.2 u hp
    have hlen : (x u).val = L.length a.1 := by rw [← hidx]; exact h.1 a ha
    have hl : L.level a.1 = i := by
      apply Subtype.ext
      apply Fin.ext
      change Nat.clog 2 (L.length a.1) = _
      rw [← hlen]
      exact he.trans (code e₀)
    let v : L.At i × Bool := (⟨a.1, hl, hlen ▸ hp⟩, a.2)
    exact ⟨⟨v, Subtype.ext ha⟩, Subtype.ext hidx⟩
  have hinj : Function.Injective serial := by
    intro a b hab
    have he := L.place.injective (Prod.ext ((slot a).trans (slot b).symm) hab)
    exact Subtype.ext (Prod.ext (Subtype.ext (Prod.mk.inj he).1) (Prod.mk.inj he).2)
  let _ : LinearOrder S := LinearOrder.lift' serial hinj
  let E := Fintype.orderIsoFinOfCardEq S rfl
  let rank (a : S) : Fin (Fintype.card S) := ⟨Control.rank z (idx a), by
    have hb := Fintype.card_le_of_surjective f onto
    rw [Fintype.card_subtype, ← Control.histogram_none] at hb
    exact (Control.rank_lt z (idx a)).trans_le ((eq a e₀) ▸ hb)⟩
  have hm : StrictMono rank := fun a b hab => Control.rank_mono z (eq a b) hab
  have he := congrFun (hm.comp E.strictMono).eq_id (E.symm e₀)
  simp only [Function.comp_apply, OrderIso.apply_symm_apply, id_eq] at he
  change (groupRank z (idx e₀)).val = (E.symm e₀).val
  rw [groupRank_val]
  exact congrArg Fin.val he

end Bank.Links
end Unification.OmegaNetworks.Assembly
end

/-!
# Local gathers and global checks

The addresses of a gather refer only to the local bank. A single
hidden bit is shared by all constant-zero taps. Every other hidden
bit is the output of exactly one deterministic gather.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Channels

open Coloring Install
open scoped Classical

variable {A D : Format} (S : Channels A D)

private abbrev gatherIn (k : ℕ) := Format.pair (.vec k .bit) (Perm k)
private abbrev gatherOut (k : ℕ) := Format.vec k .bit

private def gather (k : ℕ) (x : (gatherIn k).obj) : (gatherOut k).obj := x.1 ∘ x.2

private abbrev row (k : S.Levels) := Fmt.raw (Fin (S.size k))

private abbrev Tasks := Option (S.I ⊕ S.Levels ⊕ D.pins)
private abbrev Hidden := Option S.Index
private abbrev Name := ((S.control.pins ⊕ A.pins) ⊕ D.pins) ⊕ S.Hidden

private abbrev pins : S.Tasks → Type
  | none => Unit
  | some (.inl i) => (gatherIn (S.localWidth i)).pins ⊕ (gatherOut (S.localWidth i)).pins
  | some (.inr (.inl k)) => (exchangeIn (S.row k) (S.count k)).pins ⊕ (exchangeOut (S.row k) (S.count k)).pins
  | some (.inr (.inr _)) => Bool

private instance (i : S.Tasks) : Fintype (S.pins i) := by
  rcases i with _ | (i | k | a) <;> unfold pins <;> infer_instance

private def port : Option (A.pins ⊕ D.pins) → S.Name
  | none => .inr none
  | some (.inl i) => .inl (.inl (.inr i))
  | some (.inr i) => .inl (.inr i)

private def wiring : (i : S.Tasks) → S.pins i → S.Name
  | none, _ => .inr none
  | some (.inl i), .inl (.inl (a, _)) => S.port (S.bank i a)
  | some (.inl i), .inl (.inr a) => .inl (.inl (.inl (.inl ⟨i, a⟩)))
  | some (.inl i), .inr (a, _) => .inr (some ⟨i, a⟩)
  | some (.inr (.inl k)), .inl (.inl a) => .inl (.inl (.inl (.inr (.inl ⟨k, a⟩))))
  | some (.inr (.inl k)), .inl (.inr (i, b)) => .inr (S.tap k i b)
  | some (.inr (.inl k)), .inr (i, b) => .inr (S.tap k i b)
  | some (.inr (.inr a)), true => .inl (.inl (.inl (.inr (.inr a))))
  | some (.inr (.inr a)), false => .inl (.inr a)

private def agrees : (i : S.Tasks) → (S.pins i → Bool) → Prop
  | none, z => z () = false
  | some (.inl i), z => gather _ ((gatherIn _).code.symm (z ∘ Sum.inl)) =
      (gatherOut (S.localWidth i)).code.symm (z ∘ Sum.inr)
  | some (.inr (.inl k)), z =>
    let x := (exchangeIn (S.row k) (S.count k)).code.symm (z ∘ Sum.inl)
    let y := (exchangeOut (S.row k) (S.count k)).code.symm (z ∘ Sum.inr)
    Function.Bijective x.1 ∧ y = x.2 ∘ x.1
  | some (.inr (.inr _)), z => z true = true → z false = false

private def trace (q : S.control.obj) (x : A.obj) (y : D.obj) : S.Hidden → Bool :=
  fun i => value x y (i.bind (S.point q))

variable (q : S.control.obj) (x : A.obj) (y : D.obj) (z : S.Hidden → Bool)

private def run : S.Name → Bool :=
  Sum.elim (Sum.elim ((S.control.pair A).code (q, x)) (D.code y)) z

private theorem read_port (h : z none = false) (i : Option (A.pins ⊕ D.pins)) :
    S.run q x y z (S.port i) = value x y i := by
  rcases i with _ | (i | i)
  · exact h
  · rfl
  · rfl

private theorem gather_iff (h : z none = false) (i : S.I) :
    S.agrees (some (.inl i)) (S.run q x y z ∘ S.wiring (some (.inl i))) ↔
      ∀ a, z (some ⟨i, a⟩) = S.trace q x y (some ⟨i, a⟩) := by
  let u := S.run q x y z ∘ S.wiring (some (.inl i))
  let v := (gatherIn (S.localWidth i)).code.symm (u ∘ Sum.inl)
  have hs (a) : v.1 a = value x y (S.bank i a) := S.read_port q x y z h _
  have ht (a) : v.2 a = q.1 i a := (Format.addr (S.localWidth i)).code.symm_apply_apply (q.1 i a)
  change (fun a => v.1 (v.2 a)) = (fun a => z (some ⟨i, a⟩)) ↔ _
  simp only [funext_iff, hs, ht, trace, Option.bind_some, point, eq_comm]

private theorem exchange_iff (k : S.Levels) :
    S.agrees (some (.inr (.inl k))) (S.run q x y z ∘ S.wiring (some (.inr (.inl k)))) ↔
      Function.Bijective (q.2.1 k) ∧ ∀ i b, z (S.tap k i b) = z (S.tap k (q.2.1 k i) b) := by
  let u := S.run q x y z ∘ S.wiring (some (.inr (.inl k)))
  let v := (exchangeIn (S.row k) (S.count k)).code.symm (u ∘ Sum.inl)
  have ht : v.1 = q.2.1 k := funext fun a => (Format.addr (S.count k)).code.symm_apply_apply (q.2.1 k a)
  change Function.Bijective v.1 ∧
    (fun i b => z (S.tap k i b)) = (fun i b => z (S.tap k (v.1 i) b)) ↔ _
  rw [ht]
  simp only [funext_iff]

private theorem agrees_iff :
    (∀ i, S.agrees i (S.run q x y z ∘ S.wiring i)) ↔ z = S.trace q x y ∧ S.Carries q x y := by
  constructor
  · intro h
    have h₀ : z none = false := h none
    have hz : z = S.trace q x y := by
      funext i
      rcases i with _ | ⟨i, a⟩
      · exact h₀
      · exact (S.gather_iff q x y z h₀ i).mp (h _) a
    refine ⟨hz, fun i => h (some (.inr (.inr i))), fun k => ?_⟩
    have he := (S.exchange_iff q x y z k).mp (h _)
    rw [hz] at he
    exact he
  · rintro ⟨rfl, h₀, h₁⟩ (_ | (i | k | a))
    · rfl
    · exact (S.gather_iff q x y _ rfl i).mpr (fun _ => rfl)
    · exact (S.exchange_iff q x y _ k).mpr (h₁ k)
    · exact h₀ a

variable (F : Type) [Field F]

def kernel (x : (S.control.pair A).obj) (y : D.obj) : F :=
  if S.Carries x.1 x.2 y then 1 else 0

private def check (i : S.Tasks) (z : S.pins i → Bool) : F := if S.agrees i z then 1 else 0

private theorem all_checks :
    (∏ i, S.check F i (S.run q x y z ∘ S.wiring i)) =
      if z = S.trace q x y then S.kernel F (q, x) y else 0 := by
  by_cases he : ∀ i, S.agrees i (S.run q x y z ∘ S.wiring i)
  · obtain ⟨h₁, h₂⟩ := (S.agrees_iff q x y z).mp he
    simp only [check, he, ite_true, Finset.prod_const_one, ite_eq_left h₁, kernel, h₂]
  · have hn := mt (S.agrees_iff q x y z).mpr he
    obtain ⟨i, hi⟩ := not_forall.mp he
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (show S.check F i (S.run q x y z ∘ S.wiring i) = 0 from ite_eq_right hi)]
    simp only [kernel, ← ite_and, hn, ite_false]

def localCost (n : ℕ) := 2 ^ n * (100 + (n + 1)) ^ 8

def globalCost (m n v : ℕ) := m + 100 * 2 ^ n * (n + v + 1)

def cost (v m : S.Levels → ℕ) :=
  8 * ((S.control.pair A).width + D.width + (∑ i, 2 ^ (S.localWidth i)) + 1) +
    36 * (16 + (∑ i, localCost (S.localWidth i)) +
      (∑ k, globalCost (m k) (S.count k) (v k)) + 32 * D.width) + 4 * D.width

/-- One tagged permutation per packet scale suffices. -/
theorem realize {u : ℕ} {L : Set (Table F)} (hu : 3 ≤ u)
    (v m : S.Levels → ℕ) (hv : ∀ k, S.size k ≤ v k)
    (ht : ∀ k, Radix.Tag F (S.count k) (v k) (m k)) :
    Kernel F u L (S.control.pair A) D (S.kernel F) (S.cost v m) := by
  let c : S.Tasks → ℕ
    | none => 16
    | some (.inl i) => localCost (S.localWidth i)
    | some (.inr (.inl k)) => globalCost (m k) (S.count k) (v k)
    | some (.inr (.inr _)) => 32
  have hc (i) : Weight F (S.check F i) (c i) := by
    rcases i with _ | (i | k | a)
    · exact Weight.dense F Unit _
    · let n := S.localWidth i
      have hg : Cheap F n (n + 1) (gatherIn n) (gatherOut n) (gather n) 8 :=
        Cheap.lookup F n (n + 1) .bit (by omega) (by rw [Format.width_bit]; omega)
      exact hg.weight
    · have he := exchange_weight (S.row k) (ht k) (by simpa [row, Fmt.raw, Format.width] using hv k)
      convert he using 1
      · funext z
        simp only [check, agrees, exchangeCheck, exchange]
        congr 1
      · rfl
    · exact Weight.dense F Bool _
  have hw := Kernel.factors (A := S.control.pair A) (B := D) (L := L) (S.check F) S.wiring
    (fun i => 4 * c i) hu (fun i => Transcript.of_weight hu (hc i))
  have he (a : (S.control.pair A).obj) (b : D.obj) :
      Transcript.weightedSum (S.check F) S.wiring (Sum.elim ((S.control.pair A).code a) (D.code b)) =
        S.kernel F a b := by
    rcases a with ⟨q, x⟩
    have eq (z : S.Hidden → Bool) :
        (∏ i, S.check F i (Sum.elim (Sum.elim ((S.control.pair A).code (q, x)) (D.code b)) z ∘ S.wiring i)) =
          if z = S.trace q x b then S.kernel F (q, x) b else 0 := S.all_checks q x b z F
    unfold Transcript.weightedSum
    simp only [eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [he] at hw
  refine hw.mono ?_
  rw [← Finset.mul_sum, Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [c, cost, Hidden, Index, Fintype.card_option, Fintype.card_sigma, Fintype.card_fin,
    Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul]
  unfold Format.width
  omega

end Unification.OmegaNetworks.Assembly.Channels
end

/-!
# Total cost of reserving all the smaller channels

Global addresses are paid per endpoint. The bit volume, including
dummy packets in the dyadic lists, is bounded by the total capacity
times the number of levels and ports.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Bank

open Coloring
open scoped Classical

variable {A D : Format} (P : Bank A D) (k d : ℕ)

def capacity := ∑ i, 2 ^ P.depth i

theorem port_count (s : ℕ) : Fintype.card (P.Port d s) ≤ d * Fintype.card P.Slot := by
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : P.AtDepth s, d := Finset.sum_le_sum fun i _ => by
      rw [Fintype.card_fin]; exact min_le_left _ _
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul, mul_comm]
      exact Nat.mul_le_mul_left _ (Fintype.card_subtype_le _)

theorem level_count : Fintype.card (P.Level k d) ≤ k + 1 :=
  (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin _)

theorem count_range {n : ℕ} (h : d * Fintype.card P.Slot < 2 ^ n) (i : P.Level k d) :
    1 ≤ P.count k d i ∧ P.count k d i ≤ n := by
  have := i.property
  have hp : 0 < Fintype.card (P.Port d i.1.val) := Fintype.card_pos
  have hc := P.port_count d i.1.val
  exact ⟨Nat.clog_pos (by decide) (by omega), Nat.clog_le_of_le_pow (by omega)⟩

private theorem count_bound (i : P.Level k d) :
    2 ^ (P.count k d i) ≤ 4 * Fintype.card (P.Port d i.1.val) := by
  have := i.property
  have hp : 0 < Fintype.card (P.Port d i.1.val) := Fintype.card_pos
  have h := Transcript.pow_clog_le_twice (x := Fintype.card (P.Port d i.1.val) + 1) (by omega)
  unfold count
  omega

private theorem slot_sum (s : ℕ) :
    (∑ i : P.AtDepth s, 2 ^ P.depth i.val) ≤ P.capacity := by
  rw [← Finset.sum_subtype (Finset.univ.filter (fun i => s ≤ P.depth i)) Finset.mem_filter_univ
    (fun i => 2 ^ P.depth i)]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

private theorem level_sum (f : P.Level k d → ℕ) {Q : ℕ} (h : ∀ i, f i ≤ Q) :
    ∑ i, f i ≤ (k + 1) * Q := by
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)).trans ?_
  simpa only [Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul] using
    Nat.mul_le_mul_right Q (P.level_count k d)

theorem local_volume :
    (∑ i, 2 ^ P.localWidth k d i) ≤ (k + 1) * (2 * P.capacity) := by
  rw [Fintype.sum_sigma]
  apply P.level_sum k d
  intro i
  simp only [localWidth, pow_succ', ← Finset.mul_sum]
  exact Nat.mul_le_mul_left 2 (P.slot_sum i.1.val)

theorem packet_count :
    (∑ i, 2 ^ P.count k d i) ≤ (k + 1) * (4 * d * Fintype.card P.Slot) := by
  apply P.level_sum k d
  intro i
  rw [mul_assoc]
  exact (P.count_bound k d i).trans (Nat.mul_le_mul_left 4 (P.port_count d i.1.val))

theorem packet_volume :
    (∑ i, 2 ^ P.count k d i * 2 ^ i.1.val) ≤ (k + 1) * (8 * P.capacity) := by
  apply P.level_sum k d
  intro i
  let j := i.1.val
  have ha : Fintype.card (P.Port d j) * 2 ^ j ≤ 2 * P.capacity := by
    simp only [Port, Fintype.card_sigma, Fintype.card_fin, Finset.sum_mul]
    calc
      _ ≤ ∑ s : P.AtDepth j, 2 ^ (P.depth s.val + 1) :=
        Finset.sum_le_sum (fun s _ => P.lanes_fit d j s)
      _ ≤ _ := by simp only [pow_succ', ← Finset.mul_sum]; exact Nat.mul_le_mul_left 2 (P.slot_sum j)
  calc
    _ ≤ 4 * Fintype.card (P.Port d j) * 2 ^ j := Nat.mul_le_mul_right _ (P.count_bound k d i)
    _ ≤ _ := by linarith only [ha]

end Unification.OmegaNetworks.Assembly.Bank
end

/-! # Pinning the unused suffix of each payload slot -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Payload

open Coloring Transcript
open scoped Classical

variable {m V k : ℕ} (p : Payload m V k)

abbrev Lengths (m V k : ℕ) := Fmt.pi (fun _ : Slot (2 ^ m) V k => Format.addr (k + 1))

def used (s : Slot (2 ^ m) V k) := (p.seat.read s).elim 0 p.length

def lengths : (Lengths m V k).obj := fun s => ⟨p.used s, by
  unfold used
  cases p.seat.read s with
  | none => exact Nat.two_pow_pos _
  | some i =>
    change p.length i < 2 ^ (k + 1)
    rw [pow_succ]
    have := Nat.two_pow_pos k
    have := p.longest i
    omega⟩

def mask (x : (Lengths m V k).obj) (i : Fmt.Port m V k) := decide ((x i.1).val ≤ i.2.val)

theorem occupied (i : Fmt.Port m V k) : i ∈ Set.range p.wire ↔ i.2.val < p.used i.1 := by
  constructor
  · rintro ⟨⟨a, b⟩, rfl⟩
    change b.val < p.used (p.seat.write a)
    rw [used, (p.seat.valid _ _).mpr rfl]
    exact b.isLt
  · rcases i with ⟨i, b⟩
    intro hi
    change b.val < (p.seat.read i).elim 0 p.length at hi
    cases h : p.seat.read i with
    | none => simp [h] at hi
    | some a =>
      have ha := (p.seat.valid _ _).mp h
      subst i
      rw [h] at hi
      exact ⟨⟨a, b.val, hi⟩, rfl⟩

theorem mask_eq (i : Fmt.Port m V k) : mask p.lengths i = decide (i ∉ Set.range p.wire) := by
  apply Bool.eq_iff_iff.mpr
  simp only [mask, lengths, decide_eq_true_eq, occupied, not_lt]
  exact decide_eq_true_iff

variable {F : Type} [Field F] {u : ℕ} {L : Set (Table F)}

private theorem threshold (j w : ℕ) :
    Circuit F (.addr w) (Fmt.raw (B j)) (fun x i => decide (x.val ≤ i.val)) (2000 * 2 ^ j * (w + 1)) := by
  have h := Install.BNet.share j _ fun i => Control.threshold_one F w i.val
  apply (h.rename (.refl _) (Equiv.prodUnique _ Unit)).mono
  rw [OmegaNetworks.card_slots, wd_word]
  ring_nf
  omega

theorem mask_net (hu : 3 ≤ u) : Map F u L (Lengths m V k) (Fmt.payload m V k) mask
    (8000 * (k + 2) * (Fmt.payload m V k).width) := by
  let A := fun s : Slot (2 ^ m) V k => Fmt.raw (B s.1.val)
  have h (s : Slot (2 ^ m) V k) : Map F u L (.addr (k + 1)) (A s)
      (fun x i => decide (x.val ≤ i.val)) (8000 * (k + 2) * capacity s) := by
    refine (Map.circuit hu (threshold s.1.val (k + 1))).mono ?_
    unfold capacity
    exact le_of_eq (by ring)
  have t := Map.family h
  have eq : (∑ s : Slot (2 ^ m) V k, 8000 * (k + 2) * capacity s) =
      8000 * (k + 2) * (Fmt.payload m V k).width := by
    simp only [Fmt.payload, Format.width, Fintype.card_sigma, Fintype.card_fin, Finset.mul_sum]
  rw [eq] at t
  intro a b i j
  obtain ⟨v, hv, t⟩ := t a b i j
  refine ⟨v, hv, ?_⟩
  convert t using 1
  funext x y
  dsimp only
  congr 1
  apply propext
  constructor
  · intro he
    funext s i
    exact congrFun he ⟨s, i⟩
  · intro he
    funext ⟨s, i⟩
    exact congrFun (congrFun he s) i

end Unification.OmegaNetworks.Assembly.Payload
end

section
/-! Circuit for gathering a packet from span metadata. -/

namespace Unification.OmegaNetworks.Assembly.Intervals
open Coloring
noncomputable section

variable (F : Type) [Field F] {j h k t : ℕ}

private theorem span_bound (hk : 3 * k ≤ t) : (span k).width ≤ 2 ^ 0 * (100 + t) ^ 1 := by
  simp [span]
  omega

private theorem fixed (hk : 3 * k ≤ t) (a : B k) :
    Cheap F 0 t (span k) (.addr k) (fun _ => a) 2 :=
  Cheap.const F (span_bound hk) (by simp; omega) _

private theorem cheap_key (hk : 3 * k ≤ t) : Cheap F 0 t (span k) (.addr k) key 12 := by
  have h : k ≤ t := by omega
  have x := Cheap.id F (span_bound hk)
  have lt := (x.fst.pair x.snd.fst).comp (cheap_compare F h)
  have choose := ((x.fst.pair (fixed F hk ⊤)).pair lt).comp ((cheap_select F k).widen h)
  convert choose.mono (d := 12) (by decide) using 1
  funext v
  by_cases he : v.1 < v.2.1 <;> simp [key, he]

theorem cheap_add (h : k ≤ t) : Cheap F 0 t (.pair (.addr k) (.addr k)) (.addr k) (fun x => x.1 + x.2) 4 := by
  refine ⟨_, numeric_add F k, ?_⟩
  simp only [Format.width_pair, Format.width_addr]
  ring_nf
  omega

private theorem cheap_get (q pad : B k) (hk : 3 * k ≤ t) : Cheap F 0 t (span k) (.addr k) (get q pad) 16 := by
  have h : k ≤ t := by omega
  have hadd := cheap_add F h
  have v := Cheap.id F (span_bound hk)
  have query := fixed F hk q
  have default := fixed F hk pad
  have lower := (query.pair v.fst).comp (cheap_compare F h)
  have upper := (query.pair v.snd.fst).comp (cheap_compare F h)
  have index := (query.pair v.snd.snd).comp hadd
  have sel := (cheap_select F k).widen h
  have ptr := ((index.pair default).pair upper).comp sel
  have done := ((default.pair ptr).pair lower).comp sel
  convert done.mono (d := 16) (by decide) using 1
  funext v
  by_cases h₁ : q < v.1 <;> by_cases h₂ : q < v.2.1 <;> simp [get, h₁, h₂]

private theorem cheap_packed (q : B h → B k) (pad : B k) (hk : h + 3 * k ≤ t) :
    Cheap F h t (.vec h (span k)) (Col h k) (packed q pad) 60 := by
  have hs : 3 * k ≤ t := by omega
  have hw : (span k).width ≤ t := by simp [span]; omega
  have hb := vec_bound h (show (span k).width ≤ 100 + t by omega)
  have keys := Cheap.map _ (fun _ : B h => cheap_key F hs)
  have mask := Cheap.const F hb (vec_bound (A := .bit) (t := t) h (by simp; omega)) (fun _ => true)
  have perm := (keys.pair mask).comp ((cheap_permutation F h k).widen (show h + k ≤ t by omega))
  have read := Cheap.lookup F h t (span k) (by omega) hw
  have sorted := ((Cheap.id F hb).pair perm).comp read
  have which := (sorted.comp keys).comp (cheap_seek F q (show h + k ≤ t by omega))
  have answer := ((sorted.pair which).comp read).comp (Cheap.map _ (fun b => cheap_get F (q b) pad hs))
  exact answer.mono (by decide)

/-- The two vector heights are independent of the pointer width.
Padding reads existing rows repeatedly, so it never introduces new
intervals into a query. -/
theorem cheap (query : B h → B k) (pad : B k) :
    Cheap F (max j h) (max j h + 3 * k) (.vec j (span k)) (.vec h (.addr k)) (eval query pad) 100 := by
  let n := max j h
  let t := n + 3 * k
  have width (A : Format) (ha : A.width ≤ t) (l : ℕ) (hl : l ≤ n) :
      (Format.vec l A).width ≤ 2 ^ n * (100 + t) ^ 1 :=
    (vec_bound l (ha.trans (Nat.le_add_left _ _))).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hl))
  have hs : (span k).width ≤ t := by simp [span, t]; omega
  have hk : (Format.addr k).width ≤ t := by simp [t]; omega
  have hj : j ≤ n := le_max_left _ _
  have hh : h ≤ n := le_max_right _ _
  have prep : Cheap F n t (.vec j (span k)) (.vec n (span k)) (fun x => x ∘ shrink j) 2 :=
    Cheap.project F (width _ hs _ hj) (width _ hs _ le_rfl) (fun a => (shrink j a.1, a.2))
      (fun _ _ => rfl)
  have out : Cheap F n t (Col n k) (Col h k) (fun x => x ∘ extend hh) 2 :=
    Cheap.project F (width _ hk _ le_rfl) (width _ hk _ hh) (fun a => (extend hh a.1, a.2))
      (fun _ _ => rfl)
  exact ((prep.comp (cheap_packed F (query ∘ shrink h) pad le_rfl)).comp out).mono (by decide)

end
end Unification.OmegaNetworks.Assembly.Intervals
end

section
/-! Pointers from channel starts, span lengths and local bank addresses. -/

namespace Unification.OmegaNetworks.Assembly.Intervals
open Coloring
noncomputable section
variable {j h k t : ℕ}

/-- Metadata is (channel start, length, bank start). -/
def encode (r : (span k).obj) : (span k).obj := (r.1, r.1 + r.2.1, r.2.2 - r.1)

def pointers (query : B h → B k) (pad : B k) (x : B j → (span k).obj) :=
  eval query pad (encode ∘ x)

def covers (v : (span k).obj) (i : ℕ) := v.1.val ≤ i ∧ i < v.1.val + v.2.1.val

theorem contains_encode (v : (span k).obj) (b : B k) (h : v.1.val + v.2.1.val < 2 ^ k) :
    contains (encode v) b ↔ covers v b.val := by
  simp only [contains, encode, covers, Fin.le_def, Fin.lt_def, Fin.val_add, Nat.mod_eq_of_lt h]

theorem pointers_at (query : B h → B k) (pad : B k) (x : B j → (span k).obj)
    (hx : ∀ i, (x i).1.val + (x i).2.1.val < 2 ^ k) (b : B h) (i : B j)
    (hc : covers (x i) (query b).val)
    (hu : ∀ u v, covers (x i) v → covers (x u) v → u = i) :
    pointers query pad x b = (x i).2.2 + (query b - (x i).1) := by
  unfold pointers
  rw [eval_at query pad _ b i ((contains_encode _ _ (hx i)).mpr hc) (fun u v hi hj => by
    rw [hu _ _ ((contains_encode _ _ (hx i)).mp hi) ((contains_encode _ _ (hx u)).mp hj)])]
  change query b + ((x i).2.2 - (x i).1) = _
  abel

theorem pointers_pad (query : B h → B k) (pad : B k) (x : B j → (span k).obj)
    (hx : ∀ i, (x i).1.val + (x i).2.1.val < 2 ^ k) (b : B h)
    (hc : ∀ i, ¬ covers (x i) (query b).val) : pointers query pad x b = pad :=
  eval_pad query pad _ b (fun i hi => hc i ((contains_encode _ _ (hx i)).mp hi))

variable (F : Type) [Field F]

private abbrev Pair (k : ℕ) := Format.pair (.addr k) (.addr k)

/-- After k doublings the coefficient 2^k vanishes modulo 2^k. -/
theorem cheap_neg (k : ℕ) : Cheap F 0 k (.addr k) (.addr k) Neg.neg 16 := by
  let step (x : (Pair k).obj) := (x.1, x.2 + x.2 + x.1)
  have he (n : ℕ) (x : B k) : step^[n] (x, 0) = (x, (2 ^ n : ℕ) • x - x) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, pow_succ, mul_nsmul, two_nsmul]
      unfold step
      congr 1
      dsimp only
      abel
  have hp : (Pair k).width ≤ 2 ^ 0 * (100 + k) ^ 2 := by simp [Pair]; ring_nf; omega
  have ha : (Format.addr k).width ≤ 2 ^ 0 * (100 + k) ^ 1 := by simp
  have x := Cheap.id F hp
  have sum := cheap_add F (k := k) le_rfl
  have db := (x.snd.pair x.snd).comp sum
  have it : Cheap F 0 k (Pair k) (Pair k) step 10 :=
    (x.fst.pair ((db.pair x.fst).comp sum)).mono (by decide)
  have init := (Cheap.id F ha).pair (Cheap.const F ha ha 0)
  have run := (init.comp (it.iterate le_rfl)).snd
  convert run.mono (d := 16) (by decide) using 1
  funext x
  have hz : (2 ^ k : ℕ) • x = 0 := by simpa using (card_nsmul_eq_zero (x := x))
  change -x = (step^[k] (x, 0)).2
  rw [he, hz, zero_sub]

theorem cheap_encode (hk : 3 * k ≤ t) : Cheap F 0 t (span k) (span k) encode 24 := by
  have hv : (span k).width ≤ 2 ^ 0 * (100 + t) ^ 1 := by simp [span]; omega
  have x := Cheap.id F hv
  have h : k ≤ t := by omega
  have dest := (x.fst.pair x.snd.fst).comp (cheap_add F h)
  have neg := x.fst.comp ((cheap_neg F k).widen h)
  have bias := (x.snd.snd.pair neg).comp (cheap_add F h)
  convert (x.fst.pair (dest.pair bias)).mono (d := 24) (by decide) using 1
  funext v
  simp [encode, sub_eq_add_neg]

theorem cheap_pointers (query : B h → B k) (pad : B k) :
    Cheap F (max j h) (max j h + 3 * k) (.vec j (span k)) (.vec h (.addr k)) (pointers query pad) 101 := by
  let t := max j h + 3 * k
  have he : Cheap F (max j h) t (.vec j (span k)) (.vec j (span k)) (fun x => encode ∘ x) 24 := by
    obtain ⟨m, hm, hb⟩ := Cheap.map _ fun _ : B j => cheap_encode F (show 3 * k ≤ t by omega)
    exact ⟨m, hm, hb.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (le_max_left _ _)))⟩
  exact he.comp (cheap F query pad)

end
end Unification.OmegaNetworks.Assembly.Intervals
end

/-! A sparse edge list determines the global peer permutation. -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly
open Coloring

namespace Peers

variable {p q : ℕ}

abbrev row (q : ℕ) := Format.pair .bit (.pair (.addr q) (.addr q))

def interval (v : (row q).obj) : (Intervals.span q).obj :=
  (v.2.1, if v.1 then 1 else 0, v.2.2)

def eval (x : B p → (row q).obj) (i : B q) : B q :=
  let j := Intervals.pointers id ⊤ (interval ∘ x) i
  if j < ⊤ then j else i

private theorem one_val {v : B q} (h : v < ⊤) : (1 : B q).val = 1 := by
  change (1 : ℕ) % 2 ^ q = 1
  apply Nat.mod_eq_of_lt
  have h₁ := (⊤ : B q).isLt
  change v.val < (⊤ : B q).val at h
  omega

theorem eval_eq (x : B p → (row q).obj) (f : B q → B q)
    (h : ∀ j, (x j).1 = true → (x j).2.1 < ⊤ ∧ (x j).2.2 < ⊤ ∧ f (x j).2.1 = (x j).2.2)
    (ha : ∀ i, f i ≠ i → ∃ j, (x j).1 = true ∧ (x j).2.1 = i) : eval x = f := by
  let y := interval ∘ x
  have fits (j : B p) : (y j).1.val + (y j).2.1.val < 2 ^ q := by
    by_cases hj : (x j).1 = true
    · have hlt := (h j hj).1
      simp only [y, Function.comp_apply, interval, ite_eq_left hj, one_val hlt]
      exact (Nat.succ_le_of_lt hlt).trans_lt (⊤ : B q).isLt
    · simp [y, interval, hj]
  have hit (j : B p) (i : B q) :
      Intervals.contains (Intervals.encode (y j)) i ↔ (x j).1 = true ∧ (x j).2.1 = i := by
    rw [Intervals.contains_encode _ _ (fits j)]
    by_cases hj : (x j).1 = true
    · simp only [Intervals.covers, y, Function.comp_apply, interval, hj, ↓reduceIte, one_val (h j hj).1,
        true_and, Fin.ext_iff]
      omega
    · simp [Intervals.covers, y, interval, hj]
  funext i
  change (if Intervals.pointers id ⊤ y i < ⊤ then Intervals.pointers id ⊤ y i else i) = f i
  by_cases hh : ∃ j, (x j).1 = true ∧ (x j).2.1 = i
  · obtain ⟨j, hj, rfl⟩ := hh
    have hv := h j hj
    have he : Intervals.pointers id ⊤ y (x j).2.1 = (x j).2.2 := by
      unfold Intervals.pointers
      rw [Intervals.eval_at _ _ _ _ j ((hit _ _).mpr ⟨hj, rfl⟩) (fun a b h₁ h₂ => by
        obtain ⟨_, he⟩ := (hit j b).mp h₁
        obtain ⟨h', he'⟩ := (hit a b).mp h₂
        have heq := he'.trans he.symm
        have ho := (h a h').2.2.symm.trans ((congrArg f heq).trans hv.2.2)
        have e : x a = x j := Prod.ext (h'.trans hj.symm) (Prod.ext heq ho)
        simp [y, e])]
      change _ + ((x j).2.2 - (x j).2.1) = _
      simp
    rw [he, ite_eq_left hv.2.1, hv.2.2]
  · have he : Intervals.pointers id ⊤ y i = ⊤ :=
      Intervals.eval_pad _ _ _ _ (fun j hj => hh ⟨j, (hit _ _).mp hj⟩)
    rw [he, ite_eq_right (lt_irrefl _)]
    exact (not_not.mp (mt (ha i) hh)).symm

end Peers

namespace Bank
variable {A D : Format} {P : Bank A D} {k d : ℕ} (i : P.Level k d)

theorem index_lt_top (v : P.Port d i.1.val) : P.index k d i v < ⊤ := by
  change (Fintype.equivFin _ v).val < 2 ^ (P.count k d i) - 1
  have h := Nat.le_pow_clog (by decide : 1 < 2) (Fintype.card (P.Port d i.1.val) + 1)
  exact (Fintype.equivFin _ v).isLt.trans_le (by unfold count; omega)

namespace Links
variable (L : P.Links k d) (i : P.Level k d)

def peerRow (a : L.At i × Bool) : (Peers.row (P.count k d i)).obj :=
  (true, P.index k d i (L.location i a), P.index k d i (L.location i (L.opposite i a)))

theorem peers_correct {p : ℕ} (x : B p → (Peers.row (P.count k d i)).obj)
    (ok : ∀ j, (x j).1 = true → ∃ a, x j = L.peerRow i a)
    (cover : ∀ a, ∃ j, x j = L.peerRow i a) : Peers.eval x = L.plan.control.2.1 i := by
  classical
  let f := P.index k d i
  let g := L.location i
  let t := L.opposite i
  change Peers.eval x = ⇑((t.viaEmbedding g).viaEmbedding f)
  apply Peers.eval_eq
  · intro j hj
    obtain ⟨a, he⟩ := ok j hj
    rw [he]
    refine ⟨index_lt_top _ _, index_lt_top _ _, ?_⟩
    change (t.viaEmbedding g).viaEmbedding f (f (g a)) = f (g (t a))
    rw [Equiv.Perm.viaEmbedding_apply, Equiv.Perm.viaEmbedding_apply]
  · intro b hb
    by_cases hf : b ∈ Set.range f
    · obtain ⟨a, rfl⟩ := hf
      by_cases hg : a ∈ Set.range g
      · obtain ⟨e, rfl⟩ := hg
        obtain ⟨j, hj⟩ := cover e
        exact ⟨j, by rw [hj]; rfl, by rw [hj]; rfl⟩
      · exact (hb (by rw [Equiv.Perm.viaEmbedding_apply,
          Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ hg])).elim
    · exact (hb (Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ hf)).elim

end Links
end Bank
end Unification.OmegaNetworks.Assembly
end

/-! Expand compact interval metadata only at the local channel endpoints. -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Channels
open Coloring
open scoped Classical

variable {A D : Format} (S : Channels A D) (n : S.I → ℕ)

private abbrev Global := Format.pair (Fmt.pi (fun k => Perm (S.count k))) (Fmt.raw D.pins)

abbrev shortControl : Format :=
  .pair (Fmt.pi (fun i => .vec (n i) (Intervals.span (S.localWidth i)))) S.Global

def expandControl (query : ∀ i, B (S.localWidth i) → B (S.localWidth i))
    (pad : ∀ i, B (S.localWidth i)) (x : (S.shortControl n).obj) : S.control.obj :=
  (fun i => Intervals.pointers (query i) (pad i) (x.1 i), x.2)

def pointerCost (j k : ℕ) := 4 * (2 ^ max j k * (100 + (max j k + 3 * k)) ^ 101)

def expandCost := (∑ i, pointerCost (n i) (S.localWidth i)) + 4 * S.Global.width

theorem expand_control {F : Type} [Field F] {u : ℕ} {L : Set (Table F)} (hu : 3 ≤ u)
    (query : ∀ i, B (S.localWidth i) → B (S.localWidth i)) (pad : ∀ i, B (S.localWidth i)) :
    Map F u L (S.shortControl n) S.control (S.expandControl n query pad) (S.expandCost n) := by
  have h (i : S.I) : Map F u L (.vec (n i) (Intervals.span (S.localWidth i))) (Perm (S.localWidth i))
      (Intervals.pointers (query i) (pad i)) (pointerCost (n i) (S.localWidth i)) := by
    obtain ⟨m, hm, hb⟩ := Intervals.cheap_pointers F (j := n i) (query i) (pad i)
    exact (Map.circuit hu hm).mono (Nat.mul_le_mul_left _ (by omega))
  exact (Map.family h).par (Map.circuit hu (Circuit.id F S.Global))

theorem expand_bound {j k : ℕ} (hj : ∀ i, n i ≤ j) (hk : ∀ i, S.localWidth i ≤ k) :
    S.expandCost n ≤ 4 * ((Fintype.card S.I * 2 ^ j + ∑ i, 2 ^ S.localWidth i) *
      (100 + j + 4 * k) ^ 101 + (∑ i, 2 ^ S.count i * S.count i) + D.width) := by
  have hh (i : S.I) : pointerCost (n i) (S.localWidth i) ≤
      4 * ((2 ^ j + 2 ^ S.localWidth i) * (100 + j + 4 * k) ^ 101) := by
    have hu : 2 ^ max (n i) (S.localWidth i) ≤ 2 ^ j + 2 ^ S.localWidth i := by
      rw [max_def]
      split
      · exact Nat.le_add_left _ _
      · exact (Nat.pow_le_pow_right (by decide) (hj i)).trans (Nat.le_add_right _ _)
    have hx : 100 + (max (n i) (S.localWidth i) + 3 * S.localWidth i) ≤ 100 + j + 4 * k := by
      have := hj i
      have := hk i
      omega
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hu (Nat.pow_le_pow_left hx _))
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hh i)
  simp only [← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, smul_eq_mul] at ht
  unfold expandCost
  rw [show S.Global.width = (∑ i, 2 ^ S.count i * S.count i) + D.width by simp [Global]]
  omega

end Unification.OmegaNetworks.Assembly.Channels
end

/-!
# Encoding active gathers by disjoint runs

A run specifies its first position in the packed lane, length and
first bank address. No condition is needed on unused ports, whose
permutation is the identity.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Bank

open Coloring
open scoped Classical

variable {A D : Format} {P : Bank A D} {k d : ℕ}

private theorem Plan.pointer_eq (p : P.Plan k d) (i : P.Level k d) (e : P.Port d i.1.val)
    (b : B i.1.val) :
    p.control.1 ⟨i, e.1⟩ (P.bitIndex k d ⟨i, e.1⟩ (e.2, b)) = encode (p.pointer i e b) := by
  unfold Plan.control
  dsimp only
  rw [(P.bitIndex k d ⟨i, e.1⟩).injective.extend_apply]

namespace Links
variable (M : P.Links k d)


def vector (i : P.Level k d) (e : M.At i × Bool) : P.Endpoint k d := ⟨i, (M.location i e).1⟩

def offset (i : P.Level k d) (e : M.At i × Bool) (b : B i.1.val) :=
  P.bitIndex k d (M.vector i e) ((M.location i e).2, b)

theorem offset_val (i : P.Level k d) (e : M.At i × Bool) (b : B i.1.val) :
    (M.offset i e b).val = b.val + 2 ^ i.1.val * (M.location i e).2.val := rfl

/-- Equality of commands where they are actually read. -/
structure Represents (q : (P.channels k d).control.obj) : Prop where
  peer : q.2.1 = M.plan.control.2.1
  mask : q.2.2 = M.pad
  reads : ∀ i e b, q.1 (M.vector i e) (M.offset i e b) =
    encode (M.plan.pointer i (M.location i e) b)

private theorem Represents.atPort {q : (P.channels k d).control.obj} (hq : M.Represents q)
    (i : P.Level k d) (e : M.At i × Bool) (b : B i.1.val) :
    (P.channels k d).atPort q i (P.index k d i (M.location i e)) b =
      (P.channels k d).atPort M.plan.control i (P.index k d i (M.location i e)) b := by
  have ht : (P.channels k d).tap i (P.index k d i (M.location i e)) b =
      some ⟨M.vector i e, M.offset i e b⟩ := by
    unfold channels
    dsimp only
    exact (P.index k d i).injective.extend_apply _ _ _
  have hr : q.1 (M.vector i e) (M.offset i e b) =
      M.plan.control.1 (M.vector i e) (M.offset i e b) :=
    (hq.reads i e b).trans (M.plan.pointer_eq i (M.location i e) b).symm
  unfold Channels.atPort
  rw [ht, Option.bind_some, Option.bind_some]
  exact congrArg ((P.channels k d).bank (M.vector i e)) hr

theorem Represents.carries {q : (P.channels k d).control.obj} (hq : M.Represents q)
    (x : A.obj) (y : D.obj) : (P.channels k d).Carries q x y ↔ M.Matches x y := by
  let S := P.channels k d
  let a := M.plan.control
  have he (i : P.Level k d) (j : B (P.count k d i)) (b : B i.1.val) :
      Channels.value x y (S.atPort q i j b) = Channels.value x y (S.atPort q i (a.2.1 i j) b) ↔
      Channels.value x y (S.atPort a i j b) = Channels.value x y (S.atPort a i (a.2.1 i j) b) := by
    by_cases h₁ : j ∈ Set.range (P.index k d i)
    swap
    · rw [show a.2.1 i j = j from Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ h₁]
      simp
    obtain ⟨t, rfl⟩ := h₁
    rw [show a.2.1 i (P.index k d i t) = P.index k d i (M.plan.peer i t) from
      Equiv.Perm.viaEmbedding_apply _ _ _]
    by_cases h₂ : t ∈ Set.range (M.location i)
    swap
    · rw [show M.plan.peer i t = t from Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ h₂]
      simp
    obtain ⟨⟨e, c⟩, rfl⟩ := h₂
    rw [M.peer_at, Represents.atPort M hq i (e, c) b, Represents.atPort M hq i (e, !c) b]
  rw [← M.carries]
  unfold Channels.Carries
  rw [hq.peer, hq.mask]
  exact and_congr Iff.rfl (forall_congr' fun i =>
    and_congr Iff.rfl (forall_congr' fun j => forall_congr' fun b => he i j b))

end Links
end Unification.OmegaNetworks.Assembly.Bank
end

/-! # Expanding a description by contiguous intervals -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Bank
open Coloring
open scoped Classical

variable {A D : Format} (P : Bank A D) (k d : ℕ) (n : P.Endpoint k d → ℕ)

abbrev intervals := Fmt.pi (fun i => .vec (n i) (Intervals.span (P.localWidth k d i)))

def sentinel (i : P.Endpoint k d) : B (P.localWidth k d i) := encode none

variable {P k d} (M : P.Links k d) (x : (P.intervals k d n).obj)

namespace Links

/-- Span starts are measured from the start of the whole packed
buffer. The first bit of lane `i` in a level-`j` buffer is at
`i*2^j`. -/
structure Runs : Prop where
  fits : ∀ i u, (x i u).1.val + (x i u).2.1.val < 2 ^ (P.localWidth k d i)
  disjoint : ∀ i a b t, Intervals.covers (x i a) t → Intervals.covers (x i b) t → b = a
  live : ∀ i (e : M.At i × Bool) (b : B i.1.val) (h : b.val < M.length e.1.val),
    let r := M.vector i e
    let t := (M.offset i e b).val
    ∃ v, Intervals.covers (x r v) t ∧
      (x r v).2.2.val + (t - (x r v).1.val) = (M.pointer e.1.val e.2 ⟨b.val, h⟩).val
  gap : ∀ i (e : M.At i × Bool) (b : B i.1.val), M.length e.1.val ≤ b.val →
    ∀ v, ¬Intervals.covers (x (M.vector i e) v) (M.offset i e b).val

theorem Runs.read (h : M.Runs n x) (i : P.Level k d) (e : M.At i × Bool) (b : B i.1.val) :
    Intervals.pointers id (P.sentinel k d (M.vector i e)) (x (M.vector i e)) (M.offset i e b)
      = encode (M.plan.pointer i (M.location i e) b) := by
  apply Fin.ext
  rw [M.pointer_at]
  let r := M.vector i e
  let t := M.offset i e b
  split
  · rename_i hb
    obtain ⟨v, hv, he⟩ := h.live i e b hb
    have ht := Intervals.pointers_at id (P.sentinel k d r) (x r) (h.fits r) t v hv (h.disjoint r v)
    change (Intervals.pointers id (P.sentinel k d r) (x r) t).val = _
    rw [ht, id_eq, Fin.val_add, Fin.sub_val_of_le (show (x r v).1 ≤ t from hv.1)]
    change (x r v).2.2.val + (t.val - (x r v).1.val) = _ at he
    rw [he]
    exact Nat.mod_eq_of_lt ((M.pointer _ _ _).isLt.trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)))
  · rename_i hb
    have ht := Intervals.pointers_pad id (P.sentinel k d r) (x r) (h.fits r) t
      (h.gap i e b (Nat.le_of_not_gt hb))
    exact congrArg Fin.val ht

theorem Runs.represents (h : M.Runs n x) :
    M.Represents ((P.channels k d).expandControl n (fun _ => id) (P.sentinel k d)
      (x, M.plan.control.2)) := by
  refine ⟨rfl, rfl, fun i e b => ?_⟩
  exact Runs.read n M x h i e b

end Links
end Unification.OmegaNetworks.Assembly.Bank
end

/-!
# Changing the station number of the exterior

At a host, all exterior bits use a common station number. Changing
this number preserves their order by block, span and bit offset.
Thus the same physical payload can be used before and after the cut.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Scheme.Presentation
open Coloring
open scoped Classical

variable {F : Type} [Field F] {S U : Scheme F} {x : S.format.obj} {y : U.format.obj}
  {a b : Wire} {G H : Diagram F a b} (p : S.Presentation x G) (q : U.Presentation y H)
  {V k : ℕ}

structure Retag : Prop where
  m : U.m = S.m
  owner : ∀ i, (U.owner y (q.boundary i)).val = (S.owner x (p.boundary i)).val
  block : ∀ i, (q.boundary i).val.1.1.2.1.val = (p.boundary i).val.1.1.2.1.val
  span : ∀ i, (q.boundary i).val.1.2.val = (p.boundary i).val.1.2.val
  offset : ∀ i, (q.boundary i).val.2.val = (p.boundary i).val.2.val
  left : ∀ i j, (p.boundary i).val.1.1.2.2 = (p.boundary j).val.1.1.2.2
  right : ∀ i j, (q.boundary i).val.1.1.2.2 = (q.boundary j).val.1.1.2.2

namespace Retag
variable {p q} (t : Retag p q)

private abbrev names := finCongr (congrArg (fun v => 2 ^ v) t.m)

theorem load (v : B U.m) : U.load y v = S.load x (names t v) := by
  let e := q.boundary.symm.trans p.boundary
  have same (j : U.exposed y) : U.owner y j = v ↔ S.owner x (e j) = t.names v := by
    have eq := t.owner (q.boundary.symm j)
    simp only [Equiv.apply_symm_apply] at eq
    simp only [Fin.ext_iff]
    exact iff_of_eq (congrArg (· = v.val) eq)
  exact Fintype.card_congr (e.subtypeEquiv same)

include t in
theorem fits (h : S.Fits x V k) : U.Fits y V k := by
  refine ⟨?_, fun v => (t.load v).le.trans (h.2 _)⟩
  simpa only [t.load, (t.names).sum_comp (fun v => max 1 (S.load x v))] using h.1

omit [Field F] in
private theorem precedes (f : S.Fits x V k) (i j : S.exposed x) (hs : S.owner x i = S.owner x j)
    (h : S.spanIndex i.val.1 < S.spanIndex j.val.1) :
    (S.index x f i).2.val < (S.index x f j).2.val := by
  have small (u : S.exposed x) : u.val.2.val < S.extent x (S.owner x u) (S.spanIndex u.val.1) := by
    simp [Scheme.extent, Scheme.owner, u.property]
  have hi := small i
  rw [hs] at hi
  rw [S.index_val, S.index_val, hs]
  exact Routing.offset_lt (S.extent x (S.owner x j)) Fin.val
    (u := ⟨_, ⟨_, hi⟩⟩) (z := ⟨_, ⟨_, small j⟩⟩) h

omit [Field F] in
private theorem index_order (f : S.Fits x V k) (i j : S.exposed x) (hs : S.owner x i = S.owner x j) :
    (S.index x f i).2.val < (S.index x f j).2.val ↔
      S.spanIndex i.val.1 < S.spanIndex j.val.1 ∨
        S.spanIndex i.val.1 = S.spanIndex j.val.1 ∧ i.val.2.val < j.val.2.val := by
  rcases lt_trichotomy (S.spanIndex i.val.1) (S.spanIndex j.val.1) with h | h | h
  · exact iff_of_true (precedes f i j hs h) (.inl h)
  · simp [S.index_val, hs, h]
  · exact iff_of_false (precedes f j i hs.symm h).not_gt
      (fun hh => hh.elim h.not_gt (fun h' => h.ne' h'.1))

omit [Field F] in
private theorem span_order (i j : S.Span) (he : i.1.2.2 = j.1.2.2) :
    S.spanIndex i < S.spanIndex j ↔ i.1.2.1.val < j.1.2.1.val ∨
      (i.1.2.1.val = j.1.2.1.val ∧ i.2.val < j.2.val) := by
  change (Match.rowIndex _ _).symm ((Match.rowIndex S.h S.k).symm i.1.2, i.2) <
    (Match.rowIndex _ _).symm ((Match.rowIndex S.h S.k).symm j.1.2, j.2) ↔ _
  rw [rowIndex_lt, rowIndex_lt, (Match.rowIndex S.h S.k).symm.injective.eq_iff, Prod.ext_iff, he]
  simp only [lt_self_iff_false, and_false, or_false, and_true, Fin.lt_def, Fin.ext_iff]

include t in
theorem order (f : S.Fits x V k) (g : U.Fits y V k) (i j : slots a ⊕ slots b)
    (hh : S.owner x (p.boundary i) = S.owner x (p.boundary j)) :
    (U.index y g (q.boundary i)).2.val < (U.index y g (q.boundary j)).2.val ↔
      (S.index x f (p.boundary i)).2.val < (S.index x f (p.boundary j)).2.val := by
  have hv : U.owner y (q.boundary i) = U.owner y (q.boundary j) :=
    Fin.ext (by rw [t.owner, t.owner, hh])
  have hf (u v) : U.spanIndex (q.boundary u).val.1 < U.spanIndex (q.boundary v).val.1 ↔
      S.spanIndex (p.boundary u).val.1 < S.spanIndex (p.boundary v).val.1 := by
    rw [span_order _ _ (t.right ..), span_order _ _ (t.left ..), t.block, t.block, t.span, t.span]
  have he : U.spanIndex (q.boundary i).val.1 = U.spanIndex (q.boundary j).val.1 ↔
      S.spanIndex (p.boundary i).val.1 = S.spanIndex (p.boundary j).val.1 := by
    simp only [le_antisymm_iff, ← not_lt, hf]
  rw [index_order g _ _ hv, index_order f _ _ hh, hf, he, t.offset, t.offset]

end Retag
end Unification.OmegaNetworks.Assembly.Scheme.Presentation
end

/-! # Uniqueness of the order-preserving enumeration in a payload bank -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly
open Coloring

variable {m n V k : ℕ} {I : Type}

private theorem same_order (P : Payload m V k) (f g : I ≃ P.Bit)
    (host : ∀ i, (g i).1.val = (f i).1.val)
    (order : ∀ i j, (f i).1 = (f j).1 → (f i).2.val < (f j).2.val → (g i).2.val < (g j).2.val) :
    g = f := by
  have first (i) := Fin.ext (host i)
  have eq (v : B m) (i : Fin (P.length v)) :
      g (f.symm ⟨v, i⟩) = ⟨v, i⟩ := by
    have hv (j : Fin (P.length v)) : (g (f.symm ⟨v, j⟩)).1 = v :=
      (first _).trans (congrArg Sigma.fst (f.apply_symm_apply _))
    let perm (j : Fin (P.length v)) : Fin (P.length v) :=
      (g (f.symm ⟨v, j⟩)).2.cast (congrArg _ (hv j))
    have mono : StrictMono perm := by
      intro i j hij
      exact order _ _ (by rw [f.apply_symm_apply, f.apply_symm_apply])
        (by rw [f.apply_symm_apply, f.apply_symm_apply]; exact hij)
    exact Sigma.ext (hv i) ((Fin.heq_ext_iff (congrArg P.length (hv i))).mpr
      (congrArg Fin.val (congrFun mono.eq_id i)))
  exact Equiv.ext fun i => by simpa using eq (f i).1 (f i).2

private theorem same_bank (P : Payload m V k) (Q : Payload n V k) (hm : n = m)
    (length : ∀ v, Q.length v = P.length (finCongr (congrArg (fun t => 2 ^ t) hm) v))
    (f : I ≃ P.Bit) (g : I ≃ Q.Bit)
    (host : ∀ i, (g i).1.val = (f i).1.val)
    (order : ∀ i j, (f i).1 = (f j).1 → (f i).2.val < (f j).2.val → (g i).2.val < (g j).2.val)
    (s : P.Bit → Bool) (t : Q.Bit → Bool) (read : ∀ i, t (g i) = s (f i)) :
    HEq (Q.store t) (P.store s) := by
  subst n
  have he : Q.length = P.length := funext length
  have h : Q = P := by cases Q; cases P; cases he; rfl
  subst Q
  have hf := same_order P f g host order
  subst g
  have ht : t = s := by
    funext j
    obtain ⟨i, rfl⟩ := f.surjective j
    exact read i
  rw [ht]

namespace Scheme.Presentation.Retag
variable {F : Type} [Field F] {S U : Scheme F} {x : S.format.obj} {y : U.format.obj}
  {a b : Wire} {G H : Diagram F a b} {p : S.Presentation x G} {q : U.Presentation y H}
  (t : Retag p q)

theorem store (h : S.Fits x V k) (i : Val a) (j : Val b) :
    HEq (U.store y (t.fits h) (q.exterior i j)) (S.store x h (p.exterior i j)) := by
  refine same_bank (S.payload x h) (U.payload y (t.fits h)) t.m t.load
    (p.boundary.trans (S.index x h)) (q.boundary.trans (U.index y (t.fits h))) t.owner
    (fun i j he => (t.order h (t.fits h) i j he).mpr) _ _ ?_
  intro u
  simp only [Equiv.trans_apply, Function.comp_apply, Equiv.symm_apply_apply, exterior_boundary]

end Scheme.Presentation.Retag
end Unification.OmegaNetworks.Assembly
end

/-! Expand sparse peers as singleton intervals. -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Peers

open Coloring
variable (F : Type) [Field F] {q t : ℕ}

private theorem prepare (hq : q ≤ t) :
    Cheap F 0 t (row q) (Intervals.span q) interval 12 := by
  have hi : (row q).width ≤ 2 ^ 0 * (100 + t) ^ 2 := by simp [row]; ring_nf; omega
  have hw : (Format.addr q).width ≤ 2 ^ 0 * (100 + t) ^ 2 := by simp; ring_nf; omega
  have x := Cheap.id F hi
  have u := ((Cheap.const F hi hw 1).pair (Cheap.const F hi hw 0)).pair x.fst
  have len := u.comp ((cheap_select F q).widen hq)
  exact (x.snd.fst.pair (len.pair x.snd.snd)).mono (by decide)

private theorem restore (hq : q ≤ t) (i : B q) :
    Cheap F 0 t (.addr q) (.addr q) (fun x => if x < ⊤ then x else i) 12 := by
  have hw : (Format.addr q).width ≤ 2 ^ 0 * (100 + t) ^ 1 := by simp; omega
  have x := Cheap.id F hw
  have lt := (x.pair (Cheap.const F hw hw ⊤)).comp (Intervals.cheap_compare F hq)
  have y := ((x.pair (Cheap.const F hw hw i)).pair lt).comp ((cheap_select F q).widen hq)
  convert y.mono (d := 12) (by decide) using 1
  funext x
  by_cases h : x < ⊤ <;> simp [h]

theorem lift {A D : Format} {f : A.obj → D.obj} {h k c : ℕ}
    (v : Cheap F h t A D f c) (hk : h ≤ k) : Cheap F k t A D f c := by
  obtain ⟨m, hm, h⟩ := v
  exact ⟨m, hm, h.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hk))⟩

theorem cheap (p q : ℕ) :
    Cheap F (max p q) (max p q + 3 * q) (.vec p (row q)) (Perm q) eval 110 := by
  have hq : q ≤ max p q + 3 * q := by omega
  have a := lift F (Cheap.map _ (fun _ : B p => prepare F hq)) (le_max_left p q)
  have b := Intervals.cheap_pointers F (j := p) (h := q) id ⊤
  have c := lift F (Cheap.map _ (restore F hq)) (le_max_right p q)
  exact ((a.comp b).comp c).mono (by decide)

end Unification.OmegaNetworks.Assembly.Peers
end

/-! Reading physical port addresses from fixed slot-and-lane lookup tables. -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly
open Coloring

namespace Peers
variable (F : Type) [Field F]

private theorem full_table (R : Format) {p q t : ℕ} (hr : R.width = p) (hp : p ≤ t) (hq : q ≤ t)
    (v : R.obj → B q) :
    Cheap F p t (.vec p R) (.vec p (.addr q)) (fun x => v ∘ x) 10 := by
  subst p
  have hi := Intervals.vec_bound R.width (show R.width ≤ 100 + t by omega)
  have ht := Cheap.const F hi (column_width R.width hq) (v ∘ R.serial.symm)
  have read := (ht.pair (cheap_keys R F R.width hp)).comp (Cheap.lookup F R.width t (.addr q) hp
    (by simpa using hq))
  convert read.mono (d := 10) (by decide) using 1
  funext x j
  simp [Format.keys]

theorem cheap_table (p : ℕ) (R : Format) {q : ℕ} (v : R.obj → B q) :
    Cheap F (max p R.width) (max p R.width + q + 1) (.vec p R) (.vec p (.addr q)) (fun x => v ∘ x) 20 := by
  let n := max p R.width
  let t := n + q + 1
  let K := Format.pair R (.addr (n - R.width))
  have hk : K.width = n := by simp [K, n]
  have hp : p ≤ n := le_max_left _ _
  have width (A : Format) (ha : A.width ≤ t) (l : ℕ) (hl : l ≤ n) :
      (Format.vec l A).width ≤ 2 ^ n * (100 + t) ^ 1 :=
    (Intervals.vec_bound l (ha.trans (Nat.le_add_left _ _))).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hl))
  have hr : R.width ≤ t := by omega
  have hq : (Format.addr q).width ≤ t := by simp [t]; omega
  have pad : Cheap F n t (.vec p R) (.vec n R) (fun x => x ∘ Intervals.shrink p) 2 :=
    Cheap.project F (width _ hr p hp) (width _ hr n le_rfl) (fun i => (Intervals.shrink p i.1, i.2))
      (fun _ _ => rfl)
  have zeros := Cheap.const F (width _ hr p hp)
    (column_width n (show n - R.width ≤ t by omega)) (fun _ => 0)
  have read := full_table F K hk (show n ≤ t by omega) (show q ≤ t by omega) (fun z => v z.1)
  have out : Cheap F n t (.vec n (.addr q)) (.vec p (.addr q))
      (fun x => x ∘ Intervals.extend hp) 2 :=
    Cheap.project F (width _ hq n le_rfl) (width _ hq p hp) (fun i => (Intervals.extend hp i.1, i.2))
      (fun _ _ => rfl)
  convert (((pad.pair zeros).zip.comp read).comp out).mono (d := 20) (by decide) using 1
  funext x i
  simp only [Function.comp_apply, Intervals.shrink_extend]

end Peers

namespace Bank
variable {A D : Format} (P : Bank A D) {k d h q : ℕ} (i : P.Level k d)
  (host : P.Slot ↪ B h) (hd : d ≤ 2 ^ q)

abbrev pairCode (h q : ℕ) := Format.pair (.addr h) (.addr q)

def codePort : P.Port d i.1.val ↪ (pairCode h q).obj where
  toFun e := (host e.1.val, e.2.castLE ((min_le_left _ _).trans hd))
  inj' := by
    rintro ⟨s, v⟩ ⟨t, w⟩ he
    have h : s = t := Subtype.ext (host.injective (congrArg Prod.fst he))
    subst t
    have h : v = w := Fin.ext (congrArg (fun x => x.2.val) he)
    rw [h]

def portTable : (pairCode h q).obj → B (P.count k d i) :=
  Function.extend (P.codePort i host hd) (P.index k d i) (fun _ => ⊤)

theorem portTable_at (e : P.Port d i.1.val) :
    P.portTable i host hd (P.codePort i host hd e) = P.index k d i e :=
  (P.codePort i host hd).injective.extend_apply _ _ _

end Bank
end Unification.OmegaNetworks.Assembly
end

section
/-! Truncate or zero-extend little-endian addresses. -/

namespace Unification.OmegaNetworks.Assembly.Intervals
open Coloring

private def resize : (n m : ℕ) → Val (word n) → Val (word m)
  | 0, m, _ => Lookup.bits m 0
  | _ + 1, 0, _ => ()
  | n + 1, m + 1, x => (x.1, resize n m x.2)

private theorem resize_value (n m : ℕ) (x : Val (word n)) :
    Lookup.value m (resize n m x) = Lookup.value n x % 2 ^ m := by
  induction n generalizing m with
  | zero => simp [resize, Lookup.value_bits, Lookup.value]
  | succ n ih =>
    cases m with
    | zero => simp [Lookup.value, Nat.mod_one]
    | succ m =>
      have hh := Nat.mod_add_div (Lookup.value n x.2) (2 ^ m)
      rw [← ih] at hh
      have e : Lookup.value (n + 1) x = Lookup.value (m + 1) (resize (n + 1) (m + 1) x) +
          2 ^ (m + 1) * (Lookup.value n x.2 / 2 ^ m) := by
        change x.1.toNat + 2 * Lookup.value n x.2 =
          x.1.toNat + 2 * Lookup.value m (resize n m x.2) + _
        rw [pow_succ']
        nlinarith only [hh]
      rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Control.value_lt _ _)]

variable (F : Type) [Field F]

private theorem resize_net (n m : ℕ) : DNet F (word n) (word m) (resize n m) (n + m) := by
  induction n generalizing m with
  | zero => simpa [resize] using Lookup.const_net F (word m) (Lookup.bits m 0)
  | succ n ih =>
    cases m with
    | zero => have h := DNet.discard F (word (n + 1)); rw [wd_word] at h; exact h
    | succ m => exact ((DNet.id F .bit).par (ih m)).mono (by simp [wd]; omega)

theorem cheap_shrink {n m t : ℕ} (hn : n ≤ t) (hm : m ≤ t) :
    Cheap F 0 t (.addr n) (.addr m) (shrink m) 2 := by
  refine ⟨n + m, ?_, by simp; ring_nf; omega⟩
  apply Circuit.of_dnet (.refl _) (.refl _) (resize_net F n m)
  intro x
  simp only [Equiv.coe_refl, Function.comp_id]
  rw [decode_addr, ← code_addr]
  congr 1
  exact Fin.ext (resize_value n m x)

end Unification.OmegaNetworks.Assembly.Intervals
end

/-! Read both endpoints in the port table, then expand each dyadic level in parallel. -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly
open Coloring

namespace Peers
variable {p q : ℕ}

abbrev desc (R : Format) := Format.pair .bit (.pair R R)

def indexRow {R : Format} (v : R.obj → B q) (x : (desc R).obj) : (row q).obj :=
  (x.1, v x.2.1, v x.2.2)

def decode {R : Format} (v : R.obj → B q) (x : B p → (desc R).obj) := eval (indexRow v ∘ x)

def height (p q : ℕ) (R : Format) := max p (max q R.width)
def width (p q : ℕ) (R : Format) := height p q R + 3 * q + 1

theorem zipper (F : Type) [Field F] (p : ℕ) {n t : ℕ} (hp : p ≤ n)
    (A D : Format) (h : A.width + D.width ≤ (100 + t) ^ 2) :
    Cheap F n t (.pair (.vec p A) (.vec p D)) (.vec p (.pair A D))
      (fun x i => (x.1 i, x.2 i)) 4 := by
  have hw : (Format.pair (.vec p A) (.vec p D)).width ≤ 2 ^ p * (100 + t) ^ 2 := by
    rw [Format.width_pair, Format.width_vec, Format.width_vec, ← mul_add]
    exact Nat.mul_le_mul_left _ h
  exact lift F (Cheap.id F hw).zip hp

private theorem index_rows (F : Type) [Field F] (p : ℕ) (R : Format) (v : R.obj → B q) :
    ∀ (n t : ℕ), p ≤ n → max p R.width ≤ n → max p R.width + q + 1 ≤ t →
    Cheap F n t (.vec p (desc R)) (.vec p (row q)) (fun x => indexRow v ∘ x) 25 := by
  intro n t hp hv hu
  have hr : R.width ≤ t := by omega
  have hd : (desc R).width ≤ 2 ^ 0 * (100 + t) ^ 2 := by simp [desc]; ring_nf; omega
  have h := Cheap.id F hd
  have flag₀ := Cheap.map (h := p) (A := desc R) (D := .bit) (fun _ z => z.1) (fun _ => h.fst)
  have src₀ := Cheap.map (h := p) (A := desc R) (D := R) (fun _ z => z.2.1) (fun _ => h.snd.fst)
  have dst₀ := Cheap.map (h := p) (A := desc R) (D := R) (fun _ z => z.2.2) (fun _ => h.snd.snd)
  have tab := (lift F (cheap_table F p R v) hv).widen hu
  have src := (lift F src₀ hp).comp tab
  have dst := (lift F dst₀ hp).comp tab
  have hq : q ≤ t := by omega
  have both := (src.pair dst).comp (zipper F p (t := t) hp (.addr q) (.addr q)
    (by simp; ring_nf; omega))
  have rows := ((lift F flag₀ hp).pair both).comp (zipper F p (t := t) hp .bit
    (.pair (.addr q) (.addr q)) (by simp; ring_nf; omega))
  have result := rows.mono (d := 25) (by decide)
  exact result

theorem cheap_decode (F : Type) [Field F] (p : ℕ) (R : Format) (v : R.obj → B q) :
    Cheap F (height p q R) (width p q R) (.vec p (desc R)) (Perm q) (decode v) 111 := by
  let n := height p q R
  let t := width p q R
  have hq : max p q ≤ n := by unfold n height; omega
  have rows := index_rows F p R v n t (le_max_left _ _) (by unfold n height; omega)
    (by unfold t width height; omega)
  have endp := (lift F (cheap F p q) hq).widen (show max p q + 3 * q ≤ t by
    change _ ≤ n + 3 * q + 1; omega)
  have hr := (rows.comp endp).mono (d := 111) (by decide)
  rw [show eval ∘ (fun x : B p → (desc R).obj => indexRow v ∘ x) = decode v from rfl] at hr
  exact hr

end Peers

namespace Channels
variable {A D : Format} (S : Channels A D) (n : S.Levels → ℕ) (R : S.Levels → Format)

abbrev commands := Fmt.pi (fun i => .vec (n i) (Peers.desc (R i)))
abbrev peers := Fmt.pi (fun i => Perm (S.count i))

def readCommands (v : ∀ i, (R i).obj → B (S.count i)) (x : (S.commands n R).obj) : S.peers.obj :=
  fun i => Peers.decode (v i) (x i)

def commandsCost := ∑ i, 4 * (2 ^ Peers.height (n i) (S.count i) (R i) *
  (100 + Peers.width (n i) (S.count i) (R i)) ^ 111)

theorem peer_commands {F : Type} [Field F] {u : ℕ} {L : Set (Table F)}
    (v : ∀ i, (R i).obj → B (S.count i)) (hu : 3 ≤ u) :
    Map F u L (S.commands n R) S.peers (S.readCommands n R v) (S.commandsCost n R) := by
  apply Map.family
  intro i
  obtain ⟨m, hm, hcost⟩ := Peers.cheap_decode F (n i) (R i) (v i)
  exact (Map.circuit hu hm).mono (Nat.mul_le_mul_left _ (by omega))

theorem commands_bound {t : ℕ} (hn : ∀ i, n i ≤ t) (hr : ∀ i, (R i).width ≤ t)
    (hc : ∀ i, S.count i ≤ t) :
    S.commandsCost n R ≤ Fintype.card S.Levels * (4 * (2 ^ t * (101 + 4 * t) ^ 111)) := by
  unfold commandsCost
  rw [← smul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun i _ => ?_
  have hh : Peers.height (n i) (S.count i) (R i) ≤ t := max_le (hn i) (max_le (hc i) (hr i))
  have hw : 100 + Peers.width (n i) (S.count i) (R i) ≤ 101 + 4 * t := by
    have := hc i
    unfold Peers.width
    omega
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hh)
    (Nat.pow_le_pow_left hw _))

end Channels
end Unification.OmegaNetworks.Assembly
end

/-! Parallel indirect reads with different numbers of rows and queries. -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Peers
open Coloring Intervals

variable (F : Type) [Field F] {a b n t : ℕ}

theorem bound_vec (R : Format) (hr : R.width ≤ t) (ha : a ≤ n) :
    (Format.vec a R).width ≤ 2 ^ n * (100 + t) ^ 1 :=
  (vec_bound a (hr.trans (Nat.le_add_left _ _))).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ha))

theorem reindex (R : Format) (hr : R.width ≤ t) (ha : a ≤ n) (hb : b ≤ n) (f : B b → B a) :
    Cheap F n t (.vec a R) (.vec b R) (fun x => x ∘ f) 2 :=
  Cheap.project F (bound_vec R hr ha) (bound_vec R hr hb) (fun y => (f y.1, y.2)) (fun _ _ => rfl)

theorem read (R : Format) (hr : R.width ≤ t) (ha : a ≤ n) (hb : b ≤ n) (hn : n ≤ t) :
    Cheap F n t (.pair (.vec a R) (.vec b (.addr a))) (.vec b R) (fun u => u.1 ∘ u.2) 12 := by
  let A := Format.pair (.vec a R) (.vec b (.addr a))
  have hh : (Format.addr a).width ≤ t := by simpa using ha.trans hn
  have hw : A.width ≤ 2 ^ n * (100 + t) ^ 2 := by
    rw [show A.width = _ from Format.width_pair ..]
    refine (Nat.add_le_add (bound_vec R hr ha) (bound_vec _ hh hb)).trans ?_
    rw [← mul_add]
    exact Nat.mul_le_mul_left _ (by ring_nf; omega)
  have x := Cheap.id F hw
  have table := x.fst.comp (reindex F R hr ha le_rfl (shrink a))
  have idx := x.snd.comp (reindex F (.addr a) hh hb le_rfl (shrink b))
  have resize := Cheap.map (h := n) _ (fun _ => cheap_shrink F (ha.trans hn) hn)
  have fetch := (table.pair (idx.comp resize)).comp (Cheap.lookup F n t R hn hr)
  have out := fetch.comp (reindex F R hr le_rfl hb (extend hb))
  convert out.mono (d := 12) (by decide) using 1
  funext y i
  simp only [Function.comp_apply, id_eq, shrink_extend]
  have e (x : B a) : shrink n x = extend ha x :=
    Fin.ext (Nat.mod_eq_of_lt (x.isLt.trans_le (Nat.pow_le_pow_right (by decide) ha)))
  rw [e, shrink_extend]

end Unification.OmegaNetworks.Assembly.Peers
end

/-!
# Placing logical fragments in a packet buffer

A fragment specifies the contact, offset on the contact, length
and starting bank address. Group ranks determine the physical lane.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Fragments

open Coloring
variable {p w n t : ℕ}

abbrev Rank (w p : ℕ) := Format.pair (.addr w) (.addr p)
abbrev Entry (w p : ℕ) := Format.pair (.addr p) (Intervals.span w)
abbrev Item (w p : ℕ) := Format.pair (Rank w p) (Intervals.span w)
abbrev Input (w p n : ℕ) := Format.pair (.vec p (.addr w)) (.vec n (Entry w p))

def items (x : (Input w p n).obj) (i : B n) : (Item w p).obj :=
  (PackRank.lanes x.1 (x.2 i).1, (x.2 i).2)

private def shift (s : ℕ) (x : B t) := (fun y : B t => y + y)^[s] x

private theorem shift_val (s : ℕ) (x : B t) : (shift s x).val = (2 ^ s * x.val) % 2 ^ t := by
  induction s with
  | zero => simp [shift, Nat.mod_eq_of_lt x.isLt]
  | succ s ih =>
    rw [shift, Function.iterate_succ_apply', ← shift, Fin.val_add, ih, ← Nat.add_mod,
      pow_succ', mul_assoc, two_mul]

def adjust (s t : ℕ) (x : (Item w p).obj) : (Intervals.span t).obj :=
  (Intervals.shrink t x.2.1 + shift s (Intervals.shrink t x.1.2),
    if x.1.1.val = s then Intervals.shrink t x.2.2.1 else 0,
    Intervals.shrink t x.2.2.2)

def runs (s t : ℕ) (x : (Input w p n).obj) := adjust s t ∘ items x

theorem adjust_val (s t : ℕ) (x : (Item w p).obj) :
    (adjust s t x).1.val = (x.2.1.val + 2 ^ s * x.1.2.val) % 2 ^ t ∧
    (adjust s t x).2.1.val = (if x.1.1.val = s then x.2.2.1.val % 2 ^ t else 0) ∧
    (adjust s t x).2.2.val = x.2.2.2.val % 2 ^ t := by
  simp only [adjust, Fin.val_add, shift_val, Intervals.shrink]
  constructor
  · simp only [Nat.mul_mod_mod, ← Nat.add_mod]
  · split <;> simp

variable (F : Type) [Field F] {b s : ℕ}

private theorem cheap_shift (hs : s ≤ b) (ht : t ≤ b) :
    Cheap F 0 b (.addr t) (.addr t) (shift s) 6 := by
  have hi := Cheap.id F (show (Format.addr t).width ≤ 2 ^ 0 * (100 + b) ^ 1 by simp; omega)
  have hd := (hi.pair hi).comp (Intervals.cheap_add F ht)
  exact hd.iterate hs

private theorem cheap_adjust (hs : s ≤ b) (hh : 4 * w + p + t ≤ b) :
    Cheap F 0 b (Item w p) (Intervals.span t) (adjust s t) 24 := by
  have hw : w ≤ b := by omega
  have ht : t ≤ b := by omega
  have hp : p ≤ b := by omega
  have h : (Item w p).width ≤ 2 ^ 0 * (100 + b) ^ 1 := by
    simp [Item, Rank, Intervals.span]; omega
  have h' : (Format.addr t).width ≤ 2 ^ 0 * (100 + b) ^ 1 := by simp; omega
  have x := Cheap.id F h
  have same : Cheap F 0 b (Item w p) .bit (fun x => decide (x.1.1.val = s)) 7 := by
    by_cases he : s < 2 ^ w
    · have k := Cheap.const F h (show (Format.addr w).width ≤ 2 ^ 0 * (100 + b) ^ 1 by simp; omega) ⟨s, he⟩
      have a := (x.fst.fst.pair k).comp (cheap_eq F hw)
      convert a.mono (d := 7) (by decide) using 1
      funext i
      simp [Fin.ext_iff]
    · have k := Cheap.const F h (show Format.bit.width ≤ 2 ^ 0 * (100 + b) ^ 1 by simp; omega) false
      convert k.mono (d := 7) (by decide) using 1
      funext i
      simp only [decide_eq_false_iff_not]
      have := i.1.1.isLt
      omega
  have resize := Intervals.cheap_shrink F hw ht
  have lane := (x.fst.snd.comp (Intervals.cheap_shrink F hp ht)).comp (cheap_shift F hs ht)
  have start := ((x.snd.fst.comp resize).pair lane).comp (Intervals.cheap_add F ht)
  have len := (x.snd.snd.fst.comp resize).pair (Cheap.const F h h' 0)
  have size := (len.pair same).comp ((cheap_select F t).widen ht)
  have z := start.pair (size.pair (x.snd.snd.snd.comp resize))
  convert z.mono (d := 24) (by decide) using 1
  funext i
  simp only [adjust, Function.comp_apply, id_eq, decide_eq_true_eq]

theorem cheap (s t : ℕ) (hs : s ≤ b) (hb : n + 4 * w + 2 * p + t + 1 ≤ b) :
    Cheap F (max p n) b (Input w p n) (.vec n (Intervals.span t)) (runs s t) 118 := by
  have hr : (Rank w p).width ≤ b := by simp [Rank]; omega
  have he : (Entry w p).width ≤ b := by simp [Entry, Intervals.span]; omega
  have hv : (Intervals.span w).width ≤ b := by simp [Intervals.span]; omega
  have ha : (Input w p n).width ≤ 2 ^ max p n * (100 + b) ^ 2 := by
    rw [Format.width_pair]
    refine (Nat.add_le_add (Peers.bound_vec (t := b) (.addr w) (by simp; omega) (le_max_left p n))
      (Peers.bound_vec _ he (le_max_right p n))).trans ?_
    rw [← mul_add]
    exact Nat.mul_le_mul_left _ (by nlinarith)
  have x := Cheap.id F ha
  have rank := Peers.lift F ((PackRank.cheap_lanes F p w).widen (l := b) (by omega)) (le_max_left p n)
  have u := Cheap.id F (show (Entry w p).width ≤ 2 ^ 0 * (100 + b) ^ 1 by simp only [pow_zero, pow_one, one_mul]; omega)
  have key := Peers.lift F (Cheap.map (h := n) _ (fun _ => u.fst)) (le_max_right p n)
  have cost := Peers.lift F (Cheap.map (h := n) _ (fun _ => u.snd)) (le_max_right p n)
  have v := ((x.fst.comp rank).pair (x.snd.comp key)).comp
    (Peers.read F (Rank w p) hr (le_max_left p n) (le_max_right p n) (by omega))
  have get := (v.pair (x.snd.comp cost)).comp (Peers.zipper F n (le_max_right p n) _ _ (by nlinarith))
  have conv := Cheap.map (h := n) _ (fun _ => cheap_adjust (w := w) (p := p) (t := t) F hs (by omega))
  exact (get.comp (Peers.lift F conv (le_max_right p n))).mono (by decide)

end Unification.OmegaNetworks.Assembly.Fragments
end

/-! Translating a lane's local ordinal into its global packet address. -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Bank.Links

open Coloring
variable {A D : Format} {P : Bank A D} {k d h p w : ℕ} (L : P.Links k d)
    (i : P.Level k d) (host : P.Slot ↪ B h) (hd : d ≤ 2 ^ p)

def descriptor (e : L.At i × Bool) : (Peers.desc (pairCode h p)).obj :=
  (true, P.codePort i host hd (L.location i e), P.codePort i host hd (L.location i (L.opposite i e)))

theorem index_descriptor (e : L.At i × Bool) :
    Peers.indexRow (P.portTable i host hd) (L.descriptor i host hd e) = L.peerRow i e := by
  exact Prod.ext rfl (Prod.ext (P.portTable_at i host hd _) (P.portTable_at i host hd _))

theorem codePort_of_fits (e : L.At i × Bool) (x : B p → B w)
    (he : L.FitsLengths (L.site i e).val hd x) :
    P.codePort i host hd (L.location i e) =
      (host (L.place (e.1.val, e.2)).1, (PackRank.lanes x ((L.place (e.1.val, e.2)).2.castLE hd)).2) :=
  Prod.ext rfl (Fin.ext (L.lanes_correct i e he).2.symm)

theorem decoded {t : ℕ} (x : B t → (Peers.desc (pairCode h p)).obj)
    (ok : ∀ j, (x j).1 = true → ∃ a, x j = L.descriptor i host hd a)
    (cover : ∀ a, ∃ j, x j = L.descriptor i host hd a) :
    Peers.decode (P.portTable i host hd) x = L.plan.control.2.1 i := by
  apply L.peers_correct
  · intro j h
    obtain ⟨a, ha⟩ := ok j h
    exact ⟨a, by rw [Function.comp_apply, ha, index_descriptor]⟩
  · intro a
    obtain ⟨j, hj⟩ := cover a
    exact ⟨j, by rw [Function.comp_apply, hj, index_descriptor]⟩

end Unification.OmegaNetworks.Assembly.Bank.Links
end

/-! # Uniform size allowance for a bank of controlled transfers -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly

open Coloring
open scoped Classical
variable {A D : Format}

theorem Channels.width (S : Channels A D) :
    S.control.width = (∑ i, 2 ^ S.localWidth i * S.localWidth i) +
      (∑ i, 2 ^ S.count i * S.count i) + D.width := by
  simp only [Channels.control, Format.width_pair, Fmt.width_pi, Format.width_vec, Format.width_addr,
    add_assoc]

private theorem Channels.budget (S : Channels A D) {T : ℕ} (hT : 0 < T)
    (v m : S.Levels → ℕ) (hi : ∀ i, (101 + S.localWidth i) ^ 8 ≤ T)
    (hv : ∀ i, S.count i + 1 ≤ v i) (hm : ∀ i, m i ≤ T * (2 ^ (S.count i) * v i)) :
    S.cost v m ≤ 20000 * T * (1 + A.width + D.width + (∑ i, 2 ^ S.localWidth i) + (∑ i, 2 ^ S.count i * v i)) := by
  let X := ∑ i, 2 ^ S.localWidth i
  let Y := ∑ i, 2 ^ S.count i * v i
  have hl : (∑ i, Channels.localCost (S.localWidth i)) ≤ T * X := by
    unfold X
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Channels.localCost, show 100 + (S.localWidth i + 1) = 101 + S.localWidth i by omega, mul_comm]
    exact Nat.mul_le_mul_right _ (hi i)
  have hg : (∑ i, Channels.globalCost (m i) (S.count i) (v i)) ≤ 201 * T * Y := by
    unfold Y
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    unfold Channels.globalCost
    have hb := Nat.mul_le_mul_left (2 ^ S.count i) (hv i)
    have hh := Nat.le_mul_of_pos_left (2 ^ S.count i * v i) hT
    linarith only [hm i, hb, hh]
  have hw : S.control.width ≤ T * X + Y + D.width := by
    rw [S.width, show T * X = ∑ i, T * 2 ^ S.localWidth i from Finset.mul_sum ..]
    refine Nat.add_le_add_right (Nat.add_le_add ?_ ?_) _
    · apply Finset.sum_le_sum
      intro i _
      rw [mul_comm]
      apply Nat.mul_le_mul_right
      exact le_trans (by omega : S.localWidth i ≤ 101 + S.localWidth i)
        ((Nat.le_pow (by decide)).trans (hi i))
    · exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (le_trans (by omega) (hv i))
  unfold cost
  rw [Format.width_pair]
  change 8 * (S.control.width + A.width + D.width + X + 1) + 36 * (16 + _ + _ + 32 * D.width) + 4 * D.width ≤
    20000 * T * (1 + A.width + D.width + X + Y)
  have ht (n : ℕ) : n ≤ T * n := Nat.le_mul_of_pos_left n hT
  linarith only [hw, hl, hg, ht A.width, ht D.width, ht X, ht Y, hT, Nat.zero_le X, Nat.zero_le Y,
    Nat.zero_le A.width, Nat.zero_le D.width]

namespace Bank

/-- Separate the cost of wide payloads from the allowance per
participating host. `v` is the threshold width for global permutations. -/
theorem realize {F : Type} [Field F] {u : ℕ} {L : Set (Table F)} (P : Bank A D) (k d n T v : ℕ)
    (hu : 3 ≤ u) (hk : ∀ i, P.depth i ≤ k) (hn : d * Fintype.card P.Slot < 2 ^ n)
    (hT : (102 + k) ^ 8 ≤ T) (hv : n + 1 ≤ v)
    (ht : ∀ j w, 1 ≤ j → j ≤ n → v ≤ w → ∃ s ≤ T * (2 ^ j * w), Radix.Tag F j w s) :
    let S := P.channels k d
    Kernel F u L (S.control.pair A) D (S.kernel F)
      (20000 * T * (1 + A.width + D.width + (k + 1) * (10 * P.capacity + 4 * d * Fintype.card P.Slot * v))) := by
  intro S
  let w := fun i : P.Level k d => 2 ^ i.1.val + v
  choose m hm ht using fun i => ht (P.count k d i) (w i) (P.count_range k d hn i).1
    (P.count_range k d hn i).2 (Nat.le_add_left v _)
  have hb := S.realize F (L := L) hu w m (fun _ => Nat.le_add_right _ _) ht
  refine hb.mono (le_trans (Channels.budget S (lt_of_lt_of_le (by positivity) hT) w m ?_ ?_ hm) ?_)
  · intro i
    apply le_trans _ hT
    apply Nat.pow_le_pow_left
    change 101 + (P.depth i.2.val + 1) ≤ 102 + k
    have := hk i.2.val
    omega
  · intro i
    exact ((Nat.add_le_add_right (P.count_range k d hn i).2 1).trans hv).trans (Nat.le_add_left _ _)
  apply Nat.mul_le_mul_left
  change 1 + A.width + D.width + (∑ i, 2 ^ P.localWidth k d i) +
    (∑ i, 2 ^ P.count k d i * (2 ^ i.1.val + v)) ≤ _
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
  linarith only [P.local_volume k d, P.packet_volume k d, Nat.mul_le_mul_right v (P.packet_count k d)]

end Bank
end Unification.OmegaNetworks.Assembly
end

/-! # Realizing a bounded number of payload contacts per host -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly

open Coloring Transcript
open scoped Classical

def payloadBank (m V k m' V' k' : ℕ) : Bank (Fmt.payload m V k) (Fmt.payload m' V' k') where
  Slot := Slot (2 ^ m) V k ⊕ Slot (2 ^ m') V' k'
  depth := Sum.elim (fun s => s.1.val) (fun s => s.1.val)
  atBit
    | .inl s, i => .inl ⟨s, i⟩
    | .inr s, i => .inr ⟨s, i⟩

variable {m V k m' V' k' d : ℕ} {x : Payload m V k} {y : Payload m' V' k'}

namespace Payload

/-- Within a contact, positions at each end are listed in common
transmission order. Each bit belongs to at most one contact. -/
structure Traffic (x : Payload m V k) (y : Payload m' V' k') (d : ℕ) where
  E : Type
  src : E ↪ B m × Fin d
  dst : E ↪ B m' × Fin d
  length : E → ℕ
  send : ∀ i, Fin (length i) ↪ Fin (x.length (src i).1)
  get : ∀ i, Fin (length i) ↪ Fin (y.length (dst i).1)
  disjoint_send : ∀ e e' i j, (src e).1 = (src e').1 →
    (send e i).val = (send e' j).val → e = e' ∧ i.val = j.val
  disjoint_get : ∀ e e' i j, (dst e).1 = (dst e').1 →
    (get e i).val = (get e' j).val → e = e' ∧ i.val = j.val
  covers : ∀ j : y.Bit, ∃ e t, (⟨(dst e).1, get e t⟩ : y.Bit) = j

namespace Traffic
variable (p : Traffic x y d)

def source (e : p.E) (i : Fin (p.length e)) : x.Bit := ⟨(p.src e).1, p.send e i⟩
def target (e : p.E) (i : Fin (p.length e)) : y.Bit := ⟨(p.dst e).1, p.get e i⟩

private def place : p.E × Bool ↪ (payloadBank m V k m' V' k').Slot × Fin d where
  toFun
    | (e, false) => (.inl (x.seat.write (p.src e).1), (p.src e).2)
    | (e, true) => (.inr (y.seat.write (p.dst e).1), (p.dst e).2)
  inj' := by
    rintro ⟨a, _ | _⟩ ⟨b, _ | _⟩ h
    · have he := x.seat.injective (Sum.inl.inj (Prod.mk.inj h).1)
      exact Prod.ext (p.src.injective (Prod.ext he (Prod.mk.inj h).2)) rfl
    · cases (Prod.mk.inj h).1
    · cases (Prod.mk.inj h).1
    · have he := y.seat.injective (Sum.inr.inj (Prod.mk.inj h).1)
      exact Prod.ext (p.dst.injective (Prod.ext he (Prod.mk.inj h).2)) rfl

def links : (payloadBank m V k m' V' k').Links (max k k') d where
  E := p.E
  place := p.place
  length := p.length
  pointer e b i := match b with
    | false => (p.send e i).castLE (x.fits _)
    | true => (p.get e i).castLE (y.fits _)
  small e b := by
    cases b
    · have he : p.length e ≤ x.length (p.src e).1 := by
        simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding (p.send e)
      exact he.trans (x.fits _)
    · have he : p.length e ≤ y.length (p.dst e).1 := by
        simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding (p.get e)
      exact he.trans (y.fits _)
  bounded e b := by
    cases b
    · exact (Nat.lt_succ_iff.mp (x.seat.write (p.src e).1).1.isLt).trans (le_max_left _ _)
    · exact (Nat.lt_succ_iff.mp (y.seat.write (p.dst e).1).1.isLt).trans (le_max_right _ _)
  distinct := by
    rintro ⟨e, _ | _⟩ ⟨e', _ | _⟩ i j hs ht
    · obtain ⟨he, hj⟩ := p.disjoint_send _ _ i j (x.seat.injective (Sum.inl.inj hs)) ht
      exact ⟨congrArg (fun z => (z, false)) he, hj⟩
    · cases hs
    · cases hs
    · obtain ⟨he, hj⟩ := p.disjoint_get _ _ i j (y.seat.injective (Sum.inr.inj hs)) ht
      exact ⟨congrArg (fun z => (z, true)) he, hj⟩
  pad i := decide (i ∉ Set.range y.wire)

theorem matches_iff (f : y.Bit → x.Bit) (h : ∀ e t, f (p.target e t) = p.source e t)
    (a : x.Bit → Bool) (b : (Fmt.payload m' V' k').obj) :
    p.links.Matches (x.store a) b ↔ b = y.store (a ∘ f) := by
  have he : p.links.Matches (x.store a) b ↔
      (∀ i ∉ Set.range y.wire, b i = false) ∧
      ∀ e i, x.store a (x.wire (p.source e i)) = b (y.wire (p.target e i)) := by
    unfold Bank.Links.Matches
    simp only [show ∀ i, p.links.pad i = true ↔ i ∉ Set.range y.wire from
      fun _ => decide_eq_true_iff]
    rfl
  rw [he]
  constructor
  · rintro ⟨hp, hb⟩
    refine y.store_unique _ _ ?_ hp
    intro i
    obtain ⟨e, t, ht⟩ := p.covers i
    change p.target e t = i at ht
    rw [← ht, ← hb, read_store, Function.comp_apply, h]
  · rintro rfl
    exact ⟨y.padding _, fun e t => by rw [read_store, read_store, Function.comp_apply, h]⟩

theorem kernel (F : Type) [Field F] (f : y.Bit → x.Bit)
    (h : ∀ e t, f (p.target e t) = p.source e t)
    (a : x.Bit → Bool) (b : (Fmt.payload m' V' k').obj) :
    ((payloadBank m V k m' V' k').channels (max k k') d).kernel F (p.links.plan.control, x.store a) b =
      if b = y.store (a ∘ f) then 1 else 0 := by
  simp only [Channels.kernel, p.links.carries, p.matches_iff f h]

end Traffic
end Payload
end Unification.OmegaNetworks.Assembly
end

/-!
# Ordering a contact by destination offset

Given an assignment of destinations to contacts, use their relative
ranks to index packets. The source list for the same packet uses
exactly this order. Source and destination positions do not overlap between contacts.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly

open Coloring
open scoped Classical

namespace Payload
variable {m V k m' V' k' d : ℕ} {x : Payload m V k} {y : Payload m' V' k'}

/-- One channel per contact at each host. -/
structure Contacts (f : y.Bit → x.Bit) (d : ℕ) where
  E : Type
  src : E ↪ B m × Fin d
  dst : E ↪ B m' × Fin d
  edge : y.Bit → E
  from_host : ∀ i, (f i).1 = (src (edge i)).1
  to_host : ∀ i, i.1 = (dst (edge i)).1
  no_repeat : Function.Injective f

namespace Contacts
variable {f : y.Bit → x.Bit} (M : Contacts f d)

abbrev Fiber (e : M.E) :=
  {i : Fin (y.length (M.dst e).1) // M.edge ⟨(M.dst e).1, i⟩ = e}

def ordinal (e : M.E) : Fin (Fintype.card (M.Fiber e)) ≃o M.Fiber e :=
  Fintype.orderIsoFinOfCardEq _ rfl

def receive (e : M.E) : Fin (Fintype.card (M.Fiber e)) ↪ Fin (y.length (M.dst e).1) :=
  (M.ordinal e).toEquiv.toEmbedding.trans (Function.Embedding.subtype _)

def atDest (e : M.E) (t : Fin (Fintype.card (M.Fiber e))) : y.Bit :=
  ⟨(M.dst e).1, M.receive e t⟩

theorem edge_at (e : M.E) (t : Fin (Fintype.card (M.Fiber e))) :
    M.edge (M.atDest e t) = e := (M.ordinal e t).2

theorem source_at (e : M.E) (t : Fin (Fintype.card (M.Fiber e))) :
    (f (M.atDest e t)).1 = (M.src e).1 := by rw [M.from_host, M.edge_at]

private def atSource (e : M.E) (t : Fin (Fintype.card (M.Fiber e))) :
    Fin (x.length (M.src e).1) :=
  (f (M.atDest e t)).2.cast (congrArg x.length (M.source_at e t))

private theorem source_eq (e : M.E) (t : Fin (Fintype.card (M.Fiber e))) :
    f (M.atDest e t) = ⟨(M.src e).1, M.atSource e t⟩ := by
  refine Sigma.ext (M.source_at e t) ?_
  exact (Fin.heq_ext_iff (congrArg x.length (M.source_at e t))).mpr rfl

def send (e : M.E) : Fin (Fintype.card (M.Fiber e)) ↪ Fin (x.length (M.src e).1) where
  toFun := M.atSource e
  inj' i j h := by
    have he : f (M.atDest e i) = f (M.atDest e j) := by rw [M.source_eq, M.source_eq, h]
    have hi := M.no_repeat he
    exact (M.receive e).injective (eq_of_heq (Sigma.mk.inj hi).2)

private theorem dest_eq {e z : M.E} {i : Fin (Fintype.card (M.Fiber e))}
    {j : Fin (Fintype.card (M.Fiber z))} (h : M.atDest e i = M.atDest z j) :
    e = z ∧ i.val = j.val := by
  have hh := congrArg M.edge h
  rw [M.edge_at, M.edge_at] at hh
  subst z
  exact ⟨rfl, congrArg Fin.val ((M.receive e).injective (eq_of_heq (Sigma.mk.inj h).2))⟩

def traffic : Traffic x y d where
  E := M.E
  src := M.src
  dst := M.dst
  length e := Fintype.card (M.Fiber e)
  send := M.send
  get := M.receive
  disjoint_send e z i j hs ht := by
    apply M.dest_eq
    apply M.no_repeat
    rw [M.source_eq, M.source_eq]
    exact Sigma.ext hs ((Fin.heq_ext_iff (congrArg x.length hs)).mpr ht)
  disjoint_get e z i j hs ht := by
    apply M.dest_eq
    exact Sigma.ext hs ((Fin.heq_ext_iff (congrArg y.length hs)).mpr ht)
  covers j := by
    generalize he : M.edge j = e
    have hh := M.to_host j
    rw [he] at hh
    obtain ⟨a, b⟩ := j
    change a = (M.dst e).1 at hh
    subst a
    obtain ⟨i, hi⟩ := (M.ordinal e).surjective ⟨b, he⟩
    exact ⟨e, i, congrArg (fun u : M.Fiber e => (⟨(M.dst e).1, u.val⟩ : y.Bit)) hi⟩

theorem consistent (e : M.traffic.E) (t : Fin (M.traffic.length e)) :
    f (M.traffic.target e t) = M.traffic.source e t := M.source_eq _ _

end Contacts
end Payload

namespace Scheme
variable {F : Type} (S S' : Scheme F) {r : S.format.obj} {r' : S'.format.obj} {V k V' k' d : ℕ}
  (h : S.Fits r V k) (h' : S'.Fits r' V' k') (f : S'.exposed r' → S.exposed r)

def transfer := S.index r h ∘ f ∘ (S'.index r' h').symm

theorem transfer_kernel [Field F] (M : Payload.Contacts (S.transfer S' h h' f) d)
    (a : S.exposed r → Bool) (b : (Fmt.payload S'.m V' k').obj) :
    ((payloadBank S.m V k S'.m V' k').channels (max k k') d).kernel F
      (M.traffic.links.plan.control, S.store r h a) b = if b = S'.store r' h' (a ∘ f) then 1 else 0 := by
  unfold store
  rw [M.traffic.kernel F _ M.consistent]
  have he : (a ∘ (S.index r h).symm) ∘ S.transfer S' h h' f = (a ∘ f) ∘ (S'.index r' h').symm := by
    funext i
    simp [transfer]
  rw [he]

end Scheme
end Unification.OmegaNetworks.Assembly
end

/-!
# Logical endpoint addresses

An address contains the side, dyadic host level, ordinal in that
level and ordinal of the contact at its packet level. Both directions
of a contact are generated from a single forward peer index.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.PeerLayout
open Coloring
open scoped Classical

variable {m m' V V' k k' d p w : ℕ}

abbrev lengths (m p w : ℕ) := Format.pair (.vec m (.addr w)) (.vec m (.vec p (.addr w)))
abbrev input (m m' p w : ℕ) := Format.pair (.pair (lengths m p w) (lengths m' p w))
  (.vec (m + p) (.addr (m' + p)))

abbrev hostFmt (a b : ℕ) := Format.pair .bit (.pair (.addr b) (.addr a))
abbrev keyFmt (a b p : ℕ) := Bank.pairCode (hostFmt a b).width p
abbrev bits (k k' : ℕ) := Nat.clog 2 (max k k' + 1)

def hostCode (a b : ℕ) (side : Bool) (v : B w × B m) : B (hostFmt a b).width :=
  (hostFmt a b).serial (side, Intervals.shrink b v.1, Intervals.shrink a v.2)

def address (a b : ℕ) (side : Bool) (x : (lengths m p w).obj) (i : B (m + p)) :
    (keyFmt a b p).obj :=
  let h := Match.rowIndex m p i
  (hostCode a b side (PackRank.assign x.1 h.1), (PackRank.lanes (x.2 h.1) h.2).2)

def enabled (l : ℕ) (v : B w) := decide (0 < v.val ∧ Nat.clog 2 v.val = l)

def active (l : ℕ) (x : (lengths m p w).obj) (i : B (m + p)) :=
  enabled l (x.2 (Match.rowIndex m p i).1 (Match.rowIndex m p i).2)

def rows (a b l : ℕ) (x : (input m m' p w).obj) (j : B (m + p + 1)) :
    (Peers.desc (keyFmt a b p)).obj :=
  let i := Match.rowIndex (m + p) 1 j
  let L := address a b false x.1.1 i.1
  let R := address a b true x.1.2 (x.2 i.1)
  (active l x.1.1 i.1, if i.2 = 0 then (L, R) else (R, L))

def slotCode (a b : ℕ) (side : Bool) (u : Transcript.Slot (2 ^ m) V k) : B (hostFmt a b).width :=
  (hostFmt a b).serial (side, Fin.ofNat (2 ^ b) u.1.val, Fin.ofNat (2 ^ a) u.2.val)

private theorem slotCode_inj (a b : ℕ) (side : Bool) (hm : m ≤ a) (hk : k < 2 ^ b) :
    Function.Injective (slotCode (m := m) (V := V) (k := k) a b side) := by
  rintro ⟨i, s⟩ ⟨j, t⟩ he
  have h := (Prod.mk.inj ((hostFmt a b).serial.injective he)).2
  have hi : i.val < 2 ^ b := (Nat.le_of_lt_succ i.isLt).trans_lt hk
  have hj : j.val < 2 ^ b := (Nat.le_of_lt_succ j.isLt).trans_lt hk
  have hij : i = j := by
    apply Fin.ext
    have hv := congrArg (fun z => z.1.val) h
    change i.val % 2 ^ b = j.val % 2 ^ b at hv
    rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hv
  subst j
  have hr : Transcript.seats (2 ^ m) V i.val ≤ 2 ^ a :=
    (min_le_left _ _).trans (Nat.pow_le_pow_right (by decide) hm)
  have hst : s = t := by
    apply Fin.ext
    have hv := congrArg (fun z => z.2.val) h
    change s.val % 2 ^ a = t.val % 2 ^ a at hv
    rwa [Nat.mod_eq_of_lt (s.isLt.trans_le hr), Nat.mod_eq_of_lt (t.isLt.trans_le hr)] at hv
  rw [hst]

def host (m V k m' V' k' : ℕ) :
    (payloadBank m V k m' V' k').Slot ↪ B (hostFmt (max m m') (bits k k')).width where
  toFun := Sum.elim (slotCode _ _ false) (slotCode _ _ true)
  inj' := by
    have h : max k k' < 2 ^ bits k k' := Nat.le_pow_clog (by decide : 1 < 2) (max k k' + 1)
    rintro (s|s) (t|t) he
    · exact congrArg Sum.inl (slotCode_inj _ _ _ (le_max_left _ _) ((le_max_left _ _).trans_lt h) he)
    · exact Bool.false_ne_true (Prod.mk.inj ((hostFmt _ _).serial.injective he)).1 |>.elim
    · exact Bool.false_ne_true (Prod.mk.inj ((hostFmt _ _).serial.injective he.symm)).1 |>.elim
    · exact congrArg Sum.inr (slotCode_inj _ _ _ (le_max_right _ _) ((le_max_right _ _).trans_lt h) he)

theorem assigned_slot (a b : ℕ) (side : Bool) (v : Payload m V k) (x : B m → B w)
    (h : ∀ i, (x i).val = v.length i) (i : B m) :
    hostCode a b side (PackRank.assign x i) = slotCode a b side (v.seat.write i) := by
  obtain ⟨h₁, h₂⟩ := PackRank.correct v x h i
  unfold hostCode slotCode
  exact congrArg _ (Prod.ext rfl (Prod.ext (Fin.ext (congrArg (· % 2 ^ b) h₁)) (Fin.ext (congrArg (· % 2 ^ a) h₂))))

def post (hd : d ≤ 2 ^ p) (e : B m × Fin d) := (Match.rowIndex m p).symm (e.1, e.2.castLE hd)

variable {x : Payload m V k} {y : Payload m' V' k'} (L : Payload.Traffic x y d) (hd : d ≤ 2 ^ p)

structure Fits (v : (input m m' p w).obj) : Prop where
  from_size : ∀ i, (v.1.1.1 i).val = x.length i
  to_size : ∀ i, (v.1.2.1 i).val = y.length i
  send : ∀ e, (v.1.1.2 (L.src e).1 ((L.src e).2.castLE hd)).val = L.length e
  receive : ∀ e, (v.1.2.2 (L.dst e).1 ((L.dst e).2.castLE hd)).val = L.length e
  all_send : ∀ i j, 0 < (v.1.1.2 i j).val → ∃ e, (L.src e).1 = i ∧ (L.src e).2.castLE hd = j
  all_receive : ∀ i j, 0 < (v.1.2.2 i j).val → ∃ e, (L.dst e).1 = i ∧ (L.dst e).2.castLE hd = j
  peer : ∀ e, 0 < L.length e → v.2 (post hd (L.src e)) = post hd (L.dst e)

abbrev P (m V k m' V' k' : ℕ) := payloadBank m V k m' V' k'
abbrev S (m V k m' V' k' d : ℕ) := (P m V k m' V' k').channels (max k k') d

def control (hd : d ≤ 2 ^ p) (v : (input m m' p w).obj) : (S m V k m' V' k' d).peers.obj :=
  fun i => Peers.decode ((P m V k m' V' k').portTable i (host _ _ _ _ _ _) hd)
    (rows (max m m') (bits k k') i.1.val v)

end Unification.OmegaNetworks.Assembly.PeerLayout
end

/-! Local addresses and activity flags in parallel at every host and contact. -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.PeerLayout

open Coloring
variable (F : Type) [Field F] {p m w a b t : ℕ}

private theorem cheap_host (side : Bool) (ht : m + w + a + b + 1 ≤ t) :
    Cheap F 0 t (.pair (.addr w) (.addr m)) (.addr (hostFmt a b).width)
      (hostCode a b side) 10 := by
  let X := Format.pair (.addr w) (.addr m)
  have hw : X.width ≤ 2 ^ 0 * (100 + t) ^ 1 := by simp [X]; omega
  have x := Cheap.id F hw
  have first := x.fst.comp (Intervals.cheap_shrink F (show w ≤ t by omega) (show b ≤ t by omega))
  have second := x.snd.comp (Intervals.cheap_shrink F (show m ≤ t by omega) (show a ≤ t by omega))
  have flag := Cheap.const F hw (show Format.bit.width ≤ 2 ^ 0 * (100 + t) ^ 1 by simp; omega) side
  let V := hostFmt a b
  have hV : V.width ≤ t := by simp [V, hostFmt]; omega
  have hserial : Cheap F 0 t V (.addr V.width) V.serial 5 := by
    have hi : V.width ≤ 2 ^ 0 * (100 + t) ^ 1 := by simp; omega
    have hj : (Format.addr V.width).width ≤ 2 ^ 0 * (100 + t) ^ 1 := by simp; omega
    have input := Cheap.project F hi (Intervals.vec_bound 0 (show V.width ≤ 100 + t by omega))
      (f := fun (x : V.obj) (_ : B 0) => x) (fun i => i.2) (fun _ _ => rfl)
    have output := Cheap.project F (A := Column 0 V.width) (D := .addr V.width) (column_width 0 hV) hj (f := fun x => x 0)
      (fun i => (0, i)) (fun _ _ => rfl)
    exact ((input.comp (cheap_keys V F 0 hV)).comp output).mono (by decide)
  exact ((flag.pair (first.pair second)).comp hserial).mono (by decide)

private theorem cheap_enabled (l : ℕ) (hw : w ≤ t) :
    Cheap F 0 t (.addr w) .bit (enabled l) 24 := by
  have ha : (Format.addr w).width ≤ 2 ^ 0 * (100 + t) ^ 1 := by simp; omega
  have hc : Format.bit.width ≤ 2 ^ 0 * (100 + t) ^ 1 := by simp; omega
  by_cases h : l < 2 ^ w
  · let c : B w := ⟨l, h⟩
    have hp := ((Cheap.const F ha ha 0).pair (Cheap.id F ha)).comp (Intervals.cheap_compare F hw)
    have he := (((PackRank.cheap_code F w).widen hw).pair (Cheap.const F ha ha c)).comp (cheap_eq F hw)
    have hand : Cheap F 0 t (.pair .bit .bit) .bit (fun z => z.1 && z.2) 2 := by
      refine ⟨_, small (by simp) _, ?_⟩
      simp; ring_nf; omega
    convert ((hp.pair he).comp hand).mono (d := 24) (by decide) using 1
    funext x
    simp [enabled, c, PackRank.code, Fin.ext_iff]
  · convert (Cheap.const F ha hc false).mono (d := 24) (by decide) using 1
    funext x
    have he : Nat.clog 2 x.val ≠ l := ne_of_lt ((PackRank.code x).isLt.trans_le (le_of_not_gt h))
    simp [enabled, he]

theorem lengths_bound (h : w ≤ t) : (lengths m p w).width ≤ 2 ^ (m + p) * (100 + t) ^ 2 := by
  simp only [lengths, Format.width_pair, Format.width_vec, Format.width_addr, ← mul_add, pow_add, mul_assoc]
  apply Nat.mul_le_mul_left
  calc
    _ ≤ 2 ^ p * (w + w) := by rw [mul_add]; exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (by positivity)) _
    _ ≤ 2 ^ p * (100 + t) ^ 2 := Nat.mul_le_mul_left _ (by ring_nf; omega)

theorem cheap_active (l : ℕ) (h : w ≤ t) :
    Cheap F (m + p) t (lengths m p w) (.vec (m + p) .bit) (active l) 28 := by
  have ha := lengths_bound (m := m) (p := p) h
  have hw : (Column (m + p) w).width ≤ 2 ^ (m + p) * (100 + t) ^ 2 := by
    simp only [Column, Format.width_vec, Format.width_addr]
    exact Nat.mul_le_mul_left _ (by ring_nf; omega)
  have get := Cheap.project F (A := lengths m p w) (D := Column (m + p) w) ha hw
    (f := fun x i => x.2 (Match.rowIndex m p i).1 (Match.rowIndex m p i).2)
    (fun z => .inr ((Match.rowIndex m p z.1).1, (Match.rowIndex m p z.1).2, z.2)) (fun _ _ => rfl)
  exact (get.comp (Cheap.map _ (fun _ : B (m + p) => cheap_enabled F l h))).mono (by decide)

theorem cheap_address (side : Bool) (ht : m + p + w + a + b + 1 ≤ t) :
    Cheap F (m + p) t (lengths m p w) (.vec (m + p) (keyFmt a b p)) (address a b side) 120 := by
  have x := Cheap.id F (lengths_bound (m := m) (p := p) (show w ≤ t by omega))
  have name := ((PackRank.cheap F m w).widen (show m + w ≤ t by omega)).comp
    (Cheap.map _ (fun _ : B m => cheap_host F side (show m + w + a + b + 1 ≤ t by omega)))
  have host := x.fst.comp (Peers.lift F name (by omega : m ≤ m + p))
  have hw : (hostFmt a b).width ≤ t := by simp [hostFmt]; omega
  have ha : (Column m (hostFmt a b).width).width ≤ 2 ^ (m + p) * (100 + t) ^ 1 :=
    (column_width _ hw).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega)))
  have spread := Cheap.project F (A := Column m (hostFmt a b).width) (D := Column (m + p) (hostFmt a b).width) ha (column_width (m + p) hw)
    (f := fun x i => x (Match.rowIndex m p i).1) (fun z => ((Match.rowIndex m p z.1).1, z.2))
    (fun _ _ => rfl)
  let K := Format.vec m (.vec p (.pair (.addr w) (.addr p)))
  have ranks : Cheap F (m + p) t (.vec m (.vec p (.addr w))) K (fun x i => PackRank.lanes (x i)) 110 := by
    obtain ⟨l, hl, hb⟩ := (PackRank.cheap_lanes F p w).widen (show p + w ≤ t by omega)
    refine ⟨_, Circuit.map (A := .vec p (.addr w)) (D := .vec p (.pair (.addr w) (.addr p))) (fun _ : B m => PackRank.lanes) (fun _ => hl), ?_⟩
    simpa only [K, Format.width_vec, ← mul_add, pow_add, mul_assoc] using Nat.mul_le_mul_left (2 ^ m) hb
  have hK : K.width ≤ 2 ^ (m + p) * (100 + t) ^ 1 := by
    simp only [K, Format.width_vec, Format.width_pair, Format.width_addr, ← mul_assoc, ← pow_add, pow_one]
    exact Nat.mul_le_mul_left _ (by omega)
  have lane := Cheap.project F (A := K) (D := Column (m + p) p) hK (column_width (m + p) (show p ≤ t by omega))
    (f := fun x i => (x (Match.rowIndex m p i).1 (Match.rowIndex m p i).2).2)
    (fun z => ((Match.rowIndex m p z.1).1, (Match.rowIndex m p z.1).2, .inr z.2)) (fun _ _ => rfl)
  exact ((host.comp spread).pair ((x.snd.comp ranks).comp lane)).zip.mono (by decide)

end Unification.OmegaNetworks.Assembly.PeerLayout
end
