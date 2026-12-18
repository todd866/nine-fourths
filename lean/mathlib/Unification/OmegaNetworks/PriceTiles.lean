-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local tensor and price definitions.
import Unification.OmegaNetworks.PriceIssues

open Unification.OmegaNetworks.Compression.Rounds

/-! # Logical fragments at a slot and their packed coordinates -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Bank

open Coloring
open scoped Classical

variable {A D : Format} (P : Bank A D) {k d p w n : ℕ}

abbrev records (w p n : ℕ) := Fmt.pi (fun _ : P.Slot => Fragments.Input w p n)

def distribute (x : (P.records w p n).obj) : (P.intervals k d (fun _ => n)).obj :=
  fun i => Fragments.runs i.1.1.val (P.localWidth k d i) (x i.2.val)

namespace Links
variable {P} (L : P.Links k d) (hd : d ≤ 2 ^ p) (x : (P.records w p n).obj)

def portName (e : L.E × Bool) : B p := (L.place e).2.castLE hd

/-- All lengths and offsets are local to a host. The disjointness
and coverage conditions concern logical packet offsets. -/
structure Pieces : Prop where
  lengths : ∀ s, L.FitsLengths s hd (x s).1
  inside : ∀ s i, let a := (x s).2 i
    a.2.1.val + a.2.2.1.val ≤ ((x s).1 a.1).val
  apart : ∀ s i j t, ((x s).2 i).1 = ((x s).2 j).1 →
    Intervals.covers ((x s).2 i).2 t → Intervals.covers ((x s).2 j).2 t → j = i
  live : ∀ (e : L.E × Bool) (t : Fin (L.length e.1)), let s := (L.place e).1
    ∃ i, ((x s).2 i).1 = L.portName hd e ∧ Intervals.covers ((x s).2 i).2 t.val ∧
      ((x s).2 i).2.2.2.val + (t.val - ((x s).2 i).2.1.val) = (L.pointer e.1 e.2 t).val

def base (i : P.Level k d) (e : L.At i × Bool) := 2 ^ i.1.val * (L.location i e).2.val

abbrev pair {i : P.Level k d} (e : L.At i × Bool) : L.E × Bool := (e.1.val, e.2)

def assigned (i : P.Endpoint k d) (a : B n) (e : L.At i.1 × Bool) : Prop :=
  L.site i.1 e = i.2 ∧ ((x i.2.val).2 a).1 = L.portName hd (L.pair e)

variable {L hd x} (h : L.Pieces hd x)

theorem end_lt (L : P.Links k d) (i : P.Level k d) (e : L.At i × Bool) :
    L.base i e + L.length e.1.val < 2 ^ (P.depth (L.site i e).val + 1) := by
  have hb := L.lane_end i e
  have he : L.depth e.1.val = i.1.val := congrArg (fun i : P.Level k d => i.1.val) e.1.2.1
  have hf := L.fits e.1.val
  rw [he] at hf
  simp only [mul_add, mul_one] at hb
  exact lt_of_le_of_lt (Nat.add_le_add_left hf _) hb

include h in
theorem Pieces.bound {i : P.Endpoint k d} {a : B n} {e : L.At i.1 × Bool}
    (he : L.assigned hd x i a e) :
    ((x i.2.val).2 a).2.1.val + ((x i.2.val).2 a).2.2.1.val ≤ L.length e.1.val := by
  have hu : (L.place (L.pair e)).1 = i.2.val := congrArg Subtype.val he.1
  have hv := (h.lengths _).1 _ hu
  have hb := h.inside i.2.val a
  change _ ≤ ((x i.2.val).1 ((x i.2.val).2 a).1).val at hb
  rw [he.2] at hb
  exact hb.trans_eq hv

include h in
theorem Pieces.shifted {i : P.Endpoint k d} {a : B n} {e : L.At i.1 × Bool}
    (he : L.assigned hd x i a e) :
    let v := P.distribute x i a
    let u := ((x i.2.val).2 a).2
    v.1.val = u.1.val + L.base i.1 e ∧ v.2.1.val = u.2.1.val ∧
      v.2.2.val = u.2.2.val % 2 ^ P.localWidth k d i := by
  have hr := L.lanes_correct i.1 e (he.1.symm ▸ h.lengths i.2.val)
  rw [he.1] at hr
  have hend := L.end_lt i.1 e
  rw [he.1] at hend
  have hb := h.bound he
  change _ < 2 ^ P.localWidth k d i at hend
  have h₁ : ((x i.2.val).2 a).2.1.val + L.base i.1 e < 2 ^ P.localWidth k d i := by omega
  have h₂ : ((x i.2.val).2 a).2.2.1.val < 2 ^ P.localWidth k d i := by omega
  have hv := Fragments.adjust_val i.1.1.val (P.localWidth k d i) (Fragments.items (x i.2.val) a)
  have eq : (Fragments.items (x i.2.val) a).1 = PackRank.lanes (x i.2.val).1 (L.portName hd (L.pair e)) :=
    congrArg (PackRank.lanes (x i.2.val).1) he.2
  rw [eq] at hv
  simp only [portName, pair, hr.1, hr.2, ite_true] at hv
  exact ⟨hv.1.trans (Nat.mod_eq_of_lt h₁), hv.2.1.trans (Nat.mod_eq_of_lt h₂), hv.2.2⟩

include h in
theorem Pieces.active (i : P.Endpoint k d) (a : B n) (hu : 0 < (P.distribute x i a).2.1.val) :
    ∃ e, L.assigned hd x i a e := by
  let u := (x i.2.val).2 a
  have hv := (Fragments.adjust_val i.1.1.val (P.localWidth k d i) (Fragments.items (x i.2.val) a)).2.1
  change (P.distribute x i a).2.1.val =
    if Nat.clog 2 ((x i.2.val).1 u.1).val = i.1.1.val then u.2.2.1.val % _ else 0 at hv
  split at hv
  swap
  · omega
  rename_i hl
  have hp : 0 < ((x i.2.val).1 u.1).val := by
    have he : u.2.1.val + u.2.2.1.val ≤ ((x i.2.val).1 u.1).val := h.inside _ _
    have hm := Nat.mod_le u.2.2.1.val (2 ^ P.localWidth k d i)
    omega
  obtain ⟨⟨e, b⟩, hs, ha⟩ := (h.lengths _).2 u.1 hp
  have hi := (h.lengths _).1 (e, b) hs
  rw [ha] at hi
  have he : L.level e = i.1 := by
    apply Subtype.ext
    apply Fin.ext
    change Nat.clog 2 (L.length e) = _
    rwa [hi] at hl
  exact ⟨(⟨e, he, hi ▸ hp⟩, b), Subtype.ext hs, ha.symm⟩

end Links
end Unification.OmegaNetworks.Compression.Assembly.Bank
end

/-! # The local gather checks from logical packet fragments -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Bank.Links

open Coloring
open scoped Classical

variable {A D : Format} {P : Bank A D} {k d p w n : ℕ}
  {L : P.Links k d} {hd : d ≤ 2 ^ p} {x : (P.records w p n).obj} (h : L.Pieces hd x)

private def interval (L : P.Links k d) {i : P.Level k d} (e : L.At i × Bool) (t : ℕ) :=
  L.base i e ≤ t ∧ t < L.base i e + 2 ^ i.1.val

private theorem lane_eq {q : ℕ} {i : P.Level k d} {a b : L.At i × Bool}
    (hs : L.site i a = L.site i b) (ha : L.interval a q) (hb : L.interval b q) : a = b := by
  have hf : (L.location i a).1 = (L.location i b).1 := hs
  have ht : (L.location i a).2.val = (L.location i b).2.val := by
    unfold interval base at ha hb
    rcases lt_trichotomy (L.location i a).2.val (L.location i b).2.val with h | h | h
    · have := Nat.mul_le_mul_left (2 ^ i.1.val) (Nat.succ_le_of_lt h)
      rw [Nat.mul_succ] at this
      omega
    · exact h
    · have := Nat.mul_le_mul_left (2 ^ i.1.val) (Nat.succ_le_of_lt h)
      rw [Nat.mul_succ] at this
      omega
  exact (L.location i).injective (Sigma.ext hf ((Fin.heq_ext_iff (congrArg (P.lanes d _) hf)).mpr ht))

include h in
private theorem Pieces.logical (i : P.Endpoint k d) (a : B n) (t : ℕ)
    (hc : Intervals.covers (P.distribute x i a) t) :
    ∃ e : L.At i.1 × Bool, L.assigned hd x i a e ∧ L.interval e t ∧
      Intervals.covers ((x i.2.val).2 a).2 (t - L.base i.1 e) := by
  unfold Intervals.covers at hc
  obtain ⟨e, he⟩ := h.active i a (by omega)
  obtain ⟨h₁, h₂, _⟩ := h.shifted he
  rw [h₁, h₂] at hc
  have hlen : L.length e.1.val ≤ 2 ^ i.1.1.val := by
    have he : L.depth e.1.val = i.1.1.val := congrArg (fun j : P.Level k d => j.1.val) e.1.2.1
    rw [← he]
    exact L.fits _
  have hb := h.bound he
  refine ⟨e, he, ?_, ?_⟩
  · unfold interval; omega
  · unfold Intervals.covers; omega

include h in
theorem Pieces.runs : L.Runs (fun _ => n) (P.distribute x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i a
    cases (Nat.zero_le (P.distribute x i a).2.1.val).eq_or_lt with
    | inl hz => rw [← hz, add_zero]; exact (P.distribute x i a).1.isLt
    | inr hp =>
      obtain ⟨e, he⟩ := h.active _ _ hp
      obtain ⟨h₁, h₂, _⟩ := h.shifted he
      rw [h₁, h₂]
      have hlen := L.end_lt i.1 e
      rw [he.1] at hlen
      have hb := h.bound he
      change _ < 2 ^ (P.depth i.2.val + 1)
      omega
  · intro i a b t ha hb
    obtain ⟨e, h₁, h₂, h₃⟩ := h.logical _ _ _ ha
    obtain ⟨f, h₄, h₅, h₆⟩ := h.logical _ _ _ hb
    have := lane_eq (h₁.1.trans h₄.1.symm) h₂ h₅
    subst f
    exact h.apart _ _ _ _ (h₁.2.trans h₄.2.symm) h₃ h₆
  · intro i e b hb
    let t := L.vector i e
    have he : (L.place (L.pair e)).1 = t.2.val := rfl
    obtain ⟨a, h₁, h₂, h₃⟩ := h.live (L.pair e) ⟨b.val, hb⟩
    have ha : L.assigned hd x t a e := ⟨rfl, h₁⟩
    obtain ⟨hs, hl, hpos⟩ := h.shifted ha
    have ht : (L.offset i e b).val = b.val + L.base i e := L.offset_val _ _ _
    change Intervals.covers ((x t.2.val).2 a).2 b.val at h₂
    change ((x t.2.val).2 a).2.2.2.val + (b.val - ((x t.2.val).2 a).2.1.val) =
      (L.pointer e.1.val e.2 ⟨b.val, hb⟩).val at h₃
    change _ = _ + L.base i e at hs
    have hbnd : (L.pointer e.1.val e.2 ⟨b.val, hb⟩).val < 2 ^ P.localWidth k d t :=
      (L.pointer _ _ _).isLt.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
    rw [Nat.mod_eq_of_lt (show ((x t.2.val).2 a).2.2.2.val < 2 ^ P.localWidth k d t by omega)] at hpos
    refine ⟨a, ?_, ?_⟩
    · change Intervals.covers (P.distribute x t a) _
      unfold Intervals.covers at h₂ ⊢
      rw [hs, hl, ht]
      omega
    · change (P.distribute x t a).2.2.val + (_ - (P.distribute x t a).1.val) = _
      rw [hpos, ht, hs, Nat.add_sub_add_right]
      exact h₃
  · intro i e b hb v hcov
    obtain ⟨a, h₁, h₂, h₃⟩ := h.logical _ _ _ hcov
    have ht : (L.offset i e b).val = b.val + L.base i e := L.offset_val _ _ _
    have he : L.interval e (L.offset i e b).val := by
      unfold interval
      have := b.isLt
      omega
    have eq : a = e := lane_eq h₁.1 h₂ he
    subst a
    have hu := h.bound h₁
    unfold Intervals.covers at h₃
    change _ ∧ (L.offset i e b).val - L.base i e < _ at h₃
    change _ ≤ L.length e.1.val at hu
    omega

end Unification.OmegaNetworks.Compression.Assembly.Bank.Links
end

/-! # Forming short interval descriptions at every eligible level -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Bank

open Coloring
open scoped Classical
variable {A D : Format} (P : Bank A D) (k d w p n : ℕ)

abbrev copies := Fmt.pi (fun _ : P.Endpoint k d => Fragments.Input w p n)
def distributionCost :=
  4 * ((P.records w p n).width + 2 * (P.copies k d w p n).width) +
    Fintype.card (P.Endpoint k d) * (4 * (2 ^ max p n * (100 + (n + 4 * w + 2 * p + k + 2)) ^ 118))

theorem distribute_net {F : Type} [Field F] {u : ℕ} {L : Set (Table F)}
    (hu : 3 ≤ u) (hk : ∀ i, P.depth i ≤ k) :
    Map F u L (P.records w p n) (P.intervals k d (fun _ => n))
      P.distribute (P.distributionCost k d w p n) := by
  let X := P.records w p n
  let Y := P.copies k d w p n
  let f := fun (x : X.obj) (i : P.Endpoint k d) => x i.2.val
  have hc : Circuit F X Y f (X.width + 2 * Y.width) :=
    Circuit.project (fun v => ⟨v.1.2.val, v.2⟩) fun _ _ => rfl
  let b := n + 4 * w + 2 * p + k + 2
  have hd (i : P.Endpoint k d) : Map F u L (Fragments.Input w p n) (.vec n (Intervals.span (P.localWidth k d i)))
      (Fragments.runs i.1.1.val (P.localWidth k d i)) (4 * (2 ^ max p n * (100 + b) ^ 118)) := by
    obtain ⟨s, hs, ht⟩ := Fragments.cheap F (p := p) (n := n) (w := w) (b := b) i.1.1.val
      (P.localWidth k d i) (by unfold b; have := i.1.1.isLt; omega)
      (by unfold b localWidth; have := hk i.2.val; omega)
    exact (Map.circuit hu hs).mono (by omega)
  have he := ((Map.circuit (L := L) hu hc).comp (Map.family hd))
  simp only [Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul] at he
  exact he

end Unification.OmegaNetworks.Compression.Assembly.Bank
end

/-! The commands generated by the logical host layout agree with the physical plan. -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.PeerLayout
open Coloring
open scoped Classical

variable {m m' V V' k k' d p w : ℕ} {x : Payload m V k} {y : Payload m' V' k'}
  {L : Payload.Traffic x y d} {hd : d ≤ 2 ^ p} {v : (input m m' p w).obj}

local notation "bank" => P m V k m' V' k'
local notation "H" => host m V k m' V' k'
local notation "n" => max m m'
local notation "b" => bits k k'

theorem Fits.left (h : Fits L hd v) (a : B m) :
    L.links.FitsLengths (.inl (x.seat.write a)) hd (v.1.1.2 a) := by
  constructor
  · rintro ⟨e, _ | _⟩ he
    · have ha := x.seat.injective (Sum.inl.inj he)
      change (L.src e).1 = a at ha
      subst a
      exact h.send e
    · exact (Sum.inr_ne_inl he).elim
  · intro j hj
    obtain ⟨e, he, he'⟩ := h.all_send a j hj
    exact ⟨(e, false), congrArg (fun a => Sum.inl (x.seat.write a)) he, he'⟩

theorem Fits.right (h : Fits L hd v) (a : B m') :
    L.links.FitsLengths (.inr (y.seat.write a)) hd (v.1.2.2 a) := by
  constructor
  · rintro ⟨e, _ | _⟩ he
    · exact (Sum.inl_ne_inr he).elim
    · have ha := y.seat.injective (Sum.inr.inj he)
      change (L.dst e).1 = a at ha
      subst a
      exact h.receive e
  · intro j hj
    obtain ⟨e, he, he'⟩ := h.all_receive a j hj
    exact ⟨(e, true), congrArg (fun a => Sum.inr (y.seat.write a)) he, he'⟩

variable (i : (P m V k m' V' k').Level (max k k') d)

theorem Fits.source (h : Fits L hd v) (e : L.links.At i) :
    address n b false v.1.1 (post hd (L.src e.val)) =
      (bank).codePort i H hd (L.links.location i (e, false)) := by
  rw [L.links.codePort_of_fits i H hd (e, false) _ (h.left (L.src e.val).1)]
  simp only [address, post, Equiv.apply_symm_apply, assigned_slot _ _ _ _ _ h.from_size]
  rfl

theorem Fits.destination (h : Fits L hd v) (e : L.links.At i) :
    address n b true v.1.2 (post hd (L.dst e.val)) =
      (bank).codePort i H hd (L.links.location i (e, true)) := by
  rw [L.links.codePort_of_fits i H hd (e, true) _ (h.right (L.dst e.val).1)]
  simp only [address, post, Equiv.apply_symm_apply, assigned_slot _ _ _ _ _ h.to_size]
  rfl

theorem Fits.active (h : Fits L hd v) (a : B (m + p)) :
    PeerLayout.active i.1.val v.1.1 a = true ↔ ∃ e : L.links.At i, post hd (L.src e.val) = a := by
  simp only [PeerLayout.active, enabled, decide_eq_true_eq]
  constructor
  · rintro ⟨hp, he⟩
    obtain ⟨e, he₁, he₂⟩ := h.all_send _ _ hp
    have eq : post hd (L.src e) = a := (Match.rowIndex m p).symm_apply_eq.mpr (Prod.ext he₁ he₂)
    rw [← he₁, ← he₂, h.send] at hp he
    exact ⟨⟨e, Subtype.ext (Fin.ext he), hp⟩, eq⟩
  · rintro ⟨e, rfl⟩
    simp only [post, Equiv.apply_symm_apply]
    rw [h.send e.val]
    exact ⟨e.2.2, congrArg (fun i : (bank).Level (max k k') d => i.1.val) e.2.1⟩

private theorem Fits.rows_at (h : Fits L hd v) (e : L.links.At i) (z : B 1) :
    rows n b i.1.val v ((Match.rowIndex (m + p) 1).symm (post hd (L.src e.val), z)) =
      L.links.descriptor i H hd (e, decide (z ≠ 0)) := by
  have ha := (h.active i _).mpr ⟨e, rfl⟩
  simp only [rows, Equiv.apply_symm_apply, ha, h.peer e.val e.2.2, h.source i e, h.destination i e]
  by_cases hz : z = 0 <;> simp [hz, Bank.Links.descriptor, Bank.Links.opposite]

theorem Fits.correct (h : Fits L hd v) : control hd v = L.links.plan.control.2.1 := by
  funext i
  apply L.links.decoded
  · intro j hj
    let u := Match.rowIndex (m + p) 1 j
    obtain ⟨e, he⟩ := (h.active i u.1).mp hj
    have eq : (Match.rowIndex (m + p) 1).symm (post hd (L.src e.val), u.2) = j :=
      (Match.rowIndex (m + p) 1).symm_apply_eq.mpr (Prod.ext he rfl)
    exact ⟨(e, decide (u.2 ≠ 0)), eq ▸ h.rows_at i e u.2⟩
  · rintro ⟨e, _|_⟩
    · exact ⟨_, h.rows_at i e 0⟩
    · exact ⟨_, h.rows_at i e 1⟩

end Unification.OmegaNetworks.Compression.Assembly.PeerLayout
end

/-!
# Packing transfer metadata from logical hosts

Each record travels with its host's extent. Empty physical slots
receive zero lengths and empty fragments. The original peer grid
is available unchanged after packing.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Payload
open Coloring Transcript

abbrev Script (m m' p w n : ℕ) :=
  Format.pair (PeerLayout.input m m' p w)
    (.pair (.vec m (.vec n (Fragments.Entry w p))) (.vec m' (.vec n (Fragments.Entry w p))))

namespace Script
variable {m V k m' V' k' d p w n : ℕ}

abbrev item (w p n : ℕ) := Format.pair (Fragments.Input w p n) (.addr w)
abbrev Out (m V k m' V' k' p w n : ℕ) :=
  Format.pair ((payloadBank m V k m' V' k').records w p n)
    (.pair (PeerLayout.input m m' p w) (Lengths m' V' k'))

def empty (w p n : ℕ) : (Fragments.Input w p n).obj :=
  (fun _ => 0, fun _ => (0, 0, 0, 0))

def pad (w p n : ℕ) : (item w p n).obj := (empty w p n, 0)

def left (v : (Script m m' p w n).obj) : (Redistribute.input m w (item w p n)).obj :=
  (v.1.1.1.1, fun i => ((v.1.1.1.2 i, v.2.1 i), v.1.1.1.1 i))

def right (v : (Script m m' p w n).obj) : (Redistribute.input m' w (item w p n)).obj :=
  (v.1.1.2.1, fun i => ((v.1.1.2.2 i, v.2.2 i), v.1.1.2.1 i))

def pack (v : (Script m m' p w n).obj) : (Out m V k m' V' k' p w n).obj :=
  let l := Redistribute.eval (V := V) (k := k) _ (pad w p n) (left v)
  let r := Redistribute.eval (V := V') (k := k') _ (pad w p n) (right v)
  (Sum.elim (fun i => (l i).1) (fun i => (r i).1), v.1, fun i => Intervals.shrink (k' + 1) (r i).2)

variable {x : Payload m V k} {y : Payload m' V' k'} {M : Traffic x y d}
    {hd : d ≤ 2 ^ p} {v : (Script m m' p w n).obj} (h : PeerLayout.Fits M hd v.1)

local notation "packed" => pack (V := V) (k := k) (V' := V') (k' := k') v

include h

theorem source (i : B m) : (packed).1 (.inl (x.seat.write i)) = (v.1.1.1.2 i, v.2.1 i) := by
  have he := congrFun (Redistribute.correct x _ (pad w p n) (left v) h.from_size) (x.seat.write i)
  rw [(x.seat.valid _ _).mpr rfl] at he
  exact congrArg Prod.fst he

theorem destination (i : B m') : (packed).1 (.inr (y.seat.write i)) = (v.1.1.2.2 i, v.2.2 i) := by
  have he := congrFun (Redistribute.correct y _ (pad w p n) (right v) h.to_size) (y.seat.write i)
  rw [(y.seat.valid _ _).mpr rfl] at he
  exact congrArg Prod.fst he

theorem empty_source (s : Slot (2 ^ m) V k) (hs : x.seat.read s = none) :
    (packed).1 (.inl s) = empty w p n := by
  have he := congrFun (Redistribute.correct x _ (pad w p n) (left v) h.from_size) s
  rw [hs] at he
  exact congrArg Prod.fst he

theorem empty_destination (s : Slot (2 ^ m') V' k') (hs : y.seat.read s = none) :
    (packed).1 (.inr s) = empty w p n := by
  have he := congrFun (Redistribute.correct y _ (pad w p n) (right v) h.to_size) s
  rw [hs] at he
  exact congrArg Prod.fst he

theorem lengths : (packed).2.2 = y.lengths := by
  funext s
  have he := congrFun (Redistribute.correct y _ (pad w p n) (right v) h.to_size) s
  apply Fin.ext
  change (Redistribute.eval _ (pad w p n) (right v) s).2.val % 2 ^ (k' + 1) = y.used s
  rw [he, used]
  cases hr : y.seat.read s with
  | none => simp [pad]
  | some i =>
    change (v.1.1.2.1 i).val % 2 ^ (k' + 1) = y.length i
    rw [h.to_size, Nat.mod_eq_of_lt ((y.longest i).trans_lt (Nat.pow_lt_pow_right (by decide) (by omega)))]

theorem fits (s : (payloadBank m V k m' V' k').Slot) :
    M.links.FitsLengths s hd ((packed).1 s).1 := by
  have absent (s : (payloadBank m V k m' V' k').Slot)
      (ha : ∀ a, (M.links.place a).1 ≠ s) : M.links.FitsLengths s hd (empty w p n).1 :=
    ⟨fun a h => (ha a h).elim, fun _ h => (Nat.lt_irrefl _ h).elim⟩
  rcases s with s|s
  · cases he : x.seat.read s with
    | some i => rw [(x.seat.valid _ _).mp he, source h i]; exact h.left i
    | none =>
      rw [empty_source h s he]
      apply absent
      rintro ⟨e, _|_⟩ he'
      · have hh := (x.seat.valid s (M.src e).1).mpr (Sum.inl.inj he').symm
        rw [he] at hh
        contradiction
      · exact Sum.inr_ne_inl he'
  · cases he : y.seat.read s with
    | some i => rw [(y.seat.valid _ _).mp he, destination h i]; exact h.right i
    | none =>
      rw [empty_destination h s he]
      apply absent
      rintro ⟨e, _|_⟩ he'
      · exact Sum.inl_ne_inr he'
      · have hh := (y.seat.valid s (M.dst e).1).mpr (Sum.inr.inj he').symm
        rw [he] at hh
        contradiction

end Script
end Unification.OmegaNetworks.Compression.Assembly.Payload
end

/-! Form both directions of each active peer descriptor. -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.PeerLayout
open Coloring
variable (F : Type) [Field F] {m m' a b p w n t : ℕ}

theorem input_bound (hm : m + p ≤ n) (hm' : m' + p ≤ n) (hw : w ≤ t) (hn : n ≤ t) :
    (input m m' p w).width ≤ 2 ^ n * (100 + t) ^ 3 := by
  let C := 2 ^ n * (100 + t) ^ 2
  have h (k : ℕ) (hk : k + p ≤ n) : (lengths k p w).width ≤ C :=
    (lengths_bound hw).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hk))
  have h₁ : (Column (m + p) (m' + p)).width ≤ C :=
    (Peers.bound_vec _ (by simpa using hm'.trans hn) hm).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by omega) (by decide)))
  have h₂ : C * 3 ≤ 2 ^ n * (100 + t) ^ 3 := calc
    _ ≤ C * (100 + t) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by unfold C; rw [mul_assoc, ← pow_succ]
  unfold input
  rw [Format.width_pair, Format.width_pair]
  exact (Nat.add_le_add (Nat.add_le_add (h m hm) (h m' hm')) h₁).trans (by omega)

private def turn {R : Format} (side : B 1) (x : (Peers.desc R).obj) : (Peers.desc R).obj :=
  (x.1, if side = 0 then x.2 else (x.2.2, x.2.1))

private theorem cheap_turn (R : Format) (side : B 1) (hr : (Peers.desc R).width ≤ t) :
    Cheap F 0 t (Peers.desc R) (Peers.desc R) (turn side) 6 := by
  have x := Cheap.id F (show (Peers.desc R).width ≤ 2 ^ 0 * (100 + t) ^ 1 by simp only [pow_zero, pow_one, one_mul]; omega)
  by_cases h : side = 0
  · rw [show turn (R := R) side = id by funext x; simp [turn, h]]
    exact x.mono (by decide)
  · rw [show turn (R := R) side = fun x => (x.1, (x.2.2, x.2.1)) by funext x; simp [turn, h]]
    exact x.fst.pair (x.snd.snd.pair x.snd.fst)

private def straight (a b l : ℕ) (x : (input m m' p w).obj) (i : B (m + p)) :
    (Peers.desc (keyFmt a b p)).obj :=
  (active l x.1.1 i, address a b false x.1.1 i, address a b true x.1.2 (x.2 i))

private theorem cheap_straight (hm : m + p ≤ n) (hm' : m' + p ≤ n)
    (h : n + w + a + b + 1 ≤ t) (ht : (Peers.desc (keyFmt a b p)).width ≤ t) (l : ℕ) :
    Cheap F n t (input m m' p w) (.vec (m + p) (Peers.desc (keyFmt a b p))) (straight a b l) 130 := by
  have hw : w ≤ t := by omega
  have hn : n ≤ t := by omega
  let K := keyFmt a b p
  have hK : K.width ≤ t := by change (Peers.desc K).width ≤ t at ht; simp only [Peers.desc, Format.width_pair] at ht; omega
  have x := Cheap.id F (input_bound hm hm' hw hn)
  have old := x.fst.fst
  have flag := old.comp (Peers.lift F (cheap_active F l hw (m := m) (p := p)) hm)
  have a₁ := cheap_address F false (show m + p + w + a + b + 1 ≤ t by omega)
  have a₂ := cheap_address F true (show m' + p + w + a + b + 1 ≤ t by omega)
  have src := old.comp (Peers.lift F a₁ hm)
  have dst := x.fst.snd.comp (Peers.lift F a₂ hm')
  have remote := (dst.pair x.snd).comp (Peers.read F K hK hm' hm hn)
  have hay : Format.bit.width + (Format.pair K K).width ≤ (100 + t) ^ 2 :=
    (by rw [← Format.width_pair]; exact ht.trans (by ring_nf; omega))
  have hk' : K.width + K.width ≤ (100 + t) ^ 2 := by rw [Format.width_pair] at hay; omega
  have pair := (src.pair remote).comp (Peers.zipper F _ hm K K hk')
  have res := (flag.pair pair).comp (Peers.zipper F _ hm .bit (.pair K K) hay)
  exact res.mono (by decide)

theorem cheap_rows (hm : m + p + 1 ≤ n) (hm' : m' + p ≤ n)
    (h : n + w + a + b + 1 ≤ t) (ht : (Peers.desc (keyFmt a b p)).width ≤ t) (l : ℕ) :
    Cheap F n t (input m m' p w) (.vec (m + p + 1) (Peers.desc (keyFmt a b p))) (rows a b l) 132 := by
  have hh : m + p ≤ n := by omega
  have prep := cheap_straight F hh hm' h ht l
  let z := Match.rowIndex (m + p) 1
  have spread := Peers.reindex F (Peers.desc (keyFmt a b p)) ht hh hm (fun i => (z i).1)
  have tw := Cheap.map _ (fun i : B (m + p + 1) => cheap_turn F (keyFmt a b p) (z i).2 ht)
  have finish := Peers.lift F tw hm
  have done := (prep.comp spread).comp finish
  exact done.mono (by decide)

end Unification.OmegaNetworks.Compression.Assembly.PeerLayout
end

/-!
# Global peer commands from host extents and contact lengths

The two host banks can have different sizes. The table height uses
only the logarithm of the number of dyadic levels.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.PeerLayout

open Coloring
open scoped Classical
variable {m V k m' V' k' d p w : ℕ}

def height (m k m' k' p : ℕ) := max m m' + bits k k' + p + 2
def size (m k m' k' p w : ℕ) :=
  let n := height m k m' k' p
  16 * (max k k' + 2) * (2 ^ n * (101 + 5 * n + w) ^ 134)

theorem count_bound (hd : d ≤ 2 ^ p) (i : (P m V k m' V' k').Level (max k k') d) :
    (P m V k m' V' k').count _ d i ≤ height m k m' k' p := by
  let K := keyFmt (max m m') (bits k k') p
  let e := ((P m V k m' V' k').codePort i (host _ _ _ _ _ _) hd).trans K.serial.toEmbedding
  have h := Fintype.card_le_of_injective e e.injective
  rw [Fintype.card_fin] at h
  have he : height m k m' k' p = K.width + 1 := by simp [K, height, keyFmt, Bank.pairCode, hostFmt]; omega
  unfold Bank.count
  apply Nat.clog_le_of_le_pow
  rw [he, pow_succ]
  have := Nat.two_pow_pos K.width
  omega

private theorem level_cost (F : Type) [Field F] (hd : d ≤ 2 ^ p)
    (i : (P m V k m' V' k').Level (max k k') d) :
    let n := height m k m' k' p
    Cheap F n (1 + 5 * n + w) (input m m' p w) (Perm ((P m V k m' V' k').count _ d i))
      (fun x => control (V := V) (k := k) (V' := V') (k' := k') hd x i) 134 := by
  intro n
  let t := 1 + 5 * n + w
  let K := keyFmt (max m m') (bits k k') p
  let q := (P m V k m' V' k').count _ d i
  have hK : K.width ≤ n := by simp [K, keyFmt, Bank.pairCode, hostFmt, n, height]; omega
  have hq : q ≤ n := count_bound hd i
  have h₁ : m + p + 1 ≤ n := by unfold n height; omega
  have h₂ : m' + p ≤ n := by unfold n height; omega
  have h₃ : n + w + max m m' + bits k k' + 1 ≤ t := by unfold t n height; omega
  have h₄ : (Peers.desc K).width ≤ t := by simp only [Peers.desc, Format.width_pair]; change 1 + (K.width + K.width) ≤ _; omega
  have gen := cheap_rows F h₁ h₂ h₃ h₄ i.1.val
  have hn : Peers.height (m + p + 1) q K ≤ n := max_le h₁ (max_le hq hK)
  have ht : Peers.width (m + p + 1) q K ≤ t := by unfold Peers.width; omega
  let tab := (P m V k m' V' k').portTable i (host _ _ _ _ _ _) hd
  have dec := (Peers.lift F (Peers.cheap_decode F (m + p + 1) K tab) hn).widen ht
  exact (gen.comp dec).mono (by decide)

private theorem broadcast {F I : Type} [Field F] [Fintype I] {u : ℕ} {L : Set (Table F)}
    (hu : 3 ≤ u) (A : Format) (X : I → Format) (f : A.obj → (Fmt.pi X).obj) (J C : ℕ)
    (hI : Fintype.card I ≤ J + 1) (hA : A.width ≤ C)
    (hslot : ∀ i : I, Map F u L A (X i) (fun x => f x i) (4 * C)) :
    Map F u L A (Fmt.pi X) f (16 * (J + 2) * C) := by
  let R := Fmt.pi (fun _ : I => A)
  have hc := Map.family hslot
  have copy : Circuit F A R (fun x _ => x) (A.width + 2 * R.width) :=
    Circuit.project (A := A) (D := R) (fun v => v.2) (fun _ _ => rfl)
  have h := ((Map.circuit (L := L) hu copy).comp hc)
  have hR : R.width ≤ (J + 1) * C := by
    simp only [R, Fmt.width_pi, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    exact Nat.mul_le_mul hI hA
  refine h.mono ?_
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  linarith only [hR, hA, Nat.mul_le_mul_right C hI, Nat.zero_le (J * C), Nat.zero_le C]

theorem realize {F : Type} [Field F] {u : ℕ} {L : Set (Table F)} (hu : 3 ≤ u) (hd : d ≤ 2 ^ p) :
    Map F u L (input m m' p w) (S m V k m' V' k' d).peers (control hd) (size m k m' k' p w) := by
  let n := height m k m' k' p
  let t := 1 + 5 * n + w
  let C := 2 ^ n * (100 + t) ^ 134
  let A := input m m' p w
  let Z := S m V k m' V' k' d
  let I := Z.Levels
  have hslot (i : I) : Map F u L A (Perm (Z.count i))
      (fun x => control (V := V) (k := k) (V' := V') (k' := k') hd x i) (4 * C) := by
    obtain ⟨r, hr, hb⟩ := level_cost F hd i (w := w)
    change _ + _ + r ≤ C at hb
    have H := Map.circuit (L := L) hu hr
    have ht : r ≤ C := (Nat.le_add_left _ _).trans hb
    exact H.mono (Nat.mul_le_mul_left 4 ht)
  have hI : Fintype.card I ≤ max k k' + 1 := by
    let f : Z.Levels → Fin (max k k' + 1) := fun i => i.1
    have hf : Function.Injective f := Subtype.val_injective
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf
  have hA : A.width ≤ C := by
    unfold A C
    refine (input_bound (n := n) (t := t) (by unfold n height; omega)
      (by unfold n height; omega) (by unfold t; omega) (by unfold t; omega)).trans ?_
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))
  have he : size m k m' k' p w = 16 * (max k k' + 2) * C := by
    unfold size
    dsimp only
    rw [show 101 + 5 * height m k m' k' p + w = 100 + t by unfold t n; omega]
  rw [he]
  have done := broadcast (F := F) (L := L) hu A (fun i : I => Perm (Z.count i))
    (control (m := m) (m' := m') (V := V) (k := k) (V' := V') (k' := k') (w := w) hd) (max k k') C hI hA hslot
  dsimp only [I, Z, A] at done
  unfold Channels.peers
  exact done

/-- Polynomial overhead above the number of padded contacts. -/
theorem size_le {t : ℕ} (hm : max m m' ≤ t) (hk : max k k' ≤ t)
    (hp : p ≤ t) (hw : w ≤ t) :
    size m k m' k' p w ≤ 2 ^ (max m m' + p) * (100 + t) ^ 274 := by
  let n := height m k m' k' p
  let a := 100 + t
  have hb : 2 ^ bits k k' ≤ 2 * (max k k' + 1) := Transcript.pow_clog_le_twice (by omega)
  have hc := Nat.lt_two_pow_self (n := bits k k')
  have hn : n ≤ 4 * t + 4 := by unfold n height; omega
  have hu : 101 + 5 * n + w ≤ a ^ 2 := by unfold a; ring_nf; omega
  have hv : 16 * (max k k' + 2) ≤ a ^ 2 := by unfold a; ring_nf; omega
  have ha : 2 ^ (bits k k' + 2) ≤ a ^ 4 := by
    have hh : 2 ^ bits k k' * 4 ≤ a ^ 2 := by unfold a; ring_nf; omega
    rw [pow_add]
    exact hh.trans (Nat.pow_le_pow_right (by omega) (by decide))
  have he : 2 ^ n = 2 ^ (max m m' + p) * 2 ^ (bits k k' + 2) := by
    rw [← pow_add]; congr 1; unfold n height; omega
  change 16 * (max k k' + 2) * (2 ^ n * (101 + 5 * n + w) ^ 134) ≤ _
  rw [he]
  calc
    _ ≤ a ^ 2 * ((2 ^ (max m m' + p) * a ^ 4) * (a ^ 2) ^ 134) :=
      Nat.mul_le_mul hv (Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) (Nat.pow_le_pow_left hu 134))
    _ = _ := by rw [← pow_mul, mul_assoc _ (a ^ 4), mul_left_comm, ← pow_add, ← pow_add]

end Unification.OmegaNetworks.Compression.Assembly.PeerLayout
end

/-!
# Compiling a payload transfer

The global list has one entry per contact. Locally the address
stream is supplied as disjoint intervals, without a global
address for each transmitted bit.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Payload.Script

open Coloring PeerLayout
open scoped Classical
variable {m V k m' V' k' d p w n : ℕ} (hd : d ≤ 2 ^ p)

private def prepare : (Out m V k m' V' k' p w n).obj →
    ((S m V k m' V' k' d).shortControl (fun _ => n)).obj :=
  Prod.map (PeerLayout.P m V k m' V' k').distribute (Prod.map (PeerLayout.control hd) mask)

def command : (Out m V k m' V' k' p w n).obj → (S m V k m' V' k' d).control.obj :=
  (S m V k m' V' k' d).expandControl (fun _ => n) (fun _ => id)
    ((PeerLayout.P m V k m' V' k').sentinel (max k k') d) ∘ prepare hd

private def setupCost (m V k m' V' k' d p w n : ℕ) :=
  (PeerLayout.P m V k m' V' k').distributionCost (max k k') d w p n +
    (PeerLayout.size m k m' k' p w + 8000 * (k' + 2) * (Fmt.payload m' V' k').width)

def commandCost (m V k m' V' k' d p w n : ℕ) :=
  setupCost m V k m' V' k' d p w n + (S m V k m' V' k' d).expandCost (fun _ => n)

private theorem setup_net {F : Type} [Field F] {u : ℕ} {L : Set (Table F)} (hu : 3 ≤ u) :
    Map F u L (Out m V k m' V' k' p w n) ((S m V k m' V' k' d).shortControl (fun _ => n))
      (prepare hd) (setupCost m V k m' V' k' d p w n) := by
  let b := PeerLayout.P m V k m' V' k'
  have hk (i : b.Slot) : b.depth i ≤ max k k' := by
    rcases i with i | i
    · exact (Nat.lt_succ_iff.mp i.1.isLt).trans (le_max_left _ _)
    · exact (Nat.lt_succ_iff.mp i.1.isLt).trans (le_max_right _ _)
  have ha := b.distribute_net (max k k') d w p n (F := F) (L := L) hu hk
  have hp := PeerLayout.realize (F := F) (L := L) (m := m) (m' := m') (V := V) (V' := V')
    (k := k) (k' := k') (w := w) hu hd
  have hm := mask_net (F := F) (L := L) (m := m') (V := V') (k := k') hu
  have h := ha.par (hp.par hm)
  intro a b i j
  exact h a b i j

theorem command_net {F : Type} [Field F] {u : ℕ} {L : Set (Table F)} (hu : 3 ≤ u) :
    Map F u L (Out m V k m' V' k' p w n) (S m V k m' V' k' d).control
      (command hd) (commandCost m V k m' V' k' d p w n) := by
  have h := setup_net (m := m) (m' := m') (V := V) (V' := V') (k := k) (k' := k')
    (w := w) (n := n) hd (F := F) (L := L) hu
  have he := (S m V k m' V' k' d).expand_control (fun _ => n) (F := F) (L := L) hu
    (fun _ => id) ((PeerLayout.P m V k m' V' k').sentinel (max k k') d)
  exact h.comp he

variable {x : Payload m V k} {y : Payload m' V' k'} (M : Traffic x y d)

theorem represents {q : (Script m m' p w n).obj} (hq : PeerLayout.Fits M hd q.1)
    (h : M.links.Pieces hd (pack q).1) : M.links.Represents (command hd (pack q)) := by
  have hm : mask (pack (V := V) (k := k) (V' := V') (k' := k') q).2.2 = M.links.pad := by
    rw [Script.lengths hq]
    exact funext y.mask_eq
  have he : prepare hd (pack q) = ((PeerLayout.P m V k m' V' k').distribute (pack q).1, M.links.plan.control.2) :=
    Prod.ext rfl (Prod.ext hq.correct hm)
  rw [command, Function.comp_apply, he]
  exact Bank.Links.Runs.represents (fun _ => n) M.links _ h.runs

end Unification.OmegaNetworks.Compression.Assembly.Payload.Script
end

/-! Two independent host redistributions and fixed reindexings of the metadata. -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Payload.Script
open Coloring Transcript

abbrev first (m m' p w n : ℕ) :=
  Format.pair (.pair (Redistribute.input m w (item w p n)) (Redistribute.input m' w (item w p n)))
    (PeerLayout.input m m' p w)

abbrev moved (m V k m' V' k' p w n : ℕ) :=
  Format.pair (.pair (Redistribute.output m V k (item w p n)) (Redistribute.output m' V' k' (item w p n)))
    (PeerLayout.input m m' p w)

abbrev staged (m V k m' V' k' p w n : ℕ) :=
  Format.pair ((payloadBank m V k m' V' k').records w p n)
    (.pair (PeerLayout.input m m' p w) (Fmt.pi (fun _ : Slot (2 ^ m') V' k' => .addr w)))

variable {F : Type} [Field F] {m V k m' V' k' p w n : ℕ}

private def firstPin : (first m m' p w n).pins → (Script m m' p w n).pins
  | .inr j => .inl j
  | .inl (.inl (.inl j)) => .inl (.inl (.inl (.inl j)))
  | .inl (.inl (.inr (i, .inl (.inl j)))) => .inl (.inl (.inl (.inr (i, j))))
  | .inl (.inl (.inr (i, .inl (.inr j)))) => .inr (.inl (i, j))
  | .inl (.inl (.inr (i, .inr j))) => .inl (.inl (.inl (.inl (i, j))))
  | .inl (.inr (.inl j)) => .inl (.inl (.inr (.inl j)))
  | .inl (.inr (.inr (i, .inl (.inl j)))) => .inl (.inl (.inr (.inr (i, j))))
  | .inl (.inr (.inr (i, .inl (.inr j)))) => .inr (.inr (i, j))
  | .inl (.inr (.inr (i, .inr j))) => .inl (.inl (.inr (.inl (i, j))))

private theorem first_net :
    Circuit F (Script m m' p w n) (first m m' p w n) (fun x => ((left x, right x), x.1))
      ((Script m m' p w n).width + 2 * (first m m' p w n).width) := by
  apply Circuit.project firstPin
  rintro x (((j | ⟨i, (t|t)|t⟩) | (j | ⟨i, (t|t)|t⟩)) | j) <;> rfl

private def stage (x : (moved m V k m' V' k' p w n).obj) :
    (staged m V k m' V' k' p w n).obj :=
  (Sum.elim (fun i => (x.1.1 i).1) (fun i => (x.1.2 i).1), x.2, fun i => (x.1.2 i).2)

private def stagePin : (staged m V k m' V' k' p w n).pins → (moved m V k m' V' k' p w n).pins
  | .inl ⟨.inl s, j⟩ => .inl (.inl ⟨s, .inl j⟩)
  | .inl ⟨.inr s, j⟩ => .inl (.inr ⟨s, .inl j⟩)
  | .inr (.inl j) => .inr j
  | .inr (.inr ⟨s, j⟩) => .inl (.inr ⟨s, .inr j⟩)

private theorem stage_net :
    Circuit F (moved m V k m' V' k' p w n) (staged m V k m' V' k' p w n) stage
      ((moved m V k m' V' k' p w n).width + 2 * (staged m V k m' V' k' p w n).width) := by
  apply Circuit.project stagePin
  rintro x (⟨s|s, j⟩|j|⟨s, j⟩) <;> rfl

variable {u v c c' : ℕ} {L : Set (Table F)}

def rawCost (m V k m' V' k' p w n v c c' : ℕ) :=
  4 * ((Script m m' p w n).width + 2 * (first m m' p w n).width) +
  (Redistribute.cost m k w v c + Redistribute.cost m' k' w v c' + 4 * (PeerLayout.input m m' p w).width) +
  4 * ((moved m V k m' V' k' p w n).width + 2 * (staged m V k m' V' k' p w n).width) +
  (4 * ((payloadBank m V k m' V' k').records w p n).width +
    (4 * (PeerLayout.input m m' p w).width + Fintype.card (Slot (2 ^ m') V' k') * (4 * (100 + (w + k' + 1)) ^ 2)))

theorem build (hu : 3 ≤ u) (ht : Radix.Tag F m v c) (ht' : Radix.Tag F m' v c')
    (ha : (item w p n).width ≤ v) :
    Map F u L (Script m m' p w n) (Out m V k m' V' k' p w n) pack (rawCost m V k m' V' k' p w n v c c') := by
  let mid := PeerLayout.input m m' p w
  have peer := Map.circuit (L := L) hu (Circuit.id F mid)
  have entries := Map.circuit (L := L) hu (Circuit.id F ((payloadBank m V k m' V' k').records w p n))
  obtain ⟨r, hr, hb⟩ := Intervals.cheap_shrink F (show w ≤ w + k' + 1 by omega) (show k' + 1 ≤ w + k' + 1 by omega)
  have hs := (Map.circuit (L := L) hu hr).mono (n := 4 * (100 + (w + k' + 1)) ^ 2) (by omega)
  have hall := Map.family (fun _ : Slot (2 ^ m') V' k' => hs)
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hall
  have r₁ := Redistribute.realize (L := L) (V := V) (k := k) (w := w) hu ht _ ha (pad w p n)
  have r₂ := Redistribute.realize (L := L) (V := V') (k := k') (w := w) hu ht' _ ha (pad w p n)
  have pre := Map.circuit (L := L) hu (first_net (F := F) (m := m) (m' := m') (p := p) (w := w) (n := n))
  have rows := pre.comp ((r₁.par r₂).par peer)
  have after := rows.comp (Map.circuit hu stage_net)
  have result := after.comp (entries.par (peer.par hall))
  exact result

end Unification.OmegaNetworks.Compression.Assembly.Payload.Script
end

/-! The cost of packing host records is linear in the transported width. -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Payload.Script
open Coloring Transcript

def cost (m k m' k' p w v c c' : ℕ) :=
  50000 * (k + k' + 2) * (c + c' + (2 ^ m + 2 ^ m') * (v + (101 + m + m' + w + k') ^ 60) + 2 ^ (m + p) * (m' + p))

variable {m V k m' V' k' p w n v c c' : ℕ}

private theorem bound (ha : (item w p n).width ≤ v) :
    rawCost m V k m' V' k' p w n v c c' ≤ cost m k m' k' p w v c c' := by
  let K := k + k' + 2
  let N := 2 ^ m + 2 ^ m'
  let B := (101 + m + m' + w + k') ^ 60
  let X := c + c' + N * (v + B) + 2 ^ (m + p) * (m' + p)
  let I := (item w p n).width
  let C := Fintype.card (Slot (2 ^ m) V k)
  let C' := Fintype.card (Slot (2 ^ m') V' k')
  let a := (Fragments.Input w p n).width
  let P := (PeerLayout.input m m' p w).width
  have hi : I = a + w := by simp only [I, a, Format.width_pair, Format.width_addr]
  have hv : N * I ≤ N * (v + B) := Nat.mul_le_mul_left _ (ha.trans (Nat.le_add_right _ _))
  have hs : (Script m m' p w n).width ≤ X := by
    have e : (Script m m' p w n).width = N * I + 2 ^ (m + p) * (m' + p) := by
      simp only [Script, PeerLayout.input, PeerLayout.lengths, I, Fragments.Input,
        Format.width_pair, Format.width_vec, Format.width_addr, N]
      ring
    rw [e]
    unfold X
    omega
  have hP : P ≤ X := by
    rw [Format.width_pair] at hs
    exact (Nat.le_add_right _ _).trans hs
  have hf : (first m m' p w n).width ≤ 3 * X := by
    have e : (first m m' p w n).width = N * (w + I) + P := by
      simp only [first, Redistribute.input, Format.width_pair, Format.width_vec, Format.width_addr, N, I, P]
      ring
    rw [e]
    have hb : N * (w + I) ≤ 2 * X := calc
      _ ≤ N * (2 * I) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := by rw [mul_left_comm]; exact Nat.mul_le_mul_left _ (hv.trans (by unfold X; omega))
    omega
  have hb : C + C' ≤ K * N := by
    unfold C C' N
    rw [mul_add]
    exact Nat.add_le_add ((Transcript.card_slots ..).trans (Nat.mul_le_mul_right _ (by omega)))
      ((Transcript.card_slots ..).trans (Nat.mul_le_mul_right _ (by omega)))
  have hh : (C + C') * (I + B) ≤ K * X := calc
    _ ≤ (K * N) * (v + B) := Nat.mul_le_mul hb (Nat.add_le_add_right ha _)
    _ ≤ _ := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (by unfold X; omega)
  have hrec : ((payloadBank m V k m' V' k').records w p n).width = (C + C') * a := by
    simp only [Bank.records, Fmt.width_pi, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    change Fintype.card (Slot (2 ^ m) V k ⊕ Slot (2 ^ m') V' k') * a = _
    rw [Fintype.card_sum]
  have hmove : (moved m V k m' V' k' p w n).width = (C + C') * I + P := by
    simp only [I, C, C', P, moved, Format.width_pair, Redistribute.output, Fmt.width_pi, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, add_mul]
  have hstage : (staged m V k m' V' k' p w n).width = (C + C') * a + (P + C' * w) := by
    unfold staged
    rw [Format.width_pair, hrec, Format.width_pair, Fmt.width_pi]
    simp only [Format.width_addr, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rfl
  have hpow : (100 + (w + k' + 1)) ^ 2 ≤ B :=
    (Nat.pow_le_pow_left (by omega : 100 + (w + k' + 1) ≤ 101 + m + m' + w + k') _).trans
      (Nat.pow_le_pow_right (by omega) (by decide))
  have hr (l b c₀ : ℕ) (hl : l ≤ m + m') (hn : 2 ^ l ≤ N) (hb : b + 1 ≤ K) (hc : c₀ ≤ c + c') :
      Redistribute.cost l b w v c₀ ≤ 10000 * (K * X) := by
    have hp : (101 + l + w) ^ 60 ≤ B := Nat.pow_le_pow_left (by omega) _
    have hle : Redistribute.budget l w v ≤ N * (v + B) := Nat.mul_le_mul hn (Nat.add_le_add_left hp v)
    unfold Redistribute.cost
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hb ((Nat.add_le_add hc hle).trans (Nat.le_add_right _ _)))
  have hr₁ := hr m k c (by omega) (Nat.le_add_right _ _) (by omega) (by omega)
  have hr₂ := hr m' k' c' (by omega) (Nat.le_add_left _ _) (by omega) (by omega)
  have hX : X ≤ K * X := Nat.le_mul_of_pos_left _ (by omega)
  have hsize : cost m k m' k' p w v c c' = 50000 * (K * X) := mul_assoc ..
  unfold rawCost
  rw [hsize, hrec, hstage, hmove]
  have he := Nat.mul_le_mul_left C' hpow
  rw [hi] at hh ⊢
  linarith only [he, hh, hr₁, hr₂, hX, hP, hf, hs, Nat.zero_le (C * w), Nat.zero_le (C' * w),
    Nat.zero_le (C * B), Nat.zero_le (C' * B), Nat.zero_le ((C + C') * a), Nat.zero_le (K * X)]

theorem realize {F : Type} [Field F] {u : ℕ} {L : Set (Table F)}
    (hu : 3 ≤ u) (ht : Radix.Tag F m v c) (ht' : Radix.Tag F m' v c')
    (ha : (item w p n).width ≤ v) :
    Map F u L (Script m m' p w n) (Out m V k m' V' k' p w n) pack (cost m k m' k' p w v c c') :=
  (build hu ht ht' ha).mono (bound ha)

end Unification.OmegaNetworks.Compression.Assembly.Payload.Script
end

/-! # Correctness criteria on logical host records -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Payload.Script

open Coloring
open scoped Classical
variable {m V k m' V' k' d p w n : ℕ} {x : Payload m V k} {y : Payload m' V' k'}
  {M : Traffic x y d} {hd : d ≤ 2 ^ p} {q : (Script m m' p w n).obj}

structure Bounds (z : (Fragments.Input w p n).obj) : Prop where
  inside : ∀ i, let a := z.2 i
    a.2.1.val + a.2.2.1.val ≤ (z.1 a.1).val
  apart : ∀ i j t, (z.2 i).1 = (z.2 j).1 →
    Intervals.covers (z.2 i).2 t → Intervals.covers (z.2 j).2 t → j = i

def At (z : B n → (Fragments.Entry w p).obj) (port : B p) (pos value : ℕ) : Prop :=
  ∃ i, (z i).1 = port ∧ Intervals.covers (z i).2 pos ∧
    (z i).2.2.2.val + (pos - (z i).2.1.val) = value

structure Valid (M : Traffic x y d) (hd : d ≤ 2 ^ p) (q : (Script m m' p w n).obj) : Prop where
  peer : PeerLayout.Fits M hd q.1
  left : ∀ s, Bounds (q.1.1.1.2 s, q.2.1 s)
  right : ∀ s, Bounds (q.1.1.2.2 s, q.2.2 s)
  send : ∀ e j, At (q.2.1 (M.src e).1) ((M.src e).2.castLE hd) j.val (M.send e j).val
  get : ∀ e j, At (q.2.2 (M.dst e).1) ((M.dst e).2.castLE hd) j.val (M.get e j).val

theorem Valid.pieces (h : Valid M hd q) : M.links.Pieces hd (pack q).1 := by
  let t := pack (V := V) (k := k) (V' := V') (k' := k') q
  have hempty : Bounds (empty w p n) := by
    constructor
    · simp [empty]
    · simp [Intervals.covers, empty]
  have hs (s) : Bounds (t.1 s) := by
    unfold t
    rcases s with s | s
    · cases he : x.seat.read s with
      | none => rw [empty_source h.peer s he]; exact hempty
      | some a => rw [(x.seat.valid _ _).mp he, source h.peer a]; exact h.left a
    · cases he : y.seat.read s with
      | none => rw [empty_destination h.peer s he]; exact hempty
      | some a => rw [(y.seat.valid _ _).mp he, destination h.peer a]; exact h.right a
  refine ⟨fits h.peer, fun s => (hs s).inside, fun s => (hs s).apart, ?_⟩
  rintro ⟨e, _|_⟩ j
  · change At (t.1 (.inl (x.seat.write (M.src e).1))).2 ((M.src e).2.castLE hd) j.val (M.send e j).val
    unfold t
    rw [source h.peer]
    exact h.send _ _
  · change At (t.1 (.inr (y.seat.write (M.dst e).1))).2 ((M.dst e).2.castLE hd) j.val (M.get e j).val
    unfold t
    rw [destination h.peer]
    exact h.get _ _

def decode (hd : d ≤ 2 ^ p) : (Script m m' p w n).obj →
    (PeerLayout.S m V k m' V' k' d).control.obj := command hd ∘ pack

theorem Valid.represents (h : Valid M hd q) : M.links.Represents (decode hd q) :=
  Script.represents hd M h.peer h.pieces

theorem Valid.carries (h : Valid M hd q) (a : (Fmt.payload m V k).obj) (b : (Fmt.payload m' V' k').obj) :
    (PeerLayout.S m V k m' V' k' d).Carries (decode hd q) a b ↔ M.links.Matches a b :=
  Bank.Links.Represents.carries M.links h.represents a b

theorem decode_net {F : Type} [Field F] {u : ℕ} {L : Set (Table F)} {v c c' : ℕ}
    (hu : 3 ≤ u) (hd : d ≤ 2 ^ p) (ht : Radix.Tag F m v c) (ht' : Radix.Tag F m' v c')
    (ha : (item w p n).width ≤ v) :
    Map F u L (Script m m' p w n) (PeerLayout.S m V k m' V' k' d).control
      (decode hd) (cost m k m' k' p w v c c' + commandCost m V k m' V' k' d p w n) := by
  have h := realize (V := V) (V' := V') (k := k) (k' := k') (L := L) hu ht ht' ha
  have hc := command_net (m := m) (m' := m') (V := V) (V' := V') (k := k) (k' := k')
    (w := w) (n := n) hd (F := F) (L := L) hu
  unfold decode
  exact h.comp hc

end Unification.OmegaNetworks.Compression.Assembly.Payload.Script
end

/-! The positive spans of each contact partition its channel positions. -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.SpanPlan
open Coloring Finset

variable {w p n : ℕ} (x : (Input w p n).obj)

abbrev port (i : B n) := (x i).1
abbrev len (i : B n) := (x i).2.1.val
abbrev pos (i : B n) := (x i).2.2.1
abbrev offset (i : B n) := (x i).2.2.2.val
def extent (c : B p) := ((pack x).1 c).val
def start (i : B n) := ((pack x).2 i).2.1.val

def Unique : Prop := ∀ i j, 0 < len x i → 0 < len x j →
  port x i = port x j → pos x i = pos x j → i = j

theorem inside (hx : Fits x) (i : B n) : start x i + len x i ≤ extent x (port x i) := by
  rw [start, starts _ hx, extent, lengths _ hx]
  let f := univ.filter fun j => port x j = port x i ∧ pos x j < pos x i
  change (∑ j ∈ f, len x j) + len x i ≤ _
  rw [add_comm, ← sum_insert (by simp [f] : i ∉ f)]
  exact sum_le_sum_of_subset (insert_subset (by simp) (by
    intro j hj
    simpa using (mem_filter.mp hj).2.1))

theorem earlier_le (hx : Fits x) {i j : B n} (hc : port x i = port x j)
    (ho : pos x i < pos x j) : start x i + len x i ≤ start x j := by
  rw [start, start, starts _ hx, starts _ hx]
  let f := univ.filter fun u => port x u = port x i ∧ pos x u < pos x i
  change (∑ u ∈ f, len x u) + len x i ≤ _
  rw [add_comm, ← sum_insert (by simp [f] : i ∉ f)]
  refine sum_le_sum_of_subset (insert_subset (mem_filter.mpr ⟨mem_univ _, hc, ho⟩) ?_)
  intro u hu
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2.1.trans hc, (mem_filter.mp hu).2.2.trans ho⟩

theorem bounds (hx : Fits x) (hu : Unique x) : Payload.Script.Bounds (pack x) := by
  refine ⟨inside _ hx, fun i j t h hi hj => ?_⟩
  change port x i = port x j at h
  change start x i ≤ t ∧ t < start x i + len x i at hi
  change start x j ≤ t ∧ t < start x j + len x j at hj
  rcases lt_trichotomy (pos x i) (pos x j) with hlt|he|hgt
  · have := earlier_le x hx h hlt
    omega
  · exact (hu _ _ (by omega) (by omega) h he).symm
  · have := earlier_le x hx h.symm hgt
    omega

abbrev Block (c : B p) := Σ i : {i // port x i = c}, Fin (len x i.val)

def index (hx : Fits x) (c : B p) (i : Block x c) : Fin (extent x c) :=
  ⟨start x i.1.val + i.2.val, (Nat.add_lt_add_left i.2.isLt _).trans_le
    ((inside x hx _).trans_eq (congrArg (extent x) i.1.2))⟩

theorem index_covers (hx : Fits x) (c : B p) (i : Block x c) :
    Intervals.covers ((pack x).2 i.1.val).2 (index x hx c i).val :=
  ⟨Nat.le_add_right _ _, Nat.add_lt_add_left i.2.isLt _⟩

theorem index_bijective (hx : Fits x) (hu : Unique x) (c : B p) :
    Function.Bijective (index x hx c) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · rintro ⟨i, a⟩ ⟨j, b⟩ he
    have ha := index_covers x hx c ⟨i, a⟩
    have hb := index_covers x hx c ⟨j, b⟩
    rw [he] at ha
    have eq : j = i := Subtype.ext ((bounds x hx hu).apart i.val j.val _ (i.2.trans j.2.symm) ha hb)
    subst j
    have h := congrArg Fin.val he
    have : a = b := Fin.ext (Nat.add_left_cancel h)
    rw [this]
  · simp only [Block, Fintype.card_sigma, Fintype.card_fin]
    rw [extent, lengths _ hx]
    exact (sum_subtype _ (by simp) (len x)).symm

def channel (hx : Fits x) (hu : Unique x) (c : B p) : Block x c ≃ Fin (extent x c) :=
  Equiv.ofBijective (index x hx c) (index_bijective x hx hu c)

end Unification.OmegaNetworks.Compression.Assembly.SpanPlan
end

/-! Local bank conditions for one side of a payload transfer. -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.SpanPlan

open Coloring Finset
variable {E : Type} {m V k d p w n : ℕ}

abbrev Rows (m w p n : ℕ) := B m → (Input w p n).obj

def name (hd : d ≤ 2 ^ p) (place : E ↪ B m × Fin d) (e : E) := (place e).2.castLE hd

def size (hd : d ≤ 2 ^ p) (place : E ↪ B m × Fin d) (x : Rows m w p n) (e : E) :=
  extent (x (place e).1) (name hd place e)

structure Side (u : Payload m V k) (hd : d ≤ 2 ^ p) (place : E ↪ B m × Fin d)
    (x : Rows m w p n) : Prop where
  fits : ∀ b, Fits (x b)
  unique : ∀ b, Unique (x b)
  bound : ∀ b i, 0 < len (x b) i → offset (x b) i + len (x b) i ≤ u.length b
  apart : ∀ b i j a t, a < len (x b) i → t < len (x b) j →
    offset (x b) i + a = offset (x b) j + t → i = j
  assigned : ∀ b i, 0 < len (x b) i → ∃ e, (place e).1 = b ∧ name hd place e = port (x b) i

def Covers (u : Payload m V k) (x : Rows m w p n) : Prop :=
  ∀ b t, t < u.length b → ∃ i a, a < len (x b) i ∧ offset (x b) i + a = t

/-- A particular occurrence of a bit on a contact. -/
def Hit (x : (Input w p n).obj) (c : B p) (t z : ℕ) : Prop :=
  ∃ i a, port x i = c ∧ a < len x i ∧ start x i + a = t ∧ offset x i + a = z

namespace Hit
variable {x : (Input w p n).obj} {c : B p} {t z z' : ℕ}

theorem at_bit (h : Hit x c t z) : Payload.Script.At (pack x).2 c t z := by
  obtain ⟨i, a, hc, ha, rfl, rfl⟩ := h
  refine ⟨i, hc, ⟨Nat.le_add_right _ _, Nat.add_lt_add_left ha _⟩, ?_⟩
  change offset x i + (start x i + a - start x i) = _
  omega

theorem determined (hx : Fits x) (hu : Unique x) (h : Hit x c t z) (h' : Hit x c t z') : z = z' := by
  obtain ⟨i, hi, ht, he⟩ := h.at_bit
  obtain ⟨j, hj, ht', he'⟩ := h'.at_bit
  have hij := (bounds x hx hu).apart i j t (hi.trans hj.symm) ht ht'
  subst j
  exact he.symm.trans he'

end Hit

namespace Side

variable {u : Payload m V k} {hd : d ≤ 2 ^ p} {place : E ↪ B m × Fin d} {x : Rows m w p n}
    (h : Side u hd place x)

include h in
theorem filled (e : E) (t : Fin (size hd place x e)) :
    ∃ v : Fin (u.length (place e).1), Hit (x (place e).1) (name hd place e) t.val v.val := by
  let Y := x (place e).1
  let c := name hd place e
  obtain ⟨⟨i, a⟩, ha⟩ := (index_bijective Y (h.fits _) (h.unique _) c).2 t
  have hb := (Nat.add_lt_add_left a.isLt (offset Y i.val)).trans_le
    (h.bound _ _ (Nat.zero_lt_of_lt a.isLt))
  exact ⟨⟨_, hb⟩, i.val, a.val, i.2, a.isLt, congrArg Fin.val ha, rfl⟩

include h in
theorem separate {e e' : E} {a b v : ℕ} (he : (place e).1 = (place e').1)
    (ha : Hit (x (place e).1) (name hd place e) a v)
    (hb : Hit (x (place e').1) (name hd place e') b v) : e = e' ∧ a = b := by
  rw [he] at ha
  obtain ⟨i, k, hi, hk, ht, hu⟩ := ha
  obtain ⟨j, l, hj, hl, ht', hu'⟩ := hb
  have hij := h.apart _ _ _ _ _ hk hl (hu.trans hu'.symm)
  subst j
  have hn : name hd place e = name hd place e' := hi.symm.trans hj
  have hkl : k = l := Nat.add_left_cancel (hu.trans hu'.symm)
  have hv := congrArg Fin.val hn
  exact ⟨place.injective (Prod.ext he (Fin.ext hv)), by rw [← ht, ← ht', hkl]⟩

def point (e : E) : Fin (size hd place x e) ↪ Fin (u.length (place e).1) where
  toFun t := (h.filled e t).choose
  inj' := by
    intro a b he
    have ha := (h.filled e a).choose_spec
    have hb := (h.filled e b).choose_spec
    change (h.filled e a).choose = (h.filled e b).choose at he
    rw [he] at ha
    exact Fin.ext (h.separate rfl ha hb).2

theorem spec (e : E) (t : Fin (size hd place x e)) :
    Hit (x (place e).1) (name hd place e) t.val (h.point e t).val :=
  (h.filled e t).choose_spec

theorem used (e : E) (i : B n) (hi : port (x (place e).1) i = name hd place e)
    (a : ℕ) (ha : a < len (x (place e).1) i) :
    ∃ t : Fin (size hd place x e), t.val = start (x (place e).1) i + a ∧
      (h.point e t).val = offset (x (place e).1) i + a := by
  let t := index _ (h.fits _) _ ⟨⟨i, hi⟩, ⟨a, ha⟩⟩
  exact ⟨t, rfl, Hit.determined (h.fits _) (h.unique _) (h.spec e t) ⟨i, a, hi, ha, rfl, rfl⟩⟩

include h in
theorem occupied (b : B m) (c : B p) (hc : 0 < extent (x b) c) :
    ∃ e, (place e).1 = b ∧ name hd place e = c := by
  obtain ⟨⟨i, a⟩, _⟩ := (index_bijective _ (h.fits b) (h.unique b) c).2 ⟨0, hc⟩
  obtain ⟨e, he, hi⟩ := h.assigned b i.val (Nat.zero_lt_of_lt a.isLt)
  exact ⟨e, he, hi.trans i.2⟩

theorem onto (hc : Covers u x) (j : u.Bit) :
    ∃ e t, (⟨(place e).1, h.point e t⟩ : u.Bit) = j := by
  obtain ⟨b, ⟨t, ht⟩⟩ := j
  obtain ⟨i, a, ha, rfl⟩ := hc b t ht
  obtain ⟨e, rfl, he⟩ := h.assigned b i (Nat.zero_lt_of_lt ha)
  obtain ⟨j, _, hj⟩ := h.used e i he.symm a ha
  exact ⟨e, j, congrArg (Sigma.mk _) (Fin.ext hj)⟩

end Side
end Unification.OmegaNetworks.Compression.Assembly.SpanPlan
end

/-! Pairing spans by order gives the same offsets at both ends. -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.SpanPlan
open Coloring Finset

variable {w p n : ℕ} (x : (Input w p n).obj)

def amount (c : B p) (o : B n) := ∑ i with port x i = c ∧ pos x i = o, len x i

theorem amount_pos (c : B p) (o : B n) (h : 0 < amount x c o) :
    ∃ i, 0 < len x i ∧ port x i = c ∧ pos x i = o := by
  obtain ⟨i, hi, he⟩ := exists_ne_zero_of_sum_ne_zero h.ne'
  exact ⟨i, Nat.pos_of_ne_zero he, (mem_filter.mp hi).2⟩

theorem amount_at (hu : Unique x) (i : B n) (hi : 0 < len x i) :
    amount x (port x i) (pos x i) = len x i := by
  refine sum_eq_single i (fun j hj hn => ?_) (by simp)
  obtain ⟨hc, ho⟩ := (mem_filter.mp hj).2
  by_contra! hz
  exact hn (hu _ _ (Nat.pos_of_ne_zero hz) hi hc ho)

private theorem grouped (c : B p) (s : Finset (B n)) :
    ∑ j ∈ s, amount x c j = ∑ i with port x i = c ∧ pos x i ∈ s, len x i := by
  simpa only [amount, filter_filter] using
    sum_fiberwise_eq_sum_filter (univ.filter (fun i => port x i = c)) s (pos x) (len x)

theorem extent_eq (h : Fits x) (c : B p) : extent x c = ∑ j, amount x c j := by
  rw [extent, lengths _ h, grouped]
  simp only [mem_univ, and_true]

theorem start_eq_sum (h : Fits x) (i : B n) :
    start x i = ∑ j ∈ Iio (pos x i), amount x (port x i) j := by
  rw [start, starts _ h, grouped]
  simp only [mem_Iio]

variable {E : Type} {m V k m' V' k' d : ℕ}

def Match (hd : d ≤ 2 ^ p) (src : E ↪ B m × Fin d) (dst : E ↪ B m' × Fin d)
    (x : Rows m w p n) (y : Rows m' w p n) : Prop :=
  ∀ e o, amount (x (src e).1) (name hd src e) o = amount (y (dst e).1) (name hd dst e) o

variable {hd : d ≤ 2 ^ p} {src : E ↪ B m × Fin d} {dst : E ↪ B m' × Fin d}
    {x : Rows m w p n} {y : Rows m' w p n} {u : Payload m V k} {v : Payload m' V' k'}
    (hx : Side u hd src x) (hy : Side v hd dst y) (h : Match hd src dst x y)

include hx hy h in
theorem Match.size_eq (e : E) : size hd src x e = size hd dst y e := by
  unfold size
  rw [extent_eq _ (hx.fits _), extent_eq _ (hy.fits _)]
  exact sum_congr rfl fun j _ => h e j

structure Paired (hd : d ≤ 2 ^ p) (src : E ↪ B m × Fin d) (dst : E ↪ B m' × Fin d)
    (x : Rows m w p n) (y : Rows m' w p n) (e : E) (i j : B n) : Prop where
  source : port (x (src e).1) i = name hd src e
  target : port (y (dst e).1) j = name hd dst e
  order : pos (x (src e).1) i = pos (y (dst e).1) j
  left : 0 < len (x (src e).1) i
  right : 0 < len (y (dst e).1) j

include hx hy h in
theorem Match.aligned {e : E} {i j : B n} (hp : Paired hd src dst x y e i j) :
    len (x (src e).1) i = len (y (dst e).1) j ∧ start (x (src e).1) i = start (y (dst e).1) j := by
  constructor
  · rw [← amount_at _ (hx.unique _) i hp.left, ← amount_at _ (hy.unique _) j hp.right,
      hp.source, hp.target, hp.order]
    exact h _ _
  · rw [start_eq_sum _ (hx.fits _), start_eq_sum _ (hy.fits _), hp.source, hp.target, hp.order]
    exact sum_congr rfl fun j _ => h e j

include hx h in
theorem Match.partner {e : E} {i : B n} (hc : port (x (src e).1) i = name hd src e)
    (hi : 0 < len (x (src e).1) i) : ∃ j, Paired hd src dst x y e i j := by
  have he := amount_at _ (hx.unique _) i hi
  rw [hc, h] at he
  obtain ⟨j, hj, hc', ho⟩ := amount_pos _ _ _ (he.symm ▸ hi)
  exact ⟨j, hc, hc', ho.symm, hi, hj⟩

end Unification.OmegaNetworks.Compression.Assembly.SpanPlan
end

/-! Construct actual payload transfers from matched local span lists. -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.SpanPlan
open Coloring

variable {E : Type} {w p n m V k m' V' k' d : ℕ}
variable {hd : d ≤ 2 ^ p} {src : E ↪ B m × Fin d} {dst : E ↪ B m' × Fin d}
    {x : Rows m w p n} {y : Rows m' w p n} {u : Payload m V k} {v : Payload m' V' k'}
    (hx : Side u hd src x) (hy : Side v hd dst y) (h : Match hd src dst x y) (hc : Covers v y)

def traffic : Payload.Traffic u v d where
  E := E
  src := src
  dst := dst
  length := size hd src x
  send := hx.point
  get e := (finCongr (h.size_eq hx hy e)).toEmbedding.trans (hy.point e)
  disjoint_send e e' i j he hv := hx.separate he (hx.spec e i) (hv.symm ▸ hx.spec e' j)
  disjoint_get e e' i j he hv := by
    let i' := i.cast (h.size_eq hx hy e)
    let j' := j.cast (h.size_eq hx hy e')
    change (hy.point e i').val = (hy.point e' j').val at hv
    exact hy.separate he (hy.spec e i') (hv.symm ▸ hy.spec e' j')
  covers j := by
    obtain ⟨e, t, ht⟩ := hy.onto hc j
    exact ⟨e, t.cast (h.size_eq hx hy e).symm, ht⟩

def assemble (u : B m → B w) (v : B m' → B w) (x : Rows m w p n) (y : Rows m' w p n)
    (peer : B (m + p) → B (m' + p)) : (Payload.Script m m' p w n).obj :=
  ((((u, fun i => (pack (x i)).1), (v, fun i => (pack (y i)).1)), peer),
    (fun i => (pack (x i)).2), (fun i => (pack (y i)).2))

theorem valid (a : B m → B w) (b : B m' → B w) (peer : B (m + p) → B (m' + p))
    (ha : ∀ i, (a i).val = u.length i) (hb : ∀ i, (b i).val = v.length i)
    (hp : ∀ e, 0 < size hd src x e → peer (PeerLayout.post hd (src e)) = PeerLayout.post hd (dst e)) :
    Payload.Script.Valid (traffic hx hy h hc) hd (assemble a b x y peer) := by
  refine ⟨⟨ha, hb, fun _ => rfl, fun e => (h.size_eq hx hy e).symm,
    hx.occupied, hy.occupied, hp⟩, fun _ => bounds _ (hx.fits _) (hx.unique _),
    fun _ => bounds _ (hy.fits _) (hy.unique _), fun e j => (hx.spec e j).at_bit,
    fun e j => (hy.spec e (j.cast (h.size_eq hx hy e))).at_bit⟩

theorem get_of_paired {e : E} {i j : B n} (hp : Paired hd src dst x y e i j) {a : ℕ}
    (ha : a < len (x (src e).1) i) :
    ∃ t : Fin ((traffic hx hy h hc).length e), t.val = start (x (src e).1) i + a ∧
      ((traffic hx hy h hc).send e t).val = offset (x (src e).1) i + a ∧
      ((traffic hx hy h hc).get e t).val = offset (y (dst e).1) j + a := by
  obtain ⟨he, hs⟩ := h.aligned hx hy hp
  obtain ⟨t, ht, hu⟩ := hx.used e i hp.source a ha
  obtain ⟨r, hr, hv⟩ := hy.used e j hp.target a (ha.trans_eq he)
  have eq : t.cast (h.size_eq hx hy e) = r := Fin.ext (ht.trans (by rw [hs, hr]))
  refine ⟨t, ht, hu, ?_⟩
  change (hy.point e (t.cast (h.size_eq hx hy e))).val = _
  rwa [eq]

theorem transmission (e : E) (t : Fin ((traffic hx hy h hc).length e)) :
    ∃ i j a, Paired hd src dst x y e i j ∧ a < len (x (src e).1) i ∧
      ((traffic hx hy h hc).send e t).val = offset (x (src e).1) i + a ∧
      ((traffic hx hy h hc).get e t).val = offset (y (dst e).1) j + a := by
  obtain ⟨i, a, hp, ha, ht, _⟩ := hx.spec e t
  obtain ⟨j, hj⟩ := h.partner hx hp (Nat.zero_lt_of_lt ha)
  obtain ⟨r, hr, hs, hg⟩ := get_of_paired hx hy h hc hj ha
  rw [show t = r from Fin.ext (ht.symm.trans hr.symm)]
  exact ⟨i, j, a, hj, ha, hs, hg⟩

/-- This equivalence applies to bit equality and to arbitrary predicates
on the two bank addresses. -/
theorem carries_iff (P : E → ℕ → ℕ → Prop) :
    (∀ e t, P e ((traffic hx hy h hc).send e t).val ((traffic hx hy h hc).get e t).val) ↔
      ∀ e i j, Paired hd src dst x y e i j → ∀ a, a < len (x (src e).1) i →
        P e (offset (x (src e).1) i + a) (offset (y (dst e).1) j + a) := by
  constructor
  · intro H e i j hp a ha
    obtain ⟨t, _, hs, hg⟩ := get_of_paired hx hy h hc hp ha
    rw [← hs, ← hg]
    exact H e t
  · intro H e t
    obtain ⟨i, j, a, hp, ha, hs, hg⟩ := transmission hx hy h hc e t
    rw [hs, hg]
    exact H _ _ _ hp _ ha

end Unification.OmegaNetworks.Compression.Assembly.SpanPlan
end

/-! # Verifying a command against the two named exterior boundaries -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Scheme.Presentation
open Coloring
open scoped Classical

variable {F : Type} [Field F] {S U : Scheme F} {x : S.format.obj} {y : U.format.obj}
  {a b : Wire} {G H : Diagram F a b} (p : S.Presentation x G) (q : U.Presentation y H)
  {V k V' k' : ℕ} (hx : S.Fits x V k) (hy : U.Fits y V' k')

def transferTo := S.transfer U hx hy (p.boundary ∘ q.boundary.symm)

theorem transfer_named (i : slots a ⊕ slots b) :
    p.transferTo q hx hy (U.index y hy (q.boundary i)) = S.index x hx (p.boundary i) := by
  simp only [transferTo, transfer, Function.comp_apply, Equiv.symm_apply_apply]

variable {l w n : ℕ} (cmd : (Payload.Script S.m U.m l w n).obj)

def Supplies : Prop :=
  ∃ M : Payload.Traffic (S.payload x hx) (U.payload y hy) (2 ^ l),
    Payload.Script.Valid M le_rfl cmd ∧ ∀ e t, p.transferTo q hx hy (M.target e t) = M.source e t

variable {p q hx hy cmd}
local notation "Z" => PeerLayout.S S.m V k U.m V' k' (2 ^ l)

theorem Supplies.carries (hs : p.Supplies q hx hy cmd) (i : Val a) (j : Val b)
    (out : (Fmt.payload U.m V' k').obj) :
    (Z).Carries (Payload.Script.decode le_rfl cmd) (S.store x hx (p.exterior i j)) out ↔
      U.store y hy (q.exterior i j) = out := by
  obtain ⟨M, hv, he⟩ := hs
  have hp : (p.exterior i j ∘ (S.index x hx).symm) ∘ p.transferTo q hx hy =
      q.exterior i j ∘ (U.index y hy).symm := by
    funext z
    obtain ⟨t, rfl⟩ := (U.index y hy).surjective z
    obtain ⟨k, rfl⟩ := q.boundary.surjective t
    simp only [Function.comp_apply, transfer_named, Equiv.symm_apply_apply, exterior_boundary]
  unfold store
  exact (hv.carries _ _).trans ((M.matches_iff _ he _ _).trans (by rw [hp, eq_comm]))

end Unification.OmegaNetworks.Compression.Assembly.Scheme.Presentation
end

/-! # Compiling endpoint words for a fixed list of payload contacts -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.SpanPlan
open Coloring
open scoped Classical

abbrev Ports (m m' : ℕ) (E D : Format) := Format.pair (.vec m E) (.vec m' D)

variable {m m' w p n : ℕ} (q : B (m + p) → B (m' + p))
local notation "I" => entries w p n
local notation "R" => Row w p n
local notation "S" => Payload.Script m m' p w n

def organize (x : (Ports m m' R R).obj) : (S).obj :=
  ((((fun i => (x.1 i).1, fun i => (x.1 i).2.1), (fun i => (x.2 i).1, fun i => (x.2 i).2.1)), q),
    (fun i => (x.1 i).2.2), (fun i => (x.2 i).2.2))

def emit (x : (Ports m m' I I).obj) : (S).obj :=
  assemble (total ∘ x.1) (total ∘ x.2) (offsets ∘ x.1) (offsets ∘ x.2) q

def emitCost (m m' w p n : ℕ) :=
  (2 ^ m + 2 ^ m') * (2 ^ (n + p) * (100 + (2 * n + p + w)) ^ 140) +
    ((Ports m m' (Row w p n) (Row w p n)).width + 34 * (Payload.Script m m' p w n).width)

private theorem send (F : Type) [Field F] : Circuit F (Ports m m' R R) S (organize q)
    ((Ports m m' R R).width + 34 * (S).width) := by
  apply Window.Tile.project_const
  rintro ((((⟨i, j⟩|⟨i, j⟩)|(⟨i, j⟩|⟨i, j⟩))|⟨i, j⟩)|⟨i, j⟩|⟨i, j⟩)
  · exact .inl ⟨.inl (i, .inl j), fun _ => rfl⟩
  · exact .inl ⟨.inl (i, .inr (.inl j)), fun _ => rfl⟩
  · exact .inl ⟨.inr (i, .inl j), fun _ => rfl⟩
  · exact .inl ⟨.inr (i, .inr (.inl j)), fun _ => rfl⟩
  · exact .inr ⟨(Format.addr (m' + p)).code (q i) j, fun _ => rfl⟩
  · exact .inl ⟨.inl (i, .inr (.inr j)), fun _ => rfl⟩
  · exact .inl ⟨.inr (i, .inr (.inr j)), fun _ => rfl⟩

theorem emit_net (F : Type) [Field F] :
    Circuit F (Ports m m' I I) S (emit q) (emitCost m m' w p n) := by
  let M := 2 ^ (n + p) * (100 + (2 * n + p + w)) ^ 140
  obtain ⟨k, hk, he⟩ := cheap_entries F w p n
  have make : Circuit F I R compile M := hk.mono (by unfold M; omega)
  have both := (Circuit.map _ (fun _ : B m => make)).par (Circuit.map _ (fun _ : B m' => make))
  have go := both.comp (send (w := w) (n := n) q F)
  have equal : (organize q ∘ Prod.map (fun (x : (Format.vec m I).obj) i => compile (x i))
    (fun (x : (Format.vec m' I).obj) i => compile (x i))) = emit q := rfl
  rw [equal] at go
  simpa only [emitCost, add_mul] using go

end Unification.OmegaNetworks.Compression.Assembly.SpanPlan
end

/-!
# Returning length declarations to a parent host

Append a query for each key after all the children's messages. The
first row of each key is a live message if present and an empty query
otherwise. A separate tag excludes zero-length declarations.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.SpanPlan.Scatter
open Coloring

abbrev Family (w z n : ℕ) := Format.vec z (entries w z n)
abbrev depth (z n : ℕ) := 1 + (z + n)
abbrev Key (n : ℕ) := Format.pair .bit (.addr n)

variable {z n w : ℕ}

def address : B (depth z n) ≃ B 1 × B z × B n :=
  (Assembly.Match.rowIndex 1 (z + n)).trans ((Equiv.refl _).prodCongr (Assembly.Match.rowIndex z n))

def query (i : B n) : B (depth z n) := address.symm (1, 0, i)

def body (x : (Family w z n).obj) (t : B (depth z n)) : (header w z n).obj :=
  let a := address t
  if a.1 = 0 then (a.2.1, (x a.2.1 a.2.2).2) else (0, 0, a.2.2)

def mark (t : B (depth z n)) (v : (header w z n).obj) : (Key n).obj :=
  (if (address t).1 = 0 then decide (v.2.1 = 0) else false, v.2.2)

def keys (x : (Family w z n).obj) := (Key n).keys (fun t => mark t (body x t))

def run (x : (Family w z n).obj) (i : B n) := body x (groupFirst (keys x) (query i))

private theorem first_key (x : (Family w z n).obj) (i : B n) :
    let t := groupFirst (keys x) (query i)
    mark t (body x t) = (false, i) := by
  have h := (Key n).serial.injective (first_spec (keys x) (query i)).1
  exact h.trans (by simp [mark, query, body])

theorem origin (x : (Family w z n).obj) (i : B n) (hi : 0 < (run x i).2.1.val) :
    ∃ c j, 0 < (x c j).2.1.val ∧ (x c j).2.2 = i ∧ run x i = (c, (x c j).2) := by
  let t := groupFirst (keys x) (query i)
  change 0 < (body x t).2.1.val at hi
  by_cases he : (address t).1 = 0
  · have hk : (body x t).2.2 = i := congrArg Prod.snd (first_key x i)
    simp only [body, he, ite_true] at hi hk
    exact ⟨_, _, hi, hk, ite_eq_left he⟩
  · simp [body, he] at hi

theorem positive (x : (Family w z n).obj) (c : B z) (j : B n)
    (hj : 0 < (x c j).2.1.val) : 0 < (run x (x c j).2.2).2.1.val := by
  let i := (x c j).2.2
  let t := groupFirst (keys x) (query i)
  let r : B (depth z n) := address.symm (0, c, j)
  have hn : (x c j).2.1 ≠ 0 := (show 0 < (x c j).2.1 from hj).ne'
  have eq : keys x r = keys x (query i) := by
    simp [keys, Format.keys, r, query, mark, body, hn, i]
  have hle : t ≤ r := (first_spec _ _).2 _ eq
  have he : (address t).1 = 0 := by
    by_contra he
    apply hle.not_gt
    rw [← address.symm_apply_apply t]
    exact (Scheme.rowIndex_lt _ _).mpr (.inl (pos_iff_ne_zero.mpr he))
  have hk : (mark t (body x t)).1 = false := congrArg Prod.fst (first_key x i)
  simp only [mark, he, ite_true, decide_eq_false_iff_not] at hk
  exact (show 0 < (body x t).2.1 from pos_iff_ne_zero.mpr hk)

end Unification.OmegaNetworks.Compression.Assembly.SpanPlan.Scatter
end

/-! # Moving old exterior spans to subintervals of new exterior spans -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.SpanPlan
open Coloring
open scoped Classical

variable {F : Type} [Field F] {S U : Scheme F} {x : S.format.obj} {y : U.format.obj}
  {a b : Wire} {G H : Diagram F a b} (p : S.Presentation x G) (q : U.Presentation y H)
  {z w n : ℕ}

abbrev Entries (m w z n : ℕ) := B m → (entries w z n).obj

/-- A single contact carries all bits assigned to a given child. The
physical rows at both ends use the old row index as their pairing key. -/
structure Spec (child : B U.m ≃ B S.m × B z) (shift : S.Span → U.Span)
    (skip : S.Span → ℕ) (left right : S.Span → B n)
    (send : Entries S.m w z n) (take : Entries U.m w z n) : Prop where
  parent : ∀ t, 0 < S.borderLen x t → (child (shift t).1.1).1 = t.1.1
  bits : ∀ i, let u := (p.boundary i).val; let v := (q.boundary i).val
    v.1 = shift u.1 ∧ v.2.val = skip u.1 + u.2.val
  ordered : ∀ t t', 0 < S.borderLen x t → 0 < S.borderLen x t' →
    t.1.1 = t'.1.1 → S.spanOrd t < S.spanOrd t' → left t < left t'
  merged : ∀ t t', 0 < S.borderLen x t → 0 < S.borderLen x t' →
    (shift t).1.1 = (shift t').1.1 → right t < right t' →
    U.spanOrd (shift t) < U.spanOrd (shift t') ∨
      (shift t = shift t' ∧ skip t + S.borderLen x t ≤ skip t')
  source : ∀ t, 0 < S.borderLen x t →
    let a := send t.1.1 (left t)
    a.1 = (child (shift t).1.1).2 ∧ a.2.1.val = S.borderLen x t ∧ a.2.2 = left t
  target : ∀ t, 0 < S.borderLen x t →
    let a := take (shift t).1.1 (right t)
    a.1 = 0 ∧ a.2.1.val = S.borderLen x t ∧ a.2.2 = left t
  sourceCover : ∀ v i, 0 < (send v i).2.1.val →
    ∃ t, 0 < S.borderLen x t ∧ t.1.1 = v ∧ left t = i
  targetCover : ∀ v i, 0 < (take v i).2.1.val →
    ∃ t, 0 < S.borderLen x t ∧ (shift t).1.1 = v ∧ right t = i

end Unification.OmegaNetworks.Compression.Assembly.SpanPlan
end

/-! # Comparing the physical span order with the logical bank order -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly
open Coloring Finset
open scoped Classical

namespace SpanPlan
variable {F : Type} [Field F] {S : Scheme F} {r : S.format.obj}
  {a b : Wire} {G : Diagram F a b} (p : S.Presentation r G) {z w n : ℕ}

abbrev Edge (a b : Wire) := slots a ⊕ slots b
abbrev here (i : Edge a b) := S.owner r (p.boundary i)
abbrev span (i : Edge a b) := (p.boundary i).val.1
abbrev sub (i : Edge a b) := (p.boundary i).val.2.val

structure Tiles (x : Entries S.m w z n) (row : Edge a b → B n) (off : Edge a b → ℕ) : Prop where
  bound : ∀ i, off i < (x (here p i) (row i)).2.1.val
  full : ∀ v j k, k < (x v j).2.1.val → ∃ i, here p i = v ∧ row i = j ∧ off i = k
  apart : ∀ i j, here p i = here p j → row i = row j → off i = off j → i = j
  sorted : ∀ i j, here p i = here p j → row i < row j ∨ row i = row j ∧ off i < off j →
    S.spanOrd (span p i) < S.spanOrd (span p j) ∨ span p i = span p j ∧ sub p i < sub p j

namespace Tiles
variable {p} {x : Entries S.m w z n} {row : Edge a b → B n} {off : Edge a b → ℕ}
  (h : Tiles p x row off) (v : B S.m)

private def orig (i : S.fiber r v) := p.boundary.symm i.val
private theorem local_host (i : S.fiber r v) : here p (orig (p:=p) v i) = v := by
  simp only [here, orig, Equiv.apply_symm_apply]; exact i.property

private abbrev L (x : Entries S.m w z n) (i : B n) := (x v i).2.1.val

private def tile : S.fiber r v ≃ Σ i : B n, Fin (L v x i) := by
  let g (i : S.fiber r v) := orig (p:=p) v i
  have host (i) : here p (g i) = v := local_host v i
  let f (i : S.fiber r v) : Σ j, Fin (L v x j) :=
    ⟨row (g i), ⟨off (g i), by simpa only [host] using h.bound (g i)⟩⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro i j eq
    have e := h.apart (g i) (g j) ((host i).trans (host j).symm)
      (congrArg Sigma.fst eq) (congrArg (fun a => a.2.val) eq)
    exact Subtype.ext (p.boundary.symm.injective e)
  · rintro ⟨j, k⟩
    obtain ⟨i, hi, hj, hk⟩ := h.full _ _ k.val k.isLt
    refine ⟨⟨p.boundary i, hi⟩, ?_⟩
    apply Sigma.ext
    · simpa only [f, g, orig, Equiv.symm_apply_apply] using hj
    · apply (Fin.heq_ext_iff (by simp [f, g, orig, hj])).mpr
      simpa only [f, g, orig, Equiv.symm_apply_apply] using hk

include h in
theorem total_eq : (∑ i, (x v i).2.1.val) = S.load r v := by
  simpa only [Fintype.card_sigma, Fintype.card_fin, Scheme.load] using (Fintype.card_congr (h.tile v)).symm

variable {V k : ℕ} (hs : S.Fits r V k)

omit [Field F] in
private theorem index_lt (i j : S.exposed r) (hh : S.owner r i = S.owner r j)
    (ho : S.spanOrd i.val.1 < S.spanOrd j.val.1 ∨ i.val.1 = j.val.1 ∧ i.val.2.val < j.val.2.val) :
    (S.index r hs i).2.val < (S.index r hs j).2.val := by
  rw [S.index_val, S.index_val, hh]
  rcases ho with ho|⟨eq, hij⟩
  · have less : S.spanIndex i.val.1 < S.spanIndex j.val.1 := by
      change (Match.rowIndex _ _).symm
        ((Match.rowIndex S.h S.k).symm i.val.1.1.2, i.val.1.2) <
        (Match.rowIndex _ _).symm ((Match.rowIndex S.h S.k).symm j.val.1.1.2, j.val.1.2)
      simp [Scheme.spanOrd, Scheme.row, Scheme.rowIndex_lt, Prod.ext_iff] at ho ⊢
      tauto
    have small (u : S.exposed r) : u.val.2.val < S.extent r (S.owner r u) (S.spanIndex u.val.1) := by
      simp [Scheme.extent, Scheme.owner, u.property]
    have hi := small i
    rw [hh] at hi
    exact Routing.offset_lt (S.extent r (S.owner r j)) Fin.val
      (u := ⟨_, ⟨_, hi⟩⟩) (z := ⟨_, ⟨_, small j⟩⟩) less
  · rw [congrArg S.spanIndex eq]
    exact Nat.add_lt_add_left hij _

include h in
theorem ordinal (a : Edge a b) :
    (S.index r hs (p.boundary a)).2.val =
      (∑ j with j < row a, (x (here p a) j).2.1.val) + off a := by
  let v := here p a
  let e := (h.tile v).trans ((Routing.pack (L v x) Fin.val
    (fun _ _ _ _ he => Fin.ext he)).trans (finCongr (h.total_eq v)))
  let f (q : S.fiber r v) := orig (p:=p) v q
  have key (i j : S.fiber r v) (hi : e i < e j) :
      row (f i) < row (f j) ∨ row (f i) = row (f j) ∧ off (f i) < off (f j) := by
    rcases lt_trichotomy (row (f i)) (row (f j)) with lt|eq|gt
    · exact .inl lt
    · change Routing.offset (L v x) Fin.val (row (f i)) + off (f i) <
        Routing.offset (L v x) Fin.val (row (f j)) + off (f j) at hi
      exact .inr ⟨eq, by rw [eq] at hi; omega⟩
    · exact (hi.not_gt (Routing.offset_lt (L v x) Fin.val (u := h.tile v j) (z := h.tile v i) gt)).elim
  let idx (i : S.fiber r v) : Fin (S.load r v) :=
    ⟨(S.index r hs i.val).2.val, by
      have hb := (S.index r hs i.val).2.isLt
      change _ < S.load r (S.owner r i.val) at hb
      rwa [i.property] at hb⟩
  have mono : StrictMono (idx ∘ e.symm) := by
    intro i j hij
    let u := e.symm i
    let w := e.symm j
    have ho := h.sorted (f u) (f w) ((local_host v u).trans (local_host v w).symm)
      (key u w (by simpa [u, w] using hij))
    have ea (t : S.fiber r v) : p.boundary (f t) = t.val := p.boundary.apply_symm_apply _
    change (S.index r hs u.val).2.val < (S.index r hs w.val).2.val
    apply index_lt hs _ _ (u.property.trans w.property.symm)
    unfold span sub at ho
    rwa [ea u, ea w] at ho
  let i : S.fiber r v := ⟨p.boundary a, rfl⟩
  have he := congrFun mono.eq_id (e i)
  simp only [Function.comp_apply, Equiv.symm_apply_apply, id_eq] at he
  have hi := congrArg Fin.val he
  change _ = (∑ j with j < row (f i), (x v j).2.1.val) + off (f i) at hi
  rwa [show f i = a from p.boundary.symm_apply_apply a] at hi

end Tiles
end SpanPlan
end Unification.OmegaNetworks.Compression.Assembly
end
