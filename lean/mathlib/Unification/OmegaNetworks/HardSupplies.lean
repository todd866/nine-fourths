-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local network namespace and list estimates.
import Unification.OmegaNetworks.HardFanout

/-!
# Selector validation before a partial computation

Only the first part of the network is specified on invalid selector
words. Subsequent stages need satisfy their contracts only on the
codes written by the branch selector.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly
open Coloring
open scoped Classical

universe v
variable {F : Type} [Field F] {x y : Wire} {u m n : ℕ} {L : Set (Table F)}
  {X Y : Snapshot.{v} F x y} {C D : Format}

theorem Transforms.checked (hu : 3 ≤ u) (R : Selected X Y C)
    (head : X.state → C.obj → Val x → Val y → D.obj)
    (first : Computes F u L (X.port.pair C) D
      (fun p : (X.state × C.obj) × Val x × Val y => (X.encode p.1.1 p.2.1 p.2.2, p.1.2))
      (fun p => head p.1.1 p.1.2 p.2.1 p.2.2) (fun p => if ((R.index p.1.1).read p.1.2).isSome then 1 else 0) m)
    (second : Computes F u L D Y.port
      (fun p : (Σ s, R.choice s) × Val x × Val y => head p.1.1 ((R.index p.1.1).write p.1.2) p.2.1 p.2.2)
      (fun p => Y.encode (R.next p.1.1 p.1.2) p.2.1 p.2.2)
      (fun p => R.scalar p.1.1 p.1.2) n) :
    Transforms F u L X Y (m + n + 4 * C.width) := by
  let _ := Fintype.ofFinite D.obj
  obtain ⟨f, hf, ef⟩ := first
  obtain ⟨g, hg, eg⟩ := second
  refine Transforms.of_selector hu R (hf.comp hg) fun s a b c t => ?_
  have hc := ef ((s, c), a, b)
  dsimp only at hc
  simp only [hc, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  cases h : (R.index s).read c with
  | none => simp
  | some i =>
    rw [(R.index s).valid _ _ |>.mp h]
    simp only [Option.isSome_some, ite_true, Option.elim_some, one_mul]
    exact eg (⟨s, i⟩, a, b) t

end Unification.OmegaNetworks.Assembly
end

/-! # Running a command generator and moving the named exterior bits -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly
open Coloring
open scoped Classical

variable {F : Type} [Field F] {I : Type*} {w s t : ℕ} {L : Set (Table F)}
  {X Y C A B : Format} {x : I → X.obj} {y : I → Y.obj} {c : I → C.obj}
  {a : I → A.obj} {b : I → B.obj} {weight : I → F}

theorem Computes.with_channels (h : Computes F w L X (.pair Y C) x (fun i => (y i, c i)) weight s)
    (k : Computes F w L (.pair C A) B (fun i => (c i, a i)) b (fun _ => 1) t) :
    Computes F w L (.pair X A) (.pair Y B) (fun i => (x i, a i)) (fun i => (y i, b i)) weight (s + t) := by
  let _ := Fintype.ofFinite C.obj
  obtain ⟨f, hf, he⟩ := h
  obtain ⟨g, hg, hj⟩ := k
  refine ⟨_, hf.with_channels hg, ?_⟩
  rintro i ⟨z, v⟩
  change (∑ t, f (x i) (z, t) * g (t, a i) v) =
    @ite F ((y i, b i) = (z, v)) (Classical.propDecidable _) (weight i) 0
  simp only [he, ite_mul, zero_mul]
  by_cases h : y i = z
  · simp only [Prod.mk.injEq, h, true_and, Finset.sum_ite_eq, Finset.mem_univ, ite_true, hj, mul_ite, mul_one, mul_zero]
  · simp only [Prod.mk.injEq, h, false_and, ite_false, Finset.sum_const_zero]

variable {m V k m' V' k' p l n v c₁ c₂ : ℕ}
local notation "Ch" => PeerLayout.S m V k m' V' k' (2 ^ p)
local notation "Cmd" => Payload.Script m m' p l n

def shipCost (Y : Format) (m V k m' V' k' p l n v c₁ c₂ : ℕ) :=
  4 * Y.width + (Payload.Script.cost m k m' k' p l v c₁ c₂ +
    Payload.Script.commandCost m V k m' V' k' (2 ^ p) p l n)

theorem Computes.shipped {cmd : I → (Cmd).obj} {f : I → (Fmt.payload m V k).obj}
    {g : I → (Fmt.payload m' V' k').obj}
    (h : Computes F w L X (.pair Y Cmd) x (fun i => (y i, cmd i)) weight s)
    (ok : ∀ i b, (Ch).Carries (Payload.Script.decode le_rfl (cmd i)) (f i) b ↔ g i = b)
    (hw : 3 ≤ w) (sc : Radix.Tag F m v c₁) (dt : Radix.Tag F m' v c₂)
    (room : (Payload.Script.item l p n).width ≤ v)
    (run : Kernel F w L ((Ch).control.pair (Fmt.payload m V k)) (Fmt.payload m' V' k') ((Ch).kernel F) t) :
    Computes F w L (.pair X (Fmt.payload m V k)) (.pair Y (Fmt.payload m' V' k'))
      (fun i => (x i, f i)) (fun i => (y i, g i)) weight (s + shipCost Y m V k m' V' k' p l n v c₁ c₂ + t) := by
  let action : (Cmd).obj → (Ch).control.obj := Payload.Script.decode le_rfl
  have decode := Payload.Script.decode_net (V := V) (k := k) (V' := V') (k' := k')
    (L := L) hw (le_rfl : 2 ^ p ≤ 2 ^ p) sc dt room
  have keep := Map.circuit (L := L) hw (Circuit.id F Y)
  have move := Computes.of_map (x := fun i => (y i, cmd i))
    (y := fun i => (y i, action (cmd i))) (keep.par decode) (fun _ => rfl)
  have cmds := h.comp move
  simp only [mul_one] at cmds
  apply cmds.with_channels
  let _ : DecidableEq (Fmt.payload m' V' k').obj := Classical.typeDecidableEq _
  exact ⟨_, run, fun i b => if_congr (ok i b) rfl rfl⟩

universe v
theorem Transforms.deterministic {x y : Wire} {X Y : Snapshot.{v} F x y}
    (q : X.state → Y.state) (he : ∀ i, X.eval i = Y.eval (q i))
    (h : Computes F w L X.port Y.port
      (fun p : X.state × Val x × Val y => X.encode p.1 p.2.1 p.2.2)
      (fun p => Y.encode (q p.1) p.2.1 p.2.2) (fun _ => 1) n) :
    Transforms F w L X Y n := by
  obtain ⟨k, hk, hc⟩ := h
  refine ⟨k, hk, fun i => ⟨Unit, inferInstance, fun _ => q i, fun _ => 1, ?_, ?_⟩⟩
  · intro a b; simp only [he, Fintype.sum_unique, one_mul]
  · intro a b t; simpa only [Fintype.sum_unique] using hc (i, a, b) t

end Unification.OmegaNetworks.Assembly
end

/-!
# Redistributing exposed spans to children of the same parent

A fixed table reads the old label and the block index. Its output
specifies the channel, length, and relative order at both ends.
The bank offsets are then prefix sums in the two displayed orders.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly
open Coloring
open scoped Classical

variable {F : Type} (S : Scheme F) (z w l : ℕ)

namespace SpanProgram
abbrev Paths := Format.vec l (SpanPlan.header w z (S.h + l))
abbrev Response := Format.pair (Paths S z w l) (.vec z (Paths S z w l))
abbrev Question := Format.pair (.addr S.ℓ) (.addr S.h)
abbrev Grid (A : Format) := Format.vec S.m (.vec S.h A)
abbrev Bank := SpanPlan.Ports S.m (S.m + z) (SpanPlan.entries w z (S.h + l)) (SpanPlan.entries w z (S.h + l))
end SpanProgram

abbrev SpanProgram := B S.ℓ → B S.h → (SpanProgram.Response S z w l).obj

namespace SpanProgram
variable {S z w l}
local notation "I" => Question S
local notation "O" => Response S z w l

def query (S : Scheme F) (x : S.format.obj) : (Grid S (Question S)).obj := fun v k => ((x v).2 k, k)

def reorder (x : (Grid S O).obj) : (Bank S z w l).obj :=
  (fun v j =>
    let a := Match.rowIndex S.h l j
    (x v a.1).1 a.2,
   fun v j =>
    let b := Match.rowIndex S.m z v
    let a := Match.rowIndex S.h l j
    (x b.1 a.1).2 b.2 a.2)

def peer (m z : ℕ) (i : B (m + z)) := (Match.rowIndex (m + z) z).symm (i, 0)

variable (g : SpanProgram S z w l) (x : S.format.obj)

def plan := reorder (S := S) (z := z) (w := w) (l := l) (fun v k => g ((x v).2 k) k)
abbrev send := (plan g x).1
abbrev take := (plan g x).2

def commands := SpanPlan.emit (peer S.m z) (plan g x)

variable [Field F]

def gate := lookup F I O (fun a b => @ite F (g a.1 a.2 = b) (Classical.propDecidable _) 1 0)

def size (S : Scheme F) (z w l : ℕ) := (Question S).width + (Response S z w l).width

def cost (S : Scheme F) (z w l : ℕ) :=
  4 * (S.format.width + 34 * (Grid S (Question S)).width) +
    2 ^ S.m * (2 ^ S.h * (1 + (Question S).width + (Response S z w l).width)) +
    4 * ((Grid S (Response S z w l)).width + 2 * (Bank S z w l).width) +
    4 * SpanPlan.emitCost S.m (S.m + z) w z (S.h + l)

theorem action {u : ℕ} {P : Set (Table F)} (hu : 3 ≤ u) (hw : size S z w l ≤ u) (hg : gate g ∈ P) :
    Map F u P S.format (Payload.Script S.m (S.m + z) z w (S.h + l)) (commands g) (cost S z w l) := by
  have start : Circuit F S.format (Grid S I) (query S)
      (S.format.width + 34 * (Grid S I).width) := by
    apply Window.Tile.project_const
    rintro ⟨v, k, j|j⟩
    · exact .inl ⟨(v, .inr (k, j)), fun _ => rfl⟩
    · exact .inr ⟨(Format.addr S.h).code k j, fun _ => rfl⟩
  have one : Map F u P I O (fun a => g a.1 a.2) (1 + (I).width + (O).width) := Kernel.lookup hw hg
  have all := Map.vec _ (fun _ : B S.m => Map.vec _ (fun _ : B S.h => one))
  have split : Circuit F (Grid S O) (Bank S z w l) reorder
      ((Grid S O).width + 2 * (Bank S z w l).width) := by
    let tap : (Bank S z w l).pins → (Grid S O).pins
      | .inl (v, j, t) => (v, (Match.rowIndex S.h l j).1, .inl ((Match.rowIndex S.h l j).2, t))
      | .inr (v, j, t) => ((Match.rowIndex S.m z v).1, (Match.rowIndex S.h l j).1,
          .inr ((Match.rowIndex S.m z v).2, (Match.rowIndex S.h l j).2, t))
    exact Circuit.project tap (by rintro _ (⟨v, j, t⟩|⟨v, j, t⟩) <;> rfl)
  have post := SpanPlan.emit_net (w := w) (n := S.h + l) (peer S.m z) F
  exact (((Map.circuit hu start).comp all).comp (Map.circuit hu split)).comp (Map.circuit hu post)

end SpanProgram
end Unification.OmegaNetworks.Assembly
end

/-! A sort and one parallel table read return the children's declarations. -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.SpanPlan.Scatter
open Coloring

variable (F : Type) [Field F] (w z n : ℕ)
local notation "h" => depth z n
local notation "l" => 4 + 3 * (z + n + w)
local notation "M" => header w z n
local notation "C" => Format.vec (depth z n) (header w z n)

private theorem cheap_mark (j : B h) : Cheap F 0 (l) M (Key n) (mark j) 20 := by
  have ha : (M).width ≤ 2 ^ 0 * (100 + (l)) ^ 1 := by simp [header]; omega
  have hw : (Format.addr w).width ≤ 2 ^ 0 * (100 + (l)) ^ 1 := by simp; omega
  have hb : Format.bit.width ≤ 2 ^ 0 * (100 + (l)) ^ 1 := by simp; omega
  have i := Cheap.id F ha
  unfold mark
  by_cases he : (address j).1 = 0
  · simp only [ite_eq_left he]
    have eq := (i.snd.fst.pair (Cheap.const F ha hw 0)).comp (cheap_eq F (show w ≤ l by omega))
    exact (eq.pair i.snd.snd).mono (by decide)
  · simp only [ite_eq_right he]
    exact ((Cheap.const F ha hb false).pair i.snd.snd).mono (by decide)

private theorem body_net : Circuit F (Family w z n) C body ((Family w z n).width + 34 * (C).width) := by
  apply Window.Tile.project_const
  rintro ⟨j, i⟩
  by_cases he : (address j).1 = 0
  · cases i with
    | inl a =>
      refine .inr ⟨(Format.addr z).code (address j).2.1 a, ?_⟩
      intro x
      change (Format.addr z).code (body x j).1 a = _
      rw [body, ite_eq_left he]
    | inr b =>
      refine .inl ⟨((address j).2.1, (address j).2.2, .inr b), ?_⟩
      intro x
      change (Format.pair (.addr w) (.addr n)).code (body x j).2 b = _
      rw [body, ite_eq_left he]
      rfl
  · refine .inr ⟨(M).code (0, 0, (address j).2.2) i, ?_⟩
    intro x
    change (M).code (body x j) i = _
    rw [body, ite_eq_right he]

theorem cheap : Cheap F h (l) (Family w z n) (entries w z n) run 200 := by
  have hm : (M).width ≤ l := by simp [header]; omega
  have big : (C).width ≤ 2 ^ h * (100 + (l)) ^ 1 := by
    rw [Format.width_vec, pow_one]
    exact Nat.mul_le_mul_left _ (by omega)
  have mid : (Family w z n).width ≤ (C).width := by
    simp only [Family, entries, Format.width_vec, ← mul_assoc, ← pow_add]
    gcongr
    unfold depth
    omega
  have low : (entries w z n).width ≤ (C).width := by
    simp only [entries, Format.width_vec]
    gcongr
    unfold depth
    omega
  have init : Cheap F h (l) (Family w z n) C body 2 := by
    refine ⟨_, body_net F w z n, ?_⟩
    calc
      _ ≤ 100 * (2 ^ h * (100 + (l)) ^ 1) := by omega
      _ ≤ _ := by rw [mul_comm 100, pow_succ (100 + (l)) 1, ← mul_assoc]; gcongr; omega
  have room : h + (Key n).width ≤ l := by simp [Key, depth]; omega
  have mark' := Cheap.map _ (fun j => cheap_mark F w z n j)
  have key := mark'.comp (cheap_keys (Key n) F h (k := l) (by omega))
  have find := key.comp ((cheap_first F h (Key n).width).widen room)
  have read := ((Cheap.id F big).pair find).comp (Cheap.lookup F h (l) M (by omega) hm)
  have out : Cheap F h (l) C (entries w z n) (fun x i => x (query i)) 2 :=
    Cheap.project F big (low.trans big) (fun i => (query i.1, i.2)) (fun _ _ => rfl)
  exact ((init.comp read).comp out).mono (by decide)

end Unification.OmegaNetworks.Assembly.SpanPlan.Scatter
end

section
/-!
# Counting the controls for child payload transfers

The long address term is paid only per host and contact. The
per-occurrence arithmetic cost uses only the short coordinates.
-/

namespace Unification.OmegaNetworks.Assembly
open Coloring

namespace SpanPlan

variable (m m' w p n : ℕ)

private theorem width_row : (Row w p n).width = w + 2 ^ p * w + 2 ^ n * (p + 3 * w) := by
  simp only [Row, Fragments.Input, Fragments.Entry, Intervals.span, Format.width_pair, Format.width_vec, Format.width_addr]
  ring

theorem emit_price : emitCost m m' w p n =
    (2 ^ m + 2 ^ m') * (2 ^ (n + p) * (100 + (2 * n + p + w)) ^ 140 + 35 * (w + 2 ^ p * w + 2 ^ n * (p + 3 * w))) +
      34 * 2 ^ (m + p) * (m' + p) := by
  have hs : (Payload.Script m m' p w n).width =
      (2 ^ m + 2 ^ m') * (Row w p n).width + 2 ^ (m + p) * (m' + p) := by
    simp only [Payload.Script, PeerLayout.input, PeerLayout.lengths, Row, Fragments.Input,
      Format.width_pair, Format.width_vec, Format.width_addr]
    ring
  rw [emitCost, hs, Ports, Format.width_pair, Format.width_vec, Format.width_vec, width_row]
  generalize (100 + (2 * n + p + w)) ^ 140 = B
  ring

end SpanPlan

namespace SpanProgram
variable {F : Type} (S : Scheme F) (z w l : ℕ)

theorem size_eq : size S z w l = S.ℓ + S.h + (1 + 2 ^ z) * 2 ^ l * (z + w + (S.h + l)) := by
  simp only [size, Question, Response, Paths, SpanPlan.header, Format.width_vec, Format.width_pair, Format.width_addr]
  ring

theorem price : cost S z w l =
    4 * 2 ^ S.m * (2 ^ S.d * S.m) +
    2 ^ (S.m + S.h) * (1 + 4 * S.ℓ + 137 * (S.ℓ + S.h) + 13 * (1 + 2 ^ z) * 2 ^ l * (z + w + (S.h + l))) +
    4 * SpanPlan.emitCost S.m (S.m + z) w z (S.h + l) := by
  simp only [cost, Scheme.format, Grid, Question, Response, Paths, Bank,
    SpanPlan.Ports, SpanPlan.entries, SpanPlan.header, Format.width_pair, Format.width_vec, Format.width_addr, pow_add]
  ring

end SpanProgram
end Unification.OmegaNetworks.Assembly
end

/-! # Exterior spans tile both banks in logical order -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.SpanPlan
open Coloring
open scoped Classical

variable {F : Type} [Field F] {S U : Scheme F} {x : S.format.obj} {y : U.format.obj}
  {a b : Wire} {G H : Diagram F a b} {p : S.Presentation x G} {q : U.Presentation y H}
  {z w n : ℕ}

theorem sub_lt (p : S.Presentation x G) (i : Edge a b) :
    sub p i < S.borderLen x (span p i) := by
  rw [S.len_at x (p.boundary i)]
  exact (p.boundary i).val.2.isLt

theorem span_pos (p : S.Presentation x G) (i : Edge a b) :
    0 < S.borderLen x (span p i) := Nat.zero_lt_of_lt (sub_lt p i)

theorem exists_bit (p : S.Presentation x G) (t : S.Span) (k : ℕ)
    (hk : k < S.borderLen x t) : ∃ i, span p i = t ∧ sub p i = k := by
  unfold Scheme.borderLen at hk
  split_ifs at hk with ht
  · obtain ⟨i, he⟩ := p.boundary.surjective ⟨⟨t, ⟨k, hk⟩⟩, ht⟩
    exact ⟨i, congrArg (fun u => u.val.1) he, congrArg (fun u => u.val.2.val) he⟩
  · omega

private theorem bit_eq {i j : Edge a b} (hh : span p i = span p j) (hs : sub p i = sub p j) :
    i = j := by
  apply p.boundary.injective
  apply Subtype.ext
  exact Sigma.ext hh ((Fin.heq_ext_iff (congrArg (S.width x) hh)).mpr hs)

namespace Spec

variable {child : B U.m ≃ B S.m × B z} {shift : S.Span → U.Span}
  {skip : S.Span → ℕ} {left right : S.Span → B n}
  {send : Entries S.m w z n} {take : Entries U.m w z n}
  (h : Spec p q child shift skip left right send take)
include h

theorem left_inj {t t' : S.Span} (ht : 0 < S.borderLen x t) (ht' : 0 < S.borderLen x t')
    (hv : t.1.1 = t'.1.1) (he : left t = left t') : t = t' := by
  rcases lt_trichotomy (S.spanOrd t) (S.spanOrd t') with hh|hh|hh
  · exact ((h.ordered t t' ht ht' hv hh).ne he).elim
  · exact S.ext_span hv hh
  · exact ((h.ordered t' t ht' ht hv.symm hh).ne he.symm).elim

theorem right_inj {t t' : S.Span} (ht : 0 < S.borderLen x t) (ht' : 0 < S.borderLen x t')
    (hv : (shift t).1.1 = (shift t').1.1) (he : right t = right t') : t = t' := by
  apply h.left_inj ht ht'
  · rw [← h.parent _ ht, ← h.parent _ ht', hv]
  · rw [← (h.target _ ht).2.2, ← (h.target _ ht').2.2, hv, he]

private theorem moved (i : Edge a b) : here q i = (shift (span p i)).1.1 :=
  congrArg (fun t : U.Span => t.1.1) (h.bits i).1

theorem leftTiles : Tiles p send (left ∘ span p) (sub p) where
  bound i := (sub_lt p i).trans_eq (h.source _ (span_pos p i)).2.1.symm
  full v j k hk := by
    obtain ⟨t, ht, rfl, rfl⟩ := h.sourceCover v j (Nat.zero_lt_of_lt hk)
    obtain ⟨i, rfl, hi⟩ := exists_bit p t k (hk.trans_eq (h.source t ht).2.1)
    exact ⟨i, rfl, rfl, hi⟩
  apart i j hv he hs := bit_eq (h.left_inj (span_pos p i) (span_pos p j) hv he) hs
  sorted i j hv hh := by
    rcases hh with hl|⟨he, hs⟩
    · left
      change left (span p i) < left (span p j) at hl
      rcases lt_trichotomy (S.spanOrd (span p i)) (S.spanOrd (span p j)) with ho|ho|ho
      · exact ho
      · exact (hl.ne (congrArg left (S.ext_span hv ho))).elim
      · exact (hl.not_gt (h.ordered _ _ (span_pos p j) (span_pos p i) hv.symm ho)).elim
    · exact .inr ⟨h.left_inj (span_pos p i) (span_pos p j) hv he, hs⟩

theorem rightTiles : Tiles q take (right ∘ span p) (sub p) where
  bound i := by
    rw [h.moved i]
    exact (sub_lt p i).trans_eq (h.target _ (span_pos p i)).2.1.symm
  full v j k hk := by
    obtain ⟨t, ht, rfl, rfl⟩ := h.targetCover v j (Nat.zero_lt_of_lt hk)
    obtain ⟨i, rfl, hi⟩ := exists_bit p t k (hk.trans_eq (h.target t ht).2.1)
    exact ⟨i, h.moved i, rfl, hi⟩
  apart i j hv he hs := by
    rw [h.moved i, h.moved j] at hv
    exact bit_eq (h.right_inj (span_pos p i) (span_pos p j) hv he) hs
  sorted i j hv hh := by
    rw [h.moved i, h.moved j] at hv
    have hi : span q i = shift (span p i) ∧ sub q i = skip (span p i) + sub p i := h.bits i
    have hj : span q j = shift (span p j) ∧ sub q j = skip (span p j) + sub p j := h.bits j
    simp only [hi.1, hj.1, hi.2, hj.2]
    rcases hh with hl|⟨he, hs⟩
    · rcases h.merged _ _ (span_pos p i) (span_pos p j) hv hl with ho|⟨he, hk⟩
      · exact .inl ho
      · exact .inr ⟨he, by have := sub_lt p i; omega⟩
    · rw [h.right_inj (span_pos p i) (span_pos p j) hv he]
      exact .inr ⟨rfl, Nat.add_lt_add_left hs _⟩

end Spec
end Unification.OmegaNetworks.Assembly.SpanPlan
end

/-! # Matching the source and child entries of each exterior span -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.SpanPlan
open Coloring
open scoped Classical

def childDst (m z : ℕ) : B m ↪ B m × B z :=
  ⟨fun v => (v, 0), fun _ _ he => congrArg Prod.fst he⟩

namespace Spec
variable {F : Type} [Field F] {S U : Scheme F} {x : S.format.obj} {y : U.format.obj}
  {a b : Wire} {G H : Diagram F a b} {p : S.Presentation x G} {q : U.Presentation y H}
  {z w n : ℕ} {child : B U.m ≃ B S.m × B z} {shift : S.Span → U.Span}
  {skip : S.Span → ℕ} {left right : S.Span → B n}
  {send : Entries S.m w z n} {take : Entries U.m w z n}
  (h : Spec p q child shift skip left right send take)
include h

private theorem send_hit {v : B U.m} {i o : B n}
    (hp : 0 < len (offsets (send (child v).1)) i)
    (hc : port (offsets (send (child v).1)) i = (child v).2)
    (ho : pos (offsets (send (child v).1)) i = o) :
    ∃ t, 0 < S.borderLen x t ∧ left t = i ∧ left t = o ∧ (shift t).1.1 = v := by
  obtain ⟨t, ht, hv, hi⟩ := h.sourceCover _ _ hp
  obtain ⟨hs, _, he⟩ := h.source t ht
  rw [hv, hi] at hs he
  exact ⟨t, ht, hi, hi.trans (he.symm.trans ho),
    child.injective (Prod.ext ((h.parent _ ht).trans hv) (hs.symm.trans hc))⟩

private theorem take_hit {v : B U.m} {j o : B n}
    (hp : 0 < len (offsets (take v)) j)
    (ho : pos (offsets (take v)) j = o) :
    ∃ t, 0 < S.borderLen x t ∧ right t = j ∧ left t = o ∧ (shift t).1.1 = v := by
  obtain ⟨t, ht, hv, hj⟩ := h.targetCover _ _ hp
  have he := (h.target t ht).2.2
  rw [hv, hj] at he
  exact ⟨t, ht, hj, he.symm.trans ho, hv⟩

theorem is_pair {v : B U.m} {i j : B n}
    (hp : Paired le_rfl child.toEmbedding (childDst U.m z) (offsets ∘ send) (offsets ∘ take) v i j) :
    ∃ t, 0 < S.borderLen x t ∧ left t = i ∧ right t = j ∧ (shift t).1.1 = v := by
  obtain ⟨s, _, hi, ho, _⟩ := h.send_hit hp.left hp.source hp.order
  obtain ⟨t, ht, hj, he, hv⟩ := h.take_hit hp.right rfl
  exact ⟨t, ht, he.trans (ho.symm.trans hi), hj, hv⟩

theorem matched (hl : ∀ v, Unique (offsets (send v))) (hr : ∀ v, Unique (offsets (take v))) :
    Match le_rfl child.toEmbedding (childDst U.m z) (offsets ∘ send) (offsets ∘ take) := by
  intro v o
  let l := offsets (send (child v).1)
  let r := offsets (take v)
  change amount l (child v).2 o = amount r 0 o
  have agree (t : S.Span) (ht : 0 < S.borderLen x t) (ho : left t = o) (hv : (shift t).1.1 = v) :
      amount l (child v).2 o = amount r 0 o := by
    have hs := h.source t ht
    have hd := h.target t ht
    rw [← h.parent t ht, hv] at hs
    rw [hv] at hd
    have hs' : port l (left t) = _ ∧ len l (left t) = _ ∧ pos l (left t) = _ := hs
    have hd' : port r (right t) = _ ∧ len r (right t) = _ ∧ pos r (right t) = _ := hd
    have a := amount_at l (hl _) _ (hs'.2.1.symm ▸ ht)
    have b := amount_at r (hr _) _ (hd'.2.1.symm ▸ ht)
    rw [hs'.1, hs'.2.2, hs'.2.1, ho] at a
    rw [hd'.1, hd'.2.2, hd'.2.1, ho] at b
    exact a.trans b.symm
  by_cases hs : 0 < amount l (child v).2 o
  · obtain ⟨i, hi, hc, ho⟩ := amount_pos _ _ _ hs
    obtain ⟨t, ht, _, he, hv⟩ := h.send_hit hi hc ho
    exact agree t ht he hv
  by_cases hd : 0 < amount r 0 o
  · obtain ⟨j, hj, _, ho⟩ := amount_pos _ _ _ hd
    obtain ⟨t, ht, _, he, hv⟩ := h.take_hit hj ho
    exact agree t ht he hv
  omega

end Spec
end Unification.OmegaNetworks.Assembly.SpanPlan
end

/-! # Prefix-sum offsets fill the exterior bank exactly -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.SpanPlan.Tiles
open Coloring Finset
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {r : S.format.obj}
  {a b : Wire} {G : Diagram F a b} {p : S.Presentation r G} {z w n V k : ℕ}
  {x : Entries S.m w z n} {row : Edge a b → B n} {off : Edge a b → ℕ}
  (h : Tiles p x row off) (hs : S.Fits r V k) (hk : k < w)
include h hs hk

theorem small (v : B S.m) : (∑ i, (x v i).2.1.val) < 2 ^ w := by
  rw [h.total_eq v]
  exact (hs.2 v).trans_lt (Nat.pow_lt_pow_right (by decide) hk)

theorem total_at (v : B S.m) : (total (x v)).val = (S.payload r hs).length v :=
  (total_val _ (h.small hs hk v)).trans (h.total_eq v)

theorem at_bit (i : Edge a b) :
    (S.index r hs (p.boundary i)).2.val = offset (offsets (x (here p i))) (row i) + off i := by
  rw [h.ordinal hs i]
  exact congrArg (· + off i) (offset_val _ (h.small hs hk _) _).symm

theorem covers : Covers (S.payload r hs) (offsets ∘ x) := by
  intro v t ht
  obtain ⟨i, hi⟩ := (p.boundary.trans (S.index r hs)).surjective ⟨v, ⟨t, ht⟩⟩
  have hv : here p i = v := congrArg Sigma.fst hi
  have ho : (S.index r hs (p.boundary i)).2.val = t := congrArg (fun z => z.2.val) hi
  rw [h.at_bit hs hk i, hv] at ho
  exact ⟨row i, off i, hv ▸ h.bound i, ho⟩

theorem side {E : Type} {d : ℕ} (hd : d ≤ 2 ^ z) (place : E ↪ B S.m × Fin d)
    (hu : ∀ v, Unique (offsets (x v)))
    (hp : ∀ v j, 0 < (x v j).2.1.val →
      ∃ e, (place e).1 = v ∧ name hd place e = (x v j).1) :
    Side (S.payload r hs) hd place (offsets ∘ x) := by
  have val v i : offset ((offsets ∘ x) v) i = Routing.offset (fun j => (x v j).2.1.val) Fin.val i :=
    offset_val _ (h.small hs hk v) i
  refine ⟨?_, hu, ?_, ?_, hp⟩
  · intro v c
    exact (sum_le_sum_of_subset (subset_univ _)).trans_lt (h.small hs hk v)
  · intro v i hi
    let l := len ((offsets ∘ x) v) i
    have hh := (Routing.offsetIndex (fun j => (x v j).2.1.val) Fin.val
      ⟨i, ⟨l - 1, Nat.sub_lt hi Nat.one_pos⟩⟩).isLt
    change Routing.offset _ _ i + (l - 1) < _ at hh
    rw [← val, h.total_eq] at hh
    change _ + l ≤ S.load r v
    omega
  · intro v i j a t hi hj he
    rw [val, val] at he
    let l := fun i => (x v i).2.1.val
    let e := Routing.pack l Fin.val (fun _ _ _ _ eq => Fin.ext eq)
    have eq : e ⟨i, ⟨a, hi⟩⟩ = e ⟨j, ⟨t, hj⟩⟩ := Fin.ext he
    exact congrArg Sigma.fst (e.injective eq)

end Unification.OmegaNetworks.Assembly.SpanPlan.Tiles
end

/-!
# Transfer of independent exterior bits

The two prefix sums give each bit its physical address. Matching
rows by the old span index ensures the same bit is read at both ends
even when the destination merges spans or changes block numbers.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.SpanPlan.Spec
open Coloring
open scoped Classical

variable {F : Type} [Field F] {S U : Scheme F} {x : S.format.obj} {y : U.format.obj}
  {a b : Wire} {G H : Diagram F a b} {p : S.Presentation x G} {q : U.Presentation y H}
  {z w n V k V' k' : ℕ} {child : B U.m ≃ B S.m × B z} {shift : S.Span → U.Span}
  {skip : S.Span → ℕ} {left right : S.Span → B n}
  {send : Entries S.m w z n} {take : Entries U.m w z n}
  (h : Spec p q child shift skip left right send take)
  (hx : S.Fits x V k) (hy : U.Fits y V' k') (hs : k < w) (ht : k' < w)
include h

private theorem sourceUnique (v : B S.m) : Unique (offsets (send v)) := by
  intro i j hi hj _ he
  obtain ⟨t, ht, hv, rfl⟩ := h.sourceCover v i hi
  obtain ⟨t', ht', hv', rfl⟩ := h.sourceCover v j hj
  change (send v (left t)).2.2 = (send v (left t')).2.2 at he
  have hh := (h.source _ ht).2.2
  have hh' := (h.source _ ht').2.2
  rw [hv] at hh
  rw [hv'] at hh'
  rwa [hh, hh'] at he

private theorem targetUnique (v : B U.m) : Unique (offsets (take v)) := by
  intro i j hi hj _ he
  obtain ⟨t, ht, hv, rfl⟩ := h.targetCover v i hi
  obtain ⟨t', ht', hv', rfl⟩ := h.targetCover v j hj
  apply congrArg right
  apply h.left_inj ht ht'
  · rw [← h.parent _ ht, ← h.parent _ ht', hv, hv']
  · rw [← (h.target _ ht).2.2, ← (h.target _ ht').2.2, hv, hv']
    exact he

include hs in
private theorem srcSide : Side (S.payload x hx) le_rfl child.toEmbedding (offsets ∘ send) := by
  apply h.leftTiles.side hx hs le_rfl _ h.sourceUnique
  intro v j _
  exact ⟨child.symm (v, (send v j).1), by simp, by simp [name]⟩

include ht in
private theorem dstSide : Side (U.payload y hy) le_rfl (childDst U.m z) (offsets ∘ take) := by
  apply h.rightTiles.side hy ht le_rfl _ h.targetUnique
  intro v j hj
  obtain ⟨t, ht, rfl, rfl⟩ := h.targetCover v j hj
  exact ⟨(shift t).1.1, rfl, (h.target t ht).1.symm⟩

include hs ht in
theorem supplies :
    p.Supplies q hx hy
      (emit (fun i => (Match.rowIndex U.m z).symm (child.symm (Match.rowIndex S.m z i), 0))
        (send, take)) := by
  have a := h.srcSide hx hs
  have b := h.dstSide hy ht
  have c := h.matched h.sourceUnique h.targetUnique
  have d := h.rightTiles.covers hy ht
  let M := traffic a b c d
  refine ⟨M, ?_, ?_⟩
  · refine valid a b c d _ _ _ (h.leftTiles.total_at hx hs) (h.rightTiles.total_at hy ht) ?_
    intro e _
    change (Match.rowIndex U.m z).symm
      (child.symm (Match.rowIndex S.m z ((Match.rowIndex S.m z).symm (child e))), 0) =
        (Match.rowIndex U.m z).symm (e, 0)
    simp
  · intro e k
    obtain ⟨i, j, n, paired, hn, hi, hj⟩ := transmission a b c d e k
    obtain ⟨t, hp, rfl, rfl, hv⟩ := h.is_pair paired
    have hu : (child e).1 = t.1.1 := hv ▸ h.parent t hp
    change n < (send (child e).1 (left t)).2.1.val at hn
    rw [hu, (h.source t hp).2.1] at hn
    obtain ⟨z, hz, hoff⟩ := exists_bit p t n hn
    have hleft : here p z = (child e).1 := (congrArg (fun t : S.Span => t.1.1) hz).trans hu.symm
    have hright : here q z = e := (congrArg (fun u : U.Span => u.1.1) (h.bits z).1).trans
      ((congrArg (fun t => (shift t).1.1) hz).trans hv)
    have hl : S.index x hx (p.boundary z) = M.source e k := by
      refine Sigma.ext hleft ((Fin.heq_ext_iff (congrArg (S.payload x hx).length hleft)).mpr ?_)
      rw [h.leftTiles.at_bit hx hs, hleft, Function.comp_apply, hz, hoff]
      exact hi.symm
    have hr : U.index y hy (q.boundary z) = M.target e k := by
      refine Sigma.ext hright ((Fin.heq_ext_iff (congrArg (U.payload y hy).length hright)).mpr ?_)
      rw [h.rightTiles.at_bit hy ht, hright, Function.comp_apply, hz, hoff]
      exact hj.symm
    rw [← hr, ← hl, p.transfer_named]

end Unification.OmegaNetworks.Assembly.SpanPlan.Spec
end

/-! # Pulling a scalar factor through the attached border -/

noncomputable section
namespace Unification.OmegaNetworks.Packing.Border

variable {F T : Type} [Field F] [Fintype T] {a b x y : Wire}
  (Z : Border F T x y a b) {G : Diagram F a b}
  {S : Assembly.Scheme F} {r : S.format.obj}

theorem attach_factor (q : S.Presentation r G) (v : Val x) (w : Val y) :
    (Z.attach G).eval v w = Assembly.Fmt.weight S.scalar r * (Z.attach G.sweep).eval v w := by
  rw [Z.eval_attach, Z.eval_attach]
  simp only [q.sweep_eval, Finset.mul_sum, mul_assoc]

end Unification.OmegaNetworks.Packing.Border
end

/-!
# Addresses of the frozen stations after a change of host

The parent host is shared by all blocks of a child. Within a block,
a short pair of indices suffices to recover the old table and pins.
Unused candidates and the core station require no frozen record.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Attachment
open Packing Coloring
open scoped Classical

variable {F T : Type} {D : Template F} (A : Attachment D) (Y : Template F) (k : ℕ)

abbrev Place (Y : Template F) (k : ℕ) := B Y.scheme.m × B Y.scheme.h × B k

abbrev pointer := Format.pair .bit (.pair (.addr D.scheme.h) (.addr A.k))

def tag : Option (B D.scheme.h × B A.k) → A.pointer.obj
  | none => (false, 0, 0)
  | some t => (true, t)

def untag (x : A.pointer.obj) := if x.1 then some x.2 else none

theorem untag_tag (x : Option (B D.scheme.h × B A.k)) : A.untag (A.tag x) = x := by
  cases x <;> rfl

structure Relocation where
  parent : B Y.scheme.m → B D.scheme.m
  prev : B Y.scheme.m → B Y.scheme.h → B k → Option (B D.scheme.h × B A.k)

namespace Relocation
variable {A Y k} (R : A.Relocation Y k)

def flags : (Format.vec Y.scheme.m (.vec Y.scheme.h (.vec k A.pointer))).obj :=
  fun i j l => A.tag (R.prev i j l)

def back (j : Place Y k) : Option A.scheme.Vtx :=
  (R.prev j.1 j.2.1 j.2.2).map (Prod.mk (R.parent j.1))

def kept (r : A.format.obj) (j : Place Y k) :=
  (R.back j).filter (fun u => A.live (r.2 u.1 u.2.1) u.2.2 && decide (u.2.2 ≠ 0))

variable [Field F] [Fintype T] {x y a b : Wire} {u v : ℕ} {L : Fringe x y T}
  {G : HostNet F L D.scheme.h u} {H : HostNet F L Y.scheme.h v} {Z : Border F T a b x y}
  {r : A.format.obj} {s : Y.format.obj}
  (q : A.Encloses r G Z) (p : Y.Encodes s H) (slot : T → B k)

structure Moves : Prop where
  positive : ∀ t, slot t ≠ 0
  iff : ∀ j t, R.back j = some (q.pres.vertex (.inr t)) ↔
    j = (p.post.host (H.park t).1, p.post.block (H.park t).2, slot t)

theorem active (j : Place Y k) (w : A.scheme.Vtx) (h : R.kept r j = some w) :
    ∃ t, w = q.pres.vertex (.inr t) := by
  simp only [kept, Option.filter_eq_some_iff, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨t|t, ht⟩ := (q.occupied w).mp h.2.1
  · exact (h.2.2 (by rw [← ht, q.internal])).elim
  · exact ⟨t, ht.symm⟩

theorem kept_iff (h : R.Moves q p slot) (j : Place Y k) (t : T) :
    R.kept r j = some (q.pres.vertex (.inr t)) ↔
      j = (p.post.host (H.park t).1, p.post.block (H.park t).2, slot t) := by
  have he := (q.occupied _).mpr ⟨.inr t, rfl⟩
  have hn : (q.pres.vertex (.inr t)).2.2 ≠ 0 := by rw [q.frozen]; exact q.positive t
  simp only [kept, Option.filter_eq_some_iff, Bool.and_eq_true, decide_eq_true_eq, he, true_and, h.iff]
  exact and_iff_left hn

end Relocation
end Unification.OmegaNetworks.Assembly.Attachment
end

/-! # Bounding the number of live frozen stations at one occurrence -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Attachment

open Coloring Packing Finset
open scoped Classical

def occupiedSeats {k : ℕ} (live : B k → Bool) : Finset (B k) :=
  univ.filter fun j => j ≠ 0 ∧ live j = true

variable {F T : Type} [Field F] [Fintype T] {x y a b : Wire} {D : Template F}
  {A : Attachment D} {r : A.format.obj} {u N : ℕ} {L : Fringe x y T}
  {G : HostNet F L D.scheme.h u} {Z : Border F T a b x y} {δ : ℝ}

/-- Every occupied seat apart from the core pays at least one charge
of size `δ`, and all its charges occur at the same parked location. -/
theorem Encloses.slot_count (q : A.Encloses r G Z) (hd : 0 < δ)
    (charge : ∀ t, δ ≤ L.scale * L.charge t)
    (bound : ∀ v i, G.load v i ≤ (N : ℝ) * δ) (v : B D.scheme.m) (i : B D.scheme.h) :
    (occupiedSeats (A.live (r.2 v i))).card ≤ N := by
  let seats := occupiedSeats (A.live (r.2 v i))
  have image (j) (hj : j ∈ seats) :
      ∃ t, q.core.post.host (G.park t).1 = v ∧ q.core.post.block (G.park t).2 = i ∧ q.slot t = j := by
    obtain ⟨hn, hl⟩ := (mem_filter.mp hj).2
    obtain ⟨t | t, ht⟩ := (q.occupied (v, i, j)).mp hl
    · rw [q.internal] at ht
      exact (hn (congrArg (fun p => p.2.2) ht).symm).elim
    · rw [q.frozen] at ht
      exact ⟨t, (Prod.mk.inj ht).1, Prod.mk.inj (Prod.mk.inj ht).2⟩
  change seats.card ≤ N
  by_cases he : seats.Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.mp he]
  obtain ⟨j, hj⟩ := he
  obtain ⟨t, ht, ht', _⟩ := image j hj
  let p := G.park t
  let s := univ.filter fun y => G.park y = p
  have hsub : seats ⊆ s.image q.slot := by
    intro k hk
    obtain ⟨y, hy, hy', hslot⟩ := image k hk
    have hp : G.park y = p := Prod.ext (q.core.post.host.injective (hy.trans ht.symm))
      (q.core.post.block.injective (hy'.trans ht'.symm))
    exact mem_image.mpr ⟨y, mem_filter.mpr ⟨mem_univ _, hp⟩, hslot⟩
  refine ((card_le_card hsub).trans card_image_le).trans ?_
  have hcost : (s.card : ℝ) * δ ≤ (N : ℝ) * δ := calc
    _ = ∑ _ ∈ s, δ := by simp
    _ ≤ ∑ y ∈ s, L.scale * L.charge y := sum_le_sum fun y _ => charge y
    _ = L.scale * push G.park L.charge p := by
      rw [← mul_sum, push]
      simp only [s, sum_filter]
      congr 1
      apply sum_congr rfl
      intro i _
      split <;> rfl
    _ ≤ G.load p.1 p.2 := by
      unfold HostNet.load
      have := G.rate_nonneg
      exact (le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by positivity))
    _ ≤ _ := bound _ _
  exact_mod_cast le_of_mul_le_mul_right hcost hd

end Unification.OmegaNetworks.Assembly.Attachment
end

/-! # Relabeling attachment records without changing any port order -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Attachment

open Coloring Packing

variable {F T : Type} {D : Template F} (A : Attachment D) (n : ℕ) (read : B n → B A.ℓ)

/-- Only the label code changes. All local station and span indices are preserved. -/
abbrev recode : Attachment D where
  k := A.k
  e := A.e
  ℓ := n
  decode := A.decode ∘ read
  live := A.live ∘ read
  charge := A.charge ∘ read
  coreSpan := A.coreSpan

variable [Field F] [Fintype T] {x y a b : Wire} {u : ℕ} {L : Fringe x y T}
  {G : HostNet F L D.scheme.h u} {Z : Border F T a b x y} {A n read}
  {core : D.format.obj} {old : A.label.obj} {fresh : (A.recode n read).label.obj}

def Encloses.recode (q : A.Encloses (core, old) G Z) (h : old = fun i j => read (fresh i j)) :
    (A.recode n read).Encloses (core, fresh) G Z := by
  subst old
  exact {
    full := q.full
    tether := q.tether
    core := q.core
    pres := {
      vertex := q.pres.vertex
      pin := q.pres.pin
      cover := q.pres.cover
      sample := q.pres.sample
      vacant := q.pres.vacant
      proper := q.pres.proper
      internal := q.pres.internal
      input := q.pres.input
      output := q.pres.output }
    directed := q.directed
    occupied := q.occupied
    slot := q.slot
    positive := q.positive
    internal := q.internal
    frozen := q.frozen
    charge := q.charge
    ordered := q.ordered }

variable (q : A.Encloses (core, old) G Z) (h : old = fun i j => read (fresh i j))

@[simp] theorem Encloses.recode_core : (q.recode h).core = q.core := by subst old; rfl
@[simp] theorem Encloses.recode_slot : (q.recode h).slot = q.slot := by subst old; rfl
@[simp] theorem Encloses.recode_vertex : (q.recode h).pres.vertex = q.pres.vertex := by subst old; rfl

variable {width height : ℕ}

omit [Field F] in
include h in
theorem recode_fits (fit : A.scheme.Fits (A.rows (core, old)) width height) :
    (A.recode n read).scheme.Fits ((A.recode n read).rows (core, fresh)) width height := by
  subst old
  exact fit

theorem Encloses.recode_store (fit : A.scheme.Fits (A.rows (core, old)) width height)
    (i : Val a) (j : Val b) :
    (A.recode n read).scheme.store _ (recode_fits h fit) ((q.recode h).pres.exterior i j) =
      A.scheme.store _ fit (q.pres.exterior i j) := by
  subst old
  rfl

end Unification.OmegaNetworks.Assembly.Attachment
end

/-! # Enlarging a station's span index without changing its bits or value -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Attachment
open Coloring
open scoped Classical

structure Station (F : Type) (e : ℕ) where
  width : B e → ℕ
  value : ((Σ j, Fin (width j)) → Bool) → F

namespace Station
variable {F : Type} {d k e f : ℕ}

def ofPattern (p : Pattern F d k e) (t : B k) : Station F e :=
  ⟨p.width t, fun x => p.value t (fun s i => x ⟨s, i⟩)⟩

def blank [One F] : Station F e := ⟨fun _ => 0, fun _ => 1⟩

abbrev Pins (s : Station F e) := Σ j, Fin (s.width j)

variable (s : Station F e) (index : B e ↪ B f)

private def size := Function.extend index s.width (fun _ => 0)

private theorem size_at (i : B e) : s.size index (index i) = s.width i :=
  index.injective.extend_apply _ _ _

private def embed : s.Pins ≃ (Σ j, Fin (s.size index j)) := by
  let g : s.Pins ↪ (Σ j, Fin (s.size index j)) :=
    Function.Embedding.sigmaMap index (fun i => (finCongr (s.size_at index i).symm).toEmbedding)
  refine Equiv.ofBijective g ⟨g.injective, ?_⟩
  rintro ⟨j, i⟩
  by_cases h : j ∈ Set.range index
  · obtain ⟨t, rfl⟩ := h
    exact ⟨⟨t, i.cast (s.size_at index t)⟩, rfl⟩
  · have hz : s.size index j = 0 := Function.extend_apply' _ _ _ h
    exact Fin.elim0 (i.cast hz)

def enlarge : Station F f := ⟨s.size index, fun x => s.value (x ∘ s.embed index)⟩

variable {s index} {t : Station F f} (h : t = s.enlarge index)

def ports : s.Pins ≃ t.Pins := h.symm ▸ s.embed index

theorem ports_at (j : s.Pins) :
    (ports h j).1 = index j.1 ∧ (ports h j).2.val = j.2.val := by
  subst t
  exact ⟨rfl, rfl⟩

theorem eval_at (x : t.Pins → Bool) : t.value x = s.value (x ∘ ports h) := by
  subst t
  rfl

include h in
theorem width_at (j : B e) : t.width (index j) = s.width j := by rw [h]; exact s.size_at index j

end Station
end Unification.OmegaNetworks.Assembly.Attachment
end

/-!
# The label of a reattached occurrence

One core table is selected per occurrence. Each frozen station keeps
its old table selector and station number. New peer indices refer to
a common neighbor list and carry no global host names.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Attachment
open Coloring Packing
open scoped Classical

variable {F : Type} {D : Template F} (A : Attachment D) (Y : Template F) (k : ℕ)

abbrev spanBits := max A.e Y.scheme.e
def inner : B Y.scheme.e ↪ B (A.spanBits Y) := Fin.castLEEmb (Nat.pow_le_pow_right (by decide) (le_max_right ..))
def outer : B A.e ↪ B (A.spanBits Y) := Fin.castLEEmb (Nat.pow_le_pow_right (by decide) (le_max_left ..))

abbrev member := Format.pair .bit (.pair (.addr A.ℓ) (.addr A.k))
abbrev endpoint := Format.pair (.addr Y.scheme.d) (.pair (.addr k) (.addr (A.spanBits Y)))
abbrev contact := Format.pair .bit (.pair .bit (A.endpoint Y k))
abbrev record := Format.pair (.addr Y.scheme.ℓ) (.vec k (A.member.pair (.vec (A.spanBits Y) (A.contact Y k))))

abbrev Links := Place Y k × B (A.spanBits Y) → Bool × Option (A.endpoint Y k).obj

def point (p : Bool × Option (A.endpoint Y k).obj) : (A.contact Y k).obj :=
  (p.1, p.2.isSome, p.2.getD (0, 0, 0))

variable [Field F]

def station (r : (A.record Y k).obj) (j : B k) : Station F (A.spanBits Y) :=
  let t := (r.2 j).1
  if t.1 then
    if j = 0 then (Station.ofPattern (Y.scheme.decode r.1) 0).enlarge (A.inner Y)
    else (Station.ofPattern (A.decode t.2.1) t.2.2).enlarge (A.outer Y)
  else Station.blank

def pattern (r : (A.record Y k).obj) : Pattern F Y.scheme.d k (A.spanBits Y) where
  width j := (A.station Y k r j).width
  direction j l := ((r.2 j).2 l).1
  peer j l :=
    let p := (r.2 j).2 l
    if p.2.1 ∧ 0 < (A.station Y k r j).width l then some p.2.2 else none
  value j x := (A.station Y k r j).value (fun p => x p.1 p.2)

abbrev transport : Attachment Y where
  k := k
  e := A.spanBits Y
  ℓ := (A.record Y k).width
  decode := A.pattern Y k ∘ (A.record Y k).serial.symm
  live i j := (((A.record Y k).serial.symm i).2 j).1.1
  charge i j :=
    let t := (((A.record Y k).serial.symm i).2 j).1
    if j ≠ 0 ∧ t.1 then A.charge t.2.1 t.2.2 else 0
  coreSpan := A.inner Y

namespace Relocation
variable {A Y k} (R : A.Relocation Y k) (r : A.format.obj) (s : Y.format.obj)
    (active : B Y.scheme.m → B Y.scheme.h → Bool) (links : A.Links Y k)

def origin (j : Place Y k) : A.member.obj :=
  if j.2.2 = 0 then (active j.1 j.2.1, 0, 0) else
    (R.kept r j).elim (false, 0, 0) (fun v => (true, r.2 v.1 v.2.1, v.2.2))

def localRecord (i : B Y.scheme.m) (t : B Y.scheme.h) : (A.record Y k).obj :=
  ((s.1 i).2 t, fun j => (R.origin r active (i, t, j), fun l => A.point Y k (links ((i, t, j), l))))

def write : (A.transport Y k).format.obj :=
  (s, fun i t => (A.record Y k).serial (R.localRecord r s active links i t))

local notation "U" => A.transport Y k
local notation "w" => R.write r s active links
local notation "out" => rows U w

theorem shape (j : Place Y k) :
    Station.ofPattern ((U).scheme.pattern out j) j.2.2 =
      A.station Y k (R.localRecord r s active links j.1 j.2.1) j.2.2 := by
  change Station.ofPattern (A.pattern Y k ((A.record Y k).serial.symm ((A.record Y k).serial _))) _ = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem live_at (j : Place Y k) :
    (U).live ((w).2 j.1 j.2.1) j.2.2 = (R.origin r active j).1 := by
  simp only [transport, write, Equiv.symm_apply_apply]
  rfl

theorem direction_at (j : (U).scheme.Span) : (U).scheme.direction out j = (links j).1 := by
  simp only [Scheme.direction, Scheme.pattern, scheme, rows, transport, write, Function.comp_apply, Equiv.symm_apply_apply]
  rfl

def resolve (j : Place Y k) (p : (A.endpoint Y k).obj) : (U).scheme.Span :=
  ((Y.nav s j.1 p.1, j.2.1, p.2.1), p.2.2)

theorem peer_at (j : (U).scheme.Span) : (U).scheme.peer out j =
    if 0 < (U).scheme.width out j then (links j).2.map (resolve s j.1) else none := by
  simp only [Scheme.peer, Scheme.width, Scheme.pattern, scheme, rows, transport, write, Function.comp_apply, Equiv.symm_apply_apply]
  let u := A.station Y k (R.localRecord r s active links j.1.1 j.1.2.1) j.1.2.2
  change (if (links j).2.isSome ∧ 0 < u.width j.2 then some ((links j).2.getD (0, 0, 0)) else none).map
    (resolve s j.1) = if 0 < u.width j.2 then (links j).2.map (resolve s j.1) else none
  cases (links j).2 <;> by_cases h : 0 < u.width j.2 <;> simp [h]

end Relocation
end Unification.OmegaNetworks.Assembly.Attachment
end

/-!
# Finding the new peer of a tether

A core exterior span points to its previous core span. A frozen
span points to its previous station and keeps its span number.
Compare these names to the old peer name over the new neighbor list.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Attachment
open Coloring Packing BatchDescent
open scoped Classical

variable {F : Type} {D Y : Template F} (A : Attachment D) {k m : ℕ}

def fromCore (j : D.scheme.Span) : A.scheme.Span :=
  ((j.1.1, j.1.2.1, 0), A.coreSpan j.2)

namespace Relocation
variable [Field F] {A} (R : A.Relocation Y k) (r : A.format.obj) (s : Y.format.obj)
    (M : Trail.Move D.scheme Y.scheme m)

local notation "U" => A.transport Y k
local notation "Sp" => Scheme.Span (scheme U)

def previous (j : Sp) : Option A.scheme.Span :=
  if j.1.2.2 = 0 then
    Function.extend (A.inner Y) (fun t => (M.previous ((j.1.1, j.1.2.1, 0), t)).map A.fromCore)
      (fun _ => none) j.2
  else Function.extend (A.outer Y) (fun t => (R.kept r j.1).map (fun z => (z, t))) (fun _ => none) j.2

def seek {X : Type} (test : X → Bool) : Option X :=
  if h : ∃ i, test i = true then some h.choose else none

def internal (j : Sp) : Bool × Option (A.endpoint Y k).obj :=
  let p := Y.scheme.decode ((s.1 j.1.1).2 j.1.2.1)
  Function.extend (A.inner Y) (fun t =>
    (p.direction 0 t, (p.peer 0 t).map (fun x => (x.1, 0, A.inner Y x.2.2)))) (fun _ => (false, none)) j.2

def links : A.Links Y k := fun j =>
  match R.previous r M j with
  | none => internal s j
  | some w => (A.scheme.direction (A.rows r) w, (A.scheme.peer (A.rows r) w).bind fun v =>
      seek (fun i => decide (R.previous r M (resolve s j.1 i) = some v)))

theorem previous_core (j : Y.scheme.Span) (h : j.1.2.2 = 0) :
    R.previous r M ((U).fromCore j) = (M.previous j).map A.fromCore := by
  rcases j with ⟨⟨x, y, z⟩, t⟩
  change z = 0 at h
  subst z
  simp only [previous, fromCore, ↓reduceIte, transport, (A.inner Y).injective.extend_apply]

theorem previous_frozen (j : Place Y k) (t : B A.e) (h : j.2.2 ≠ 0) :
    R.previous r M (j, A.outer Y t) = (R.kept r j).map (fun z => (z, t)) := by
  unfold previous
  rw [ite_eq_right h, (A.outer Y).injective.extend_apply]

theorem native (j : Y.scheme.Span) (hz : j.1.2.2 = 0) (he : M.previous j = none) :
    let p := (U).fromCore j
    (R.links r s M p).1 = Y.scheme.direction s.1 j ∧
      (R.links r s M p).2.map (resolve s p.1) = (Y.scheme.peer s.1 j).map (U).fromCore := by
  intro p
  have hp : R.previous r M p = none := by rw [show p = (U).fromCore j from rfl, previous_core _ _ _ _ hz, he]; rfl
  simp only [links, hp, internal]
  rcases j with ⟨⟨x, y, z⟩, t⟩
  change z = 0 at hz
  subst z
  simp only [p, fromCore, transport, (A.inner Y).injective.extend_apply, Scheme.direction, Scheme.pattern, Scheme.peer]
  cases (Y.scheme.decode ((s.1 x).2 y)).peer 0 t <;> exact ⟨True.intro, rfl⟩

theorem detached {j : Sp} {w : A.scheme.Span} (hj : R.previous r M j = some w)
    (he : A.scheme.peer (A.rows r) w = none) :
    R.links r s M j = (A.scheme.direction (A.rows r) w, none) := by
  simp only [links, hj, he, Option.bind_none]

theorem linked {j l : Sp} {w v : A.scheme.Span} (hj : R.previous r M j = some w)
    (he : A.scheme.peer (A.rows r) w = some v)
    (hl : ∀ x, R.previous r M x = some v ↔ x = l)
    (reach : ∃ i, resolve s j.1 i = l) :
    (R.links r s M j).1 = A.scheme.direction (A.rows r) w ∧
      (R.links r s M j).2.map (resolve s j.1) = some l := by
  simp only [links, hj, he, Option.bind_some, true_and]
  have hit : ∃ i, decide (R.previous r M (resolve s j.1 i) = some v) = true := by
    simpa only [decide_eq_true_eq, hl] using reach
  rw [seek, dite_eq_left hit, Option.map_some]
  exact congrArg some ((hl _).mp (of_decide_eq_true hit.choose_spec))

end Relocation
end Unification.OmegaNetworks.Assembly.Attachment
end

/-! # Occupied station slots in a moved attachment -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Attachment.Relocation
open Coloring Packing
open scoped Classical

variable {F T : Type} [Field F] [Fintype T] {D Y : Template F} {A : Attachment D} {k : ℕ}
  {x y a b : Wire} {u v : ℕ} {L : Fringe x y T} {G : HostNet F L D.scheme.h u}
  {H : HostNet F L Y.scheme.h v} {Z : Border F T a b x y} {r : A.format.obj} {s : Y.format.obj}
  {R : A.Relocation Y k} {q : A.Encloses r G Z} (p : Y.Encodes s H) (slot : T → B k)

def WriteActive (live : B Y.scheme.m → B Y.scheme.h → Bool) : Prop :=
  ∀ i j, live i j = true ↔ (i, j, 0) ∈ Set.range p.post.vertex

def core (i : H.diagram.V) : Place Y k := (p.post.host (H.units.place i).1, p.post.block (H.units.place i).2, 0)
def frozen (t : T) : Place Y k := (p.post.host (H.park t).1, p.post.block (H.park t).2, slot t)

namespace Moves
variable {p slot} (h : R.Moves q p slot)

include h in
theorem kept_at (t : T) : R.kept r (frozen p slot t) = some (q.pres.vertex (.inr t)) :=
  (R.kept_iff q p slot h _ t).mpr rfl

def vertex : (Z.attach H.diagram).V ↪ Place Y k where
  toFun := Sum.elim (core p) (frozen p slot)
  inj' := by
    rintro (i|t) (j|w) he
    · have hi := congrArg (fun x : Place Y k => (x.1, x.2.1, (0 : B Y.scheme.k))) he
      exact congrArg Sum.inl (p.post.vertex.injective ((p.post.vertex_eq i).trans (hi.trans (p.post.vertex_eq j).symm)))
    · exact (h.positive w (congrArg (fun x => x.2.2) he).symm).elim
    · exact (h.positive t (congrArg (fun x => x.2.2) he)).elim
    · exact congrArg Sum.inr (Sum.inr.inj (q.pres.vertex.injective (Option.some.inj
        ((h.kept_at t).symm.trans ((congrArg (R.kept r) he).trans (h.kept_at w))))))

variable {live : B Y.scheme.m → B Y.scheme.h → Bool} (ok : WriteActive p live)
  (links : A.Links Y k)

include ok in
theorem core_origin (i : H.diagram.V) : R.origin r live (h.vertex (.inl i)) = (true, 0, 0) := by
  have he := (ok _ _).mpr ⟨i, p.post.vertex_eq i⟩
  change R.origin r live (core p i) = _
  simp only [origin, core, ↓reduceIte, he]

theorem frozen_origin (t : T) :
    R.origin r live (h.vertex (.inr t)) =
      (true, r.2 (q.pres.vertex (.inr t)).1 (q.pres.vertex (.inr t)).2.1, (q.pres.vertex (.inr t)).2.2) := by
  change R.origin r live (frozen p slot t) = _
  rw [origin, ite_eq_right (show (frozen p slot t).2.2 ≠ 0 from h.positive t), h.kept_at]
  rfl

include ok in
theorem in_range (j : Place Y k) : (R.origin r live j).1 = true ↔ j ∈ Set.range h.vertex := by
  constructor
  · intro hj
    by_cases hz : j.2.2 = 0
    · rw [origin, ite_eq_left hz] at hj
      obtain ⟨i, hi⟩ := (ok _ _).mp hj
      rw [p.post.vertex_eq] at hi
      have hi₁ := congrArg Prod.fst hi
      have hi₂ := congrArg (fun x => x.2.1) hi
      exact ⟨.inl i, Prod.ext hi₁ (Prod.ext hi₂ hz.symm)⟩
    · rw [origin, ite_eq_right hz] at hj
      cases he : R.kept r j with
      | none => rw [he] at hj; cases hj
      | some z =>
        obtain ⟨t, rfl⟩ := R.active q j z he
        exact ⟨.inr t, ((R.kept_iff q p slot h j t).mp he).symm⟩
  · rintro ⟨i|t, rfl⟩
    · rw [h.core_origin ok]
    · rw [h.frozen_origin]

include h in
theorem charge (t : T) : (A.transport Y k).charge ((R.write r s live links).2
    (p.post.host (H.park t).1) (p.post.block (H.park t).2)) (slot t) = L.charge t := by
  simp only [transport, write, Equiv.symm_apply_apply, localRecord]
  have he := h.frozen_origin (live := live) t
  rw [q.frozen] at he
  change R.origin r live (_, _, _) = _ at he
  rw [he, ite_eq_left ⟨h.positive t, rfl⟩]
  exact q.charge t

end Moves
end Unification.OmegaNetworks.Assembly.Attachment.Relocation
end

/-!
# Short queries for the old attachment records

Each new core span and each candidate frozen station reads at most
one old label. A host index on a query refers to a shared list of
sources, including the parent itself.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Attachment
open Coloring Packing BatchDescent
open scoped Classical

variable {F : Type} {D Y : Template F} (A : Attachment D) (Y : Template F) (k p : ℕ)

abbrev depth := max Y.scheme.e k + 1
abbrev Item := B Y.scheme.e ⊕ B k

def request : Item Y k ↪ B (depth Y k) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    simp only [Fintype.card_sum, Fintype.card_fin, depth, pow_succ]
    rw [Nat.mul_two]
    exact Nat.add_le_add (Nat.pow_le_pow_right (by decide) (le_max_left ..))
      (Nat.pow_le_pow_right (by decide) (le_max_right ..))))

abbrev orders := Format.pair (.vec Y.scheme.e (Trail.pointer D.scheme p)) (.vec k A.pointer)
abbrev ticket := Format.pair (.addr Y.scheme.ℓ) (.pair .bit (A.orders Y k p))
abbrev ask := Format.vec (depth Y k) (.pair (.addr p) (.addr D.scheme.h))
abbrev bundle := (A.ticket Y k p).pair (.vec (depth Y k) (.addr A.ℓ))

variable {Y k p}

def question (self : B p) (x : (A.ticket Y k p).obj) : (ask (D := D) Y k p).obj :=
  Function.extend (request Y k) (Sum.elim
    (fun i => ((x.2.2.1 i).2.1, (x.2.2.1 i).2.2.1))
    (fun j => (self, (x.2.2.2 j).2.1))) (fun _ => (self, 0))

variable {A}

structure Query (A : Attachment D) (Y : Template F) (k p : ℕ) where
  R : A.Relocation Y k
  M : Trail.Move D.scheme Y.scheme p
  old : A.format.obj
  fresh : Y.format.obj
  active : B Y.scheme.m → B Y.scheme.h → Bool

namespace Query
variable (q : Query A Y k p) (self : B p) (i : B Y.scheme.m) (j : B Y.scheme.h)

def ticketAt : (A.ticket Y k p).obj :=
  ((q.fresh.1 i).2 j, q.active i j, q.M.commands i j 0, q.R.flags i j)

def received : (A.bundle Y k p).obj :=
  (q.ticketAt i j, fun a =>
    let b := A.question self (q.ticketAt i j) a
    q.old.2 (q.M.nav i b.1) b.2)

theorem answer_core (l : B Y.scheme.e) (w : B p × Trail.Stub D.scheme)
    (hw : q.M.read ((i, j, 0), l) = some w) :
    (q.received self i j).2 (request Y k (.inl l)) = q.old.2 (q.M.nav i w.1) w.2.1 := by
  simp only [received, question, (request Y k).injective.extend_apply, Sum.elim_inl, ticketAt, Trail.Move.commands, hw]
  rfl

theorem answer_slot (hl : q.M.nav i self = q.R.parent i) (l : B k) (w : B D.scheme.h × B A.k)
    (hw : q.R.prev i j l = some w) :
    (q.received self i j).2 (request Y k (.inr l)) = q.old.2 (q.R.parent i) w.1 := by
  simp only [received, question, (request Y k).injective.extend_apply, Sum.elim_inr, ticketAt, Relocation.flags, hw, hl]
  rfl

end Query
end Unification.OmegaNetworks.Assembly.Attachment
end

/-! # Pin bijections for the retained border and the new core -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Attachment
open Coloring Packing
open scoped Classical

def atVertex {F : Type} (S : Scheme F) (s : S.format.obj) (i : S.Vtx) :=
  Station.ofPattern (S.pattern s i) i.2.2

namespace Relocation.Moves
variable {F T : Type} [Field F] [Fintype T] {D Y : Template F} {A : Attachment D} {k : ℕ}
  {x y a b : Wire} {u v : ℕ} {L : Fringe x y T} {G : HostNet F L D.scheme.h u}
  {H : HostNet F L Y.scheme.h v} {Z : Border F T a b x y} {r : A.format.obj} {s : Y.format.obj}
  {R : A.Relocation Y k} {q : A.Encloses r G Z} {p : Y.Encodes s H} {slot : T → B k}
  (h : R.Moves q p slot) {live : B Y.scheme.m → B Y.scheme.h → Bool}
  (ok : WriteActive p live) (links : A.Links Y k)

local notation "W" => scheme (A.transport Y k)
local notation "out" => rows (A.transport Y k) (R.write r s live links)

include ok in
theorem core_shape (i : H.diagram.V) :
    atVertex W out (h.vertex (.inl i)) =
      (atVertex Y.scheme s.1 (p.post.vertex i)).enlarge (A.inner Y) := by
  unfold atVertex
  rw [R.shape, p.post.vertex_eq]
  simp only [station, localRecord, Prod.mk.eta, h.core_origin ok, ↓reduceIte]
  rfl

theorem outer_shape (i : T) :
    atVertex W out (h.vertex (.inr i)) =
      (atVertex A.scheme (A.rows r) (q.pres.vertex (.inr i))).enlarge (A.outer Y) := by
  unfold atVertex
  rw [R.shape]
  have hi : (h.vertex (.inr i)).2.2 ≠ 0 := h.positive i
  simp only [station, localRecord, Prod.mk.eta, h.frozen_origin, ite_eq_right hi, ↓reduceIte]
  rfl

include ok in
theorem blank_shape (j : Place Y k) (hj : j ∉ Set.range h.vertex) :
    atVertex W out j = Station.blank := by
  unfold atVertex
  rw [R.shape]
  have hf := mt (h.in_range ok j).mp hj
  simp only [station, localRecord, Prod.mk.eta, ite_eq_right hf]

def seating : (W).Seating out (Z.attach H.diagram) where
  vertex := h.vertex
  pin
    | .inl i => (p.post.pin i).trans (Station.ports (h.core_shape ok links i))
    | .inr i => (q.pres.pin (.inr i)).trans (Station.ports (h.outer_shape links i))
  cover j := by
    by_contra! he
    have ht := h.blank_shape ok links j.1.1 (by rintro ⟨a, ha⟩; exact he a ha)
    have hw : (W).width out j.1 = 0 := congrArg (fun c => c.width j.1.2) ht
    exact Fin.elim0 (j.2.cast hw)
  sample := by
    rintro (v|t) q'
    · exact (Station.eval_at (h.core_shape ok links v) q').trans (p.post.sample v _)
    · exact (Station.eval_at (h.outer_shape links t) q').trans (q.pres.sample (.inr t) _)
  vacant j hj := by
    change ∀ t, (atVertex W out j).value t = 1
    rw [h.blank_shape ok links j hj]
    exact fun _ => rfl

theorem core_pin (i : H.diagram.V) (j : H.diagram.Port i) :
    ((h.seating ok links).pin (.inl i) j).1 = A.inner Y (p.post.pin i j).1 ∧
    ((h.seating ok links).pin (.inl i) j).2.val = (p.post.pin i j).2.val :=
  Station.ports_at (h.core_shape ok links i) (p.post.pin i j)

theorem outer_pin (i : T) (j : (Z.attach G.diagram).Port (.inr i)) :
    ((h.seating ok links).pin (.inr i) j).1 = A.outer Y (q.pres.pin (.inr i) j).1 ∧
    ((h.seating ok links).pin (.inr i) j).2.val = (q.pres.pin (.inr i) j).2.val :=
  Station.ports_at (h.outer_shape links i) (q.pres.pin (.inr i) j)

end Relocation.Moves
end Unification.OmegaNetworks.Assembly.Attachment
end

/-! # Following the ordered bits from both sides of an attachment -/

noncomputable section
namespace Unification.OmegaNetworks
open Coloring Packing
open scoped Classical

variable {F T : Type} [Fintype T] {x y a b : Wire}

namespace Packing.Border
variable (Z : Border F T a b x y) (G : Diagram F x y)

def coreEnd : G.End → (Z.attach G).End
  | .inl (.inl i) => .inl (.inr (.inr (.inl i)))
  | .inr (.inl i) => .inr (.inr (.inr (.inr i)))
  | .inl (.inr e) => .inl (.inr (.inl e))
  | .inr (.inr e) => .inr (.inr (.inl e))

theorem core_port (i : G.V) (j : G.Port i) :
    Z.coreEnd G (G.portEquiv ⟨i, j⟩) = (Z.attach G).portEquiv ⟨.inl i, j⟩ := by
  rcases j with j|j
  · change Z.coreEnd G (.inl (G.src ⟨i, j⟩)) = .inl (merge _ _ _ _ (.inl (G.src ⟨i, j⟩)))
    cases G.src ⟨i, j⟩ <;> rfl
  · change Z.coreEnd G (.inr (G.dst ⟨i, j⟩)) =
      .inr (Sum.map id (Sum.map id Sum.swap) (merge _ _ _ _ (.inl (G.dst ⟨i, j⟩))))
    cases G.dst ⟨i, j⟩ <;> rfl

abbrev Ends (a b x y : Wire) := (slots a ⊕ slots y) ⊕ (slots b ⊕ slots x)

def outerEnd : Ends a b x y → (Z.attach G).End
  | .inl (.inl i) => .inl (.inl i)
  | .inr (.inl i) => .inr (.inl i)
  | .inl (.inr i) => .inl (.inr (.inr (.inr i)))
  | .inr (.inr i) => .inr (.inr (.inr (.inl i)))

def ports : (Σ i, Transcript.Ports (Z.table i)) ≃ Ends a b x y :=
  (Equiv.sigmaSumDistrib _ _).trans (Z.src.sumCongr Z.dst)

def owner (i : Ends a b x y) := (Z.ports.symm i).1

theorem outer_port (i : T) (j : Transcript.Ports (Z.table i)) :
    Z.outerEnd G (Z.ports ⟨i, j⟩) = (Z.attach G).portEquiv ⟨.inr i, j⟩ := by
  rcases j with j|j
  · change Z.outerEnd G (.inl (Z.src ⟨i, j⟩)) = .inl (merge _ _ _ _ (.inr (Z.src ⟨i, j⟩)))
    cases Z.src ⟨i, j⟩ <;> rfl
  · change Z.outerEnd G (.inr (Z.dst ⟨i, j⟩)) =
      .inr (Sum.map id (Sum.map id Sum.swap) (merge _ _ _ _ (.inr (Z.dst ⟨i, j⟩))))
    cases Z.dst ⟨i, j⟩ <;> rfl

def other : slots x ⊕ slots y → Ends a b x y
  | .inl i => .inr (.inr i)
  | .inr i => .inl (.inr i)

omit [Fintype T] in
theorem owner_other (i : slots x ⊕ slots y) : Z.owner (other i) = Z.tensor i := by cases i <;> rfl

end Packing.Border

namespace Assembly.Attachment
variable [Field F] {D Y : Template F} {A : Attachment D} {k : ℕ}
  {u v : ℕ} {L : Fringe x y T} {G : HostNet F L D.scheme.h u}
  {H : HostNet F L Y.scheme.h v} {Z : Border F T a b x y} {r : A.format.obj} {s : Y.format.obj}
  {R : A.Relocation Y k} (q : A.Encloses r G Z) {p : Y.Encodes s H} {slot : T → B k}

theorem Encloses.core_end (i : G.diagram.End) :
    let e := q.pres.toSeating.ends (Z.coreEnd G.diagram i)
    let f := q.core.post.toSeating.ends i
    e.1 = A.fromCore f.1 ∧ e.2.val = f.2.val := by
  obtain ⟨⟨w, j⟩, rfl⟩ := G.diagram.portEquiv.surjective i
  erw [Z.core_port, q.pres.toSeating.ends_at, q.core.post.toSeating.ends_at]
  have hv := q.internal w
  have hp := q.core.post.vertex_eq w
  exact ⟨Prod.ext (hv.trans (congrArg (fun z => (z.1, z.2.1, (0 : B A.k))) hp.symm))
    (q.ordered w j).1, (q.ordered w j).2⟩

theorem Encloses.outer_end (i : Border.Ends a b x y) :
    (q.pres.toSeating.ends (Z.outerEnd G.diagram i)).1.1 = q.pres.vertex (.inr (Z.owner i)) := by
  obtain ⟨⟨w, j⟩, rfl⟩ := Z.ports.surjective i
  erw [Z.outer_port, q.pres.toSeating.ends_at, Border.owner, Equiv.symm_apply_apply]
  rfl

namespace Relocation.Moves
variable {q} (h : R.Moves q p slot) {live : B Y.scheme.m → B Y.scheme.h → Bool}
  (ok : WriteActive p live) (links : A.Links Y k)

theorem core_end (i : H.diagram.End) :
    let e := (h.seating ok links).ends (Z.coreEnd H.diagram i)
    let f := p.post.toSeating.ends i
    e.1 = (A.transport Y k).fromCore f.1 ∧ e.2.val = f.2.val := by
  obtain ⟨⟨w, j⟩, rfl⟩ := H.diagram.portEquiv.surjective i
  erw [Z.core_port, (h.seating ok links).ends_at, p.post.toSeating.ends_at]
  have hv := congrArg (fun z => (z.1, z.2.1, (0 : B k))) (p.post.vertex_eq w).symm
  exact ⟨Prod.ext hv (h.core_pin ok links w j).1, (h.core_pin ok links w j).2⟩

theorem outer_end (i : Border.Ends a b x y) :
    let e := (h.seating ok links).ends (Z.outerEnd H.diagram i)
    let f := q.pres.toSeating.ends (Z.outerEnd G.diagram i)
    e.1 = (frozen p slot (Z.owner i), A.outer Y f.1.2) ∧ e.2.val = f.2.val := by
  obtain ⟨⟨w, j⟩, rfl⟩ := Z.ports.surjective i
  erw [Z.outer_port, Z.outer_port, (h.seating ok links).ends_at, q.pres.toSeating.ends_at, Border.owner, Equiv.symm_apply_apply]
  exact ⟨Prod.ext rfl (h.outer_pin ok links w j).1, (h.outer_pin ok links w j).2⟩

end Relocation.Moves
end Assembly.Attachment
end Unification.OmegaNetworks
end

/-! # Certifying a directed presentation by checking individual bits -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Scheme.Seating
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {r : S.format.obj} {a b : Wire}
  {G : Diagram F a b} (p : S.Seating r G)

def Bond (x y : G.End) : Prop :=
  S.Joins r (p.ends x) (p.ends y) ∧ S.Joins r (p.ends y) (p.ends x) ∧
    S.direction r (p.ends x).1 = x.isRight ∧ S.direction r (p.ends y).1 = y.isRight

theorem Bond.swap {p} {x y : G.End} (h : Bond (S := S) (r := r) p x y) : p.Bond y x :=
  ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

def Free (x : G.End) : Prop := S.peer r (p.ends x).1 = none ∧ S.direction r (p.ends x).1 = x.isRight

structure Connected : Prop where
  used : ∀ i, S.peer r i ≠ none → 0 < S.width r i
  bond : ∀ e, p.Bond (.inl (.inr e)) (.inr (.inr e))
  input : ∀ i, p.Free (.inl (.inl i))
  output : ∀ i, p.Free (.inr (.inl i))

namespace Connected
variable {p} (h : p.Connected)
include h

private theorem other {q : S.Pin r} {j : S.Span} (he : S.peer r q.1 = some j) :
    S.peer r j = some q.1 ∧ q.2.val < S.width r j ∧ S.direction r q.1 ≠ S.direction r j := by
  obtain ⟨x, rfl⟩ := p.ends.surjective q
  have aux {y : G.End} (b : p.Bond x y) (hn : x.isRight ≠ y.isRight) :
      S.peer r j = some (p.ends x).1 ∧ (p.ends x).2.val < S.width r j ∧
        S.direction r (p.ends x).1 ≠ S.direction r j := by
    rw [b.1.1, Option.some.injEq] at he
    subst j
    rw [b.1.2, b.2.2.1, b.2.2.2]
    exact ⟨b.2.1.1, (p.ends y).2.isLt, hn⟩
  rcases x with (i|e)|(i|e)
  · rw [(h.input i).1] at he
    cases he
  · exact aux (h.bond e) Bool.false_ne_true
  · rw [(h.output i).1] at he
    cases he
  · exact aux (h.bond e).swap Bool.false_ne_true.symm

private theorem size {i j : S.Span} (he : S.peer r i = some j) : S.width r i ≤ S.width r j := by
  by_contra! hn
  exact (lt_irrefl _) (h.other (q := ⟨i, ⟨_, hn⟩⟩) he).2.1

theorem proper : S.Proper r := by
  intro i j he
  have hi := h.used i (by rw [he]; simp)
  obtain ⟨hj, _, hd⟩ := h.other (q := ⟨i, ⟨0, hi⟩⟩) he
  exact ⟨hj, le_antisymm (h.size he) (h.size hj), hd⟩

def presentation : S.Presentation r G :=
  ⟨p, h.proper, fun i => (h.bond i).1, fun i => (h.input i).1, fun i => (h.output i).1⟩

theorem directed : h.presentation.Directed := by
  rintro ((i|e)|(i|e))
  · exact (h.input i).2
  · exact (h.bond e).2.2.1
  · exact (h.output i).2
  · exact (h.bond e).2.2.2

end Connected
end Unification.OmegaNetworks.Assembly.Scheme.Seating
end

section
/-! # Comparing the two address lists at one host -/

namespace Unification.OmegaNetworks.Assembly.Attachment.Alias
open Coloring

abbrev Input (m d d' p : ℕ) : Format :=
  .pair (.vec p (.vec d (.addr m))) (.vec d' (.vec p (.addr m)))

abbrev Output (d d' p : ℕ) : Format :=
  .vec p (.vec d (.vec d' (.vec p .bit)))

def mask {m d d' p : ℕ} (x : (Input m d d' p).obj) : (Output d d' p).obj :=
  fun i j y t => decide (x.1 i j = x.2 y t)

theorem mask_circuit (F : Type) [Field F] (m d d' p : ℕ) :
    Circuit F (Input m d d' p) (Output d d' p) mask ((100 + m + 2 ^ d + 2 ^ d' + 2 ^ p) ^ 100) := by
  let A := Input m d d' p
  let D := Format.vec p (.vec d (.vec d' (.vec p (.pair (.addr m) (.addr m)))))
  let f : A.obj → D.obj := fun x i j y t => (x.1 i j, x.2 y t)
  have wire : Circuit F A D f (A.width + 2 * D.width) := by
    apply Circuit.project (A := A) (D := D) (fun (i, j, y, t, b) =>
      Sum.elim (fun z => Sum.inl (i, j, z)) (fun z => Sum.inr (y, t, z)) b)
    rintro x ⟨i, j, y, t, z|z⟩ <;> rfl
  have eqs := Circuit.map (h := p) _ (fun _ =>
    Circuit.map (h := d) _ (fun _ =>
      Circuit.map (h := d') _ (fun _ =>
        Circuit.map (h := p) _ (fun _ => numeric_eq F m))))
  refine (wire.comp eqs).mono ?_
  simp only [A, D, Input, Format.width_vec, Format.width_pair, Format.width_addr]
  let s := 100 + m + 2 ^ d + 2 ^ d' + 2 ^ p
  have h₁ : 0 ≤ 2 ^ d := Nat.zero_le _
  have h₂ : 0 ≤ 2 ^ d' := Nat.zero_le _
  have h₃ : 0 ≤ 2 ^ p := Nat.zero_le _
  have hs : 100 ≤ s := by dsimp [s]; omega
  have hm : m ≤ s := by dsimp [s]; omega
  have hd : 2 ^ d ≤ s := by dsimp [s]; omega
  have hd' : 2 ^ d' ≤ s := by dsimp [s]; omega
  have hp : 2 ^ p ≤ s := by dsimp [s]; omega
  calc
    _ ≤ s * (s * s) + s * (s * s) + 2 * (s * (s * (s * (s * (s + s))))) + s * (s * (s * (s * (2 * s + s)))) := by
      gcongr; omega
    _ = 2 * s ^ 3 + 7 * s ^ 5 := by ring
    _ ≤ 9 * s ^ 5 := by
      have := Nat.pow_le_pow_right (show 0 < s by omega) (show 3 ≤ 5 by decide)
      omega
    _ ≤ s ^ 6 := by rw [show s ^ 6 = s * s ^ 5 by ring]; gcongr; omega
    _ ≤ s ^ 100 := Nat.pow_le_pow_right (by omega) (by decide)

end Unification.OmegaNetworks.Assembly.Attachment.Alias
end

/-! # Ordered reads from the short records of neighboring hosts -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Attachment
open Coloring

private theorem read_budget (n u v l : ℕ) :
    (100 + (n + u + v + l + u * l)) ^ 50 ≤ (100 + n + u + v + l) ^ 100 := by
  rw [show 100 = 2 * 50 from rfl, pow_mul]
  gcongr
  ring_nf
  omega

set_option maxHeartbeats 600000 in
/-- For each request column, gather the whole neighbor list at the requested block,
then select the requested neighbor. Padding repeats existing rows and is removed
by a fixed projection, so arbitrary repetitions and order are preserved. -/
theorem local_read (F : Type) [Field F] (n a d p l : ℕ) (ha : a ≤ n) :
    Circuit F (.pair (.vec d (.vec n (.addr l))) (.vec a (.vec p (.pair (.addr d) (.addr n)))))
      (.vec a (.vec p (.addr l))) (fun x i j => x.1 (x.2 i j).1 (x.2 i j).2)
      (2 ^ n * (100 + n + 2 ^ d + 2 ^ p + l) ^ 100) := by
  let A := Format.pair (.vec d (.vec n (.addr l))) (.vec a (.vec p (.pair (.addr d) (.addr n))))
  let U := Format.vec d (.addr l)
  let k := n + 2 ^ d + 2 ^ p + l + 2 ^ d * l
  have := Nat.lt_two_pow_self (n := d)
  have := Nat.lt_two_pow_self (n := p)
  have hn : n ≤ k := by unfold k; omega
  have hd : 2 ^ d ≤ k := by unfold k; omega
  have hp : 2 ^ p ≤ k := by unfold k; omega
  have hl : l ≤ k := by unfold k; omega
  have hdn : d + n ≤ k := by unfold k; omega
  have hu : U.width ≤ k := by rw [Format.width_vec, Format.width_addr]; unfold k; omega
  have hrows : 2 ^ a ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) ha
  let up := Fin.castLEEmb hrows
  let down := Function.invFun up
  have cancel (i : B a) : down (up i) = i := Function.leftInverse_invFun up.injective i
  have hA : A.width ≤ 2 ^ n * (100 + k) ^ 2 := by
    simp only [A, Format.width_pair, Format.width_vec, Format.width_addr]
    rw [mul_left_comm (2 ^ d)]
    calc
      _ ≤ 2 ^ n * k + 2 ^ n * (k * k) := by
        have h : 2 ^ d * l ≤ k := by unfold k; omega
        gcongr
      _ ≤ _ := by rw [← mul_add]; gcongr; ring_nf; omega
  have hv (V : Format) (hv : V.width ≤ k) : (Format.vec n V).width ≤ 2 ^ n * (100 + k) ^ 2 := by
    rw [Format.width_vec]
    exact Nat.mul_le_mul_left _ (by nlinarith only [hv])
  have table : Cheap F n k A (.vec n U) (fun x i t => x.1 t i) 3 :=
    Cheap.project F hA (hv U hu) (fun z => .inl (z.2.1, z.1, z.2.2)) (fun _ _ => rfl)
  have each (j : B p) : Cheap F n k A (.vec n (.addr l))
      (fun x i => x.1 (x.2 (down i) j).1 (x.2 (down i) j).2) 13 := by
    have block : Cheap F n k A (Perm n) (fun x i => (x.2 (down i) j).2) 3 :=
      Cheap.project F hA (hv (.addr n) (by simpa))
        (fun z => .inr (down z.1, j, .inr z.2)) (fun _ _ => rfl)
    have near : Cheap F n k A (.vec n (.addr d)) (fun x i => (x.2 (down i) j).1) 3 :=
      Cheap.project F hA (hv (.addr d) (by rw [Format.width_addr]; omega))
        (fun z => .inr (down z.1, j, .inl z.2)) (fun _ _ => rfl)
    have records := (table.pair block).comp (Cheap.lookup F n k U hn hu)
    exact (near.pair records).zip.comp
      (Cheap.map (fun _ => _) (fun _ => Match.read_one F (.addr l) (by omega) (by simpa) hd))
  let Z := Format.vec p (.vec n (.addr l))
  let W := Format.vec a (.vec p (.addr l))
  have hz : Z.width ≤ 2 ^ n * (100 + k) ^ 2 := by
    simp only [Z, Format.width_vec, Format.width_addr, pow_two]
    rw [mul_left_comm (2 ^ p)]
    gcongr <;> omega
  have hw : W.width ≤ 2 ^ n * (100 + k) ^ 2 := by
    simp only [W, Format.width_vec, Format.width_addr, pow_two]
    gcongr <;> omega
  have out : Cheap F n k Z W (fun x i j => x j (up i)) 3 :=
    Cheap.project F hz hw (fun z => (z.2.1, up z.1, z.2.2)) (fun _ _ => rfl)
  have ans := (Cheap.share _ each hp).comp out
  simp only [Function.comp_def, cancel] at ans
  obtain ⟨m, hm, hcost⟩ := ans.mono (d := 50) (by decide)
  refine hm.mono ((show m ≤ 2 ^ n * (100 + k) ^ 50 by omega).trans ?_)
  exact Nat.mul_le_mul_left _ (read_budget n (2 ^ d) (2 ^ p) l)

end Unification.OmegaNetworks.Assembly.Attachment
end

/-! # Reattaching the frozen tables in their original port order -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Scheme.Presentation
open Packing
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {S : Scheme F} {r : S.format.obj}
    {G : Diagram F x y} (p : S.Presentation r G) (Z : Freeze G)

local notation "J" => Z.border.attach Z.core

def original : (J).V ≃ G.V :=
  (Equiv.sumComm _ _).trans (Equiv.sumCompl Z.frozen)

def joinedPin (i : (J).V) : (J).Port i ≃ S.LocalPin r (p.vertex (original Z i)) :=
  match i with
  | .inl v => p.pin v.val
  | .inr v => p.pin v.val

def joinedSeat : S.Seating r J where
  vertex := (original Z).toEmbedding.trans p.vertex
  pin := p.joinedPin Z
  cover i := by
    obtain ⟨v, hv⟩ := p.cover i
    obtain ⟨u, rfl⟩ := (original Z).surjective v
    exact ⟨u, hv⟩
  sample v t := by rcases v with v|v <;> exact p.sample v.val t
  vacant v hv t := p.vacant v (by
    rintro ⟨i, rfl⟩
    obtain ⟨u, rfl⟩ := (original Z).surjective i
    exact hv ⟨u, rfl⟩) t

private def joinedEnd : (J).End ≃ G.End :=
  ((Equiv.refl _).sumCongr Z.edges).sumCongr ((Equiv.refl _).sumCongr Z.edges)

theorem joined_at (i : (J).End) :
    (p.joinedSeat Z).ends i = p.toSeating.ends (joinedEnd Z i) := by
  rcases i with (_|_|_|_)|(_|_|_|_) <;> rfl

def joined : S.Presentation r J where
  toSeating := p.joinedSeat Z
  proper := p.proper
  input i := by rw [joined_at]; exact p.input i
  output i := by rw [joined_at]; exact p.output i
  internal i := by rw [joined_at, joined_at]; exact p.internal (Z.edges i)

theorem joined_directed (hd : p.Directed) : (p.joined Z).Directed := by
  intro i
  change S.direction r ((p.joinedSeat Z).ends i).1 = _
  rw [joined_at, hd]
  cases i <;> rfl

theorem joined_boundary (i : slots x ⊕ slots y) :
    (p.joined Z).boundary i = p.boundary i := by
  apply Subtype.ext
  cases i <;> rfl

end Unification.OmegaNetworks.Assembly.Scheme.Presentation
end

section
/-!
# Reading neighboring rows and comparing old host addresses

The comparison bits are computed once per host and reused in every row.
The width of an address therefore contributes independently of the row count.
-/

namespace Unification.OmegaNetworks.Assembly.Attachment.Inspect
open Coloring

abbrev Packet (m d p a : ℕ) (A : Format) : Format :=
  .pair (.vec p (.addr m)) (.pair (.vec p (.vec d (.addr m))) (.vec a A))

abbrev Input (m d m' d' p a : ℕ) (A : Format) :=
  Fmt.bank m' d' (Packet m d p a A)

abbrev Row (d d' p : ℕ) (A : Format) : Format :=
  .pair (Alias.Output d d' p) (.pair A (.vec d' A))

abbrev Output (d m' d' p a : ℕ) (A : Format) : Format :=
  .vec m' (.vec a (Row d d' p A))

def cost (m d m' d' p a : ℕ) (A : Format) (v N : ℕ) :=
  gatherCost m' d' v N +
  56 * (Input m d m' d' p a A).width +
  32 * (Format.vec m' (.vec d' (Packet m d p a A))).width +
  8 * (Format.vec m' (Alias.Input m d d' p)).width +
  4 * (Format.vec m' (Alias.Output d d' p)).width +
  8 * (Output d m' d' p a A).width +
  4 * (2 ^ m' * (100 + m + 2 ^ d + 2 ^ d' + 2 ^ p) ^ 100)

variable {F : Type} [Field F] {u v N m d m' d' p a : ℕ}
  {A : Format} {L : Set (Table F)} {I : Type*}

def view (x : (Input m d m' d' p a A).obj) : (Output d m' d' p a A).obj :=
  fun i j =>
    (Alias.mask ((x i).2.2.1, fun t => (x ((x i).1 t)).2.1),
     (x i).2.2.2 j, fun t => (x ((x i).1 t)).2.2.2 j)

theorem run (hu : 3 ≤ u) (ht : Access F u L (m' + d') v N)
    (hc : (Packet m d p a A).width ≤ v) (X : I → (Input m d m' d' p a A).obj)
    (hx : ∀ i, Fmt.Reciprocal (Packet m d p a A) (X i)) :
    Computes F u L (Input m d m' d' p a A) (Output d m' d' p a A)
      X (fun i => view (X i)) (fun _ => 1) (cost m d m' d' p a A v N) := by
  let T := Input m d m' d' p a A
  let R := Format.vec m' (.vec d' (Packet m d p a A))
  let U := Format.vec m' (Alias.Input m d d' p)
  let V := Format.vec m' (Alias.Output d d' p)
  let W := Format.pair T R
  let Y := Format.pair V W
  let Z := Output d m' d' p a A
  let select : W.obj → U.obj := fun x i => ((x.1 i).2.2.1, fun t => (x.2 i t).1)
  have pre : Circuit F W U select (W.width + 2 * U.width) := by
    apply Circuit.project (A := W) (D := U) (fun (i, b) =>
      Sum.elim (fun y => .inl (i, .inr (.inr (.inl y))))
        (fun t => .inr (i, t.1, .inl t.2)) b)
    rintro x ⟨i, b|b⟩ <;> rfl
  have cmp := pre.comp (Circuit.map (h := m') _ (fun _ => Alias.mask_circuit F m d d' p))
  let arrange : Y.obj → Z.obj := fun x i j =>
    (x.1 i, (x.2.1 i).2.2.2 j, fun t => (x.2.2 i t).2.2 j)
  have post : Circuit F Y Z arrange (Y.width + 2 * Z.width) := by
    apply Circuit.project (A := Y) (D := Z) (fun (i, j, b) =>
      Sum.elim (fun y => .inl (i, y)) (Sum.elim
        (fun y => .inr (.inl (i, .inr (.inr (.inr (j, y))))))
        (fun t => .inr (.inr (i, t.1, .inr (.inr (j, t.2)))))) b)
    rintro x ⟨i, j, b|b|b⟩ <;> rfl
  have read := (cmp.pair (Circuit.id F W)).comp post
  have keep := Computes.of_map (L := L) (x := X) (Map.circuit hu (Circuit.id F T)) (fun _ => rfl)
  have both := keep.pair hu (gather_neighbors (Packet m d p a A) hu ht hc X hx)
  have h := both.comp (Computes.of_map (Map.circuit hu read)
    (y := fun i => view (X i)) (fun _ => rfl))
  simp only [one_mul] at h
  refine h.mono ?_
  unfold cost
  simp only [W, Y, Format.width_pair, T, R, U, V, Z]
  omega

end Unification.OmegaNetworks.Assembly.Attachment.Inspect
end

/-!
# Keeping a full presentation beside a frozen core

The status mask sends mobile vertices to lane zero and frozen
vertices to lane one. The bit order within each span is unchanged.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly
open Coloring
open scoped Classical

variable {F : Type} [Field F]

namespace Pattern
variable {d k e : ℕ} (P : Pattern F d k e) (mobile : Bool) (peerMobile : B d → Bool)

def lane (mobile : Bool) : B 1 := if mobile then 0 else 1

def reseat : Pattern F d 1 e where
  width j s := if j = lane mobile then P.width 0 s else 0
  direction _ s := P.direction 0 s
  peer j s := if j = lane mobile
    then (P.peer 0 s).map (fun a => (a.1, lane (peerMobile a.1), a.2.2)) else none
  value j z := if h : j = lane mobile
    then P.value 0 (fun s i => z s (i.cast (ite_eq_left h).symm)) else 1

end Pattern

namespace Template
variable (D : Template F) (u : ℕ) (scale : ℝ)

abbrev borderCode := Format.pair (.addr D.scheme.cutCode.width) (.addr D.count)

abbrev border : Attachment (D.cut u scale) where
  k := 1
  e := D.scheme.e
  ℓ := D.borderCode.width
  decode i :=
    let k := D.scheme.cutCode.serial.symm (D.borderCode.serial.symm i).1
    (D.scheme.decode k.1).reseat k.2.1 k.2.2
  live i j :=
    let c := D.borderCode.serial.symm i
    decide (0 < D.load c.2 ∧ j = Pattern.lane (D.scheme.cutCode.serial.symm c.1).2.1)
  charge i _ := D.load (D.borderCode.serial.symm i).2
  coreSpan := Function.Embedding.refl _

def enclose (r : D.format.obj) : (D.border u scale).format.obj :=
  (D.remove u scale r, fun v i => D.borderCode.serial ((((D.remove u scale r).1 v).2 i), D.counter r v i))

theorem border_length : (D.border u scale).ℓ = D.scheme.ℓ + 1 + 2 ^ D.scheme.d + D.count := by
  change D.borderCode.width = _
  rw [borderCode, Format.width_pair, Format.width_addr, Format.width_addr]
  exact congrArg (·+D.count) D.scheme.cut_length

end Template
end Unification.OmegaNetworks.Assembly
end

/-! # Widths, peers and table values under the two-lane placement -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Template.FreezeInput
open Coloring
open scoped Classical
variable {F : Type} [Field F] (D : Template F) (u : ℕ) (scale : ℝ) (r : D.format.obj)
local notation "S" => D.scheme
local notation "A" => D.border u scale
local notation "U" => Attachment.scheme (D.border u scale)
local notation "out" => Attachment.rows (D.border u scale) (D.enclose u scale r)

def dest (v : (S).Vtx) : (U).Vtx := (v.1, v.2.1, Pattern.lane (D.mobile r v.1))
abbrev newSpan (t : (S).Span) : (U).Span := (dest D u scale r t.1, t.2)
def src (v : (U).Vtx) : (S).Vtx := (v.1, v.2.1, 0)

theorem pattern (v : (U).Vtx) :
    (U).pattern out v = ((S).pattern r.1 (src D u scale v)).reseat (D.mobile r v.1) (D.mobile r ∘ D.nav r v.1) := by
  simp only [Scheme.pattern, Attachment.rows, Attachment.scheme, border, enclose, remove, Scheme.remove,
    Equiv.symm_apply_apply, src, nav]

theorem width (v : (U).Vtx) (i : B D.scheme.e) :
    (U).width out (v, i) = if v.2.2 = Pattern.lane (D.mobile r v.1) then (S).width r.1 (src D u scale v, i) else 0 := by
  rw [Scheme.width, pattern]
  rfl

theorem peer (v : (U).Vtx) (i : B D.scheme.e) :
    (U).peer out (v, i) = if v.2.2 = Pattern.lane (D.mobile r v.1)
      then ((S).peer r.1 (src D u scale v, i)).map (newSpan D u scale r) else none := by
  rw [Scheme.peer, pattern]
  unfold Pattern.reseat
  dsimp only
  split
  · simp only [Scheme.peer, Option.map_map]
    rfl
  · rfl

theorem untouched (v : (U).Vtx) (h : v.2.2 ≠ Pattern.lane (D.mobile r v.1))
    (t : (U).LocalPin out v → Bool) : (U).table out v t = 1 := by
  have aux (q : Pattern F D.scheme.d 1 D.scheme.e)
      (he : q = ((S).pattern r.1 (src D u scale v)).reseat (D.mobile r v.1) (D.mobile r ∘ D.nav r v.1))
      (x : ∀ j, Fin (q.width v.2.2 j) → Bool) : q.value v.2.2 x = 1 := by
    subst q; exact dite_eq_right h
  exact aux _ (pattern D u scale r v) _

variable (h : D.scheme.k = 0)

include h in
omit [Field F] in
theorem slot (v : (S).Vtx) : v.2.2 = 0 := by
  apply Fin.ext
  have hv := v.2.2.isLt
  simp only [h, pow_zero, Fin.val_zero] at *
  omega

include h in
theorem src_dest (v : (S).Vtx) : src D u scale (dest D u scale r v) = v :=
  Prod.ext rfl (Prod.ext rfl (slot D h v).symm)

theorem dest_src (v : (U).Vtx) (hv : v.2.2 = Pattern.lane (D.mobile r v.1)) :
    dest D u scale r (src D u scale v) = v := Prod.ext rfl (Prod.ext rfl hv.symm)

include h in
theorem width_at (t : (S).Span) : (U).width out (newSpan D u scale r t) = (S).width r.1 t := by
  rw [newSpan, width, src_dest _ _ _ _ h]
  simp only [dest, ite_true]

include h in
theorem peer_at (t : (S).Span) :
    (U).peer out (newSpan D u scale r t) = ((S).peer r.1 t).map (newSpan D u scale r) := by
  rw [newSpan, peer, src_dest _ _ _ _ h]
  simp only [dest, ite_true]

include h in
theorem direction_at (t : (S).Span) :
    (U).direction out (newSpan D u scale r t) = (S).direction r.1 t := by
  rw [Scheme.direction, pattern]
  change ((S).pattern r.1 t.1).direction 0 t.2 = _
  rw [Scheme.direction, slot D h t.1]

def pin (v : (S).Vtx) : (S).LocalPin r.1 v ≃ (U).LocalPin out (dest D u scale r v) :=
  Equiv.sigmaCongrRight fun j => finCongr (width_at D u scale r h (v, j)).symm

private theorem preserved {d k e : ℕ} (P : Pattern F d k e) (q : Pattern F d 1 e)
    (j : B k) (hj : j = 0) (b : Bool) (f : B d → Bool) (he : q = P.reseat b f)
    (hw : ∀ i, P.width j i = q.width (Pattern.lane b) i)
    (z : ∀ i, Fin (q.width (Pattern.lane b) i) → Bool) :
    q.value (Pattern.lane b) z = P.value j (fun i t => z i (t.cast (hw i))) := by
  subst q; subst j
  exact dite_eq_left rfl

theorem table_at (v : (S).Vtx) (t : (U).LocalPin out (dest D u scale r v) → Bool) :
    (U).table out (dest D u scale r v) t = (S).table r.1 v (t ∘ pin D u scale r h v) :=
  preserved _ _ _ (slot D h v) _ _ (pattern D u scale r (dest D u scale r v))
    (fun i => (width_at D u scale r h (v, i)).symm) (fun j k => t ⟨j, k⟩)

end Unification.OmegaNetworks.Assembly.Template.FreezeInput
end

/-!
# Computing both records at the input to a frozen round

Ask for the cut on the first copy and carry the status bits and
original labels on the second. Serializing a short label only
reindexes its positions.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Template
open Coloring
open scoped Classical
variable {F : Type} [Field F] (D : Template F)

private theorem serial_bits (A : Format) :
    ∃ e : (Format.addr A.width).pins → A.pins,
      ∀ x i, (Format.addr A.width).code (A.serial x) i = A.code x (e i) := by
  refine ⟨@Fintype.equivOfCardEq _ _ (slotsFintype _) A.finite
    ((card_slots _).trans (wd_word _)), fun x i => ?_⟩
  rw [Format.serial, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

private abbrev RequestCut := D.scheme.cutInput.pair D.format
private abbrev CutReply := D.scheme.cut.format.pair D.format

private def requestCut (s : D.format.obj) : D.RequestCut.obj := ((s.1, D.mobile s), s)

private theorem ask_cut :
    Circuit F D.format D.RequestCut D.requestCut (D.format.width + 34 * D.RequestCut.width) := by
  have h : Install.Depends (D.RequestCut.code ∘ D.requestCut ∘ D.format.code.symm) 1 := by
    have pin (i : D.RequestCut.pins) (j : D.format.pins) (f : Bool → Bool)
        (he : ∀ t, D.RequestCut.code (D.requestCut t) i = f (D.format.code t j)) :
        ∃ s : Finset D.format.pins, s.card ≤ 1 ∧ ∀ x y, (∀ l ∈ s, x l = y l) →
          (D.RequestCut.code ∘ D.requestCut ∘ D.format.code.symm) x i =
          (D.RequestCut.code ∘ D.requestCut ∘ D.format.code.symm) y i := by
      refine ⟨{j}, by simp, fun x y h => ?_⟩
      simp only [Function.comp_apply, he, Equiv.apply_symm_apply, h j (by simp)]
    rintro ((i|⟨v, b⟩)|i)
    · exact pin _ (.inl i) id (fun _ => rfl)
    · exact pin _ (.inr (v, .inl (.inr b))) Bool.not (fun _ => rfl)
    · exact pin _ i id (fun _ => rfl)
  exact h.bnet F

variable (u : ℕ) (scale : ℝ)

private def emitCut (s : D.CutReply.obj) : (D.border u scale).format.obj :=
  ((s.1, fun v => ((s.2.2 v).1, D.flags s.2 v, fun j =>
    D.cutCounter.serial (D.frozen s.2 v, D.counter s.2 v j))),
    fun v j => D.borderCode.serial ((s.1 v).2 j, D.counter s.2 v j))

private theorem emit_cut :
    Circuit F D.CutReply (D.border u scale).format (D.emitCut u scale)
      (D.CutReply.width + 2 * (D.border u scale).format.width) := by
  obtain ⟨k, hk⟩ := serial_bits D.cutCounter
  obtain ⟨l, hl⟩ := serial_bits D.borderCode
  let counter (v : B D.scheme.m) (j : B D.scheme.h) : D.cutCounter.pins → D.CutReply.pins
    | .inl b => .inr (.inr (v, .inl (.inr b)))
    | .inr b => .inr (.inr (v, .inr (.inr (j, b))))
  let border (v : B D.scheme.m) (j : B D.scheme.h) : D.borderCode.pins → D.CutReply.pins
    | .inl b => .inl (v, .inr (j, b))
    | .inr b => .inr (.inr (v, .inr (.inr (j, b))))
  let pin : (D.border u scale).format.pins → D.CutReply.pins
    | .inl (.inl i) => .inl i
    | .inl (.inr (v, .inl i)) => .inr (.inr (v, .inl i))
    | .inl (.inr (v, .inr (.inl i))) => .inr (.inr (v, .inr (.inl i)))
    | .inl (.inr (v, .inr (.inr (j, i)))) => counter v j (k i)
    | .inr (v, j, i) => border v j (l i)
  refine Circuit.project pin ?_
  rintro s ((i | ⟨v, i|i|⟨j, i⟩⟩) | ⟨v, j, i⟩)
  · rfl
  · rfl
  · rfl
  · refine (hk (D.frozen s.2 v, D.counter s.2 v j) i).trans ?_
    change _ = D.CutReply.code s (counter v j (k i))
    cases k i <;> rfl
  · refine (hl ((s.1 v).2 j, D.counter s.2 v j) i).trans ?_
    change _ = D.CutReply.code s (border v j (l i))
    cases l i <;> rfl

def encloseCost := D.scheme.cutCost + 200 * (D.format.width + D.scheme.cutInput.width +
  D.scheme.cut.format.width + (D.border u scale).format.width)

theorem enclose_net {w : ℕ} {L : Set (Table F)} (hw : 3 ≤ w) :
    Map F w L D.format (D.border u scale).format (D.enclose u scale) (D.encloseCost u scale) := by
  have cut := (D.scheme.map_remove (L := L) hw).par (Map.circuit hw (Circuit.id F D.format))
  have network := ((Map.circuit hw D.ask_cut).comp cut).comp (Map.circuit hw (D.emit_cut u scale))
  refine network.mono ?_
  unfold encloseCost RequestCut CutReply
  rw [Format.width_pair D.scheme.cutInput D.format, Format.width_pair D.scheme.cut.format D.format]
  omega

local notation "m" => D.scheme.m
local notation "p" => (2 ^ D.scheme.d)
local notation "ℓ" => D.scheme.ℓ
local notation "h" => D.scheme.h

private theorem enclose_price :
    D.encloseCost u scale =
      2 ^ m * (848 * (p * m) + 800 * p + 1040 + 12 * (100 + (m + p)) ^ 12) +
      2 ^ (m + h) * (1048 * ℓ + 600 * D.count + 608 * p + 808) := by
  have hc : (D.cut u scale).count = 1 + D.count := by
    change D.cutCounter.width = _
    rw [cutCounter, Format.width_pair, Format.width_bit, Format.width_addr]
  have hi : D.scheme.cutInput.width = 2 ^ m * (p * m + 2 ^ h * ℓ) + 2 ^ m := by
    rw [Scheme.cutInput, Format.width_pair, Scheme.format, Fmt.width_rows, Format.width_addr,
      Format.width_vec, Format.width_bit, mul_one]
  have hr : D.scheme.cut.format.width = 2 ^ m * (p * m + 2 ^ h * (ℓ + 1 + p)) := by
    rw [Scheme.format, Fmt.width_rows, Format.width_addr, Scheme.cut_length]
  have ho : (D.border u scale).format.width =
      2 ^ m * (p * (m + 2) + 2 + 2 ^ h * ((ℓ + 1 + p) + (1 + D.count))) + 2 ^ m * (2 ^ h * (ℓ + 1 + p + D.count)) := by
    rw [Attachment.width, border_length, Template.width, hc]
    change 2 ^ m * (p * (m + 2) + 2 + 2 ^ h * (D.scheme.cut.ℓ + (1 + D.count))) + _ = _
    rw [Scheme.cut_length]
  rw [encloseCost, Scheme.cutCost, hi, hr, ho, D.width, pow_add]
  generalize (100 + (m + p)) ^ 12 = w
  ring

/-- The charge repeated in every cell is independent of the host address. -/
theorem enclose_bound {s : ℕ} (hs : 10000 + p + ℓ + D.count ≤ s) :
    D.encloseCost u scale ≤ 2 ^ m * (s + m) ^ 13 + 2 ^ (m + h) * s ^ 2 := by
  rw [enclose_price]
  generalize p = n at *
  have hs' : 10000 ≤ s := by omega
  let t := s + m
  have hn : n ≤ t := by unfold t; omega
  have hm : m ≤ t := Nat.le_add_left ..
  have ht : 10000 ≤ t := hs'.trans (Nat.le_add_right ..)
  have hpow : (100 + (m + n)) ^ 12 ≤ t ^ 12 := Nat.pow_le_pow_left (by unfold t; omega) _
  have hprod : n * m ≤ t ^ 12 := by
    refine (Nat.mul_le_mul hn hm).trans ?_
    rw [← pow_two]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  have ht' : t ≤ t ^ 12 := Nat.le_self_pow (by decide) t
  have h₁ : 848 * (n * m) + 800 * n + 1040 + 12 * (100 + (m + n)) ^ 12 ≤ t ^ 13 := calc
    _ ≤ t ^ 12 * 3000 := by omega
    _ ≤ t ^ 12 * t := Nat.mul_le_mul_left _ (by omega)
    _ = _ := (pow_succ ..).symm
  have h₂ : 1048 * ℓ + 600 * D.count + 608 * n + 808 ≤ s ^ 2 := calc
    _ ≤ s * 4000 := by omega
    _ ≤ s * s := Nat.mul_le_mul_left _ (by omega)
    _ = _ := (pow_two _).symm
  exact Nat.add_le_add (Nat.mul_le_mul_left _ h₁) (Nat.mul_le_mul_left _ h₂)

end Unification.OmegaNetworks.Assembly.Template
end

/-! # Presenting the attached diagram on two station lanes -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Template.FreezeInput
open Coloring
open scoped Classical
variable {F : Type} [Field F] (D : Template F) (u : ℕ) (scale : ℝ) (r : D.format.obj)
local notation "S" => D.scheme
local notation "A" => D.border u scale
local notation "U" => Attachment.scheme (D.border u scale)
local notation "out" => Attachment.rows (D.border u scale) (D.enclose u scale r)
variable (h : D.scheme.k = 0) {x y : Wire} {G : Diagram F x y}
    (p : D.scheme.Presentation r.1 G)

local notation "toLane" => dest D u scale r
local notation "toSpan" => newSpan D u scale r

def position : (S).Vtx ↪ (U).Vtx :=
  ⟨toLane, (show Function.LeftInverse (src D u scale) toLane from src_dest D u scale r h).injective⟩

def seat : (U).Seating out G where
  vertex := p.vertex.trans (position D u scale r h)
  pin i := (p.pin i).trans (pin D u scale r h (p.vertex i))
  sample v t := (table_at D u scale r h _ t).trans (p.sample _ _)
  cover := by
    rintro ⟨⟨v, j⟩, k⟩
    have hw := k.pos
    rw [width] at hw
    split at hw
    · rename_i hv
      obtain ⟨a, ha⟩ := p.cover ⟨(src D u scale v, j), ⟨0, hw⟩⟩
      exact ⟨a, (congrArg toLane ha).trans (dest_src D u scale r v hv)⟩
    · exact (lt_irrefl _ hw).elim
  vacant v hv t := by
    by_cases e : v.2.2 = Pattern.lane (D.mobile r v.1)
    · obtain ⟨w, rfl⟩ : v ∈ Set.range toLane := ⟨_, dest_src _ _ _ _ v e⟩
      apply (table_at D u scale r h w t).trans
      exact p.vacant w (fun ⟨i, he⟩ => hv ⟨i, congrArg toLane he⟩) _
    · exact untouched D u scale r v e t

local notation "q" => seat D u scale r h p

def put (j : (S).Pin r.1) : (U).Pin out := ⟨toSpan j.1, j.2.cast (width_at D u scale r h j.1).symm⟩

theorem ends (i : G.End) : (q).ends i = put D u scale r h (p.toSeating.ends i) := by
  obtain ⟨⟨v, j⟩, rfl⟩ := G.portEquiv.surjective i
  rw [Scheme.Seating.ends_at, Scheme.Seating.ends_at]
  rfl

include h p in
theorem proper : (U).Proper out := by
  rintro ⟨v, i⟩ t ht
  rw [peer] at ht
  split at ht
  swap
  · contradiction
  rename_i he
  obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp ht
  have hv : (v, i) = toSpan (src D u scale v, i) := Prod.ext (dest_src D u scale r v he).symm rfl
  obtain ⟨hb, hw, hd⟩ := p.proper _ _ hk
  rw [hv, peer_at _ _ _ _ h, hb, Option.map_some, width_at _ _ _ _ h, width_at _ _ _ _ h,
    direction_at _ _ _ _ h, direction_at _ _ _ _ h]
  exact ⟨rfl, hw, hd⟩

def present : (U).Presentation out G where
  toSeating := q
  proper := proper D u scale r h p
  internal i := by
    rw [ends, ends]
    refine ⟨?_, (p.internal i).2⟩
    rw [put, peer_at _ _ _ _ h, (p.internal i).1]
    rfl
  input i := by rw [ends, put, peer_at _ _ _ _ h, p.input]; rfl
  output i := by rw [ends, put, peer_at _ _ _ _ h, p.output]; rfl

theorem directed (hd : p.Directed) : (present D u scale r h p).Directed := by
  intro i
  change (U).direction out ((q).ends i).1 = _
  rw [ends, put, direction_at _ _ _ _ h, hd]

theorem boundary (i : slots x ⊕ slots y) :
    ((present D u scale r h p).boundary i).val = put D u scale r h (p.boundary i).val := by
  cases i
  · exact ends D u scale r h p _
  · exact ends D u scale r h p _

end Unification.OmegaNetworks.Assembly.Template.FreezeInput
end

/-!
# The two presentations of a concentrated term

The mobile part retains the order of each unit packet. The full
presentation restores the frozen tables and their tethers.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Template.Shows
open Coloring Packing Rounds
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {u : ℕ}
    {D : Template F} {r : D.format.obj} {Q : LocalTerm F x y D.scheme.h u}
    (s : D.Shows r Q) (h : D.scheme.k = 0) (hu : 0 < u) (L : Fringe Q.freeze.x Q.freeze.y Q.freeze.Fixed)
    (hL : L.tensor = Q.freeze.border.tensor) (hc : L.charge = fun i => Q.charge i.val)
local notation "G" => Q.frame.hostOf hu L hL s.packets
local notation "A" => D.border u L.scale
local notation "rows" => D.enclose u L.scale r
local notation "old" => Scheme.Presentation.original Q.freeze

abbrev attached := FreezeInput.present D u L.scale r h (s.pres.joined Q.freeze)

theorem vertex_at (v : Q.freeze.Core ⊕ Q.freeze.Fixed) :
    (s.attached h L).vertex v = FreezeInput.dest D u L.scale r (s.pres.vertex (old v)) := rfl

theorem mobile_lane (v : Q.freeze.Core) : Pattern.lane (D.mobile r (s.pres.vertex v.val).1) = 0 :=
  ite_eq_left ((s.kept _).mpr v.property)

theorem frozen_lane (v : Q.freeze.Fixed) : Pattern.lane (D.mobile r (s.pres.vertex v.val).1) = 1 :=
  ite_eq_right (fun h => (s.kept _).mp h v.property)

private theorem active (v : (A).scheme.Vtx) :
    (A).live ((rows).2 v.1 v.2.1) v.2.2 = true ↔
      0 < D.load (D.counter r v.1 v.2.1) ∧ v.2.2 = Pattern.lane (D.mobile r v.1) := by
  simp only [border, enclose, remove, Scheme.remove, Equiv.symm_apply_apply, decide_eq_true_eq]

include hu in
private theorem occupied_lane (v : (A).scheme.Vtx) :
    (A).live ((rows).2 v.1 v.2.1) v.2.2 = true ↔ v ∈ Set.range (s.attached h L).vertex := by
  rw [active, s.occupied hu]
  constructor
  · rintro ⟨⟨j, hj⟩, he⟩
    obtain ⟨i, rfl⟩ := (old).surjective j
    refine ⟨i, ?_⟩
    rw [s.vertex_at, hj]
    exact Prod.ext rfl (Prod.ext rfl he.symm)
  · rintro ⟨i, rfl⟩
    rw [s.vertex_at]
    refine ⟨⟨old i, ?_⟩, rfl⟩
    rw [s.vertex]
    rfl

def encloses : (A).Encloses rows G Q.freeze.border where
  full := rfl
  tether := hL
  core := s.encode hu L hL hc
  pres := s.attached h L
  directed := FreezeInput.directed D u L.scale r h (s.pres.joined Q.freeze)
    (s.pres.joined_directed Q.freeze s.directed)
  occupied := s.occupied_lane h hu L
  slot _ := 1
  positive _ := by exact (by decide : (1 : B 1) ≠ 0)
  internal v := by
    change FreezeInput.dest D u L.scale r (s.pres.vertex v.val) = _
    unfold FreezeInput.dest
    rw [s.mobile_lane v, s.vertex]
    rfl
  frozen v := by
    change FreezeInput.dest D u L.scale r (s.pres.vertex v.val) = _
    unfold FreezeInput.dest
    rw [s.frozen_lane v, s.vertex]
    rfl
  charge v := by
    have hm := s.weight_at v.val
    simp only [border, enclose, Equiv.symm_apply_apply]
    exact hm.trans (congrFun hc v).symm
  ordered v j := ⟨rfl, rfl⟩

theorem attached_boundary (i : slots x ⊕ slots y) :
    ((s.attached h L).boundary i).val =
      FreezeInput.put D u L.scale r h (s.pres.boundary i).val := by
  rw [attached, FreezeInput.boundary, s.pres.joined_boundary]

end Unification.OmegaNetworks.Assembly.Template.Shows
end

/-! # The retained exterior payload needs no further permutation -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Template.Shows
open Coloring Packing Rounds

variable {F : Type} [Field F] {x y : Wire} {u : ℕ}
    {D : Template F} {r : D.format.obj} {Q : LocalTerm F x y D.scheme.h u}
    (s : D.Shows r Q) (h : D.scheme.k = 0) (L : Fringe Q.freeze.x Q.freeze.y Q.freeze.Fixed)

theorem outer_lane (i : slots x ⊕ slots y) : ((s.attached h L).boundary i).val.1.1.2.2 = (1 : B 1) := by
  have he : (s.pres.boundary i).val.1.1 = s.pres.vertex (portEnd Q.diagram i) := by
    cases i <;> exact s.pres.end_station _
  rw [s.attached_boundary]
  change Pattern.lane (D.mobile r (s.pres.boundary i).val.1.1.1) = _
  rw [he]
  exact s.frozen_lane ⟨_, Q.freeze.exterior i⟩

theorem retag : s.pres.Retag (s.attached h L) where
  m := rfl
  owner i := by unfold Scheme.owner; rw [attached_boundary]; rfl
  block i := by rw [attached_boundary]; rfl
  span i := by rw [attached_boundary]; rfl
  offset i := by rw [attached_boundary]; rfl
  left i j := (FreezeInput.slot D h _).trans (FreezeInput.slot D h _).symm
  right i j := (s.outer_lane h L i).trans (s.outer_lane h L j).symm

end Unification.OmegaNetworks.Assembly.Template.Shows
end
