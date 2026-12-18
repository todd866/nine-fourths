-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local tensor and price definitions.
import Unification.OmegaNetworks.PriceMates

open Unification.OmegaNetworks.Compression.Rounds

/-!
# Freezing hosts

A retained station keeps all its arguments in order. A span
previously paired to a removed host becomes exterior. The only
additional data per block are one status bit per neighbor and
one for the host itself.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly
open Coloring
open scoped Classical

variable {F : Type} [Field F] {d k e : ℕ}

def Pattern.cut (p : Pattern F d k e) (live : Bool) (nbr : B d → Bool) : Pattern F d k e :=
  if live then { p with peer := fun v i => (p.peer v i).filter (fun j => nbr j.1) }
  else ⟨fun _ _ => 0, fun _ _ => false, fun _ _ => none, fun _ _ => 1⟩

namespace Scheme
variable (S : Scheme F)

abbrev cutCode := Format.pair (.addr S.ℓ) (.pair .bit (.vec S.d .bit))

abbrev cut : Scheme F :=
  { S with ℓ := S.cutCode.width,
           decode := fun c => let v := S.cutCode.serial.symm c
             (S.decode v.1).cut v.2.1 v.2.2 }

theorem cut_length : S.cut.ℓ = S.ℓ + 1 + 2 ^ S.d := by simp [cutCode, add_assoc]

variable (r : S.format.obj) (live : B S.m → Bool)

def remove : S.cut.format.obj :=
  fun v => ((r v).1, fun i => S.cutCode.serial ((r v).2 i, live v, live ∘ (r v).1))

local notation "cutR" => S.remove r live

theorem pattern_cut (v : S.Vtx) :
    S.cut.pattern cutR v = (S.pattern r v).cut (live v.1) (live ∘ (r v.1).1) := by
  simp only [pattern, remove, cut, Equiv.symm_apply_apply]

theorem width_cut (a : S.Span) : S.cut.width cutR a = if live a.1.1 then S.width r a else 0 := by
  unfold width
  rw [pattern_cut]
  unfold Pattern.cut
  split <;> rfl

theorem dir_cut (a : S.Span) (h : live a.1.1 = true) :
    S.cut.direction cutR a = S.direction r a := by
  unfold direction
  rw [pattern_cut, Pattern.cut, ite_eq_left h]

theorem peer_cut (a : S.Span) :
    S.cut.peer cutR a = if live a.1.1 then (S.peer r a).filter (fun v => live v.1.1) else none := by
  unfold peer
  rw [pattern_cut, Pattern.cut]
  split
  · cases h : (S.pattern r a.1).peer a.1.2.2 a.2 with
    | none => simp only [h]; rfl
    | some z =>
      simp only [h, Option.map_some, Option.filter, Function.comp_apply]
      split <;> rfl
  · rfl

theorem proper_cut (h : S.Proper r) : S.cut.Proper cutR := by
  intro a b he
  rw [peer_cut] at he
  split at he
  swap
  · contradiction
  rename_i ha
  have hb : live b.1.1 = true ∧ S.peer r a = some b := by
    cases e : S.peer r a with
    | none => simp [e] at he
    | some t =>
      simp only [e, Option.filter] at he
      split at he
      · cases Option.some.inj he; exact ⟨by assumption, rfl⟩
      · contradiction
  obtain ⟨hk, hl, hd⟩ := h _ _ hb.2
  rw [peer_cut, ite_eq_left hb.1, hk, width_cut, width_cut, ite_eq_left ha, ite_eq_left hb.1,
    S.dir_cut r live a ha, S.dir_cut r live b hb.1]
  exact ⟨by simp [Option.filter, ha], hl, hd⟩

def cutPin (v : S.Vtx) (h : live v.1 = true) : S.LocalPin r v ≃ S.cut.LocalPin cutR v :=
  Equiv.sigmaCongrRight fun i => finCongr ((S.width_cut r live (v, i)).trans (ite_eq_left h)).symm

omit [Field F] in
private theorem preserved (p q : Pattern F d k e) (j : B k) (links : B k → B e → Option (B d × B k × B e))
    (h : q = {p with peer := links})
    (he : ∀ i, p.width j i = q.width j i) (x : ∀ i, Fin (q.width j i) → Bool) :
    q.value j x = p.value j (fun i u => x i (u.cast (he i))) := by
  subst q
  rfl

theorem table_cut (v : S.Vtx) (h : live v.1 = true) (x : S.cut.LocalPin cutR v → Bool) :
    S.cut.table cutR v x = S.table r v (x ∘ S.cutPin r live v h) := by
  have he := S.pattern_cut r live v
  rw [Pattern.cut, ite_eq_left h] at he
  exact preserved _ _ v.2.2 _ he (fun i => ((S.width_cut r live (v, i)).trans (ite_eq_left h)).symm)
    (fun j t => x ⟨j, t⟩)

theorem table_removed (v : S.Vtx) (h : live v.1 ≠ true) (x : S.cut.LocalPin cutR v → Bool) :
    S.cut.table cutR v x = 1 := by
  have he := S.pattern_cut r live v
  rw [Pattern.cut, ite_eq_right h] at he
  have hh (q : Pattern F S.d S.k S.e)
      (hq : q = ⟨fun _ _ => 0, fun _ _ => false, fun _ _ => none, fun _ _ => 1⟩)
      (x : ∀ i, Fin (q.width v.2.2 i) → Bool) : q.value v.2.2 x = 1 := by cases hq; rfl
  exact hh _ he _

end Scheme
end Unification.OmegaNetworks.Compression.Assembly
end

/-!
# Retaining all bit ordinals in the core of a frozen diagram
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Scheme.Presentation
open Coloring Packing
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {r : S.format.obj} {x y : Wire}
  {G : Diagram F x y} (p : S.Presentation r G) (Z : Freeze G) (live : B S.m → Bool)
  (hl : ∀ v, live (p.vertex v).1 = true ↔ ¬Z.frozen v)

local notation "R" => S.remove r live

def seats : S.cut.Seating R Z.core where
  vertex := (Function.Embedding.subtype _).trans p.vertex
  pin v := (p.pin v.val).trans (S.cutPin r live (p.vertex v.val) ((hl _).mpr v.property))
  cover q := by
    have h : 0 < S.cut.width R q.1 := Nat.zero_lt_of_lt q.2.isLt
    rw [S.width_cut] at h
    split at h
    next hn =>
      obtain ⟨v, hv⟩ := p.cover ⟨q.1, ⟨0, h⟩⟩
      change p.vertex v = q.1.1 at hv
      exact ⟨⟨v, (hl v).mp (by rw [hv]; exact hn)⟩, hv⟩
    next => omega
  sample v t := by
    exact (S.table_cut r live _ ((hl v.val).mpr v.property) t).trans (p.sample _ _)
  vacant v hv t := by
    by_cases h : live v.1 = true
    · refine (S.table_cut r live _ h t).trans (p.vacant _ ?_ _)
      rintro ⟨i, rfl⟩
      exact hv ⟨⟨i, (hl _).mp h⟩, rfl⟩
    · exact S.table_removed r live _ h t

def fullEnd : Z.core.End → G.End
  | .inl (.inl i) => .inl (.inr (Z.input i).val)
  | .inl (.inr e) => .inl (.inr e.val)
  | .inr (.inl i) => .inr (.inr (Z.output i).val)
  | .inr (.inr e) => .inr (.inr e.val)

local notation "q" => p.seats Z live hl

theorem span_full (t : Z.core.End) : ((q).ends t).1 = (p.toSeating.ends (fullEnd Z t)).1 := by
  rcases t with (i|e)|(i|e) <;> rfl

theorem ordinal_full (t : Z.core.End) : ((q).ends t).2.val = (p.toSeating.ends (fullEnd Z t)).2.val := by
  rcases t with (i|e)|(i|e) <;> rfl

include hl in
theorem live_wire (e : G.E) (b : Bool) :
    live (p.wirePin e b).1.1.1 = true ↔ ¬Z.frozen (cond b (G.target e) (G.source e)) := by
  rw [wirePin_at]
  exact hl _

def freeze : S.cut.Presentation R Z.core where
  toSeating := q
  proper := S.proper_cut r live p.proper
  internal e := by
    change Z.Internal at e
    have hs := (p.live_wire Z live hl e.val false).mpr e.property.1
    have ht := (p.live_wire Z live hl e.val true).mpr e.property.2
    refine ⟨?_, (p.internal e.val).2⟩
    change S.cut.peer R (p.wirePin e.val false).1 = some (p.wirePin e.val true).1
    rw [S.peer_cut, ite_eq_left hs, wirePin_peer]
    simp [Option.filter, ht]
  input i := by
    let e := (Z.input i).val
    have hs := (p.live_wire Z live hl e false).mpr (fun h => Z.separate e ⟨h, (Z.input i).property⟩)
    have ht : live (p.wirePin e true).1.1.1 ≠ true :=
      fun h => (p.live_wire Z live hl e true).mp h (Z.input i).property
    rw [span_full]
    change S.cut.peer R (p.wirePin e false).1 = none
    rw [S.peer_cut, ite_eq_left hs, wirePin_peer]
    simp [Option.filter, ht]
  output i := by
    let e := (Z.output i).val
    have ht := (p.live_wire Z live hl e true).mpr (fun h => Z.separate e ⟨(Z.output i).property, h⟩)
    have hs : live (p.wirePin e false).1.1.1 ≠ true :=
      fun h => (p.live_wire Z live hl e false).mp h (Z.output i).property
    rw [span_full]
    change S.cut.peer R (p.wirePin e true).1 = none
    rw [S.peer_cut, ite_eq_left ht, wirePin_peer]
    simp [Option.filter, hs]

theorem freeze_span (e : Z.Internal) (t : Bool) :
    ((p.freeze Z live hl).wirePin e t).1 = (p.wirePin e.val t).1 := by cases t <;> rfl

theorem freeze_directed (hd : p.Directed) : (p.freeze Z live hl).Directed := by
  intro t
  have ha : live ((q).ends t).1.1.1 = true := by
    have h : 0 < S.cut.width R ((q).ends t).1 := Nat.zero_lt_of_lt ((q).ends t).2.isLt
    rw [S.width_cut] at h
    split at h <;> first | assumption | omega
  change S.cut.direction R ((q).ends t).1 = _
  rw [S.dir_cut _ _ _ ha, span_full, hd]
  rcases t with (i|e)|(i|e) <;> rfl

theorem freeze_uniform {u : ℕ} (h : ∀ e : Z.Internal, S.width r (p.wirePin e.val false).1 = u) :
    (p.freeze Z live hl).Uniform u := by
  intro e
  rw [freeze_span, S.width_cut, ite_eq_left ((p.live_wire Z live hl _ false).mpr e.property.1)]
  exact h e

end Unification.OmegaNetworks.Compression.Assembly.Scheme.Presentation
end

/-!
# Starting wire-saving subrounds with ordered core packets
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Scheme.Presentation
open Coloring Packing
open scoped Classical

variable {F V : Type} [Field F] [Fintype V] {S : Scheme F} {r : S.format.obj} {x y : Wire}
    {G : Diagram F x y} (p : S.Presentation r G) (Z : Freeze G) (live : B S.m → Bool)
    (hl : ∀ v, live (p.vertex v).1 = true ↔ ¬Z.frozen v)
    {u h : ℕ} (hd : p.Directed) (hw : ∀ e : Z.Internal, S.width r (p.wirePin e.val false).1 = u)
    (H : Z.Frame V h) (hu : 0 < u) (L : Fringe Z.x Z.y Z.Fixed) (hL : L.tensor = Z.border.tensor)

local notation "q" => p.freeze Z live hl
local notation "dir" => p.freeze_directed Z live hl hd
local notation "size" => p.freeze_uniform Z live hl hw

abbrev coreHost : HostNet F L h u := H.hostOf hu L hL ((q).packets dir size)

local notation "Q" => p.coreHost Z live hl hd hw H hu L hL
local notation "R" => S.remove r live

def freezePosting (host : V ↪ B S.m) (block : Cell h ↪ B S.h) (idx : V → V → B S.d)
    (hv : ∀ v, p.vertex v = (host (H.place v).1, block (H.place v).2, 0))
    (hi : ∀ v w i j, S.peer r (p.vertex v, i) = some (p.vertex w, j) →
      (S.pattern r (p.vertex v)).peer 0 i = some (idx (H.place v).1 (H.place w).1, 0, j)) :
    S.cut.Posting R Q := by
  let P := (q).packets dir size
  let root : (Q).E → Z.Internal := (q).root
  let v (i : (Q).E) (t : Bool) := cond t (G.target (root i).val) (G.source (root i).val)
  let stub (i : (Q).E) (t : Bool) := (p.wirePin (root i).val t).1.2
  have near (i : (Q).E) (t : Bool) : Scheme.side Q i t = (H.place (v i t)).1 := by
    cases t <;> rfl
  have here (i : (Q).E) (t : Bool) :
      S.cut.spanAt Q host block stub i t = (p.vertex (v i t), stub i t) := by
    unfold spanAt
    erw [near, hv]
    cases t
    · rfl
    · rw [show (H.place (v i true)).2 = _ from (H.group (root i).val).symm]
      rfl
  have full (i : (Q).E) (t : Bool) :
      (p.wirePin (root i).val t).1 = (p.vertex (v i t), stub i t) :=
    Prod.ext (p.wirePin_at _ _) rfl
  have tag (i : (Q).E) (t : Bool) :
      S.cut.spanAt Q host block stub i t = ((q).wirePin (root i) t).1 :=
    (here i t).trans ((full i t).symm.trans (p.freeze_span _ _ _ _ t).symm)
  have kept (i : (Q).E) (t : Bool) : live (p.vertex (v i t)).1 = true := by
    apply (hl _).mpr
    cases t
    · exact (root i).property.1
    · exact (root i).property.2
  refine ⟨q, host, block, stub, idx, fun v => hv v.val, ?_, ?_, ?_, ?_⟩
  · intro i t j
    let e := P.bits.symm (i, j)
    have he : (q).locate size e = (i, j) := P.bits.apply_symm_apply (i, j)
    have hs := (q).located size e t
    rw [he] at hs
    rw [tag]
    exact hs
  · intro i t
    rw [tag]
    exact (q).wirePin_width size _ _
  · intro i t
    rw [tag]
    exact (q).wirePin_dir dir _ _
  · intro i t
    have he := p.wirePin_peer (root i).val t
    rw [full, full] at he
    have hh := hi _ _ _ _ he
    have hd' : (p.vertex (v i t)).2.2 = 0 := by rw [hv]
    have hk : (r (p.vertex (v i t)).1).1 (idx (H.place (v i t)).1 (H.place (v i (!t))).1) =
        (p.vertex (v i (!t))).1 := by
      unfold Scheme.peer at he
      simp only [hd', hh, Option.map_some, Option.some.injEq] at he
      exact congrArg (fun p => p.1.1) he
    rw [here, near, near]
    dsimp only
    rw [hd', S.pattern_cut, Pattern.cut, ite_eq_left (kept i t)]
    simp [hh, Option.filter, hk, kept]

end Unification.OmegaNetworks.Compression.Assembly.Scheme.Presentation
end

/-! # Lexicographic rank of a span at a host -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Scheme
open Coloring Finset
open scoped Classical

variable {F : Type} (S : Scheme F) {l : ℕ}

def row (hl : S.k + S.e ≤ l) (t : S.Span) : B (S.h + l) :=
  (Match.rowIndex S.h l).symm (t.1.2.1, ((Match.rowIndex S.k S.e).symm
    (t.1.2.2, t.2)).castLE (Nat.pow_le_pow_right (by decide) hl))

abbrev spanOrd := S.row le_rfl

def spanItem (v : B S.m) (j : B (S.h + (S.k + S.e))) : S.Span :=
  let p := Match.rowIndex S.h (S.k + S.e) j
  let q := Match.rowIndex S.k S.e p.2
  ((v, p.1, q.1), q.2)

def borderLen (r : S.format.obj) (t : S.Span) :=
  if S.peer r t = none then S.width r t else 0

def borderStart (r : S.format.obj) (t : S.Span) :=
  ∑ i with i < S.spanOrd t, S.borderLen r (S.spanItem t.1.1 i)

@[simp] theorem spanItem_spanOrd (t : S.Span) : S.spanItem t.1.1 (S.spanOrd t) = t := by
  simp [spanItem, spanOrd, row]

@[simp] theorem spanOrd_spanItem (v : B S.m) (j : B (S.h + (S.k + S.e))) :
    S.spanOrd (S.spanItem v j) = j := by
  simp [spanItem, spanOrd, row]

theorem ext_span {t v : S.Span} (hh : t.1.1 = v.1.1) (he : S.spanOrd t = S.spanOrd v) : t = v := by
  rw [← S.spanItem_spanOrd t, hh, he, S.spanItem_spanOrd]

theorem rowIndex_lt {h e : ℕ} (i j : B h × B e) :
    (Match.rowIndex h e).symm i < (Match.rowIndex h e).symm j ↔
      i.1 < j.1 ∨ i.1 = j.1 ∧ i.2 < j.2 := by
  have hlt (x y : B h × B e) (hxy : x.1 < y.1) :
      (Match.rowIndex h e).symm x < (Match.rowIndex h e).symm y := by
    change x.2.val + 2 ^ e * x.1.val < y.2.val + 2 ^ e * y.1.val
    have := Nat.mul_le_mul_left (2 ^ e) (show x.1.val + 1 ≤ y.1.val from hxy)
    rw [mul_add, mul_one] at this
    have := x.2.isLt
    omega
  rcases lt_trichotomy i.1 j.1 with hh|hh|hh
  · exact iff_of_true (hlt _ _ hh) (.inl hh)
  · change i.2.val + 2 ^ e * i.1.val < j.2.val + 2 ^ e * j.1.val ↔ _
    simp [hh]
  · exact iff_of_false (hlt _ _ hh).not_gt (fun h => h.elim hh.not_gt (fun e => hh.ne e.1.symm))

theorem row_less (hl : S.k + S.e ≤ l) (t u : S.Span) :
    S.row hl t < S.row hl u ↔ S.spanOrd t < S.spanOrd u := by
  simp [spanOrd, row, rowIndex_lt]

variable (r : S.format.obj)

theorem len_at (q : S.exposed r) : S.borderLen r q.val.1 = S.width r q.val.1 :=
  ite_eq_left q.property

theorem border_le (t : S.Span) : S.borderLen r t ≤ S.load r t.1.1 := by
  unfold borderLen
  split_ifs with ht
  · let f (i : Fin (S.width r t)) : S.fiber r t.1.1 := ⟨⟨⟨t, i⟩, ht⟩, rfl⟩
    have hi : Function.Injective f := fun _ _ h =>
      Fin.ext (congrArg (fun q : S.fiber r t.1.1 => q.val.val.2.val) h)
    simpa only [load, Fintype.card_fin] using Fintype.card_le_of_injective f hi
  · exact Nat.zero_le _

variable {S r} [Field F] {a b : Wire} {G : Diagram F a b}

theorem Presentation.border_pos (p : S.Presentation r G) (t : S.Span) :
    0 < S.borderLen r t ↔ ∃ i, (p.boundary i).val.1 = t := by
  constructor
  · intro h
    unfold borderLen at h
    split_ifs at h with he
    · obtain ⟨i, hi⟩ := p.boundary.surjective ⟨⟨t, ⟨0, h⟩⟩, he⟩
      exact ⟨i, congrArg (fun z : S.exposed r => z.val.1) hi⟩
    · omega
  · rintro ⟨i, rfl⟩
    rw [S.len_at]
    exact Nat.zero_lt_of_lt (p.boundary i).val.2.isLt

end Unification.OmegaNetworks.Compression.Assembly.Scheme
end

/-!
# A stage boundary with exposed bits

The data are a short record per occurrence, any auxiliary state
needed by the next step, and a dyadic bank for the actual payload.
At initialization the records are constants and each position of the
bank reads at most one exterior bit.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly
open Coloring
open scoped Classical

universe v
variable {F : Type} [Field F] {x y : Wire} {I : Type v}

structure Encoding (G : I → Diagram F x y) where
  scheme : Scheme F
  volume : ℕ
  height : ℕ
  extra : Format
  data : I → extra.obj
  rows : I → scheme.format.obj
  presents : ∀ i, scheme.Presentation (rows i) (G i)
  fits : ∀ i, scheme.Fits (rows i) volume height

namespace Encoding

variable {G : I → Diagram F x y} (E : Encoding G)

abbrev control := Format.pair E.scheme.format E.extra
abbrev payload := Fmt.payload E.scheme.m E.volume E.height
abbrev port := E.control.pair E.payload

def frame (i : I) (a : Val x) (b : Val y) : E.port.obj :=
  ((E.rows i, E.data i), E.scheme.store (E.rows i) (E.fits i) ((E.presents i).exterior a b))

def snapshot : Snapshot.{v} F x y :=
  ⟨I, fun i => (G i).eval, E.port, E.frame⟩

theorem width : E.port.width ≤ 2 ^ E.scheme.m * (2 ^ E.scheme.d * E.scheme.m + 2 ^ E.scheme.h * E.scheme.ℓ)
    + E.extra.width + (E.height + 1) * (2 * E.volume) := by
  rw [port, Format.width_pair, control, Format.width_pair, Scheme.format, Fmt.width_rows, Format.width_addr]
  exact Nat.add_le_add_left (Fmt.width_payload _ _ _) _

theorem projected (i : I) :
    Install.Depends (E.port.code ∘ (fun p => E.frame i p.1 p.2) ∘ (bits (.pair x y)).symm) 1 := by
  let S := E.scheme
  let r := E.rows i
  let h := E.fits i
  let p := E.presents i
  rintro (u|u)
  · exact ⟨∅, by simp, fun _ _ _ => rfl⟩
  by_cases he : u ∈ Set.range (S.payload r h).wire
  · obtain ⟨j, rfl⟩ := he
    let z := p.boundary.symm ((S.index r h).symm j)
    have hz (t : slots (.pair x y) → Bool) :
        E.port.code (E.frame i ((bits (.pair x y)).symm t).1 ((bits (.pair x y)).symm t).2)
          (.inr ((S.payload r h).wire j)) = t z := by
      change (S.payload r h).store _ ((S.payload r h).wire j) = _
      rw [Payload.read_store, Function.comp_apply, ← p.boundary.apply_symm_apply ((S.index r h).symm j),
        p.exterior_boundary]
      exact congrFun ((bits (.pair x y)).apply_symm_apply t) z
    exact ⟨{z}, by simp, fun a b hab => (hz a).trans ((hab z (by simp)).trans (hz b).symm)⟩
  · refine ⟨∅, by simp, fun a b _ => ?_⟩
    exact ((S.payload r h).padding _ _ he).trans ((S.payload r h).padding _ _ he).symm

theorem start {u : ℕ} {L : Set (Table F)} (hu : 3 ≤ u) (i : I) :
    Map F u L (.wire (.pair x y)) E.port (fun p => E.frame i p.1 p.2)
      (4 * (wd x + wd y + 34 * E.port.width)) := by
  apply Map.circuit hu
  have h := (E.projected i).bnet F
  rw [card_slots] at h
  exact h

theorem finishes {u m : ℕ} {L : Set (Table F)} {k : E.port.obj → F}
    (hk : Kernel F u L E.port (.wire .unit) (fun x _ => k x) m)
    (he : ∀ i t, k ((E.rows i, E.data i), E.scheme.store (E.rows i) (E.fits i) t) =
      E.scheme.eval (E.rows i) t) : Finishes F u L E.snapshot m :=
  ⟨k, hk, fun i a b => (he i _).trans ((E.presents i).eval a b)⟩

end Encoding

end Unification.OmegaNetworks.Compression.Assembly
end

/-!
# Grouped announcements

Groups sharing a neighbor list exchange their messages in one record.
Processing within each group uses its own map, so assembling the record
does not require a lookup table spanning the whole processor.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly
open Coloring
open scoped Classical

variable {F : Type} [Field F] {u v n m d a s t : ℕ} {L : Set (Table F)}
  {I : Type*} {A H O : Format}

abbrev Fmt.groups (m d a : ℕ) (A : Format) := Fmt.bank m d (.vec a A)

def announce (msg : A.obj → H.obj) (reply : A.obj × (B d → H.obj) → O.obj)
    (x : (Fmt.groups m d a A).obj) : (Fmt.groups m d a O).obj :=
  fun i => ((x i).1, fun j => reply ((x i).2 j, fun w => msg ((x ((x i).1 w)).2 j)))

def announceCost (m d a v n : ℕ) (A H : Format) (s t : ℕ) :=
  gatherCost m d v n + 60 * (Fmt.groups m d a A).width +
    20 * (Format.vec m (.vec d (.vec a H))).width + 2 ^ m * 2 ^ a * (s + t)

private theorem process (hu : 3 ≤ u) {f : A.obj → H.obj} (hf : Map F u L A H f s) :
    Map F u L (Fmt.groups m d a A) (Fmt.groups m d a H)
      (fun x i => ((x i).1, fun j => f ((x i).2 j)))
      (2 ^ m * (4 * (Format.vec d (.addr m)).width + 2 ^ a * s)) := by
  have keep := Map.circuit (L := L) hu (Circuit.id F (.vec d (.addr m)))
  exact Map.vec _ (fun _ => keep.par (Map.vec _ (fun _ : B a => hf)))

theorem computes_announce (hu : 3 ≤ u) (ht : Access F u L (m + d) v n)
    (hh : (Format.vec a H).width ≤ v)
    (X : I → (Fmt.groups m d a A).obj) (hx : ∀ i, Fmt.Reciprocal (.vec a A) (X i))
    {msg : A.obj → H.obj} {reply : A.obj × (B d → H.obj) → O.obj}
    (send : Map F u L A H msg s) (recv : Map F u L (.pair A (.vec d H)) O reply t) :
    Computes F u L (Fmt.groups m d a A) (Fmt.groups m d a O) X
      (fun i => announce (A := A) (H := H) (O := O) msg reply (X i)) (fun _ => 1)
      (announceCost m d a v n A H s t) := by
  let B₀ := Fmt.groups m d a A
  let R := Format.vec m (.vec d (.vec a H))
  let Z := Fmt.groups m d a (.pair A (.vec d H))
  let Y (j : I) : (Fmt.groups m d a H).obj :=
    fun i => ((X j i).1, fun k => msg ((X j i).2 k))
  have first := Computes.of_map (x := X) (y := Y) (process hu send) (fun _ => rfl)
  have relay := gather_neighbors (L := L) (.vec a H) hu ht hh Y hx
  have keep := Computes.of_map (x := X) (y := X) (Map.circuit (L := L) hu (Circuit.id F B₀))
    (fun _ => rfl)
  let zip (x : (Format.pair B₀ R).obj) : Z.obj :=
    fun i => ((x.1 i).1, fun j => ((x.1 i).2 j, fun w => x.2 i w j))
  have stage : Circuit F (.pair B₀ R) Z zip ((Format.pair B₀ R).width + 2 * Z.width) := by
    let pins : Z.pins → (Format.pair B₀ R).pins
      | (i, .inl q) => .inl (i, .inl q)
      | (i, .inr (j, .inl q)) => .inl (i, .inr (j, q))
      | (i, .inr (j, .inr (w, q))) => .inr (i, w, j, q)
    apply Circuit.project pins
    rintro x ⟨i, q | ⟨j, q | ⟨w, q⟩⟩⟩ <;> rfl
  have post := (Map.circuit hu stage).comp (process (m := m) (a := a) (d := d) hu recv)
  have mid := keep.pair hu (first.comp relay)
  have h := mid.comp (Computes.of_map post (y := fun i =>
    announce (A := A) (H := H) (O := O) msg reply (X i)) (fun _ => rfl))
  simp only [one_mul] at h
  refine h.mono ?_
  simp only [announceCost, B₀, R, Z, Fmt.groups, Fmt.bank, Format.width_pair, Format.width_vec]
  ring_nf
  omega

end Unification.OmegaNetworks.Compression.Assembly
end

/-!
# Emitting raw history keys

A stamp contains the block and the optional return hop to the original
host. One stub number completes the record for an old wire end. For a
matched pair the two rows are in thick, thin order.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Navigation
open Coloring Packing HostNet History.Subround Spectral.Tensor
open scoped Classical

namespace Emission

abbrev Stamp (d h : ℕ) := Option (B d) × B h
abbrev Tip (d w h : ℕ) := Stamp d h × B w

variable {d w h b : ℕ}

def station (x : Stamp d h) : AtomKey d w h := (x, .inl ())
def checker (x : Stamp d h) : AtomKey d w h := (x, .inr (.inr ()))

def party (col : Bool) (tips : Fin 2 → Bool → Tip d w h) (j : Fin 6) : AtomKey d w h :=
  let c := roleCode col j
  let x := tips c.1 c.2
  (x.1, .inr (.inl (x.2, j)))

def stub (x : Tip d w h) (side : Bool) : StubKey d w h := ((checker x.1, side), x.2)

def exterior (x : Stamp d h) (j : B w) : SpanKey d w h b := .inl ((station x, false), j)

def demand (x : Tip d w h) (side : Bool) : SpanKey d w h b := .inl (stub x side)

def supply (col : Bool) (tips : Fin 2 → Bool → Tip d w h) (kind : Match.Kind b) (side : Bool) :
    SupplyKey d w h b :=
  (side, match kind with
    | .inl (j, k) => .inl (party col tips (cond side (sixPair j).2 (sixPair j).1), j, k)
    | .inr k => .inr (stub (tips 1 side) side, k))

/-- A loop has one hidden name. Both of its ends refer to its source. -/
def pointer (col : Bool) (tips : Fin 2 → Bool → Tip d w h)
    (kind : Match.Kind b) (loop side : Bool) : Bool × SpanKey d w h b :=
  (loop, .inr (supply col tips kind (if loop then false else side)))

/-- An equality constraint reads its old full-width end and one
separate span per replacement bundle. All reads start at offset zero. -/
def check (tips : Bool → Tip d w h) (loop side : Bool) :
    Option (Fin b) → Bool × SpanKey d w h b
  | none => (true, demand (tips side) side)
  | some k => pointer false (fun _ => tips) (.inr k) loop side

end Emission

variable {T F : Type} [Fintype T] {x y : Wire} {L : Fringe x y T} {h u d w : ℕ}
  {G : HostNet F L h u} (q : Navigation G d w)
  {Δ D k : ℕ} {B' : ℝ} (g : Grouping G.N G.C Δ D k B' G.load)
  (m : Matching (g.ends G.src G.ix) (g.ends G.dst G.ix) G.ix) (col : Bool)

def stamp (v : G.V × Cell h) : Emission.Stamp d h :=
  (q.reverse (g.route m col v.1 v.2).1 v.1, cellIndex h v.2)

def tip (e : G.E) (side : Bool) : Emission.Tip d w h :=
  (q.stamp g m col (Scheme.side G e side, G.ix e), q.stub e side)

def tips (t : m.items) (j : Fin 2) := q.tip g m col (m.pairEdge (t, j))

theorem atom_station (v : G.diagram.V) :
    q.atomKey g m col (.inl v) = Emission.station (q.stamp g m col (G.units.place v)) := rfl

theorem atom_checker (v : G.V × Cell h) :
    q.atomKey g m col (.inr (.inr v)) = Emission.checker (q.stamp g m col v) := rfl

theorem atom_party (t : m.items) (j : Fin 6) :
    q.atomKey g m col (.inr (.inl ⟨t, j⟩)) = Emission.party col (q.tips g m col t) j := by
  have he : g.rep m col t j = (Scheme.side G (G.via g m col j t) (roleCode col j).2,
      G.ix (G.via g m col j t)) := by rw [G.role]; cases (roleCode col j).2 <;> rfl
  change (q.stamp g m col (g.rep m col t j), _) = _
  rw [he]
  rfl

theorem stub_eq (e : G.E) (s : Bool) :
    q.stubKey g m col e s = Emission.stub (q.tip g m col e s) s := rfl

variable [Field F] (P : Gadget F) (i : g.Choice m P)

def eventTips : g.Supply m P i → Fin 2 → Bool → Emission.Tip d w h
  | .inl ⟨t, _, _⟩ => q.tips g m col t
  | .inr (e, _) => fun _ => q.tip g m col e.val

def eventKind : g.Supply m P i → Match.Kind P.b
  | .inl ⟨t, j, k⟩ => .inl (j, k.castLE (by
      exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
        (P.cost _ (i t).2.property).le))
  | .inr (_, j) => .inr j

theorem supply_eq (e : g.Supply m P i) (s : Bool) :
    q.supplyKey g m col P i e s =
      Emission.supply col (q.eventTips g m col P i e) (eventKind g m P i e) s := by
  rcases e with ⟨t, j, a⟩ | ⟨t, a⟩
  · cases s <;> simp only [supplyKey, supplyAtom, Grouping.supplies, eventKind, eventTips,
      Emission.supply, Bool.cond_false, Bool.cond_true, atom_party]
  · rfl

theorem hidden_old (e : G.E) (s : Bool) :
    q.hiddenKey g m P i (cond s (.inr (.inl e)) (.inl e)) =
      Emission.demand (q.tip g m (g.layout m P i) e s) s := by cases s <;> rfl

theorem hidden_new (e : g.Supply m P i) (s : Bool) :
    let c := g.layout m P i
    (true, q.hiddenKey g m P i (.inr (.inr e))) =
      Emission.pointer c (q.eventTips g m c P i e) (eventKind g m P i e) true s := by
  simp only [hiddenKey, Emission.pointer, ite_true, supply_eq]

end Unification.OmegaNetworks.Compression.Assembly.Navigation

namespace Unification.OmegaNetworks.Compression.Assembly.Navigation
open Coloring Packing History.Subround
open scoped Classical

variable {T F : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {h z d : ℕ}
    (P : Gadget F) (G : HostNet F L h (P.b * z))
    {Δ D k : ℕ} {B' : ℝ} (g : Grouping G.N G.C Δ D k B' G.load)
    (m : Matching (g.ends G.src G.ix) (g.ends G.dst G.ix) G.ix) (i : g.Choice m P)
    {S : Scheme F} {r : S.format.obj} (p : S.Presentation r G.diagram)
    (q : Navigation G d S.e)

theorem visible_old (e : p.BorderSpan) :
    q.faceKey P G g m i p (.inl e) =
      Emission.exterior (q.stamp g m (g.layout m P i) (G.units.place e.val.1)) e.val.2 := rfl

theorem visible_new (e : g.Survivors m P i) (s : Bool) :
    let c := g.layout m P i
    (false, q.faceKey P G g m i p (.inr (e, s))) =
      Emission.pointer c (q.eventTips g m c P i e.val) (eventKind g m P i e.val) false s := by
  simp only [faceKey, Emission.pointer, Bool.false_eq_true, ite_false, supply_eq]

end Unification.OmegaNetworks.Compression.Assembly.Navigation
end

/-! # Reading the stub and reverse hop of an emitted contact -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Scheme.Posting
open Coloring Packing
open scoped Classical

variable {F T : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {u h : ℕ}
  {S : Scheme F} {r : S.format.obj} {G : HostNet F L h u}
  (p : S.Posting r G) (hu : 0 < u) (a : ℕ) (ha : a ≤ h) {Δ D k : ℕ} {B' : ℝ}
  (g : Grouping (inGroup a G.N) (inGroup a G.C) Δ D k B' (G.regroup a ha).load)

local notation "H" => G.regroup a ha
local notation "q" => p.navigation hu a ha

theorem record_stub (c : Color (h - a)) (e : (H).E) :
    (((p.records a ha g c ((H).src e)).2.1 (cellIndex _ ((H).ix e))).2 ((q).stub e false)).2 =
      ((q).slot ((H).src e) ((H).dst e), (q).stub e true) := by
  change G.E at e
  change (p.localStub (G.src e) ((splitCell a ha).symm
    (ancestor ha (G.ix e), (cellIndex _).symm (cellIndex _ (suffix a (G.ix e)))))
    (p.stub e false)).2 = _
  rw [Equiv.symm_apply_apply, show (ancestor ha _, suffix a _) = splitCell a ha (G.ix e) from rfl,
    Equiv.symm_apply_apply]
  exact p.local_slot e

/-- Read the opposite stub at a given grouped occurrence. -/
def receiving (v : G.V × Cell a) (b : B (h - a)) (s : B S.e) :=
  (S.decode ((r (p.host v.1)).2 (p.block ((splitCell a ha).symm
    (v.2, (cellIndex _).symm b))))).peer 0 s

omit [Fintype T] in
theorem receiving_eq (e : (H).E) :
    p.receiving a ha ((H).dst e) (cellIndex _ ((H).ix e)) ((q).stub e true) =
      some ((q).slot ((H).dst e) ((H).src e), 0, (q).stub e false) := by
  change G.E at e
  unfold receiving
  rw [Equiv.symm_apply_apply]
  change (S.decode ((r (p.host (G.dst e))).2
    (p.block ((splitCell a ha).symm (splitCell a ha (G.ix e)))))).peer 0 (p.stub e true) = _
  rw [Equiv.symm_apply_apply]
  exact p.link e true

omit [Fintype T] in
theorem reverse_eq (e : (H).E) :
    (q).reverse ((H).dst e) ((H).src e) =
      if (H).dst e = (H).src e then none else
        (p.receiving a ha ((H).dst e) (cellIndex _ ((H).ix e)) ((q).stub e true)).map Prod.fst := by
  rw [receiving_eq]
  rfl

variable (m : Matchings a ha g) (ctl : p.Controls hu a ha g m)

local notation "data" => p.records a ha g m.color

/-- Locate the receiving stub of the thick mate of a sampled thin row. -/
def mateAddress {d n e l : ℕ} (x : (Match.Input d n e e l).obj) (b : B n) : B n × B e :=
  let ctrl := (Match.rows x).control
  let i := Match.rowIndex n e (ctrl.2 (Match.sampleRow ctrl.1 b))
  (i.1, ((x.2.1 i.1).2 i.2).2.2)

include ctl in
theorem mateAddress_eq (col : Bool) (v : (H).V) (b : Cell (h - a))
    (hm : (g.route m col v b).1 ≠ v) :
    ∃ e : (H).E, (H).src e = v ∧ (H).dst e = (g.route m col v b).1 ∧
      mateAddress (data v) (cellIndex _ b) = (cellIndex _ ((H).ix e), (q).stub e true) := by
  cases col
  · exact (hm rfl).elim
  let chart := p.chart hu a ha g m ctl
  let row := Match.rows (data v)
  let i := Match.sampleRow row.control.1 (cellIndex _ b)
  have hs : row.control.1 i = true := by
    have hh := (chart.stubs.motion_spec _ _ chart.records chart.controls
      (g.loc v b) b (chart.labels v b)).1
    change row.control.1 i = _ at hh
    rw [hh]
    cases he : m.plan (g.loc v b) b with
    | none =>
      exfalso
      apply hm
      change ((m.plan (g.loc v b) b).getD (g.loc v b)).1 = v
      rw [he]
      rfl
    | some _ => rfl
  obtain ⟨j, hj⟩ := (chart.marks (v, i)).mp hs
  have hjv : (H).src j.val = v := congrArg Prod.fst hj
  have hji : chart.stubs.pos j.val = i := congrArg Prod.snd hj
  have hjb : (H).ix j.val = b := by
    apply (cellIndex _).injective
    have hb := Match.sampleRow_block row.control.1 (cellIndex _ b)
    change (Match.rowIndex _ _ i).1 = _ at hb
    rw [← hji, Match.Stubs.pos, Equiv.apply_symm_apply] at hb
    exact hb
  let e := m.mate j
  have he : (H).src e = v := (congrArg Sigma.fst (m.spec j).2.1).trans hjv
  have hd : (H).dst e = (g.route m true v b).1 := by
    rw [← hjv, ← hjb, g.route_thin m true j]
    rfl
  refine ⟨e, he, hd, ?_⟩
  have hp := chart.controls.mate j
  change chart.stubs.pos e = (Match.rows (data ((H).src j.val))).control.2 (chart.stubs.pos j.val) at hp
  rw [hjv, hji] at hp
  unfold mateAddress
  dsimp only
  rw [← hp, Match.Stubs.pos, Equiv.apply_symm_apply, ← he]
  have hr := congrArg Prod.snd (p.record_stub hu a ha g m.color e)
  exact Prod.ext rfl hr

include ctl in
theorem reverse_move (col : Bool) (v : (H).V) (b : Cell (h - a)) :
    let t := (g.route m col v b).1
    let addr := mateAddress (data v) (cellIndex _ b)
    (q).reverse t v = if t = v then none else (p.receiving a ha t addr.1 addr.2).map Prod.fst := by
  dsimp only
  by_cases hm : (g.route m col v b).1 = v
  · rw [ite_eq_left hm]
    exact ite_eq_left hm
  obtain ⟨e, hs, hd, he⟩ := p.mateAddress_eq hu a ha g m ctl col v b hm
  rw [he, ← hd, ← hs]
  exact p.reverse_eq hu a ha e

end Unification.OmegaNetworks.Compression.Assembly.Scheme.Posting
end

/-!
# Reading the raw history keys from row and movement records

A moved occurrence needs the return stub of the sampled row's mate.
The other three fields are the block, orientation and stub in an old
edge record. The computation uses no global edge identifier.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly
open Coloring Packing
open scoped Classical

namespace Navigation.Emission

variable {V : Type} {d h w ℓ : ℕ}
    (nav : V → B d → V) (data : V → (Match.Input d h w w ℓ).obj)
    (recv : V → B h → B w → Option (B d)) (col : Bool)

def stampAt (v : V) (t : B h) : Stamp d h :=
  let dst := (Match.follow nav v (Match.action col (data v) t)).1
  let addr := Scheme.Posting.mateAddress (data v) t
  (if dst = v then none else recv dst addr.1 addr.2, t)

def tipAt (v : V) (i : B (h + w)) (side : Bool) : Tip d w h :=
  let (b, j) := Match.rowIndex h w i
  let dst := (((data v).2.1 b).2 j).2
  let host := cond side (nav v dst.1) v
  (stampAt nav data recv col host b, cond side dst.2 j)

def partyTips (v : V) (i : B (h + w)) (j : Fin 2) :=
  tipAt nav data recv col v (if j = 0 then (Match.rows (data v)).control.2 i else i)

def supplyTips {b : ℕ} (e : Match.Candidate V (h + w) b) : Fin 2 → Bool → Tip d w h :=
  match e.2 with
  | .inl _ => partyTips nav data recv col e.1.1 e.1.2
  | .inr _ => fun _ => tipAt nav data recv col e.1.1 e.1.2

end Navigation.Emission

namespace Scheme.Posting
open Navigation.Emission

variable {F T : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {u h : ℕ}
  {S : Scheme F} {r : S.format.obj} {G : HostNet F L h u}
  (p : S.Posting r G) (hu : 0 < u) (a : ℕ) (ha : a ≤ h) {Δ D k : ℕ} {B' : ℝ}
  (g : Grouping (inGroup a G.N) (inGroup a G.C) Δ D k B' (G.regroup a ha).load)
  (m : Matchings a ha g) (ctl : p.Controls hu a ha g m) (col : Bool)

local notation "H" => G.regroup a ha
local notation "q" => p.navigation hu a ha
local notation "c" => p.chart hu a ha g m ctl
local notation "data" => p.records a ha g m.color

def recv (v : (H).V) (t : B (h - a)) (i : B S.e) : Option (B S.d) :=
  (p.receiving a ha v t i).map Prod.fst

include ctl in
theorem stamp_eq (v : (H).V) (t : Cell (h - a)) :
    (q).stamp g m col (v, t) =
      stampAt (p.groupNav a) data (p.recv a ha) col v (cellIndex _ t) := by
  have he := congrArg Prod.fst ((c).moved col v t)
  change (Match.follow _ v (Match.action col (data v) (cellIndex _ t))).1 = (g.route m col v t).1 at he
  let addr := mateAddress (data v) (cellIndex _ t)
  let f (w : (H).V) := if w = v then none else p.recv a ha w addr.1 addr.2
  have hr : (q).reverse (g.route m col v t).1 v = f (g.route m col v t).1 :=
    p.reverse_move hu a ha g m ctl col v t
  exact Prod.ext (hr.trans (congrArg f he.symm)) rfl

theorem tip_eq (e : (H).E) (b : Bool) :
    (q).tip g m col e b =
      tipAt (p.groupNav a) data (p.recv a ha) col ((H).src e) ((c).stubs.pos e) b := by
  have hpos : Match.rowIndex _ _ ((c).stubs.pos e) =
      (cellIndex _ ((H).ix e), (q).stub e false) := Equiv.apply_symm_apply _ _
  have hdst : p.groupNav a ((H).src e) ((q).slot ((H).src e) ((H).dst e)) = (H).dst e :=
    (c).contacts e
  unfold tipAt
  rw [hpos]
  simp only [p.record_stub hu a ha g m.color e, hdst]
  cases b <;> simp only [Navigation.tip, Scheme.side, Bool.cond_false, Bool.cond_true,
    p.stamp_eq hu a ha g m ctl] <;> rfl

theorem tips_eq (t : m.items) :
    (q).tips g m col t =
      partyTips (p.groupNav a) data (p.recv a ha) col ((H).src t.val) ((c).stubs.pos t.val) := by
  have hp : (Match.rows (data ((H).src t.val))).control.2 ((c).stubs.pos t.val) =
      (c).stubs.pos (m.mate t) := ((c).controls.mate t).symm
  have hs : (H).src (m.mate t) = (H).src t.val := congrArg Sigma.fst (m.spec t).2.1
  funext j b
  fin_cases j
  · change (q).tip g m col (m.mate t) b = tipAt _ _ _ _ _ _ _
    rw [p.tip_eq hu a ha g m ctl, hs, ← hp]
    rfl
  · exact p.tip_eq hu a ha g m ctl col t.val b

variable (P : Gadget F) (i : g.Choice m P)

theorem eventTips_eq (e : g.Supply m P i) :
    (q).eventTips g m col P i e =
      supplyTips (p.groupNav a) data (p.recv a ha) col ((c).event P i e) := by
  rcases e with ⟨t, j, s⟩ | ⟨t, s⟩
  · exact p.tips_eq hu a ha g m ctl col t
  · funext j b
    exact p.tip_eq hu a ha g m ctl col t.val b

theorem eventKind_eq (e : g.Supply m P i) :
    Navigation.eventKind (G := H) g m P i e = ((c).event P i e).2 := by
  rcases e with ⟨t, j, s⟩ | ⟨t, s⟩ <;> rfl

/-- Both endpoints use their old offset, even if the occurrence moves. -/
theorem old_offset (e : (H).E) (s : Bool) (t : Fin u) :
    let name := tipAt (p.groupNav a) data (p.recv a ha) col ((H).src e) ((c).stubs.pos e) s
    let j := p.toSeating.ends (endBit G e s t)
    j.1.2 = name.2 ∧ j.2.val = t.val := by
  dsimp only
  rw [← p.tip_eq hu a ha g m ctl]
  obtain ⟨he, ht⟩ := p.ordered e s t
  exact ⟨congrArg Prod.snd he, ht⟩

/-- Reading either address gives the anchor of the corresponding factor,
so the opposite endpoint can be located from this same event. -/
theorem event_anchor (e : g.Supply m P i) (s : Bool) :
    let j := (c).event P i e
    let path := Match.paths (p.groupNav a) data col j
    (c).site ((H).anchor g m col (Navigation.supplyAtom (G := H) g m P i e s)) =
      Match.readPath (p.groupNav a) j.1.1 (cond s path.2 path.1) := by
  have he := (c).read_event P i col e
  dsimp only
  rw [Navigation.supply_anchor (G := H) g m col P i e s]
  cases s
  · exact (congrArg Prod.fst he).symm
  · exact (congrArg Prod.snd he).symm

end Scheme.Posting
end Unification.OmegaNetworks.Compression.Assembly
end

/-!
# Comparing rooted neighborhoods by short addresses

A walk is recorded last hop first. Equality of two neighborhoods
requires the same local records along every bounded walk and the
same coincidence pattern of visited hosts. Absolute names may differ.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Window
open Coloring Match Navigation.Emission
open scoped Classical

variable {V W X : Type} {d h e ℓ : ℕ}

def visit (nav : V → B d → V) (root : V) (path : List (B d)) :=
  path.foldr (fun i v => nav v i) root

structure Env (V X : Type) (d h e ℓ : ℕ) where
  nav : V → B d → V
  data : V → (Input d h e e ℓ).obj
  recv : V → B h → B e → Option (B d)
  extra : V → X
  root : V

namespace Env
variable (α : Env V X d h e ℓ)
def node := visit α.nav α.root
abbrev stamp := stampAt α.nav α.data α.recv
abbrev tip := tipAt α.nav α.data α.recv
abbrev tips := partyTips α.nav α.data α.recv
abbrev supplies {b : ℕ} := supplyTips (b := b) α.nav α.data α.recv
end Env

variable (α : Env V X d h e ℓ) (β : Env W X d h e ℓ)

def Related (n : ℕ) (v : V) (w : W) : Prop :=
  ∃ path, path.length ≤ n ∧ α.node path = v ∧ β.node path = w

structure Agree (n : ℕ) : Prop where
  same : ∀ p q, p.length ≤ n → q.length ≤ n →
    (α.node p = α.node q ↔ β.node p = β.node q)
  data : ∀ p, p.length ≤ n → α.data (α.node p) = β.data (β.node p)
  recv : ∀ p, p.length ≤ n → α.recv (α.node p) = β.recv (β.node p)
  extra : ∀ p, p.length ≤ n → α.extra (α.node p) = β.extra (β.node p)

variable {α β} {v v' : V} {w w' : W} {n k : ℕ}

theorem Agree.symm (a : Agree α β n) : Agree β α n :=
  ⟨fun p q h h' => (a.same p q h h').symm, fun p h => (a.data p h).symm,
    fun p h => (a.recv p h).symm, fun p h => (a.extra p h).symm⟩

theorem related_root : Related α β 0 α.root β.root := ⟨[], le_rfl, rfl, rfl⟩

variable (a : Agree α β n) (r : Related α β k v w)

theorem Related.widen (h : k ≤ n) (r : Related α β k v w) : Related α β n v w := by
  obtain ⟨p, hp, hv, hw⟩ := r
  exact ⟨p, hp.trans h, hv, hw⟩

include r in
theorem Related.next (j : B d) : Related α β (k + 1) (α.nav v j) (β.nav w j) := by
  obtain ⟨p, hp, rfl, rfl⟩ := r
  exact ⟨j::p, Nat.succ_le_succ hp, rfl, rfl⟩

include a in
theorem Agree.equal (r : Related α β n v w) (s : Related α β n v' w') :
    v = v' ↔ w = w' := by
  obtain ⟨p, hp, rfl, rfl⟩ := r
  obtain ⟨q, hq, rfl, rfl⟩ := s
  exact a.same p q hp hq

include a r

theorem Agree.records (hk : k ≤ n) :
    α.data v = β.data w ∧ α.recv v = β.recv w ∧ α.extra v = β.extra w := by
  obtain ⟨p, hp, rfl, rfl⟩ := r
  exact ⟨a.data p (hp.trans hk), a.recv p (hp.trans hk), a.extra p (hp.trans hk)⟩

omit a in
theorem Related.follow (x : (Move d ℓ).obj) :
    Related α β (k + 1) (follow α.nav v x).1 (follow β.nav w x).1 := by
  unfold Match.follow
  split_ifs
  · exact r.next _
  · exact r.widen (by omega)

omit a in
theorem Related.path (x : (Match.Path d ℓ).obj) :
    Related α β (k + 2) (readPath α.nav v x).1 (readPath β.nav w x).1 := by
  unfold readPath
  split_ifs
  · exact (r.next _).follow _
  · exact (r.follow _).widen (by omega)

theorem Agree.ends (hk : k + 1 ≤ n) (c : Bool) :
    localEnds α.nav α.data c v = localEnds β.nav β.data c w := by
  have remote : (fun i => action c (α.data (α.nav v i))) =
      (fun i => action c (β.data (β.nav w i))) := by
    funext i
    rw [(a.records (r.next i) hk).1]
  unfold localEnds
  rw [remote, (a.records r (by omega)).1]

theorem Agree.parties (hk : k + 1 ≤ n) (c : Bool) :
    localParties α.nav α.data c v = localParties β.nav β.data c w := by
  funext i
  unfold localParties
  rw [a.ends r hk c, (a.records r (by omega)).1]

theorem Agree.paths (hk : k + 1 ≤ n) (c : Bool) (i : B (h + e)) {b : ℕ} (j : Kind b) :
    Match.paths α.nav α.data c ((v, i), j) = Match.paths β.nav β.data c ((w, i), j) := by
  rcases j with ⟨j, t⟩|t
  · simp only [Match.paths, a.parties r hk c]
  · exact congrFun (a.ends r hk c) i

theorem Agree.stamp (hk : k + 1 ≤ n) (c : Bool) (i : B h) :
    α.stamp c v i = β.stamp c w i := by
  have hd := (a.records r (by omega)).1
  let x := action c (β.data w) i
  have t := r.follow x
  unfold Env.stamp stampAt
  rw [hd]
  change (if (follow α.nav v x).1 = v then none else _, i) =
    (if (follow β.nav w x).1 = w then none else _, i)
  have hr := (a.records t hk).2.1
  have he := a.equal (t.widen hk) (r.widen (by omega))
  dsimp only [x] at *
  simp only [he, hr]

theorem Agree.tip (hk : k + 2 ≤ n) (c : Bool) (i : B (h + e)) (s : Bool) :
    α.tip c v i s = β.tip c w i s := by
  have hd := (a.records r (by omega)).1
  unfold Env.tip tipAt
  rw [hd]
  cases s
  · exact Prod.ext (a.stamp r (by omega) c _) rfl
  · exact Prod.ext (a.stamp (r.next _) hk c _) rfl

theorem Agree.tips (hk : k + 2 ≤ n) (c : Bool) (i : B (h + e)) :
    α.tips c v i = β.tips c w i := by
  funext j s
  unfold Env.tips partyTips
  rw [(a.records r (by omega)).1]
  exact a.tip r hk c _ s

theorem Agree.supplies (hk : k + 2 ≤ n) (c : Bool) (i : B (h + e)) {b : ℕ} (j : Kind b) :
    α.supplies c ((v, i), j) = β.supplies c ((w, i), j) := by
  cases j
  · exact a.tips r hk c _
  · exact funext fun _ => funext fun s => a.tip r hk c _ s

end Unification.OmegaNetworks.Compression.Assembly.Window
end

/-!
# Gathering histories along bounded walks

Each announcement exchanges all groups in a single payload. Paths
are indexed independently of their endpoints, including when many
paths end at the same host.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Window
open Coloring Neighborhood

variable {m d a r : ℕ} {A : Format}

abbrev Walks (r d : ℕ) (A : Format) := Format.vec ((d + 1) * r) A

def reads (r : ℕ) (X : (Fmt.groups m d a A).obj) : (Fmt.groups m d a (Walks r d A)).obj :=
  fun i => ((X i).1, fun j k => (X (walks r (fun x => (X x).1) i k)).2 j)

private def previous (k : B ((d + 1) * (r + 1))) : B ((d + 1) * r) :=
  (path_surjective d r (path d (r + 1) k).2).choose

private def advance (d r : ℕ) (A : Format) (x : (Walks r d A).obj × (B d → (Walks r d A).obj)) :
    (Walks (r + 1) d A).obj :=
  fun k => ((path d (r + 1) k).1.elim x.1 x.2) (previous k)

private theorem continuation (X : (Fmt.groups m d a A).obj) :
    announce (A := Walks r d A) (H := Walks r d A) (O := Walks (r + 1) d A)
      id (advance d r A) (reads r X) = reads (r + 1) X := by
  funext i
  refine Prod.ext (show _ = _ from rfl) ?_
  funext j k
  have hk : path d r (previous k) = (path d (r + 1) k).2 :=
    (path_surjective d r (path d (r + 1) k).2).choose_spec
  simp only [announce, advance, id_eq, reads, walks, Neighborhood.run]
  cases (path d (r + 1) k).1 <;> simp only [Option.elim_none, Option.elim_some, hk]

variable {F : Type} [Field F] {u v n : ℕ} {L : Set (Table F)}

private theorem advance_net :
    let Z := Walks r d A
    let W := Walks (r + 1) d A
    Circuit F (.pair Z (.vec d Z)) W (advance d r A)
      ((Format.pair Z (.vec d Z)).width + 2 * W.width) := by
  intro Z W
  let pin (q : W.pins) : (Format.pair Z (.vec d Z)).pins :=
    (path d (r + 1) q.1).1.elim (.inl (previous q.1, q.2)) (fun z => .inr (z, previous q.1, q.2))
  apply Circuit.project pin
  rintro x ⟨i, j⟩
  change A.code (advance d r A x i) j = _
  simp only [advance, pin]
  cases (path d (r + 1) i).1 <;> rfl

def readCost (m d v n : ℕ) := gatherCost m d v n + 1000 * (2 ^ m * (2 ^ d * (m + v) + v))

private theorem cost_bound (Z W : Format) (hz : 2 ^ a * Z.width ≤ v) (hw : 2 ^ a * W.width ≤ v) :
    announceCost m d a v n Z Z (4 * Z.width)
      (4 * ((Format.pair Z (.vec d Z)).width + 2 * W.width)) ≤ readCost m d v n := by
  have h₁ := Nat.mul_le_mul_left (2 ^ m) hz
  have h₂ := Nat.mul_le_mul_left (2 ^ m * 2 ^ d) hz
  have h₃ := Nat.mul_le_mul_left (2 ^ m) hw
  simp only [announceCost, readCost, Fmt.groups, Fmt.bank, Format.width_vec, Format.width_pair, Format.width_addr]
  ring_nf at h₁ h₂ h₃ ⊢
  omega

theorem reads_net {I : Type*} (hu : 3 ≤ u) (ht : Access F u L (m + d) v n)
    (X : I → (Fmt.groups m d a A).obj) (hx : ∀ i, Fmt.Reciprocal (.vec a A) (X i))
    (hr : 2 ^ a * (Walks r d A).width ≤ v) :
    Computes F u L (Fmt.groups m d a A) (Fmt.groups m d a (Walks r d A))
      X (fun i => reads r (X i)) (fun _ => 1) ((r + 1) * readCost m d v n) := by
  induction r with
  | zero =>
    let E := Fmt.groups m d a A
    let O := Fmt.groups m d a (Walks 0 d A)
    have c : Circuit F E O (reads 0) (E.width + 2 * O.width) := by
      let pin : O.pins → E.pins
        | (i, .inl j) => (i, .inl j)
        | (i, .inr (j, _, k)) => (i, .inr (j, k))
      apply Circuit.project pin
      rintro x ⟨i, j|⟨j, k, l⟩⟩ <;> rfl
    refine (Computes.of_map (Map.circuit hu c) (fun _ => rfl)).mono ?_
    simp only [E, O, Fmt.groups, Fmt.bank, Walks, Format.width_vec, Format.width_pair, Format.width_addr,
      mul_zero, pow_zero, one_mul, readCost, zero_add] at hr ⊢
    have hh := Nat.mul_le_mul_left (2 ^ m) hr
    ring_nf at hh ⊢
    omega
  | succ r ih =>
    let Z := Walks r d A
    let W := Walks (r + 1) d A
    have hz : 2 ^ a * Z.width ≤ v := le_trans (Nat.mul_le_mul_left _ (by
      unfold Z Walks
      simp only [Format.width_vec]
      gcongr; omega)) hr
    have h := computes_announce (L := L) hu ht (show (Format.vec a Z).width ≤ v by simpa using hz)
      (fun i => reads r (X i)) hx (Map.circuit hu (Circuit.id F Z))
      (Map.circuit hu (advance_net (r := r) (d := d) (A := A)))
    have hk := (ih hz).comp (h.mono (cost_bound Z W hz hr))
    rw [show (fun i => announce id (advance d r A) (reads r (X i))) = (fun i => reads (r + 1) (X i)) from funext (fun i => continuation (X i))] at hk
    simpa only [one_mul, Nat.succ_mul] using hk

end Unification.OmegaNetworks.Compression.Assembly.Window
end
