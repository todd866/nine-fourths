-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local network namespace and list estimates.
import Unification.OmegaNetworks.HardSweep

/-! # Exposed spans after a host reset -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset

open Packing Coloring
open scoped Classical

variable {T F : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {h u a : ℕ}
  {G : HostNet F L h u} {S : Scheme F} {r : S.format.obj} (p : S.Posting r G)
  {B' W : ℝ} {Hcap D : ℕ}
  (q : ResetResult F a G.N G.src G.dst G.ix G.load u B' W Hcap D)

abbrev Face := p.toPresentation.BorderSpan ⊕ (q.Survivors × Bool)

def visibleWidth : Face p q → ℕ := Sum.elim p.toPresentation.borderWidth (fun _ => u)

def whereAt : Face p q → Cell a × q.vertex
  | .inl j => q.owner (G.units.place j.val.1)
  | .inr (e, b) => cond b (q.supply e.val).2 (q.supply e.val).1

def faceBits : (Σ j, Fin (visibleWidth p q j)) ≃ (q.contract G.units).End :=
  let swap : (q.Survivors × Bool) × Fin u ≃ (q.Survivors × Fin u) × Bool :=
    ⟨fun j => ((j.1.1, j.2), j.1.2), fun j => ((j.1.1, j.2), j.1.2), fun _ => rfl, fun _ => rfl⟩
  let cut := ((Equiv.sigmaEquivProd _ _).trans swap).trans
    ((q.remaining G.units).prodCongr (Equiv.refl Bool))
  ((Equiv.sumSigmaDistrib _).trans (p.toPresentation.exteriorBits.sumCongr cut)).trans (Subround.endIndex _)

theorem face_location (j : Σ i, Fin (visibleWidth p q i)) :
    (q.contract G.units).station (faceBits p q j) = whereAt p q j.1 := by
  rcases j with ⟨v|⟨e, b⟩, i⟩
  · let z : p.toPresentation.BorderBit := ⟨v, i⟩
    have he (j : slots x ⊕ slots y) :
        (q.contract G.units).station (boundaryEnd _ j) = q.owner (G.units.place (portEnd G.diagram j)) := by
      cases j <;> rfl
    exact (he (p.toPresentation.exteriorBits z)).trans
      (congrArg (q.owner ∘ G.units.place) (p.toPresentation.border_station z))
  · cases b <;> rfl

abbrev Visible (v : Cell a × q.vertex) := {j : Face p q // whereAt p q j = v}

def visibleBits (v : Cell a × q.vertex) :
    (Σ j : Visible p q v, Fin (visibleWidth p q j.val)) ≃ (q.contract G.units).Port v := by
  let E := q.contract G.units
  let e := faceBits p q
  let f (j : Σ t : Visible p q v, Fin (visibleWidth p q t.val)) :
      {t : E.End // E.station t = v} :=
    ⟨e ⟨j.1.val, j.2⟩, (face_location p q _).trans j.1.property⟩
  refine (Equiv.ofBijective f ⟨?_, ?_⟩).trans (E.incident v).symm
  · rintro ⟨⟨j, hj⟩, b⟩ ⟨⟨k, hk⟩, c⟩ he
    have h := e.injective (congrArg Subtype.val he)
    cases h
    rfl
  · rintro ⟨j, hj⟩
    obtain ⟨⟨k, b⟩, rfl⟩ := e.surjective j
    exact ⟨⟨⟨k, (face_location p q _).symm.trans hj⟩, b⟩, rfl⟩

theorem visible_pin (v : Cell a × q.vertex) (j : Σ t : Visible p q v, Fin (visibleWidth p q t.val)) :
    named (q.contract G.units) v (visibleBits p q v j) = faceBits p q ⟨j.1.val, j.2⟩ := by
  let E := q.contract G.units
  change ((E.incident v) ((E.incident v).symm _)).val = _
  rw [Equiv.apply_symm_apply]
  rfl

end Unification.OmegaNetworks.Assembly.History.Reset
end

/-! # Assigning surviving and exterior spans to new host records -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset

open Packing Coloring
open scoped Classical

variable {T F : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {h u a : ℕ}
  {G : HostNet F L h u} {S : Scheme F} {r : S.format.obj} (p : S.Posting r G)
  {B' W : ℝ} {Hcap D : ℕ}
  (q : ResetResult F a G.N G.src G.dst G.ix G.load u B' W Hcap D)
  (U : Scheme F)

structure Allocation where
  host : q.vertex ↪ B U.m
  block : Cell a ↪ B U.h
  index : q.vertex → q.vertex → B U.d
  seat : ∀ v, Visible p q v ↪ B U.e

namespace Allocation
variable {p q U} (A : Allocation p q U)

def vertex : Cell a × q.vertex ↪ U.Vtx where
  toFun v := (A.host v.2, A.block v.1, 0)
  inj' _ _ he := Prod.ext (A.block.injective (Prod.mk.inj (Prod.mk.inj he).2).1)
    (A.host.injective (Prod.mk.inj he).1)

local notation "atSite" => whereAt p q

def slot (j : Face p q) := A.seat (atSite j) ⟨j, rfl⟩

theorem slot_eq (v : Cell a × q.vertex) (j : Visible p q v) :
    A.slot j.val = A.seat v j := by
  obtain ⟨j, rfl⟩ := j
  rfl

def span (j : Face p q) : U.Span := (A.vertex (atSite j), A.slot j)

theorem span_injective : Function.Injective A.span := by
  intro j k he
  have hk := A.vertex.injective (Prod.mk.inj he).1
  let t : Visible p q (atSite k) := ⟨j, hk⟩
  have h : A.seat _ t = A.seat _ ⟨k, rfl⟩ := (A.slot_eq _ t).symm.trans (Prod.mk.inj he).2
  exact congrArg Subtype.val ((A.seat _).injective h)

structure Lengths (out : U.format.obj) : Prop where
  used : ∀ j, U.width out (A.span j) = visibleWidth p q j
  idle : ∀ t ∉ Set.range A.span, U.width out t = 0

variable {out : U.format.obj} (l : A.Lengths out)

include l in
theorem length_at (v : Cell a × q.vertex) (j : Visible p q v) :
    U.width out (A.vertex v, A.seat v j) = visibleWidth p q j.val := by
  obtain ⟨j, rfl⟩ := j
  exact l.used j

def orderPins (v : Cell a × q.vertex) :
    (Σ j : Visible p q v, Fin (visibleWidth p q j.val)) ≃
      U.LocalPin out (A.vertex v) :=
  Equiv.ofBijective (fun t => ⟨A.seat v t.1, t.2.cast (A.length_at l v t.1).symm⟩) ⟨by
    rintro ⟨j, b⟩ ⟨k, c⟩ he
    have hj : j = k := (A.seat v).injective (congrArg Sigma.fst he)
    subst k
    have hi : b.val = c.val := congrArg (fun p => p.2.val) he
    rw [Fin.ext hi], by
    rintro ⟨j, b⟩
    have hs : (A.vertex v, j) ∈ Set.range A.span := by
      by_contra h
      have := l.idle _ h
      have := b.isLt
      omega
    obtain ⟨k, hk⟩ := hs
    let t : Visible p q v := ⟨k, A.vertex.injective (Prod.mk.inj hk).1⟩
    have he : A.seat v t = j := (A.slot_eq v t).symm.trans (Prod.mk.inj hk).2
    have hl : b.val < visibleWidth p q t.val := by rw [← A.length_at l, he]; exact b.isLt
    refine ⟨⟨t, ⟨b.val, hl⟩⟩, Sigma.ext he ?_⟩
    exact (Fin.heq_ext_iff (congrArg (fun j => U.width out (A.vertex v, j)) he)).mpr rfl⟩

def pin (v : Cell a × q.vertex) :
    (q.contract G.units).Port v ≃ U.LocalPin out (A.vertex v) :=
  (visibleBits p q v).symm.trans (A.orderPins l v)

theorem pin_at (v : Cell a × q.vertex) (j : Visible p q v)
    (k : Fin (visibleWidth p q j.val)) :
    A.pin l v (visibleBits p q v ⟨j, k⟩) =
      ⟨A.seat v j, k.cast (A.length_at l v j).symm⟩ := by
  rw [pin, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

end Allocation
end Unification.OmegaNetworks.Assembly.History.Reset
end

/-! # Reposting an ordered host after a reset -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset.Allocation

open Packing Coloring
open scoped Classical

variable {T F : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {h u a : ℕ}
  {G : HostNet F L h u} {S : Scheme F} {r : S.format.obj} {p : S.Posting r G}
  {B' W : ℝ} {Hcap D : ℕ}
  {q : ResetResult F a G.N G.src G.dst G.ix G.load u B' W Hcap D}
  {U : Scheme F} (A : Allocation p q U) {out : U.format.obj} (l : A.Lengths out)

abbrev unitSeat (e : q.Survivors) (t : Bool) := A.slot (.inr (e, t))

abbrev endHost (e : q.Survivors) (t : Bool) := (cond t (q.supply e.val).2 (q.supply e.val).1).2

theorem site_end (e : q.Survivors) (t : Bool) :
    (A.span (.inr (e, t))).1 =
      (A.host (endHost (q := q) e t), A.block (q.supply e.val).1.1, 0) := by
  cases t
  · rfl
  · rw [(q.support e.val).1]
    rfl

/-- Conditions on decoded local patterns. No names of remote hosts
are needed by a station's tensor table. -/
structure Agrees : Prop where
  sample : ∀ v t, U.table out (A.vertex v) t =
    Transcript.sample ((q.contract G.units).table v) (t ∘ A.pin l v)
  vacant : ∀ v ∉ Set.range A.vertex, ∀ t, U.table out v t = 1
  outside : ∀ j, U.peer out (A.span (.inl j)) = none
  idle : ∀ t ∉ Set.range A.span, U.peer out t = none
  dir : ∀ e t, U.direction out (A.span (.inr (e, t))) = t
  link : ∀ e t, let v := A.span (.inr (e, t))
    (U.pattern out v.1).peer v.1.2.2 v.2 =
      some (A.index (endHost (q := q) e t) (endHost (q := q) e (!t)),
        0, A.unitSeat e (!t))
  nav : ∀ (e : q.Survivors) t, let v := endHost (q := q) e t
    let w := endHost (q := q) e (!t)
    (out (A.host v)).1 (A.index v w) = A.host w

variable (H : A.Agrees l)

def seating : U.Seating out (q.contract G.units) where
  vertex := A.vertex
  pin := A.pin l
  cover v := by
    obtain ⟨j, he⟩ : v.1 ∈ Set.range A.span := by
      by_contra h
      have := l.idle _ h
      have := v.2.isLt
      omega
    exact ⟨_, congrArg Prod.fst he⟩
  sample := H.sample
  vacant := H.vacant

theorem end_pin (j : Face p q) (b : Fin (visibleWidth p q j)) :
    let y := faceBits p q ⟨j, b⟩
    (A.seating l H).ends y = ⟨A.span j, b.cast (l.used j).symm⟩ := by
  let v := whereAt p q j
  let r : Visible p q v := ⟨j, rfl⟩
  let o := visibleBits p q v ⟨r, b⟩
  have he := visible_pin p q v ⟨r, b⟩
  change (q.contract G.units).portEquiv ⟨v, o⟩ = faceBits p q ⟨j, b⟩ at he
  dsimp only
  rw [← he, Scheme.Seating.ends_at]
  change U.port out (A.vertex v) (A.pin l v o) = _
  rw [show A.pin l v o = _ from A.pin_at l v r b]
  rfl

include H in
theorem peer_end (e : q.Survivors) (t : Bool) :
    U.peer out (A.span (.inr (e, t))) = some (A.span (.inr (e, !t))) := by
  rw [Scheme.peer, H.link, Option.map_some, A.site_end]
  dsimp only
  rw [H.nav]
  apply congrArg some
  exact Prod.ext (A.site_end e (!t)).symm rfl

include H in
theorem proper : U.Proper out := by
  intro a b h
  by_cases he : a ∈ Set.range A.span
  swap
  · rw [H.idle _ he] at h
    cases h
  obtain ⟨j|⟨e, t⟩, rfl⟩ := he
  · rw [H.outside] at h
    cases h
  rw [A.peer_end l H, Option.some.injEq] at h
  subst b
  rw [A.peer_end l H, Bool.not_not, l.used, l.used, H.dir, H.dir]
  exact ⟨rfl, rfl, by cases t <;> decide⟩

theorem exposed_pin (j : p.toPresentation.BorderBit) :
    let G' := q.contract G.units
    (A.seating l H).ends (boundaryEnd G' (p.toPresentation.exteriorBits j)) =
      ⟨A.span (.inl j.1), j.2.cast (l.used (.inl j.1)).symm⟩ :=
  A.end_pin l H (.inl j.1) j.2

theorem unit_pin (e : q.Survivors) (b : Bool) (j : Fin u) :
    let e' := q.remaining G.units (e, j)
    (A.seating l H).ends (cond b (.inr (.inr e')) (.inl (.inr e'))) =
      ⟨A.span (.inr (e, b)), j.cast (l.used (.inr (e, b))).symm⟩ :=
  A.end_pin l H (.inr (e, b)) j

private theorem exposed_none (j : slots x ⊕ slots y) :
    U.peer out ((A.seating l H).ends (boundaryEnd _ j)).1 = none := by
  obtain ⟨t, rfl⟩ := p.toPresentation.exteriorBits.surjective j
  rw [A.exposed_pin]
  exact H.outside t.1

def presentation : U.Presentation out (q.contract G.units) where
  toSeating := A.seating l H
  proper := A.proper l H
  input t := A.exposed_none l H (.inl t)
  output t := A.exposed_none l H (.inr t)
  internal e := by
    obtain ⟨⟨a, j⟩, rfl⟩ := (q.remaining G.units).surjective e
    have hs := A.unit_pin l H a false j
    have ht := A.unit_pin l H a true j
    dsimp only [cond] at hs ht
    rw [hs, ht]
    exact ⟨A.peer_end l H a false, rfl⟩

private theorem unit_span (e : q.Survivors) (b : Bool) :
    U.spanAt (G.afterReset q) A.host A.block A.unitSeat e b = A.span (.inr (e, b)) := by
  refine Prod.ext ?_ rfl
  cases b
  · exact (A.site_end e false).symm
  · exact (A.site_end e true).symm

def posting : U.Posting out (G.afterReset q) where
  toPresentation := A.presentation l H
  host := A.host
  block := A.block
  stub := A.unitSeat
  index := A.index
  vertex_eq _ := rfl
  ordered e b j := by
    change q.Survivors at e
    let s := (A.seating l H).ends (Scheme.endBit (G.afterReset q) e b j)
    have he : s = ⟨A.span (.inr (e, b)), j.cast (l.used (.inr (e, b))).symm⟩ := A.unit_pin l H e b j
    change s.1 = _ ∧ s.2.val = j.val
    rw [he]
    exact ⟨(A.unit_span e b).symm, rfl⟩
  length e t := (congrArg (U.width out) (A.unit_span e t)).trans (l.used _)
  dir e t := (congrArg (U.direction out) (A.unit_span e t)).trans (H.dir e t)
  link e t := by
    change q.Survivors at e
    rw [unit_span]
    cases t
    · exact H.link e false
    · exact H.link e true

end Unification.OmegaNetworks.Assembly.History.Reset.Allocation
end

/-!
# Internal bundles at a reset

Each old wire contributes two hidden half-wires. Of the new supplies
only loops are hidden. All three kinds have the same unit width.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset

open Packing
open scoped Classical

variable {T F : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {h u a : ℕ}
  {G : HostNet F L h u} {B' W : ℝ} {Hcap D : ℕ}
  (q : ResetResult F a G.N G.src G.dst G.ix G.load u B' W Hcap D)

abbrev raw := (q.rule.bundle u).reindex G.units.bits
abbrev before := G.diagram.expanded (raw q) ()
abbrev cluster := (before q).partition (Sum.elim (q.assign G.units ()) id)
abbrev Segment := G.E ⊕ G.E ⊕ q.wire

def ends : Segment q → (Cell a × q.vertex) × (Cell a × q.vertex)
  | .inl e => let v := q.owner (G.src e, G.ix e); (v, v)
  | .inr (.inl e) => let v := q.owner (G.dst e, G.ix e); (v, v)
  | .inr (.inr e) => q.supply e

def segmentBits : Segment q × Fin u ≃ (before q).E :=
  (Equiv.sumProdDistrib _ _ _).trans (G.units.bits.symm.sumCongr
    ((Equiv.sumProdDistrib _ _ _).trans (G.units.bits.symm.sumCongr (.refl _))))

theorem endpoints (j : Segment q × Fin u) :
    let e := segmentBits q j
    ((cluster q).owner ((before q).source e), (cluster q).owner ((before q).target e)) =
      ends q j.1 := by
  rcases j with ⟨e|e|e, j⟩
  · let i := G.units.bits.symm (e, j)
    change (q.owner (G.units.place (G.diagram.source i)),
      q.owner (G.src (G.units.bits i).1, G.ix (G.units.bits i).1)) = _
    simp only [G.units.left, i, Equiv.apply_symm_apply, ends]
  · let i := G.units.bits.symm (e, j)
    change (q.owner (G.dst (G.units.bits i).1, G.ix (G.units.bits i).1),
      q.owner (G.units.place (G.diagram.target i))) = _
    simp only [G.units.right, i, Equiv.apply_symm_apply, ends]
  · rfl

abbrev Hidden (v : Cell a × q.vertex) := {j : Segment q // ends q j = (v, v)}

def hiddenBits (v : Cell a × q.vertex) : Hidden q v × Fin u ≃ (cluster q).hidden v := by
  let f (j : Hidden q v × Fin u) := segmentBits q (j.1.val, j.2)
  have he (j : Hidden q v × Fin u) :
      (cluster q).owner ((before q).source (f j)) = v ∧
        (cluster q).owner ((before q).target (f j)) = v :=
    Prod.mk.inj ((endpoints q _).trans j.1.property)
  refine Equiv.ofBijective (fun j => ⟨⟨f j, (he j).1.trans (he j).2.symm⟩, (he j).1⟩) ⟨?_, ?_⟩
  · intro i j h
    have hl := (segmentBits q).injective (congrArg (fun x => x.val.val) h)
    exact Prod.ext (Subtype.ext (Prod.mk.inj hl).1) (Prod.mk.inj hl).2
  · rintro ⟨⟨j, hj⟩, hv⟩
    obtain ⟨⟨k, t⟩, rfl⟩ := (segmentBits q).surjective j
    have ht : ends q k = (v, v) :=
      (endpoints q (k, t)).symm.trans (Prod.ext hv (hj.symm.trans hv))
    exact ⟨(⟨k, ht⟩, t), rfl⟩

def old : G.diagram.End → (before q).End
  | .inl t => .inl (t.map id Sum.inl)
  | .inr t => .inr (t.map id (fun e => .inr (.inl e)))

def left (e : G.diagram.E) : (before q).End := .inr (.inr (.inl e))
def right (e : G.diagram.E) : (before q).End := .inl (.inr (.inr (.inl e)))

def supplyEnd (v : Cell a × q.vertex) (j : q.wire × Fin u) : (before q).End :=
  if (q.supply j.1).1 = v then .inl (.inr (.inr (.inr j))) else .inr (.inr (.inr (.inr j)))

variable (w : Bit (cluster q) → Bool)

abbrev read := w ∘ address (cluster q)

theorem old_factor (v : G.diagram.V) :
    factor (cluster q) (.inl v) w =
      Transcript.sample (G.diagram.table v) (read q w ∘ old q ∘ named G.diagram v) := by
  rw [factor, Diagram.weight_expanded]
  unfold Diagram.Expansion.entry Diagram.weight Transcript.sample
  apply congrArg₂ (G.diagram.table v).2.2 <;> apply congrArg <;> funext t
  · change Sum.elim _ _ (G.diagram.src ⟨v, t⟩) = read q w (old q (.inl (G.diagram.src ⟨v, t⟩)))
    cases G.diagram.src ⟨v, t⟩ <;> rfl
  · change Sum.elim _ _ (G.diagram.dst ⟨v, t⟩) = read q w (old q (.inr (G.diagram.dst ⟨v, t⟩)))
    cases G.diagram.dst ⟨v, t⟩ <;> rfl

theorem new_factor (v : Cell a × q.vertex) :
    factor (cluster q) (.inr v) w =
      ∏ j : Fin u, q.rule.entry () v
        (fun e => read q w (left q (G.units.bits.symm (e, j))))
        (fun e => read q w (right q (G.units.bits.symm (e, j))))
        (fun e => read q w (supplyEnd q v (e, j))) := by
  change _ = (raw q).entry () v (read q w ∘ left q) (read q w ∘ right q)
    (read q w ∘ supplyEnd q v)
  rw [factor, Diagram.weight_expanded]
  unfold Diagram.Expansion.entry
  apply congrArg ((raw q).entry () v (read q w ∘ left q) (read q w ∘ right q))
  funext j
  unfold supplyEnd
  simp only [Function.comp_apply]
  split_ifs <;> rfl

end Unification.OmegaNetworks.Assembly.History.Reset
end

/-! # Addresses of the visible and hidden spans after a reset -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset

open Packing
open scoped Classical

variable {T F : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {h u a : ℕ}
  {G : HostNet F L h u} {S : Scheme F} {r : S.format.obj} (p : S.Posting r G)
  {B' W : ℝ} {Hcap D : ℕ}
  (q : ResetResult F a G.N G.src G.dst G.ix G.load u B' W Hcap D)
  (v : Cell a × q.vertex)

abbrev Port := Visible p q v ⊕ Hidden q v

def width : Port p q v → ℕ := Sum.elim (fun j => visibleWidth p q j.val) (fun _ => u)

def bit : (j : Port p q v) → Fin (width p q v j) → Bit (cluster q)
  | .inl j, b => .inl (faceBits p q ⟨j.val, b⟩)
  | .inr j, b => .inr ⟨v, hiddenBits q v (j, b)⟩

def exterior (x : p.toPresentation.BorderSpan) (he : q.owner (G.units.place x.val.1) = v) :
    Port p q v := .inl ⟨.inl x, he⟩

theorem width_exterior (x : p.toPresentation.BorderSpan) (he) :
    width p q v (exterior p q v x he) = p.toPresentation.borderWidth x := rfl

abbrev demandSite (e : G.E) (t : Bool) := q.owner (Scheme.side G e t, G.ix e)

def demand (e : G.E) (t : Bool) (he : demandSite q e t = v) : Port p q v :=
  .inr ⟨cond t (.inr (.inl e)) (.inl e), by cases t <;> exact Prod.ext he he⟩

theorem width_demand (e : G.E) (t : Bool) (he) :
    width p q v (demand p q v e t he) = u := rfl

abbrev supplySite (e : q.wire) (t : Bool) := cond t (q.supply e).2 (q.supply e).1

def supply (e : q.wire) (t : Bool) (he : supplySite q e t = v) : Port p q v :=
  if h : (q.supply e).1 = (q.supply e).2 then
    .inr ⟨.inr (.inr e), by
      cases t
      · exact Prod.ext he (h.symm.trans he)
      · exact Prod.ext (h.trans he) he⟩
  else .inl ⟨.inr (⟨e, h⟩, t), he⟩

theorem width_supply (e : q.wire) (t : Bool) (he) :
    width p q v (supply p q v e t he) = u := by
  unfold supply
  split <;> rfl

theorem address_exterior (x : p.toPresentation.BorderSpan) (he)
    (j : Fin (p.toPresentation.borderWidth x)) :
    address (cluster q) (old q (boundaryEnd G.diagram (p.toPresentation.exteriorBits ⟨x, j⟩))) =
      bit p q v (exterior p q v x he) j := by
  change _ = (Sum.inl (boundaryEnd (q.contract G.units) (p.toPresentation.exteriorBits ⟨x, j⟩)) : Bit (cluster q))
  cases p.toPresentation.exteriorBits ⟨x, j⟩ <;> rfl

private theorem address_internal (e : Hidden q v) (j : Fin u) (t : Bool) :
    let b := segmentBits q (e.val, j)
    address (cluster q) (cond t (.inr (.inr b)) (.inl (.inr b))) =
      .inr ⟨v, hiddenBits q v (e, j)⟩ := by
  have h : (cluster q).edges.symm (segmentBits q (e.val, j)) = .inr ⟨v, hiddenBits q v (e, j)⟩ :=
    (cluster q).edges.symm_apply_eq.mpr rfl
  cases t <;> simp only [cond, address, h, Sum.map_inr, id_eq]

theorem address_demand_old (e : G.E) (t : Bool) (he) (j : Fin u) :
    address (cluster q) (old q (Scheme.endBit G e t j)) = bit p q v (demand p q v e t he) j := by
  cases t
  · exact address_internal q v ⟨.inl e, Prod.ext he he⟩ j false
  · exact address_internal q v ⟨.inr (.inl e), Prod.ext he he⟩ j true

theorem address_demand_new (e : G.E) (t : Bool) (he) (j : Fin u) :
    let b := G.units.bits.symm (e, j)
    address (cluster q) (cond t (right q b) (left q b)) = bit p q v (demand p q v e t he) j := by
  cases t
  · exact address_internal q v ⟨.inl e, Prod.ext he he⟩ j true
  · exact address_internal q v ⟨.inr (.inl e), Prod.ext he he⟩ j false

theorem bit_congr {x y : Port p q v} (h : x = y)
    {i : Fin (width p q v x)} {j : Fin (width p q v y)} (e : i.val = j.val) :
    bit p q v x i = bit p q v y j := by
  subst y
  rw [Fin.ext e]

theorem address_supply (e : q.wire) (t : Bool) (he : supplySite q e t = v) (j : Fin u) :
    address (cluster q) (supplyEnd q v (e, j)) =
      bit p q v (supply p q v e t he) (j.cast (width_supply p q v e t he).symm) := by
  by_cases h : (q.supply e).1 = (q.supply e).2
  · have hh : q.supply e = (v, v) := by
      cases t
      · exact Prod.ext he (h.symm.trans he)
      · exact Prod.ext (h.trans he) he
    let s : Hidden q v := ⟨.inr (.inr e), hh⟩
    have eq : supply p q v e t he = .inr s := dite_eq_left h
    refine Eq.trans ?_ (bit_congr p q v eq.symm (i := j) rfl)
    unfold supplyEnd
    rw [ite_eq_left (congrArg Prod.fst hh)]
    exact address_internal q v s j false
  · let f : q.Survivors := ⟨e, h⟩
    let s : Visible p q v := ⟨.inr (f, t), he⟩
    have eq : supply p q v e t he = .inl s := dite_eq_right h
    refine Eq.trans ?_ (bit_congr p q v eq.symm (i := j) rfl)
    have hx : (cluster q).edges.symm (.inr (.inr (e, j))) = .inl (q.remaining G.units (f, j)) :=
      (cluster q).edges.symm_apply_eq.mpr rfl
    subst v
    cases t <;> simp only [cond, supplySite, supplyEnd, h, ↓reduceIte, address, hx] <;> rfl

end Unification.OmegaNetworks.Assembly.History.Reset
end

/-! # Addressing the old tensors in a reset cluster -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset

open Coloring Packing Scheme
open scoped Classical

variable {T F : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {h u a : ℕ}
  {G : HostNet F L h u} {S : Scheme F} {r : S.format.obj} (p : S.Posting r G)
  {B' W : ℝ} {Hcap D : ℕ}
  (q : ResetResult F a G.N G.src G.dst G.ix G.load u B' W Hcap D)
  (v : Cell a × q.vertex)

abbrev Live := {w : G.diagram.V // 0 < G.diagram.arity w ∧ q.owner (G.units.place w) = v}

/-- Each nonempty argument of a previous tensor reads one full span. -/
structure AtomMap (m : Atom F) (w : (before q).V) where
  slot (j : m.Span) (h : 0 < m.width j) : Port p q v
  size (j) (h) : width p q v (slot j h) = m.width j
  value (b : Bit (cluster q) → Bool) :
    m.weight (fun j t => b (bit p q v (slot j t.pos) (t.cast (size _ _).symm))) =
      factor (cluster q) w b

variable (w : G.diagram.V) (hw : q.owner (G.units.place w) = v)

omit [Fintype T] in
private theorem span_end (j : S.Span) (hj : 0 < S.width r j) (hp : S.peer r j ≠ none) :
    ∃ e t, p.span e t = j := by
  obtain ⟨q, hq⟩ := p.toSeating.ends.surjective ⟨j, ⟨0, hj⟩⟩
  have he : (p.toSeating.ends q).1 = j := congrArg Sigma.fst hq
  rcases q with (t|e)|(t|e)
  · exact (hp (he ▸ p.input t)).elim
  · obtain ⟨⟨e, n⟩, rfl⟩ := G.units.bits.symm.surjective e
    exact ⟨e, false, (p.ordered e false n).1.symm.trans he⟩
  · exact (hp (he ▸ p.output t)).elim
  · obtain ⟨⟨e, n⟩, rfl⟩ := G.units.bits.symm.surjective e
    exact ⟨e, true, (p.ordered e true n).1.symm.trans he⟩

include hw in
private theorem station_location {j : B S.e} {e : G.E} {t : Bool} (he : p.span e t = (p.vertex w, j)) :
    demandSite q e t = v := by
  rw [p.vertex_eq] at he
  have h₁ := p.host.injective (congrArg (fun i : S.Span => i.1.1) he)
  have h₂ := p.block.injective (congrArg (fun i : S.Span => i.1.2.1) he)
  have h : G.units.place w = (side G e t, G.ix e) := Prod.ext h₁.symm h₂.symm
  rw [h] at hw
  exact hw

variable (j : B S.e) (hj : 0 < S.width r (p.vertex w, j))

inductive Origin : Port p q v → Prop
  | outside (f : p.toPresentation.BorderSpan) (hq : f.val = (w, j)) (he) :
    Origin (exterior p q v f he)
  | inside (e : G.E) (t : Bool) (he : p.span e t = (p.vertex w, j)) (hs) :
    Origin (demand p q v e t hs)

include hw hj in
private theorem exists_origin : ∃ f, Origin p q v w j f := by
  by_cases h : S.peer r (p.vertex w, j) = none
  · exact ⟨_, .outside ⟨(w, j), hj, h⟩ rfl hw⟩
  · obtain ⟨e, t, he⟩ := span_end p _ hj h
    exact ⟨_, .inside e t he (station_location p q v w hw he)⟩

def stationPort : Port p q v := (exists_origin p q v w hw j hj).choose

theorem station_origin : Origin p q v w j (stationPort p q v w hw j hj) :=
  (exists_origin p q v w hw j hj).choose_spec

theorem origin_width {s : Port p q v} (hs : Origin p q v w j s) :
    width p q v s = S.width r (p.vertex w, j) := by
  cases hs with
  | outside f hq he =>
    erw [width_exterior p q v f he, Presentation.borderWidth, hq]
  | inside e t he hs =>
    erw [width_demand p q v e t hs, ← he]
    exact (p.length e t).symm

theorem origin_address {s : Port p q v} (hs : Origin p q v w j s)
    (b : Fin (S.width r (p.vertex w, j))) :
    address (cluster q) (old q
      (p.toSeating.ends.symm ⟨(p.vertex w, j), b⟩)) =
      bit p q v s
        (b.cast (origin_width p q v w j hs).symm) := by
  cases hs with
  | outside f hq he =>
    rcases f with ⟨⟨u, l⟩, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq
    let f : p.toPresentation.BorderSpan := ⟨(u, l), h⟩
    have eq := p.toPresentation.border_pin (⟨f, b⟩ : p.toPresentation.BorderBit)
    have hh : p.toSeating.ends.symm ⟨(p.vertex u, l), b⟩ =
        boundaryEnd _ (p.toPresentation.exteriorBits ⟨f, b⟩) := p.toSeating.ends.symm_apply_eq.mpr eq.symm
    rw [hh]
    exact address_exterior p q v f he b
  | inside e t he hm =>
    let c := b.cast ((congrArg (S.width r) he.symm).trans (p.length e t))
    have hh : p.toSeating.ends (endBit G e t c) = ⟨(p.vertex w, j), b⟩ := by
      have he' := (p.ordered e t c).1.trans he
      exact Sigma.ext he' ((Fin.heq_ext_iff (congrArg (S.width r) he')).mpr (p.ordered e t c).2)
    rw [p.toSeating.ends.symm_apply_eq.mpr hh.symm]
    exact address_demand_old p q v e t hm c

abbrev oldLabel := ((r (p.vertex w).1).2 (p.vertex w).2.1, (p.vertex w).2.2)

def oldMap : AtomMap p q v (History.original S (oldLabel p w)) (.inl w) where
  slot j h := stationPort p q v w hw j h
  size j h := origin_width p q v w j (station_origin p q v w hw j h)
  value b := by
    erw [old_factor q b w]
    change S.table r (p.vertex w) (fun u => b (bit p q v
      (stationPort p q v w hw u.1 u.2.pos) (u.2.cast
        (origin_width p q v w u.1 (station_origin p q v w hw u.1 u.2.pos)).symm))) = _
    rw [p.sample]
    apply congrArg
    funext k
    let u := p.pin w k
    have ht := origin_address p q v w u.1 (station_origin p q v w hw u.1 u.2.pos) u.2
    have he : p.toSeating.ends.symm ⟨(p.vertex w, u.1), u.2⟩ = named G.diagram w k :=
      p.toSeating.ends.symm_apply_eq.mpr (p.toSeating.ends_at w k).symm
    rw [he] at ht
    exact congrArg b ht.symm

end Unification.OmegaNetworks.Assembly.History.Reset
end

/-! # The contracted station as a local sum of products -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset

open Packing Coloring
open scoped Classical

variable {T F : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {h u a : ℕ}
  {G : HostNet F L h u} {S : Scheme F} {r : S.format.obj} (p : S.Posting r G)
  {B' W : ℝ} {Hcap D : ℕ}
  (q : ResetResult F a G.N G.src G.dst G.ix G.load u B' W Hcap D)
  (v : Cell a × q.vertex)

abbrev Exposed := Σ j : Visible p q v, Fin (visibleWidth p q j.val)
abbrev Inner := Hidden q v × Fin u
abbrev Tape := (j : Port p q v) → Fin (width p q v j) → Bool

def localEval {e : ℕ} (seat : Visible p q v ↪ B e) (x : B e → ℕ → Bool) : F :=
  Transcript.sample ((q.contract G.units).table v)
    (fun j => let y := (visibleBits p q v).symm j; x (seat y.1) y.2.val)

def tape {e : ℕ} (seat : Visible p q v ↪ B e) (x : B e → ℕ → Bool)
    (z : Inner q v → Bool) : Tape p q v
  | .inl j, b => x (seat j) b.val
  | .inr j, b => z (j, b)

def previous (f : Tape p q v) (i : Live q v) : F :=
  let m := oldMap p q v i.val i.property.2
  (History.original S (oldLabel p i.val)).weight
    (fun j t => f (m.slot j t.pos) (t.cast (m.size _ _).symm))

def inBits (f : Tape p q v) (t : Bool) (j : Fin u) (i : G.E) : Bool :=
  if h : demandSite q i t = v then f (demand p q v i t h) j else false

def outBits (f : Tape p q v) (j : Fin u) (i : q.wire) : Bool :=
  if h : supplySite q i false = v then
    f (supply p q v i false h) (j.cast (width_supply p q v i false h).symm)
  else if h : supplySite q i true = v then
    f (supply p q v i true h) (j.cast (width_supply p q v i true h).symm)
  else false

def created (f : Tape p q v) : F :=
  ∏ j : Fin u, q.rule.entry () v (inBits p q v f false j) (inBits p q v f true j) (outBits p q v f j)

end Unification.OmegaNetworks.Assembly.History.Reset
end

/-! # The contracted station as a local sum of products -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset

open Packing Coloring
open scoped Classical

variable {T F : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {h u a : ℕ}
  {G : HostNet F L h u} {S : Scheme F} {r : S.format.obj} (p : S.Posting r G)
  {B' W : ℝ} {Hcap D : ℕ}
  (q : ResetResult F a G.N G.src G.dst G.ix G.load u B' W Hcap D)
  (v : Cell a × q.vertex)

private theorem created_eq (w : Bit (cluster q) → Bool) :
    created p q v (fun i t => w (bit p q v i t)) = factor (cluster q) (.inr v) w := by
  rw [new_factor]
  apply Finset.prod_congr rfl
  intro j _
  apply q.rule.local'
  · intro i hi
    change demandSite q i false = v at hi
    rw [inBits, dite_eq_left hi]
    exact congrArg w (address_demand_new p q v i false hi j).symm
  · intro i hi
    change demandSite q i true = v at hi
    rw [inBits, dite_eq_left hi]
    exact congrArg w (address_demand_new p q v i true hi j).symm
  · intro i hi
    by_cases hs : supplySite q i false = v
    · rw [outBits, dite_eq_left hs]
      exact congrArg w (address_supply p q v i false hs j).symm
    have ht : supplySite q i true = v := hi.resolve_left hs
    rw [outBits, dite_eq_right hs, dite_eq_left ht]
    exact congrArg w (address_supply p q v i true ht j).symm

private def coord : (i : Port p q v) → Fin (width p q v i) → Exposed p q v ⊕ Inner q v
  | .inl j, b => .inl ⟨j, b⟩
  | .inr j, b => .inr (j, b)

private def history : History F (Exposed p q v) where
  A := Live q v ⊕ Unit
  E := Inner q v
  I _ := Exposed p q v ⊕ Inner q v
  value i b :=
    let f := fun j t => b (coord p q v j t)
    Sum.elim (previous p q v f) (fun _ => created p q v f) i
  read _ := id

private def atom : Live q v ⊕ Unit ↪ {t // (cluster q).owner t = v} where
  toFun := Sum.elim (fun i => ⟨.inl i.val, i.property.2⟩) (fun _ => ⟨.inr v, rfl⟩)
  inj' := by
    rintro (i|⟨⟩) (j|⟨⟩) e
    · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj (congrArg Subtype.val e)))
    · cases congrArg Subtype.val e
    · cases congrArg Subtype.val e
    · rfl

variable (hn : ∀ w, G.diagram.arity w = 0 → ∀ z, Transcript.sample (G.diagram.table w) z = 1)

set_option maxHeartbeats 1800000
local instance : Fintype ((before q).Between (Sum.elim (q.assign G.units ()) id)) :=
  (q.contract G.units).fe

private def exposed : (cluster q).collapse.Port v ≃ Exposed p q v := (visibleBits p q v).symm

private def traces : Traces (cluster q) (history p q v) v (exposed p q v) where
  atom := atom q v
  hidden := hiddenBits q v
  entry i w := by
    have he : (fun j t => w (embed (cluster q) (history p q v) v
        (exposed p q v) (hiddenBits q v) (coord p q v j t))) =
        (fun j t => w (bit p q v j t)) := by
      funext j t
      cases j with
      | inl j => exact congrArg (w ∘ Sum.inl) (visible_pin p q v ⟨j, t⟩)
      | inr j => rfl
    change Sum.elim (previous p q v _) (fun _ => created p q v _) i = _
    erw [he]
    cases i with
    | inl i => exact (oldMap p q v i.val i.property.2).value w
    | inr i => exact created_eq p q v w
  idle := by
    rintro ⟨i|j, h⟩ hi w
    · have hz : G.diagram.arity i = 0 := Nat.eq_zero_of_not_pos
        (fun hp => hi ⟨.inl ⟨i, hp, h⟩, rfl⟩)
      exact (old_factor q w i).trans (hn i hz _)
    · change j = v at h
      subst j
      exact (hi ⟨.inr (), rfl⟩).elim

include hn in
theorem eval_formula {e : ℕ} (seat : Visible p q v ↪ B e) (x : B e → ℕ → Bool) :
    localEval p q v seat x = ∑ z : Inner q v → Bool,
      (∏ i : Live q v, previous p q v (tape p q v seat x z) i) * created p q v (tape p q v seat x z) := by
  let a (j : Exposed p q v) := x (seat j.1) j.2.val
  refine ((traces p q v hn).correct a).symm.trans ?_
  unfold History.eval
  dsimp only [history]
  refine Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) ?_
  intro z _
  have he : (fun j t => Sum.elim a z (coord p q v j t)) = tape p q v seat x z := by
    funext j t
    cases j <;> rfl
  change (∏ i : Live q v ⊕ Unit, Sum.elim (previous p q v _) (fun _ => created p q v _) i) = _
  erw [he, Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Fintype.prod_unique]

end Unification.OmegaNetworks.Assembly.History.Reset
end

/-! # Scalar withdrawal and composition of restoration budgets -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Restore.Measure
open Coloring BatchDescent.Phase

variable (i : Measure) (a b : Wire)

def budget (j : ℕ) := 2 ^ i.m * i.long ^ j + 2 ^ (i.m + i.h) * i.short ^ j + (wd a + wd b) * i.outer ^ j

theorem add (k l : ℕ) : i.budget a b k + i.budget a b l ≤ i.budget a b (max k l + 1) := by
  unfold budget
  rw [add_add_add_comm, add_add_add_comm (2 ^ i.m * i.long ^ k), ← mul_add, ← mul_add, ← mul_add]
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (Poly.pow_sum i.long_two ..))
    (Nat.mul_le_mul_left _ (Poly.pow_sum i.short_two ..))) (Nat.mul_le_mul_left _ (Poly.pow_sum i.two ..))

def sweep :=
  let k := (script i.A.scheme).width
  2 ^ (i.m + i.l) * (4 * (8 * (i.m + i.l)) + 2 ^ i.h * (1 + k + k)) +
    4 * 2 ^ (i.m + i.l) * (2 + 8 * 2 + 2 ^ i.h * k) + 4 * ((i.h + i.snd + 1) * (2 * (2 ^ (i.m + i.l) + wd a + wd b)))

theorem sweep_estimate (u : ℕ) (Q : Rounds.Layer i.F a b)
    (hq : Q.template = result i.A i.N i.r i.s u)
    (hv : Q.volume = 2 ^ (i.m + i.l) + wd a + wd b) (ht : Q.height = i.h + i.snd) :
    Q.encoding.sweepCost ≤ i.sweep a b := by
  have hw := Fmt.width_payload Q.template.scheme.m Q.volume Q.height
  have hd (D : Template i.F) : D.header.width = 2 + 2 ^ D.scheme.d * 2 + 2 ^ D.scheme.h * D.count := by
    simp only [Template.header, Group.Flags, Format.width_vec, Format.width_pair, Format.width_addr]
    rw [Format.width_bit]; ring
  have own : Q.encoding.sweepCost =
      2 ^ Q.template.scheme.m * (4 * (2 ^ Q.template.scheme.d * Q.template.scheme.m)+
        2 ^ Q.template.scheme.h * (1 + Q.template.scheme.ℓ + Q.template.scheme.ℓ)) +
      4 * 2 ^ Q.template.scheme.m * (2 + 2 ^ Q.template.scheme.d * 2 + 2 ^ Q.template.scheme.h * Q.template.count)+
      4 * (Fmt.payload Q.template.scheme.m Q.volume Q.height).width := by
    unfold Encoding.sweepCost updateCost
    rw [Format.width_addr]
    have hc : Q.encoding.extra.width = 2 ^ Q.template.scheme.m * Q.template.header.width :=
      Format.width_vec _ _
    rw [hc, hd, mul_assoc 4]
  rw [own]
  refine (Nat.add_le_add_left (Nat.mul_le_mul_left 4 hw) _).trans_eq ?_
  rw [hq, hv, ht]
  rfl

theorem sweep_bound : ∃ K : ℕ, ∀ (i : Measure) a b, i.sweep a b ≤ i.budget a b K := by
  have cap : Fast (fun i => i.h + i.snd + 1) := small_num fun i => by unfold outer; omega
  have ha := (constant 8).mul cap
  have hb := (constant 32).slow.mul (hosts.add hardware.slow)
  have hc := ((hb.add (constant 72).slow).add (Fast.slow ha)).mul copies.slow
  have hd := ((constant 1).add ((constant 6).mul script_size)).mul copies
  have ho : Poly outer (fun i => 8 * (i.h + i.snd + 1)) :=
    (Poly.const two 8).mul (Poly.of_le two fun i => by unfold outer; omega)
  obtain ⟨l, hl⟩ := hc.bound
  obtain ⟨s, hs⟩ := hd.bound
  obtain ⟨o, hz⟩ := ho.bound
  refine ⟨l + s + o, fun i a b => ?_⟩
  have u := i.long_two
  have v := i.short_two
  have w := i.two
  have hx := (hl i).trans (Nat.pow_le_pow_right (by omega) (show l ≤ l + s + o by omega))
  have hy := (hs i).trans (Nat.pow_le_pow_right (by omega) (show s ≤ l + s + o by omega))
  have hw := (hz i).trans (Nat.pow_le_pow_right (by omega) (show o ≤ l + s + o by omega))
  refine le_trans ?_ (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ hx) (Nat.mul_le_mul_left _ hy))
    (Nat.mul_le_mul_left _ hw))
  apply le_of_eq
  simp only [sweep, pow_add]
  ring

end Unification.OmegaNetworks.Assembly.Restore.Measure
end

section
/-! # The local product at a rotor and its gathering trees -/

namespace Unification.OmegaNetworks.Packing.Rotor
open Spectral.Packet

variable {F A : Type} [Field F] [Fintype A] {Y w n : ℕ}
  (R : Rotor F Y w) (p q : A → Fin Y) (σ : Fin n → Equiv.Perm (Fin Y))
  (lane : A → Fin n × Fin w) (inj : Function.Injective (fun a => (p a, lane a)))
  (route : ∀ a, σ (lane a).1 (p a) = q a)

theorem treeRule_entry (b : Bool) (v : R.Hardware) (x y : A → Bool) (u : PathEdge w A → Bool) :
    (R.treeRule p lane b).entry () v x y u =
      (Rule.path F (fun k a => R.walk b (p a) (lane a).2 k) (Nat.clog 2 w + 1)).entry () v x y u :=
  rfl

/-- At a hardware port the path variable on the first edge gives
the unique allowed value of the intermediate bit. -/
theorem deployRule_entry (v : R.Hardware) (x y : A → Bool) (u : R.Supply A n → Bool) :
    let s := fun e => u (.inl (0, e))
    let t := fun e => u (.inr (.inr (0, e)))
    (R.deployRule p q σ lane inj route).entry () v x y u =
      (R.treeRule p lane false).entry () v s x (u ∘ Sum.inl) *
        ((R.layerRule p q σ lane inj route).entry () v s t (u ∘ Sum.inr ∘ Sum.inl) *
          (R.treeRule q lane true).entry () v t y (u ∘ Sum.inr ∘ Sum.inr)) := by
  intro s t
  let f := R.treeRule p lane false
  let g := R.layerRule p q σ lane inj route
  let h := R.treeRule q lane true
  have hs := Rule.series_eval f.reverse (g.series h) v x y u s (by
    intro a ha _ e he
    exact Rule.path_head (K := F) (fun j e => R.walk false (p e) (lane e).2 j) v a x _ ha e he)
  have ht := Rule.series_eval g h v s y (u ∘ Sum.inr) t (by
    intro a _ ha e he
    exact Rule.path_head (K := F) (fun j e => R.walk true (q e) (lane e).2 j) v a y _ ha e he)
  rw [ht] at hs
  exact hs

end Unification.OmegaNetworks.Packing.Rotor
end

/-! # Reindexing a layer of a programmed rotor -/

noncomputable section
namespace Unification.OmegaNetworks.Spectral.Packet.Rule
open scoped Classical
variable {F S A B E : Type} [Field F] [Fintype S] [Fintype A] [Fintype B]

def fill (i : A → E) (x : A → Bool) (a : E) :=
  if ha : ∃ b, i b = a then x ha.choose else false

theorem fill_eval (i : A → E) (x : A → Bool) (hi : Function.Injective i) (a : A) :
    fill i x (i a) = x a := by
  have ht := show ∃ b, i b = i a from ⟨a, rfl⟩
  simp only [fill, dite_eq_left ht, hi ht.choose_spec]

theorem fill_map (i : A → E) (j : B → E) (hi : Function.Injective i)
    (e : A ≃ B) (he : ∀ a, i a = j (e a)) (x : A → Bool) (y : B → Bool)
    (hx : ∀ a, x a = y (e a)) : fill i x = fill j y := by
  have hj : Function.Injective j := by
    intro b c hh
    obtain ⟨a, rfl⟩ := e.surjective b
    obtain ⟨d, rfl⟩ := e.surjective c
    rw [← he, ← he, hi.eq_iff] at hh
    rw [hh]
  funext v
  by_cases ht : ∃ a, i a = v
  · obtain ⟨a, rfl⟩ := ht
    rw [fill_eval i x hi, he, fill_eval j y hj, hx]
  have ht' : ¬∃ b, j b = v := by
    rintro ⟨b, h⟩
    exact ht ⟨e.symm b, by rw [he, e.apply_symm_apply, h]⟩
  simp only [fill, ht, ht', dite_false]

theorem path_map (n : ℕ) (P : ℕ → A → S) (Q : ℕ → B → S) (e : A ≃ B)
    (hp : ∀ k a, P k a = Q k (e a)) (v : S) (x y : A → Bool) (z : Fin n × A → Bool)
    (x' y' : B → Bool) (z' : Fin n × B → Bool)
    (hx : ∀ a, x a = x' (e a)) (hy : ∀ a, y a = y' (e a)) (hz : ∀ i a, z (i, a) = z' (i, e a)) :
    (Rule.path F P n).entry () v x y z = (Rule.path F Q n).entry () v x' y' z' := by
  have left (i : Fin (n + 1)) a :
      Fin.cons (α := fun _ => A → Bool) x (Function.curry z) i a =
        Fin.cons (α := fun _ => B → Bool) x' (Function.curry z') i (e a) := by
    induction i using Fin.cases <;> simp [hx, hz]
  have right (i : Fin (n + 1)) a :
      Fin.snoc (α := fun _ => A → Bool) (Function.curry z) y i a =
        Fin.snoc (α := fun _ => B → Bool) (Function.curry z') y' i (e a) := by
    induction i using Fin.lastCases <;> simp [hy, hz]
  simp only [path_entry, left, right, hp]
  congr! 2 with i
  constructor
  · intro h b; obtain ⟨a, rfl⟩ := e.surjective b; exact h a
  · exact fun h a => h _

end Unification.OmegaNetworks.Spectral.Packet.Rule

namespace Unification.OmegaNetworks.Packing.Rotor
open Spectral.Packet
open scoped Classical
variable {F A B : Type} [Field F] [Fintype A] [Fintype B] {Y w n : ℕ} (R : Rotor F Y w)

private def plug (p : A → Fin Y) (lane : A → Fin n × Fin w) (a : A) : Σ _ : Fin n, Fin Y × Fin w :=
  ⟨(lane a).1, p a, (lane a).2⟩

variable (p q : A → Fin Y) (p' q' : B → Fin Y) (σ : Fin n → Equiv.Perm (Fin Y))
  (l : A → Fin n × Fin w) (l' : B → Fin n × Fin w)
  (hi : Function.Injective (fun a => (p a, l a))) (hr : ∀ a, σ (l a).1 (p a) = q a)
  (hi' : Function.Injective (fun a => (p' a, l' a))) (hr' : ∀ a, σ (l' a).1 (p' a) = q' a)

theorem layer_map (e : A ≃ B) (hp : ∀ a, p a = p' (e a)) (hl : ∀ a, l a = l' (e a))
    (v : R.Hardware) (x y : A → Bool) (x' y' : B → Bool) (z : R.LayerEdge n → Bool)
    (hx : ∀ a, x a = x' (e a)) (hy : ∀ a, y a = y' (e a)) :
    (R.layerRule p q σ l hi hr).entry () v x y z =
      (R.layerRule p' q' σ l' hi' hr').entry () v x' y' z := by
  have he : Function.Injective (plug p l) := by
    intro a b hab
    simp only [plug, Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq] at hab
    exact hi (Prod.ext hab.2.1 (Prod.ext hab.1 hab.2.2))
  have ht : ∀ a, plug p l a = plug p' l' (e a) := by intro a; simp only [plug, hp, hl]
  have hx' := Rule.fill_map _ _ he e ht x x' hx
  have hy' := Rule.fill_map _ _ he e ht y y' hy
  let f := Rule.parallel_one (fun t : Fin n => (R.packet (σ t)).rule)
  let g := f.place (fun t => (Sum.inl t.2 : R.Hardware))
  change g.entry () v (Rule.fill (plug p l) x) (Rule.fill (plug p l) y) z =
    g.entry () v (Rule.fill (plug p' l') x') (Rule.fill (plug p' l') y') z
  rw [hx', hy']

def supplyMap {m : ℕ} (e : A ≃ B) (hn : n = m) : R.Supply A n → R.Supply B m
  | .inl (j, a) => .inl (j, e a)
  | .inr (.inl ⟨i, b⟩) => .inr (.inl ⟨i.cast hn, b⟩)
  | .inr (.inr (j, a)) => .inr (.inr (j, e a))

theorem deploy_map {m : ℕ} (σ' : Fin m → Equiv.Perm (Fin Y)) (l' : B → Fin m × Fin w)
    (hi' : Function.Injective (fun a => (p' a, l' a))) (hr' : ∀ a, σ' (l' a).1 (p' a) = q' a)
    (e : A ≃ B) (hn : n = m) (hp : ∀ a, p a = p' (e a)) (hq : ∀ a, q a = q' (e a))
    (hl : ∀ a, ((l a).1.cast hn, (l a).2) = l' (e a)) (hc : ∀ i, σ i = σ' (i.cast hn))
    (v : R.Hardware) (x y : A → Bool) (z : R.Supply A n → Bool) (x' y' : B → Bool)
    (z' : R.Supply B m → Bool)
    (hx : ∀ a, R.root false (p a) = v → x a = x' (e a))
    (hy : ∀ a, R.root true (q a) = v → y a = y' (e a))
    (hz : ∀ i, (R.supply p q l i).1 = v ∨ (R.supply p q l i).2 = v →
      z i = z' (R.supplyMap e hn i)) :
    (R.deployRule p q σ l hi hr).entry () v x y z =
      (R.deployRule p' q' σ' l' hi' hr').entry () v x' y' z' := by
  subst m
  have hσ : σ = σ' := funext hc
  subst σ'
  have hl' : ∀ a, l a = l' (e a) := hl
  have hh := (R.deployRule p q σ l hi hr).local' () v x y z (x' ∘ e) (y' ∘ e)
    (z' ∘ R.supplyMap e rfl) hx hy hz
  rw [hh, deployRule_entry, deployRule_entry]
  apply congrArg₂ (·*·)
  · rw [treeRule_entry, treeRule_entry]
    apply Rule.path_map _ _ _ e
    · intro k a; simp only [hp, hl']
    · intro; rfl
    · intro; rfl
    · intro _ _; rfl
  apply congrArg₂ (·*·)
  · exact R.layer_map p q p' q' σ l l' hi hr hi' hr' e hp hl' v _ _ _ _ _ (fun _ => rfl) (fun _ => rfl)
  rw [treeRule_entry, treeRule_entry]
  apply Rule.path_map _ _ _ e
  · intro k a; simp only [hq, hl']
  · intro; rfl
  · intro; rfl
  · intro _ _; rfl

end Unification.OmegaNetworks.Packing.Rotor
end

/-! # Evaluating one site's contribution in a parallel delivery -/

noncomputable section
namespace Unification.OmegaNetworks.Spectral.Packet.Rule

open scoped Classical

theorem select_entry_equiv {K S A B E : Type} [Field K] [Fintype S] [Fintype A] [Fintype B]
    [Fintype E] {D : B → S × S} {W : E → S × S} (h : Rule K D (fun _ : Unit => W))
    (i : A ≃ B) (v : S) (x y : A → Bool) (z : E → Bool) :
    (h.select i.toEmbedding).entry () v x y z = h.entry () v (x ∘ i.symm) (y ∘ i.symm) z := by
  have he (x : A → Bool) : fill i x = x ∘ i.symm := by
    funext b
    obtain ⟨a, rfl⟩ := i.surjective b
    simp only [fill_eval i x i.injective, Function.comp_apply, Equiv.symm_apply_apply]
  rw [← he, ← he]
  rfl

end Unification.OmegaNetworks.Spectral.Packet.Rule

namespace Unification.OmegaNetworks.Packing.Delivery
open Spectral.Packet Finset
open scoped Classical

variable {P U X W F : Type} [Fintype P] [Field F] [Fintype X] [Fintype U]
  {leaf : P → X} {point : U → Bool → P} {good : U → Prop}
  {edge : U → W} {outLeaf : W → Bool → X} {cap : W → ℝ} {Y w : ℕ}
  {out : ∀ x, Port outLeaf cap Y x ↪ Fin Y} {l : P → ℝ} {u : ℝ}
  (d : Delivery leaf point good edge outLeaf cap Y w out l u) (R : Rotor F Y w)

theorem deploy_entry (v : X) (t : R.Hardware) (x y : {e // good e} → Bool) (z : d.Wires R → Bool) :
    (d.deployRule R).entry () (v, t) x y z =
      (R.deployRule (d.inputAt v) (d.outputAt v) (d.config v) (d.lane v) (d.input v)
        (d.routes v)).entry () t (fun e => if e.val.2 then y e.val.1 else x e.val.1)
        (fun e => z (.inr e.val.1)) (fun b => z (.inl ⟨v, b⟩)) := by
  let s : Finset (Σ _ : X, R.Hardware) := univ.filter fun b => (b.1, b.2) = (v, t)
  have hs : s = {⟨v, t⟩} := by ext ⟨i, j⟩; simp [s]
  dsimp only [s] at hs
  simp only [deployRule, Rule.join_outputs, Rule.select_entry_equiv, Rule.place, hs, prod_singleton]
  rfl

end Unification.OmegaNetworks.Packing.Delivery
end

/-! # Closure rules for compressed reset factors -/

noncomputable section
namespace Unification.OmegaNetworks.Spectral.Packet.Rule
open Assembly.History.Reset Classical

variable {F S E U : Type} [Field F] [Fintype S] [Fintype E] [Fintype U]
  {D : E → S × S} {W : U → S × S}

/-- Every way of plugging named bits or zero into this site gives
a product of trivalent factors. -/
def Simple (h : Rule F D (fun _ : Unit => W)) : Prop :=
  ∀ (J : Type) [Fintype J] (v : S) (x y : E → Option J) (z : U → Option J),
    (fun a => h.entry () v (readBit J a ∘ x) (readBit J a ∘ y) (readBit J a ∘ z)) ∈ simple F J

namespace Simple
variable {h : Rule F D (fun _ : Unit => W)}

theorem congr {D' W'} (hh : Simple h) (hd : D = D') (hw : W = W') :
    Simple (h.congr hd (congrArg (fun t _ => t) hw)) := by
  subst D' W'
  exact hh

theorem place {T : Type} [Fintype T] (hh : Simple h) (g : S → T) : Simple (h.place g) := by
  intro J _ v x y z
  exact prod_simple (Finset.univ.filter (fun w => g w = v)) _ (fun w _ => hh J w x y z)

theorem select {B : Type} [Fintype B] (hh : Simple h) (e : B ↪ E) : Simple (h.select e) := by
  intro J _ v x y z
  let fill (p : B → Option J) (i : E) := if hi : ∃ b, e b = i then p hi.choose else none
  have ext (a : J → Bool) (p : B → Option J) :
      (fun i => if hi : ∃ b, e b = i then readBit J a (p hi.choose) else false) =
        readBit J a ∘ fill p := by
    funext i
    unfold Function.comp fill
    split_ifs <;> rfl
  convert hh J v (fill x) (fill y) z using 1
  funext a
  rw [← ext, ← ext]
  rfl

theorem partition (G : E → Prop) [DecidablePred G] {Z : Type} [Fintype Z] {V : Z → S × S}
    {hf : Rule F (fun e : {i // G i} => D e.val) (fun _ : Unit => W)}
    {hg : Rule F (fun e : {i // ¬G i} => D e.val) (fun _ : Unit => V)}
    (f : Simple hf) (g : Simple hg) : Simple (Rule.partition G D hf hg) := by
  intro J _ v x y z
  exact (simple F J).mul_mem (f J v (x ∘ Subtype.val) (y ∘ Subtype.val) (z ∘ Sum.inl))
    (g J v (x ∘ Subtype.val) (y ∘ Subtype.val) (z ∘ Sum.inr))

theorem parallel {K : Type} [Fintype K] {S E U : K → Type}
    [∀ k, Fintype (S k)] [∀ k, Fintype (E k)] [∀ k, Fintype (U k)]
    {D : (k : K) → E k → S k × S k} {W : (k : K) → U k → S k × S k}
    {h : ∀ k, Rule F (D k) (fun _ : Unit => W k)} (hs : ∀ k, Simple (h k)) :
    Simple (Rule.parallel_one h) := by
  rintro J _ ⟨k, v⟩ x y z
  exact hs k J v (x ∘ Sigma.mk k) (y ∘ Sigma.mk k) (z ∘ Sigma.mk k)

theorem join_outputs {a b : E × Bool → S}
    {h : Rule F (fun e => (a e, b e)) (fun _ : Unit => W)} (hh : Simple h) :
    Simple h.join_outputs := by
  intro J _ v x y z
  let p (e : E × Bool) := if e.2 then y e.1 else x e.1
  convert hh J v p (fun e => z (.inr e.1)) (z ∘ Sum.inl) using 1
  funext a
  have he : readBit J a ∘ p = fun e => if e.2 then readBit J a (y e.1) else readBit J a (x e.1) := by
    funext e
    simp only [Function.comp_apply, p]
    split_ifs <;> rfl
  rw [he]
  rfl

end Simple

theorem path_simple (D : ℕ → E → S) (n : ℕ) : (Rule.path F D n).Simple := by
  intro J _ v x y z
  let a : Fin (n + 1) → E → Option J := Fin.cons x (Function.curry z)
  let b : Fin (n + 1) → E → Option J := Fin.snoc (Function.curry z) y
  let t := Finset.univ.filter (fun p : Fin (n + 1) × E => D p.1.val p.2 = v)
  have h := prod_simple t _ (fun p _ => check_simple (F := F) (a p.1 p.2) (b p.1 p.2))
  convert h using 1
  funext g
  rw [path_entry, Finset.prod_ite_zero, Finset.prod_const_one]
  have ha (i : Fin (n + 1)) e :
      Fin.cons (α := fun _ => E → Bool) (readBit J g ∘ x) (Function.curry (readBit J g ∘ z)) i e =
        readBit J g (a i e) := by induction i using Fin.cases <;> simp [a]
  have hb (i : Fin (n + 1)) e :
      Fin.snoc (α := fun _ => E → Bool) (Function.curry (readBit J g ∘ z)) (readBit J g ∘ y) i e =
        readBit J g (b i e) := by induction i using Fin.lastCases <;> simp [b]
  simp only [ha, hb, t, Finset.mem_filter, Finset.mem_univ, true_and, Prod.forall]

end Unification.OmegaNetworks.Spectral.Packet.Rule
end

/-! # Trivalent factors of a deployed rotor -/

noncomputable section
namespace Unification.OmegaNetworks.Packing.Rotor
open Assembly.History.Reset Spectral.Packet Classical
variable {F A : Type} [Field F] [Fintype A] {Y w n : ℕ}
  (R : Rotor F Y w)

theorem packet_simple (σ : Equiv.Perm (Fin Y)) : (R.packet σ).rule.Simple := by
  intro J _ v x y z
  let f : RotorEnd Y w R.E → Option J
    | .inl (false, i, j) => x (i, j)
    | .inl (true, i, j) => y (σ.symm i, j)
    | .inr (.inl i) => z i
    | .inr (.inr i) => z i
  apply local_table _ (fun i : {q // R.pos q = v} => f i.val) (R.degree v)
  intro a b he
  apply (R.packet σ).rule.local'
  · rintro ⟨i, j⟩ h
    exact he ⟨.inl (false, i, j), h⟩
  · rintro ⟨i, j⟩ h
    simpa only [f, Function.comp_apply, Equiv.symm_apply_apply] using he ⟨.inl (true, σ i, j), h⟩
  · rintro e (h|h)
    · exact he ⟨.inr (.inl e), h⟩
    · exact he ⟨.inr (.inr e), h⟩

variable (p q : A → Fin Y) (σ : Fin n → Equiv.Perm (Fin Y))
  (lane : A → Fin n × Fin w) (inj : Function.Injective (fun a => (p a, lane a)))
  (route : ∀ a, σ (lane a).1 (p a) = q a)

theorem layer_simple : (R.layerRule p q σ lane inj route).Simple := by
  unfold layerRule
  apply Rule.Simple.congr
  apply Rule.Simple.place
  apply Rule.Simple.select
  exact Rule.Simple.parallel (fun t => R.packet_simple (σ t))
  rfl

theorem tree_simple (b : Bool) : (R.treeRule p lane b).Simple := by
  intro J _ v x y z
  simp only [treeRule_entry]
  exact Rule.path_simple _ _ J v x y z

theorem deploy_simple : (R.deployRule p q σ lane inj route).Simple := by
  intro J _ v x y z
  let s := fun e => z (.inl (0, e))
  let t := fun e => z (.inr (.inr (0, e)))
  have h₁ := R.tree_simple p lane false J v s x (z ∘ Sum.inl)
  have h₂ := R.layer_simple p q σ lane inj route J v s t (z ∘ Sum.inr ∘ Sum.inl)
  have h₃ := R.tree_simple q lane true J v t y (z ∘ Sum.inr ∘ Sum.inr)
  convert (simple F J).mul_mem h₁ ((simple F J).mul_mem h₂ h₃) using 1
  funext a
  exact R.deployRule_entry p q σ lane inj route v _ _ _

end Unification.OmegaNetworks.Packing.Rotor
end

/-! # The load pays for visible spans, hidden bundles and inherited histories -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset

open Coloring Packing Finset
open scoped Classical

variable {T F : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {h u a : ℕ}
  {G : HostNet F L h u} {S : Scheme F} {r : S.format.obj} (p : S.Posting r G)
  {B' W : ℝ} {Hcap D : ℕ}
  (q : ResetResult F a G.N G.src G.dst G.ix G.load u B' W Hcap D)
  (v : Cell a × q.vertex)

theorem loaded_bound : push q.owner (Function.uncurry G.load) v ≤ 89 * B' :=
  (le_add_of_nonneg_right (by positivity)).trans (q.load v)

theorem hidden_bound : (Fintype.card (Hidden q v) : ℝ) * u ≤ 89 * B' := by
  let f := fun e => Prod.map q.owner q.owner (G.pair e)
  have hk : Fintype.card (Hidden q v) ≤ degree f v + degree q.supply v := by
    rw [Fintype.card_subtype, card_eq_sum_ones, sum_filter, degree_sum, degree_sum,
      Fintype.sum_sum_type, Fintype.sum_sum_type, ← add_assoc, ← sum_add_distrib]
    apply Nat.add_le_add
    · apply sum_le_sum
      intro e _
      simp [ends, arityCost, f, HostNet.pair]
      apply le_of_eq; congr
    · apply sum_le_sum
      intro e _
      by_cases he : q.supply e = (v, v) <;> simp [ends, he, arityCost]
  have hold : (degree f v : ℝ) * u ≤ push q.owner (Function.uncurry G.load) v := by
    unfold f
    rw [degree_map, Nat.cast_sum, sum_mul]
    apply sum_le_sum
    intro j _
    by_cases hj : q.owner j = v
    · simp only [ite_eq_left hj]
      exact (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (G.core_le_load _ _)
    · simp [hj]
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (Nat.cast_nonneg _)).trans ?_
  rw [Nat.cast_add, add_mul]
  exact (add_le_add_left hold _).trans (q.load v)

variable (hu : ∀ j, u ≤ p.toPresentation.borderWidth j)

include hu in
theorem width_floor (j : Port p q v) : u ≤ width p q v j := by
  rcases j with ⟨j|j, _⟩|j
  · exact hu j
  · exact le_rfl
  · exact le_rfl

include hu in
theorem visible_bound : (Fintype.card (Visible p q v) : ℝ) * u ≤ 89 * B' := by
  have hk : Fintype.card (Visible p q v) * u ≤ (q.contract G.units).arity v := by
    have eq := Fintype.card_congr (visibleBits p q v)
    simp only [Fintype.card_sigma, Fintype.card_fin, Diagram.Port, Fintype.card_sum, card_slots] at eq
    have hl (j : Visible p q v) : u ≤ visibleWidth p q j.val :=
      width_floor p q v hu (.inl j)
    have hh := sum_le_sum (s := univ) (fun j _ => hl j)
    rw [sum_const, card_univ, Nat.nsmul_eq_mul] at hh
    exact hh.trans_eq eq
  rw [← Nat.cast_mul]
  apply (Nat.cast_le.mpr hk).trans (q.arity_contract G.units ?_ v)
  intro i
  exact (le_add_of_nonneg_right (by positivity)).trans (G.core_le_load _ _)

include p in
private theorem live_cost (c : Live q v → ℝ) (mass : G.V × Cell h → ℝ)
    (hm : ∀ i, 0 ≤ mass i) (hc : ∀ w, c w ≤ mass (G.units.place w.val)) :
    (∑ w, c w) ≤ push q.owner mass v := by
  let f (t : G.V × Cell h) := if q.owner t = v then mass t else 0
  let e : Live q v ↪ G.V × Cell h := ⟨fun i => G.units.place i.val, by
    intro i j hij
    change G.units.place i.val = G.units.place j.val at hij
    apply Subtype.ext
    apply p.vertex.injective
    rw [p.vertex_eq, p.vertex_eq, hij]⟩
  have hh : push q.owner mass v = ∑ i, f i := by
    apply sum_congr rfl
    intro i _
    unfold f; congr
  rw [hh]
  calc
    _ ≤ ∑ w, f (e w) := sum_le_sum fun w _ => (hc w).trans_eq (ite_eq_left w.property.2).symm
    _ ≤ _ := by
      rw [← sum_map univ e]
      apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
      intro i _ _
      unfold f
      split <;> first | exact hm i | exact le_rfl

def inherited (o : B S.ℓ ≃ B S.ℓ) := ∑ w : Live q v, Dense.used (o (oldLabel p w.val).1).val

theorem inherited_le (o : B S.ℓ ≃ B S.ℓ) (mass : G.V × Cell h → ℝ) (hm : ∀ i, 0 ≤ mass i)
    (hc : ∀ w, 0 < G.diagram.arity w → (Dense.used (o (oldLabel p w).1).val : ℝ) ≤ mass (G.units.place w)) :
    (inherited p q v o : ℝ) ≤ push q.owner mass v := by
  rw [inherited, Nat.cast_sum]
  exact live_cost p q v _ mass hm fun w => hc w.val w.property.1

include hu in
private theorem live_floor (w : Live q v) : u ≤ G.diagram.arity w.val := by
  have eq := Fintype.card_congr (p.pin w.val)
  simp only [Diagram.Port, Fintype.card_sum, card_slots] at eq
  change G.diagram.arity w.val = Fintype.card (S.LocalPin r (p.vertex w.val)) at eq
  obtain ⟨⟨j, t⟩⟩ := Fintype.card_pos_iff.mp (w.property.1.trans_eq eq)
  let m := oldMap p q v w.val w.property.2
  have hl : u ≤ S.width r (p.vertex w.val, j) :=
    (width_floor p q v hu _).trans_eq (m.size j t.pos)
  rw [eq]
  simp only [Scheme.LocalPin, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact hl.trans (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ j))

include hu in
theorem live_bound : (Fintype.card (Live q v) : ℝ) * u ≤ 89 * B' := by
  have hload (w : Live q v) : (u : ℝ) ≤ Function.uncurry G.load (G.units.place w.val) := by
    let t := G.units.place w.val
    have hv : (G.diagram.arity w.val : ℝ) ≤ push G.units.place (fun i => (G.diagram.arity i : ℝ)) t := by
      unfold push
      refine le_trans ?_ (single_le_sum (fun i _ => by split_ifs <;> positivity) (mem_univ w.val))
      simp [t]
    change _ ≤ G.load t.1 t.2
    rw [G.load_eq t]
    exact ((Nat.cast_le.mpr (live_floor p q v hu w)).trans hv).trans
      ((le_add_of_nonneg_right (mul_nonneg L.pos.le (push_nonneg _ _ L.nonneg _))).trans
        (le_add_of_nonneg_right (mul_nonneg G.rate_nonneg (Nat.cast_nonneg _))))
  have hc := live_cost p q v (fun _ => (u : ℝ)) (Function.uncurry G.load)
    (fun t => G.load_nonneg t.1 t.2) hload
  rw [sum_const, card_univ, nsmul_eq_mul] at hc
  exact hc.trans (loaded_bound q v)

end Unification.OmegaNetworks.Assembly.History.Reset
end

/-! # Encoding station references and collecting the new factors -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset

open Packing Coloring
open scoped Classical

variable {T F : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {h u a : ℕ}
  {G : HostNet F L h u} {S : Scheme F} {r : S.format.obj} (p : S.Posting r G)
  {B' W : ℝ} {Hcap D : ℕ}
  (q : ResetResult F a G.N G.src G.dst G.ix G.load u B' W Hcap D)
  (v : Cell a × q.vertex) {e : ℕ}
  (slot : Port p q v → Addr e) (o : B S.ℓ ≃ B S.ℓ)

def access (g : Addr e → ℕ → Bool) : Tape p q v := fun i j => g (slot i) j.val

private def instruction (i : Live q v) : Control S e :=
  (true, (oldLabel p i.val).2, fun j =>
    if hj : 0 < (original S (oldLabel p i.val)).width j then
      slot ((oldMap p q v i.val i.property.2).slot j hj)
    else .inl 0)

private theorem instruction_eq (i : Live q v) (g : Addr e → ℕ → Bool) :
    prior o (instruction p q v slot i) (o (oldLabel p i.val).1) g =
      previous p q v (access p q v slot g) i := by
  unfold prior
  rw [Equiv.symm_apply_apply]
  unfold instruction previous
  dsimp only [original, access]
  rw [ite_eq_left rfl]
  apply congrArg
  funext j t
  erw [dite_eq_left t.pos]
  rfl

theorem previous_code (n : Live q v ↪ B e) :
    ∃ c : B e → Control S e, ∃ t : B e → B S.ℓ, Dense.cost t = inherited p q v o ∧
      ∀ g : Addr e → ℕ → Bool,
      (∏ j, prior o (c j) (t j) g) = ∏ i, previous p q v (access p q v slot g) i := by
  let c := Function.extend n (instruction p q v slot) (fun _ => (false, 0, fun _ => Sum.inl 0))
  let t := Function.extend n (fun i => o (oldLabel p i.val).1) (fun _ => 0)
  refine ⟨c, t, ?_, ?_⟩
  · symm
    refine Fintype.sum_of_injective n n.injective _ _ ?_ ?_
    · intro j hj
      simp only [t, Function.extend_apply' _ _ _ hj]
      exact Dense.used_zero
    · intro j
      simp only [t, n.injective.extend_apply]
  · intro g
    symm
    refine Fintype.prod_of_injective n n.injective _ _ ?_ ?_
    · intro j hj
      simp only [c, Function.extend_apply' _ _ _ hj]
      rfl
    · intro j
      simp only [c, t, n.injective.extend_apply]
      exact (instruction_eq p q v slot o j g).symm

private def sourceRef (t : Bool) (i : G.E) : Option (Addr e) :=
  if h : demandSite q i t = v then some (slot (demand p q v i t h)) else none

private def wireRef (i : q.wire) : Option (Addr e) :=
  if h : supplySite q i false = v then some (slot (supply p q v i false h))
  else if h : supplySite q i true = v then some (slot (supply p q v i true h)) else none

theorem created_code (hs : q.rule.Simple) : ∃ c : Tables F (Addr e),
    ∀ g : Addr e → ℕ → Bool,
      (∏ j : Fin u, evaluate F (Addr e) c (fun i => g i j.val)) =
        created p q v (access p q v slot g) := by
  obtain ⟨c, hc⟩ := hs (Addr e) v (sourceRef p q v slot false)
    (sourceRef p q v slot true) (wireRef p q v slot)
  refine ⟨c, fun g => Finset.prod_congr rfl ?_⟩
  intro j _
  let y (i : Addr e) := g i j.val
  have src (t : Bool) : readBit _ y ∘ sourceRef p q v slot t =
      inBits p q v (access p q v slot g) t j := by
    funext i
    unfold Function.comp sourceRef inBits
    split_ifs <;> rfl
  have dest : readBit _ y ∘ wireRef p q v slot =
      outBits p q v (access p q v slot g) j := by
    funext i
    unfold Function.comp wireRef outBits
    split_ifs <;> rfl
  exact (congrFun hc y).trans (by rw [src, src, dest])

end Unification.OmegaNetworks.Assembly.History.Reset
end

/-!
# Existence of a short recipe

The order of the hidden wires and of the previous stations is arbitrary.
Only the lengths of the occupied old labels contribute to the variable
part of a recipe.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset

open Packing Coloring
open scoped Classical

variable {T F : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {h u a : ℕ}
  {G : HostNet F L h u} {S : Scheme F} {r : S.format.obj} (p : S.Posting r G)
  {B' W : ℝ} {Hcap D : ℕ}
  (q : ResetResult F a G.N G.src G.dst G.ix G.load u B' W Hcap D)
  (v : Cell a × q.vertex) {e : ℕ}
  (seat : Visible p q v ↪ B e) (o : B S.ℓ ≃ B S.ℓ)

theorem describe (hs : q.rule.Simple)
    (hn : ∀ w, G.diagram.arity w = 0 → ∀ z, Transcript.sample (G.diagram.table w) z = 1)
    (hi : Fintype.card (Hidden q v) ≤ 2 ^ e) (hl : Fintype.card (Live q v) ≤ 2 ^ e) :
    ∃ a : Recipe S e, run o u a = localEval p q v seat ∧ Dense.cost a.2 = inherited p q v o := by
  let J := Fintype.equivFin (Hidden q v)
  let slot : Port p q v → Addr e := Sum.map seat (fun i => (J i).castLE hi)
  let b := J.prodCongr (Equiv.refl (Fin u))
  have hread (x : B e → ℕ → Bool) (z : Fin (Fintype.card (Hidden q v)) × Fin u → Bool) :
      access p q v slot (fetch x z) = tape p q v seat x (z ∘ b) := by
    funext j t
    cases j with
    | inl j => rfl
    | inr j =>
      change fetch x z (.inr ((J j).castLE hi)) t.val = z (J j, t)
      have ht : (J j).val < Fintype.card (Hidden q v) ∧ t.val < u := ⟨(J j).isLt, t.isLt⟩
      simp only [fetch, Fin.val_castLE, dite_eq_left ht]
      rfl
  let n := (Fintype.equivFin (Live q v)).toEmbedding.trans (Fin.castLEEmb hl)
  obtain ⟨c, t, ht, hc⟩ := previous_code p q v slot o n
  obtain ⟨d, hd⟩ := created_code p q v slot hs
  refine ⟨((⟨_, Nat.lt_succ_of_le hi⟩, c, d), t), ?_, ht⟩
  funext x
  rw [eval_formula p q v hn]
  unfold run
  refine Fintype.sum_equiv (b.symm.arrowCongr (Equiv.refl Bool)) _ _ ?_
  intro z
  change (∏ j, prior o (c j) (t j) (fetch x z)) *
    (∏ j : Fin u, evaluate F (Addr e) d (fun i => fetch x z i j.val)) = _
  rw [hc, hd, hread]
  rfl

end Unification.OmegaNetworks.Assembly.History.Reset
end

/-! # Recovering the predecessor of each exterior span after a reset -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset

open Packing Coloring
open scoped Classical

variable {T F : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {h u a : ℕ}
  {G : HostNet F L h u} {S : Scheme F} {r : S.format.obj} (p : S.Posting r G)
  {B' W : ℝ} {Hcap D : ℕ}
  (q : ResetResult F a G.N G.src G.dst G.ix G.load u B' W Hcap D)

open BatchDescent.Trail

def facePointer : Face p q → Option (B 0 × Stub S)
  | .inl j => some (0, stub (p.vertex j.val.1, j.val.2))
  | .inr _ => none

namespace Allocation
variable {p q} {U : Scheme F} (A : Allocation p q U) (parent : B U.m → B S.m)

/-- A reset never imports an exterior span from a neighbor of the
parent host. All the predecessor pointers therefore have hop zero. -/
def move : Move S U 0 where
  nav i _ := parent i
  read := Function.extend A.span (facePointer p q) (fun _ => none)

@[simp] theorem read_span (j : Face p q) :
    (A.move parent).read (A.span j) = facePointer p q j :=
  A.span_injective.extend_apply (facePointer p q) (fun _ => none) j

theorem read_idle (s : U.Span) (hs : s ∉ Set.range A.span) : (A.move parent).read s = none :=
  Function.extend_apply' (facePointer p q) (fun _ => none) s hs

private theorem previous_span (hp : ∀ w, parent (A.host w) = p.host (q.origin w))
    (j : p.toPresentation.BorderSpan) :
    (A.move parent).previous (A.span (.inl j)) = some (p.vertex j.val.1, j.val.2) := by
  rw [Move.previous, read_span]
  change some ((parent (A.host (q.owner (G.units.place j.val.1)).2),
    (p.vertex j.val.1).2), j.val.2) = _
  rw [hp, q.origin_owner, p.vertex_eq]

private theorem boundary_val {x y : Wire} {G : Diagram F x y} {S : Scheme F}
    {r : S.format.obj} (p : S.Presentation r G) (i : slots x ⊕ slots y) :
    (p.boundary i).val = p.toSeating.ends (boundaryEnd G i) := by cases i <;> rfl

theorem move_agrees {out : U.format.obj} (l : A.Lengths out) (H : A.Agrees l)
    (parent : B U.m → B S.m) (hp : ∀ w, parent (A.host w) = p.host (q.origin w)) :
    (A.move parent).Agrees p.toPresentation (A.posting l H).toPresentation := by
  have he (j : p.toPresentation.BorderBit) :
      ((A.posting l H).toPresentation.boundary (p.toPresentation.exteriorBits j)).val =
        ⟨A.span (.inl j.1), j.2.cast (l.used (.inl j.1)).symm⟩ := by
    rw [boundary_val]
    exact A.exposed_pin l H j
  constructor
  · intro i
    obtain ⟨j, rfl⟩ := p.toPresentation.exteriorBits.surjective i
    rw [he, boundary_val, p.toPresentation.border_pin]
    exact ⟨A.previous_span parent hp _, l.used (.inl j.1), rfl⟩
  · intro s hs
    by_cases h : s ∈ Set.range A.span
    · obtain ⟨j|j, rfl⟩ := h
      · let t : p.toPresentation.BorderBit := ⟨j, ⟨0, j.property.1⟩⟩
        exact ⟨p.toPresentation.exteriorBits t, congrArg Sigma.fst (he t)⟩
      · rw [read_span] at hs
        cases hs
    · rw [A.read_idle parent s h] at hs
      cases hs

end Allocation
end Unification.OmegaNetworks.Assembly.History.Reset
end

/-! # Consistency of the reserved slot of a matched good unit -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset.Setup

open Packing Coloring
open scoped Classical
variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' : ℝ}
  {U V : Setup S h u a Δ D Y w B'} {σ : Cell a} {v : U.G.V} {z : V.G.V}
  {t : Bool} {e : U.G.E} {f : V.G.E}

private theorem addr_aux {i j : ℕ} (hi : i ≤ h) (hj : j ≤ h) (p q : Cell h) (he : i = j) (hp : p = q) :
    (⟨i, ancestor hi p⟩ : Chart.Address) = ⟨j, ancestor hj q⟩ := by cases he; cases hp; rfl

theorem Agree.address (c : Agree U V σ v z) (r : Related U V v z t e f)
    (he : Scheme.side U.G e t = v) (hf : Scheme.side V.G f t = z) :
    Chart.address (U.Z.link e) = Chart.address (V.Z.link f) := by
  have hd := (c.contact r he hf).1.depth
  have hm : U.Z.π (U.G.ix e) = V.Z.π (V.G.ix f) := by rw [c.mix, r.ix]
  exact addr_aux _ _ _ _ hd hm

private theorem drop_addr {k l : ℕ} (b : ℕ) (hg : l = k - b) (x : Cell k) :
    (⟨l, fun i => suffix b x (Fin.cast hg i)⟩ : Chart.Address) = ⟨k - b, suffix b x⟩ := by
  subst l; rfl

theorem Agree.drop_address (c : Agree U V σ v z) (r : Related U V v z t e f)
    (he : Scheme.side U.G e t = v) (hf : Scheme.side V.G f t = z) :
    Chart.address (dropContact a (U.Z.link e)) = Chart.address (dropContact a (V.Z.link f)) := by
  let d (p : Chart.Address) : Chart.Address := ⟨p.1 - a, suffix a p.2⟩
  calc
    _ = d (Chart.address (U.Z.link e)) := drop_addr a _ _
    _ = d (Chart.address (V.Z.link f)) := congrArg d (c.address r he hf)
    _ = _ := (drop_addr a _ _).symm

abbrev Fiber (U : Setup S h u a Δ D Y w B') (e : U.G.E) :=
  Dispatch.LinkFiber U.Z.good U.Z.link (U.Z.link e)

private theorem Agree.link_maps (c : Agree U V σ v z) (r : Related U V v z t e f)
    (he : Scheme.side U.G e t = v) (hf : Scheme.side V.G f t = z)
    (hg : U.Z.good e) (hs : U.Z.group (U.G.ix e) = σ) (p : U.Fiber e) :
    ∃ q : V.Fiber f, linkName U.post p.val.val = linkName V.post q.val.val := by
  obtain ⟨⟨b, hb⟩, hl⟩ := p
  change U.Z.link b = U.Z.link e at hl
  have hc : U.contact b = U.contact e := congrArg Sigma.fst hl
  have hroot : Scheme.side U.G b t = v := by rw [← U.ends, hc, U.ends, he]
  have hleaf : U.Z.leaf ((demands U.G).point b t) = U.Z.leaf ((demands U.G).point e t) := by
    rw [U.Z.routes b hb, U.Z.routes e hg, hl]
  have hgroup : U.Z.group (U.G.ix b) = σ := by
    exact ((U.Z.group_end b t).symm.trans ((congrArg (Site.group a) hleaf).trans
      (U.Z.group_end e t))).trans hs
  obtain ⟨j, hj, hroot', r'⟩ := c.fwd b t hb hgroup hroot
  have heq : V.Z.link j = V.Z.link f := by
    apply Chart.address_inj
    · change V.contact j = V.contact f
      apply unique_contact ((V.ends j t).trans hroot') ((V.ends f t).trans hf)
      rw [V.ends, V.ends, ← r'.label, ← r.label, ← U.ends, ← U.ends, hc]
    · rw [← c.address r' hroot hroot', ← c.address r he hf, hl]
  exact ⟨⟨⟨j, hj⟩, heq⟩, r'.name false⟩

variable [NeZero Y] [NeZero w]

theorem Agree.slot (c : Agree U V σ v z) (r : Related U V v z t e f)
    (he : Scheme.side U.G e t = v) (hf : Scheme.side V.G f t = z)
    (hg : U.Z.good e) (hg' : V.Z.good f) (hs : U.Z.group (U.G.ix e) = σ) :
    (U.delivery.slot ⟨e, hg⟩).val = (V.delivery.slot ⟨f, hg'⟩).val := by
  have hs' : V.Z.group (V.G.ix f) = σ := by rw [← r.ix, ← c.group, hs]
  let i : U.Fiber e := ⟨⟨e, hg⟩, rfl⟩
  let j : V.Fiber f := ⟨⟨f, hg'⟩, rfl⟩
  have h₁ := linkName_inj U.post U.hu U.Z (U.Z.link e)
  have h₂ := linkName_inj V.post V.hu V.Z (V.Z.link f)
  obtain ⟨p, hp⟩ := Dispatch.equivalent _ _ h₁ h₂ (c.link_maps r he hf hg hs)
    (c.symm.link_maps r.symm hf he hg' hs')
  have hij : p i = j := h₂ ((hp i).trans (r.name false))
  have heq := U.local_delivery.slot_congr V.local_delivery p hp (c.contact r he hf).2 i
  rw [hij] at heq
  exact heq

end Unification.OmegaNetworks.Assembly.History.Reset.Setup
end

/-! # A reset label consists of span headers and one encoded contraction -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset

open Coloring
variable {F : Type} [Field F] {m d h e ℓ cap : ℕ}

/-- Outside the stated span length the decoder sees zeros. -/
def totalize (w : B e → ℕ) (x : Positions w → Bool) (s : B e) (i : ℕ) :=
  if H : i < w s then x ⟨s, ⟨i, H⟩⟩ else false

def pattern (len : B ℓ → ℕ) (decode : B cap → (B e → ℕ → Bool) → F)
    (r : (Post.record d e ℓ (.addr cap)).obj) : Pattern F d 0 e where
  width _ t := len (r.2.1 t).1
  direction _ t := (r.2.1 t).2.1
  peer _ t := if (r.2.1 t).2.2.1 then some ((r.2.1 t).2.2.2.1, 0, (r.2.1 t).2.2.2.2) else none
  value _ x := if r.1 then decode r.2.2
    (totalize (fun t => len (r.2.1 t).1) (fun i => x i.1 i.2)) else 1

abbrev scheme (m d h e ℓ cap : ℕ) (len : B ℓ → ℕ) (decode : B cap → (B e → ℕ → Bool) → F) : Scheme F :=
  ⟨m, d, h, 0, e, Post.width d e ℓ cap, pattern len decode ∘ (Post.record d e ℓ (.addr cap)).serial.symm⟩

variable (len : B ℓ → ℕ) (decode : B cap → (B e → ℕ → Bool) → F)
local notation "U" => scheme m d h e ℓ cap len decode

theorem table_eq (out : (U).format.obj) (v : (U).Vtx) (r : (Post.record d e ℓ (.addr cap)).obj)
    (hr : (U).pattern out v = pattern len decode r) (x : (U).LocalPin out v → Bool) :
    (U).table out v x = if r.1 then
      decode r.2.2 (totalize (fun t => (U).width out (v, t)) x) else 1 := by
  have eq (P : Pattern F d 0 e) (he : P = pattern len decode r) (j : B 0)
      (z : Positions (P.width j) → Bool) :
      P.value j (fun s i => z ⟨s, i⟩) =
        if r.1 then decode r.2.2 (totalize (P.width j) z) else 1 := by
    subst P
    rfl
  exact eq _ hr _ x

end Unification.OmegaNetworks.Assembly.History.Reset
end

/-! # Dictionaries shared by all occurrences in one reset -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset
open Coloring Packing
open scoped Classical

variable {F : Type} (S : Scheme F) (u e cap : ℕ)

structure Book (S : Scheme F) (u e cap : ℕ) where
  ord : B S.ℓ ≃ B S.ℓ
  d : ℕ
  len : B d → ℕ
  put : ℕ → B d
  zero : len 0 = 0
  unit : len (put u) = u

namespace Book

abbrev lenBits (W : Finset ℕ) := Nat.clog 2 (W.card + 3)

private theorem dictionary (W : Finset ℕ) :
    ∃ f : (ℕ → B (lenBits W)) × (B (lenBits W) → ℕ), f.2 0 = 0 ∧
      f.2 (f.1 u) = u ∧ ∀ j ∈ W, f.2 (f.1 j) = j := by
  let U := insert 0 (insert u W)
  have hc : U.card ≤ W.card + 3 :=
    ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_insert_le _ _))).trans
      (Nat.le_succ _)
  obtain ⟨i⟩ : Nonempty (↥U ↪ B (lenBits W)) := Function.Embedding.nonempty_of_card_le (by
    simp only [Fintype.card_coe, Fintype.card_fin]
    exact hc.trans (Nat.le_pow_clog (by decide) _))
  let a : ↥U := ⟨0, by simp [U]⟩
  let k := i.trans (Equiv.swap (i a) 0).toEmbedding
  let len := Function.extend k Subtype.val (fun _ => 0)
  let put (j : ℕ) := if h : j ∈ U then k ⟨j, h⟩ else 0
  have hl (j : ℕ) (h : j ∈ U) : len (put j) = j := by
    simp only [put, dite_eq_left h, len, k.injective.extend_apply]
  have hz : len 0 = 0 := by
    rw [← show k a = 0 from Equiv.swap_apply_left _ _]
    exact k.injective.extend_apply _ _ a
  exact ⟨(put, len), hz, hl _ (by simp [U]), fun j hj => hl j (by simp [U, hj])⟩

variable (ord : B S.ℓ ≃ B S.ℓ) (W : Finset ℕ)

def make : Book S u e cap where
  ord := ord
  d := lenBits W
  len := (dictionary u W).choose.2
  put := (dictionary u W).choose.1
  zero := (dictionary u W).choose_spec.1
  unit := (dictionary u W).choose_spec.2.1

theorem represent {j : ℕ} (hj : j ∈ W) :
    let b := make S u e cap ord W
    b.len (b.put j) = j :=
  (dictionary u W).choose_spec.2.2 _ hj

variable {S u e cap} [Field F] [Fintype F] (b : Book S u e cap)

abbrev scheme (m' d' h' : ℕ) :=
  Reset.scheme m' d' h' e b.d cap b.len (decoder b.ord u cap)

variable {T : Type} [Fintype T] {x y : Wire} {L : Fringe x y T} {h a : ℕ}
  {G : HostNet F L h u} {r : S.format.obj} (p : S.Posting r G)
  {B' W' : ℝ} {Hcap D : ℕ}
  (q : ResetResult F a G.N G.src G.dst G.ix G.load u B' W' Hcap D)

def size : Face p q → B b.d := b.put ∘ visibleWidth p q

def payload (v : Cell a × q.vertex) (seat : Visible p q v ↪ B e) : B cap :=
  canonical b.ord u cap (localEval p q v seat)

end Book
end Unification.OmegaNetworks.Assembly.History.Reset
end

/-! # Matching reset deliveries on corresponding leaves -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset.Setup

open Packing Coloring
open scoped Classical
variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' : ℝ}
  (U : Setup S h u a Δ D Y w B') (v : U.G.V) (x : Schedule.Address h)

abbrev Occ := Dispatch.Base U.Z.leaf (v, x)
abbrev End := GoodEnd U.Z.leaf (demands U.G).point U.Z.good (v, x)

theorem end_root (q : U.End v x) : Scheme.side U.G q.val.1.val q.val.2 = v :=
  (point_side ..).symm.trans (congrArg (fun y : Site U.G.V h => y.1) q.2)

theorem end_group (q : U.End v x) :
    U.Z.group (U.G.ix q.val.1.val) = Site.group a (v, x) :=
  (U.Z.group_end ..).symm.trans (congrArg (Site.group a) q.2)

variable [NeZero Y] [NeZero w]

def data : Dispatch.Site (U.Occ v x) (U.End v x) Y :=
  Dispatch.site U.delivery (occName (G := U.G)) (endName U.post) (v, x)

private def port (q : U.End v x) :=
  dropSlot (ends := (demands U.G).ends) (hb := U.Z.depth) (cap := U.Z.capacity)
    (Y := Y) a U.Z.lo (v, x)
    (portOf U.Z.leaf (demands U.G).point U.Z.good U.Z.link U.Z.outlet
      (fun z => U.Z.capacity z.1) Y U.delivery.agree U.delivery.slot q)

private theorem port_key (q : U.End v x) :
    U.chart.plugKey U.G.cs (relHi a U.Z.depth) U.Z.capacity _ (U.port v x q) =
      (q.val.2, U.chart.label v (Scheme.side U.G q.val.1.val (!q.val.2)),
       Chart.address (dropContact a (U.Z.link q.val.1.val)), (U.delivery.slot q.val.1).val) := by
  rw [← U.ends]
  rfl

variable {U v x} {V : Setup S h u a Δ D Y w B'} {σ : Cell a} {z : V.G.V}
  (c : Agree U V σ v z) (hx : Site.group a (v, x) = σ)

include c hx in
theorem Agree.output {q : U.End v x} {q' : V.End z x}
    (ht : q.val.2 = q'.val.2) (r : Related U V v z q.val.2 q.val.1.val q'.val.1.val) :
    (U.data v x).output q = (V.data z x).output q' := by
  have he := U.end_root v x q
  have hf := V.end_root z x q'
  rw [← ht] at hf
  have haddr := c.drop_address r he hf
  have hslot := c.slot r he hf q.val.1.property q'.val.1.property ((U.end_group v x q).trans hx)
  have hp : U.chart.plugKey U.G.cs (relHi a U.Z.depth) U.Z.capacity _ (U.port v x q) =
      V.chart.plugKey V.G.cs (relHi a V.Z.depth) V.Z.capacity _ (V.port z x q') := by
    rw [port_key, port_key, ← ht, r.label, haddr, hslot]
  exact U.chart.plugs_eq U.G.cs (relHi a U.Z.depth) U.Z.capacity
    V.chart V.G.cs (relHi a V.Z.depth) V.Z.capacity c.relative c.symm.relative
    U.bound V.bound (Site.drop a (v, x)).2 (U.port v x q) (V.port z x q') hp

include c hx in
private theorem Agree.occ_map (p : U.Occ v x) :
    ∃ p' : V.Occ z x, (U.data v x).occurrence p = (V.data z x).occurrence p' ∧
      (U.data v x).load p = (V.data z x).load p' := by
  obtain ⟨⟨t, j⟩, he⟩ := p
  have ht : t = v := congrArg (fun p : Site U.G.V h => p.1) he
  subst t
  have hj : U.Z.group j = σ := (U.Z.leaf_group (v, j)).symm.trans
    ((congrArg (Site.group a) he).trans hx)
  have hy := (c.leaf j hj).symm.trans (congrArg Prod.snd he)
  exact ⟨⟨(z, j), Prod.ext rfl hy⟩, rfl, congrArg (· / B') (c.load j hj)⟩

include c hx in
omit [NeZero Y] [NeZero w] in
theorem Agree.end_map (p : U.End v x) :
    ∃ q : V.End z x, p.val.2 = q.val.2 ∧ Related U V v z p.val.2 p.val.1.val q.val.1.val := by
  have hv := U.end_root v x p
  have hs := (U.end_group v x p).trans hx
  obtain ⟨f, hf, hz, hr⟩ := c.fwd _ _ p.val.1.property hs hv
  have he : (demands U.G).point p.val.1.val p.val.2 = (v, U.G.ix p.val.1.val) :=
    Prod.ext ((point_side ..).trans hv) rfl
  have he' : (demands V.G).point f p.val.2 = (z, U.G.ix p.val.1.val) :=
    Prod.ext ((point_side ..).trans hz) hr.ix.symm
  have hleaf : V.Z.leaf ((demands V.G).point f p.val.2) = (z, x) := by
    rw [he']
    apply Prod.ext
    · rfl
    rw [← c.leaf _ hs, ← he, p.2]
  exact ⟨⟨(⟨f, hf⟩, p.val.2), hleaf⟩, rfl, hr⟩

private def occKey (U : Setup S h u a Δ D Y w B') (v : U.G.V) (x : Schedule.Address h)
    (p : U.Occ v x) := ((U.data v x).occurrence p, (U.data v x).load p)

private def endKey (U : Setup S h u a Δ D Y w B') (v : U.G.V) (x : Schedule.Address h)
    (p : U.End v x) := ((U.data v x).contact p, (U.data v x).input p, (U.data v x).output p)

private theorem occ_inj : Function.Injective (U.occKey v x) :=
  fun _ _ h => occName_inj U.Z (v, x) (Prod.mk.inj h).1

private theorem end_inj : Function.Injective (U.endKey v x) :=
  fun _ _ h => endName_inj U.post U.hu U.Z (v, x) (Prod.mk.inj h).1

include c hx in
private theorem Agree.endKey_map (p : U.End v x) : ∃ q : V.End z x, U.endKey v x p = V.endKey z x q := by
  obtain ⟨q, ht, hr⟩ := c.end_map hx p
  refine ⟨q, Prod.ext ?_ (Prod.ext ?_ (c.output hx ht hr))⟩
  · change endName U.post _ _ = endName V.post _ _
    rw [← ht, hr.name]
  · exact congrArg (fun j : Cell h => (cellIndex h j).val) hr.ix

include c hx in
/-- Matching sibling blocks and incident units identify all local
inputs to the deterministic routing schedule. -/
theorem Agree.matching :
    ∃ e : U.Occ v x ≃ V.Occ z x, ∃ f : U.End v x ≃ V.End z x,
      Dispatch.Match (U.data v x) (V.data z x) e f := by
  have hx' : Site.group a (z, x) = σ := hx
  have ho := c.occ_map hx
  have ho' := c.symm.occ_map hx'
  obtain ⟨e, he⟩ := Dispatch.equivalent (U.occKey v x) (V.occKey z x) occ_inj occ_inj
    (by simpa only [occKey, Prod.mk.injEq] using ho) (by simpa only [occKey, Prod.mk.injEq] using ho')
  obtain ⟨f, hf⟩ := Dispatch.equivalent (U.endKey v x) (V.endKey z x) end_inj end_inj
    (c.endKey_map hx) (c.symm.endKey_map hx')
  simp only [occKey, endKey, Prod.mk.injEq] at he hf
  exact ⟨e, f, fun p => (he p).1, fun q => (hf q).1, fun p => (he p).2,
    fun q => (hf q).2.1, fun q => (hf q).2.2⟩

include c hx in
theorem Agree.route : Dispatch.schedule U.delivery (occName (G := U.G)) (endName U.post) (v, x) =
    Dispatch.schedule V.delivery (occName (G := V.G)) (endName V.post) (z, x) := by
  obtain ⟨e, f, he⟩ := c.matching hx
  exact Dispatch.schedule_eq he

include c hx in
theorem Agree.layers : U.delivery.layers (v, x) = V.delivery.layers (z, x) := by
  rw [U.local_delivery.layers_eq, V.local_delivery.layers_eq]
  exact congrArg Dispatch.Route.layers (c.route hx)

include c hx in
theorem Agree.config (i : Fin (U.delivery.layers (v, x))) (j : Fin (V.delivery.layers (z, x)))
    (hij : i.val = j.val) : U.delivery.config (v, x) i = V.delivery.config (z, x) j := by
  rw [U.local_delivery.config_eq, V.local_delivery.config_eq, hij]
  exact congrArg (fun r : Dispatch.Route Y w => r.config j.val) (c.route hx)

include c hx in
theorem Agree.lane {q : U.End v x} {q' : V.End z x} (ht : q.val.2 = q'.val.2)
    (r : Related U V v z q.val.2 q.val.1.val q'.val.1.val) :
    ((U.delivery.lane (v, x) q).1.val, (U.delivery.lane (v, x) q).2) =
      ((V.delivery.lane (z, x) q').1.val, (V.delivery.lane (z, x) q').2) := by
  rw [U.local_delivery.lane_eq, V.local_delivery.lane_eq, ← ht, r.name]
  exact congrArg (fun k : Dispatch.Route Y w => k.lane (endName V.post q'.val.1.val q.val.2))
    (c.route hx)

include c in
theorem Agree.terminal (j : Cell h) (hj : U.Z.group j = σ) :
    U.delivery.terminal (v, j) = V.delivery.terminal (z, j) := by
  let x := (U.Z.leaf (v, j)).2
  let p : U.Occ v x := ⟨(v, j), rfl⟩
  let q : V.Occ z x := ⟨(z, j), Prod.ext rfl (c.leaf j hj).symm⟩
  have hx : Site.group a (v, x) = σ := (U.Z.leaf_group (v, j)).trans hj
  change U.delivery.terminal p.val = V.delivery.terminal q.val
  rw [U.local_delivery.terminal_eq (v, x) p, V.local_delivery.terminal_eq (z, x) q]
  exact congrArg (fun k : Dispatch.Route Y w => k.terminal (cellIndex h j).val) (c.route hx)

end Unification.OmegaNetworks.Assembly.History.Reset.Setup
end

/-! # Naming reset wires at each incident host -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset.Setup

open Packing
open scoped Classical
variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' c : ℝ}
  [NeZero Y] [NeZero w] (U : Setup S h u a Δ D Y w B') (R : Rotor F Y w)
  (fit : U.Fits R c)

abbrev Raw := U.Z.Wires (L := terminalWidth Δ Y) U.delivery R
abbrev Coord (R : Rotor F Y w) (h a Δ : ℕ) := R.Host (Schedule.Address (h - a)) (terminalWidth Δ Y)

def place : Cell a × (U.result R fit).vertex ≃ Cell a × U.G.V × Coord R h a Δ :=
  (Equiv.refl _).prodCongr (Schedule.splitHost R a h _)

def rawPlace (e : U.Raw R) (t : Bool) :=
  U.place R fit (cond t ((U.result R fit).supply e).2 ((U.result R fit).supply e).1)

inductive RawId (R : Rotor F Y w) (h : ℕ) where
  | path (x : Schedule.Address h) (out : Bool) (step name : ℕ)
  | layer (x : Schedule.Address h) (j : ℕ) (e : R.E)
  | direct (name : ℕ)
  | detour (step name : ℕ)

def localKey (x : Site U.G.V h) : U.delivery.LocalWires R x → RawId R h
  | .inl (j, q) => .path x.2 false j.val (endName U.post q.val.1.val q.val.2)
  | .inr (.inl v) => .layer x.2 v.1.val v.2
  | .inr (.inr (j, q)) => .path x.2 true j.val (endName U.post q.val.1.val q.val.2)

def step (j : ℕ) (t : Bool) := if t then j + 1 else j

def rawKey (e : U.Raw R) (t : Bool) : RawId R h :=
  match e with
  | .inl (.inl ⟨x, b⟩) => U.localKey R x b
  | .inl (.inr q) => .direct (endName U.post q.val t)
  | .inr (j, q) => .detour j.val
      (endName U.post q.val (Detour.Switch.side (terminalWidth Δ Y) (step j.val t)))

theorem local_place (x : Site U.G.V h) (b : U.delivery.LocalWires R x) (t : Bool) :
    let p := R.supply (U.delivery.inputAt x) (U.delivery.outputAt x) (U.delivery.lane x) b
    U.rawPlace R fit (.inl (.inl ⟨x, b⟩)) t = (x.group a, x.1, .inl ((x.drop a).2, cond t p.2 p.1)) := by
  cases t <;> rfl

theorem direct_place (q : {e // U.Z.good e}) (t : Bool) :
    let x := U.Z.leaf ((demands U.G).point q.val t)
    U.rawPlace R fit (.inl (.inr q)) t = (U.Z.group (U.G.ix q.val), Scheme.side U.G q.val t,
      .inl ((x.drop a).2, R.root true (U.delivery.plug q t).2)) := by
  have he : Site.group a (U.Z.leaf ((demands U.G).point q.val t)) = U.Z.group (U.G.ix q.val) :=
    U.Z.group_end q.val t
  rw [← point_side, ← he]
  cases t <;> rfl

def switch : Detour.Switch (Site U.G.V (h - a) × Fin Y) (terminalWidth Δ Y) :=
  ⟨terminalNear U.G.C Δ Y, terminal_symm U.G.cs _ _, U.pins⟩

abbrev endTerm (e : U.G.E) (t : Bool) := U.Z.terminal U.delivery ((demands U.G).point e t)

theorem reaches (e : U.G.E) : U.endTerm e true ∈ U.switch.near (U.endTerm e false) :=
  Finset.mem_product.mpr ⟨U.Z.leaf_near U.G.cs U.G.sub (fun _ _ he => by simp [he])
    (U.G.edge e) (U.G.ix e), Finset.mem_univ _⟩

def stop (e : U.G.E) (j : ℕ) : U.G.V × Coord R h a Δ :=
  Schedule.splitHost R a h _ (R.hub (U.switch.path (U.reaches e) j))

theorem detour_place (j : Fin (Detour.steps (terminalWidth Δ Y))) (q : U.Z.Exceptional) (t : Bool) :
    U.rawPlace R fit (.inr (j, q)) t = (U.Z.group (U.G.ix q.val), U.stop R q.val (step j.val t)) := by
  cases t <;> rfl

theorem stop_side (e : U.G.E) (j : ℕ) :
    (U.stop R e j).1 = Scheme.side U.G e (Detour.Switch.side (terminalWidth Δ Y) j) := by
  have h (x : Detour.Hub (Site U.G.V (h - a) × Fin Y) (terminalWidth Δ Y)) :
      (Schedule.splitHost R a h _ (R.hub x)).1 = (Detour.owner x).1.1 := by cases x <;> rfl
  unfold stop
  rw [h, U.switch.path_owner]
  cases Detour.Switch.side (terminalWidth Δ Y) j <;> rfl

end Unification.OmegaNetworks.Assembly.History.Reset.Setup
end

/-! # Uniqueness of raw supply names at a fixed host -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset.Setup

open Packing Coloring
open scoped Classical
variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' c : ℝ}
  (U : Setup S h u a Δ D Y w B') (R : Rotor F Y w)

theorem end_inj_at {e f : U.G.E} {t : Bool} (hz : Scheme.side U.G e t = Scheme.side U.G f t)
    (hk : endName U.post e t = endName U.post f t) : e = f := by
  obtain ⟨hi, hj⟩ := Prod.mk.inj (Encodable.encode_injective hk)
  exact U.post.stub_unique U.hu _ _ t hz ((cellIndex h).injective hi) (Prod.mk.inj hj).1

variable [NeZero Y] [NeZero w] (fit : U.Fits R c)

private def category : RawId R h → Option (Schedule.Address h) ⊕ Unit
  | .path x .. | .layer x .. => .inl (some x)
  | .direct _ => .inl none
  | .detour .. => .inr ()

private theorem local_category (x : Site U.G.V h) (b : U.delivery.LocalWires R x) :
    category R (U.localKey R x b) = .inl (some x.2) := by
  rcases b with b|b|b <;> rfl

theorem localKey_injective (x : Site U.G.V h) : Function.Injective (U.localKey R x) := by
  have he := endName_inj U.post U.hu U.Z x
  rintro (⟨j, e⟩|⟨j, e⟩|⟨j, e⟩) (⟨k, f⟩|⟨k, f⟩|⟨k, f⟩) hk <;>
    simp [localKey] at hk
  · rw [Fin.ext hk.1, he hk.2]
  · rw [hk.2, Fin.ext hk.1]
  · rw [Fin.ext hk.1, he hk.2]

/-- Together with the endpoint flag the local name distinguishes
all incident wires, including both ends of loops. -/
theorem raw_inj {e f : U.Raw R} {t : Bool}
    (hv : (U.rawPlace R fit e t).2.1 = (U.rawPlace R fit f t).2.1)
    (he : U.rawKey R e t = U.rawKey R f t) : e = f := by
  have hc := congrArg (category R) he
  rcases e with (⟨x, e⟩|e)|⟨i, e⟩ <;> rcases f with (⟨y, f⟩|f)|⟨j, f⟩ <;>
    simp only [rawKey, local_category] at hc <;> try {simp [category] at hc; done}
  · rw [local_place, local_place] at hv
    have hxy : x = y := Prod.ext hv (Option.some.inj (Sum.inl.inj hc))
    subst y
    rw [U.localKey_injective R x he]
  · rw [direct_place, direct_place] at hv
    have : e = f := Subtype.ext (U.end_inj_at hv (RawId.direct.inj he))
    rw [this]
  · obtain ⟨h, h'⟩ := RawId.detour.inj he
    have heq := Fin.ext h
    subst j
    simp only [detour_place, stop_side] at hv
    have : e = f := Subtype.ext (U.end_inj_at hv h')
    rw [this]

end Unification.OmegaNetworks.Assembly.History.Reset.Setup
end

/-! # Matching an old unit and the terminals at both ends -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset.Setup

open Packing
open scoped Classical
variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' : ℝ}
  {U V : Setup S h u a Δ D Y w B'} {Q : Relation U V} {σ : Cell a} {k n : ℕ}
  {e : U.G.E} {f : V.G.E}

structure UnitPair (Q : Relation U V) (σ : Cell a) (k : ℕ) (e : U.G.E) (f : V.G.E) : Prop where
  ix : U.G.ix e = V.G.ix f
  stub : ∀ b, U.post.stub e b = V.post.stub f b
  hosts : ∀ b, Q k (Scheme.side U.G e b) (Scheme.side V.G f b)
  group : U.Z.group (U.G.ix e) = σ
  good : U.Z.good e ↔ V.Z.good f

theorem Region.unit_pair (p : Region U V σ Q n) (hk : k + (h - a) + 2 ≤ n)
    (e : U.G.E) (b : Bool) (z : V.G.V) (hg : U.Z.group (U.G.ix e) = σ)
    (hr : Q k (Scheme.side U.G e b) z) :
    ∃ f, Scheme.side V.G f b = z ∧ UnitPair Q σ (k + 1) e f := by
  obtain ⟨f, hs, he, ho⟩ := p.fwd.hits _ _ _ hr (by omega) e b hg rfl
  have ht : Q k (Scheme.side U.G e b) (Scheme.side V.G f b) := hs ▸ hr
  refine ⟨f, hs, he.ix, he.stub, ?_, hg, p.toSurvey.good hk he.ix ht ho hg⟩
  intro t
  by_cases h : t = b
  · subst t; exact p.widen (by omega) ht
  · have h' : t = !b := by cases b <;> cases t <;> first | rfl | contradiction
    rwa [h']

theorem point_eq (U : Setup S h u a Δ D Y w B') (e : U.G.E) (t : Bool) :
    (demands U.G).point e t = (Scheme.side U.G e t, U.G.ix e) :=
  Prod.ext (point_side ..) rfl

namespace UnitPair
variable (r : UnitPair Q σ k e f) (p : Region U V σ Q n) (hk : k + (h - a) + 2 ≤ n)

include p r in
theorem group' : V.Z.group (V.G.ix f) = σ := by rw [← r.ix, ← p.fwd.group, r.group]

include r in
theorem name (b : Bool) : endName U.post e b = endName V.post f b := by
  rw [endName, endName, r.ix, r.stub]

include p hk r in
theorem related (b : Bool) :
    Related U V (Scheme.side U.G e b) (Scheme.side V.G f b) b e f :=
  ⟨r.ix, r.stub, p.labels (by omega) (r.hosts b) (p.widen (by omega) (r.hosts (!b)))⟩

include p hk r in
theorem leaf (b : Bool) :
    (U.Z.leaf ((demands U.G).point e b)).2 = (V.Z.leaf ((demands V.G).point f b)).2 := by
  rw [point_eq, point_eq, ← r.ix]
  exact p.toSurvey.leaf (by omega) (r.hosts b) r.group

variable [NeZero Y] [NeZero w]

include p hk r in
theorem terminal (b : Bool) :
    U.delivery.terminal ((demands U.G).point e b) =
      V.delivery.terminal ((demands V.G).point f b) := by
  rw [point_eq, point_eq, ← r.ix]
  exact (p.toSurvey.agree hk (r.hosts b)).terminal _ r.group

include p hk r in
theorem drop (b : Bool) : (U.endTerm e b).1.2 = (V.endTerm f b).1.2 :=
  congrArg (fun x => (Site.drop a ((), x)).2) (r.leaf p hk b)

end UnitPair

variable [NeZero Y] [NeZero w]

theorem endTerm_host (U : Setup S h u a Δ D Y w B') (e : U.G.E) (b : Bool) :
    (U.endTerm e b).1.1 = Scheme.side U.G e b := point_side e b

private theorem output_plug {x : Site U.G.V h}
    (t : GoodEnd U.Z.leaf (demands U.G).point U.Z.good x) :
    U.delivery.outputAt x t = (U.delivery.plug t.val.1 t.val.2).2 := by
  obtain ⟨⟨j, b⟩, rfl⟩ := t
  rfl

theorem UnitPair.plug (r : UnitPair Q σ k e f) (p : Region U V σ Q n) (hk : k + (h - a) + 2 ≤ n)
    (he : U.Z.good e) (hf : V.Z.good f) (b : Bool) :
    (U.delivery.plug ⟨e, he⟩ b).2 = (V.delivery.plug ⟨f, hf⟩ b).2 := by
  let v := Scheme.side U.G e b
  let z := Scheme.side V.G f b
  let x := (U.Z.leaf ((demands U.G).point e b)).2
  have h₁ : U.Z.leaf ((demands U.G).point e b) = (v, x) := Prod.ext (point_side ..) rfl
  have h₂ : V.Z.leaf ((demands V.G).point f b) = (z, x) :=
    Prod.ext (point_side ..) (r.leaf p hk b).symm
  let i : U.End v x := ⟨(⟨e, he⟩, b), h₁⟩
  let j : V.End z x := ⟨(⟨f, hf⟩, b), h₂⟩
  have hx : Site.group a (v, x) = σ := (U.end_group v x i).symm.trans r.group
  have hh := (p.toSurvey.agree hk (r.hosts b)).output hx (q := i) (q' := j) rfl (r.related p hk b)
  change U.delivery.outputAt _ i = V.delivery.outputAt _ j at hh
  rwa [output_plug, output_plug] at hh

end Unification.OmegaNetworks.Assembly.History.Reset.Setup
end

/-! # Correspondence of rotor paths and layers within one leaf -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset.Setup

open Packing
open scoped Classical
variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' : ℝ}
  [NeZero Y] [NeZero w] {U V : Setup S h u a Δ D Y w B'} {σ : Cell a}
  {v : U.G.V} {z : V.G.V} {x : Schedule.Address h}

theorem Agree.input (c : Agree U V σ v z) (hx : Site.group a (v, x) = σ)
    {q : U.End v x} {q' : V.End z x} (hi : U.G.ix q.val.1.val = V.G.ix q'.val.1.val) :
    U.delivery.inputAt (v, x) q = V.delivery.inputAt (z, x) q' := by
  unfold Delivery.inputAt
  rw [point_eq, point_eq, U.end_root, V.end_root, ← hi]
  exact c.terminal _ ((U.end_group v x q).trans hx)

def localSupply (U : Setup S h u a Δ D Y w B') (R : Rotor F Y w) (x : Site U.G.V h) :=
  R.supply (U.delivery.inputAt x) (U.delivery.outputAt x) (U.delivery.lane x)

theorem Agree.local_wire (c : Agree U V σ v z) (hx : Site.group a (v, x) = σ)
    (R : Rotor F Y w) (e : U.delivery.LocalWires R (v, x)) :
    ∃ f : V.delivery.LocalWires R (z, x),
      U.localKey R (v, x) e = V.localKey R (z, x) f ∧
      U.localSupply R (v, x) e = V.localSupply R (z, x) f := by
  have matchEnd (q : U.End v x) : ∃ q' : V.End z x,
      endName U.post q.val.1.val q.val.2 = endName V.post q'.val.1.val q'.val.2 ∧
      (U.delivery.lane (v, x) q).2 = (V.delivery.lane (z, x) q').2 ∧
      U.delivery.inputAt (v, x) q = V.delivery.inputAt (z, x) q' ∧
      U.delivery.outputAt (v, x) q = V.delivery.outputAt (z, x) q' := by
    obtain ⟨q', ht, hr⟩ := c.end_map hx q
    refine ⟨q', ?_, (Prod.mk.inj (c.lane hx ht hr)).2, c.input hx hr.ix, c.output hx ht hr⟩
    rw [← ht, hr.name]
  rcases e with ⟨i, q⟩ | ⟨i, q⟩ | ⟨i, q⟩
  · obtain ⟨p, hn, hl, hi, _⟩ := matchEnd q
    refine ⟨.inl (i, p), ?_, ?_⟩
    · simp only [localKey, hn]
    · simp only [localSupply, Rotor.supply, Sum.elim_inl, Rotor.pathEdge, hi, hl]
  · refine ⟨.inr (.inl ⟨i.cast (c.layers hx), q⟩), rfl, rfl⟩
  · obtain ⟨p, hn, hl, _, ho⟩ := matchEnd q
    refine ⟨.inr (.inr (i, p)), ?_, ?_⟩
    · simp only [localKey, hn]
    · simp only [localSupply, Rotor.supply, Sum.elim_inr, Rotor.pathEdge, ho, hl]

end Unification.OmegaNetworks.Assembly.History.Reset.Setup
end

/-! # Matching pins and stops on the two arms of a detour -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset.Setup

open Packing
open scoped Classical
variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' : ℝ}
  {U V : Setup S h u a Δ D Y w B'} {Q : Relation U V} {σ : Cell a} {k n : ℕ}
  {e : U.G.E} {f : V.G.E}

theorem Region.neighbors (p : Region U V σ Q n) (hk : k < n)
    {v : U.G.V} {z : V.G.V} (hr : Q k v z) : U.chart.Maps V.chart v z := by
  intro x hx
  obtain ⟨c, hc, _, hl, _⟩ := p.fwd.siblings _ _ _ hr hk ⟨(v, x), hx⟩ false rfl
  exact ⟨unitEnds c true, hc ▸ Chart.partner_mem V.G.cs c false, hl⟩

abbrev Terminal (U : Setup S h u a Δ D Y w B') := Site U.G.V (h - a) × Fin Y

def tipKey (x : U.Terminal) := (x.1.2, x.2)

theorem Region.pins_eq (p : Region U V σ Q n) (hk : k < n)
    {x y : U.Terminal} {x' y' : V.Terminal} (hxy : y ∈ terminalNear U.G.C Δ Y x)
    (hxy' : y' ∈ terminalNear V.G.C Δ Y x')
    (hx : Q k x.1.1 x'.1.1) (hy : Q n y.1.1 y'.1.1)
    (h₁ : tipKey x = tipKey x') (h₂ : tipKey y = tipKey y') :
    U.pins x ⟨y, hxy⟩ = V.pins x' ⟨y', hxy'⟩ := by
  rcases x with ⟨⟨v, a⟩, j⟩
  rcases x' with ⟨⟨v', b⟩, j'⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₁
  exact U.chart.treePin_eq V.chart (p.neighbors hk hx) (p.symm.neighbors hk hx)
    U.hΔ U.deg V.deg _ _ _ _ (Prod.ext (p.labels hk hx hy) h₂)

variable [NeZero Y] [NeZero w] (r : UnitPair Q σ k e f) (p : Region U V σ Q n)
  (hk : k + (h - a) + 2 ≤ n)

include r p hk in
theorem UnitPair.tip (t : Bool) : tipKey (U.endTerm e t) = tipKey (V.endTerm f t) :=
  Prod.ext (r.drop p hk t) (r.terminal p hk t)

def pinAt (U : Setup S h u a Δ D Y w B') (e : U.G.E) (b : Bool) :=
  U.pins (U.endTerm e b) ⟨U.endTerm e (!b), by
    cases b
    · exact U.reaches e
    · exact U.switch.sym _ _ (U.reaches e)⟩

include r p hk in
theorem UnitPair.pin (b : Bool) : U.pinAt e b = V.pinAt f b := by
  unfold pinAt
  apply p.pins_eq (k := k) (by omega)
  · rw [endTerm_host, endTerm_host]; exact r.hosts b
  · rw [endTerm_host, endTerm_host]; exact p.widen (by omega) (r.hosts (!b))
  · exact r.tip p hk b
  · exact r.tip p hk (!b)

variable (R : Rotor F Y w)
local notation "L" => terminalWidth Δ Y
local notation "m" => Nat.clog 2 L

private def arm (x : Schedule.Address (h - a) × Fin Y) (pin : Fin L) (k : ℕ) : Coord R h a Δ :=
  if k ≤ m then .inr (x, Tree.climb pin k) else .inl (x.1, R.root false x.2)

private theorem stop_coord (U : Setup S h u a Δ D Y w B') (e : U.G.E) (j : ℕ) :
    (U.stop R e j).2 =
      if j ≤ m + 1 then arm R (tipKey (U.endTerm e false)) (U.pinAt e false) (m + 1 - j)
      else arm R (tipKey (U.endTerm e true)) (U.pinAt e true) (j - (m + 2)) := by
  have aux (x : U.Terminal) (i : Fin L) (t : ℕ) :
      (Schedule.splitHost R a h L (R.hub (if t ≤ m then .inr (x, Tree.climb i t) else .inl x))).2 =
        arm R (tipKey x) i t := by unfold arm; split <;> rfl
  unfold stop Detour.Switch.path
  split
  · exact aux _ _ _
  · exact aux _ _ _

include r p hk in
theorem UnitPair.stop (j : ℕ) : (U.stop R e j).2 = (V.stop R f j).2 := by
  simp only [stop_coord, r.tip p hk, r.pin p hk]

end Unification.OmegaNetworks.Assembly.History.Reset.Setup
end

/-! # Comparing bit assignments at a reset station -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset.Setup
open Packing
open scoped Classical
variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' c : ℝ}
  [NeZero Y] [NeZero w] (U V : Setup S h u a Δ D Y w B') (R : Rotor F Y w)
  (fit : U.Fits R c) (fit' : V.Fits R c)

abbrev Value := (U.G.E × Bool) ⊕ U.Raw R → Bool

def oldPlace (e : U.G.E) (t : Bool) :=
  U.place R fit ((U.result R fit).owner ((demands U.G).point e t))

def valueAt (σ : Cell a) (v : U.G.V) (loc : Coord R h a Δ) (x : U.Value R) :=
  (U.result R fit).rule.entry () ((U.place R fit).symm (σ, v, loc))
    (fun i => x (.inl (i, false))) (fun i => x (.inl (i, true))) (x ∘ Sum.inr)

theorem old_place (e : U.G.E) (t : Bool) :
    let x := U.Z.leaf ((demands U.G).point e t)
    U.oldPlace R fit e t = (U.Z.group (U.G.ix e), Scheme.side U.G e t,
      .inl ((x.drop a).2, R.root false (U.delivery.terminal ((demands U.G).point e t)))) := by
  rw [← point_side]
  rfl

variable {U V}
structure Alignment (σ : Cell a) (v : U.G.V) (z : V.G.V) (loc : Coord R h a Δ)
    (x : U.Value R) (y : V.Value R) : Prop where
  old : ∀ i j t, U.oldPlace R fit i t = (σ, v, loc) → V.oldPlace R fit' j t = (σ, z, loc) →
    endName U.post i t = endName V.post j t → x (.inl (i, t)) = y (.inl (j, t))
  wire : ∀ i j t, U.rawPlace R fit i t = (σ, v, loc) → V.rawPlace R fit' j t = (σ, z, loc) →
    U.rawKey R i t = V.rawKey R j t → x (.inr i) = y (.inr j)

variable {R fit fit'} {σ : Cell a} {v : U.G.V} {z : V.G.V} {loc : Coord R h a Δ}
  {x : U.Value R} {y : V.Value R}

theorem Alignment.symm (e : Alignment R fit fit' σ v z loc x y) :
    Alignment R fit' fit σ z v loc y x :=
  ⟨fun i j t h h' he => (e.old j i t h' h he.symm).symm,
    fun i j t h h' he => (e.wire j i t h' h he.symm).symm⟩

end Unification.OmegaNetworks.Assembly.History.Reset.Setup
end

/-!
# Separating the programmed rotor from the exceptional contacts

A site receives a product from the rotor stations mapped there.
For each exceptional path, consecutive bits must agree whenever
the path passes through this site.
-/

noncomputable section
namespace Unification.OmegaNetworks.Spectral.Packet.Rule
open scoped Classical
open Finset

variable {F S E T : Type} [Field F] [Fintype S] [Fintype E] [Fintype T] {n : ℕ}

def through (x y : E → Bool) (z : Fin n × E → Bool) (i : Fin (n + 1)) (e : E) : Prop :=
  Fin.cons (α := fun _ => E → Bool) x (Function.curry z) i e =
    Fin.snoc (α := fun _ => E → Bool) (Function.curry z) y i e

theorem path_place (D : ℕ → E → S) (g : S → T) (v : T)
    (x y : E → Bool) (z : Fin n × E → Bool) :
    ((Rule.path F D n).place g).entry () v x y z =
      if ∀ (i : Fin (n + 1)) e, g (D i.val e) = v → through x y z i e then 1 else 0 := by
  change (∏ w ∈ univ.filter (fun w => g w = v), (Rule.path F D n).entry () w x y z) = _
  simp only [path_entry, prod_ite_zero, prod_const_one, mem_filter, mem_univ, true_and]
  congr! 1
  constructor
  · exact fun h i e he => h _ he i e rfl
  · rintro h w hw i e rfl; exact h i e hw

end Unification.OmegaNetworks.Spectral.Packet.Rule

namespace Unification.OmegaNetworks.Assembly.History.Reset.Setup
open Packing Spectral.Packet Finset
open scoped Classical
variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' c : ℝ}
  [NeZero Y] [NeZero w] (U : Setup S h u a Δ D Y w B') (R : Rotor F Y w) (fit : U.Fits R c)
  (σ : Cell a) (v : U.G.V) (loc : Coord R h a Δ) (x : U.Value R)

local notation "L" => terminalWidth Δ Y

def rotorWeight (t : Site U.G.V h × R.Hardware) :=
  (U.delivery.deployRule R).entry () t (fun e => x (.inl (e.val, false)))
    (fun e => x (.inl (e.val, true))) (fun i => x (.inr (.inl i)))

def joins (i : Fin (Detour.steps L + 1)) (e : U.Z.Exceptional) :=
  Rule.through (fun e => x (.inl (e.val, false))) (fun e => x (.inl (e.val, true)))
    (fun j => x (.inr (.inr j))) i e

def detours : Prop :=
  ∀ (i : Fin (Detour.steps L + 1)) (e : U.Z.Exceptional),
    (U.Z.group (U.G.ix e.val), U.stop R e.val i.val) = (σ, v, loc) → U.joins R x i e

def selected (q : Schedule.Address h) (t : R.Hardware) : Prop :=
  Site.group a ((), q) = σ ∧ Sum.inl ((Site.drop a ((), q)).2, t) = loc

def mainValue :=
  ∏ q : Schedule.Address h, ∏ t : R.Hardware,
    if selected R σ loc q t then U.rotorWeight R x ((v, q), t) else 1

private theorem main_eq :
    (∏ t ∈ univ.filter (fun t => Schedule.mainPlace R t = (U.place R fit).symm (σ, v, loc)),
      U.rotorWeight R x t) = U.mainValue R σ v loc x := by
  have he (z : U.G.V) (q : Schedule.Address h) (t : R.Hardware) :
      Schedule.mainPlace R ((z, q), t) = (U.place R fit).symm (σ, v, loc) ↔
        z = v ∧ selected R σ loc q t := by
    refine (U.place R fit).eq_symm_apply.trans ?_
    change (Site.group a ((), q), z, Sum.inl ((Site.drop a ((), q)).2, t)) = (σ, v, loc) ↔ _
    simp only [Prod.mk.injEq, selected, and_left_comm]
  rw [prod_filter, Fintype.prod_prod_type, Fintype.prod_prod_type]
  simp only [he, ite_and, prod_ite_irrel, prod_const_one, prod_ite_eq', mem_univ, ite_true, mainValue]

private def treeWalk (i : ℕ) (e : U.Z.Exceptional) :=
  (U.Z.group (U.G.ix e.val), U.switch.path (U.reaches e.val) i)

private theorem detour_eq :
    ((Rule.path F U.treeWalk (Detour.steps L)).place (Schedule.treePlace R)).entry ()
      ((U.place R fit).symm (σ, v, loc)) (fun e => x (.inl (e.val, false)))
      (fun e => x (.inl (e.val, true))) (fun j => x (.inr (.inr j))) =
      if U.detours R σ v loc x then 1 else 0 := by
  have he (i : ℕ) (e : U.Z.Exceptional) :
      Schedule.treePlace R (U.treeWalk i e) = (U.place R fit).symm (σ, v, loc) ↔
        (U.Z.group (U.G.ix e.val), U.stop R e.val i) = (σ, v, loc) :=
    (U.place R fit).eq_symm_apply
  refine (Rule.path_place U.treeWalk (Schedule.treePlace R) _ _ _ _).trans ?_
  congr! 1
  simp only [he, detours, joins]

theorem value_eq :
    U.valueAt R fit σ v loc x = U.mainValue R σ v loc x * if U.detours R σ v loc x then 1 else 0 := by
  rw [← U.main_eq R fit, ← U.detour_eq R fit]
  rfl

end Unification.OmegaNetworks.Assembly.History.Reset.Setup
end
