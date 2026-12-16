-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local tensor and price definitions.
import Unification.OmegaNetworks.PriceInitial

open Unification.OmegaNetworks.Compression.Rounds

/-!
# Ordering initial data by local keys

Station numbers only need to distinguish one occupied cell, and host
numbers one closed neighborhood. A packet is then identified by its
two endpoint keys and its quotient index in the parallel bundle.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Input

open Finset Sphere Packing
open scoped Classical
variable {F : Type} {x y : Wire} {h D T r g : ℕ} {W : ℝ}
  (P : Input F x y h D T r g W)

structure LocalRanks : Prop where
  supplied : P.ranks.isSome
  stations : ∀ a b, P.place a = P.place b → P.stationRank a = P.stationRank b → a = b
  hosts : ∀ u, Set.InjOn P.hostRank (insert u (P.adj u) : Finset P.V)

def atHost (c : P.Occupied) (v : P.diagram.V) :=
  (P.place v).2 = c.val.2 ∧ (P.place v).1 ∈ insert c.val.1 (P.adj c.val.1)

def incidentPacket (c : P.Occupied) (e : P.Edges) :=
  P.grid.cell (P.grid.src e) = c ∨ P.grid.cell (P.grid.dst e) = c

theorem endpoints_atHost (hr : 0 < r) (c : P.Occupied) (e : P.Edges) (he : P.incidentPacket c e) :
    P.atHost c (P.grid.src e) ∧ P.atHost c (P.grid.dst e) := by
  obtain ⟨block, edge⟩ := P.contact hr e
  rcases he with h|h
  · have h' : P.place (P.grid.src e) = c.val := congrArg Subtype.val h
    rw [h'] at edge block
    simp only [atHost, h', mem_insert]
    exact ⟨⟨True.intro, .inl True.intro⟩, block, edge⟩
  · have h' : P.place (P.grid.dst e) = c.val := congrArg Subtype.val h
    rw [h'] at edge block
    simp only [atHost, h', mem_insert]
    exact ⟨⟨block.symm, edge.imp Eq.symm (P.sym _ _)⟩, True.intro, .inl True.intro⟩

variable {P}

theorem LocalRanks.node (H : P.LocalRanks) {c : P.Occupied} {a b : P.diagram.V}
    (ha : P.atHost c a) (hb : P.atHost c b) (he : P.nodeRank a = P.nodeRank b) : a = b := by
  obtain ⟨h₁, h₂⟩ := Nat.pair_eq_pair.mp he
  exact H.stations a b (Prod.ext (H.hosts _ ha.2 hb.2 h₁) (ha.1.trans hb.1.symm)) h₂

theorem LocalRanks.station (H : P.LocalRanks) (c : P.Occupied) :
    Set.InjOn P.grid.stationRank (P.grid.stations c) := by
  intro a ha b hb h
  simp only [Grid.stations, mem_coe, mem_filter, mem_univ, true_and] at ha hb
  exact H.stations a b (congrArg Subtype.val (ha.trans hb.symm)) h

variable (P)

private def first (hr : 0 < r) (e : P.Edges) := P.packets.bits.symm (e, ⟨0, hr⟩)

private theorem first_eq (hr : 0 < r) (e : P.Edges) : (P.packets.bits (P.first hr e)).1 = e :=
  congrArg Prod.fst (P.packets.bits.apply_symm_apply _)

theorem packetRank_eq (hr : 0 < r) (hs : P.ranks.isSome) (e : P.diagram.E) :
    P.packetRank (P.packets.bits e).1 = Nat.pair (P.nodeRank (P.diagram.source e))
      (Nat.pair (P.nodeRank (P.diagram.target e)) (ordinal P.diagram e / r)) := by
  let u := P.first hr (P.packets.bits e).1
  have hp : (P.packets.bits u).1 = (P.packets.bits e).1 := P.first_eq hr _
  have h₁ : P.diagram.source u = P.diagram.source e := by rw [← P.packets.left, hp, P.packets.left]
  have h₂ : P.diagram.target u = P.diagram.target e := by rw [← P.packets.right, hp, P.packets.right]
  have he := (P.packets_numbered.2 u e h₁ h₂).mp hp
  unfold packetRank
  rw [dite_eq_left (And.intro hs hr)]
  dsimp only
  rw [P.packets.left, P.packets.right, ← he]
  rfl

variable {P}

theorem LocalRanks.packet (H : P.LocalRanks) (hr : 0 < r) (c : P.Occupied) :
    Set.InjOn P.grid.packetRank {e | P.incidentPacket c e} := by
  intro i hi j hj he
  obtain ⟨a, b⟩ := P.endpoints_atHost hr c i hi
  obtain ⟨a', b'⟩ := P.endpoints_atHost hr c j hj
  change P.packetRank i = P.packetRank j at he
  unfold packetRank at he
  simp only [dite_eq_left (And.intro H.supplied hr), Nat.pair_eq_pair] at he
  have hs := H.node a a' he.1
  have ht := H.node b b' he.2.1
  let u := P.first hr i
  let v := P.first hr j
  have h₁ : P.diagram.source u = P.diagram.source v := by
    rw [← P.packets.left u, ← P.packets.left v, P.first_eq, P.first_eq]
    exact hs
  have h₂ : P.diagram.target u = P.diagram.target v := by
    rw [← P.packets.right u, ← P.packets.right v, P.first_eq, P.first_eq]
    exact ht
  have hh := (P.packets_numbered.2 u v h₁ h₂).mpr he.2.2
  simpa only [u, v, first_eq] using hh

theorem LocalRanks.mark (H : P.LocalRanks) (hr : 0 < r) (c : P.Occupied) (i : P.grid.Index c) :
    Set.InjOn P.grid.packetRank (P.grid.mark c i) :=
  (H.packet hr c).mono (fun _ h => P.grid.touches c i h)

theorem LocalRanks.seam (H : P.LocalRanks) (hr : 0 < r) (c : P.Occupied) :
    Set.InjOn P.grid.seamRank (P.grid.ports c) := by
  let next (v : P.Occupied) := v.val.2 = c.val.2 ∧ v.val.1 ∈ insert c.val.1 (P.adj c.val.1)
  have eq {u v : P.Occupied} (hu : next u) (hv : next v) (h : P.grid.cellRank u = P.grid.cellRank v) :
      u = v := Subtype.ext (Prod.ext (H.hosts _ hu.2 hv.2 h) (hu.1.trans hv.1.symm))
  have inside (i : P.grid.Seam) (hi : i ∈ P.grid.ports c) : next i.val.1 ∧ next i.val.2 := by
    obtain ⟨e, he, he'⟩ := i.property.2
    simp only [Grid.ports, mem_filter, mem_univ, true_and, ← he, ← he'] at hi
    rw [← he, ← he']
    exact P.endpoints_atHost hr c e hi
  intro i hi j hj e
  obtain ⟨a, b⟩ := inside i hi
  obtain ⟨a', b'⟩ := inside j hj
  obtain ⟨e, e'⟩ := Nat.pair_eq_pair.mp e
  exact Subtype.ext (Prod.ext (eq a a' e) (eq b b' e'))

end Unification.OmegaNetworks.Compression.Rounds.Input

namespace Unification.OmegaNetworks.Compression.Sphere.Grid
open Finset
open scoped Classical
theorem number_idxOf {A : Type} {s : Finset A} {f : A → ℕ} (hf : Set.InjOn f s) (x : s) :
    ((number f s).symm x).val = ((s.image f).sort (· ≤ ·)).idxOf (f x.val) := by
  let g i := f (number f s i).val
  have h : (List.ofFn g).Nodup := by rw [number_keys hf]; exact Finset.sort_nodup _ _
  have h' := h.idxOf_getElem ((number f s).symm x).val
    (by simp : ((number f s).symm x).val < (List.ofFn g).length)
  simp only [List.getElem_ofFn] at h'
  rw [← number_keys hf]
  simpa [g] using h'.symm

end Unification.OmegaNetworks.Compression.Sphere.Grid
end

/-! # Reading a parallel bundle using only its endpoint keys and offsets -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Input

open Finset Sphere Packing
open scoped Classical

abbrev Peer := Bool × Option (ℕ × ℕ)
abbrev Line := (ℕ × ℕ) × ℕ

def line (v i : ℕ) (p : Peer) : Option Line :=
  p.2.map fun t => if p.1 then ((t.1, v), t.2) else ((v, t.1), i)

structure StationView (F : Type) where
  table : Table F
  mobile : Bool
  route : List Peer

def StationView.pin {F : Type} (v : StationView F) (i : ℕ) : Peer :=
  v.route[i]?.getD (false, none)

def StationView.line {F : Type} (v : StationView F) (k i : ℕ) := Input.line k i (v.pin i)

def rankEdge (i : Line) := Nat.pair i.1.1 (Nat.pair i.1.2 i.2)

variable {F : Type} {x y : Wire} {h D T r g : ℕ} {W : ℝ} (P : Input F x y h D T r g W)

def inspect (v : P.diagram.V) : StationView F where
  table := P.diagram.table v
  mobile := decide (P.mobile v)
  route := List.ofFn (fun i => ((P.diagram.peer v i).1,
    (P.diagram.peer v i).2.map (Prod.map P.nodeRank id)))

theorem inspect_pin (v : P.diagram.V) (i : Fin (P.diagram.arity v)) :
    (P.inspect v).pin i = ((P.diagram.peer v i).1, (P.diagram.peer v i).2.map (Prod.map P.nodeRank id)) := by
  simp [inspect, StationView.pin]

def wireKey (e : P.diagram.E) : Line :=
  ((P.nodeRank (P.diagram.source e), P.nodeRank (P.diagram.target e)), P.diagram.srcOffset e)

private theorem at_port (v : P.diagram.V) (j : Transcript.Ports (P.diagram.table v)) :
    let G := P.diagram
    let i := Transcript.positions (.pair (G.table v).1 (G.table v).2.1) j
    (P.inspect v).line (P.nodeRank v) i.val =
      (Transcript.wires G v j).elim (fun _ => none) (fun e => some (P.wireKey e)) := by
  intro G i
  unfold StationView.line
  rw [inspect_pin P v i]
  have h : G.peer v i = G.portPeer v j := by simp [Diagram.peer, i]
  rw [h]
  cases j with
  | inl j =>
    cases he : G.src ⟨v, j⟩ with
    | inl a => simp [Diagram.portPeer, Transcript.wires, he, line]
    | inr e =>
      have h : G.src.symm (.inr e) = ⟨v, j⟩ := G.src.symm_apply_eq.mpr he.symm
      simp only [Diagram.portPeer, Transcript.wires, he, line, Sum.map_inr, Sum.elim_inr, Option.map_some,
        Bool.false_eq_true, ↓reduceIte, id_eq]
      unfold wireKey Diagram.source Diagram.srcOffset
      rw [h]
      rfl
  | inr j =>
    cases he : G.dst ⟨v, j⟩ with
    | inl a => simp [Diagram.portPeer, Transcript.wires, he, line]
    | inr e =>
      have h : G.dst.symm (.inr e) = ⟨v, j⟩ := G.dst.symm_apply_eq.mpr he.symm
      simp only [Diagram.portPeer, Transcript.wires, he, line, Sum.map_inr, Sum.elim_inr, Option.map_some,
        ↓reduceIte, id_eq]
      unfold wireKey Diagram.target
      rw [h]
      rfl

theorem inspect_line (v : P.diagram.V) (i : Fin (P.diagram.arity v)) :
    (P.inspect v).line (P.nodeRank v) i =
      (P.diagram.wireAt v i).elim (fun _ => none) (fun e => some (P.wireKey e)) := by
  let a := Transcript.positions (.pair (P.diagram.table v).1 (P.diagram.table v).2.1)
  have h := P.at_port v (a.symm i)
  dsimp only at h
  rw [show Transcript.positions (.pair (P.diagram.table v).1 (P.diagram.table v).2.1) (a.symm i) = i from a.apply_symm_apply i] at h
  exact h

theorem has_slot (v : P.diagram.V) (e : P.diagram.E)
    (he : P.diagram.source e = v ∨ P.diagram.target e = v) :
    ∃ i, P.diagram.wireAt v i = .inr e := by
  have go (z : P.diagram.End) (h : P.diagram.station z = v) (hz : P.diagram.endWire z = .inr e) :
      ∃ i, P.diagram.wireAt v i = .inr e := by
    obtain ⟨⟨w, i⟩, hi⟩ := P.diagram.endAt.surjective z
    rw [← hi, P.diagram.station_endAt] at h
    change w = v at h
    subst w
    exact ⟨i, by rw [Diagram.wireAt_eq, hi, hz]⟩
  exact he.elim (fun h => go (.inl (.inr e)) h rfl) (fun h => go (.inr (.inr e)) h rfl)

def earlier (a b : Option Line) : Prop :=
  ∃ i j, a = some i ∧ b = some j ∧ i.1 = j.1 ∧ i.2 < j.2

def StationView.arity (v : StationView F) := wd v.table.1 + wd v.table.2.1

def StationView.ord (v : StationView F) (k i : ℕ) :=
  (univ.filter (fun j : Fin v.arity => earlier (v.line k j.val) (v.line k i))).card

theorem inspect_ord (H : P.LocalRanks) (hr : 0 < r) (v : P.diagram.V) (i : Fin (P.diagram.arity v))
    {e : P.diagram.E} (he : P.diagram.wireAt v i = .inr e) :
    (P.inspect v).ord (P.nodeRank v) i = ordinal P.diagram e := by
  let earlier' (j : Fin (P.diagram.arity v)) :=
    earlier ((P.inspect v).line (P.nodeRank v) j) ((P.inspect v).line (P.nodeRank v) i)
  let before (f : P.diagram.E) := (P.diagram.source f, P.diagram.target f) =
    (P.diagram.source e, P.diagram.target e) ∧ P.diagram.srcOffset f < P.diagram.srcOffset e
  have inside (t : Fin (P.diagram.arity v)) (f : P.diagram.E) (hf : P.diagram.wireAt v t = .inr f) :
      P.atHost (P.grid.cell v) (P.diagram.source f) ∧ P.atHost (P.grid.cell v) (P.diagram.target f) := by
    have h := P.endpoints_atHost hr (P.grid.cell v) (P.packets.bits f).1
      (by simpa [incidentPacket, grid, P.packets.left, P.packets.right] using
        (P.diagram.wireAt_incident v t hf).imp (congrArg P.grid.cell) (congrArg P.grid.cell))
    simpa only [grid, P.packets.left, P.packets.right] using h
  have iff' (j) : earlier' j ↔ ∃ f, P.diagram.wireAt v j = .inr f ∧ before f := by
    unfold earlier'
    rw [inspect_line, inspect_line, he]
    cases hf : P.diagram.wireAt v j with
    | inl _ => simp [earlier]
    | inr f =>
      have h₁ := inside _ _ he
      have h₂ := inside _ _ hf
      have hk : (P.wireKey f).1 = (P.wireKey e).1 ↔
          (P.diagram.source f, P.diagram.target f) = (P.diagram.source e, P.diagram.target e) := by
        constructor
        · intro h
          exact Prod.ext (H.node h₂.1 h₁.1 (congrArg Prod.fst h)) (H.node h₂.2 h₁.2 (congrArg Prod.snd h))
        · exact fun h => congrArg (Prod.map P.nodeRank P.nodeRank) h
      simp [earlier, before, hk]
      intro _ _; rfl
  change (univ.filter earlier').card = (univ.filter before).card
  let f (j) (h : j ∈ univ.filter earlier') := ((iff' j).mp (mem_filter.mp h).2).choose
  have spec j h : P.diagram.wireAt v j = .inr (f j h) ∧ before (f j h) :=
    ((iff' j).mp (mem_filter.mp h).2).choose_spec
  refine card_bij f (fun j h => mem_filter.mpr ⟨mem_univ _, (spec j h).2⟩) ?_ ?_
  · intro a ha b hb h
    apply P.diagram.wireAt_inj P.loopless
    rw [(spec a ha).1, (spec b hb).1, h]
  · intro z hz
    have h := (mem_filter.mp hz).2
    obtain ⟨j, hj⟩ := P.has_slot v z (by
      obtain ⟨a, b⟩ := Prod.mk.inj h.1
      rw [a, b]; exact P.diagram.wireAt_incident _ _ he)
    have hm : j ∈ univ.filter earlier' := mem_filter.mpr ⟨mem_univ _, (iff' j).mpr ⟨z, hj, h⟩⟩
    exact ⟨j, hm, Sum.inr.inj ((spec j hm).1.symm.trans hj)⟩

end Unification.OmegaNetworks.Compression.Rounds.Input
end

/-! # An explicit initial record of a planted surface -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Input

open Finset Sphere Surface Surface.Local Routing.Private
open scoped Classical
variable {F K B A : Type} [Field F] [Field K] [Algebra K F] {x y : Wire}
  {h D T b d g m n : ℕ} {W ε : ℝ} (P : Input F x y h D T (d * b) g W) (p : P.Kits K m n ε)

def reference (name : P.diagram.V → A) :
    Reference P.Occupied P.grid.Seam A P.Occupied P.grid.Seam P.diagram.V (P.Parameters p) :=
  ⟨.refl _, .refl _, name, P.key p, P.external p, fun _ => rfl⟩

variable (ha : ∀ v, (P.grid.uses v).card ≤ n)

def stationLabel (j : P.diagram.V) : Stage.Label F (d * b) d :=
  fun x y _ a _ => pathLabel (P.grid.uses j).card (P.diagram.table j) (P.path ha j) x y a

private theorem stationLabel_spec (c : P.Occupied) (i : Fin (P.grid.stations c).card) :
    Stage.Describes (P.key p) (P.external p) [] (Template.originalAt p P.tag c i)
      (P.stationLabel ha (P.grid.label c i)) [] := by
  let j := P.grid.label c i
  constructor
  · change ∅ = (P.tag (n := n) c (.inl j)).reads
    by_cases hm : P.mobile j <;> simp [tag, hm]
  · intro x a _
    change (P.grid.template K P.weight c).stationWeight x.1 i a =
      pathLabel (P.grid.uses j).card (P.diagram.table j) (P.path ha j)
        (P.external p (P.tag (n := n) c (.inl j)).name x).1
        (P.external p (P.tag (n := n) c (.inl j)).name x).2 a.val
    rw [external_original]
    exact P.pathLabel_eq ha K c i _ _

variable (name : P.diagram.V → A) (code : P.Occupied → B) (s : P.Occupied → Shape n b d)

def initialCopy (c : P.Occupied) (i : Fin (P.grid.stations c).card) : Entry F (d * b) d B A :=
  let j := P.grid.label c i
  let u := Template.originalAt p P.tag c i
  ⟨u.pos, u.a, 0, u.label.role, u.label.name.map name, [], P.stationLabel ha j⟩

def initialAux (c : P.Occupied) (i : Option (Fin n)) : Entry F (d * b) d B A :=
  match i with
  | none => ⟨(p c).pos (.inr none), 0, 0, .collector, none, [code c], auxLabel (p c).program (s c) none⟩
  | some j => ⟨(p c).pos (.inr (some j)), ((s c).1 j).val, ((s c).2 j).val, .residue, none, [code c],
      auxLabel (p c).program (s c) (some j)⟩

def originRecord : Record F (d * b) d P.Occupied P.grid.Seam B A where
  rows c := P.initialAux p code s c none ::
    (List.ofFn (fun i => P.initialAux p code s c (some i)) ++ List.ofFn (P.initialCopy p ha name c))
  ports := (P.plant p s).ports
  level := (P.plant p s).scene.level
  footprint c := {code c}

private theorem rel_ofFn {α β : Type} {R : α → β → Prop} {n : ℕ} {f : Fin n → α} {g : Fin n → β}
    (h : ∀ i, R (f i) (g i)) : List.Forall₂ R (List.ofFn f) (List.ofFn g) := by
  simp only [List.forall₂_iff_get, List.length_ofFn, List.get_ofFn, true_and]
  exact fun i _ _ => h ⟨i, by assumption⟩

theorem matches_origin (β : P.Occupied ⊕ ℕ → B) (hb : ∀ c, β (.inl c) = code c) :
    Matches (P.reference p name).world β (P.plant p s) (P.originRecord p ha name code s) := by
  let R := (P.reference p name).world
  let G := P.originRecord p ha name code s
  refine ⟨fun v => ?_, fun v => ?_, fun _ => rfl, fun v => ?_, fun v j hj => ?_⟩
  · change List.Forall₂ (Represents R β []) ((P.plant p s).scene.cell v).stations (G.rows v)
    rw [plant_stations]
    refine .cons ?_ (List.rel_append (rel_ofFn fun i => ?_) (rel_ofFn fun i => ?_))
    · exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun j hj => by
          change j ∈ {Sum.inl v} at hj; rw [mem_singleton.mp hj]; trivial,
        [.inl v], by simp [hb, initialAux], P.collector_label p s v⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun j hj => by
          change j ∈ {Sum.inl v} at hj; rw [mem_singleton.mp hj]; trivial,
        [.inl v], by simp [hb, initialAux], P.auxiliary_label p s v i⟩
    · have e := P.stationLabel_spec p ha v i
      refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, [], rfl, e⟩
      · change (P.tag (n := n) v (.inl (P.grid.label v i))).role ≠ .collector →
          (P.tag (n := n) v (.inl (P.grid.label v i))).name = none
        by_cases h : P.mobile (P.grid.label v i) <;> simp [tag, h]
      · intro j hj
        rw [← e.1] at hj
        simp at hj
  · change (P.plant p s).ports v = ((P.plant p s).ports v).map id
    rw [List.map_id]
  · change ({.inl v} : Finset _).image β = {code v}
    rw [image_singleton, hb]
  · change j ∈ {Sum.inl v} at hj
    rw [mem_singleton.mp hj]; trivial

end Unification.OmegaNetworks.Compression.Rounds.Input
end

/-! # Recovering packet names and station labels from a local port sequence -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Input

open Finset Sphere Packing
open scoped Classical
variable {F : Type} {x y : Wire} {h D T r g n : ℕ} {W : ℝ}
  (P : Input F x y h D T r g W)

def StationView.address (s : StationView F) (r k i : ℕ) : Option (ℕ × ℕ) :=
  (s.line k i).map fun p => (rankEdge (p.1, s.ord k i / r), s.ord k i % r)

def StationView.packets (s : StationView F) (r k : ℕ) : Finset ℕ :=
  ((List.finRange s.arity).filterMap fun i => (s.address r k i.val).map Prod.fst).toFinset

def StationView.step (s : StationView F) (r k n i : ℕ) : PathStep n r :=
  ((s.pin i).1, (s.address r k i).bind fun p =>
    let j := ((s.packets r k).sort (· ≤ ·)).idxOf p.1
    if h : j < n ∧ p.2 < r then some (⟨j, h.1⟩, ⟨p.2, h.2⟩) else none)

variable (H : P.LocalRanks) (hr : 0 < r) (v : P.diagram.V)
include H hr

theorem inspect_address (i : Fin (P.diagram.arity v)) :
    (P.inspect v).address r (P.nodeRank v) i =
      (P.diagram.wireAt v i).elim (fun _ => none)
        (fun e => some (P.packetRank (P.packets.bits e).1, (P.packets.bits e).2.val)) := by
  unfold StationView.address
  rw [inspect_line]
  cases he : P.diagram.wireAt v i with
  | inl _ => rfl
  | inr e =>
    simp only [Sum.elim_inr, Option.map_some, P.inspect_ord H hr _ _ he,
      P.packets_numbered.1, P.packetRank_eq hr H.supplied, rankEdge, wireKey]

theorem inspect_packets :
    (P.inspect v).packets r (P.nodeRank v) = (P.grid.uses v).image P.packetRank := by
  ext k
  simp only [StationView.packets, List.mem_toFinset, List.mem_filterMap, List.mem_finRange, true_and, mem_image]
  constructor
  · rintro ⟨i, hi⟩
    change Fin (P.diagram.arity v) at i
    rw [P.inspect_address H hr v i] at hi
    cases he : P.diagram.wireAt v i with
    | inl x => simp [he] at hi
    | inr e =>
      exact ⟨_, P.packet_mem v i he, by simpa [he] using hi⟩
  · rintro ⟨p, hp, rfl⟩
    let e := P.packets.bits.symm (p, ⟨0, hr⟩)
    have he : (P.packets.bits e).1 = p := congrArg Prod.fst (P.packets.bits.apply_symm_apply _)
    obtain ⟨i, hi⟩ := P.has_slot v e (by
      rw [← P.packets.left, ← P.packets.right, he]
      exact (mem_filter.mp hp).2)
    exact ⟨i, by rw [P.inspect_address H hr, hi, Sum.elim_inr, Option.map_some, he]⟩

theorem LocalRanks.uses : Set.InjOn P.packetRank (P.grid.uses v) := by
  apply (H.packet hr (P.grid.cell v)).mono
  intro i hi
  exact ((mem_filter.mp hi).2).imp (congrArg P.grid.cell) (congrArg P.grid.cell)

theorem inspect_step (ha : ∀ v, (P.grid.uses v).card ≤ n) (i : Fin (P.diagram.arity v)) :
    (P.inspect v).step r (P.nodeRank v) n i = P.path ha v i := by
  unfold StationView.step
  simp only [inspect_pin, inspect_address P H hr, inspect_packets P H hr]
  cases he : P.diagram.wireAt v i with
  | inl _ => rw [P.path_exterior _ _ _ he]; rfl
  | inr e =>
    rw [P.path_internal _ _ _ he]
    have key := Grid.number_idxOf (H.uses P hr v) ⟨_, P.packet_mem v i he⟩
    have bound := ((Grid.number P.packetRank (P.grid.uses v)).symm ⟨_, P.packet_mem v i he⟩).isLt
    simp only [Sum.elim_inr, Option.bind_some, ← key, dite_eq_left (And.intro (bound.trans_le (ha v))
      (P.packets.bits e).2.isLt)]
    rfl

omit H hr
variable [Field F]

def StationView.label (s : StationView F) (r t n k : ℕ) : Surface.Stage.Label F r t :=
  fun x y _ a _ => pathLabel (s.packets r k).card s.table (fun i => s.step r k n i.val) x y a

theorem inspect_label {b d : ℕ} (P : Input F x y h D T (d * b) g W)
    (H : P.LocalRanks) (hr : 0 < d * b) (ha : ∀ v, (P.grid.uses v).card ≤ n) (v : P.diagram.V) :
    (P.inspect v).label (d * b) d n (P.nodeRank v) = P.stationLabel ha v := by
  have step : (fun i : Fin (P.diagram.arity v) => (P.inspect v).step (d * b) (P.nodeRank v) n i.val) =
      P.path ha v := funext (P.inspect_step H hr _ ha)
  unfold StationView.label
  rw [P.inspect_packets H hr, card_image_iff.mpr (H.uses P hr v)]
  change (fun x y _ a _ => pathLabel _ (P.diagram.table v)
    (fun i : Fin (P.diagram.arity v) => (P.inspect v).step (d * b) (P.nodeRank v) n i.val) x y a) = _
  rw [step]
  rfl

end Unification.OmegaNetworks.Compression.Rounds.Input
end

/-! # Recovering every seam and its ordered packets from a cell's stations -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Input

open Finset Sphere
open scoped Classical
variable {F : Type} {x y : Wire} {h D T r g : ℕ} {W : ℝ}

structure Seed (F : Type) where
  color : ℕ
  rows : List (ℕ × StationView F)

def Seed.use (s : Seed F) (r : ℕ) (v : ℕ × StationView F) :=
  v.2.packets r (Nat.pair s.color v.1)

def Seed.pool (s : Seed F) (r : ℕ) := s.rows.toFinset.biUnion (s.use r)

def homes (e : ℕ) := (e.unpair.1.unpair.1, e.unpair.2.unpair.1.unpair.1)

def seamKey (e : ℕ) := Nat.pair (homes e).1 (homes e).2

def Seed.seams (s : Seed F) (r : ℕ) :=
  ((s.pool r).filter fun e => (homes e).1 ≠ (homes e).2).image seamKey

def Seed.carry (s : Seed F) (r i : ℕ) := (s.pool r).filter fun e => seamKey e = i

variable (P : Input F x y h D T r g W)

def entry (v : P.diagram.V) := (P.stationRank v, P.inspect v)

def seed (c : P.Occupied) : Seed F :=
  ⟨P.hostRank c.val.1, List.ofFn fun i => P.entry (P.grid.label c i)⟩

theorem seed_rows (c : P.Occupied) : (P.seed c).rows.toFinset = (P.grid.stations c).image P.entry := by
  ext v
  simp only [seed, List.mem_toFinset, List.mem_ofFn, mem_image]
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨_, (Grid.number _ _ i).property, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨(Grid.number P.grid.stationRank _).symm ⟨i, hi⟩, by simp [Grid.label]⟩

private theorem carried (e : P.Edges) (j : P.grid.Seam) : e ∈ P.grid.carries j ↔
    P.grid.cell (P.grid.src e) = j.val.1 ∧ P.grid.cell (P.grid.dst e) = j.val.2 := by
  simp [Grid.carries]

private theorem belongs (e : P.grid.Seam) (c : P.Occupied) :
    e ∈ P.grid.ports c ↔ e.val.1 = c ∨ e.val.2 = c := by simp [Grid.ports]

variable (H : P.LocalRanks) (hr : 0 < r) (c : P.Occupied)
include H hr

theorem seed_use (v : P.diagram.V) (hv : P.grid.cell v = c) :
    (P.seed c).use r (P.entry v) = (P.grid.uses v).image P.packetRank := by
  subst c
  exact P.inspect_packets H hr v

theorem seed_pool (e : ℕ) :
    e ∈ (P.seed c).pool r ↔ ∃ i, P.incidentPacket c i ∧ P.packetRank i = e := by
  simp only [Seed.pool, seed_rows, mem_biUnion, mem_image]
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, he⟩
    have eq : P.grid.cell v = c := by simpa [Grid.stations] using hv
    rw [P.seed_use H hr c v eq] at he
    obtain ⟨i, hi, rfl⟩ := mem_image.mp he
    refine ⟨i, ?_, rfl⟩
    rcases (mem_filter.mp hi).2 with ht|ht
    · exact .inl ((congrArg P.grid.cell ht).trans eq)
    · exact .inr ((congrArg P.grid.cell ht).trans eq)
  · rintro ⟨i, hi, rfl⟩
    have go (v : P.diagram.V) (hv : P.grid.cell v = c) (ht : i ∈ P.grid.uses v) :
        ∃ z, (∃ j ∈ P.grid.stations c, P.entry j = z) ∧ P.packetRank i ∈ (P.seed c).use r z := by
      refine ⟨P.entry v, ⟨v, by simp [Grid.stations, hv], rfl⟩, ?_⟩
      rw [P.seed_use H hr _ _ hv]; exact mem_image_of_mem _ ht
    exact hi.elim (fun h => go _ h (by simp [Grid.uses])) (fun h => go _ h (by simp [Grid.uses]))

theorem packet_homes (e : P.Edges) : homes (P.packetRank e) =
    (P.grid.cellRank (P.grid.cell (P.grid.src e)), P.grid.cellRank (P.grid.cell (P.grid.dst e))) := by
  simp [homes, packetRank, nodeRank, H.supplied, hr, grid]

private theorem seam_nodes {i j : P.Edges} (hi : P.incidentPacket c i) (hj : P.incidentPacket c j)
    (e : seamKey (P.packetRank i) = seamKey (P.packetRank j)) :
    P.grid.cell (P.grid.src i) = P.grid.cell (P.grid.src j) ∧ P.grid.cell (P.grid.dst i) = P.grid.cell (P.grid.dst j) := by
  simp only [seamKey, P.packet_homes H hr, Nat.pair_eq_pair] at e
  obtain ⟨a, b⟩ := P.endpoints_atHost hr c i hi
  obtain ⟨a', b'⟩ := P.endpoints_atHost hr c j hj
  exact ⟨Subtype.ext (Prod.ext (H.hosts _ a.2 a'.2 e.1) (a.1.trans a'.1.symm)),
    Subtype.ext (Prod.ext (H.hosts _ b.2 b'.2 e.2) (b.1.trans b'.1.symm))⟩

theorem packet_seam {i : P.Edges} {e : P.grid.Seam} (hi : i ∈ P.grid.carries e) :
    seamKey (P.packetRank i) = P.grid.seamRank e := by
  obtain ⟨h₁, h₂⟩ := ((P.carried _ _).mp hi)
  simp only [seamKey, P.packet_homes H hr, h₁, h₂, Grid.seamRank]

theorem seed_seams : (P.seed c).seams r = (P.grid.ports c).image P.grid.seamRank := by
  ext i
  simp only [Seed.seams, mem_image, mem_filter, seed_pool P H hr c]
  constructor
  · rintro ⟨_, ⟨⟨e, he, rfl⟩, ne⟩, rfl⟩
    rw [P.packet_homes H hr] at ne
    let v := P.grid.cell (P.grid.src e)
    let w := P.grid.cell (P.grid.dst e)
    let j : P.grid.Seam := ⟨(v, w), fun eq => ne (congrArg P.grid.cellRank eq), e, rfl, rfl⟩
    exact ⟨j, (P.belongs _ _).mpr he, (P.packet_seam H hr ((P.carried _ _).mpr ⟨rfl, rfl⟩)).symm⟩
  · rintro ⟨e, he, rfl⟩
    obtain ⟨j, hj, hj'⟩ := e.property.2
    have use : P.incidentPacket c j := by
      unfold incidentPacket; rw [hj, hj']; exact (P.belongs _ _).mp he
    refine ⟨_, ⟨⟨j, use, rfl⟩, ?_⟩, P.packet_seam H hr ((P.carried _ _).mpr ⟨hj, hj'⟩)⟩
    obtain ⟨a, b⟩ := P.endpoints_atHost hr c j use
    rw [P.packet_homes H hr]
    intro eq
    apply e.property.1
    rw [← hj, ← hj']
    exact Subtype.ext (Prod.ext (H.hosts _ a.2 b.2 eq) (a.1.trans b.1.symm))

theorem seed_carry (e : P.grid.Seam) (he : e ∈ P.grid.ports c) :
    (P.seed c).carry r (P.grid.seamRank e) = (P.grid.carries e).image P.packetRank := by
  have hit (i : P.Edges) (hi : i ∈ P.grid.carries e) : P.incidentPacket c i := by
    unfold incidentPacket
    rw [((P.carried _ _).mp hi).1, ((P.carried _ _).mp hi).2]
    exact (P.belongs _ _).mp he
  ext x
  simp only [Seed.carry, mem_filter, seed_pool P H hr c, mem_image]
  constructor
  · rintro ⟨⟨i, hi, rfl⟩, h⟩
    obtain ⟨j, hj, hj'⟩ := e.property.2
    have hm : j ∈ P.grid.carries e := (P.carried _ _).mpr ⟨hj, hj'⟩
    obtain ⟨a, b⟩ := P.seam_nodes H hr c hi (hit j hm) (h.trans (P.packet_seam H hr hm).symm)
    exact ⟨i, (P.carried _ _).mpr ⟨a.trans hj, b.trans hj'⟩, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨i, hit i hi, rfl⟩, P.packet_seam H hr hi⟩

end Unification.OmegaNetworks.Compression.Rounds.Input
end

/-! # Canonical station order from an unordered set of local records -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Input

open Sphere Finset
open scoped Classical
variable {F : Type} {x y : Wire} {h D T r g : ℕ} {W : ℝ}

def arrange (color : ℕ) (rows : Finset (ℕ × StationView F)) : Seed F :=
  ⟨color, List.ofFn fun i => (Grid.number Prod.fst rows i).val⟩

theorem seed_arrange (P : Input F x y h D T r g W) (H : P.LocalRanks) (c : P.Occupied) :
    P.seed c = arrange (P.hostRank c.val.1) ((P.grid.stations c).image P.entry) := by
  let A := (P.grid.stations c).image P.entry
  let f := Grid.number Prod.fst A
  have inj : Set.InjOn Prod.fst (↑A : Set (ℕ × StationView F)) := by
    intro x hx y hy e
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
    exact congrArg P.entry (H.station c hi hj e)
  have h₁ : (P.seed c).rows.Pairwise (fun x y => x.1 < y.1) := by
    apply List.pairwise_ofFn.mpr
    exact fun _ _ h => (Grid.number_lt (H.station c) _ _).mpr h
  have h₂ : (List.ofFn fun i => (f i).val).Pairwise (fun x y => x.1 < y.1) :=
    List.pairwise_ofFn.mpr fun _ _ h => (Grid.number_lt inj _ _).mpr h
  have eqn : (P.seed c).rows = List.ofFn (fun i => (f i).val) := by
    apply List.Perm.eq_of_pairwise (fun _ _ _ _ h k => (h.asymm k).elim) h₁ h₂
    apply (List.perm_ext_iff_of_nodup h₁.nodup h₂.nodup).mpr
    intro x
    rw [← List.mem_toFinset, seed_rows, List.mem_ofFn]
    exact ⟨fun h => ⟨f.symm ⟨x, h⟩, by simp⟩, by rintro ⟨i, rfl⟩; exact (f i).property⟩
  exact congrArg (Seed.mk _) eqn

end Unification.OmegaNetworks.Compression.Rounds.Input
end

/-! # Deterministic recovery of the one-species wiring pattern -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Input
open Finset Sphere SphereScale
open scoped Classical
variable {F K : Type} {x y : Wire} {h D T r g : ℕ} {W : ℝ}

def Seed.ordered (s : Seed F) (r : ℕ) := (s.seams r).sort (· ≤ ·)

def Seed.lists (s : Seed F) (r : ℕ) :=
  s.rows.map (s.use r) ++ (s.ordered r).map (s.carry r)

def Seed.names (s : Seed F) (r i : ℕ) := ((s.lists r).getD i ∅).sort (· ≤ ·)

def Seed.agree (s : Seed F) (r : ℕ) {k : ℕ} (w : Fin k → ℕ) (f : Plant.Bits w) : Prop :=
  ∀ i j (u : Fin (w i)) (v : Fin (w j)),
    (s.names r i).getD u 0 = (s.names r j).getD v 0 → f i u = f j v

variable (P : Input F x y h D T r g W) (H : P.LocalRanks) (hr : 0 < r) (c : P.Occupied)
include H hr

theorem ordered_seams : (P.seed c).ordered r = List.ofFn (fun i => P.grid.seamRank (P.grid.seam c i)) := by
  rw [Seed.ordered, P.seed_seams H hr c, ← Grid.number_keys (H.seam hr c)]
  rfl

private theorem seed_lists : (P.seed c).lists r = List.ofFn (fun i => (P.grid.mark c i).image P.packetRank) := by
  unfold Seed.lists
  rw [P.ordered_seams H hr c]
  simp only [seed, List.map_ofFn, ← List.ofFn_fin_append]
  congr 1
  funext i
  induction i using Fin.addCases with
  | left i =>
    rw [Fin.append_left, Grid.mark_label]
    exact P.seed_use H hr c _ (P.grid.label_cell c i)
  | right i =>
    rw [Fin.append_right, Grid.mark_seam]
    exact P.seed_carry H hr c _ (Grid.number _ _ i).property

theorem seed_names (i : P.grid.Index c) :
    (P.seed c).names r i = List.ofFn (fun j => P.packetRank (Grid.number P.packetRank (P.grid.mark c i) j).val) := by
  rw [Seed.names, P.seed_lists H hr, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left i.isLt,
    Option.getD_some]
  exact (Grid.number_keys (H.mark hr c i)).symm

theorem seed_width (i : P.grid.Index c) :
    ((P.seed c).names r i).length = P.grid.width c i := by
  rw [P.seed_names H hr, List.length_ofFn]; rfl

theorem seed_agree (f : Plant.Bits (P.grid.width c)) :
    P.grid.Agree c f ↔ (P.seed c).agree r (P.grid.width c) f := by
  let n (i : P.grid.Index c) := Grid.number P.grid.packetRank (P.grid.mark c i)
  have key (i : P.grid.Index c) (u : Fin (P.grid.width c i)) :
      ((P.seed c).names r i).getD u 0 = P.grid.packetRank (n i u).val := by
    have he : u.val < (P.grid.mark c i).card := u.isLt
    rw [P.seed_names H hr, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left he, Option.getD_some]
    rfl
  have read (i : P.grid.Index c) (u : Fin (P.grid.width c i)) :
      Grid.read P.grid.packetRank (P.grid.mark c i) (f i) (n i u).val = f i u := by
    unfold Grid.read
    erw [dite_eq_left (n i u).property]
    exact congrArg (f i) ((n i).symm_apply_apply u)
  constructor
  · intro h i j u v e
    rw [key, key] at e
    have eq : (n i u).val = (n j v).val := H.packet hr c
      (P.grid.touches c i (n i u).property) (P.grid.touches c j (n j v).property) e
    rw [← read i u, ← read j v, ← eq]
    exact h _ _ _ (n i u).property (eq.symm ▸ (n j v).property)
  · intro h i j e he hf
    simp only [Grid.read, dite_eq_left he, dite_eq_left hf]
    apply h
    erw [key, key]
    simp [n]

end Unification.OmegaNetworks.Compression.Rounds.Input
end

/-! # Choosing a planting program from local data -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Input

open Finset Sphere SphereScale
open scoped Classical
variable {F K : Type} [Field F] [Field K] [Algebra K F] {x y : Wire}
  {h D T b d g ℓ n m : ℕ} {W : ℝ}

structure Seed.Identifies (s : Seed F) (r : ℕ) (p : Pattern K D g n) : Prop where
  stations : p.1.val = s.rows.length
  ports : p.2.1.val = (s.ordered r).length
  width : ∀ i, (p.2.2.1.val i).val = (s.names r i.val).length
  rule : ∀ x, p.2.2.2 x = if s.agree r _ x then 1 else 0

omit [Field F] [Algebra K F] in
theorem Seed.Identifies.unique {s : Seed F} {r : ℕ} {p q : Pattern K D g n}
    (a : s.Identifies r p) (c : s.Identifies r q) : p = q := by
  obtain ⟨i, j, u, f⟩ := p
  obtain ⟨k, l, v, h⟩ := q
  have e : i = k := Fin.ext (a.stations.trans c.stations.symm)
  subst k
  have e : j = l := Fin.ext (a.ports.trans c.ports.symm)
  subst l
  have e : u = v := Subtype.ext (funext fun i => Fin.ext ((a.width i).trans (c.width i).symm))
  subst v
  have e : f = h := funext fun x => (a.rule x).trans (c.rule x).symm
  rw [e]

variable (P : Input F x y h D T (d * b) g W) (sc : Scales g ℓ D T m b d)

def planAt (K : Type) [Field K] (c : P.Occupied) : Pattern K D g (probes ℓ D) :=
  pattern (P.grid.template K P.weight c) (P.probe_width sc c)
    (P.stations_bound c) (P.ports_bound sc.Rpos c)

omit [Field F] [Algebra K F] in
theorem seed_identifies (hc : P.LocalRanks) (c : P.Occupied) :
    (P.seed c).Identifies (d * b) (P.planAt sc K c) := by
  refine ⟨?_, ?_, fun i => (P.seed_width hc sc.Rpos c i).symm, ?_⟩
  · exact List.length_ofFn.symm
  · rw [P.ordered_seams hc sc.Rpos, List.length_ofFn]; rfl
  · intro f
    change (if P.grid.Agree c f then (1 : K) else 0) = _
    simp only [P.seed_agree hc sc.Rpos c f]
    rfl

end Unification.OmegaNetworks.Compression.Rounds.Input
end

/-!
# A fixed number of waves independent of the host size

The first coloring schedules disjoint motion regions. A second
coloring separates key names over the entire propagation radius.
An absent station slot is harmless. Motion never creates a pending
station at a new position between waves.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Surface.Local

open scoped Classical
variable {F V E : Type} {m d h U q W : ℕ} {a : Atlas V E m d h}

/-- Separation still needed after `i` waves. -/
def horizon (U W i : ℕ) := 4 * U * (W - i) + 1

theorem horizon_one (U W i : ℕ) : 1 ≤ horizon U W i := by unfold horizon; omega

theorem horizon_step (U : ℕ) (i : Fin W) :
    2 * U + horizon U W (i.val + 1) + 2 * U = horizon U W i.val := by
  unfold horizon
  rw [show W - i.val = (W - (i.val + 1)) + 1 by omega]
  ring

structure Plan (F : Type) (π : Palette a (2 * U + 2) q) (W : ℕ) where
  count : Fin W → ℕ
  root : ∀ i, Fin (count i) ↪ V
  pos : ∀ i, Fin (count i) → F
  same : ∀ i j k, π.mark (root i j) = π.mark (root i k)

namespace Plan

variable {π : Palette a (2 * U + 2) q} (p : Plan F π W)

def targets (i : Fin W) : Set (V × F) := Set.range (fun j => (p.root i j, p.pos i j))

def remaining (j : ℕ) : Set (V × F) := {x | ∃ i : Fin W, j ≤ i.val ∧ x ∈ p.targets i}

theorem exhausted : p.remaining W = ∅ := by
  ext x
  simp only [remaining, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨i, h, _⟩
  exact Nat.not_le_of_gt i.isLt h

theorem remove (i : Fin W) : p.remaining i.val \ p.targets i ⊆ p.remaining (i.val + 1) := by
  rintro x ⟨⟨j, h, hx⟩, hi⟩
  have hn : j ≠ i := by rintro rfl; exact hi hx
  exact ⟨j, by have := Fin.val_injective.ne hn; omega, hx⟩

end Plan

namespace Palette

variable [Fintype V] (π : Palette a (2 * U + 2) q) {M : ℕ}

abbrev group (i : Fin q) := {v // π.mark v = i}

def roots (i : Fin q) : Fin (Fintype.card (π.group i)) ↪ V :=
  (Fintype.equivFin (π.group i)).symm.toEmbedding.trans (Function.Embedding.subtype _)

theorem mem_roots (i : Fin q) (v : V) : v ∈ Set.range (π.roots i) ↔ π.mark v = i := by
  constructor
  · rintro ⟨j, rfl⟩
    exact ((Fintype.equivFin (π.group i)).symm j).2
  · intro h
    exact ⟨Fintype.equivFin (π.group i) ⟨v, h⟩, by simp [roots]⟩

/-- One phase per color and initial local slot. -/
def plan (name : V → Fin M → F) : Plan F π (q * M) where
  count i := Fintype.card (π.group (finProdFinEquiv.symm i).1)
  root i := π.roots (finProdFinEquiv.symm i).1
  pos i j := name (π.roots (finProdFinEquiv.symm i).1 j) (finProdFinEquiv.symm i).2
  same _ j k := ((π.mem_roots _ _).mp ⟨j, rfl⟩).trans ((π.mem_roots _ _).mp ⟨k, rfl⟩).symm

theorem plan_covers (name : V → Fin M → F) (v : V) (i : Fin M) :
    (v, name v i) ∈ (π.plan name).remaining 0 := by
  let j := finProdFinEquiv (π.mark v, i)
  have he : finProdFinEquiv.symm j = (π.mark v, i) := finProdFinEquiv.symm_apply_apply _
  obtain ⟨k, hk⟩ := (π.mem_roots (finProdFinEquiv.symm j).1 v).mpr (by rw [he])
  refine ⟨j, Nat.zero_le _, k, ?_⟩
  change (_, name _ _) = _
  exact Prod.ext hk (congrArg₂ name hk (congrArg Prod.snd he))

end Palette
end Unification.OmegaNetworks.Compression.Sphere.Surface.Local
end

/-!
# One phase of a localized surface expansion

A frame carries the mathematical stage as well as a short-name record.
Only the record, catalogs and choice indices are used to compute the
next record. The actual stage witnesses the contraction identity.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Surface.Local

open scoped Classical
variable {F V E T X N J L : Type} [Field F] {r t m d h U R Q W : ℕ}
  {a : Atlas V E m d h} {π : Palette a (2 * U + 2) R}

structure Frame (plan : Plan F π W) (ref : Reference J L N V E T X)
    (origin : Stage F r t T V E X) (P g H Q i : ℕ) where
  stage : Stage F r t T V E X
  address : V ⊕ ℕ → Stamp Q W U
  record : Record F r t V E (Stamp Q W U) N
  match' : Matches ref.world address stage record
  clean : Clean (a.near (horizon U W i)) stage address i
  reach : origin.Reach P g H U stage
  layout : stage.Layout a.src a.dst g
  valid : stage.Valid U
  calm : Calm stage
  todo : pending stage ⊆ plan.remaining i

namespace Frame

variable {plan : Plan F π W} {ref : Reference J L N V E T X}
  {origin : Stage F r t T V E X} {P g H i : ℕ}

theorem stopped (x : Frame plan ref origin P g H Q W) : x.stage.Stopped := by
  intro v s hs n hn
  have he := x.todo (show (v, s.pos) ∈ pending x.stage from ⟨s, hs, rfl, n, hn⟩)
  rw [plan.exhausted] at he
  exact he

def info (size : V → ℕ) (x : Frame plan ref origin P g H Q i) := catalog size x.address x.stage

variable [Fintype V] [Fintype E] [Fintype F]
  (c : Palette a (horizon U W 0) Q) (p l : ℕ) [ExpChar F p] {M D : ℕ}
  (hF : M * (2 * D + 1) < Fintype.card F) (j : Fin W)
  (x : Frame plan ref origin (p ^ l) g H Q j.val)

def commands := π.wave le_rfl x.record (x.match'.incident x.layout)
  ref p l g H M D hF (plan.root j) (plan.pos j) (created c.mark j)

local notation "C" => commands c p l hF j x

instance (i : Fin (plan.count j)) : Fintype (C i).vertices :=
  inferInstanceAs (Fintype (π.vertices U (plan.root j i)))

theorem prepared : Wave.Prepared C x.record ref :=
  π.prepared _ _ _ _ _ _ _ _ _ _ _ _ _ _ (plan.same j)

theorem extent (v w : V) (h : Wave.Together C v w) : a.near (2 * U) v w := by
  rcases h with rfl|⟨i, hv, hw⟩
  · exact .refl _ _ _
  · have he := (π.vertex_range le_rfl).mp hv
    have hf := (π.vertex_range le_rfl).mp hw
    simpa [two_mul] using he.symm.join hf

theorem space (v w s t : V) (e : a.near (horizon U W (j.val + 1)) v w)
    (hv : Wave.Together C v s) (hw : Wave.Together C w t) :
    a.near (horizon U W j.val) s t := by
  rw [← horizon_step U j]
  exact ((extent c p l hF j x _ _ hv).symm.join e).join (extent c p l hF j x _ _ hw)

theorem weight_ordered (i : Fin (plan.count j)) :
    (C i).action.Ordered (created c.mark j (plan.root j i)) 0 U :=
  π.wave_ordered _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem targets : Set.range (Command.target ∘ C) = plan.targets j := by
  unfold Plan.targets
  congr 1
  funext i
  exact π.wave_target _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

end Frame
end Unification.OmegaNetworks.Compression.Sphere.Surface.Local
end

/-! # Advancing a clean frame by independent local scripts -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Surface.Local.Frame

open scoped Classical
variable {F V E T X N J L : Type} [Field F] {r t m d h U R Q W : ℕ}
  {a : Atlas V E m d h} {π : Palette a (2 * U + 2) R}
  {plan : Plan F π W} {ref : Reference J L N V E T X}
  {origin : Stage F r t T V E X} {g H : ℕ}

variable [Fintype V] [Fintype E] [Fintype F]
  (c : Palette a (horizon U W 0) Q) (p l : ℕ) [ExpChar F p] {M D : ℕ}
  (hF : M * (2 * D + 1) < Fintype.card F) (j : Fin W)
  (x : Frame plan ref origin (p ^ l) g H Q j.val)

local notation "C" => commands c p l hF j x

omit [Fintype V] [Fintype E] [Fintype F] [ExpChar F p] in
private theorem known : Known x.stage := fun v k h => x.match'.known v k h

private theorem advance_clean {s : Stage F r t T V E X} {β : V ⊕ ℕ → Stamp Q W U}
    {i : Wave.Index C} (ho : Wave.Origins C i x.stage s x.address β) :
    Clean (a.near (horizon U W (j.val + 1))) s β (j.val + 1) := by
  apply ho.clean c.mark j x.clean ?_ (space c p l hF j x)
    (plan.root j) ?_ (weight_ordered c p l hF j x)
  · intro v w e
    apply c.distinguish (e.mono ?_)
    unfold horizon
    gcongr
    omega
  · intro i
    exact (π.vertex_range le_rfl).mpr (.refl _ _ _)

private theorem advance_todo {s : Stage F r t T V E X} {β : V ⊕ ℕ → Stamp Q W U}
    {i : Wave.Index C} (h : Wave.Finish C x.stage s x.address β i) :
    pending s ⊆ plan.remaining (j.val + 1) := by
  apply Set.Subset.trans _ (plan.remove j)
  intro v hv
  obtain ⟨hp, hn⟩ := h.pending hv
  rw [targets] at hn
  exact ⟨x.todo hp, hn⟩

/-- For each tuple of regional choices, the next frame has a record
and key catalogs computed by independent updates. Its contraction
has the product of the local branch weights. -/
theorem advance {keys : V → X → X → Prop} {ext : T → X → X → Prop}
    (ctrl : origin.Controls keys ext) (room : ∀ y, origin.Reach (p ^ l) g H U y → y.Room M D) :
    ∃ f : Wave.Index C → Frame plan ref origin (p ^ l) g H Q (j.val + 1),
      (∀ i, (f i).record = Wave.update C x.record i) ∧
      (∀ i size, info size (f i) = Wave.carryInfo C i (info size x)) ∧
      ∀ y, x.stage.value (p ^ l) y = ∑ i, (∏ v, (C v).action.weight (i v)) * (f i).stage.value (p ^ l) y := by
  have hp := prepared c p l hF j x
  obtain ⟨s, β, h, he⟩ := Wave.execute C hp.separate x.stage x.address (hp.inputs x.match')
    x.layout x.valid (fun y hy => room _ (x.reach.trans hy)) x.calm
  have o i := (h i).history.origins hp.separate (x.reach.controls ctrl) (known p l j x)
  let f (i : Wave.Index C) : Frame plan ref origin (p ^ l) g H Q (j.val + 1) :=
    { stage := s i, address := β i, record := Wave.update C x.record i
      match' := hp.outputs x.match' (h i)
      clean := advance_clean c p l hF j x (o i)
      reach := x.reach.trans (h i).reach
      layout := ⟨x.layout.loopless, (h i).reach.ports_eq.symm ▸ x.layout.incident,
        (h i).reach.ports_eq.symm ▸ x.layout.unique, (h i).reach.ports_eq.symm ▸ x.layout.degree⟩
      valid := (h i).valid, calm := (h i).calm, todo := advance_todo c p l hF j x (h i) }
  refine ⟨f, fun _ => rfl, fun i size => ?_, he⟩
  exact (h i).catalog hp.separate (o i) c.mark j x.clean
    (fun v a b => space c p l hF j x _ _ _ _ (.refl _ _ v)) (plan.root j)
    (weight_ordered c p l hF j x) (known p l j x) size

end Unification.OmegaNetworks.Compression.Sphere.Surface.Local.Frame
end

/-! # Initializing a wave schedule from the original positions -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Surface.Local
open scoped Classical
variable {F V E T X N K J L : Type} [Field F] {r t m d h U R Q M P g H : ℕ}
  {a : Atlas V E m d h} (π : Palette a (2 * U + 2) R)
  (c : Palette a (horizon U (R * M) 0) Q)

def startName [NeZero Q] : V ⊕ ℕ → Stamp Q (R * M) U
  | .inl v => (c.mark v, none)
  | .inr _ => (0, none)

def Record.positions (G : Record F r t V E K N) (v : V) (i : Fin M) : F :=
  (((G.rows v)[i.val]?).map Entry.pos).getD 0

variable {ref : Reference J L N V E T X} {origin : Stage F r t T V E X}
  {G : Record F r t V E (Stamp Q (R * M) U) N}

/-- The plan tries every original slot once. Matching the metadata
ensures that all initial active positions are covered. -/
def Frame.initial [Fintype V] [NeZero Q] (h : Matches ref.world (startName c) origin G)
    (single : ∀ v, origin.footprint v = {.inl v}) (hcount : ∀ v, (origin.scene.cell v).stations.length ≤ M)
    (layout : origin.Layout a.src a.dst g) (hv : origin.Valid U) (hc : Calm origin) :
    Frame (π.plan (G.positions (M := M))) ref origin P g H Q 0 where
  stage := origin
  address := startName c
  record := G
  match' := h
  clean := by
    constructor
    · intro v w hv j hj k hk he
      simp only [single, Finset.mem_singleton] at hj hk
      subst j k
      exact congrArg Sum.inl (c.distinguish hv (congrArg Prod.fst he))
    · intro v j hj
      have e : j = .inl v := by simpa [single] using hj
      simp [e, earlier, startName]
  reach := .refl
  layout := layout
  valid := hv
  calm := hc
  todo := by
    rintro ⟨v, z⟩ ⟨b, hb, eq, hact⟩
    obtain ⟨i, hi⟩ := List.get_of_mem hb
    let j : Fin M := ⟨i.val, i.isLt.trans_le (hcount v)⟩
    have hlen : i.val < (G.rows v).length := (h.rows v).length_eq ▸ i.isLt
    have pos := ((h.rows v).get i.isLt hlen).pos
    change ((origin.scene.cell v).stations.get i).pos = _ at pos
    rw [hi, eq] at pos
    have he : G.positions v j = z := by
      simp only [Record.positions, j, List.getElem?_eq_getElem hlen, Option.map_some, Option.getD_some]
      exact pos.symm
    rw [← he]
    exact π.plan_covers (G.positions (M := M)) v j

end Unification.OmegaNetworks.Compression.Sphere.Surface.Local
end

/-!
# Printing a regional script input

Each end of a seam carries its pair of colors and energy. A panel
can be recovered uniquely from the set of colored cell records,
even if a neighborhood enumeration visits a cell repeatedly.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Surface.Local
open Finset
open scoped Classical
variable {F K N J L V E : Type} {r t q U : ℕ}

structure Body (F : Type) (r t q : ℕ) (K N : Type) where
  rows : List (Entry F r t K N)
  ports : List ((Fin q × Fin q) × F × ℕ)
  footprint : Finset K

structure Tile (F : Type) (r t q : ℕ) (K N : Type) extends Body F r t q K N where
  catalog : Catalog K

def Record.body (a : Record F r t J L K N) (tag : L → Fin q × Fin q) (i : J) : Body F r t q K N :=
  ⟨a.rows i, (a.ports i).map fun v => (tag v.1, v.2, a.level v.1), a.footprint i⟩

namespace View
variable {a : Record F r t J L K N} {b : Record F r t V E K N} {f : J ↪ V} {g : L ↪ E}

theorem body (h : View b f g a) (tag : E → Fin q × Fin q) (i : J) :
    b.body tag (f i) = a.body (tag ∘ g) i := by
  simp [Record.body, h.rows, h.footprint, h.ports, h.level, Function.comp_def]

end View
namespace Panel

variable (p : Panel F r t q U K N)

def printed := univ.image (fun i : p.vertices => (i.val, p.input.body Subtype.val i))

/-- Every edge in the panel occurs in a port list. -/
def complete : Prop := ∀ j : p.edges, ∃ i u, (j, u) ∈ p.input.ports i

theorem colors : p.printed.image Prod.fst = p.vertices := by
  ext i
  simp [printed]

theorem endpoints (hc : p.complete) (j : Fin q × Fin q) :
    j ∈ p.edges ↔ ∃ i ∈ p.printed, ∃ x ∈ i.2.ports, x.1 = j := by
  constructor
  · intro hj
    obtain ⟨i, u, hu⟩ := hc ⟨j, hj⟩
    refine ⟨_, mem_image_of_mem _ (mem_univ i), _, List.mem_map_of_mem hu, rfl⟩
  · rintro ⟨i, hi, x, hx, rfl⟩
    obtain ⟨i, _, rfl⟩ := mem_image.mp hi
    obtain ⟨⟨j, z⟩, _, rfl⟩ := List.mem_map.mp hx
    exact j.property

private theorem input_eq {S : Finset (Fin q)} {T : Finset (Fin q × Fin q)}
    (a b : Record F r t ↥S ↥T K N) (eq : ∀ i, a.body Subtype.val i = b.body Subtype.val i)
    (hc : ∀ j : T, ∃ i x, (j, x) ∈ a.ports i) : a = b := by
  obtain ⟨ar, ap, al, af⟩ := a
  obtain ⟨br, bp, bl, bf⟩ := b
  have hp (i : S) := congrArg Body.ports (eq i)
  change ∀ i : S, (ap i).map (fun x => (x.1.val, x.2, al x.1)) =
    (bp i).map (fun x => (x.1.val, x.2, bl x.1)) at hp
  congr 1
  · exact funext fun i => congrArg Body.rows (eq i)
  · funext i
    have he := congrArg (List.map (fun t => (t.1, t.2.1))) (hp i)
    apply (Subtype.val_injective.prodMap Function.injective_id).list_map
    simp only [List.map_map, Function.comp_def] at he
    exact he
  · funext j
    obtain ⟨i, z, h⟩ := hc j
    have hi : (j.val, z, al j) ∈ (bp i).map (fun x => (x.1.val, x.2, bl x.1)) := by
      rw [← hp]; exact List.mem_map_of_mem h
    obtain ⟨⟨k, y⟩, _, he⟩ := List.mem_map.mp hi
    have hk : k = j := Subtype.ext (congrArg Prod.fst he)
    subst k
    exact (congrArg (fun u => u.2.2) he).symm
  · exact funext fun i => congrArg Body.footprint (eq i)

/-- Printing loses no information on complete panels. -/
theorem unique (v : Panel F r t q U K N) (hc : p.complete) (hc' : v.complete)
    (hv : p.printed = v.printed) (h₁ : p.center.val = v.center.val)
    (h₂ : p.pos = v.pos) (h₃ : p.fresh = v.fresh) : p = v := by
  have ha : p.vertices = v.vertices := by rw [← p.colors, ← v.colors, hv]
  have hb : p.edges = v.edges := by ext j; rw [p.endpoints hc, v.endpoints hc', hv]
  obtain ⟨A, B, c, a, y, g⟩ := p
  obtain ⟨A', B', c', a', y', g'⟩ := v
  dsimp only at ha hb h₁ h₂ h₃
  subst A' B' y' g'
  have eq : c = c' := Subtype.ext h₁
  subst c'
  congr 1
  apply input_eq a a' _ hc
  intro i
  have h : (i.val, a.body Subtype.val i) ∈ (Panel.mk A B c a' y g).printed := by
    rw [← hv]; exact mem_image_of_mem _ (mem_univ i)
  obtain ⟨j, _, he⟩ := mem_image.mp h
  have hj : j = i := Subtype.ext (congrArg Prod.fst he)
  subst j
  exact (congrArg Prod.snd he).symm

end Panel
end Unification.OmegaNetworks.Compression.Sphere.Surface.Local
end

/-! # Reading the geometric neighborhood in short colors -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Surface.Local
open Finset
open scoped Classical
variable {F V E K N : Type} {r t m d h U q : ℕ} [Fintype V] [Fintype E]

def Atlas.ball (a : Atlas V E m d h) (U : ℕ) (v : V) := univ.filter (a.near U v)

namespace Palette
variable {a : Atlas V E m d h} (π : Palette a (2 * U + 2) q)
    (G : Record F r t V E K N) (hG : Incident G a) (v : V) (z : F) (ν : ℕ → K)

include hG in
theorem panel_complete : (π.panel U G v z ν).complete := by
  intro j
  let e := π.seam U v j
  have inc : ∃ w, a.near U v w ∧ e ∈ (G.ports w).map Prod.fst := by
    rcases (π.seam_spec U v j).1 with h|h
    · exact ⟨a.src e, h, (hG.endpoints _ _).mpr (.inl rfl)⟩
    · exact ⟨a.dst e, h, (hG.endpoints _ _).mpr (.inr rfl)⟩
  obtain ⟨w, hw, he⟩ := inc
  obtain ⟨i, rfl⟩ := (π.vertex_range le_rfl).mpr hw
  rw [(π.view le_rfl hG).ports i, List.map_map] at he
  obtain ⟨⟨k, l⟩, hk, eq⟩ := List.mem_map.mp he
  have : k = j := (π.seam U v).injective eq
  subst k
  exact ⟨i, l, hk⟩

include hG in
theorem panel_printed : (π.panel U G v z ν).printed =
    (a.ball U v).image (fun i => (π.mark i, G.body π.edge i)) := by
  have eq : π.edge ∘ π.seam U v = Subtype.val := funext fun i => (π.seam_spec U v i).2
  have body (i : π.vertices U v) :
      (π.extract U v G).body Subtype.val i = G.body π.edge (π.vertex U v i) := by
    rw [(π.view le_rfl hG).body, eq]
  change univ.image (fun i : π.vertices U v => (i.val, (π.extract U v G).body Subtype.val i)) = _
  ext p
  simp only [mem_image, mem_univ, true_and, Atlas.ball, mem_filter_univ]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨π.vertex U v i, (π.vertex_spec U v i).1,
      Prod.ext (π.vertex_spec U v i).2 (body i).symm⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨i, rfl⟩ := (π.vertex_range le_rfl).mpr hw
    exact ⟨i, Prod.ext (π.vertex_spec U v i).2.symm (body i)⟩

omit [Fintype E] in
theorem vertex_at {w : V} (hv : a.near (U + 1) v w) (i : π.vertices U v) :
    π.mark w = i.val ↔ w = π.vertex U v i := by
  refine ⟨fun e => ?_, fun e => e ▸ (π.vertex_spec U v i).2⟩
  apply π.injective_at (by omega) hv ((π.vertex_spec U v i).1.mono (by omega))
  exact e.trans (π.vertex_spec U v i).2.symm

omit [Fintype V] in
theorem seam_at {w : V} (hv : a.near (U + 1) v w) (e : E) (he : a.src e = w ∨ a.dst e = w)
    (i : π.labels U v) : π.edge e = i.val ↔ e = π.seam U v i := by
  let j := π.seam U v i
  have ht := (π.seam_spec U v i).1.near
  refine ⟨fun h => ?_, fun e => e ▸ (π.seam_spec U v i).2⟩
  have both : π.edge e = π.edge j := h.trans (π.seam_spec U v i).2.symm
  obtain ⟨hs, hd⟩ := Prod.mk.inj both
  apply a.links
  rcases he with rfl|rfl
  · have hu : a.src e = a.src j := π.injective_at (by omega) hv ht.1 hs
    have hnear : a.near 1 (a.src e) (a.dst j) := by rw [hu]; exact a.near_edge j
    exact Prod.ext hu (π.injective_at (by omega) (a.near_edge e) hnear hd)
  · have hu : a.dst e = a.dst j := π.injective_at (by omega) hv ht.2 hd
    have hnear : a.near 1 (a.dst e) (a.src j) := by rw [hu]; exact (a.near_edge j).symm
    exact Prod.ext (π.injective_at (by omega) (a.near_edge e).symm hnear hs) hu

end Palette
end Unification.OmegaNetworks.Compression.Sphere.Surface.Local
end

/-!
# Replies from one local lookup

The reply lists the changed station rows, key catalogs and seam
levels by color. Receivers keep their original port order.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Surface.Local
open Finset
open scoped Classical
variable {F K N J L V E : Type} {r t m d h U q : ℕ}

abbrev TileSet (F : Type) (r t q : ℕ) (K N : Type) := Finset (Fin q × Tile F r t q K N)

def Record.tile (G : Record F r t V E K N) (tag : E → Fin q × Fin q)
    (info : V → Catalog K) (v : V) : Tile F r t q K N := ⟨G.body tag v, info v⟩

structure Reply (F : Type) (r t q : ℕ) (K N : Type) where
  weight : F
  cell : Fin q → Option (List (Entry F r t K N) × Finset K × Catalog K)
  level : Fin q × Fin q → Option ℕ

def Reply.apply (x : Reply F r t q K N) (v : Fin q) (y : Tile F r t q K N) : Tile F r t q K N :=
  let data := (x.cell v).getD (y.rows, y.footprint, y.catalog)
  ⟨⟨data.1, y.ports.map (fun i => (i.1, i.2.1, (x.level i.1).getD i.2.2)), data.2.1⟩, data.2.2⟩

def Panel.reply (x : Panel F r t q U K N) (action : Script F r t x.vertices x.edges K N)
    (choice : action.I) (input : TileSet F r t q K N) : Reply F r t q K N where
  weight := action.weight choice
  cell v := if hv : v ∈ x.vertices then
      let i := ⟨v, hv⟩
      let seen := (action.result choice).footprint i
      some ((action.result choice).rows i, seen,
        collect seen (fun j : input => j.val.2.catalog) (action.fresh choice))
    else none
  level v := if hv : v ∈ x.edges then some ((action.result choice).level ⟨v, hv⟩) else none

def TileSet.bodies (s : TileSet F r t q K N) :=
  s.image (fun i => (i.1, i.2.toBody))

/-- The lookup is defined on arbitrary inputs. A malformed description
or an out-of-range selector gives no reply. -/
def TileSet.get [Field F] [Fintype F] (s : TileSet F r t q K N)
    (p l g H M D : ℕ) [ExpChar F p] (hF : M * (2 * D + 1) < Fintype.card F)
    (i : Fin q) (z : F) (f : Fin (U + 1) → K) (j : ℕ) : Option (Reply F r t q K N) :=
  if h : ∃ a : Panel F r t q U K N,
      a.complete ∧ a.printed = s.bodies ∧ a.center.val = i ∧ a.pos = z ∧ a.fresh = f then
    let a := h.choose
    let u := a.action p l g H M D hF
    if hj : j < Fintype.card u.I then
      some (a.reply u ((Fintype.equivFin u.I).symm ⟨j, hj⟩) s) else none
  else none

theorem TileSet.get_spec [Field F] [Fintype F] (s : TileSet F r t q K N)
    (p l g H M D : ℕ) [ExpChar F p] (hF : M * (2 * D + 1) < Fintype.card F)
    (x : Panel F r t q U K N) (hc : x.complete) (he : x.printed = s.bodies) (j : ℕ) :
    let u := x.action p l g H M D hF
    s.get p l g H M D hF x.center.val x.pos x.fresh j =
      if hj : j < Fintype.card u.I then
        some (x.reply u ((Fintype.equivFin u.I).symm ⟨j, hj⟩) s) else none := by
  have ex : ∃ a : Panel F r t q U K N,
      a.complete ∧ a.printed = s.bodies ∧ a.center.val = x.center.val ∧ a.pos = x.pos ∧ a.fresh = x.fresh :=
    ⟨x, hc, he, rfl, rfl, rfl⟩
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := ex.choose_spec
  have eq := ex.choose.unique x h₁ hc (h₂.trans he.symm) h₃ h₄ h₅
  rw [TileSet.get, dite_eq_left ex, eq]

namespace Palette
variable [Fintype V] {a : Atlas V E m d h} (π : Palette a (2 * U + 2) q)
    (G : Record F r t V E K N) (info : V → Catalog K) (v : V)

def tiles : TileSet F r t q K N :=
  (a.ball U v).image fun i => (π.mark i, G.tile π.edge info i)

theorem bodies [Fintype E] (hG : Incident G a) (z : F) (ν : ℕ → K) :
    (π.panel U G v z ν).printed = (π.tiles G info v).bodies := by
  rw [panel_printed π G hG, TileSet.bodies, tiles, image_image]
  rfl

theorem collect_eq (seen : Finset K) (fresh : List (K × ℕ)) :
    collect seen (fun i : π.tiles G info v => i.val.2.catalog) fresh =
      collect seen (info ∘ π.vertex U v) fresh := by
  ext ⟨k, d⟩
  simp only [mem_collect]
  have eq : (∃ i : π.tiles G info v, (k, d) ∈ i.val.2.catalog) ↔
      (∃ i, (k, d) ∈ (info ∘ π.vertex U v) i) := by
    constructor
    · rintro ⟨⟨_, h⟩, he⟩
      obtain ⟨w, hw, rfl⟩ := mem_image.mp h
      obtain ⟨j, rfl⟩ := (π.vertex_range le_rfl).mpr (mem_filter.mp hw).2
      exact ⟨j, he⟩
    · rintro ⟨j, h⟩
      let w := π.vertex U v j
      have hw : w ∈ a.ball U v := mem_filter_univ _ |>.mpr (π.vertex_spec U v j).1
      exact ⟨⟨_, mem_image_of_mem _ hw⟩, h⟩
  rw [eq]

end Palette
end Unification.OmegaNetworks.Compression.Sphere.Surface.Local
end

/-! # A cell receives at most one reply in a wave -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Surface.Local.Frame
open scoped Classical
variable {F V E T X N J L : Type} [Field F] {r t m d h U R Q W : ℕ}
  {a : Atlas V E m d h} {π : Palette a (2 * U + 2) R}
  {plan : Plan F π W} {ref : Reference J L N V E T X}
  {origin : Stage F r t T V E X} {g H : ℕ}
  [Fintype V] [Fintype E] [Fintype F]
  (c : Palette a (horizon U W 0) Q) (p l : ℕ) [ExpChar F p] {M D : ℕ}
  (hF : M * (2 * D + 1) < Fintype.card F) (j : Fin W)
  (x : Frame plan ref origin (p ^ l) g H Q j.val)

local notation "C" => commands c p l hF j x
local notation "root" => plan.root j
variable (sel : Wave.Index (commands c p l hF j x)) (size : V → ℕ)

def panel (i : Fin (plan.count j)) :=
  π.panel U x.record (root i) (plan.pos j i) (created (U := U) c.mark j (root i))

def reply (i : Fin (plan.count j)) :=
  (panel c p l j x i).reply (C i).action (sel i) (π.tiles x.record (info size x) (root i))

local notation "ans" => reply c p l hF j x sel size
local notation "G" => Wave.update C x.record sel
local notation "Q'" => Wave.carryInfo C sel (info size x)

omit [Field F] [Fintype V] [Fintype E] [Fintype F] in
theorem sole {i k : Fin (plan.count j)} {v : V}
    (hi : a.near (U + 1) (root i) v) (hk : a.near (U + 1) (root k) v) : i = k :=
  (plan.root j).injective (π.distinguish ((hi.join hk.symm).mono (by omega)) (plan.same j i k))

private theorem no_vertex {v : V} (h : ∀ i, ¬a.near U (root i) v) :
    v ∉ Wave.vertices C := by
  rintro ⟨i, hi⟩
  exact h i ((π.vertex_range le_rfl).mp hi)

private theorem no_seam {e : E} (h : ∀ i, ¬a.touches U (root i) e) :
    e ∉ Wave.edges C := by
  rintro ⟨i, hi⟩
  exact h i ((π.seam_range le_rfl).mp hi)

private theorem local_data (v : V) (i : Fin (plan.count j)) (hv : a.near (U + 1) (root i) v) :
    ((G).rows v, (G).footprint v, Q' v) =
      ((ans i).cell (π.mark v)).getD (x.record.rows v, x.record.footprint v, info size x v) := by
  have sep := (prepared c p l hF j x).separate.vertex
  let u := root i
  by_cases h : π.mark v ∈ π.vertices U u
  · let w : (C i).vertices := ⟨π.mark v, h⟩
    have he : v = (C i).ref.vertex w := (π.vertex_at u hv w).mp rfl
    simp only [Wave.update, Wave.carryInfo]
    conv_lhs => rw [he]
    simp only [Wave.write_at _ _ _ sep i w]
    unfold reply Panel.reply
    simp only [panel, Palette.panel, show π.mark v ∈ π.vertices U (root i) from h,
      ↓reduceDIte, Option.getD_some, Palette.collect_eq]
    rfl
  · have hn : v ∉ Wave.vertices C := by
      apply no_vertex
      intro k hk
      have e := sole j hv (hk.mono (by omega))
      subst k
      obtain ⟨w, hw⟩ := (π.vertex_range le_rfl).mpr hk
      exact h (hw ▸ (π.vertex_spec U _ w).2.symm ▸ w.property)
    simp only [Wave.update, Wave.carryInfo, Wave.write_away _ _ _ v hn]
    simp only [reply, Panel.reply, panel, Palette.panel, show π.mark v ∉ π.vertices U (root i) from h,
      ↓reduceDIte, Option.getD_none]

private theorem local_level (v : V) (i : Fin (plan.count j)) (hv : a.near (U + 1) (root i) v)
    (e : E) (he : a.src e = v ∨ a.dst e = v) :
    (G).level e = ((ans i).level (π.edge e)).getD (x.record.level e) := by
  let u := root i
  by_cases h : π.edge e ∈ π.labels U u
  · let w : (C i).edges := ⟨π.edge e, h⟩
    have hw : e = (C i).ref.edge w := (π.seam_at u hv e he w).mp rfl
    simp only [Wave.update]
    conv_lhs => rw [hw]
    rw [Wave.write_at _ _ _ (prepared c p l hF j x).separate.edge i w]
    simp only [reply, Panel.reply, panel, Palette.panel, show π.edge e ∈ π.labels U (root i) from h,
      ↓reduceDIte, Option.getD_some]
    rfl
  · have hn : e ∉ Wave.edges C := by
      apply no_seam
      intro k hk
      have near : a.near (U + 1) (root k) v := he.elim (fun t => t ▸ hk.near.1) (fun t => t ▸ hk.near.2)
      have eq := sole j hv near
      subst k
      obtain ⟨w, hw⟩ := (π.seam_range le_rfl).mpr hk
      exact h (hw ▸ (π.seam_spec U _ w).2.symm ▸ w.property)
    simp only [Wave.update, Wave.write_away _ _ _ e hn]
    simp only [reply, Panel.reply, panel, Palette.panel, show π.edge e ∉ π.labels U (root i) from h,
      ↓reduceDIte, Option.getD_none]

omit [Fintype V] [Fintype E] [Fintype F] [ExpChar F p] in
private theorem incidents (v : V) (k : E × F) (hk : k ∈ x.record.ports v) :
    a.src k.1 = v ∨ a.dst k.1 = v :=
  ((x.match'.incident x.layout).endpoints _ _).mp (List.mem_map_of_mem hk)

theorem receive (v : V) (i : Fin (plan.count j)) (hv : a.near (U + 1) (root i) v) :
    (G).tile π.edge Q' v = (ans i).apply (π.mark v) (x.record.tile π.edge (info size x) v) := by
  have h := local_data c p l hF j x sel size v i hv
  unfold Record.tile Record.body Reply.apply
  dsimp only
  rw [← h]
  congr 2
  rw [List.map_map]
  apply List.map_congr_left
  intro k hk
  have e := local_level c p l hF j x sel size v i hv k.1 (incidents p l j x v k hk)
  exact congrArg (fun n => (π.edge k.1, k.2, n)) e

theorem untouched (v : V) (hv : ∀ i, ¬a.near (U + 1) (root i) v) :
    (G).tile π.edge Q' v = x.record.tile π.edge (info size x) v := by
  have hn : v ∉ Wave.vertices C :=
    no_vertex c p l hF j x (fun i h => hv i (h.mono (by omega)))
  have level (k : E × F) (hk : k ∈ x.record.ports v) : (G).level k.1 = x.record.level k.1 := by
    simp only [Wave.update]
    apply Wave.write_away
    apply no_seam c p l hF j x
    intro i hit
    rcases incidents p l j x v k hk with hl|hr
    · exact hv i (hl ▸ hit.near.1)
    · exact hv i (hr ▸ hit.near.2)
  simp only [Record.tile, Record.body, Wave.update, Wave.carryInfo, Wave.write_away _ _ _ v hn]
  congr 2
  apply List.map_congr_left
  intro k hk
  exact congrArg (fun n => (π.edge k.1, k.2, n)) (level k hk)

end Unification.OmegaNetworks.Compression.Sphere.Surface.Local.Frame
end

/-!
# A wave on short records

There is one record per host and block. The two colors and the
original positions never change. Vacant cells have no tile.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Surface.Local

open Finset Coloring Assembly
open scoped Classical
variable {F V E T X J L N : Type} {m d h r t U R Q M : ℕ}

abbrev Metadata (F : Type) (r t R Q U M : ℕ) (N : Type) :=
  Option (Fin R × Fin Q × (Fin M → F) × Tile F r t R (Stamp Q (R * M) U) N)

namespace Atlas
variable (a : Atlas V E m d h)

/-- An unoccupied address is explicitly vacant. -/
def fill {α : Type} (f : V → α) : B m × B h → Option α :=
  Function.extend a.coord (some ∘ f) (fun _ => none)

theorem fill_at {α : Type} (f : V → α) (i : V) : a.fill f (a.coord i) = some (f i) :=
  a.coord.injective.extend_apply _ _ _

theorem fill_away {α : Type} (f : V → α) {i : B m × B h} (hi : i ∉ Set.range a.coord) :
    a.fill f i = none := Function.extend_apply' _ _ _ hi

def around (k : ℕ) (v : B m × B h) (i : B ((d + 1) * k)) : B m × B h :=
  (Neighborhood.expand k a.graph v.1 i, v.2)

@[simp] theorem around_zero (k : ℕ) (v : B m × B h) : a.around k v 0 = v :=
  Prod.ext (Neighborhood.origin) rfl

theorem around_iff (k : ℕ) (x y : V) :
    (∃ i, a.around k (a.coord x) i = a.coord y) ↔ a.near k x y := by
  constructor
  · rintro ⟨i, e⟩
    have hb := congrArg Prod.snd e
    have hc := congrArg Prod.fst e
    exact ⟨hb, Neighborhood.mem.mp ⟨i, hc⟩⟩
  · rintro ⟨hb, hh⟩
    obtain ⟨i, hi⟩ := Neighborhood.mem.mpr hh
    exact ⟨i, Prod.ext hi hb⟩

end Atlas

/-- Erase the extra fields before looking up a panel. -/
def visible {I : Type} [Fintype I] (f : I → Metadata F r t R Q U M N) :
    TileSet F r t R (Stamp Q (R * M) U) N :=
  univ.biUnion fun i => (f i).elim ∅ (fun v => {(v.1, v.2.2.2)})

namespace Palette

variable {a : Atlas V E m d h} (π : Palette a (2 * U + 2) R)
  (c : Palette a (horizon U (R * M) 0) Q) (pos : V → Fin M → F)
  (G : Record F r t V E (Stamp Q (R * M) U) N) (info : V → Catalog (Stamp Q (R * M) U))

def records : B m × B h → Metadata F r t R Q U M N :=
  a.fill (fun v => (π.mark v, c.mark v, pos v, G.tile π.edge info v))

theorem records_at (v : V) :
    π.records c pos G info (a.coord v) = some (π.mark v, c.mark v, pos v, G.tile π.edge info v) :=
  a.fill_at _ _

theorem records_away {i : B m × B h} (hi : i ∉ Set.range a.coord) :
    π.records c pos G info i = none := a.fill_away _ hi

theorem window [Fintype V] (v : V) :
    visible (π.records c pos G info ∘ a.around U (a.coord v)) = π.tiles G info v := by
  ext z
  simp only [visible, mem_biUnion, mem_univ, true_and, Function.comp_apply, tiles, mem_image,
    Atlas.ball, mem_filter_univ]
  constructor
  · rintro ⟨i, hi⟩
    by_cases he : a.around U (a.coord v) i ∈ Set.range a.coord
    · obtain ⟨w, hw⟩ := he
      rw [← hw, records_at] at hi
      exact ⟨w, (a.around_iff U v w).mp ⟨i, hw.symm⟩, (mem_singleton.mp hi).symm⟩
    · rw [records_away _ _ _ _ _ he] at hi
      simp at hi
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨i, hi⟩ := (a.around_iff U v w).mpr hw
    exact ⟨i, by rw [hi, records_at]; simp⟩

end Palette
end Unification.OmegaNetworks.Compression.Sphere.Surface.Local
end
