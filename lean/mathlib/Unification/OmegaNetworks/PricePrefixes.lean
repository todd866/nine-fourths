-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local tensor and price definitions.
import Unification.OmegaNetworks.PriceRadius
import Mathlib.Data.Nat.Log

open Unification.OmegaNetworks.Compression.Rounds

/-! # Recognizing exterior spans by their local pattern -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Scheme.Posting
open Coloring Packing
open scoped Classical

variable {F T : Type} [Field F] {x y : Wire} {L : Fringe x y T}
  {h u : ℕ} {S : Scheme F} {r : S.format.obj}
  {G : HostNet F L h u} (p : S.Posting r G) (a : ℕ) (ha : a ≤ h)

local notation "H" => G.regroup a ha

def patternAt (v : G.V × Cell a) (b : B (h - a)) : Pattern F S.d S.k S.e :=
  S.decode ((r (p.host v.1)).2 (p.block ((splitCell a ha).symm (v.2, (cellIndex _).symm b))))

private def addressAt (v : G.V × Cell a) (b : B (h - a)) : S.Vtx :=
  (p.host v.1, p.block ((splitCell a ha).symm (v.2, (cellIndex _).symm b)), 0)

private theorem addressAt_eq (v : G.V × Cell a) (b : B (h - a)) (w : G.diagram.V) :
    p.vertex w = p.addressAt a ha v b ↔ (H).units.place w = (v, (cellIndex _).symm b) := by
  rw [p.vertex_eq]
  change _ ↔ splitAddr G.V a ha (G.units.place w) = (v, (cellIndex _).symm b)
  rw [← Equiv.eq_symm_apply]
  simp only [addressAt, Prod.mk.injEq, p.host.injective.eq_iff, p.block.injective.eq_iff, and_true]
  rw [Prod.ext_iff]
  rfl

theorem occupied_iff (v : G.V × Cell a) (b : B (h - a)) :
    (∃ j, 0 < (p.patternAt a ha v b).width 0 j) ↔
      ∃ w : G.diagram.V, 0 < G.diagram.arity w ∧ (H).units.place w = (v, (cellIndex _).symm b) := by
  let q := p.addressAt a ha v b
  have size w : 0 < G.diagram.arity w ↔ Nonempty (S.LocalPin r (p.vertex w)) := by
    rw [← Fintype.card_pos_iff, ← Fintype.card_congr (p.pin w)]
    simp only [Diagram.Port, Fintype.card_sum, card_slots, Diagram.arity]
  change (∃ j, 0 < S.width r (q, j)) ↔ _
  constructor
  · rintro ⟨j, hj⟩
    obtain ⟨w, hw⟩ := p.cover ⟨(q, j), ⟨0, hj⟩⟩
    change p.vertex w = q at hw
    refine ⟨w, (size w).mpr ?_, (p.addressAt_eq _ _ _ _ _).mp hw⟩
    rw [hw]
    exact ⟨⟨j, ⟨0, hj⟩⟩⟩
  · rintro ⟨w, hw, ht⟩
    have h := (size w).mp hw
    rw [(p.addressAt_eq _ _ _ _ _).mpr ht] at h
    obtain ⟨⟨j, i⟩⟩ := h
    exact ⟨j, i.pos⟩

theorem border_iff (v : G.V × Cell a) (b : B (h - a)) (j : B S.e) :
    let t := (cellIndex _).symm b
    let M := p.patternAt a ha v b
    0 < M.width 0 j ∧ M.peer 0 j = none ↔
      ∃ e : p.toPresentation.BorderSpan, (H).units.place e.val.1 = (v, t) ∧ e.val.2 = j := by
  intro t M
  let y : S.Vtx := (p.host v.1, p.block ((splitCell a ha).symm (v.2, t)), 0)
  have hv (w : G.diagram.V) : p.vertex w = y ↔ (H).units.place w = (v, t) :=
    p.addressAt_eq a ha v b w
  have peer : M.peer 0 j = none ↔ S.peer r (y, j) = none := by
    simp [M, patternAt, t, Scheme.peer, Scheme.pattern, y]
  rw [peer]
  change 0 < S.width r (y, j) ∧ _ ↔ _
  constructor
  · rintro ⟨hw, hp⟩
    obtain ⟨w, he⟩ := p.cover ⟨(y, j), ⟨0, hw⟩⟩
    change p.vertex w = y at he
    exact ⟨⟨(w, j), by rw [he]; exact ⟨hw, hp⟩⟩, (hv w).mp he, rfl⟩
  · rintro ⟨⟨⟨w, s⟩, hs⟩, hw, rfl⟩
    rwa [← (hv w).mpr hw]

end Unification.OmegaNetworks.Compression.Assembly.Scheme.Posting
end

/-!
# Identifying the active atoms of a contraction locally

Search only the two-hop neighborhood of the receiving position.
Checkers are counted once by their stamp even if many untouched rows
name the same occurrence.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Scheme.Posting

open Coloring Packing Navigation.Emission Finset
open scoped Classical

variable {F T : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T}
  {u h : ℕ} {S : Scheme F} {r : S.format.obj}
  {G : HostNet F L h u} (p : S.Posting r G) (hu : 0 < u)
  (a : ℕ) (ha : a ≤ h) {Δ D k : ℕ} {B' : ℝ}
  (g : Grouping (inGroup a G.N) (inGroup a G.C) Δ D k B' (G.regroup a ha).load)
  (m : Matchings a ha g) (ctl : p.Controls hu a ha g m) (col : Bool)
  (v : Site (G.V × Cell a) (h - a))

local notation "H" => G.regroup a ha
local notation "q" => p.navigation hu a ha
local notation "c" => p.chart hu a ha g m ctl
local notation "nav" => p.groupNav a
local notation "data" => p.records a ha g m.color
local notation "recv" => p.recv a ha
local notation "key" => Navigation.AtomKey S.d S.e (h - a)
local notation "row" => (G.V × Cell a) × B (h - a + S.e)

private theorem checker_at (e : (H).E) (s : Bool) :
    let j := (c).row e
    let ends := Match.localEnds nav data col j.1 j.2
    Match.readPath nav j.1 (cond s ends.2 ends.1) =
      (c).site (g.route m col (Scheme.side H e s) ((H).ix e)) := by
  have he := (c).endpoints col e
  cases s
  · exact congrArg Prod.fst he
  · exact congrArg Prod.snd he

private theorem checker_key (e : (H).E) (s : Bool) :
    let j := (c).row e
    (q).atomKey g m col (Navigation.stubAtom g m e s) =
      checker (tipAt nav data recv col j.1 j.2 s).1 :=
  congrArg (fun t : Tip S.d S.e (h - a) => checker (w := S.e) t.1) (p.tip_eq hu a ha g m ctl col e s)

def Reported (j : key) : Prop :=
  (∃ w ∈ (q).neighborhood v.1, ∃ b,
    (∃ i, 0 < (p.patternAt a ha w b).width 0 i) ∧
    Match.follow nav w (Match.action col (data w) b) = (c).site v ∧
    station (stampAt nav data recv col w b) = j) ∨
  (∃ t : row, t.1 ∈ (q).neighborhood v.1 ∧ ∃ i,
    (Match.rows (data t.1)).control.1 t.2 = true ∧
    Match.readPath nav t.1 (Match.localParties nav data col t.1 t.2 i) = (c).site v ∧
    party col (partyTips nav data recv col t.1 t.2) i = j) ∨
  (∃ t : row, t.1 ∈ (q).neighborhood v.1 ∧ ∃ s : Bool,
    Match.untouched data t = true ∧
    (let ends := Match.localEnds nav data col t.1 t.2
     Match.readPath nav t.1 (cond s ends.2 ends.1) = (c).site v) ∧
    checker (tipAt nav data recv col t.1 t.2 s).1 = j)

theorem atom_image (j : key) :
    j ∈ univ.map ((q).atomNames g m col v) ↔ p.Reported hu a ha g m ctl col v j := by
  have mark (w : (H).V) (b : Cell (h - a)) := p.stamp_eq hu a ha g m ctl col w b
  have role (t : m.items) (i : Fin 6) :
      (q).atomKey g m col (.inr (.inl ⟨t, i⟩)) =
      party col (partyTips nav data recv col ((c).marked t).1 ((c).marked t).2) i :=
    ((q).atom_party g m col t i).trans
      (congrArg (fun y => party col y i) (p.tips_eq hu a ha g m ctl col t))
  constructor
  · intro he
    obtain ⟨⟨t, hv⟩, _, hj⟩ := mem_map.mp he
    simp only [HostNet.receipts, mem_filter, mem_univ, true_and] at hv
    obtain ⟨ht, hw⟩ := hv
    change (q).atomKey g m col t = j at hj
    rcases t with t|⟨t, i⟩|t
    · let y := (H).units.place t
      change g.route m col y.1 y.2 = v at hw
      refine .inl ⟨y.1, hw ▸ (q).window_move g m col y.1 y.2, cellIndex _ y.2, ?_, ?_, ?_⟩
      · exact (p.occupied_iff a ha _ _).mpr ⟨t, ht, by rw [Equiv.symm_apply_apply]; rfl⟩
      · exact ((c).moved col _ _).trans (congrArg (c).site hw)
      · exact (congrArg station (mark _ _)).symm.trans hj
    · change g.party m col t i = v at hw
      exact .inr (.inl ⟨(c).marked t, hw ▸ (q).window_party g m col t i, i,
        ((c).marks _).mpr ⟨t, rfl⟩, ((c).gadget col t i).trans (congrArg _ hw),
        (role _ _).symm.trans hj⟩)
    · obtain ⟨e, he⟩ := ht
      obtain ⟨s, rfl⟩ : ∃ s, (Scheme.side H e.val s, (H).ix e.val) = t := by
        rcases he with he|he
        · exact ⟨false, he⟩
        · exact ⟨true, he⟩
      change g.route m col (Scheme.side H e.val s) ((H).ix e.val) = v at hw
      exact .inr (.inr ⟨(c).row e.val, hw ▸ (q).window_end g m col e.val s, s,
        ((c).untouched_iff _).mpr ⟨e, rfl⟩,
        (p.checker_at hu a ha g m ctl col e.val s).trans (congrArg _ hw),
        (p.checker_key hu a ha g m ctl col e.val s).symm.trans hj⟩)
  · have put (i : (H).Atom g m) (hi : (H).live g m i)
        (hv : (H).anchor g m col i = v) (hk : (q).atomKey g m col i = j) :
        j ∈ univ.map ((q).atomNames g m col v) :=
      mem_map.mpr ⟨⟨i, by simp only [HostNet.receipts, mem_filter, mem_univ, true_and]; exact ⟨hi, hv⟩⟩, mem_univ _, hk⟩
    rintro (⟨w, _, b, ht, hs, hk⟩|⟨t, _, i, ht, hs, hk⟩|⟨t, _, i, ht, hs, hk⟩)
    · obtain ⟨b, rfl⟩ := (cellIndex _).surjective b
      obtain ⟨u, hu', he⟩ := (p.occupied_iff _ _ _ _).mp ht
      rw [Equiv.symm_apply_apply] at he
      refine put (.inl u) hu' ?_ ?_
      · change g.route m col ((H).units.place u).1 ((H).units.place u).2 = v
        rw [he]
        exact (c).site.injective (((c).moved col w b).symm.trans hs)
      · exact ((q).atom_station g m col u).trans ((congrArg
          (fun t => station ((q).stamp g m col t)) he).trans ((congrArg station (mark w b)).trans hk))
    · obtain ⟨t, rfl⟩ := ((c).marks _).mp ht
      exact put (.inr (.inl ⟨t, i⟩)) trivial
        ((c).site.injective (((c).gadget col t i).symm.trans hs)) ((role _ _).trans hk)
    · obtain ⟨e, rfl⟩ := ((c).untouched_iff _).mp ht
      refine put (Navigation.stubAtom (G := H) g m e.val i) ?_
        ((c).site.injective ((p.checker_at hu a ha g m ctl col e.val i).symm.trans hs))
        ((p.checker_key hu a ha g m ctl col e.val i).trans hk)
      refine ⟨e, ?_⟩
      cases i
      · exact .inl rfl
      · exact .inr rfl

end Unification.OmegaNetworks.Compression.Assembly.Scheme.Posting
end

/-! # Compact keys of incident spans before local numbering -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Navigation
open Coloring Packing History.Subround
open scoped Classical

variable {T F : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {h z d : ℕ}
  (P : Gadget F) {G : HostNet F L h (P.b * z)} {S : Scheme F} {r : S.format.obj}
  (q : Navigation G d S.e)
  {Δ D k : ℕ} {B' : ℝ} (g : Grouping G.N G.C Δ D k B' G.load)
  (m : Matching (g.ends G.src G.ix) (g.ends G.dst G.ix) G.ix) (i : g.Choice m P)
  (p : S.Presentation r G.diagram) (v : Site G.V h)

def portKey : PortMap.Port g m P G.units i p v → Bool × SpanKey d S.e h P.b
  | .inl u => (false, q.faceKey P G g m i p u.val)
  | .inr u => (true, q.hiddenKey g m P i u.val)

local notation "col" => g.layout m P i

theorem portKey_exterior (e : p.BorderSpan) (he : g.assign m P G.units i e.val.1 = v) :
    q.portKey P g m i p v (PortMap.exterior g m P G.units i p v e he) =
      (false, Emission.exterior (q.stamp g m col (G.units.place e.val.1)) e.val.2) := rfl

theorem portKey_demand (e : G.E) (t : Bool)
    (he : g.route m col (cond t (G.dst e) (G.src e)) (G.ix e) = v) :
    q.portKey P g m i p v (PortMap.demand g m P G.units i p v e t he) =
      (true, Emission.demand (q.tip g m col e t) t) := by cases t <;> rfl

theorem portKey_supply (e : g.Supply m P i) (t : Bool)
    (he : PortMap.supplySite g m P i e t = v) :
    q.portKey P g m i p v (PortMap.supply g m P G.units i p v e t he) =
      Emission.pointer col (q.eventTips g m col P i e) (eventKind g m P i e)
        (decide ((g.contact m col e).1 = (g.contact m col e).2)) t := by
  by_cases h : (g.contact m col e).1 = (g.contact m col e).2
  · rw [PortMap.supply, dite_eq_left h, decide_eq_true h]
    exact q.hidden_new g m P i e t
  · rw [PortMap.supply, dite_eq_right h, decide_eq_false h]
    exact q.visible_new P G g m i p ⟨e, h⟩ t

end Unification.OmegaNetworks.Compression.Assembly.Navigation
end

/-! # Recovering all hidden and visible keys from active records -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Navigation.Emission
open Coloring

variable {V : Type} {d h w ℓ b : ℕ} (nav : V → B d → V)
  (data : V → (Match.Input d h w w ℓ).obj) (col : Bool)

def oldAt (j : V × B (h + w)) (s : Bool) : V × B ℓ :=
  let ends := Match.localEnds nav data col j.1 j.2
  Match.readPath nav j.1 (cond s ends.2 ends.1)

def newAt (j : Match.Candidate V (h + w) b) (s : Bool) : V × B ℓ :=
  let ends := Match.paths nav data col j
  Match.readPath nav j.1.1 (cond s ends.2 ends.1)

end Unification.OmegaNetworks.Compression.Assembly.Navigation.Emission

namespace Unification.OmegaNetworks.Compression.Assembly.Scheme.Posting
open Coloring Packing Navigation.Emission Finset
open scoped Classical

variable {F T : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T}
  {h z : ℕ} {P : Gadget F} {S : Scheme F} {r : S.format.obj}
  {G : HostNet F L h (P.b * z)} (p : S.Posting r G)
  (hu : 0 < P.b * z) (a : ℕ) (ha : a ≤ h) {Δ D k : ℕ} {B' : ℝ}
  (g : Grouping (inGroup a G.N) (inGroup a G.C) Δ D k B' (G.regroup a ha).load)
  (m : Matchings a ha g) (ctl : p.Controls hu a ha g m) (i : g.Choice m P)

local notation "H" => G.regroup a ha
local notation "q" => p.navigation hu a ha
local notation "c" => p.chart hu a ha g m ctl
local notation "col" => g.layout m P i
local notation "data" => p.records a ha g m.color

local notation "nav" => p.groupNav a
local notation "candidate" => Match.Candidate (G.V × Cell a) (h - a + S.e) P.b

theorem oldAt_eq (t : (H).E) (s : Bool) :
    oldAt nav data col ((c).row t) s =
      (c).site (g.route m col (Scheme.side H t s) ((H).ix t)) := by
  have he := (c).endpoints col t
  cases s
  · exact congrArg Prod.fst he
  · exact congrArg Prod.snd he

theorem newAt_eq (t : g.Supply m P i) (s : Bool) :
    newAt nav data col ((c).event P i t) s =
      (c).site (cond s (g.contact m col t).2 (g.contact m col t).1) := by
  have he := (c).read_event P i col t
  cases s
  · exact congrArg Prod.fst he
  · exact congrArg Prod.snd he

theorem old_key (t : (H).E) (s : Bool) :
    let j := (c).row t
    (q).hiddenKey g m P i (cond s (.inr (.inl t)) (.inl t)) =
      demand (tipAt nav data (p.recv a ha) col j.1 j.2 s) s :=
  ((q).hidden_old g m P i t s).trans
    (congrArg (fun x => demand x s) (p.tip_eq hu a ha g m ctl col t s))

theorem supply_key (t : g.Supply m P i) (s : Bool) :
    let j := (c).event P i t
    (q).supplyKey g m col P i t s =
      supply col (supplyTips nav data (p.recv a ha) col j) j.2 s :=
  ((q).supply_eq g m col P i t s).trans (congrArg₂ (fun x y => supply col x y s)
    (p.eventTips_eq hu a ha g m ctl col P i t) (p.eventKind_eq hu a ha g m ctl P i t))

variable (shape : (G.V × Cell a) × B (h - a + S.e) → Fin 8 → ℕ)
  (code : ∀ t, shape ((p.chart hu a ha g m ctl).marked t) = g.profile m i t)
  (v : Site (G.V × Cell a) (h - a)) (j : Navigation.SpanKey S.d S.e (h - a) P.b)

private theorem in_window (t : g.Supply m P i) (s : Bool)
    (he : cond s (g.contact m col t).2 (g.contact m col t).1 = v) :
    ((c).event P i t).1.1 ∈ (q).neighborhood v.1 := by
  have hs := (q).window_supply g m col P i t s
  subst v
  rcases t with ⟨t, j, l⟩ | ⟨t, l⟩ <;> exact hs

include code in
theorem hidden_image :
    j ∈ univ.map ((q).hiddenNames g m P i v) ↔
      (∃ (t : (G.V × Cell a) × B (h - a + S.e)) (s : Bool),
        t.1 ∈ (q).neighborhood v.1 ∧ (Match.rows (data t.1)).active t.2 = true ∧ oldAt nav data col t s = (c).site v ∧
        demand (tipAt nav data (p.recv a ha) col t.1 t.2 s) s = j) ∨
      (∃ t : candidate, t.1.1 ∈ (q).neighborhood v.1 ∧ Match.enabled data shape t = true ∧
        newAt nav data col t false = (c).site v ∧ newAt nav data col t true = (c).site v ∧
        .inr (supply col (supplyTips nav data (p.recv a ha) col t) t.2 false) = j) := by
  have old := p.oldAt_eq hu a ha g m ctl i
  have new := p.newAt_eq hu a ha g m ctl i
  have first := p.old_key hu a ha g m ctl i
  have second := p.supply_key hu a ha g m ctl i
  have win (t : (H).E) (s : Bool) (he : g.route m col (Scheme.side H t s) ((H).ix t) = v) :
      ((c).row t).1 ∈ (q).neighborhood v.1 := by
    rw [← he]
    exact (q).window_end g m col t s
  constructor
  · intro hj
    obtain ⟨⟨t|t|t, ht⟩, _, he⟩ := mem_map.mp hj
    · exact .inl ⟨(c).row t, false, win t false (congrArg Prod.fst ht), ((c).active _).mpr ⟨t, rfl⟩,
        (old t false).trans (congrArg (c).site (congrArg Prod.fst ht)), (first t false).symm.trans he⟩
    · exact .inl ⟨(c).row t, true, win t true (congrArg Prod.fst ht), ((c).active _).mpr ⟨t, rfl⟩,
        (old t true).trans (congrArg (c).site (congrArg Prod.fst ht)), (first t true).symm.trans he⟩
    · exact .inr ⟨(c).event P i t, p.in_window hu a ha g m ctl i v t false (congrArg Prod.fst ht),
        ((c).enabled_iff P i shape code _).mpr ⟨t, rfl⟩,
        (new t false).trans (congrArg (c).site (congrArg Prod.fst ht)),
        (new t true).trans (congrArg (c).site (congrArg Prod.snd ht)),
        (congrArg Sum.inr (second t false).symm).trans he⟩
  · rintro (⟨j, s, _, hj, hv, he⟩|⟨j, _, hj, hv, hw, he⟩)
    · obtain ⟨t, rfl⟩ := ((c).active j).mp hj
      have hm := (c).site.injective ((old t s).symm.trans hv)
      have hloc : History.Subround.ends g m P i (cond s (.inr (.inl t)) (.inl t)) = (v, v) := by
        cases s <;> exact Prod.ext hm hm
      exact mem_map.mpr ⟨⟨_, hloc⟩, mem_univ _, (first t s).trans he⟩
    · obtain ⟨t, rfl⟩ := ((c).enabled_iff P i shape code j).mp hj
      have hloc : g.contact m col t = (v, v) := Prod.ext
        ((c).site.injective ((new t false).symm.trans hv))
        ((c).site.injective ((new t true).symm.trans hw))
      exact mem_map.mpr ⟨⟨.inr (.inr t), hloc⟩, mem_univ _, (congrArg Sum.inr (second t false)).trans he⟩

include code in
theorem visible_image :
    j ∈ univ.map ((q).visibleNames P H g m i p.toPresentation v) ↔
      (∃ (w : G.V × Cell a) (b : B (h - a)) (s : B S.e), w ∈ (q).neighborhood v.1 ∧
        (0 < (p.patternAt a ha w b).width 0 s ∧ (p.patternAt a ha w b).peer 0 s = none) ∧
        Match.follow nav w (Match.action col (data w) b) = (c).site v ∧
        exterior (stampAt nav data (p.recv a ha) col w b) s = j) ∨
      (∃ (t : candidate) (s : Bool), t.1.1 ∈ (q).neighborhood v.1 ∧
        Match.enabled data shape t = true ∧ newAt nav data col t s = (c).site v ∧
        newAt nav data col t false ≠ newAt nav data col t true ∧
        .inr (supply col (supplyTips nav data (p.recv a ha) col t) t.2 s) = j) := by
  have new := p.newAt_eq hu a ha g m ctl i
  have key := p.supply_key hu a ha g m ctl i
  have border (t : p.toPresentation.BorderSpan) := (q).visible_old P H g m i p.toPresentation t
  have loc (w : G.V × Cell a) (b : Cell (h - a)) :
      Match.follow nav w (Match.action col (data w) (cellIndex _ b)) = (c).site (g.route m col w b) :=
    (c).moved col w b
  constructor
  · intro hj
    obtain ⟨⟨t|⟨t, s⟩, ht⟩, _, he⟩ := mem_map.mp hj
    · let w := (H).units.place t.val.1
      change g.route m col w.1 w.2 = v at ht
      have win := (q).window_move g m col w.1 w.2
      refine .inl ⟨w.1, cellIndex _ w.2, t.val.2, ?_, ?_, (loc _ _).trans (congrArg (c).site ht), ?_⟩
      · rw [← ht]
        exact win
      · apply (p.border_iff a ha _ _ _).mpr
        exact ⟨t, by rw [Equiv.symm_apply_apply]; rfl, rfl⟩
      · exact (congrArg (fun z => exterior z t.val.2)
          (p.stamp_eq hu a ha g m ctl col w.1 w.2).symm).trans ((border t).symm.trans he)
    · refine .inr ⟨(c).event P i t.val, s, p.in_window hu a ha g m ctl i v t.val s ht,
        ((c).enabled_iff P i shape code _).mpr ⟨t.val, rfl⟩, (new t.val s).trans (congrArg (c).site ht),
        ?_, (congrArg Sum.inr (key t.val s).symm).trans he⟩
      exact fun e => t.property ((c).site.injective ((new t.val false).symm.trans (e.trans (new t.val true))))
  · rintro (⟨w, b, s, _, hb, hv, he⟩|⟨t, s, _, ht, hv, hw, he⟩)
    · obtain ⟨b, rfl⟩ := (cellIndex (h - a)).surjective b
      obtain ⟨j, hj, rfl⟩ := (p.border_iff a ha w _ s).mp hb
      rw [Equiv.symm_apply_apply] at hj
      have hroute := (c).site.injective ((loc w b).symm.trans hv)
      have hwhere : History.Subround.whereAt g m P (H).units i p.toPresentation (.inl j) = v := by
        change g.route m col ((H).units.place j.val.1).1 ((H).units.place j.val.1).2 = v
        rw [hj]
        exact hroute
      refine mem_map.mpr ⟨⟨.inl j, hwhere⟩, mem_univ _, (border j).trans ?_⟩
      rw [hj]
      exact (congrArg (fun z => exterior z j.val.2) (p.stamp_eq hu a ha g m ctl col w b)).trans he
    · obtain ⟨t, rfl⟩ := ((c).enabled_iff P i shape code t).mp ht
      have hne : (g.contact m col t).1 ≠ (g.contact m col t).2 := fun e =>
        hw ((new t false).trans ((congrArg (c).site e).trans (new t true).symm))
      have hwhere := (c).site.injective ((new t s).symm.trans hv)
      exact mem_map.mpr ⟨⟨.inr (⟨t, hne⟩, s), hwhere⟩, mem_univ _, (congrArg Sum.inr (key t s)).trans he⟩

end Unification.OmegaNetworks.Compression.Assembly.Scheme.Posting
end

/-! # Comparing destination names in two local coordinate systems -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Window
open Coloring Match Navigation.Emission
open scoped Classical

variable {V W X : Type} {d h e ℓ n : ℕ} {α : Env V X d h e ℓ} {β : Env W X d h e ℓ}

def Env.issuers (α : Env V X d h e ℓ) :=
  Finset.univ.image fun i : Option (B d) × Option (B d) =>
    let v := i.1.elim α.root (α.nav α.root)
    i.2.elim v (α.nav v)

theorem Related.issuers {v : V} (hv : v ∈ α.issuers) :
    ∃ w ∈ β.issuers, Related α β 2 v w := by
  obtain ⟨⟨i, j⟩, _, rfl⟩ := Finset.mem_image.mp hv
  refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (i, j)), ?_⟩
  have r : Related α β 0 α.root β.root := related_root
  cases i <;> cases j
  · exact r.widen (by decide)
  · exact (r.next _).widen (by decide)
  · exact (r.next _).widen (by decide)
  · exact (r.next _).next _

def Names (α : Env V X d h e ℓ) (β : Env W X d h e ℓ) (x : V × B ℓ) (y : W × B ℓ) :=
  Related α β 4 x.1 y.1 ∧ x.2 = y.2

theorem names_root (i : B ℓ) : Names α β (α.root, i) (β.root, i) :=
  ⟨related_root.widen (by decide), rfl⟩

variable (a : Agree α β 4) {v : V} {w : W} (r : Related α β 2 v w)

include a in
theorem Agree.identical {x x' : V × B ℓ} {y y' : W × B ℓ}
    (h₁ : Names α β x y) (h₂ : Names α β x' y') :
    x = x' ↔ y = y' := by
  rw [Prod.ext_iff, Prod.ext_iff, a.equal h₁.1 h₂.1, h₁.2, h₂.2]

include a r

theorem Agree.motion (c : Bool) (b : B h) :
    Names α β (follow α.nav v (action c (α.data v) b)) (follow β.nav w (action c (β.data w) b)) := by
  rw [(a.records r (by decide)).1]
  exact ⟨(r.follow _).widen (by decide), rfl⟩

omit a in
private theorem related_path (p : (Match.Path d ℓ).obj) :
    Names α β (readPath α.nav v p) (readPath β.nav w p) :=
  ⟨r.path p, rfl⟩

theorem Agree.gadget (c : Bool) (i : B (h + e)) (j : Fin 6) :
    Names α β (readPath α.nav v (localParties α.nav α.data c v i j))
      (readPath β.nav w (localParties β.nav β.data c w i j)) := by
  rw [a.parties r (by decide)]
  exact related_path r _

theorem Agree.oldAt (c : Bool) (i : B (h + e)) (s : Bool) :
    Names α β (oldAt α.nav α.data c (v, i) s) (oldAt β.nav β.data c (w, i) s) := by
  unfold Navigation.Emission.oldAt
  rw [a.ends r (by decide)]
  exact related_path r _

theorem Agree.newAt (c : Bool) (i : B (h + e)) {b : ℕ} (j : Kind b) (s : Bool) :
    Names α β (newAt α.nav α.data c ((v, i), j) s) (newAt β.nav β.data c ((w, i), j) s) := by
  unfold Navigation.Emission.newAt
  rw [a.paths r (by decide)]
  exact related_path r _

theorem Agree.untouched (i : B (h + e)) :
    Match.untouched α.data (v, i) = Match.untouched β.data (w, i) := by
  simp only [Match.untouched, (a.records r (by decide)).1]

theorem Agree.enabled (f : X → B (h + e) → Fin 8 → ℕ) (i : B (h + e)) {b : ℕ} (j : Kind b) :
    Match.enabled α.data (fun t => f (α.extra t.1) t.2) ((v, i), j) =
      Match.enabled β.data (fun t => f (β.extra t.1) t.2) ((w, i), j) := by
  rcases j with ⟨j, k⟩|k
  · simp only [Match.enabled, (a.records r (by decide)).1, (a.records r (by decide)).2.2]
  · exact a.untouched r i

end Unification.OmegaNetworks.Compression.Assembly.Window
end

/-!
# Receipt lists depend only on the rooted window

The candidate issuer is at distance at most two. Reading either of
its endpoints needs at most two more hops. Raw names are compared
locally, without storing absolute host addresses.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Window
open Coloring Navigation Navigation.Emission Match
open scoped Classical

variable {V W X F : Type} {d h e ℓ k b : ℕ} {α : Env V X d h e ℓ} {β : Env W X d h e ℓ}

private theorem issuer_exists {f : V → Prop} {g : W → Prop}
    (hh : ∀ v w, Related α β 2 v w → (f v ↔ g w)) :
    (∃ v ∈ α.issuers, f v) ↔ ∃ w ∈ β.issuers, g w := by
  constructor
  · rintro ⟨v, hv, hf⟩
    obtain ⟨w, hw, r⟩ := Related.issuers (β := β) hv
    exact ⟨w, hw, (hh v w r).mp hf⟩
  · rintro ⟨w, hw, hg⟩
    obtain ⟨v, hv, p, hp, e, f⟩ := Related.issuers (β := α) hw
    exact ⟨v, hv, (hh v w ⟨p, hp, f, e⟩).mpr hg⟩

private theorem row_exists {A : Type} {f : V × A → Prop} {g : W × A → Prop}
    (hh : ∀ v w, Related α β 2 v w → ∀ i, f (v, i) ↔ g (w, i)) :
    (∃ v, v.1 ∈ α.issuers ∧ f v) ↔ ∃ w, w.1 ∈ β.issuers ∧ g w := by
  simp only [Prod.exists, exists_and_left]
  exact issuer_exists fun v w r => exists_congr (hh v w r)

private theorem event_exists {A Z : Type} {f : (V × A) × Z → Prop} {g : (W × A) × Z → Prop}
    (hh : ∀ v w, Related α β 2 v w → ∀ i j, f ((v, i), j) ↔ g ((w, i), j)) :
    (∃ v, v.1.1 ∈ α.issuers ∧ f v) ↔ ∃ w, w.1.1 ∈ β.issuers ∧ g w := by
  simp only [Prod.exists, exists_and_left]
  exact issuer_exists fun v w r => exists_congr fun i => exists_congr (hh v w r i)

variable (pattern : X → B h → Pattern F d k e) (shape : X → B (h + e) → Fin 8 → ℕ)

namespace Env
variable (α : Env V X d h e ℓ) (col : Bool) (u : B ℓ)

def atoms (j : AtomKey d e h) : Prop :=
  (∃ w ∈ α.issuers, ∃ i,
    (∃ k, 0 < (pattern (α.extra w) i).width 0 k) ∧
    follow α.nav w (action col (α.data w) i) = (α.root, u) ∧
    station (α.stamp col w i) = j) ∨
  (∃ t : V × B (h + e), t.1 ∈ α.issuers ∧ ∃ i,
    (rows (α.data t.1)).control.1 t.2 = true ∧
    readPath α.nav t.1 (localParties α.nav α.data col t.1 t.2 i) = (α.root, u) ∧
    party col (α.tips col t.1 t.2) i = j) ∨
  (∃ t : V × B (h + e), t.1 ∈ α.issuers ∧ ∃ s : Bool, untouched α.data t = true ∧
    oldAt α.nav α.data col t s = (α.root, u) ∧ checker (α.tip col t.1 t.2 s).1 = j)

def hidden (j : SpanKey d e h b) : Prop :=
  (∃ (t : V × B (h + e)) (s : Bool), t.1 ∈ α.issuers ∧ (rows (α.data t.1)).active t.2 = true ∧
    oldAt α.nav α.data col t s = (α.root, u) ∧ demand (α.tip col t.1 t.2 s) s = j) ∨
  (∃ t : Candidate V (h + e) b, t.1.1 ∈ α.issuers ∧
    enabled α.data (fun t => shape (α.extra t.1) t.2) t = true ∧
    newAt α.nav α.data col t false = (α.root, u) ∧ newAt α.nav α.data col t true = (α.root, u) ∧
    .inr (supply col (α.supplies col t) t.2 false) = j)

def visible (j : SpanKey d e h b) : Prop :=
  (∃ (w : V) (i : B h) (t : B e), w ∈ α.issuers ∧
    (0 < (pattern (α.extra w) i).width 0 t ∧ (pattern (α.extra w) i).peer 0 t = none) ∧
    follow α.nav w (action col (α.data w) i) = (α.root, u) ∧
    exterior (α.stamp col w i) t = j) ∨
  (∃ (t : Candidate V (h + e) b) (s : Bool), t.1.1 ∈ α.issuers ∧
    enabled α.data (fun t => shape (α.extra t.1) t.2) t = true ∧
    newAt α.nav α.data col t s = (α.root, u) ∧
    newAt α.nav α.data col t false ≠ newAt α.nav α.data col t true ∧
    .inr (supply col (α.supplies col t) t.2 s) = j)
end Env

variable (a : Agree α β 4) (col : Bool) (u : B ℓ)
include a

theorem Agree.atoms (j : AtomKey d e h) :
    α.atoms pattern col u j ↔ β.atoms pattern col u j := by
  unfold Env.atoms
  refine or_congr ?_ (or_congr ?_ ?_)
  · refine issuer_exists fun v w r => exists_congr fun i => ?_
    rw [a.identical (a.motion r col i) (names_root u), a.stamp r (by decide),
      (a.records r (by decide)).2.2]
  · refine row_exists fun v w r i => exists_congr fun t => ?_
    rw [a.identical (a.gadget r col i t) (names_root u), a.tips r (by decide),
      (a.records r (by decide)).1]
  · refine row_exists fun v w r i => exists_congr fun t => ?_
    rw [a.identical (a.oldAt r col i t) (names_root u), a.tip r (by decide), a.untouched r]

theorem Agree.hidden (j : SpanKey d e h b) :
    α.hidden shape col u j ↔ β.hidden shape col u j := by
  unfold Env.hidden
  refine or_congr ?_ ?_
  · simp only [exists_and_left]
    refine row_exists fun v w r i => and_congr (by rw [(a.records r (by decide)).1])
      (exists_congr fun t => ?_)
    rw [a.identical (a.oldAt r col i t) (names_root u), a.tip r (by decide)]
  · refine event_exists fun v w r i t => ?_
    rw [a.identical (a.newAt r col i t false) (names_root u),
      a.identical (a.newAt r col i t true) (names_root u), a.enabled r, a.supplies r (by decide)]

theorem Agree.visible (j : SpanKey d e h b) :
    α.visible pattern shape col u j ↔ β.visible pattern shape col u j := by
  unfold Env.visible
  refine or_congr ?_ ?_
  · simp only [exists_and_left]
    refine issuer_exists fun v w r => exists_congr fun i => exists_congr fun t => ?_
    rw [a.identical (a.motion r col i) (names_root u), a.stamp r (by decide),
      (a.records r (by decide)).2.2]
  · simp only [exists_and_left]
    refine event_exists fun v w r i t => and_congr (by rw [a.enabled r]) (exists_congr fun s => ?_)
    simp only [ne_eq]
    rw [a.identical (a.newAt r col i t s) (names_root u),
      not_congr (a.identical (a.newAt r col i t false) (a.newAt r col i t true)),
      a.supplies r (by decide)]

end Unification.OmegaNetworks.Compression.Assembly.Window
end

/-! # Recovering the three compact-name dictionaries from a local window -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly
open Coloring Packing Finset
open scoped Classical

namespace Window

abbrev Lists (d w h b : ℕ) := Finset (Navigation.AtomKey d w h) ×
  Finset (Navigation.SpanKey d w h b) × Finset (Navigation.SpanKey d w h b)

variable {V W X F : Type} {d h e ℓ k b : ℕ}
  (pattern : X → B h → Pattern F d k e) (shape : X → B (h + e) → Fin 8 → ℕ)

def Env.lists (α : Env V X d h e ℓ) (col : Bool) (key : B ℓ) : Lists d e h b :=
  (univ.filter (α.atoms pattern col key), univ.filter (α.hidden shape col key),
    univ.filter (α.visible pattern shape col key))

theorem Agree.lists {α : Env V X d h e ℓ} {β : Env W X d h e ℓ} (ha : Agree α β 4)
    (col : Bool) (key : B ℓ) :
    α.lists (b := b) pattern shape col key = β.lists pattern shape col key := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · ext i
    simp only [Env.lists, mem_filter, mem_univ, true_and]
    exact ha.atoms pattern _ _ _
  · ext i
    simp only [Env.lists, mem_filter, mem_univ, true_and]
    exact ha.hidden shape _ _ _
  · ext i
    simp only [Env.lists, mem_filter, mem_univ, true_and]
    exact ha.visible pattern shape _ _ _

end Window

namespace Scheme.Posting

variable {F T : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T}
  {h z : ℕ} {P : Gadget F} {S : Scheme F} {r : S.format.obj}
  {G : HostNet F L h (P.b * z)} (p : S.Posting r G)
  (hu : 0 < P.b * z) (a : ℕ) (ha : a ≤ h) {Δ D k : ℕ} {B' : ℝ}
  (g : Grouping (inGroup a G.N) (inGroup a G.C) Δ D k B' (G.regroup a ha).load)
  (m : Matchings a ha g) (ctl : p.Controls hu a ha g m) (i : g.Choice m P)

local notation "H" => G.regroup a ha
local notation "q" => p.navigation hu a ha
local notation "c" => p.chart hu a ha g m ctl
local notation "col" => g.layout m P i

abbrev Detail (S : Scheme F) (J : Type) (n : ℕ) :=
  (B n → B S.ℓ) × (B (n + S.e) → J)

variable {J : Type} (selector : (G.V × Cell a) × B (h - a + S.e) → J)
  (profile : J → Fin 8 → ℕ) (v : Site (G.V × Cell a) (h - a))

def environment : Window.Env (G.V × Cell a) (Detail S J (h - a)) S.d (h - a) S.e (h - a + 1) where
  root := v.1
  nav := p.groupNav a
  data := p.records a ha g m.color
  recv := p.recv a ha
  extra w := (fun b => (r (p.host w.1)).2 (p.block ((splitCell a ha).symm (w.2, (cellIndex _).symm b))),
    fun j => selector (w, j))

def dictionaries : Window.Lists S.d S.e (h - a) P.b :=
  (univ.map ((q).atomNames g m col v), univ.map ((q).hiddenNames g m P i v),
    univ.map ((q).visibleNames P H g m i p.toPresentation v))

theorem dictionaries_eq (code : ∀ t, profile (selector ((c).marked t)) = g.profile m i t) :
    p.dictionaries hu a ha g m i v =
      (p.environment a ha g m selector v).lists
        (fun t b => S.decode (t.1 b)) (fun t j => profile (t.2 j)) col (intervalCode _ v.2) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · ext j
    simp only [dictionaries, Window.Env.lists, mem_filter, mem_univ, true_and]
    exact p.atom_image hu a ha g m ctl col v j
  · ext j
    simp only [dictionaries, Window.Env.lists, mem_filter, mem_univ, true_and]
    exact p.hidden_image hu a ha g m ctl i (profile ∘ selector) code v j
  · ext j
    simp only [dictionaries, Window.Env.lists, mem_filter, mem_univ, true_and]
    exact p.visible_image hu a ha g m ctl i (profile ∘ selector) code v j

end Scheme.Posting
end Unification.OmegaNetworks.Compression.Assembly
end

/-!
# Comparing two contracted occurrences

Each occurrence may come from a different original diagram and group.
Only the common pattern menu, gadget and scales are shared.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly
open Coloring Packing
open scoped Classical

variable {F : Type} [Field F]

abbrev ChoiceTag (P : Gadget F) := Option (Fin P.copies × ↥P.shapes)

def profileOf (P : Gadget F) : ChoiceTag P → Fin 8 → ℕ :=
  fun q => q.elim (fun _ => 0) (fun i => i.2.val)

structure State (S : Scheme F) (P : Gadget F) (a h z Δ D k : ℕ) (B' : ℝ) where
  T : Type
  [finite : Fintype T]
  x : Wire
  y : Wire
  L : Fringe x y T
  G : HostNet F L h (P.b * z)
  r : S.format.obj
  p : S.Posting r G
  ha : a ≤ h
  hz : 0 < z
  g : Grouping (inGroup a G.N) (inGroup a G.C) Δ D k B' (G.regroup a ha).load
  m : Scheme.Posting.Matchings a ha g
  ctl : p.Controls (Nat.mul_pos P.pos hz) a ha g m
  i : g.Choice m P
  selector : (G.V × Cell a) × B (h - a + S.e) → ChoiceTag P
  selected : ∀ t, selector ((p.chart (Nat.mul_pos P.pos hz) a ha g m ctl).marked t) = some (i t)
  v : Site (G.V × Cell a) (h - a)

attribute [instance] State.finite

theorem Window.Agree.restrict {V W X : Type} {d h e ℓ m n : ℕ}
    {α : Window.Env V X d h e ℓ} {β : Window.Env W X d h e ℓ} (h : Window.Agree α β n)
    (hm : m ≤ n) : Window.Agree α β m :=
  ⟨fun _ _ hp hq => h.same _ _ (hp.trans hm) (hq.trans hm),
   fun _ hp => h.data _ (hp.trans hm), fun _ hp => h.recv _ (hp.trans hm),
   fun _ hp => h.extra _ (hp.trans hm)⟩

namespace State
variable {S : Scheme F} {P : Gadget F} {a h z Δ D k : ℕ} {B' : ℝ}
    (u v : State S P a h z Δ D k B')

include u in
theorem hu : 0 < P.b * z := Nat.mul_pos P.pos u.hz

abbrev H := u.G.regroup a u.ha
abbrev q := u.p.navigation u.hu a u.ha
abbrev c := u.p.chart u.hu a u.ha u.g u.m u.ctl
abbrev col := u.g.layout u.m P u.i
abbrev env := u.p.environment a u.ha u.g u.m u.selector u.v
abbrev lists := u.p.dictionaries u.hu a u.ha u.g u.m u.i u.v

theorem code (t : u.m.items) : profileOf P (u.selector (u.c.marked t)) = u.g.profile u.m u.i t := by
  rw [show u.selector (u.c.marked t) = some (u.i t) from u.selected t]
  rfl

structure Same (n : ℕ) : Prop where
  agree : Window.Agree u.env v.env n
  layout : u.col = v.col
  key : intervalCode _ u.v.2 = intervalCode _ v.v.2

variable {u v} {n : ℕ}

theorem Same.symm (h : u.Same v n) : v.Same u n := ⟨h.agree.symm, h.layout.symm, h.key.symm⟩

theorem Same.lists (e : u.Same v n) (hn : 4 ≤ n) : u.lists = v.lists := by
  have hu := u.p.dictionaries_eq u.hu a u.ha u.g u.m u.ctl u.i u.selector (profileOf P) u.v u.code
  have hv := v.p.dictionaries_eq v.hu a v.ha v.g v.m v.ctl v.i v.selector (profileOf P) v.v v.code
  refine hu.trans (Eq.trans ?_ hv.symm)
  rw [show u.g.layout u.m P u.i = v.g.layout v.m P v.i from e.layout, e.key]
  exact (e.agree.restrict hn).lists _ _ _ _

end State
end Unification.OmegaNetworks.Compression.Assembly
end

/-! # Eliminating the private join variables of a routed wire -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Spectral.Packet.Rule

open Classical
variable {K S E X Y : Type} [Field K] [Fintype S] [Fintype E] [Fintype X] [Fintype Y]

/-- If nonzero contributions force a single setting of every local
joining bit, the serial sum is the product at that setting. -/
theorem series_eval {a b c : E → S} {W : X → S × S} {U : Y → S × S}
    (hf : Rule K (fun e => (a e, b e)) (fun _ : Unit => W))
    (hg : Rule K (fun e => (b e, c e)) (fun _ : Unit => U))
    (v : S) (x y : E → Bool) (u : X ⊕ Y → Bool) (k : E → Bool)
    (hp : ∀ t, hf.entry () v x t (u ∘ Sum.inl) ≠ 0 → hg.entry () v t y (u ∘ Sum.inr) ≠ 0 →
      ∀ e, b e = v → t e = k e) :
    (hf.series hg).entry () v x y u =
      hf.entry () v x k (u ∘ Sum.inl) * hg.entry () v k y (u ∘ Sum.inr) := by
  let T := {e // b e = v}
  let fill (t : T → Bool) (e : E) := if h : b e = v then t ⟨e, h⟩ else false
  let z (e : T) := k e.1
  change (∑ t, hf.entry () v x (fill t) (u ∘ Sum.inl) * hg.entry () v (fill t) y (u ∘ Sum.inr)) = _
  rw [Fintype.sum_eq_single z]
  · have he (e) (h : b e = v) : fill z e = k e := by simp [fill, h, z]
    apply congrArg₂ (· * ·)
    · exact hf.local' _ _ _ _ _ _ _ _ (fun _ _ => rfl) he (fun _ _ => rfl)
    · exact hg.local' _ _ _ _ _ _ _ _ he (fun _ _ => rfl) (fun _ _ => rfl)
  · intro t ht
    by_contra hn
    apply ht
    funext e
    have hh := hp (fill t) (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn) e.val e.property
    simpa only [fill, dite_eq_left e.property] using hh

theorem path_entry (D : ℕ → E → S) (n : ℕ) (v : S) (x y : E → Bool) (z : Fin n × E → Bool) :
    (Rule.path K D n).entry () v x y z =
      if ∀ (i : Fin (n + 1)) e, D i.val e = v →
        Fin.cons (α := fun _ => E → Bool) x (Function.curry z) i e =
          Fin.snoc (α := fun _ => E → Bool) (Function.curry z) y i e then 1 else 0 := rfl

theorem path_head (D : ℕ → E → S) {n : ℕ} (v : S) (x y : E → Bool) (z : Fin (n + 1) × E → Bool)
    (hn : (Rule.path K D (n + 1)).entry () v x y z ≠ 0) (e : E) (he : D 0 e = v) :
    x e = z (0, e) := by
  rw [path_entry] at hn
  split at hn
  · rename_i h
    simpa [Fin.snoc] using h 0 e he
  · contradiction

end Unification.OmegaNetworks.Compression.Spectral.Packet.Rule
end

/-!
# Products of trivalent tables on named bits

Collect all factors with the same ordered triple of inputs by
pointwise multiplication. Over a finite field the resulting table
of coefficients has a cubic description length.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.History.Reset

open Classical Finset
variable (F J : Type) [Field F] [Fintype J]

abbrev Triple := Fin 3 → Option J
abbrev Tables := Triple J → (Fin 3 → Bool) → F
def readBit (x : J → Bool) (s : Option J) : Bool := s.elim false x

def evaluate (c : Tables F J) (x : J → Bool) := ∏ j, c j (readBit J x ∘ j)

def simple : Submonoid ((J → Bool) → F) where
  carrier := Set.range (evaluate F J)
  one_mem' := ⟨1, by ext; simp [evaluate]⟩
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a * b, by ext; simp [evaluate, prod_mul_distrib]⟩

def tripleCost [Fintype F] := (Fintype.card J + 1) ^ 3 * 8 * Nat.clog 2 (Fintype.card F)

omit [Field F] in
theorem triple_bound [Fintype F] : Fintype.card (Tables F J) ≤ 2 ^ tripleCost F J := by
  simp only [Tables, Triple, Fintype.card_fun, Fintype.card_option, Fintype.card_fin, Fintype.card_bool]
  unfold tripleCost
  rw [mul_comm _ (Nat.clog _ _), pow_mul (2 : ℕ), ← pow_mul]
  rw [mul_comm (2 ^ 3)]
  exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _

variable {F J}

theorem one_table (j : Triple J) (g : (Fin 3 → Bool) → F) :
    (fun x => g (readBit J x ∘ j)) ∈ simple F J := by
  refine ⟨fun k z => if k = j then g z else 1, ?_⟩
  ext x
  simp [evaluate]

theorem local_table {I : Type} [Fintype I] (f : (J → Bool) → F) (a : I → Option J)
    (hb : Fintype.card I ≤ 3)
    (hf : ∀ x y, (∀ j, readBit J x (a j) = readBit J y (a j)) → f x = f y) :
    f ∈ simple F J := by
  obtain ⟨e⟩ : Nonempty (I ↪ Fin 3) := Function.Embedding.nonempty_of_card_le (by simpa using hb)
  let addr := Function.extend e a (fun _ => none)
  let pull (x : J → Bool) := readBit J x ∘ addr
  have he (x y : J → Bool) (h : pull x = pull y) : f x = f y := by
    apply hf
    intro i
    simpa only [pull, Function.comp_apply, addr, e.injective.extend_apply] using congrFun h (e i)
  let k (t : Fin 3 → Bool) := f (Function.invFun pull t)
  have h := one_table addr k
  convert h using 1
  funext x
  exact he _ _ (Function.invFun_eq ⟨x, rfl⟩).symm

theorem prod_simple {I : Type} (S : Finset I) (f : I → (J → Bool) → F)
    (hf : ∀ i ∈ S, f i ∈ simple F J) :
    (fun x => ∏ i ∈ S, f i x) ∈ simple F J := by
  convert (simple F J).prod_mem hf using 1
  ext
  exact (Finset.prod_apply ..).symm

theorem check_simple (a b : Option J) :
    (fun x => if readBit J x a = readBit J x b then (1 : F) else 0) ∈ simple F J :=
  one_table ![a, b, none] (fun t => if t 0 = t 1 then 1 else 0)

end Unification.OmegaNetworks.Compression.Assembly.History.Reset
end

/-! # A local description of a reset station -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.History.Reset

open Coloring
open scoped Classical
variable {F : Type} [Field F]

abbrev Addr (e : ℕ) := B e ⊕ B e
abbrev Control (S : Scheme F) (e : ℕ) := Bool × B S.k × (B S.e → Addr e)
abbrev Shape (S : Scheme F) (e : ℕ) := Fin (2 ^ e + 1) × (B e → Control S e) × Tables F (Addr e)
abbrev Recipe (S : Scheme F) (e : ℕ) := Shape S e × (B e → B S.ℓ)

variable {S : Scheme F} {e : ℕ}

def fetch {n u : ℕ} (x : B e → ℕ → Bool) (y : Fin n × Fin u → Bool) : Addr e → ℕ → Bool
  | .inl i, j => x i j
  | .inr i, j => if h : i.val < n ∧ j < u then y (⟨i, h.1⟩, ⟨j, h.2⟩) else false

def prior (o : B S.ℓ ≃ B S.ℓ) (c : Control S e) (t : B S.ℓ) (f : Addr e → ℕ → Bool) : F :=
  if c.1 then (S.decode (o.symm t)).value c.2.1 (fun i j => f (c.2.2 i) j.val) else 1

def run (o : B S.ℓ ≃ B S.ℓ) (u : ℕ) (r : Recipe S e) (x : B e → ℕ → Bool) : F :=
  ∑ y : Fin r.1.1.val × Fin u → Bool,
    (∏ i : B e, prior o (r.1.2.1 i) (r.2 i) (fetch x y)) *
      ∏ j : Fin u, evaluate F (Addr e) r.1.2.2 (fun i => fetch x y i j.val)

end Unification.OmegaNetworks.Compression.Assembly.History.Reset
end

/-!
# Canonical labels for reset tables

A recipe stores fixed-size controls and the old labels at their actual
bit lengths. Choosing the least label for a function makes the emitted
record independent of the recipe witnessing its length bound.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.History.Reset

open Coloring
open scoped Classical

variable {F : Type} [Fintype F] (S : Scheme F) (e : ℕ)

def shapeWidth := e + 1 + 2 ^ e * (1 + S.k + 2 ^ S.e * (e + 1)) + tripleCost F (Addr e)
def overhead := shapeWidth S e + 2 ^ e * Dense.used S.ℓ

private theorem card_addr : Fintype.card (Addr e) = 2 ^ (e + 1) := by
  simp only [Addr, B, Fintype.card_sum, Fintype.card_fin, pow_succ, mul_two]

omit [Fintype F] in
private theorem card_control : Fintype.card (Control S e) = 2 ^ (1 + S.k + 2 ^ S.e * (e + 1)) := by
  simp only [Control, Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, card_addr, B, Fintype.card_fin]
  rw [← pow_mul, mul_comm (e + 1), pow_add, pow_add, pow_one, mul_assoc]

omit [Fintype F] in
private theorem card_controls : Fintype.card (B e → Control S e) = 2 ^ (2 ^ e * (1 + S.k + 2 ^ S.e * (e + 1))) := by
  rw [Fintype.card_fun, card_control, ← pow_mul, mul_comm]
  simp only [B, Fintype.card_fin]

private theorem prod_bound (A B C : Type) [Fintype A] [Fintype B] [Fintype C] (a b c : ℕ)
    (ha : Fintype.card A ≤ 2 ^ a) (hb : Fintype.card B ≤ 2 ^ b) (hc : Fintype.card C ≤ 2 ^ c) :
    Fintype.card (A × B × C) ≤ 2 ^ (a + b + c) := by
  rw [Fintype.card_prod, Fintype.card_prod, pow_add, pow_add, mul_assoc]
  exact Nat.mul_le_mul ha (Nat.mul_le_mul hb hc)

private theorem tables_bound (J : Type) [Fintype J] (I : Fintype (Tables F J)) :
    @Fintype.card _ I ≤ 2 ^ tripleCost F J := by
  convert! triple_bound F J using 2

theorem shape_bound : Fintype.card (Shape S e) ≤ 2 ^ shapeWidth S e := by
  have hn : Fintype.card (Fin (2 ^ e + 1)) ≤ 2 ^ (e + 1) := by
    rw [Fintype.card_fin, pow_succ, mul_two]
    exact Nat.add_le_add_left (Nat.two_pow_pos _) _
  exact prod_bound _ _ _ _ _ _ hn (card_controls S e).le (tables_bound (Addr e) inferInstance)

private def shapeCode : Shape S e ↪ B (shapeWidth S e) :=
  (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb (shape_bound S e))

variable {S e}

def recipeCode (r : Recipe S e) := Dense.pack (shapeCode S e r.1, r.2)

private theorem recipeCode_inj : Function.Injective (recipeCode (S := S) (e := e)) := by
  intro r s h
  obtain ⟨ha, hb⟩ := Prod.mk.inj (Dense.injective h)
  exact Prod.ext ((shapeCode S e).injective ha) hb

theorem recipe_length (r : Recipe S e) :
    Dense.used (recipeCode r) ≤ overhead S e + Dense.cost r.2 := by
  simpa only [recipeCode, overhead, Dense.header, B, Fintype.card_fin] using
    Dense.length (shapeCode S e r.1, r.2)

variable [Field F] (o : B S.ℓ ≃ B S.ℓ) (u cap : ℕ)

def decoder (c : B cap) : (B e → ℕ → Bool) → F :=
  run o u (Function.invFun (recipeCode (S := S) (e := e)) c.val)

variable (target : (B e → ℕ → Bool) → F)

private def candidates := Finset.univ.filter (fun c : B cap => decoder o u cap c = target)

def canonical : B cap :=
  if h : (candidates o u cap target).Nonempty then (candidates o u cap target).min' h else 0

variable {o u cap target}

theorem canonical_spec (r : Recipe S e) (hr : run o u r = target)
    (hc : overhead S e + Dense.cost r.2 ≤ cap) :
    decoder o u cap (canonical o u cap target) = target ∧
      Dense.used (canonical o u cap target).val ≤ overhead S e + Dense.cost r.2 := by
  let c : B cap := ⟨recipeCode r, Dense.used_le.mp ((recipe_length r).trans hc)⟩
  let t := candidates o u cap target
  have ht : c ∈ t := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change run o u (Function.invFun recipeCode (recipeCode r)) = target
    rw [Function.leftInverse_invFun recipeCode_inj r]
    exact hr
  have hn : t.Nonempty := ⟨c, ht⟩
  have he : canonical o u cap target = t.min' hn := dite_eq_left hn
  rw [he]
  refine ⟨(Finset.mem_filter.mp (t.min'_mem hn)).2, Dense.used_le.mpr ?_⟩
  exact lt_of_le_of_lt (t.min'_le c ht) (Dense.used_le.mp (recipe_length r))

end Unification.OmegaNetworks.Compression.Assembly.History.Reset
end

/-!
# Short tags for a contracted table

Keep the short pointer rows intact. Only the recursively generated
labels need variable-length packing. Unoccupied slots use the zero
tag and so consume no tag bits.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.History
open Coloring
open scoped Classical
variable {F A T : Type} {m e l s d : ℕ}

namespace Dense

def split (c : (code m e l s d).obj) : B (code m e 0 s d).width × (B m → B l) :=
  ((code m e 0 s d).serial (c.1, fun i => ((c.2 i).1, 0, (c.2 i).2.2)), fun i => (c.2 i).2.1)

private theorem split_inj : Function.Injective (split (m := m) (e := e) (l := l) (s := s) (d := d)) := by
  intro x y h
  obtain ⟨a, b⟩ := Prod.mk.inj h
  obtain ⟨u, v⟩ := Prod.mk.inj ((code m e 0 s d).serial.injective a)
  refine Prod.ext u (funext fun i => ?_)
  have he := congrFun v i
  exact Prod.ext (Prod.mk.inj he).1 (Prod.ext (congrFun b i) (Prod.mk.inj (Prod.mk.inj he).2).2)

def index (c : (code m e l s d).obj) := pack (split c)

theorem index_inj : Function.Injective (index (m := m) (e := e) (l := l) (s := s) (d := d)) :=
  injective.comp split_inj

def overhead (m e l s d : ℕ) := (code m e 0 s d).width + 2 ^ m * used l

theorem index_length (c : (code m e l s d).obj) :
    used (index c) ≤ overhead m e l s d + ∑ i, used ((c.2 i).2.1).val := by
  simpa only [index, overhead, header, cost, split, B, Fintype.card_fin] using length (split c)

/-- Only tags below the chosen limit are requested. On other inputs
the computation may return a dummy value. -/
def encode (q : ℕ) (c : (code m e l s d).obj) : B q :=
  if h : index c < 2 ^ q then ⟨index c, h⟩ else 0

def unpack (q : ℕ) (v : B q) : (code m e l s d).obj :=
  Function.invFun index v.val

theorem encode_val {q : ℕ} {c : (code m e l s d).obj} (h : used (index c) ≤ q) :
    (encode q c).val = index c := by simp [encode, used_le.mp h]

theorem unpack_encode {q : ℕ} {c : (code m e l s d).obj} (h : used (index c) ≤ q) :
    unpack q (encode q c) = c := by
  rw [unpack, encode_val h]
  exact Function.leftInverse_invFun index_inj c

end Dense

namespace Packed
variable [Fintype A] (p : Packed A T e l s d) (g : A ↪ B m) (f : T ↪ B e)

theorem index_length :
    Dense.used (Dense.index (p.encode g f)) ≤
      Dense.overhead m e l s d + ∑ i, Dense.used (p.tag i).val := by
  refine (Dense.index_length _).trans_eq (congrArg _ ?_)
  symm
  refine Fintype.sum_of_injective g g.injective _ _ ?_ ?_
  · intro j hj
    simp only [encode, Function.extend_apply' _ _ _ hj]
    exact Dense.used_zero
  · intro i
    rw [store]

theorem unpack_encode {q : ℕ} (h : Dense.overhead m e l s d + (∑ i, Dense.used (p.tag i).val) ≤ q) :
    Dense.unpack q (Dense.encode q (p.encode g f)) = p.encode g f :=
  Dense.unpack_encode ((p.index_length g f).trans h)

end Packed
end Unification.OmegaNetworks.Compression.Assembly.History
end

/-!
# Local records for a wire-saving step

The decoder reads only the block record. Global names appear in the
host's common neighbor array. The vacant record has no arguments
and weight one, including in positive characteristic.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.History.Post
open Coloring

/-- Length index, direction, attached flag, neighbor slot, peer slot. -/
abbrev field (d e ℓ : ℕ) : Format :=
  .pair (.addr ℓ) (.pair .bit (.pair .bit (.pair (.addr d) (.addr e))))

abbrev record (d e ℓ : ℕ) (Y : Format) : Format :=
  .pair .bit (.pair (.vec e (field d e ℓ)) Y)

theorem width_record (d e ℓ : ℕ) (Y : Format) :
    (record d e ℓ Y).width = 1 + (2 ^ e * (ℓ + (1 + (1 + (d + e)))) + Y.width) := by
  simp [record, field]

variable {F : Type} [Field F] {m d h e l s ℓ a : ℕ} {Y : Format}

abbrev unused : (field d e ℓ).obj := (0, false, false, 0, 0)

def vacant : (record d e ℓ Y).obj := (false, fun _ => unused, Y.serial.symm 0)

def pattern (M : Menu F l s ℓ) (unpack : Y.obj → (code a e l s ℓ).obj)
    (r : (record d e ℓ Y).obj) : Pattern F d 0 e where
  width _ t := M.length (r.2.1 t).1
  direction _ t := (r.2.1 t).2.1
  peer _ t := if (r.2.1 t).2.2.1 then some ((r.2.1 t).2.2.2.1, 0, (r.2.1 t).2.2.2.2) else none
  value _ x := if r.1 then M.decode (fun t => M.length (r.2.1 t).1) (unpack r.2.2) (fun i => x i.1 i.2) else 1

abbrev scheme (m d h e : ℕ) (Y : Format) (M : Menu F l s ℓ)
    (unpack : Y.obj → (code a e l s ℓ).obj) : Scheme F :=
  ⟨m, d, h, 0, e, (record d e ℓ Y).width, pattern M unpack ∘ (record d e ℓ Y).serial.symm⟩

def write (M : Menu F l s ℓ) (unpack : Y.obj → (code a e l s ℓ).obj)
    (nav : B m → B d → B m) (R : B m → B h → (record d e ℓ Y).obj) :
    (scheme m d h e Y M unpack).format.obj :=
  fun v => (nav v, (record d e ℓ Y).serial ∘ R v)

theorem read_write (M : Menu F l s ℓ) (unpack : Y.obj → (code a e l s ℓ).obj)
    (nav : B m → B d → B m) (R : B m → B h → (record d e ℓ Y).obj)
    (v : (scheme m d h e Y M unpack).Vtx) :
    (scheme m d h e Y M unpack).pattern (write M unpack nav R) v = pattern M unpack (R v.1 v.2.1) :=
  congrArg (pattern M unpack) ((record d e ℓ Y).serial.symm_apply_apply (R v.1 v.2.1))

theorem table_eq (M : Menu F l s ℓ) (unpack : Y.obj → (code a e l s ℓ).obj)
    (out : (scheme m d h e Y M unpack).format.obj)
    (v : (scheme m d h e Y M unpack).Vtx) (r : (record d e ℓ Y).obj)
    (hr : (scheme m d h e Y M unpack).pattern out v = pattern M unpack r)
    (x : (scheme m d h e Y M unpack).LocalPin out v → Bool) :
    (scheme m d h e Y M unpack).table out v x = if r.1 then
      M.decode (fun t => (scheme m d h e Y M unpack).width out (v, t)) (unpack r.2.2) x else 1 := by
  have eq (P : Pattern F d 0 e) (he : P = pattern M unpack r) (j : B 0)
      (x : Positions (P.width j) → Bool) :
      P.value j (fun s i => x ⟨s, i⟩) =
        if r.1 then M.decode (P.width j) (unpack r.2.2) x else 1 := by
    subst P
    rfl
  exact eq _ hr _ x

end Unification.OmegaNetworks.Compression.Assembly.History.Post
end

/-!
# Putting the long part of an occurrence label at the high end

A fixed bijection translates between the physical serialization and
the ordering used to measure label lengths. The same ordering is
used when an old station becomes an atom at the next stage.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.History
open Coloring
open scoped Classical

namespace Dense

def concat (h l : ℕ) : B h × B l ≃ B (h + l) :=
  finProdFinEquiv.trans (finCongr (pow_add 2 h l).symm)

theorem concat_length {h l : ℕ} (a : B h) (b : B l) :
    used (concat h l (a, b)).val ≤ used a.val + l := by
  rw [used_le, pow_add 2 (used a.val) l]
  change b.val + 2 ^ l * a.val < _
  calc
    _ < 2 ^ l + 2 ^ l * a.val := Nat.add_lt_add_right b.isLt _
    _ = (a.val + 1) * 2 ^ l := by rw [add_mul, one_mul, mul_comm a.val, add_comm]
    _ ≤ _ := Nat.mul_le_mul_right _ (used_le.mp le_rfl)

end Dense

namespace Post

abbrev headerFmt (d e n : ℕ) := Format.pair .bit (.vec e (field d e n))
abbrev width (d e n l : ℕ) := (record d e n (.addr l)).width

private theorem width_eq (d e n l : ℕ) : l + (headerFmt d e n).width = width d e n l := by
  simp only [width, headerFmt, record, Format.width_pair, Format.width_addr]
  omega

def order (d e n l : ℕ) : B (width d e n l) ≃ B (width d e n l) :=
  (record d e n (.addr l)).serial.symm |>.trans ((Equiv.prodAssoc _ _ _).symm.trans
    ((Equiv.prodComm _ _).trans (((Equiv.refl _).prodCongr (headerFmt d e n).serial).trans
      ((Dense.concat _ _).trans (finCongr (congrArg (2^·) (width_eq d e n l)))))))

theorem order_length {d e n l : ℕ} (c : (record d e n (.addr l)).obj) :
    Dense.used (order d e n l ((record d e n (.addr l)).serial c)).val ≤
      Dense.used c.2.2.val + (headerFmt d e n).width := by
  simp only [order, Equiv.trans_apply, Equiv.symm_apply_apply]
  exact Dense.concat_length c.2.2 ((headerFmt d e n).serial (c.1, c.2.1))

end Post

namespace Kind
variable {F : Type} [Field F] (S : Scheme F) (P : Packing.Gadget F) (c : ℕ)

abbrev Small := B S.k ⊕ Role P ⊕ B c

def width := Dense.used (Fintype.card (Small S P c))

private def tags : Small S P c ↪ B (width S P c) :=
  (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb (le_of_lt (Dense.used_le.mp le_rfl)))

variable (o : B S.ℓ ≃ B S.ℓ)

private def parts : Kind S P c → B S.ℓ × Small S P c
  | .inl x => (o x.1, .inl x.2)
  | .inr x => (0, .inr x)

private theorem parts_inj : Function.Injective (parts S P c o) := by
  rintro (⟨x, i⟩|x) (⟨y, j⟩|y) h <;> simp [parts] at h ⊢ <;> exact h

def names : Kind S P c ↪ B (S.ℓ + width S P c) :=
  (⟨parts S P c o, parts_inj S P c o⟩ : Kind S P c ↪ _).trans
    (((Function.Embedding.refl _).prodMap (tags S P c)).trans (Dense.concat _ _).toEmbedding)

def carried (j : Kind S P c) := Dense.used (parts S P c o j).1.val

theorem names_length (j : Kind S P c) :
    Dense.used (names S P c o j).val ≤ carried S P c o j + width S P c :=
  Dense.concat_length _ _

@[simp] theorem carried_old (x : B S.ℓ) (i : B S.k) :
    carried S P c o (.inl (x, i)) = Dense.used (o x).val := rfl

@[simp] theorem carried_new (i : Role P ⊕ B c) : carried S P c o (.inr i) = 0 :=
  Dense.used_zero

end Kind

namespace Post

variable {F A T : Type} [Field F] [Fintype A]
    {m e d s n c : ℕ} (S : Scheme F) (P : Packing.Gadget F) (o : B S.ℓ ≃ B S.ℓ)
    (p : Packed A T e (S.ℓ + Kind.width S P c) s n)
    (g : A ↪ B m) (f : T ↪ B e)

/-- Header cost includes role names, widths and pointers. It depends
on the previous label bound only through its logarithm. -/
def bookkeeping (m e s n old role : ℕ) :=
  Dense.overhead m e (old + role) s n + 2 ^ m * role

theorem packed_length (t : A → Kind S P c) (ht : p.tag = Kind.names S P c o ∘ t) :
    Dense.used (Dense.index (p.encode g f)) ≤
      bookkeeping m e s n S.ℓ (Kind.width S P c) + ∑ i, Kind.carried S P c o (t i) := by
  refine (p.index_length g f).trans ?_
  have ha : Fintype.card A ≤ 2 ^ m := by simpa using Fintype.card_le_of_injective g g.injective
  have h : (∑ i, Dense.used (p.tag i).val) ≤ ∑ i, (Kind.carried S P c o (t i) + Kind.width S P c) := by
    rw [ht]
    exact Finset.sum_le_sum fun i _ => Kind.names_length S P c o (t i)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul] at h
  have h' := Nat.mul_le_mul_right (Kind.width S P c) ha
  unfold bookkeeping
  omega

/-- The receipt need only retain the effective lengths of its
ancestors. In particular the maximum old length is not multiplied
by the number of candidate ports or atoms. -/
theorem stored_length {l bound : ℕ} (t : A → Kind S P c)
    (ht : p.tag = Kind.names S P c o ∘ t)
    (hb : (∑ i, Kind.carried S P c o (t i)) ≤ bound)
    (hl : bookkeeping m e s n S.ℓ (Kind.width S P c) + bound ≤ l)
    (v : (record d e n (.addr l)).obj) (hv : v.2.2 = Dense.encode l (p.encode g f)) :
    Dense.unpack l v.2.2 = p.encode g f ∧
    Dense.used (order d e n l ((record d e n (.addr l)).serial v)).val ≤
      (headerFmt d e n).width + bookkeeping m e s n S.ℓ (Kind.width S P c) + bound := by
  have h := (packed_length S P o p g f t ht).trans (Nat.add_le_add_left hb _)
  refine ⟨by rw [hv]; exact Dense.unpack_encode (h.trans hl), ?_⟩
  have he := order_length v
  rw [hv, Dense.encode_val (h.trans hl)] at he
  omega

end Post
end Unification.OmegaNetworks.Compression.Assembly.History
end

/-! # Decoding the emitted span records -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.History.Subround.Allocation
open Coloring Packing
open scoped Classical

variable {T F : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {h z a : ℕ}
  {P : Gadget F} {G : HostNet F L h (P.b * z)}
  {Δ D k : ℕ} {B' : ℝ} {g : Grouping G.N G.C Δ D k B' G.load}
  {m : Matching (g.ends G.src G.ix) (g.ends G.dst G.ix) G.ix} {i : g.Choice m P}
  {S : Scheme F} {r : S.format.obj} {p : S.Presentation r G.diagram}
  {q : G.Projection Δ D a}
  {m' d h' e ℓ n l s : ℕ} {Y : Format} {M : Menu F l s ℓ}
  {u : Y.obj → (code n e l s ℓ).obj}

local notation "U" => Post.scheme m' d h' e Y M u
local notation "Face'" => Face g m P i p
local notation "Host" => endHost (p := p) (q := q)

variable (A : Allocation P G g m i p q (Post.scheme m' d h' e Y M u))

def header (A : Allocation P G g m i p q U) (size : Face' → B ℓ) : Face' → (Post.field d e ℓ).obj
  | .inl j => (size (.inl j), S.direction r (p.vertex j.val.1, j.val.2), false, 0, 0)
  | .inr (b, t) =>
    (size (.inr (b, t)), t, true, A.index (Host b t) (Host b (!t)), A.unitSeat b (!t))

variable {nav : B m' → B d → B m'} {R : B m' → B h' → (Post.record d e ℓ Y).obj}
  {size : Face g m P i p → B ℓ}

local notation "out" => Post.write M u nav R

/-- The active record fields are indexed only by the local seats.
Unused argument seats have zero length and no peer. -/
structure Emitted (A : Allocation P G g m i p q U) (size : Face' → B ℓ) (nav : B m' → B d → B m')
    (R : B m' → B h' → (Post.record d e ℓ Y).obj) : Prop where
  zero : M.length 0 = 0
  length : ∀ j, M.length (size j) = visibleWidth g m P i p z j
  active : ∀ v, (R (A.vertex v).1 (A.vertex v).2.1).1 = true
  vacant : ∀ v : (U).Vtx, v ∉ Set.range A.vertex → (R v.1 v.2.1).1 = false
  used : ∀ j : Face', let t : (U).Span := A.span j
    (R t.1.1 t.1.2.1).2.1 t.2 = A.header size j
  idle : ∀ t : (U).Span, t ∉ Set.range A.span → (R t.1.1 t.1.2.1).2.1 t.2 = Post.unused
  hop : ∀ (b : g.Survivors m P i) t, let v := Host b t
    let w := Host b (!t)
    nav (A.host v) (A.index v w) = A.host w

namespace Emitted
variable {A} (H : A.Emitted size nav R)

include H in
theorem lengths : A.Lengths out where
  used j := by
    rw [Scheme.width, Post.read_write]
    change M.length ((R _ _).2.1 _).1 = _
    rw [H.used j]
    rcases j with j|⟨b, t⟩ <;> exact H.length _
  idle t ht := by
    rw [Scheme.width, Post.read_write]
    change M.length ((R _ _).2.1 _).1 = _
    rw [H.idle t ht]
    exact H.zero

include H in
theorem exposed_direction (j : p.BorderSpan) :
    (U).direction out (A.span (.inl j)) = S.direction r (p.vertex j.val.1, j.val.2) := by
  rw [Scheme.direction, Post.read_write]
  change ((R _ _).2.1 _).2.1 = _
  rw [H.used]
  rfl

theorem agrees (hz : 0 < z)
    (hs : ∀ v t, M.decode (fun a => (U).width out (A.vertex v, a))
        (u (R (A.vertex v).1 (A.vertex v).2.1).2.2) t =
      Transcript.sample ((g.contract m P G.units hz i).table v) (t ∘ A.pin H.lengths hz v)) :
    A.Agrees H.lengths hz where
  sample v t := by
    rw [Post.table_eq M u out _ _ (Post.read_write _ _ _ _ _), H.active]
    exact hs v t
  vacant v hv t := by
    rw [Post.table_eq M u out _ _ (Post.read_write _ _ _ _ _), H.vacant v hv]
    rfl
  outside j := by
    rw [Scheme.peer, Post.read_write]
    simp only [Post.pattern, H.used, header, Bool.false_eq_true, ↓reduceIte, Option.map_none]
  idle t ht := by
    rw [Scheme.peer, Post.read_write]
    simp only [Post.pattern, H.idle t ht, Post.unused, Bool.false_eq_true, ↓reduceIte, Option.map_none]
  dir b t := by
    rw [Scheme.direction, Post.read_write]
    simp only [Post.pattern, H.used, header]
  link b t := by
    dsimp only
    rw [Post.read_write]
    simp only [Post.pattern, H.used, header, ↓reduceIte]
  nav b t := H.hop b t

/-- Every original exterior offset retains its span length and orientation. -/
theorem boundary (hz : 0 < z) (hA : A.Agrees H.lengths hz) (t : slots x ⊕ slots y) :
    let p' := A.presentation H.lengths hz hA
    let b := p.toSeating.ends (boundaryEnd _ t)
    let b' := p'.toSeating.ends (boundaryEnd _ t)
    (U).width out b'.1 = S.width r b.1 ∧ (U).direction out b'.1 = S.direction r b.1 ∧
      b'.2.val = b.2.val := by
  obtain ⟨j, rfl⟩ := p.exteriorBits.surjective t
  dsimp only [presentation]
  rw [p.border_pin, A.exposed_pin]
  exact ⟨H.lengths.used (.inl j.1), H.exposed_direction j.1, rfl⟩

theorem floor (hz : 0 < z) (hA : A.Agrees H.lengths hz) {w : ℕ}
    (hw : ∀ b, w ≤ p.borderWidth b) :
    ∀ b, w ≤ (A.presentation H.lengths hz hA).borderWidth b := by
  let p' := A.presentation H.lengths hz hA
  intro b
  let j : p'.BorderBit := ⟨b, ⟨0, b.property.1⟩⟩
  obtain ⟨t, ht⟩ := p.exteriorBits.surjective (p'.exteriorBits j)
  have h := (H.boundary hz hA (p'.exteriorBits j)).1
  rw [p'.border_pin, ← ht, p.border_pin] at h
  exact (hw _).trans_eq h.symm

end Emitted
end Unification.OmegaNetworks.Compression.Assembly.History.Subround.Allocation
end

/-! # Constructing the visible span records -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.History.Subround.Allocation
open Coloring Packing
open scoped Classical

variable {T F : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {h z a : ℕ}
  {P : Gadget F} {G : HostNet F L h (P.b * z)}
  {Δ D k : ℕ} {B' : ℝ} {g : Grouping G.N G.C Δ D k B' G.load}
  {m : Matching (g.ends G.src G.ix) (g.ends G.dst G.ix) G.ix} {i : g.Choice m P}
  {S : Scheme F} {r : S.format.obj} {p : S.Presentation r G.diagram}
  {q : G.Projection Δ D a}
  {m' d h' e ℓ n l s : ℕ} {Y : Format} {M : Menu F l s ℓ}
  {u : Y.obj → (code n e l s ℓ).obj}

local notation "U" => Post.scheme m' d h' e Y M u
local notation "Face'" => Face g m P i p
local notation "Host" => endHost (p := p) (q := q)

variable (A : Allocation P G g m i p q (Post.scheme m' d h' e Y M u))

variable (size : Face g m P i p → B ℓ) (data : Site G.V h → Y.obj)

def fields (v : Site G.V h) : B e → (Post.field d e ℓ).obj :=
  Function.extend (A.seat v) (fun j => A.header size j.val) (fun _ => Post.unused)

def localRecord (v : Site G.V h) : (Post.record d e ℓ Y).obj :=
  (true, A.fields size v, data v)

def records (x : B m') (y : B h') : (Post.record d e ℓ Y).obj :=
  Function.extend A.vertex (A.localRecord size data) (fun _ => Post.vacant) (x, y, 0)

theorem record_at (v : Site G.V h) :
    A.records size data (A.vertex v).1 (A.vertex v).2.1 = A.localRecord size data v :=
  A.vertex.injective.extend_apply _ _ v

theorem record_vacant (v : (U).Vtx) (hv : v ∉ Set.range A.vertex) :
    A.records size data v.1 v.2.1 = Post.vacant := by
  have he : (v.1, v.2.1, (0 : B 0)) = v := Prod.ext rfl (Prod.ext rfl (Fin.eq_zero _).symm)
  unfold records
  rw [he]
  exact Function.extend_apply' _ _ _ hv

variable (nav : B m' → B d → B m')

theorem emitted (h₀ : M.length 0 = 0) (hsize : ∀ j, M.length (size j) = visibleWidth g m P i p z j)
    (hop : ∀ (b : g.Survivors m P i) t, nav (A.host (Host b t))
      (A.index (Host b t) (Host b (!t))) = A.host (Host b (!t))) :
    A.Emitted size nav (A.records size data) where
  zero := h₀
  length := hsize
  active v := by rw [record_at]; rfl
  vacant v hv := by rw [record_vacant _ _ _ _ hv]; rfl
  used j := by
    let v := whereAt g m P G.units i p j
    change (A.records size data (A.vertex v).1 (A.vertex v).2.1).2.1 (A.slot j) = _
    rw [record_at]
    let e : Visible g m P G.units i p v := ⟨j, rfl⟩
    change A.fields size v (A.seat v e) = A.header size e.val
    rw [fields, (A.seat v).injective.extend_apply]
  idle t ht := by
    rcases t with ⟨v, j⟩
    by_cases hv : v ∈ Set.range A.vertex
    · obtain ⟨w, rfl⟩ := hv
      rw [record_at]
      have hn : j ∉ Set.range (A.seat w) := by
        rintro ⟨e, rfl⟩
        exact ht ⟨e.val, Prod.ext (congrArg A.vertex e.property) (A.slot_eq w e)⟩
      change A.fields size w j = _
      rw [fields, Function.extend_apply' _ _ _ hn]
    · rw [record_vacant _ _ _ _ hv]
      rfl
  hop := hop

end Unification.OmegaNetworks.Compression.Assembly.History.Subround.Allocation
end
