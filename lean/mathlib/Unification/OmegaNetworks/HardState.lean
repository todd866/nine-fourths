-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local network namespace and list estimates.
import Unification.OmegaNetworks.HardChecks
import Mathlib.Data.Nat.Log

/-! # Recognizing exterior spans by their local pattern -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Scheme.Posting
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

end Unification.OmegaNetworks.Assembly.Scheme.Posting
end

/-!
# Identifying the active atoms of a contraction locally

Search only the two-hop neighborhood of the receiving position.
Checkers are counted once by their stamp even if many untouched rows
name the same occurrence.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Scheme.Posting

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

end Unification.OmegaNetworks.Assembly.Scheme.Posting
end

/-! # Compact keys of incident spans before local numbering -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Navigation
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

end Unification.OmegaNetworks.Assembly.Navigation
end

/-! # Recovering all hidden and visible keys from active records -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Navigation.Emission
open Coloring

variable {V : Type} {d h w ℓ b : ℕ} (nav : V → B d → V)
  (data : V → (Match.Input d h w w ℓ).obj) (col : Bool)

def oldAt (j : V × B (h + w)) (s : Bool) : V × B ℓ :=
  let ends := Match.localEnds nav data col j.1 j.2
  Match.readPath nav j.1 (cond s ends.2 ends.1)

def newAt (j : Match.Candidate V (h + w) b) (s : Bool) : V × B ℓ :=
  let ends := Match.paths nav data col j
  Match.readPath nav j.1.1 (cond s ends.2 ends.1)

end Unification.OmegaNetworks.Assembly.Navigation.Emission

namespace Unification.OmegaNetworks.Assembly.Scheme.Posting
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

end Unification.OmegaNetworks.Assembly.Scheme.Posting
end

/-! # Comparing destination names in two local coordinate systems -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Window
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

end Unification.OmegaNetworks.Assembly.Window
end

/-!
# Receipt lists depend only on the rooted window

The candidate issuer is at distance at most two; reading either of
its endpoints needs at most two more hops. Raw names are compared
locally, without storing absolute host addresses.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Window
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

end Unification.OmegaNetworks.Assembly.Window
end

/-! # Recovering the three compact-name dictionaries from a local window -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly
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
end Unification.OmegaNetworks.Assembly
end

/-!
# Comparing two contracted occurrences

Each occurrence may come from a different original diagram and group.
Only the common pattern menu, gadget and scales are shared.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly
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
end Unification.OmegaNetworks.Assembly
end

/-! # Eliminating the private join variables of a routed wire -/

noncomputable section
namespace Unification.OmegaNetworks.Spectral.Packet.Rule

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

end Unification.OmegaNetworks.Spectral.Packet.Rule
end

/-!
# Products of trivalent tables on named bits

Collect all factors with the same ordered triple of inputs by
pointwise multiplication. Over a finite field the resulting table
of coefficients has a cubic description length.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset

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

end Unification.OmegaNetworks.Assembly.History.Reset
end

/-! # A local description of a reset station -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset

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

end Unification.OmegaNetworks.Assembly.History.Reset
end

/-!
# Canonical labels for reset tables

A recipe stores fixed-size controls and the old labels at their actual
bit lengths. Choosing the least label for a function makes the emitted
record independent of the recipe witnessing its length bound.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset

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

end Unification.OmegaNetworks.Assembly.History.Reset
end

/-!
# Short tags for a contracted table

Keep the short pointer rows intact. Only the recursively generated
labels need variable-length packing. Unoccupied slots use the zero
tag and so consume no tag bits.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History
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
end Unification.OmegaNetworks.Assembly.History
end

/-!
# Local records for a wire-saving step

The decoder reads only the block record. Global names appear in the
host's common neighbor array. The vacant record has no arguments
and weight one, including in positive characteristic.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Post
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

end Unification.OmegaNetworks.Assembly.History.Post
end

/-!
# Putting the long part of an occurrence label at the high end

A fixed bijection translates between the physical serialization and
the ordering used to measure label lengths. The same ordering is
used when an old station becomes an atom at the next stage.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History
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
end Unification.OmegaNetworks.Assembly.History
end

/-! # Decoding the emitted span records -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Subround.Allocation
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
end Unification.OmegaNetworks.Assembly.History.Subround.Allocation
end

/-! # Constructing the visible span records -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Subround.Allocation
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

end Unification.OmegaNetworks.Assembly.History.Subround.Allocation
end

/-!
# One selector per selected thin row

At an active seat the word is a zero-based index into the fixed
gadget menu. Every unused seat must contain zero, so padding
introduces no extra multiplicity in the sum over selectors.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly
open Coloring Packing Transcript Finset
open scoped Classical

namespace Branches

abbrev Slot (m a n : ℕ) := (B m × B a) × B n

abbrev format (m a n b : ℕ) := Fmt.pi (fun _ : Slot m a n => Format.addr b)

variable {I J A : Type} [Fintype A] {b : ℕ}
    (row : I ↪ J) (hb : Fintype.card A ≤ 2 ^ b)

def selector : Transcript.Selector (I → A) (J → B b) where
  write f := Function.extend row (fun i => Fin.castLE hb (Fintype.equivFin A (f i))) (fun _ => 0)
  read x :=
    if h : (∀ i, (x (row i)).val < Fintype.card A) ∧ (∀ j ∉ Set.range row, x j = 0) then
      some (fun i => (Fintype.equivFin A).symm ⟨(x (row i)).val, h.1 i⟩) else none
  valid x f := by
    constructor
    · split
      · rename_i h
        intro he
        cases Option.some.inj he
        funext j
        by_cases hj : j ∈ Set.range row
        · obtain ⟨i, rfl⟩ := hj
          rw [row.injective.extend_apply, Equiv.apply_symm_apply]
          rfl
        · rw [Function.extend_apply' _ _ _ hj, h.2 j hj]
      · simp
    · rintro rfl
      split
      · congr 1
        funext i
        apply (Fintype.equivFin A).injective
        rw [Equiv.apply_symm_apply]
        apply Fin.ext
        simp only [row.injective.extend_apply, Fin.val_castLE]
      · rename_i h
        exfalso
        apply h
        exact ⟨fun i => by rw [row.injective.extend_apply]; exact (Fintype.equivFin A (f i)).isLt,
          fun j hj => Function.extend_apply' _ _ _ hj⟩

theorem write_at (f : I → A) (i : I) :
    (selector row hb).write f (row i) = Fin.castLE hb (Fintype.equivFin A (f i)) :=
  by simp only [selector, row.injective.extend_apply]

theorem write_pad (f : I → A) (j : J) (hj : j ∉ Set.range row) :
    (selector row hb).write f j = 0 := by simp only [selector, Function.extend_apply' _ _ _ hj]

def valid (N : ℕ) (mark : Bool) (x : B b) : Prop :=
  if mark then x.val < N else x = 0

theorem valid_iff (mask : J → Bool) (hm : ∀ j, mask j = true ↔ j ∈ Set.range row)
    (x : J → B b) :
    ((selector row hb).read x).isSome ↔ ∀ j, valid (Fintype.card A) (mask j) (x j) := by
  unfold selector
  dsimp only
  split
  · rename_i h
    simp only [Option.isSome_some, true_iff]
    intro j
    unfold valid
    split_ifs with hj
    · obtain ⟨i, rfl⟩ := (hm j).mp hj
      exact h.1 i
    · exact h.2 j (mt (hm j).mpr hj)
  · rename_i h
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    intro hx
    apply h
    constructor
    · intro i
      simpa only [valid, ite_eq_left ((hm _).mpr ⟨i, rfl⟩)] using hx (row i)
    · intro j hj
      simpa only [valid, ite_eq_right (mt (hm j).mp hj)] using hx j

def test (F : Type) [Field F] (N : ℕ) (mark : Bool) (x : B b) : F :=
  if valid N mark x then 1 else 0

theorem guard [Fintype J] (F : Type) [Field F] (mask : J → Bool)
    (hm : ∀ j, mask j = true ↔ j ∈ Set.range row) (x : J → B b) :
    (∏ j, test F (Fintype.card A) (mask j) (x j)) = ((selector row hb).read x).elim 0 (fun _ => 1) := by
  have hv := valid_iff row hb mask hm x
  cases hr : (selector row hb).read x with
  | some f =>
    have ht := hv.mp (by simp [hr])
    simp [test, ht]
  | none =>
    have ht := mt hv.mpr (show ¬((selector row hb).read x).isSome by simp [hr])
    push Not at ht
    obtain ⟨j, hj⟩ := ht
    exact prod_eq_zero (mem_univ j) (ite_eq_right hj)

variable {F : Type} [Field F] (P : Gadget F)

abbrev Tag := Fin P.copies × ↥P.shapes

def read (x : B b) : ChoiceTag P :=
  if h : x.val < Fintype.card (Tag P) then some ((Fintype.equivFin (Tag P)).symm ⟨x.val, h⟩) else none

theorem read_write (hb : Fintype.card (Tag P) ≤ 2 ^ b) (f : I → Tag P) (i : I) :
    read P ((selector row hb).write f (row i)) = some (f i) := by
  rw [write_at]
  unfold read
  simp only [Fin.val_castLE, Fin.is_lt, dite_eq_left, Fin.eta, Equiv.symm_apply_apply]

end Branches

namespace Scheme.Posting
variable {F T : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {u h : ℕ}
  {S : Scheme F} {r : S.format.obj} {G : HostNet F L h u}
  (p : S.Posting r G) (hu : 0 < u) (a : ℕ) (ha : a ≤ h) {Δ D k : ℕ} {B' : ℝ}
  (g : Grouping (inGroup a G.N) (inGroup a G.C) Δ D k B' (G.regroup a ha).load)
  (m : Matchings a ha g) (ctl : p.Controls hu a ha g m)

def placeGroup : G.V × Cell a ↪ B S.m × B a := p.host.prodMap (cellIndex a).toEmbedding

def seats : m.items ↪ Branches.Slot S.m a (h - a + S.e) :=
  (p.chart hu a ha g m ctl).marked.trans ((p.placeGroup a).prodMap (.refl _))

theorem seats_iff (mask : Branches.Slot S.m a (h - a + S.e) → Bool)
    (live : ∀ v j, mask (p.placeGroup a v, j) = (Match.rows (p.records a ha g m.color v)).control.1 j)
    (pad : ∀ v ∉ Set.range (p.placeGroup a), ∀ j, mask (v, j) = false)
    (j : Branches.Slot S.m a (h - a + S.e)) :
    mask j = true ↔ j ∈ Set.range (p.seats hu a ha g m ctl) := by
  let c := p.chart hu a ha g m ctl
  rcases j with ⟨v, j⟩
  constructor
  · intro hm
    have hv : v ∈ Set.range (p.placeGroup a) := by
      by_contra hn
      rw [pad v hn j] at hm
      cases hm
    obtain ⟨w, rfl⟩ := hv
    rw [live] at hm
    obtain ⟨i, hi⟩ := (c.marks (w, j)).mp hm
    exact ⟨i, congrArg (fun t => (p.placeGroup a t.1, t.2)) hi⟩
  · rintro ⟨i, hi⟩
    rw [← hi]
    change mask (p.placeGroup a (c.marked i).1, (c.marked i).2) = true
    rw [live]
    exact (c.marks _).mpr ⟨i, rfl⟩

variable (P : Gadget F) {b : ℕ} (hb : Fintype.card (Branches.Tag P) ≤ 2 ^ b)

def branches : Transcript.Selector (g.Choice m P) (Branches.format S.m a (h - a + S.e) b).obj :=
  Branches.selector (p.seats hu a ha g m ctl) hb

theorem read_branch (i : g.Choice m P) (j : m.items) :
    Branches.read P ((p.branches hu a ha g m ctl P hb).write i (p.seats hu a ha g m ctl j)) =
      some (i j) :=
  Branches.read_write _ P hb i j

theorem guard_branch (mask : Branches.Slot S.m a (h - a + S.e) → Bool)
    (hm : ∀ j, mask j = true ↔ j ∈ Set.range (p.seats hu a ha g m ctl))
    (word : (Branches.format S.m a (h - a + S.e) b).obj) :
    (∏ j, Branches.test F (Fintype.card (Branches.Tag P)) (mask j) (word j)) =
      ((p.branches hu a ha g m ctl P hb).read word).elim 0 (fun _ => 1) :=
  Branches.guard _ hb F mask hm word

end Scheme.Posting
end Unification.OmegaNetworks.Assembly
end

/-!
# Ordering the incidences of an untouched-wire checker

Order by side and local stub number. No global host or edge identifier
occurs in this order. Both ends of a loop use its source's hidden key.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.State
open Coloring Packing Navigation.Emission Finset
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F}
  {a h z Δ D k : ℕ} {B' : ℝ} (u : State S P a h z Δ D k B')

abbrev Occurrence := u.H.V × Cell (h - a)
abbrev CheckRow (o : u.Occurrence) := History.Subround.CheckRow u.g u.m o

def checkName (o : u.Occurrence) : u.CheckRow o ↪ Lex (Bool × B S.e) where
  toFun j := toLex (j.val.2, u.q.stub j.val.1.val j.val.2)
  inj' := by
    rintro ⟨⟨e, s⟩, he⟩ ⟨⟨f, t⟩, hf⟩ h
    obtain ⟨rfl, hk⟩ := Prod.mk.inj (toLex.injective h)
    have hv := Prod.mk.inj (he.trans hf.symm)
    exact Subtype.ext (Prod.ext (Subtype.ext (u.q.separate _ _ _ hv.1 hv.2 hk)) rfl)

theorem check_size (o : u.Occurrence) : Fintype.card (u.CheckRow o) ≤ 2 ^ (S.e + 1) := by
  let f := (u.checkName o).trans ofLex.toEmbedding
  simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, pow_succ'] using
    Fintype.card_le_of_injective f f.injective

def checkOrder (o : u.Occurrence) : Fin (Fintype.card (u.CheckRow o)) ≃ u.CheckRow o :=
  let s := univ.map (u.checkName o)
  let f : u.CheckRow o ≃ ↥s := Equiv.ofBijective
    (fun i => ⟨u.checkName o i, mem_map_of_mem _ (mem_univ i)⟩)
    ⟨fun _ _ h => (u.checkName o).injective (congrArg Subtype.val h), fun j => by
      obtain ⟨i, _, hi⟩ := mem_map.mp j.property
      exact ⟨i, Subtype.ext hi⟩⟩
  (s.orderIsoOfFin (by simp [s])).toEquiv.trans f.symm

theorem check_index (o : u.Occurrence) (i : u.CheckRow o) :
    ((u.checkOrder o).symm i).val =
      @List.idxOf _ instBEqOfDecidableEq (u.checkName o i) (univ.map (u.checkName o)).sort := by
  let s := univ.map (u.checkName o)
  have hc : s.card = Fintype.card (u.CheckRow o) := by simp [s]
  exact orderIsoOfFin_symm_apply s hc ⟨u.checkName o i, mem_map_of_mem _ (mem_univ i)⟩

def loop (e : u.H.E) : Bool :=
  decide (u.g.route u.m u.col (u.H.src e) (u.H.ix e) = u.g.route u.m u.col (u.H.dst e) (u.H.ix e))

def checkTips {o : u.Occurrence} (i : u.CheckRow o) := u.q.tip u.g u.m u.col i.val.1.val

def checkPtr {o : u.Occurrence} (i : u.CheckRow o) :=
  check (b := P.b) (u.checkTips i) (u.loop i.val.1.val) i.val.2

end Unification.OmegaNetworks.Assembly.State
end

/-! # Checker ordering and pointers are determined by the receiving window -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.State
open Coloring Packing Navigation.Emission Finset
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F}
  {a h z Δ D k n : ℕ} {B' : ℝ} {u v : State S P a h z Δ D k B'}
  (same : u.Same v n) (hn : 4 ≤ n)
  {x : u.Occurrence} {y : v.Occurrence}
  (hx : u.g.route u.m u.col x.1 x.2 = u.v) (hy : v.g.route v.m v.col y.1 y.2 = v.v)
  (hs : u.q.stamp u.g u.m u.col x = v.q.stamp v.g v.m v.col y)

include same hn hx hy hs

private theorem check_match (i : u.CheckRow x) :
    ∃ j : v.CheckRow y, u.checkName x i = v.checkName y j ∧
      i.val.2 = j.val.2 ∧ u.checkTips i = v.checkTips j ∧
      u.loop i.val.1.val = v.loop j.val.1.val := by
  obtain ⟨⟨e, b⟩, hi⟩ := i
  let r := u.c.row e.val
  let w := same.agree.restrict hn
  have he : u.g.route u.m u.col (Scheme.side u.H e.val b) (u.H.ix e.val) = u.v :=
    (congrArg (fun t : u.Occurrence => u.g.route u.m u.col t.1 t.2) hi).trans hx
  have win : r.1 ∈ u.env.issuers := by
    have h := u.q.window_end u.g u.m u.col e.val b
    have ht : (u.g.route u.m u.col (Scheme.side u.H e.val b) (u.H.ix e.val)).1 = u.v.1 :=
      congrArg Prod.fst he
    exact (congrArg (fun v => u.H.src e.val ∈ u.q.neighborhood v) ht).mp h
  obtain ⟨p, _, rel⟩ := Window.Related.issuers (β := v.env) win
  have unt : Match.untouched v.env.data (p, r.2) = true :=
    (w.untouched rel r.2).symm.trans ((u.c.untouched_iff r).mpr ⟨e, rfl⟩)
  obtain ⟨f, hf⟩ := (v.c.untouched_iff (p, r.2)).mp unt
  have tip (s : Bool) : u.q.tip u.g u.m u.col e.val s = v.q.tip v.g v.m v.col f.val s := by
    have h := w.tip rel (by decide) u.col r.2 s
    have h' : u.env.tip u.col r.1 r.2 s = v.env.tip v.col (v.c.row f.val).1 (v.c.row f.val).2 s := by
      rw [hf, ← same.layout]
      exact h
    exact (u.p.tip_eq u.hu a u.ha u.g u.m u.ctl u.col e.val s).trans
      (h'.trans (v.p.tip_eq v.hu a v.ha v.g v.m v.ctl v.col f.val s).symm)
  have loc (s : Bool) : Window.Names u.env v.env
      (u.c.site (u.g.route u.m u.col (Scheme.side u.H e.val s) (u.H.ix e.val)))
      (v.c.site (v.g.route v.m v.col (Scheme.side v.H f.val s) (v.H.ix f.val))) := by
    have h' : Window.Names u.env v.env (oldAt u.env.nav u.env.data u.col r s)
        (oldAt v.env.nav v.env.data v.col (v.c.row f.val) s) := by
      rw [hf, ← same.layout]
      exact w.oldAt rel u.col r.2 s
    exact (u.p.oldAt_eq u.hu a u.ha u.g u.m u.ctl u.i e.val s) ▸
      (v.p.oldAt_eq v.hu a v.ha v.g v.m v.ctl v.i f.val s) ▸ h'
  have center : Window.Names u.env v.env (u.c.site u.v) (v.c.site v.v) :=
    ⟨Window.related_root.widen (by decide), same.key⟩
  have hf' := v.c.site.injective ((w.identical (loc b) center).mp (congrArg u.c.site he))
  have hh : (Scheme.side v.H f.val b, v.H.ix f.val) = y := by
    have hstamp := (congrArg Prod.fst (tip b)).symm.trans
      ((congrArg (u.q.stamp u.g u.m u.col) hi).trans hs)
    have ha : v.H.anchor v.g v.m v.col (Navigation.stubAtom v.g v.m f.val b) =
        v.H.anchor v.g v.m v.col (.inr (.inr y)) := hf'.trans hy.symm
    have ha' := v.q.atom_unique v.g v.m v.col ha (congrArg (checker (w := S.e)) hstamp)
    exact Sum.inr.inj (Sum.inr.inj ha')
  refine ⟨⟨(f, b), hh⟩, ?_, rfl, funext tip, ?_⟩
  · exact congrArg (fun t : Tip S.d S.e (h - a) => toLex (b, t.2)) (tip b)
  · have heq := w.identical (loc false) (loc true)
    rw [u.c.site.injective.eq_iff, v.c.site.injective.eq_iff] at heq
    exact decide_eq_decide.mpr heq

private theorem check_names : univ.map (u.checkName x) = univ.map (v.checkName y) := by
  ext t
  constructor
  · intro ht
    obtain ⟨i, _, rfl⟩ := mem_map.mp ht
    obtain ⟨j, hj, _⟩ := check_match same hn hx hy hs i
    exact mem_map.mpr ⟨j, mem_univ _, hj.symm⟩
  · intro ht
    obtain ⟨j, _, rfl⟩ := mem_map.mp ht
    obtain ⟨i, hi, _⟩ := check_match same.symm hn hy hx hs.symm j
    exact mem_map.mpr ⟨i, mem_univ _, hi.symm⟩

theorem Same.checkCount : Fintype.card (u.CheckRow x) = Fintype.card (v.CheckRow y) := by
  simpa only [card_map, card_univ] using congrArg Finset.card (check_names same hn hx hy hs)

theorem Same.check_eq (i : Fin (Fintype.card (u.CheckRow x))) (j : Fin (Fintype.card (v.CheckRow y)))
    (he : i.val = j.val) :
    let t := u.checkOrder x i
    let t' := v.checkOrder y j
    t.val.2 = t'.val.2 ∧ u.checkTips t = v.checkTips t' ∧ u.loop t.val.1.val = v.loop t'.val.1.val := by
  obtain ⟨t, ht, hh⟩ := check_match same hn hx hy hs (u.checkOrder x i)
  have hij : (v.checkOrder y).symm t = j := by
    apply Fin.ext
    rw [v.check_index, ← check_names same hn hx hy hs, ← ht, ← u.check_index, Equiv.symm_apply_apply, he]
  rwa [(v.checkOrder y).symm_apply_eq.mp hij] at hh

theorem Same.checkPtr_eq (i : Fin (Fintype.card (u.CheckRow x))) (j : Fin (Fintype.card (v.CheckRow y)))
    (he : i.val = j.val) :
    u.checkPtr (u.checkOrder x i) = v.checkPtr (v.checkOrder y j) := by
  obtain ⟨a, b, c⟩ := same.check_eq hn hx hy hs i j he
  simp only [checkPtr, a, b, c]

end Unification.OmegaNetworks.Assembly.State
end

/-! # Recovering a gadget selector and its endpoint designations -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.State
open Coloring Packing Match Window Navigation.Emission
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F} {a h z Δ D k n : ℕ} {B' : ℝ}
    (u : State S P a h z Δ D k B')

private theorem locate_party (i : u.m.items) (j : Fin 6) :
    let r := u.c.marked i
    readPath u.env.nav r.1 (localParties u.env.nav u.env.data u.col r.1 r.2 j) =
      u.c.site (u.g.party u.m u.col i j) := u.c.gadget u.col i j

private theorem local_tips (i : u.m.items) :
    u.q.tips u.g u.m u.col i = u.env.tips u.col (u.c.marked i).1 (u.c.marked i).2 :=
  u.p.tips_eq u.hu a u.ha u.g u.m u.ctl u.col i

variable {u} {v : State S P a h z Δ D k B'}

private theorem Same.center (e : u.Same v n) : Names u.env v.env (u.c.site u.v) (v.c.site v.v) :=
  ⟨related_root.widen (by decide), e.key⟩

/-- An aligned selected row has the same selector, tips and contact
pattern, even if the two instances use different global host numbers. -/
theorem Same.gadget (e : u.Same v n) (hn : 4 ≤ n) {i : u.m.items} {j : v.m.items} {r t : Fin 6}
    (hu : u.g.party u.m u.col i r = u.v) (hv : v.g.party v.m v.col j t = v.v)
    (hk : u.q.atomKey u.g u.m u.col (.inr (.inl ⟨i, r⟩)) =
      v.q.atomKey v.g v.m v.col (.inr (.inl ⟨j, t⟩))) :
    u.i i = v.i j ∧ r = t ∧ u.q.tips u.g u.m u.col i = v.q.tips v.g v.m v.col j ∧
      ∀ t, Names u.env v.env (u.c.site (u.g.party u.m u.col i t))
        (v.c.site (v.g.party v.m v.col j t)) := by
  have he : r = t := (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (Prod.mk.inj hk).2))).2
  subst t
  let row := u.c.marked i
  have hr : row.1 ∈ u.env.issuers := by
    change u.H.src i.val ∈ u.q.neighborhood u.v.1
    have ht : u.H.src i.val ∈ u.q.neighborhood (u.g.party u.m u.col i r).1 :=
      u.q.window_party u.g u.m u.col i r
    rwa [hu] at ht
  obtain ⟨w, _, hw⟩ := Related.issuers (β := v.env) hr
  have a := e.agree.restrict hn
  obtain ⟨hd, _, hs⟩ := a.records hw (by decide)
  have hm : (rows (u.env.data row.1)).control.1 row.2 = true := (u.c.marks row).mpr ⟨i, rfl⟩
  rw [hd] at hm
  obtain ⟨f, hf⟩ := (v.c.marks (w, row.2)).mp hm
  have selector : u.i i = v.i f := by
    have he := congrArg (fun t => t.2 row.2) hs
    change u.selector row = v.selector (w, row.2) at he
    rw [← hf] at he
    exact Option.some.inj ((u.selected i).symm.trans (he.trans (v.selected f)))
  have tips : u.q.tips u.g u.m u.col i = v.q.tips v.g v.m v.col f := by
    rw [local_tips, local_tips, hf, e.layout]
    exact a.tips hw (by decide) _ _
  have dest (t : Fin 6) : Names u.env v.env (u.c.site (u.g.party u.m u.col i t))
      (v.c.site (v.g.party v.m v.col f t)) := by
    rw [← u.locate_party, ← v.locate_party, hf, e.layout]
    exact a.gadget hw _ _ _
  have hl : v.g.party v.m v.col f r = v.v :=
    v.c.site.injective ((a.identical (dest r) e.center).mp (congrArg u.c.site hu))
  have hkey : v.q.atomKey v.g v.m v.col (.inr (.inl ⟨f, r⟩)) =
      v.q.atomKey v.g v.m v.col (.inr (.inl ⟨j, r⟩)) := by
    refine (v.q.atom_party v.g v.m v.col f r).trans (Eq.trans ?_
      ((u.q.atom_party u.g u.m u.col i r).symm.trans hk))
    exact congrArg₂ (fun c t => Navigation.Emission.party c t r) e.layout.symm tips.symm
  have eq : f = j := by
    have he := v.q.atom_unique v.g v.m v.col (i := .inr (.inl ⟨f, r⟩)) (j := .inr (.inl ⟨j, r⟩))
      (hl.trans hv.symm) hkey
    exact congrArg Sigma.fst (Sum.inl.inj (Sum.inr.inj he))
  subst j
  exact ⟨selector, rfl, tips, dest⟩

end Unification.OmegaNetworks.Assembly.State
end

/-! # Checking all selector seats without changing the records -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Branches

open Coloring Finset
open scoped Classical

variable {F : Type} [Field F] {u b : ℕ} {L : Set (Table F)}

abbrev Marked (J : Type) [Fintype J] (b : ℕ) := Fmt.pi (fun _ : J => Side.Entry b)

def charge (b : ℕ) := 32 * 2 ^ (2 * b + 2)

private theorem one (hu : 3 ≤ u) (N : ℕ) :
    Action F u L (Side.Entry b) (Side.Entry b) id (fun q => test F N q.1 q.2) (charge b) := by
  intro a c i j
  let : DecidableEq (Side.Entry b).obj := Classical.typeDecidableEq _
  let k (x : Val a) (y : Val c) :=
    let q := view (Side.Entry b) i x
    if q = view (Side.Entry b) j y then test F N q.1 q.2 else 0
  obtain ⟨s, hs, hb⟩ := Net.dense a c k
  obtain ⟨t, ht, hw⟩ := hs.includeWide (L := L) hu
  refine ⟨t, ht.trans ?_, hw⟩
  have hi := Fintype.card_congr i
  have hj := Fintype.card_congr j
  rw [card_slots] at hi hj
  have he : (Side.Entry b).width = 1 + b := by simp [Side.Entry]
  change Fintype.card (Side.Entry b).pins = _ at he
  rw [show wd a + wd c = 2 * b + 2 by omega] at hb
  unfold charge
  omega

theorem check {J : Type} [Fintype J] (hu : 3 ≤ u) (N : ℕ) :
    Action F u L (Marked J b) (Marked J b) id (fun x => ∏ j, test F N (x j).1 (x j).2)
      (Fintype.card J * charge b) := by
  have hw := Kernel.family (fun _ : J => one (L := L) (b := b) hu N)
  rw [sum_const, card_univ, Nat.nsmul_eq_mul] at hw
  unfold Action
  convert hw using 1
  funext x y
  by_cases h : x = y
  · subst y; simp
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    rw [id_eq, ite_eq_right h]
    exact (prod_eq_zero (mem_univ j) (ite_eq_right hj)).symm

end Unification.OmegaNetworks.Assembly.Branches
end

/-! # Recovering gadget and checker links from a local window -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.State
open Packing History.Subround Navigation.Emission Spectral.Tensor
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F}
  {a h z Δ D k n : ℕ} {B' : ℝ} (u : State S P a h z Δ D k B')

private def rolePtr {d w l : ℕ} (col : Bool) (tips : Fin 2 → Bool → Tip d w l)
    (loop : Fin 8 → Bool) (r : History.Role P) : r.Port → Bool × Navigation.SpanKey d w l P.b
  | .inl p => (true, demand (tips p.val.1 p.val.2) p.val.2)
  | .inr p => pointer col tips (.inl (p.val.1, p.val.2.castLE (by
      exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ p.val.1)).trans
        (P.cost _ r.1.2.property).le))) (loop p.val.1) (r.side p)

private def roleLoop (i : u.m.items) (q : Fin 8) :=
  decide (u.g.party u.m u.col i (sixPair q).1 = u.g.party u.m u.col i (sixPair q).2)

private theorem role_key (i : u.m.items) (j : Fin 6)
    (hv : u.g.party u.m u.col i j = u.v) (q : (role u.g u.m P u.i i j).Port) :
    u.q.portKey P u.g u.m u.i u.p.toPresentation u.v
        (matchLinks u.g u.m P u.H.units u.i u.p.toPresentation u.v i j hv q) =
      rolePtr u.col (u.q.tips u.g u.m u.col i) (u.roleLoop i) (u.i i, j) q := by
  cases q with
  | inl q =>
    exact u.q.portKey_demand P u.g u.m u.i u.p.toPresentation u.v _ _
      ((match_demand u.g u.m P u.i i j q).trans hv)
  | inr q =>
    refine (u.q.portKey_supply P u.g u.m u.i u.p.toPresentation u.v _ _
      (match_site u.g u.m P u.i u.v i j hv q)).trans ?_
    simp only [rolePtr, roleLoop, roleEdge, Navigation.eventTips, Navigation.eventKind, Grouping.contact]
    congr 1
    exact decide_eq_decide.mpr Iff.rfl

private theorem checker_key (o : u.Occurrence) (hv : u.g.route u.m u.col o.1 o.2 = u.v)
    (i : Fin (Fintype.card (u.CheckRow o))) (t : Option (Fin P.b)) :
    u.q.portKey P u.g u.m u.i u.p.toPresentation u.v
        (checkLinks u.g u.m P u.H.units u.i u.p.toPresentation u.v o hv (u.checkOrder o) (i, t)) =
      u.checkPtr (u.checkOrder o i) t := by
  cases t with
  | none =>
    exact u.q.portKey_demand P u.g u.m u.i u.p.toPresentation u.v _ _
      (check_demand u.g u.m P u.i u.v o hv (u.checkOrder o i))
  | some t =>
    refine (u.q.portKey_supply P u.g u.m u.i u.p.toPresentation u.v _ _
      (check_site u.g u.m P u.i u.v o hv (u.checkOrder o i) t)).trans ?_
    simp only [checkPtr, check, checkTips, loop, checkEdge, Navigation.eventTips, Navigation.eventKind, Grouping.contact]
    apply congrArg (fun d => pointer false (fun _ => u.checkTips (u.checkOrder o i))
      (.inr t) d (u.checkOrder o i).val.2)
    exact decide_eq_decide.mpr Iff.rfl

variable {u} {v : State S P a h z Δ D k B'}

theorem Same.check_key (same : u.Same v n) (hn : 4 ≤ n) {x : u.Occurrence} {y : v.Occurrence}
    (hx : u.g.route u.m u.col x.1 x.2 = u.v) (hy : v.g.route v.m v.col y.1 y.2 = v.v)
    (hs : u.q.stamp u.g u.m u.col x = v.q.stamp v.g v.m v.col y)
    (i : Fin (Fintype.card (u.CheckRow x))) (j : Fin (Fintype.card (v.CheckRow y)))
    (he : i.val = j.val) (t : Option (Fin P.b)) :
    u.q.portKey P u.g u.m u.i u.p.toPresentation u.v
        (checkLinks u.g u.m P u.H.units u.i u.p.toPresentation u.v x hx (u.checkOrder x) (i, t)) =
      v.q.portKey P v.g v.m v.i v.p.toPresentation v.v
        (checkLinks v.g v.m P v.H.units v.i v.p.toPresentation v.v y hy (v.checkOrder y) (j, t)) := by
  rw [checker_key, checker_key, same.checkPtr_eq hn hx hy hs i j he]

private theorem rolePtr_eq {d w l : ℕ} (col : Bool) (tips : Fin 2 → Bool → Tip d w l)
    (loop : Fin 8 → Bool) {r s : History.Role P} (h : r = s)
    {q : r.Port} {t : s.Port} (he : HEq q t) :
    rolePtr col tips loop r q = rolePtr col tips loop s t := by
  subst s
  rw [eq_of_heq he]

theorem Same.match_key (same : u.Same v n) (hn : 4 ≤ n) {i : u.m.items} {j : v.m.items} {r t : Fin 6}
    (hu : u.g.party u.m u.col i r = u.v) (hv : v.g.party v.m v.col j t = v.v)
    (hk : u.q.atomKey u.g u.m u.col (.inr (.inl ⟨i, r⟩)) =
      v.q.atomKey v.g v.m v.col (.inr (.inl ⟨j, t⟩)))
    (q : (role u.g u.m P u.i i r).Port) (w : (role v.g v.m P v.i j t).Port) (he : HEq q w) :
    u.q.portKey P u.g u.m u.i u.p.toPresentation u.v
        (matchLinks u.g u.m P u.H.units u.i u.p.toPresentation u.v i r hu q) =
      v.q.portKey P v.g v.m v.i v.p.toPresentation v.v
        (matchLinks v.g v.m P v.H.units v.i v.p.toPresentation v.v j t hv w) := by
  obtain ⟨hi, hj, ht, hl⟩ := same.gadget hn hu hv hk
  have loop : u.roleLoop i = v.roleLoop j := by
    funext a
    have h := (same.agree.restrict hn).identical (hl (sixPair a).1) (hl (sixPair a).2)
    rw [u.c.site.injective.eq_iff, v.c.site.injective.eq_iff] at h
    exact decide_eq_decide.mpr h
  rw [role_key, role_key, loop, ht, same.layout]
  exact rolePtr_eq _ _ _ (Prod.ext hi hj) he

end Unification.OmegaNetworks.Assembly.State
end

/-! # Recovering the original local pattern by a reverse hop -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.State
open Coloring Packing
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F} {a h z Δ D k n : ℕ} {B' : ℝ}
    (u : State S P a h z Δ D k B')

def oldTag (w : u.G.diagram.V) :=
  ((u.r (u.p.vertex w).1).2 (u.p.vertex w).2.1, (u.p.vertex w).2.2)

private theorem tag_value (w : u.G.diagram.V) :
    let t := u.H.units.place w
    u.oldTag w = ((u.env.extra t.1).1 (cellIndex _ t.2), 0) := by
  let r := u.G.units.place w
  rw [oldTag, u.p.vertex_eq]
  change ((u.r (u.p.host r.1)).2 (u.p.block r.2), 0) =
    ((u.r (u.p.host r.1)).2 (u.p.block ((splitCell a u.ha).symm
      (ancestor u.ha r.2, (cellIndex _).symm (cellIndex _ (suffix a r.2))))), 0)
  rw [Equiv.symm_apply_apply, show (ancestor u.ha r.2, suffix a r.2) = splitCell a u.ha r.2 from rfl,
    Equiv.symm_apply_apply]

variable {u} {v : State S P a h z Δ D k B'}

theorem related_occurrence {l : u.H.V × Cell (h - a)} {r : v.H.V × Cell (h - a)}
    (hu : u.g.route u.m u.col l.1 l.2 = u.v) (hv : v.g.route v.m v.col r.1 r.2 = v.v)
    (he : u.q.stamp u.g u.m u.col l = v.q.stamp v.g v.m v.col r) :
    Window.Related u.env v.env 1 l.1 r.1 ∧ l.2 = r.2 := by
  refine ⟨?_, (cellIndex _).injective (Prod.mk.inj he).2⟩
  have he₁ := u.q.recover_reverse u.g u.m u.col l.1 l.2
  have he₂ := v.q.recover_reverse v.g v.m v.col r.1 r.2
  let j := (u.q.stamp u.g u.m u.col l).1
  have h₁ : j.elim u.env.root (u.env.nav u.env.root) = l.1 := by
    exact (congrArg (fun v => u.q.recover v.1 j) hu.symm).trans he₁
  have h₂ : j.elim v.env.root (v.env.nav v.env.root) = r.1 := by
    change v.q.recover v.v.1 ((u.q.stamp u.g u.m u.col l).1) = _
    rw [he]
    exact (congrArg (fun w => v.q.recover w.1 (v.q.stamp v.g v.m v.col r).1) hv.symm).trans he₂
  rw [←h₁, ←h₂]
  cases j
  · exact Window.related_root.widen (by decide)
  · exact Window.related_root.next _

theorem Same.oldTag (e : u.Same v n) (hn : 4 ≤ n) {i : u.G.diagram.V} {j : v.G.diagram.V}
    (hu : u.H.anchor u.g u.m u.col (.inl i) = u.v)
    (hv : v.H.anchor v.g v.m v.col (.inl j) = v.v)
    (hk : u.q.atomKey u.g u.m u.col (.inl i) = v.q.atomKey v.g v.m v.col (.inl j)) :
    u.oldTag i = v.oldTag j := by
  obtain ⟨hr, hb⟩ := related_occurrence (l := u.H.units.place i) (r := v.H.units.place j)
    hu hv (congrArg Prod.fst hk)
  have h := (e.agree.records hr (by omega)).2.2
  rw [tag_value, tag_value, h, hb]

end Unification.OmegaNetworks.Assembly.State
end

/-! # The dictionary tag of an individual atom in a wire-saving contraction -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.State
open Coloring Packing
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F} {a h z Δ D k : ℕ} {B' : ℝ}
    (u : State S P a h z Δ D k B')

def checkTag (o : u.Occurrence) : B (S.e + 2) :=
  ⟨Fintype.card (u.CheckRow o), (u.check_size o).trans_lt
    (Nat.pow_lt_pow_right (by decide) (by omega))⟩

def kind : u.H.Atom u.g u.m → History.Kind S P (S.e + 2)
  | .inl v => .inl (u.oldTag v)
  | .inr (.inl ⟨i, j⟩) => .inr (.inl (u.i i, j))
  | .inr (.inr v) => .inr (.inr (u.checkTag v))

end Unification.OmegaNetworks.Assembly.State
end

/-!
# The bit length inherited by a contracted occurrence
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.State
open Coloring History History.Subround Packing
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F}
  {a h z Δ D k : ℕ} {B' : ℝ} (u : State S P a h z Δ D k B') (o : B S.ℓ ≃ B S.ℓ)

local notation "c" => (S.e + 2)
local notation "J" => Receipt P u.H u.g u.m u.i u.v

def inherited := ∑ i : J, Kind.carried S P c o (u.kind i.val)

theorem inherited_le (mass : u.H.V × Cell (h - a) → ℝ) (hm : ∀ p, 0 ≤ mass p)
    (hc : ∀ v, 0 < u.G.diagram.arity v →
      (Dense.used (o (u.oldTag v).1).val : ℝ) ≤ mass (u.H.units.place v)) :
    (u.inherited o : ℝ) ≤ push (fun t => u.g.route u.m u.col t.1 t.2) mass u.v := by
  apply u.H.carried_size u.g u.m u.col u.v u.q.one mass hm
  rintro ⟨v | (j | q), hv⟩
  · exact hc v (u.H.receipts_live _ _ _ _ _ hv)
  · simp [kind, HostNet.previous]
  · simp [kind, HostNet.previous]

local notation "U" => Hidden u.g u.m P u.i u.v

/-- The decoded value is unchanged. Only the effective lengths of
live old tags are added to the local bookkeeping cost. -/
theorem stored {m e d s n l : ℕ} (p : Packed J U e (S.ℓ + Kind.width S P c) s n)
    (ha : ∀ i, p.tag i = Kind.names S P c o (u.kind i.val)) (ix : J ↪ B m) (f : U ↪ B e)
    (hl : Post.bookkeeping m e s n S.ℓ (Kind.width S P c) + u.inherited o ≤ l)
    (v : (Post.record d e n (.addr l)).obj) (hv : v.2.2 = Dense.encode l (p.encode ix f)) :
    Dense.unpack l v.2.2 = p.encode ix f ∧
    Dense.used (Post.order d e n l ((Post.record d e n (.addr l)).serial v)).val ≤
      (Post.headerFmt d e n).width + Post.bookkeeping m e s n S.ℓ (Kind.width S P c) + u.inherited o :=
  Post.stored_length S P o p ix f _ (funext ha) le_rfl hl v hv

end Unification.OmegaNetworks.Assembly.State
end

/-! # Atom tags are invariant under local renaming of hosts -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.State
open Coloring Packing

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F} {a h z Δ D k n : ℕ} {B' : ℝ}
    {u v : State S P a h z Δ D k B'}

theorem Same.kind (e : u.Same v n) (hn : 4 ≤ n)
    {i : u.H.Atom u.g u.m} {j : v.H.Atom v.g v.m}
    (hu : u.H.anchor u.g u.m u.col i = u.v) (hv : v.H.anchor v.g v.m v.col j = v.v)
    (hk : u.q.atomKey u.g u.m u.col i = v.q.atomKey v.g v.m v.col j) :
    u.kind i = v.kind j := by
  have hr := (Prod.mk.inj hk).2
  rcases i with i|⟨i, r⟩|i <;> rcases j with j|⟨j, t⟩|j <;>
    simp only [Navigation.role, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Prod.mk.injEq] at hr
  · exact congrArg Sum.inl (e.oldTag hn hu hv hk)
  · obtain ⟨h₁, h₂, _⟩ := e.gadget hn hu hv hk
    exact congrArg (fun p => Sum.inr (Sum.inl p)) (Prod.ext h₁ h₂)
  · have he := e.checkCount hn hu hv (congrArg Prod.fst hk)
    exact congrArg (fun p => Sum.inr (Sum.inr p)) (show u.checkTag i = v.checkTag j from Fin.ext he)

end Unification.OmegaNetworks.Assembly.State
end

/-! # Recovering old station links from their tag and stamp -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly
open Coloring Packing History.Subround Navigation.Emission
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F}

def Navigation.Emission.oldPointer {h b : ℕ} (S : Scheme F) (label : B S.ℓ × B S.k)
    (t : Stamp S.d h) (j : B S.e) : Bool × Navigation.SpanKey S.d S.e h b :=
  let A := S.decode label.1
  if A.peer label.2 j = none then (false, exterior t j)
  else (true, demand (t, j) (A.direction label.2 j))

namespace State

variable {a h z Δ D k n : ℕ} {B' : ℝ} (u : State S P a h z Δ D k B')

private theorem origin_key (w : u.G.diagram.V) (j : B S.e)
    {t : PortMap.Port u.g u.m P u.H.units u.i u.p.toPresentation u.v}
    (ht : u.p.Origin a u.ha u.g u.m u.i u.v w j t) :
    u.q.portKey P u.g u.m u.i u.p.toPresentation u.v t =
      oldPointer S (u.oldTag w) (u.q.stamp u.g u.m u.col (u.H.units.place w)) j := by
  have peer : (S.decode (u.oldTag w).1).peer (u.oldTag w).2 j = none ↔
      S.peer u.r (u.p.vertex w, j) = none := by simp [oldTag, Scheme.peer, Scheme.pattern]
  unfold oldPointer
  cases ht with
  | outside q hq he =>
    have h := q.property.2
    rw [hq] at h
    rw [ite_eq_left (peer.mpr h)]
    erw [u.q.portKey_exterior P u.g u.m u.i u.p.toPresentation u.v q he, hq]
    rfl
  | inside e t he hs =>
    have h : S.peer u.r (u.p.vertex w, j) ≠ none := by
      rw [← he]
      unfold Scheme.Posting.span Scheme.peer
      rw [u.p.link]
      simp
    have d : (S.decode (u.oldTag w).1).direction (u.oldTag w).2 j = t := by
      change S.direction u.r (u.p.vertex w, j) = t
      rw [← he]
      exact u.p.dir e t
    have entry : u.q.stub e t = j := congrArg Prod.snd he
    rw [ite_eq_right (mt peer.mp h), d]
    erw [u.q.portKey_demand P u.g u.m u.i u.p.toPresentation u.v e t hs]
    change (true, demand (u.q.stamp u.g u.m u.col (Scheme.side u.H e t, u.H.ix e), u.q.stub e t) t) = _
    erw [entry, u.p.station_place a u.ha w he]

theorem oldMap_key (w : u.G.diagram.V)
    (hw : u.H.anchor u.g u.m u.col (.inl w) = u.v) (j : B S.e)
    (hj : 0 < S.width u.r (u.p.vertex w, j)) :
    u.q.portKey P u.g u.m u.i u.p.toPresentation u.v
      ((u.p.oldMap a u.ha u.g u.m u.i u.v w hw u.hz).slot j hj) =
      oldPointer S (u.oldTag w) (u.q.stamp u.g u.m u.col (u.H.units.place w)) j :=
  u.origin_key w j (u.p.station_origin a u.ha u.g u.m u.i u.v w hw j hj)

variable {u} {v : State S P a h z Δ D k B'}

theorem Same.oldMap_key (e : u.Same v n) (hn : 4 ≤ n) {i : u.G.diagram.V} {j : v.G.diagram.V}
    (hu : u.H.anchor u.g u.m u.col (.inl i) = u.v)
    (hv : v.H.anchor v.g v.m v.col (.inl j) = v.v)
    (hk : u.q.atomKey u.g u.m u.col (.inl i) = v.q.atomKey v.g v.m v.col (.inl j))
    (s : B S.e) (hi : 0 < S.width u.r (u.p.vertex i, s)) (hj : 0 < S.width v.r (v.p.vertex j, s)) :
    u.q.portKey P u.g u.m u.i u.p.toPresentation u.v
      ((u.p.oldMap a u.ha u.g u.m u.i u.v i hu u.hz).slot s hi) =
    v.q.portKey P v.g v.m v.i v.p.toPresentation v.v
      ((v.p.oldMap a v.ha v.g v.m v.i v.v j hv v.hz).slot s hj) := by
  have hs : u.q.stamp u.g u.m u.col (u.H.units.place i) =
      v.q.stamp v.g v.m v.col (v.H.units.place j) := congrArg Prod.fst hk
  rw [u.oldMap_key, v.oldMap_key, e.oldTag hn hu hv hk, hs]

end State
end Unification.OmegaNetworks.Assembly
end

/-! # Identifying the predecessor of an exterior span -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.State
open Coloring Packing Window

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F} {a h z Δ D k : ℕ} {B' : ℝ}
  (u : State S P a h z Δ D k B')

abbrev borderKey (i : u.p.toPresentation.BorderSpan) :=
  Navigation.faceKey P u.H u.g u.m u.i u.p.toPresentation u.q (.inl i)

abbrev relativePointer (i : u.p.toPresentation.BorderSpan) :=
  (u.q.stamp u.g u.m u.col (u.H.units.place i.val.1), i.val.2)

abbrev predecessor (i : u.p.toPresentation.BorderSpan) :=
  ((u.relativePointer i).1.1, (u.p.vertex i.val.1).2.1, i.val.2)

private theorem group_node (p : List (B S.d)) : (u.env.node p).2 = u.v.1.2 := by
  induction p with
  | nil => rfl
  | cons _ _ ih => exact ih

variable {u} {v : State S P a h z Δ D k B'} {n : ℕ}
  {i : u.p.toPresentation.BorderSpan} {j : v.p.toPresentation.BorderSpan}

theorem relativePointer_eq (he : u.borderKey i = v.borderKey j) :
    u.relativePointer i = v.relativePointer j := by
  obtain ⟨hk, hs⟩ := Prod.mk.inj (Sum.inl.inj he)
  exact Prod.ext (congrArg (fun x => x.1.1) hk) hs

theorem Same.exterior (e : u.Same v n) (hn : 4 ≤ n)
    (hu : u.H.anchor u.g u.m u.col (.inl i.val.1) = u.v)
    (hv : v.H.anchor v.g v.m v.col (.inl j.val.1) = v.v) (he : u.borderKey i = v.borderKey j) :
    u.p.toPresentation.borderWidth i = v.p.toPresentation.borderWidth j ∧
      S.direction u.r (u.p.vertex i.val.1, i.val.2) = S.direction v.r (v.p.vertex j.val.1, j.val.2) := by
  obtain ⟨hk, hs⟩ := Prod.mk.inj (Sum.inl.inj he)
  have ht := e.oldTag hn hu hv (congrArg Prod.fst hk)
  exact ⟨congrArg₂ (fun (t : B S.ℓ × B S.k) s => (S.decode t.1).width t.2 s) ht hs,
    congrArg₂ (fun (t : B S.ℓ × B S.k) s => (S.decode t.1).direction t.2 s) ht hs⟩

variable (hu : u.H.anchor u.g u.m u.col (.inl i.val.1) = u.v)
  (hv : v.H.anchor v.g v.m v.col (.inl j.val.1) = v.v) (he : u.borderKey i = v.borderKey j)
include hu hv he

/-- Equal relative pointers translate to equal absolute pointers when
the group and the block numbering agree. -/
theorem predecessor_eq (hg : u.v.1.2 = v.v.1.2) (hb : u.p.block = v.p.block) :
    u.predecessor i = v.predecessor j := by
  obtain ⟨hk, hs⟩ := Prod.mk.inj (relativePointer_eq he)
  obtain ⟨⟨p, _, hp, hp'⟩, ht⟩ := related_occurrence hu hv hk
  have ha : (u.H.units.place i.val.1).1.2 = (v.H.units.place j.val.1).1.2 :=
    (congrArg Prod.snd hp).symm.trans ((u.group_node p).trans
      (hg.trans ((v.group_node p).symm.trans (congrArg Prod.snd hp'))))
  have hc : (u.G.units.place i.val.1).2 = (v.G.units.place j.val.1).2 :=
    (splitCell a u.ha).injective (Prod.ext ha ht)
  have hh := congrArg Prod.fst hk
  refine Prod.ext hh (Prod.ext ?_ hs)
  change (u.p.vertex i.val.1).2.1 = (v.p.vertex j.val.1).2.1
  rw [u.p.vertex_eq, v.p.vertex_eq, hb, hc]

end Unification.OmegaNetworks.Assembly.State
end
