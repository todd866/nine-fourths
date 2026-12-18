-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local network namespace and list estimates.
import Unification.OmegaNetworks.HardEncoding

/-!
# Relocating frozen stations after a reset

Retain the old seat and the suffix of the mixed block. The child block
supplies the prefix, so the inverse mixer recovers the original block.
The ownership test suppresses duplicates at all other children.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset.Setup

open Packing Coloring
open scoped Classical
variable {F : Type} [Field F] [Fintype F] {A : Template F} {u a Δ D Y w : ℕ} {W c : ℝ}
  [NeZero Y] [NeZero w] (T : Attachment A) (U : Setup A.scheme A.scheme.h u a Δ D Y w W)
  {R : Rotor F Y w} {fit : U.Fits R c} {e cap t d : ℕ} {b : Book A.scheme u e cap}

local notation "n" => A.scheme.h - a
local notation "k" => A.scheme.h - a + T.k

def recover (i : B a) (j : B n) : Cell A.scheme.h :=
  U.Z.π.symm ((splitCell a U.groups).symm ((cellIndex a).symm i, (cellIndex _).symm j))

omit [Fintype F] [NeZero Y] [NeZero w] in
theorem recover_eq (i : B a) (j : B n) (s : Cell A.scheme.h) :
    U.recover i j = s ↔ i = cellIndex a (U.Z.group s) ∧
      j = cellIndex _ (suffix a (U.Z.π s)) := by
  unfold recover
  rw [LinearEquiv.symm_apply_eq, Equiv.symm_apply_eq]
  change (_, _) = (U.Z.group s, suffix a (U.Z.π s)) ↔ _
  rw [Prod.mk.injEq, Equiv.symm_apply_eq, Equiv.symm_apply_eq]

def resetSlot (slot : U.T → B T.k) (i : U.T) : B k :=
  (Match.rowIndex n T.k).symm (cellIndex _ (suffix a (U.Z.π (U.G.park i).2)), slot i)

omit [Fintype F] [NeZero Y] [NeZero w] in
theorem resetSlot_pos (slot : U.T → B T.k) (hs : ∀ i, slot i ≠ 0) (i : U.T) :
    resetSlot T U slot i ≠ 0 := by
  intro h
  have hz : (Match.rowIndex n T.k 0).2 = 0 := by apply Fin.ext; simp [Match.rowIndex]
  have h' := congrArg (fun z => (Match.rowIndex n T.k z).2) h
  rw [resetSlot, Equiv.apply_symm_apply, hz] at h'
  exact hs i h'

variable {U} (M : Template.Meter) (L : U.Layout R fit b (A.scheme.m + t) d)
local notation "Out" => A.resetTarget b M (A.scheme.m + t) d a
local notation "P" => U.result R fit

def hosts (j : B (A.scheme.m + t)) (s : Cell A.scheme.h) :=
  ∃ v, L.host ((P).owner (v, s)).2 = j

def relocation : T.Relocation Out k where
  parent := Setup.parent A t
  prev v i j :=
    let y := Match.rowIndex n T.k j
    let s := U.recover i y.1
    if hosts L v s then some (cellIndex _ s, y.2) else none

variable {L} {locate : Coord R A.scheme.h a Δ ↪ B t} (pl : Placed A L locate)

include pl in
theorem Placed.owner_parent (v : U.G.V) (j : Cell A.scheme.h) :
    Setup.parent A t (L.host ((P).owner (v, j)).2) = U.post.host v := by
  rw [pl.parent, (P).origin_owner]

include pl in
theorem Placed.back (slot : U.T → B T.k) (i : U.T) (v : B (A.scheme.m + t)) (j : B a) (s : B k) :
    (relocation T M L).back (v, j, s) =
      some (U.post.host (U.G.park i).1, cellIndex _ (U.G.park i).2, slot i) ↔
    (v, j, s) = (L.host ((U.graph R fit).park i).1, cellIndex a ((U.graph R fit).park i).2,
      resetSlot T U slot i) := by
  let p := U.G.park i
  let q := Match.rowIndex n T.k
  let block := U.recover j (q s).1
  let grp := cellIndex a (U.Z.group p.2)
  let suffixIdx := cellIndex _ (suffix a (U.Z.π p.2))
  let dest := L.host ((P).owner p).2
  change Option.map (Prod.mk (Setup.parent A t v))
    (if hosts L v block then some (cellIndex _ block, (q s).2) else none) =
    some (U.post.host p.1, cellIndex _ p.2, slot i) ↔ (v, j, s) = (dest, grp, q.symm (suffixIdx, slot i))
  constructor
  · intro he
    split at he <;> try contradiction
    rename_i h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, (cellIndex _).injective.eq_iff] at he
    obtain ⟨hv, hb, hs⟩ := he
    obtain ⟨hj, hq⟩ := (U.recover_eq ..).mp hb
    obtain ⟨u, hu⟩ := h
    have hu' : u = p.1 := U.post.host.injective ((pl.owner_parent u block).symm.trans (hu ▸ hv))
    rw [hu', hb] at hu
    exact Prod.ext hu.symm (Prod.ext hj (q.eq_symm_apply.mpr (Prod.ext hq hs)))
  · intro he
    obtain ⟨hv, hj, hs⟩ := (by simpa only [Prod.mk.injEq] using he)
    have eqn := q.eq_symm_apply.mp hs
    have hb : block = p.2 := (U.recover_eq ..).mpr ⟨hj, congrArg Prod.fst eqn⟩
    have ok : hosts L v block := ⟨p.1, by rw [hb]; exact hv.symm⟩
    rw [ite_eq_left ok, Option.map_some, hb, eqn, hv, show Setup.parent A t dest = U.post.host p.1 from pl.owner_parent ..]

include pl in
theorem Placed.moves {x y : Wire} {Z : Border F U.T x y U.x U.y} {s : (Out).format.obj}
    {r : T.format.obj} (q : T.Encloses r U.G Z) (p : (Out).Encodes s (U.graph R fit))
    (h : q.core.post.host = U.post.host) (h' : p.post.host = L.host) :
    (relocation T M L).Moves q p (resetSlot T U q.slot) where
  positive := resetSlot_pos T U q.slot q.positive
  iff := by
    rintro ⟨v, j, s⟩ i
    rw [q.frozen, q.core.block, p.block, h, h']
    exact pl.back T M q.slot i v j s

end Unification.OmegaNetworks.Assembly.History.Reset.Setup
end

/-! # Active and vacant output records of a reset -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset.Setup
open Packing Coloring BatchDescent.Trail
open scoped Classical

variable {F : Type} [Field F] [Fintype F] {A : Template F} {u a Δ D Y w : ℕ} {B' c : ℝ}
  [NeZero Y] [NeZero w] {U V : Setup A.scheme A.scheme.h u a Δ D Y w B'} {R : Rotor F Y w}
  {fit : U.Fits R c} {fit' : V.Fits R c} {e cap mx dx : ℕ} {b : Book A.scheme u e cap}
  (M : Template.Meter) (L : U.Layout R fit b mx dx) (g : (Child.Graph mx dx).obj)
  (parent : B mx → B A.scheme.m)
local notation "E" => (A.resetTarget b M mx dx a)

def emitted : (Tile.whole A E).obj := (printed M L g, (L.move parent).commands)

def vacant : (Tile.output A E).obj :=
  (((Post.record dx e b.d (.addr cap)).serial Post.vacant, 0), fun _ _ => point A.scheme none)

theorem emitted_vacant {v : B mx} (hv : v ∉ Set.range L.host) (i : B a) :
    Tile.part A E (emitted M L g parent) v i = vacant M := by
  have he : (v, i, 0) ∉ Set.range L.vertex := by
    rintro ⟨t, ht⟩
    exact hv ⟨t.2, congrArg Prod.fst ht⟩
  have hp (j : B 0) (t : B e) : ((v, i, j), t) ∉ Set.range L.span := by
    rintro ⟨x, hx⟩
    exact hv ⟨(whereAt _ _ x).2, congrArg (fun p => p.1.1) hx⟩
  apply Prod.ext
  · apply Prod.ext
    · exact congrArg (Post.record dx e b.d (.addr cap)).serial
        (L.record_vacant (b.size _ _) (b.data L) _ he)
    · change counters M L v i = 0
      unfold counters
      exact Function.extend_apply' _ _ _ hv
  · funext j t
    exact congrArg (point A.scheme) (L.read_idle parent _ (hp j t))

theorem emitted_at (blk : L.block = (cellIndex a).toEmbedding) (v : U.At R fit) :
    Tile.part A E (emitted M L g parent) (L.host v.2) (L.block v.1) =
      (((b.output L g.1 (L.host v.2)).2 (L.block v.1), M.read (U.graph R fit) v.swap),
        localPointers L parent v) := by
  refine Prod.ext (Prod.ext rfl ?_) rfl
  change (E).counter (printed M L g) (L.host v.2) (L.block v.1) = _
  rw [blk]
  exact counter_at M L g v.2 v.1

variable (L' : V.Layout R fit' b mx dx) (g' : (Child.Graph mx dx).obj)

theorem volume_eq (H : b.Ready L g.1) (H' : b.Ready L' g'.1)
    (v : U.At R fit) (z : V.At R fit')
    (eq : (b.output L g.1 (L.host v.2)).2 (L.block v.1) = (b.output L' g'.1 (L'.host z.2)).2 (L'.block z.1)) :
    (U.graph R fit).tetherLoad v.swap + degree (U.graph R fit).pair v.swap * u =
      (V.graph R fit').tetherLoad z.swap + degree (V.graph R fit').pair z.swap * u := by
  have he : H.posting.atBlock v.swap = H'.posting.atBlock z.swap := congrArg (b.scheme mx dx a).decode eq
  exact congrArg₂ (·+·)
    ((H.posting.exterior_volume v.swap).symm.trans
      ((congrArg (fun r => r.volume false) he).trans (H'.posting.exterior_volume z.swap)))
    ((H.posting.internal_volume v.swap).symm.trans
      ((congrArg (fun r => r.volume true) he).trans (H'.posting.internal_volume z.swap)))

end Unification.OmegaNetworks.Assembly.History.Reset.Setup
end

/-! # The attachment query issued by a reset -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset.Setup

open Packing Coloring
open scoped Classical
variable {F : Type} [Field F] [Fintype F] {A : Template F} {u a Δ D Y w : ℕ} {W c : ℝ}
  [NeZero Y] [NeZero w] (T : Attachment A) {U : Setup A.scheme A.scheme.h u a Δ D Y w W}
  {R : Rotor F Y w} {fit : U.Fits R c} {e cap t d : ℕ} {b : Book A.scheme u e cap}
  (M : Template.Meter) (L : U.Layout R fit b (A.scheme.m + t) d)
  (g : (Child.Graph (A.scheme.m + t) d).obj) (old : T.format.obj)

local notation "Out" => A.resetTarget b M (A.scheme.m + t) d a

def query : Attachment.Query T Out (A.scheme.h - a + T.k) 0 where
  R := relocation T M L
  M := L.move (parent A t)
  old := old
  fresh := printed M L g
  active j _ := decide (j ∈ Set.range L.host)

theorem query_active (p : (Out).Encodes (printed M L g) (U.graph R fit))
    (hp : p.post.host = L.host) : Attachment.Relocation.WriteActive p (query T M L g old).active := by
  intro i j
  change decide (i ∈ Set.range L.host) = true ↔ _
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨v, rfl⟩
    let q : (U.graph R fit).diagram.V := ((cellIndex a).symm j, v)
    refine ⟨q, ?_⟩
    rw [p.post.vertex_eq, hp, p.block]
    change (L.host v, cellIndex a ((cellIndex a).symm j), _) = _
    rw [Equiv.apply_symm_apply]
  · rintro ⟨q, hq⟩
    rw [p.post.vertex_eq, hp] at hq
    exact ⟨_, congrArg Prod.fst hq⟩

end Unification.OmegaNetworks.Assembly.History.Reset.Setup
end

/-!
# Relative neighbor addresses of a reset host

Each occupied column names the adjacent host by a parent hop and
a hardware suffix. Unused columns return to the current host.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset.Setup
open Coloring Packing Finset
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {u h a Δ D Y w : ℕ} {W cost : ℝ}
  [NeZero Y] [NeZero w] (U : Setup S h u a Δ D Y w W) (R : Rotor F Y w)
  (fit : U.Fits R cost) (full : Bool)
local notation "t" => (Child.extra R Δ (h - a))
local notation "d" => (Child.width D Y full)
local notation "V" => HostNet.V (U.graph R fit)
local notation "col" => (Child.Suffix S.d t d)
local notation "adj" => (U.neighbors R fit full)
local notation "code" => (Child.code R Δ (h - a))
local notation "split" => (U.parts R fit)
local notation "hop" => (BatchDescent.Trail.hop S.d)
local notation "idx" => (U.index R fit full)

def vacantSuffix (z : B t) : (col).obj := ((false, false), fun _ => ((false, false), hop none, z))

def liveSuffix (v : V) : (col).obj :=
  ((true, decide ((U.graph R fit).frozen v)), fun j =>
    if hj : ∃ x ∈ adj v, idx v x = j then
      let x := hj.choose
      ((true, decide (x ∈ (U.graph R fit).C v)), hop (U.chart.label (split v).1 (split x).1), code (split x).2)
    else ((false, false), hop none, code (split v).2))

def desc : B (S.m + t) → (col).obj :=
  Function.extend (U.host R fit) (U.liveSuffix R fit full)
    (fun i => vacantSuffix (S := S) (D := D) R full (Match.rowIndex _ _ i).2)

theorem desc_live (v : V) : U.desc R fit full (U.host R fit v) = U.liveSuffix R fit full v :=
  (U.host R fit).injective.extend_apply _ _ v

theorem desc_vacant (i : B (S.m + t)) (hi : i ∉ Set.range (U.host R fit)) :
    U.desc R fit full i = vacantSuffix (S := S) (D := D) R full (Match.rowIndex _ _ i).2 :=
  Function.extend_apply' _ _ _ hi

theorem suffix_used (P : U.Reading full) (v z : V) (he : z ∈ adj v) :
    (U.liveSuffix R fit full v).2 (idx v z) =
      ((true, decide (z ∈ (U.graph R fit).C v)), hop (U.chart.label (split v).1 (split z).1), code (split z).2) := by
  have h : ∃ x ∈ adj v, idx v x = idx v z := ⟨z, he, rfl⟩
  have eq : h.choose = z := U.index_inj R fit full P v
    (mem_insert_of_mem h.choose_spec.1) (mem_insert_of_mem he) h.choose_spec.2
  simp only [liveSuffix, dite_eq_left h, eq]

theorem suffix_spare (v : V) (j : B d) (he : ∀ z ∈ adj v, idx v z ≠ j) :
    (U.liveSuffix R fit full v).2 j = ((false, false), hop none, code (split v).2) := by
  have hn : ¬∃ x ∈ adj v, idx v x = j := by rintro ⟨x, hx, hh⟩; exact he x hx hh
  simp only [liveSuffix, dite_eq_right hn]

end Unification.OmegaNetworks.Assembly.History.Reset.Setup
end

/-! # The emitted child header describes the reset graph exactly -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset.Setup
open Packing Coloring Finset
open scoped Classical

variable {F : Type} [Field F] {A : Template F} {u a Δ D Y w k : ℕ} {W cost : ℝ}
  [NeZero Y] [NeZero w] (U : Setup A.scheme A.scheme.h u a Δ D Y w W)
  (R : Rotor F Y w) (fit : U.Fits R cost) (b : Board A U k)

local notation "t" => (Child.extra R Δ (A.scheme.h - a))
local notation "d" => (Child.width D Y A.full)
local notation "host" => (U.host R fit)
local notation "parts" => (U.parts R fit)

local notation "idx" => (U.index R fit A.full)
local notation "profile" => (U.desc R fit A.full)

theorem describes : Child.Describes A.full (U.graph R fit) host idx
      (Child.build _ _ _ _ (A.nav b.tape.1, profile)) := by
  let src : (Child.Input A.scheme.m A.scheme.d t d).obj := (A.nav b.tape.1, profile)
  apply Child.describes_of_columns
  · intro i
    change (profile i).1.1 = true ↔ _
    by_cases hi : i ∈ Set.range host
    · obtain ⟨j, rfl⟩ := hi
      rw [desc_live]
      exact ⟨fun _ => ⟨j, rfl⟩, fun _ => rfl⟩
    · rw [desc_vacant _ _ _ _ _ hi]
      exact ⟨fun e => Bool.noConfusion e, fun he => (hi he).elim⟩
  · intro i
    change (profile (host i)).1.2 = true ↔ _
    rw [desc_live]
    exact decide_eq_true_iff
  · intro i hi j
    apply Child.build_stay src i j
    change ((profile i).2 j).2 = _
    rw [desc_vacant _ _ _ _ _ hi]
    rfl
  · intro i j he
    have hd := U.suffix_used R fit A.full b.read i j he
    rw [← desc_live] at hd
    refine ⟨?_, congrArg Prod.fst hd⟩
    have hx := Child.build_hop src (host i) (idx i j) _ _ (congrArg Prod.snd hd)
    rw [host_parts] at hx
    have hn := b.parent_hop _ _ (U.parent_mem R fit A.full he)
    refine hx.trans ?_
    change (Match.rowIndex _ t).symm ((U.chart.label (parts i).1 (parts j).1).elim _ (A.nav b.tape.1 _), _) = _
    rw [hn]
    rfl
  · intro i j he
    have hd := U.suffix_spare R fit A.full i j he
    rw [← desc_live] at hd
    refine ⟨Child.build_stay src (host i) j ?_, congrArg Prod.fst hd⟩
    rw [host_parts]
    exact congrArg Prod.snd hd

end Unification.OmegaNetworks.Assembly.History.Reset.Setup
end

/-! # Matching the relative addresses in two reset headers -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset.Setup.Preview
open Coloring Packing Finset
open scoped Classical
variable {F : Type} [Field F] {S : Scheme F} {u h a Δ D Y w : ℕ} {W cost : ℝ}
  [NeZero Y] [NeZero w] {U V : Setup S h u a Δ D Y w W} {full : Bool} {n k : ℕ}
  {P : U.Reading full} {Q : V.Reading full} {T : Relation U V}
  (p : Preview P Q T n) (R : Rotor F Y w) (fu : U.Fits R cost) (fv : V.Fits R cost)
  {x x' : (U.graph R fu).V} {y y' : (V.graph R fv).V} (hk : k + 4 ≤ n)
  (hr : T k (U.parts R fu x).1 (V.parts R fv y).1)
  (he : (U.parts R fu x).2 = (V.parts R fv y).2)

include p hk hr he
private theorem used_eq (i : B (Child.width D Y full))
    (hx : ∃ v ∈ U.neighbors R fu full x, U.index R fu full x v = i) :
    (U.liveSuffix R fu full x).2 i = (V.liveSuffix R fv full y).2 i := by
  obtain ⟨v, hv, rfl⟩ := hx
  obtain ⟨z, hz, ht, hv'⟩ := p.adjacent R fu fv full id hk hr he hv
  have hw := p.widen (by omega : k + 1 ≤ n) ht
  have hi := p.idx_match R fu fv hk hr he hw hv'
  have hc : v ∈ (U.graph R fu).C x ↔ z ∈ (V.graph R fv).C y :=
    p.neighbors_iff R fu fv hk hr he hw hv' false (by simp)
  rw [U.suffix_used R fu full P x v hv, hi, V.suffix_used R fv full Q y z hz]
  simp only [hc, p.labels (by omega : k < n) hr hw, hv']

theorem suffix_eq (hf : (U.graph R fu).frozen x ↔ (V.graph R fv).frozen y) :
    U.liveSuffix R fu full x = V.liveSuffix R fv full y := by
  apply Prod.ext
  · simp only [liveSuffix, hf]
  funext i
  by_cases hx : ∃ v ∈ U.neighbors R fu full x, U.index R fu full x v = i
  · exact p.used_eq R fu fv hk hr he i hx
  by_cases hy : ∃ v ∈ V.neighbors R fv full y, V.index R fv full y v = i
  · exact (p.symm.used_eq R fv fu hk hr he.symm i hy).symm
  push Not at hx hy
  rw [U.suffix_spare R fu full x i hx, V.suffix_spare R fv full y i hy, he]

end Unification.OmegaNetworks.Assembly.History.Reset.Setup.Preview
end

/-! # Equal samples determine the same local reset -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset.Board
open Coloring Packing
open scoped Classical
variable {F : Type} [Field F] {A : Template F} {u a Δ D Y w k n : ℕ} {W : ℝ}
  {U V : Setup A.scheme A.scheme.h u a Δ D Y w W}
  (b : Board A U k) (c : Board A V k) (v : U.G.V) (z : V.G.V) (σ : Cell a)

def path : U.Relation V := fun n i j =>
  ∃ p : List (B A.scheme.d), p.length ≤ n ∧ node v p = i ∧ node z p = j

theorem start : path v z 0 v z := ⟨[], le_rfl, rfl, rfl⟩

structure Sample (n : ℕ) : Prop where
  mixer : b.tape.2.1 = c.tape.2.1
  mask : Tile.mask A n b.tape.1 (U.post.host v) = Tile.mask A n c.tape.1 (V.post.host z)
  rows : (Window.reads n (Tile.packet A a k U.groups b.tape) (U.post.host v)).2 (cellIndex a σ) =
    (Window.reads n (Tile.packet A a k V.groups c.tape) (V.post.host z)).2 (cellIndex a σ)

variable {b c v z σ}

theorem sample {t : ℕ} (i j : B t)
    (he : Tile.look A a k U.groups n t b.tape ((Match.rowIndex _ t).symm (U.post.host v, i)) (cellIndex a σ) =
      Tile.look A a k V.groups n t c.tape ((Match.rowIndex _ t).symm (V.post.host z, j)) (cellIndex a σ)) :
    Sample b c v z σ n := by
  simp only [Tile.look, Equiv.apply_symm_apply, Prod.mk.injEq] at he
  exact ⟨he.2.1.1, he.2.2.1, he.2.2.2⟩

namespace Sample
variable (e : Sample b c v z σ n) {i i' : U.G.V} {j j' : V.G.V}
include e

theorem mix : U.Z.π = V.Z.π := by rw [b.mix, c.mix, e.mixer]

theorem same (h : path v z n i j) (h' : path v z n i' j') : i = i' ↔ j = j' := by
  obtain ⟨p, hp, rfl, rfl⟩ := h
  obtain ⟨q, hq, rfl, rfl⟩ := h'
  obtain ⟨r, hr⟩ := Assembly.Child.visit_slot p hp
  obtain ⟨s, hs⟩ := Assembly.Child.visit_slot q hq
  have eq := congrFun (congrFun e.mask r) s
  simp only [Tile.mask, hr, hs, ← b.at_node, ← c.at_node, U.post.host.injective.eq_iff,
    V.post.host.injective.eq_iff, decide_eq_decide] at eq
  exact eq

theorem row (h : path v z n i j) : b.localRow i σ = c.localRow j σ := by
  obtain ⟨p, hp, rfl, rfl⟩ := h
  obtain ⟨r, hr⟩ := Assembly.Child.visit_slot p hp
  have eq := congrFun e.rows r
  change ((Tile.packet A a k U.groups b.tape) (Neighborhood.walks n (A.nav b.tape.1) _ r)).2 _ =
    ((Tile.packet A a k V.groups c.tape) (Neighborhood.walks n (A.nav c.tape.1) _ r)).2 _ at eq
  rw [hr, hr, ← b.at_node, ← c.at_node] at eq
  exact eq

theorem record (h : path v z n i j) (x : Cell A.scheme.h) (hx : U.Z.group x = σ) :
    U.tag i x = V.tag j x ∧ A.counter b.tape.1 (U.post.host i) (cellIndex _ x) =
      A.counter c.tape.1 (V.post.host j) (cellIndex _ x) := by
  let r := cellIndex _ (splitCell a U.groups (U.Z.π x)).2
  have hp : Mixing.original A.scheme.h a U.groups b.tape.2.1 (cellIndex a σ) r = x :=
    hx ▸ b.original x
  have hq : Mixing.original A.scheme.h a V.groups c.tape.2.1 (cellIndex a σ) r = x := by
    rw [← e.mixer]; exact hp
  have he := congrFun (congrArg (fun w => w.2.2) (e.row h)) r
  simp only [localRow, Tile.packet, hp, hq, Prod.mk.injEq] at he
  rw [b.tag, c.tag]
  exact he

theorem look : Setup.Look b.read c.read σ (path v z) n := by
  refine ⟨?_, e.same, ?_, b.margin.trans c.margin.symm, e.mix, ?_, ?_, ?_, ?_, ?_⟩
  · rintro l m i j hm ⟨p, hp, rfl, rfl⟩
    exact ⟨p, hp.trans hm, rfl, rfl⟩
  · rintro l i j ⟨p, hp, rfl, rfl⟩ q
    exact ⟨q::p, Nat.succ_le_succ hp, rfl, rfl⟩
  · intro i j h
    rw [b.flags, c.flags]
    exact congrArg (fun w => w.2.1) (e.row h)
  · intro i j h; funext s
    rw [b.counts, c.counts]
    exact congrArg (fun w => (w.1.2 s).val) (e.row h)
  · intro i j h
    rw [b.depth, c.depth]
    exact congrArg (fun w => w.1.1.val) (e.row h)
  · exact fun h x hx => (e.record h x hx).1
  · intro i j h x hx
    rw [b.load, c.load, (e.record h x hx).2]

end Sample
end Unification.OmegaNetworks.Assembly.History.Reset.Board
end

/-! # Deciding occupancy and the relative address of a child -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset.Board
open Packing Coloring Setup
open scoped Classical
variable {F : Type} [Field F] [Fintype F] {A : Template F} {u a Δ D Y w k n : ℕ} {W cost : ℝ}
  [NeZero Y] [NeZero w] {U V : Setup A.scheme A.scheme.h u a Δ D Y w W}
  {b : Board A U k} {c : Board A V k}
  {R : Rotor F Y w} {fit : U.Fits R cost} {fit' : V.Fits R cost}
  {e cap t d : ℕ} {B' : Book A.scheme u e cap}
  {L : U.Layout R fit B' (A.scheme.m + t) d} {L' : V.Layout R fit' B' (A.scheme.m + t) d}
  {locate : Coord R A.scheme.h a Δ ↪ B t}

theorem matched (hL : Placed A L locate) (hL' : Placed A L' locate)
    {v z : B (A.scheme.m + t)} {i j : B a}
    (he : Tile.look A a k U.groups n t b.tape v i = Tile.look A a k V.groups n t c.tape z j) :
    (v ∉ Set.range L.host ∧ z ∉ Set.range L'.host) ∨
    ∃ σ s q loc, i = cellIndex _ σ ∧ j = cellIndex _ σ ∧
      v = L.host (U.station R fit σ s loc).2 ∧ z = L'.host (V.station R fit' σ q loc).2 ∧
      Sample b c s q σ n := by
  obtain ⟨⟨v, r⟩, rfl⟩ := (Match.rowIndex A.scheme.m t).symm.surjective v
  obtain ⟨⟨z, r'⟩, rfl⟩ := (Match.rowIndex A.scheme.m t).symm.surjective z
  have h := he
  simp only [Tile.look, Equiv.apply_symm_apply, Prod.mk.injEq] at h
  obtain ⟨⟨live, rfl⟩, ⟨_, rfl⟩, _⟩ := h
  have eqv : v ∈ Set.range U.post.host ↔ z ∈ Set.range V.post.host := by rw [← b.live, ← c.live, live]
  by_cases hv : v ∈ Set.range U.post.host ∧ r ∈ Set.range locate
  · obtain ⟨q, rfl⟩ := eqv.mp hv.1
    obtain ⟨⟨s, rfl⟩, ⟨loc, rfl⟩⟩ := hv
    obtain ⟨σ, rfl⟩ := (cellIndex a).surjective i
    exact .inr ⟨σ, s, q, loc, rfl, rfl, (hL.host ..).symm, (hL'.host ..).symm, sample _ _ he⟩
  · left
    rw [hL.live, hL'.live, ← eqv]
    exact ⟨hv, hv⟩

end Unification.OmegaNetworks.Assembly.History.Reset.Board
end

/-! # The frozen-seat pointers depend only on the local sample -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset

open Setup Coloring Packing
open scoped Classical
variable {F : Type} [Field F] [Fintype F] {A : Template F} {u a Δ D Y w k n : ℕ} {W cost : ℝ}
  [NeZero Y] [NeZero w] {U V : Setup A.scheme A.scheme.h u a Δ D Y w W}
  {b : Board A U k} {c : Board A V k}
  {R : Rotor F Y w} {fit : U.Fits R cost} {fit' : V.Fits R cost}
  {e cap t d : ℕ} {B' : Book A.scheme u e cap}
  {L : U.Layout R fit B' (A.scheme.m + t) d} {L' : V.Layout R fit' B' (A.scheme.m + t) d}
  {locate : Coord R A.scheme.h a Δ ↪ B t}

private theorem hosts_at (σ : Cell a) (v : U.G.V) (loc : Coord R A.scheme.h a Δ)
    (x : Cell A.scheme.h) (hx : U.Z.group x = σ) :
    hosts L (L.host (U.station R fit σ v loc).2) x ↔
      (U.result R fit).owner (v, x) = U.station R fit σ v loc := by
  constructor
  · rintro ⟨w, hw⟩
    have he := L.host.injective hw
    have hv := congrArg (U.result R fit).origin he
    rw [(U.result R fit).origin_owner, station_owner] at hv
    change w = v at hv
    subst w
    exact Prod.ext hx he
  · exact fun h => ⟨v, congrArg (fun p => L.host p.2) h⟩

private theorem no_host {v : B (A.scheme.m + t)} (hv : v ∉ Set.range L.host) (x : Cell A.scheme.h) :
    ¬ hosts L v x := fun ⟨_, h⟩ => hv ⟨_, h⟩

variable (T : Attachment A) (M : Template.Meter) (hL : Placed A L locate) (hL' : Placed A L' locate)
  (hn : A.scheme.h - a + 2 < n) (hD : 0 < D) (delayed : A.full = false → A.scheme.h - a ≤ 32 * Nat.clog 2 (2 * D))
  {v z : B (A.scheme.m + t)} {i j : B a}
  (he : Tile.look A a k U.groups n t b.tape v i = Tile.look A a k V.groups n t c.tape z j)

include hL hL' hn hD delayed he in
theorem Board.relocate_eq :
    (relocation T M L).prev v i = (relocation T M L').prev z j := by
  rcases Board.matched hL hL' he with ⟨hv, hz⟩ | ⟨σ, s, q, loc, rfl, rfl, rfl, rfl, e⟩
  · funext k
    simp only [relocation, no_host hv, no_host hz, ite_false]
  · have ha := (e.look.region hn hD delayed).toSurvey.agree (k := 0) (by omega) (Board.start s q)
    have hx (y : B (A.scheme.h - a)) : U.recover (cellIndex a σ) y = V.recover (cellIndex a σ) y := by
      unfold recover
      rw [e.mix]
    funext k
    let y := (Match.rowIndex (A.scheme.h - a) T.k k).1
    let x := U.recover (cellIndex a σ) y
    have hu : U.Z.group x = σ :=
      (cellIndex a).injective ((U.recover_eq (cellIndex a σ) y x).mp rfl).1.symm
    have hv : V.Z.group x = σ := (ha.group x).symm.trans hu
    have eqn : hosts L (L.host (U.station R fit σ s loc).2) x ↔
        hosts L' (L'.host (V.station R fit' σ q loc).2) x := by
      rw [hosts_at _ _ _ _ hu, hosts_at _ _ _ _ hv]
      exact ⟨fun h => ha.owner_here h, fun h => ha.symm.owner_here h⟩
    simp only [relocation, ← hx]
    exact if_congr eqn rfl rfl

include hL hL' hn hD delayed he in
theorem Board.query_eq {g g' : (Child.Graph (A.scheme.m + t) d).obj} (old old' : T.format.obj)
    (hm : Tile.part A (A.resetTarget B' M _ d a) (emitted M L g (parent A t)) v i =
      Tile.part A (A.resetTarget B' M _ d a) (emitted M L' g' (parent A t)) z j) :
    ((query T M L g old).ticketAt v i).2 = ((query T M L' g' old').ticketAt z j).2 := by
  have hl : v ∈ Set.range L.host ↔ z ∈ Set.range L'.host := by
    rcases Board.matched hL hL' he with ⟨hv, hz⟩ | ⟨σ, s, q, loc, _, _, rfl, rfl, _⟩
    · exact iff_of_false hv hz
    · exact iff_of_true ⟨_, rfl⟩ ⟨_, rfl⟩
  have hprev := Board.relocate_eq T M hL hL' hn hD delayed he
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact decide_eq_decide.mpr hl
  · exact congrFun (congrArg Prod.snd hm) 0
  · exact funext fun k => congrArg T.tag (congrFun hprev k)

end Unification.OmegaNetworks.Assembly.History.Reset
end

/-! # Local determination of the charge and history carried through a reset -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset
open Packing
open scoped Classical

variable {F : Type} [Field F] {u a Δ D Y w : ℕ} {W cost : ℝ} [NeZero Y] [NeZero w]

namespace Setup

variable {S : Scheme F} {h : ℕ} {U V : Setup S h u a Δ D Y w W} {R : Rotor F Y w}
  {fit : U.Fits R cost} {fit' : V.Fits R cost} {v : U.G.V} {z : V.G.V}
  {σ : Cell a} {loc : Coord R h a Δ}

private theorem local_sum (x : U.G.V × Cell h → ℝ) :
    push (Prod.swap ∘ (U.result R fit).owner) x (U.station R fit σ v loc).swap =
      ∑ j, if (U.result R fit).owner (v, j) = U.station R fit σ v loc then x (v, j) else 0 := by
  unfold push
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single v]
  · simp
  · intro t ht
    refine Finset.sum_eq_zero fun j _ => ite_eq_right ?_
    intro he
    exact ht (owner_here (Prod.swap_injective he)).2

private theorem Agree.push_eq (g : Agree U V σ v z) (x : U.G.V × Cell h → ℝ)
    (y : V.G.V × Cell h → ℝ) (eq : ∀ j, U.Z.group j = σ → x (v, j) = y (z, j)) :
    push (Prod.swap ∘ (U.result R fit).owner) x (U.station R fit σ v loc).swap =
      push (Prod.swap ∘ (V.result R fit').owner) y (V.station R fit' σ z loc).swap := by
  rw [local_sum, local_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : (U.result R fit).owner (v, j) = U.station R fit σ v loc
  · rw [ite_eq_left hj, ite_eq_left (g.owner_here hj)]
    exact eq j (Setup.owner_here hj).1
  · exact (ite_eq_right hj).trans (ite_eq_right (fun h => hj (g.symm.owner_here h))).symm

private theorem after_past :
    ((U.graph R fit).past (U.station R fit σ v loc).swap : ℝ) =
      push (Prod.swap ∘ (U.result R fit).owner)
        (fun x => (U.G.past x + degree U.G.pair x * u : ℕ)) (U.station R fit σ v loc).swap := by
  change (U.G.carried _ _ : ℝ) = _
  simp only [HostNet.carried, push, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero]

private theorem after_park :
    push (U.graph R fit).park U.L.charge (U.station R fit σ v loc).swap =
      push (Prod.swap ∘ (U.result R fit).owner) (push U.G.park U.L.charge) (U.station R fit σ v loc).swap :=
  (push_comp U.G.park (Prod.swap ∘ (U.result R fit).owner) U.L.charge _).symm

end Setup

namespace Board

variable {A : Template F} {U V : Setup A.scheme A.scheme.h u a Δ D Y w W}
  {k n : ℕ} {b : Board A U k} {c : Board A V k} {v : U.G.V} {z : V.G.V} {σ : Cell a}

/-- Equal records give the same past, parked charge and internal volume.
Once the new arities match, all three arguments of the meter agree. -/
theorem Sample.meter (e : Sample b c v z σ n) (hn : A.scheme.h - a + 8 ≤ n)
    (hD : 0 < D) (delayed : A.full = false → A.scheme.h - a ≤ 32 * Nat.clog 2 (2 * D))
    (M : Template.Meter) (R : Rotor F Y w) (fit : U.Fits R cost) (fit' : V.Fits R cost)
    (loc : Setup.Coord R A.scheme.h a Δ)
    (har : let p := (U.station R fit σ v loc).swap
           let q := (V.station R fit' σ z loc).swap
           (U.graph R fit).tetherLoad p + degree (U.graph R fit).pair p * u =
             (V.graph R fit').tetherLoad q + degree (V.graph R fit').pair q * u) :
    M.read (U.graph R fit) (U.station R fit σ v loc).swap =
      M.read (V.graph R fit') (V.station R fit' σ z loc).swap := by
  have region := e.look.region (show A.scheme.h - a + 2 < n by omega) hD delayed
  have g := region.toSurvey.agree (by omega) (start v z)
  have records := e.record (e.look.widen (Nat.zero_le n) (start v z))
  unfold Template.Meter.read
  dsimp only at har
  rw [har]
  refine congrArg₂ (M.encode _) ?_ ?_
  · rw [Setup.after_park, Setup.after_park]
    apply g.push_eq
    intro j hj
    rw [b.park, c.park, (records j hj).2]
  · apply Nat.cast_injective (R := ℝ)
    rw [Setup.after_past, Setup.after_past]
    apply g.push_eq
    intro j hj
    have hc := records j hj
    have htag : U.post.atBlock (v, j) = V.post.atBlock (z, j) := congrArg A.scheme.decode hc.1
    simp only [← U.post.internal_volume, ← V.post.internal_volume, htag, b.past, c.past, hc.2]

end Board
end Unification.OmegaNetworks.Assembly.History.Reset
end

/-! # The full record at an occupied child is locally determined -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset.Board
open Packing Coloring Setup
open scoped Classical
variable {F : Type} [Field F] [Fintype F] {A : Template F} {u a Δ D Y w k n : ℕ} {W cost : ℝ}
  [NeZero Y] [NeZero w] {U V : Setup A.scheme A.scheme.h u a Δ D Y w W}
  {b : Board A U k} {c : Board A V k} {v : U.G.V} {z : V.G.V} {σ : Cell a}
  (p : Sample b c v z σ n) (hn : A.scheme.h - a + 8 ≤ n)
  (hD : 0 < D) (delayed : A.full = false → A.scheme.h - a ≤ 32 * Nat.clog 2 (2 * D))
  {R : Rotor F Y w} {fit : U.Fits R cost} {fit' : V.Fits R cost}
  {e cap m d : ℕ} {B' : Book A.scheme u e cap}
  {L : U.Layout R fit B' m d} {L' : V.Layout R fit' B' m d}
  (ha : Ranked L) (hb : Ranked L') (hi : IndexAgrees L L' (path v z) σ v z)
include p hn hD delayed ha hb hi

theorem Sample.corresponds : Corresponds L L' (path v z) σ v z (n - 1) := by
  refine ⟨p.look.region (by omega) hD delayed, by omega, start _ _, ?_, ?_, ha, hb, hi⟩
  · exact fun _ _ hr => p.look.tag (p.look.widen (by omega) hr)
  · ext x
    rw [b.block, c.block]

variable (hu : ∀ t, U.G.diagram.arity t = 0 → ∀ x, Transcript.sample (U.G.diagram.table t) x = 1)
  (hv : ∀ t, V.G.diagram.arity t = 0 → ∀ x, Transcript.sample (V.G.diagram.table t) x = 1)
  (loc : Coord R A.scheme.h a Δ)
local notation "x" => U.station R fit σ v loc
local notation "y" => V.station R fit' σ z loc
include hu hv

theorem Sample.payload : B'.data L x = B'.data L' y := by
  have h := p.corresponds hn hD delayed ha hb hi
  apply congrArg (canonical B'.ord u cap)
  funext w
  exact h.region.eval (k := 0) (by omega) h.root h.at_root hu hv (L.seat x) (L'.seat y) w w
    (fun i j he t => congrArg (fun s => w s t) (h.seat he))

variable (M : Template.Meter) {g g' : (Child.Graph m d).obj}
  (hs : B'.Ready L g.1) (ht : B'.Ready L' g'.1)
  (blk : L.block = (cellIndex a).toEmbedding) (blk' : L'.block = (cellIndex a).toEmbedding)
  (parent : B m → B A.scheme.m)
local notation "E" => A.resetTarget B' M m d a
include hs ht blk blk'

theorem Sample.cell :
    Tile.part A E (emitted M L g parent) (L.host (x).2) (cellIndex a σ) =
      Tile.part A E (emitted M L' g' parent) (L'.host (y).2) (cellIndex a σ) := by
  have h := p.corresponds hn hD delayed ha hb hi
  have payload := p.payload hn hD delayed ha hb hi hu hv loc
  have tag := h.tag loc g.1 g'.1 payload
  have arity := volume_eq L g L' g' hs ht x y tag
  have meter := p.meter hn hD delayed M R fit fit' loc arity
  have left := emitted_at M L g parent blk x
  have right := emitted_at M L' g' parent blk' y
  have he := left.trans ((Prod.ext (Prod.ext tag meter) (h.pointers parent loc)).trans right.symm)
  rw [blk, blk'] at he
  exact he

end Unification.OmegaNetworks.Assembly.History.Reset.Board
end

/-! # Passing the budget for old labels through a reset -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset

open Coloring Packing Finset
open scoped Classical

variable {T F : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {h u a : ℕ}
  {G : HostNet F L h u} {S : Scheme F} {r : S.format.obj} (p : S.Posting r G)
  {B' W : ℝ} {Hcap D : ℕ}
  (q : ResetResult F a G.N G.src G.dst G.ix G.load u B' W Hcap D)
  (v : Cell a × q.vertex)

local notation "Q" => G.afterReset q

theorem footprint_reset :
    push q.owner (fun t => (G.footprint t : ℝ)) v ≤ (Q).footprint v.swap := by
  let f := Prod.swap ∘ q.owner
  have he : push q.owner (fun t => (G.footprint t : ℝ)) v =
      push f (fun t => (G.footprint t : ℝ)) v.swap := by
    apply sum_congr rfl
    intro i _
    simp [f]
  have ext : push f (fun t => (G.tetherLoad t : ℝ)) v.swap = (Q).tetherLoad v.swap := by
    unfold HostNet.tetherLoad
    erw [← exterior_comp, port_load]
  have past : push f (fun t => (G.past t + degree G.pair t * u : ℕ)) v.swap =
      (Q).past v.swap := by
    change _ = (G.carried f v.swap : ℝ)
    simp only [HostNet.carried, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, push]
  have add : push f (fun t => (G.footprint t : ℝ)) v.swap =
      push f (fun t => (G.past t + degree G.pair t * u : ℕ)) v.swap +
        push f (fun t => (G.tetherLoad t : ℝ)) v.swap := by
    unfold push
    rw [← sum_add_distrib]
    refine sum_congr rfl fun t _ => ?_
    split_ifs
    · simp only [HostNet.footprint, Nat.cast_add]; exact add_right_comm _ _ _
    · exact (add_zero _).symm
  rw [he, add, ext, past]
  simp only [HostNet.footprint, Nat.cast_add]
  exact le_add_of_nonneg_right (Nat.cast_nonneg (α := ℝ) _)

def Charged (o : B S.ℓ ≃ B S.ℓ) (unit cost : ℕ) :=
  ∀ t : G.V × Cell h, 0 < G.tetherLoad t + degree G.pair t * u →
    Dense.used (o ((r (p.host t.1)).2 (p.block t.2))).val * unit ≤ cost * G.footprint t

variable {o : B S.ℓ ≃ B S.ℓ} {unit cost : ℕ}

theorem inherited_charge (tag : Charged p o unit cost) (hu : 0 < unit) :
    inherited p q v o * unit ≤ cost * (Q).footprint v.swap := by
  let c : ℝ := (cost : ℝ) / unit
  have hc : 0 ≤ c := by unfold c; positivity
  have hu' : (0 : ℝ) < unit := Nat.cast_pos.mpr hu
  let mass (t : G.V × Cell h) := c * (G.footprint t : ℝ)
  have hh := inherited_le p q v o mass (fun t => mul_nonneg hc (Nat.cast_nonneg _)) (by
    intro w hw
    let t := G.units.place w
    have ht := tag t (G.arity_active w hw)
    rw [oldLabel, p.vertex_eq]
    change (Dense.used (o ((r (p.host t.1)).2 (p.block t.2))).val : ℝ) ≤
      (cost : ℝ) / unit * G.footprint t
    rw [div_mul_eq_mul_div, le_div_iff₀ hu']
    exact_mod_cast ht)
  have hm : push q.owner mass v ≤ c * (Q).footprint v.swap := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (footprint_reset q v) hc)
    have ee := push_div q.owner (fun t => (G.footprint t : ℝ)) c⁻¹ v
    simp only [div_inv_eq_mul, mul_comm _ c] at ee
    exact ee.le
  have hh := hh.trans hm
  rw [show c = (cost : ℝ) / unit from rfl, div_mul_eq_mul_div, le_div_iff₀ hu'] at hh
  exact_mod_cast hh

theorem inherited_bound (tag : Charged p o unit cost) (hu : 0 < unit) (b : ℕ)
    (hm : (Q).mass ≤ L.cap) (hl : 89 * B' ≤ (b : ℝ) * unit) :
    inherited p q v o ≤ cost * (2 ^ L.discount * b) := by
  have hp : (Q).footprint v.swap ≤ 2 ^ L.discount * b * unit := by
    have hload := (G.reset_load q v.2 v.1).trans hl
    have he := ((Q).footprint_le hm v.swap).trans (mul_le_mul_of_nonneg_left hload (by positivity))
    rw [← mul_assoc] at he
    exact_mod_cast he
  apply Nat.le_of_mul_le_mul_right _ hu
  rw [mul_assoc]
  exact (inherited_charge p q v tag hu).trans (Nat.mul_le_mul_left _ hp)

end Unification.OmegaNetworks.Assembly.History.Reset
end

/-! # Charging an emitted reset label to the next occurrence -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset.Book.Ready
open Packing Coloring
open scoped Classical

variable {T F : Type} [Field F] [Fintype F] [Fintype T] {x y : Wire} {L : Fringe x y T} {h u a : ℕ}
  {G : HostNet F L h u} {S : Scheme F} {r : S.format.obj} {p : S.Posting r G}
  {B' W' : ℝ} {Hcap D : ℕ}
  {q : ResetResult F a G.N G.src G.dst G.ix G.load u B' W' Hcap D}
  {m d h' e cap : ℕ} {b : Book S u e cap}
  {A : Allocation p q (b.scheme m d h')} {nav : B m → B d → B m} (H : b.Ready A nav)
  {unit cost : ℕ}

theorem charged (tag : Charged p b.ord unit cost) (hu : 0 < unit) (hle : unit ≤ u)
    (hw : ∀ j, u ≤ p.toPresentation.borderWidth j) :
    Charged H.posting (Post.order d e b.d cap) unit (cost + (Post.headerFmt d e b.d).width + overhead S e) := by
  intro w active
  let Q := G.afterReset q
  let W := (Post.headerFmt d e b.d).width + overhead S e
  have hf := Q.active_floor (H.posting.toPresentation.contacts (H.floor hw)) w active
  have hl := H.stored w.swap
  have hi := inherited_charge p q w.swap tag hu
  have hh : W * unit ≤ W * Q.footprint w := Nat.mul_le_mul_left W (hle.trans hf)
  calc
    _ ≤ (W + inherited p q w.swap b.ord) * unit := Nat.mul_le_mul_right _ hl
    _ ≤ W * Q.footprint w + cost * Q.footprint w := by rw [Nat.add_mul]; exact Nat.add_le_add hh hi
    _ = _ := by rw [← Nat.add_mul, Nat.add_comm W, Nat.add_assoc]

end Unification.OmegaNetworks.Assembly.History.Reset.Book.Ready
end

/-! # Sufficient load and label budgets for a host reset -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset

open Packing Coloring
open scoped Classical
variable {T F : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {h u a : ℕ}
  {G : HostNet F L h u} {S : Scheme F} {r : S.format.obj} (p : S.Posting r G)
  {B' W : ℝ} {Hcap D : ℕ}
  (q : ResetResult F a G.N G.src G.dst G.ix G.load u B' W Hcap D)
  {unit cost b : ℕ}

theorem seats_fit (v : Cell a × q.vertex) (hu : 0 < unit) (hle : unit ≤ u)
    (hw : ∀ j, u ≤ p.toPresentation.borderWidth j) (hb : 89 * B' ≤ (b : ℝ) * unit) :
    Fintype.card (Hidden q v) ≤ b ∧ Fintype.card (Live q v) ≤ b ∧ Fintype.card (Visible p q v) ≤ b := by
  have fit (n : ℕ) (hn : (n : ℝ) * u ≤ 89 * B') : n ≤ b := by
    apply Nat.le_of_mul_le_mul_right _ hu
    have hh : (n : ℝ) * unit ≤ (b : ℝ) * unit :=
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hle) (Nat.cast_nonneg _)).trans (hn.trans hb)
    exact_mod_cast hh
  exact ⟨fit _ (hidden_bound q v), fit _ (live_bound p q v hw), fit _ (visible_bound p q v hw)⟩

variable {p q} [Fintype F] {m d h' e cap : ℕ} (t : Book S u e cap)
    (A : Allocation p q (t.scheme m d h')) (nav : B m → B d → B m)

local notation "Host" => Allocation.endHost (q := q)

theorem Book.ready
    (sizes : ∀ j, t.len (t.put (p.toPresentation.borderWidth j)) = p.toPresentation.borderWidth j)
    (hop : ∀ (i : q.Survivors) z,
      nav (A.host (Host i z)) (A.index (Host i z) (Host i (!z))) = A.host (Host i (!z)))
    (hs : q.rule.Simple)
    (hn : ∀ w, G.diagram.arity w = 0 → ∀ z, Transcript.sample (G.diagram.table w) z = 1)
    (tag : Charged p t.ord unit cost) (hu : 0 < unit) (hle : unit ≤ u)
    (hw : ∀ j, u ≤ p.toPresentation.borderWidth j) (hm : (G.afterReset q).mass ≤ L.cap)
    (hb : 89 * B' ≤ (b : ℝ) * unit) (he : b ≤ 2 ^ e)
    (hc : overhead S e + cost * (2 ^ L.discount * b) ≤ cap) : t.Ready A nav where
  sizes := sizes
  hop := hop
  describe v := by
    obtain ⟨hi, hl, _⟩ := seats_fit p q v hu hle hw hb
    exact describe p q v (A.seat v) t.ord hs hn (hi.trans he) (hl.trans he)
  budget v := (Nat.add_le_add_left (inherited_bound p q v tag hu b hm hb) _).trans hc

end Unification.OmegaNetworks.Assembly.History.Reset
end

/-! # Comparing the long addresses once at every host -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset.Tile
open Coloring Neighborhood
variable {F : Type} [Field F] (A : Template F) (n : ℕ)
local notation "m" => A.scheme.m
local notation "d" => A.scheme.d

def maskCost := A.format.width + 2 ^ m * (100 + (m + 2 ^ ((d + 1) * n))) ^ 50

theorem mask_net (hn : 0 < n) : Circuit F A.format (.vec m (coincides d n)) (mask A n) (maskCost A n) := by
  have nav : Circuit F A.format (Neighborhood.Rows m d) A.nav (A.format.width + 2 * (Neighborhood.Rows m d).width) :=
    Circuit.project (A := A.format) (D := Neighborhood.Rows m d) (fun z => .inl (z.1, .inl z.2)) (fun _ _ => rfl)
  let t := m + 2 ^ ((d + 1) * n)
  obtain ⟨s, net, hs⟩ := (cheap_walks F m d n hn).comp (cheap_equal F (Nat.le_add_right ..) (Nat.le_add_left ..))
  refine (nav.comp net).mono ?_
  have hq := Nat.two_pow_pos ((d + 1) * n)
  have hc : 2 * (2 ^ m * (100 + t) ^ 26) ≤ 2 ^ m * (100 + t) ^ 50 := calc
    _ = 2 ^ m * (2 * (100 + t) ^ 26) := mul_left_comm ..
    _ ≤ 2 ^ m * (100 + t) ^ 27 := by rw [pow_succ' (100 + t) 26]; gcongr; omega
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))
  change (Neighborhood.Rows m d).width + _ + s ≤ 2 ^ m * (100 + t) ^ 26 at hs
  change _ ≤ A.format.width + 2 ^ m * (100 + t) ^ 50
  omega

end Unification.OmegaNetworks.Assembly.History.Reset.Tile
end

/-! # Sending a short window to every child and group -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset.Tile
open Coloring
variable {F : Type} (A D : Template F) (k n t : ℕ)
    (ha : D.scheme.h ≤ A.scheme.h) (hm : D.scheme.m = A.scheme.m + t)

local notation "a" => D.scheme.h
local notation "m" => A.scheme.m
local notation "d" => A.scheme.d
local notation "W" => Window.Walks n A.scheme.d (row A D.scheme.h k)
local notation "src" => pair A k

abbrev gathered := (src).pair ((Format.vec m (coincides d n)).pair (Fmt.groups m d a W))
abbrev queries := Format.vec D.scheme.m (.vec a (sample A a k n t))
def volume := 2 ^ a * (W).width

def collect (r : (src).obj) : (gathered A D k n).obj :=
  (r, mask A n r.1, Window.reads n (packet A a k ha r))

def distribute (r : (gathered A D k n).obj) : (queries A D k n t).obj :=
  fun v i =>
    let p := Match.rowIndex m t (Fin.cast (congrArg (2^·) hm) v)
    ((A.live r.1.1 p.1, p.2), (r.1.2.1, i), r.2.1 p.1, (r.2.2 p.1).2 i)

def lookupKey (r : (src).obj) : (queries A D k n t).obj :=
  fun v i => look A a k ha n t r (Fin.cast (congrArg (2^·) hm) v) i

def windowCost (N : ℕ) :=
  100 * ((src).width + packetCost A a k + maskCost A n + (gathered A D k n).width) +
    136 * (queries A D k n t).width + (n + 1) * Window.readCost m d (volume A D k n) N

variable [Field F]

private theorem distribute_net :
    Circuit F (gathered A D k n) (queries A D k n t) (distribute A D k n t hm)
      ((gathered A D k n).width + 34 * (queries A D k n t).width) := by
  apply Window.Tile.project_const
  rintro ⟨v, i, j⟩
  let p := Match.rowIndex m t (Fin.cast (congrArg (2^·) hm) v)
  rcases j with (j|j)|(j|j)|j|j
  · exact .inl ⟨.inl (.inl (.inr (p.1, .inl (.inl j)))), fun _ => rfl⟩
  · exact .inr ⟨(Format.addr t).code p.2 j, fun _ => rfl⟩
  · exact .inl ⟨.inl (.inr (.inl j)), fun _ => rfl⟩
  · exact .inr ⟨(Format.addr a).code i j, fun _ => rfl⟩
  · exact .inl ⟨.inr (.inl (p.1, j)), fun _ => rfl⟩
  · exact .inl ⟨.inr (.inr (p.1, .inr (i, j))), fun _ => rfl⟩

theorem window_net {I : Type*} {u N : ℕ} {L : Set (Table F)} (hu : 3 ≤ u)
    (hn : 0 < n) (access : Access F u L (m + d) (volume A D k n) N)
    (x : I → (src).obj)
    (hr : ∀ i, Fmt.Reciprocal (.vec A.scheme.h (.addr A.scheme.ℓ)) (x i).1.1) :
    Computes F u L src (queries A D k n t) x (lookupKey A D k n t ha hm ∘ x)
      (fun _ => 1) (windowCost A D k n t N) := by
  have send := Computes.of_map (L := L) (x := x) (Map.circuit hu (packet_net A a k ha)) (fun _ => rfl)
  have read := Window.reads_net (r := n) hu access (fun i => packet A a k ha (x i)) hr le_rfl
  have first : Circuit F src A.format Prod.fst ((src).width + 2 * A.format.width) :=
    Circuit.project Sum.inl (fun _ _ => rfl)
  have eqs := Computes.of_map (L := L) (x := x) (Map.circuit hu (first.comp (mask_net A n hn))) (fun _ => rfl)
  have copy := Computes.of_map (L := L) (x := x) (Map.circuit hu (Circuit.id F src)) (fun _ => rfl)
  have all := Computes.pair hu copy (Computes.pair hu eqs (send.comp read))
  have output := Computes.of_map (x := collect A D k n ha ∘ x) (L := L)
    (Map.circuit hu (distribute_net A D k n t hm)) (fun _ => rfl)
  have net := all.comp output
  simp only [one_mul] at net
  refine net.mono ?_
  have hv : A.format.width ≤ (src).width := by rw [Format.width_pair A.format]; omega
  unfold windowCost
  omega

end Unification.OmegaNetworks.Assembly.History.Reset.Tile
end

/-!
# Selecting a relative header from a short observation

Only one group is needed for each child. The frozen flag is
available separately at the parent. Global addresses never
enter the dictionary gate.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset.Tile
open Coloring
open scoped Classical

variable {F : Type} (A D : Template F) (k n t : ℕ)
    (ha : D.scheme.h ≤ A.scheme.h) (hm : D.scheme.m = A.scheme.m + t)
local notation "m" => A.scheme.m
local notation "d" => A.scheme.d
local notation "l" => D.scheme.d
local notation "src" => pair A k
local notation "Q" => queries A D k n t

abbrev vertexFormat := Format.pair .bit (sample A D.scheme.h k n t)

def vertexKey (x : (src).obj) (v : B (m + t)) : (vertexFormat A D k n t).obj :=
  (A.frozen x.1 (Match.rowIndex m t v).1, look A D.scheme.h k ha n t x v 0)

abbrev headers := Format.vec (m + t) (Child.Suffix d t l)

def HeaderLocal {I : Type*} (x : I → (src).obj) (z : I → (headers A D t).obj) : Prop :=
  ∀ q q' v v', vertexKey A D k n t ha (x q) v = vertexKey A D k n t ha (x q') v' → z q v = z q' v'

abbrev request := Format.pair (Neighborhood.Rows m d) (.vec (m + t) (vertexFormat A D k n t))

private def take (r : (Format.pair src Q).obj) : (request A D k n t).obj :=
  (A.nav r.1.1, fun v =>
    (A.frozen r.1.1 (Match.rowIndex m t v).1, r.2 (Fin.cast (congrArg (2^·) hm.symm) v) 0))

def headerWidth := (vertexFormat A D k n t).width + (Child.Suffix d t l).width

def headerCost (N : ℕ) := 100 * ((src).width + (Q).width + (request A D k n t).width) +
  windowCost A D k n t N + 2 ^ (m + t) * (1 + headerWidth A D k n t)

variable [Field F]

private theorem take_net :
    Circuit F (.pair src Q) (request A D k n t) (take A D k n t hm)
      ((Format.pair src Q).width + 2 * (request A D k n t).width) := by
  let idx : (request A D k n t).pins → (Format.pair src Q).pins
    | .inl (v, j) => .inl (.inl (.inl (v, .inl j)))
    | .inr (v, .inl j) => .inl (.inl (.inr ((Match.rowIndex m t v).1, .inl (.inr j))))
    | .inr (v, .inr j) => .inr (Fin.cast (congrArg (2^·) hm.symm) v, 0, j)
  exact Circuit.project idx (by rintro x (⟨v, j⟩|⟨v, j|j⟩) <;> rfl)

include hm in
theorem header_net {I : Type*} (x : I → (pair A k).obj) (z : I → (headers A D t).obj)
    (h : HeaderLocal A D k n t ha x z)
    (hr : ∀ i, Fmt.Reciprocal (.vec A.scheme.h (.addr A.scheme.ℓ)) (x i).1.1) (hn : 0 < n) :
    ∃ gate : Table F, Processor.arity gate = headerWidth A D k n t ∧
      ∀ {u N : ℕ} {L : Set (Table F)}, 3 ≤ u → headerWidth A D k n t ≤ u → gate ∈ L →
      Access F u L (m + d) (volume A D k n) N →
      Computes F u L src (Child.Input m d t l) x (fun i => (A.nav (x i).1, z i))
        (fun _ => 1) (headerCost A D k n t N) := by
  let U := vertexFormat A D k n t
  let V := Child.Suffix d t l
  let gateKey (p : I × B (m + t)) := vertexKey A D k n t ha (x p.1) p.2
  let val (p : I × B (m + t)) := z p.1 p.2
  have hf : Function.FactorsThrough val gateKey := fun _ _ => h _ _ _ _
  let default' : U.obj → V.obj := fun _ => V.code.symm (fun _ => false)
  let f := Function.extend gateKey val default'
  refine ⟨lookup F U V (fun x y => @ite F (f x = y) (Classical.propDecidable _) 1 0), ?_, ?_⟩
  · simp only [Processor.arity, lookup, wd_word, headerWidth, U, V]
  intro u N L hu hw hg access
  have one : Map F u L U V f (1 + headerWidth A D k n t) := by
    rw [headerWidth, ← add_assoc]
    exact Kernel.lookup hw hg
  have first := window_net A D k n t ha hm hu hn access x hr
  have cp := Computes.of_map (x := x) (L := L) (Map.circuit hu (Circuit.id F src)) (fun _ => rfl)
  let y (i : I) : (request A D k n t).obj := (A.nav (x i).1, vertexKey A D k n t ha (x i))
  have prep := (Computes.pair hu cp first).comp (Computes.of_map (y := y)
    (Map.circuit hu (take_net A D k n t hm)) (fun _ => rfl))
  have gate := (Map.circuit hu (Circuit.id F (Neighborhood.Rows m d))).par
    (Map.vec _ (fun _ : B (m + t) => one))
  have fields (i : I) : Prod.map id (fun x v => f (x v)) (y i) = (A.nav (x i).1, z i) :=
    Prod.ext rfl (funext fun v => hf.extend_apply default' (i, v))
  have end' := Computes.of_map (x := y) gate fields
  have net := prep.comp end'
  simp only [one_mul] at net
  refine net.mono ?_
  have hv : (Neighborhood.Rows m d).width ≤ (request A D k n t).width := by
    rw [Format.width_pair]; exact Nat.le_add_right ..
  rw [Format.width_pair src Q, headerCost]
  omega

end Unification.OmegaNetworks.Assembly.History.Reset.Tile
end

/-! # One dictionary gate shared by all reset decisions -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset.Tile
open Coloring
open scoped Classical
variable {F : Type} (A D : Template F) (k n t : ℕ)
    (ha : D.scheme.h ≤ A.scheme.h) (hm : D.scheme.m = A.scheme.m + t)
local notation "a" => D.scheme.h
local notation "m" => D.scheme.m
local notation "U" => sample A D.scheme.h k n t
local notation "V" => output A D
local notation "src" => pair A k
variable {I : Type*} (x : I → (pair A k).obj) (y : I → (whole A D).obj)

def Local : Prop :=
  ∀ q q' v v' i i',
    lookupKey A D k n t ha hm (x q) v i = lookupKey A D k n t ha hm (x q') v' i' →
    part A D (y q) v i = part A D (y q') v' i'

def printWidth := (U).width + (V).width
def printCost (N H : ℕ) := 20 * (src).width + H + windowCost A D k n t N +
  2 ^ m * (2 ^ a * (1 + printWidth A D k n t)) + 4 * assembleCost A D

private theorem depends (h : Local A D k n t ha hm x y) :
    ∃ f : (U).obj → (V).obj, ∀ q v i, f (lookupKey A D k n t ha hm (x q) v i) = part A D (y q) v i := by
  have hx (z : (U).obj) : ∃ o : (V).obj,
      ∀ q v i, lookupKey A D k n t ha hm (x q) v i = z → o = part A D (y q) v i := by
    by_cases hs : ∃ q v i, lookupKey A D k n t ha hm (x q) v i = z
    · obtain ⟨q, v, i, hq⟩ := hs
      exact ⟨part A D (y q) v i, fun q' v' i' ht => h _ _ _ _ _ _ (hq.trans ht.symm)⟩
    · exact ⟨(V).code.symm (fun _ => false), fun q v i he => (hs ⟨q, v, i, he⟩).elim⟩
  choose f hf using hx
  exact ⟨f, fun q v i => hf _ _ _ _ rfl⟩

theorem print_net [Field F] (h : Local A D k n t ha hm x y)
    (hr : ∀ i, Fmt.Reciprocal (.vec A.scheme.h (.addr A.scheme.ℓ)) (x i).1.1) (hn : 0 < n) :
    ∃ gate : Table F, Processor.arity gate = printWidth A D k n t ∧
      ∀ {u N H : ℕ} {L : Set (Table F)}, 3 ≤ u → printWidth A D k n t ≤ u → gate ∈ L →
      Access F u L (A.scheme.m + A.scheme.d) (volume A D k n) N →
      Computes F u L src (graph D) x (fun i => header D (y i).1) (fun _ => 1) H →
      Computes F u L src (whole A D) x y (fun _ => 1) (printCost A D k n t N H) := by
  obtain ⟨f, hf⟩ := depends A D k n t ha hm x y h
  refine ⟨lookup F U V (fun x y => @ite F (f x = y) (Classical.propDecidable _) 1 0), ?_, ?_⟩
  · simp only [Processor.arity, lookup, wd_word, printWidth]
  intro u N H L hu hw hg access heads
  have one : Map F u L U V f (1 + printWidth A D k n t) :=
    by rw [printWidth, ← add_assoc]; exact Kernel.lookup hw hg
  have rows := Map.vec _ (fun _ : B m => Map.vec _ (fun _ : B a => one))
  have fields : Computes F u L (queries A D k n t) (body A D) (lookupKey A D k n t ha hm ∘ x)
      (fun i => part A D (y i)) (fun _ => 1) (2 ^ m * (2 ^ a * (1 + printWidth A D k n t))) := by
    refine Computes.of_map rows ?_
    intro q; funext v i; exact hf q v i
  have area := window_net A D k n t ha hm hu hn access x hr
  have all := Computes.pair hu heads (area.comp fields)
  have net := all.comp (Computes.of_map (y := y) (Map.circuit hu (assemble_net A D))
    (fun i => assemble_part A D (y i)))
  simp only [one_mul] at net
  exact net.mono (by unfold printCost; omega)

end Unification.OmegaNetworks.Assembly.History.Reset.Tile
end

/-! # Issuing attachment requests from the reset windows -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset.Tile

open Coloring
open scoped Classical
variable {F : Type} (A D : Template F) (T : Attachment A) (k n t slots : ℕ)
    (ha : D.scheme.h ≤ A.scheme.h) (hm : D.scheme.m = A.scheme.m + t)
local notation "U" => sample A D.scheme.h k n t
local notation "V" => Format.pair Format.bit (T.orders D slots 0)
local notation "src" => pair A k
variable {I : Type*} (x : I → (pair A k).obj) (qs : I → Attachment.Query T D slots 0)

def QueryLocal : Prop :=
  ∀ q q' v v' i i',
    lookupKey A D k n t ha hm (x q) v i = lookupKey A D k n t ha hm (x q') v' i' →
    ((qs q).ticketAt v i).2 = ((qs q').ticketAt v' i').2

def queryWidth := (U).width + (V).width
def queryCost (N H : ℕ) :=
  4 * T.format.width + 20 * (src).width + H + windowCost A D k n t N +
    2 ^ D.scheme.m * (2 ^ D.scheme.h * (1 + queryWidth A D T k n t slots))

private theorem ticket (h : QueryLocal A D T k n t slots ha hm x qs) :
    ∃ f : (U).obj → (V).obj,
      ∀ q v i, f (lookupKey A D k n t ha hm (x q) v i) = ((qs q).ticketAt v i).2 := by
  have hx (z : (U).obj) : ∃ o : (V).obj,
      ∀ q v i, lookupKey A D k n t ha hm (x q) v i = z → o = ((qs q).ticketAt v i).2 := by
    by_cases hs : ∃ q v i, lookupKey A D k n t ha hm (x q) v i = z
    · obtain ⟨q, v, i, hq⟩ := hs
      exact ⟨_, fun q' v' i' ht => h q q' v v' i i' (hq.trans ht.symm)⟩
    · exact ⟨(V).code.symm (fun _ => false), fun q v i he => (hs ⟨q, v, i, he⟩).elim⟩
  choose f hf using hx
  exact ⟨f, fun q v i => hf _ _ _ _ rfl⟩

/-- The separate dictionary gate emits all local controls. Its input
window and the fresh core use the same reset data. -/
theorem query_net [Field F] (h : QueryLocal A D T k n t slots ha hm x qs)
    (hr : ∀ i, Fmt.Reciprocal (.vec A.scheme.h (.addr A.scheme.ℓ)) (x i).1.1) (hn : 0 < n) :
    ∃ gate : Table F, Processor.arity gate = queryWidth A D T k n t slots ∧
      ∀ {u N H : ℕ} {L : Set (Table F)}, 3 ≤ u → queryWidth A D T k n t slots ≤ u → gate ∈ L →
      Access F u L (A.scheme.m + A.scheme.d) (volume A D k n) N →
      Computes F u L src D.format x (fun i => (qs i).fresh) (fun _ => 1) H →
      Computes F u L (T.format.pair src) (T.Requests D slots 0)
        (fun i => ((qs i).old, x i)) (fun i => (qs i).requests) (fun _ => 1)
        (queryCost A D T k n t slots N H) := by
  obtain ⟨f, hf⟩ := ticket A D T k n t slots ha hm x qs h
  refine ⟨lookup F U V (fun x y => @ite F (f x = y) (Classical.propDecidable _) 1 0), ?_, ?_⟩
  · simp only [Processor.arity, lookup, wd_word, queryWidth]
  intro u N H L hu hw hg access fresh
  have one : Map F u L U V f (1 + queryWidth A D T k n t slots) :=
    by rw [queryWidth, ← add_assoc]; exact Kernel.lookup hw hg
  have rows := Map.vec _ (fun _ : B D.scheme.m => Map.vec _ (fun _ : B D.scheme.h => one))
  have data : Computes F u L (queries A D k n t) (.vec D.scheme.m (.vec D.scheme.h V))
      (lookupKey A D k n t ha hm ∘ x) (fun i v j => ((qs i).ticketAt v j).2) (fun _ => 1)
      (2 ^ D.scheme.m * (2 ^ D.scheme.h * (1 + queryWidth A D T k n t slots))) := by
    refine Computes.of_map rows ?_
    intro i; funext v j; exact hf i v j
  have area := window_net A D k n t ha hm hu hn access x hr
  have keep := Computes.of_map (x := fun i => (qs i).old) (L := L) (Map.circuit hu (Circuit.id F T.format))
    (fun _ => rfl)
  have all := keep.par (Computes.pair hu fresh (area.comp data))
  simp only [one_mul] at all
  exact all.mono (by unfold queryCost; omega)

end Unification.OmegaNetworks.Assembly.History.Reset.Tile
end

/-! # One short lookup table computes all reset records -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset.Board
open Packing Coloring Setup
open scoped Classical
variable {F : Type} [Field F] [Fintype F] {A : Template F} {u a Δ D Y w k n : ℕ} {W cost : ℝ}
  [NeZero Y] [NeZero w] {U V : Setup A.scheme A.scheme.h u a Δ D Y w W}
  {b : Board A U k} {c : Board A V k}
  {R : Rotor F Y w} {fit : U.Fits R cost} {fit' : V.Fits R cost}
  {e cap t d : ℕ} {B' : Book A.scheme u e cap}
  {L : U.Layout R fit B' (A.scheme.m + t) d} {L' : V.Layout R fit' B' (A.scheme.m + t) d}
  {g g' : (Child.Graph (A.scheme.m + t) d).obj}
  {locate : Coord R A.scheme.h a Δ ↪ B t}
  (M : Template.Meter)
local notation "E" => A.resetTarget B' M (A.scheme.m + t) d a

theorem part_eq (hn : A.scheme.h - a + 8 ≤ n) (hD : 0 < D)
    (delayed : A.full = false → A.scheme.h - a ≤ 32 * Nat.clog 2 (2 * D))
    (hp : Placed A L locate) (hq : Placed A L' locate) (ha : Ranked L) (hb : Ranked L')
    (hi : ∀ v z σ, Sample b c v z σ n → IndexAgrees L L' (path v z) σ v z)
    (hu : ∀ t, U.G.diagram.arity t = 0 → ∀ x, Transcript.sample (U.G.diagram.table t) x = 1)
    (hv : ∀ t, V.G.diagram.arity t = 0 → ∀ x, Transcript.sample (V.G.diagram.table t) x = 1)
    (hs : B'.Ready L g.1) (ht : B'.Ready L' g'.1)
    {i j : B (A.scheme.m + t)} {x y : B a}
    (he : Tile.look A a k U.groups n t b.tape i x = Tile.look A a k V.groups n t c.tape j y) :
    Tile.part A E (emitted M L g (parent A t)) i x =
      Tile.part A E (emitted M L' g' (parent A t)) j y := by
  rcases matched hp hq he with ⟨hl, hr⟩|⟨σ, v, z, loc, rfl, rfl, rfl, rfl, h⟩
  · exact (emitted_vacant M L g (parent A t) hl x).trans (emitted_vacant M L' g' (parent A t) hr y).symm
  · exact h.cell hn hD delayed ha hb (hi v z σ h) hu hv loc M hs ht hp.block hq.block (parent A t)

end Unification.OmegaNetworks.Assembly.History.Reset.Board
end

/-! # Locality of the graph header from a single group's sample -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset.Board
open Packing Coloring Setup
open scoped Classical
variable {F : Type} [Field F] [Fintype F] {A : Template F} {u a Δ D Y w k n : ℕ} {W cost : ℝ}
  [NeZero Y] [NeZero w] {U V : Setup A.scheme A.scheme.h u a Δ D Y w W}
  {b : Board A U k} {c : Board A V k}
  {R : Rotor F Y w} {fit : U.Fits R cost} {fit' : V.Fits R cost}
  {e cap t d : ℕ} {B' : Book A.scheme u e cap}
  {L : U.Layout R fit B' (A.scheme.m + t) d} {L' : V.Layout R fit' B' (A.scheme.m + t) d}
  {locate : Coord R A.scheme.h a Δ ↪ B t}
  (M : Template.Meter)
local notation "E" => A.resetTarget B' M (A.scheme.m + t) d a

theorem vertex_eq (hp : Placed A L locate) (hq : Placed A L' locate)
    (f g : B (A.scheme.m + t) → (Child.Suffix A.scheme.d t d).obj)
    (idle : ∀ i j, i ∉ Set.range L.host → j ∉ Set.range L'.host →
      (Match.rowIndex _ t i).2 = (Match.rowIndex _ t j).2 → f i = g j)
    (active : ∀ v z σ loc, Preview b.read c.read (path v z) n → (U.G.frozen v ↔ V.G.frozen z) →
      f (L.host (U.station R fit σ v loc).2) = g (L'.host (V.station R fit' σ z loc).2))
    {i j : B (A.scheme.m + t)}
    (he : Tile.vertexKey A E k n t U.groups b.tape i = Tile.vertexKey A E k n t V.groups c.tape j) :
    f i = g j := by
  obtain ⟨hf, hl⟩ := Prod.mk.inj he
  change Tile.look A a k U.groups n t b.tape i 0 = Tile.look A a k V.groups n t c.tape j 0 at hl
  rcases matched hp hq hl with ⟨hs, ht⟩ | ⟨σ, v, z, loc, _, _, rfl, rfl, h⟩
  · exact idle _ _ hs ht (congrArg (fun x => x.1.2) hl)
  apply active v z σ loc h.look.preview
  rw [← b.frozen, ← c.frozen]
  simp only [hp.host, hq.host, Equiv.apply_symm_apply] at hf
  rw [hf]

end Unification.OmegaNetworks.Assembly.History.Reset.Board
end

/-! # Choosing a layout and common header for each input branch -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset.Setup
open Packing Coloring
open scoped Classical
variable {F : Type} [Field F] [Fintype F] {A : Template F} {u a Δ D Y w k : ℕ} {W cost : ℝ}
  [NeZero Y] [NeZero w] {I : Type*} (U : I → Setup A.scheme A.scheme.h u a Δ D Y w W)
  (R : Rotor F Y w) (fit : ∀ i, (U i).Fits R cost) (boards : ∀ i, Board A (U i) k)
  {e cap : ℕ} (b : Book A.scheme u e cap) (M : Template.Meter) (ha : a ≤ A.scheme.h)
local notation "E" => (A.reset R Δ D a b M)
local notation "t" => (Child.extra R Δ (A.scheme.h - a))
local notation "mx" => (A.scheme.m + t)
local notation "dx" => (Child.width D Y A.full)
local notation "n" => (A.scheme.h - a + 8)

structure Selection where
  layout : ∀ i, (U i).Layout R (fit i) b mx dx
  graph : I → (Child.Graph mx dx).obj
  address : Coord R A.scheme.h a Δ ↪ B t
  placed : ∀ i, Placed A (layout i) address
  ranked : ∀ i, Ranked (layout i)
  agree : ∀ i j v z σ, Board.Sample (boards i) (boards j) v z σ n →
    IndexAgrees (layout i) (layout j) (Board.path v z) σ v z
  describes : ∀ i, Child.Describes (m := mx) (d := dx) A.full
    ((U i).graph R (fit i)) (layout i).host (layout i).index (graph i)
  headers : I → (Tile.headers A E t).obj
  control : Tile.HeaderLocal A E k n t ha (fun i => (boards i).tape) headers
  build : ∀ i, Child.build A.scheme.m A.scheme.d t dx (A.nav (boards i).tape.1, headers i) = graph i

namespace Selection
variable {U R fit boards b M ha} (s : Selection U R fit boards b M ha)

abbrev output (i : I) : (Tile.whole A E).obj :=
  emitted M (s.layout i) (s.graph i) (parent A t)

theorem fields (hD : 0 < D) (delayed : A.full = false → A.scheme.h - a ≤ 32 * Nat.clog 2 (2 * D))
    (neutral : ∀ i v, (U i).G.diagram.arity v = 0 → ∀ x, Transcript.sample ((U i).G.diagram.table v) x = 1)
    (ready : ∀ i, b.Ready (s.layout i) (s.graph i).1) :
    Tile.Local A E k n t ha rfl (fun i => (boards i).tape) s.output := by
  intro i j _ _ _ _ eq
  exact Board.part_eq M le_rfl hD delayed (s.placed i) (s.placed j) (s.ranked i) (s.ranked j)
    (s.agree i j) (neutral i) (neutral j) (ready i) (ready j) eq

end Selection
end Unification.OmegaNetworks.Assembly.History.Reset.Setup
end

/-! # A single controlled layout across all branches of a reset -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset.Setup
open Packing Coloring
open scoped Classical
variable {F : Type} [Field F] [Fintype F] {A : Template F} {u a Δ D Y w k : ℕ} {W cost : ℝ}
  [NeZero Y] [NeZero w] {I : Type*} (U : I → Setup A.scheme A.scheme.h u a Δ D Y w W)
  (R : Rotor F Y w) (fit : ∀ i, (U i).Fits R cost) (boards : ∀ i, Board A (U i) k)
  {e cap : ℕ} (b : Book A.scheme u e cap) (M : Template.Meter) (ha : a ≤ A.scheme.h)
local notation "E" => (A.reset R Δ D a b M)
local notation "ex" => (Child.extra R Δ (A.scheme.h - a))
local notation "mx" => (A.scheme.m + ex)
local notation "dx" => (Child.width D Y A.full)
local notation "n" => (A.scheme.h - a + 8)

def select (room : ∀ i, (U i).Room R (fit i) (E).scheme) :
    Selection U R fit boards b M ha := by
  let idx i := (U i).index R (fit i) A.full
  let hd i := (U i).desc R (fit i) A.full
  let L i := (U i).arrange R (fit i) b (idx i) (room i)
  have place i := (U i).arrange_placed R (fit i) b (idx i) (room i)
  refine ⟨L, fun i => Child.build _ _ _ _ (A.nav (boards i).tape.1, hd i),
    Child.code R Δ (A.scheme.h - a), place, fun i => (U i).arrange_ranked R (fit i) b (idx i) (room i),
    ?_, fun i => (U i).describes R (fit i) (boards i), hd, ?_, fun _ => rfl⟩
  · intro i j v z σ h v' z' hr loc loc'
    apply h.look.preview.idx_match R (fit i) (fit j) (k := 0) (by omega)
    · rw [station_parts, station_parts]
      exact Board.start v z
    · rw [station_parts, station_parts]
    · rw [station_parts, station_parts]
      exact h.look.widen (by omega) hr
    · rw [station_parts, station_parts]
  · intro i j x y h
    apply Board.vertex_eq M (place i) (place j) (hd i) (hd j) _ _ h
    · intro v z hv hz he
      unfold hd
      rw [desc_vacant _ _ _ _ _ hv, desc_vacant _ _ _ _ _ hz, he]
    · intro v z σ loc p frozen
      change hd i ((U i).host R (fit i) _) = hd j ((U j).host R (fit j) _)
      unfold hd
      refine ((U i).desc_live R (fit i) A.full _).trans (Eq.trans ?_ ((U j).desc_live R (fit j) A.full _).symm)
      apply p.suffix_eq R (fit i) (fit j) (k := 0) (by omega)
      · rw [station_parts, station_parts]
        exact Board.start v z
      · rw [station_parts, station_parts]
      · change (U i).G.frozen (((U i).result R (fit i)).origin _) ↔
          (U j).G.frozen (((U j).result R (fit j)).origin _)
        rw [station_owner, station_owner]
        exact frozen

end Unification.OmegaNetworks.Assembly.History.Reset.Setup
end

/-! # The two local gates that write a reset from summarized inputs -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset.Tile
open Coloring
open scoped Classical

variable {F : Type} [Field F]

private theorem build_net {m d t l j u : ℕ} {L : Set (Table F)} (hm : j = m + t) (hu : 3 ≤ u) :
    Map F u L (Child.Input m d t l) (Child.Graph j l)
      (fun x => cast (congrArg (fun i => (Child.Graph i l).obj) hm.symm) (Child.build m d t l x))
      (4 * Child.buildCost m d t l) := by
  subst j
  exact Map.circuit hu (Child.build_net F m d t l)

variable (A D : Template F) (k n t : ℕ) (ha : D.scheme.h ≤ A.scheme.h) (hm : D.scheme.m = A.scheme.m + t)
local notation "m" => A.scheme.m
local notation "d" => A.scheme.d
local notation "l" => D.scheme.d

theorem writer_net {I : Type*} (x : I → (pair A k).obj) (y : I → (whole A D).obj)
    (z : I → (headers A D t).obj) (fields : Local A D k n t ha hm x y)
    (control : HeaderLocal A D k n t ha x z)
    (build : ∀ i, cast (congrArg (fun v => (Child.Graph v l).obj) hm.symm)
      (Child.build m d t l (A.nav (x i).1, z i)) = header D (y i).1)
    (hr : ∀ i, Fmt.Reciprocal (.vec A.scheme.h (.addr A.scheme.ℓ)) (x i).1.1) (hn : 0 < n) :
    ∃ f g : Table F, Processor.arity f = printWidth A D k n t ∧ Processor.arity g = headerWidth A D k n t ∧
      ∀ {u N : ℕ} {L : Set (Table F)}, 3 ≤ u → printWidth A D k n t ≤ u → headerWidth A D k n t ≤ u →
      f ∈ L → g ∈ L → Access F u L (m + d) (volume A D k n) N →
      Computes F u L (pair A k) (whole A D) x y (fun _ => 1)
        (printCost A D k n t N (headerCost A D k n t N + 4 * Child.buildCost m d t l)) := by
  obtain ⟨f, hf, body⟩ := print_net A D k n t ha hm x y fields hr hn
  obtain ⟨g, hg, head⟩ := header_net A D k n t ha hm x z control hr hn
  refine ⟨f, g, hf, hg, ?_⟩
  intro u N L hu hp hq h₁ h₂ access
  have next := (head hu hq h₂ access).comp (Computes.of_map
    (y := fun i => header D (y i).1) (build_net (L:=L) hm hu) build)
  simp only [one_mul] at next
  exact body hu hp h₁ access next

end Unification.OmegaNetworks.Assembly.History.Reset.Tile
end

/-! # Writing the reset network and its frozen-station controls -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset.Tile
open Coloring
open scoped Classical

variable {F : Type} (A D : Template F) (T : Attachment A) (k n t slots : ℕ)
  (ha : D.scheme.h ≤ A.scheme.h) (hm : D.scheme.m = A.scheme.m + t)

def attachedWidth :=
  max (max (printWidth A D k n t) (headerWidth A D k n t)) (queryWidth A D T k n t slots)

def attachedCost (N : ℕ) :=
  queryCost A D T k n t slots N
    (printCost A D k n t N (headerCost A D k n t N +
      4 * Child.buildCost A.scheme.m A.scheme.d t D.scheme.d) +
      4 * ((whole A D).width + 2 * D.format.width))

/-- The dictionary contains at most three local tables, independent
of the state, host, group and old attachment labels. -/
theorem attached_net [Field F] {I : Type*} (x : I → (pair A k).obj)
    (qs : I → Attachment.Query T D slots 0) (z : I → (headers A D t).obj)
    (hloc : Local A D k n t ha hm x (fun i => ((qs i).fresh, (qs i).M.commands)))
    (hheader : HeaderLocal A D k n t ha x z)
    (hbuild : ∀ i, cast (congrArg (fun v => (Child.Graph v D.scheme.d).obj) hm.symm)
      (Child.build A.scheme.m A.scheme.d t D.scheme.d (A.nav (x i).1, z i)) = header D (qs i).fresh)
    (hquery : QueryLocal A D T k n t slots ha hm x qs)
    (hr : ∀ i, Fmt.Reciprocal (.vec A.scheme.h (.addr A.scheme.ℓ)) (x i).1.1) (hn : 0 < n) :
    ∃ gates : Finset (Table F), gates.card ≤ 3 ∧
      (∀ f ∈ gates, Processor.arity f ≤ attachedWidth A D T k n t slots) ∧
      ∀ {u N : ℕ} {L : Set (Table F)}, 3 ≤ u → attachedWidth A D T k n t slots ≤ u →
      (∀ f ∈ gates, f ∈ L) → Access F u L (A.scheme.m + A.scheme.d) (volume A D k n) N →
      Computes F u L (T.format.pair (pair A k)) (T.Requests D slots 0)
        (fun i => ((qs i).old, x i)) (fun i => (qs i).requests) (fun _ => 1)
        (attachedCost A D T k n t slots N) := by
  let y (i : I) : (whole A D).obj := ((qs i).fresh, (qs i).M.commands)
  obtain ⟨f, g, hf, hg, write⟩ := writer_net A D k n t ha hm x y z hloc hheader hbuild hr hn
  obtain ⟨e, he, run⟩ := query_net A D T k n t slots ha hm x qs hquery hr hn
  refine ⟨{f, g, e}, Finset.card_le_three, ?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro _ (rfl|rfl|rfl) <;> unfold attachedWidth <;> omega
  intro u N L hu hw hl access
  unfold attachedWidth at hw
  have h := write hu (by omega) (by omega) (hl f (by simp)) (hl g (by simp)) access
  have proj : Circuit F (whole A D) D.format Prod.fst ((whole A D).width + 2 * D.format.width) :=
    Circuit.project Sum.inl (fun _ _ => rfl)
  have fresh := h.comp (Computes.of_map (y := fun i => (qs i).fresh) (Map.circuit hu proj)
    (fun _ => rfl))
  simp only [one_mul] at fresh
  exact run hu (by omega) (hl e (by simp)) access fresh

end Unification.OmegaNetworks.Assembly.History.Reset.Tile
end

/-!
# Carrying exterior marks through a reset

Each new host has a fixed parent, so projection suffices to copy
the records required by the reset pointers.
-/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Restore
open Assembly Coloring

variable {F : Type} {x y : Wire} (S : Setup F x y) (T N : Template F)

private abbrev mail := Trail.receipts T.scheme N.scheme 0 S.h S.d S.e

def applyCost := 8 * (S.format T).width + 8 * T.format.width + 8 * (mail S T N).width +
  Trail.carryCost T.scheme N.scheme 0 S.h S.d S.d S.e (S.format T) N.format

variable [Field F] {S T N} {I : Type*} {v u size : ℕ} {L : Set (Table F)}

private theorem copy_net (parent : B N.scheme.m → B T.scheme.m) :
    Circuit F (S.format T) (mail S T N) (fun x j _ => x.2.row (parent j))
      ((S.format T).width + 2 * (mail S T N).width) := by
  let idx : (mail S T N).pins → (S.format T).pins
    | (i, _, .inl (j, p)) => .inr (.inl (Trail.locate (parent i) j, p))
    | (i, _, .inr p) => .inr (.inr (parent i, p))
  apply Circuit.project idx
  rintro x ⟨i, k, ⟨j, p⟩|p⟩ <;> rfl

theorem apply_net (hv : 3 ≤ v) (X : I → Snapshot.Data S T u) (rows : I → N.format.obj)
    (move : I → Trail.Move T.scheme N.scheme 0) (parent : B N.scheme.m → B T.scheme.m)
    (hn : ∀ i, (move i).nav = fun j _ => parent j)
    (commands : Computes F v L T.format (History.Reset.Tile.whole T N)
      (fun i => (X i).rows) (fun i => (rows i, (move i).commands)) (fun _ => 1) size) :
    Computes F v L (S.format T) (S.format N) (fun i => (X i).code)
      (fun i => (rows i, (move i).update S.d (X i).trail)) (fun _ => 1)
      (size + applyCost S T N) := by
  have left : Circuit F (S.format T) T.format Prod.fst ((S.format T).width + 2 * T.format.width) :=
    Circuit.project Sum.inl (fun _ _ => rfl)
  have cmd := (Computes.of_map (L := L) (x := fun i => (X i).code) (y := fun i => (X i).rows)
    (Map.circuit hv left) (fun _ => rfl)).comp commands
  simp only [one_mul] at cmd
  have sent := Computes.of_map (L := L) (x := fun i => (X i).code) (y := fun i => (move i).received (X i).trail)
    (Map.circuit hv (copy_net (S := S) (T := T) (N := N) parent)) (by
      intro i
      unfold Trail.Move.received
      rw [hn]
      rfl)
  refine (Trail.carry hv S.d move (fun i => (X i).trail) cmd sent).mono ?_
  unfold applyCost
  omega

open Phase.Case in
theorem applyCost_bound {b d : ℕ} {N : Phase.Case F b d → Template F} {δ : Phase.Case F b d → ℕ}
    (H : Child N δ) : Cost (fun i => applyCost i.S i.T (N i)) := by
  have hz : Short (fun _ : Phase.Case F b d => 2 ^ 0) := short_const 1
  have hm := H.receipts (k := fun _ => 0) hz
  have ht := H.carry (k := fun _ => 0) hz Child.parent.full
  exact (((Child.parent.full.scale 8).add (Child.parent.format.scale 8)).add (hm.scale 8)).add ht

end Unification.OmegaNetworks.BatchDescent.Restore
end

/-! # Uniform parameter bounds for a reset -/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Restore

open Packing Assembly Assembly.History Phase Phase.Case Coloring
variable {F : Type} [Field F] {Y l : ℕ} (P : Rotor F Y l) (Δ t d : ℕ)
local notation "I" => Case F 1 d

theorem spans_bound : Base (fun i : I => 2 ^ e t i.R) :=
  ((base_const (gain t)).mul load).exp_clog

theorem history_factor : Base (fun i : I => 2 ^ i.S.discount * (gain t * i.R.load)) :=
  discount.mul ((base_const (gain t)).mul load)

theorem meter_bound : Base (fun i : I => (meter i.S t i.R).count) := by
  refine (base_const 3).mul (((history_factor t d).add Phase.Case.units).mono fun i => ?_)
  apply (Nat.clog_le_iff_le_pow (by decide)).mpr
  rw [pow_add]
  let n := 2 ^ i.S.discount * (gain t * i.R.load)
  calc
    n * i.S.U + 1 ≤ (n + 1) * (1 + i.S.U) := by simp only [add_mul, mul_add, mul_one, one_mul]; omega
    _ ≤ _ := Nat.mul_le_mul Nat.lt_two_pow_self (Nat.le_pow_clog (by decide) _)

theorem child_degree (i : I) : Reset.Child.width (degreeBound i.S i.T Δ) Y i.T.full = 2 := by
  simp only [Reset.Child.width, i.h.core, Bool.false_eq_true, ↓reduceIte]

theorem child_factor : Base (fun i : I => 2 ^ Reset.Child.extra P Δ i.n) :=
  tiles.exp_add (base_const (2 ^ Nat.clog 2 (resetPositions P Δ)))

variable [Fintype F]

theorem added_bound (Y : ℕ) : Rate (fun i : I => added i.S i.T Δ t i.R Y) := by
  apply reset_added _ (spans_bound t d).rate
  · simpa only [Reset.Book.lenBits, Finset.card_singleton] using
      (rate_const (Nat.clog 2 (1 + 3)) : Rate (fun _ : I => _))
  · exact (rate_const 2).mono fun i => (child_degree Δ d i).le

theorem bits_bound : ∃ k : ℕ, ∀ i : I,
    (next P i.S i.T i.u Δ t i.R i.a).scheme.ℓ ≤ (1 + i.R.tag) * i.rate ^ k := by
  obtain ⟨k, h⟩ := ((added_bound (F := F) Δ t d Y).add (history_factor t d).rate).bound
  refine ⟨k, fun i => ?_⟩
  let n := added i.S i.T Δ t i.R Y
  let f := 2 ^ i.S.discount * (gain t * i.R.load)
  calc
    _ = n + i.R.tag * f := by
      change (Post.record _ _ _ (.addr _)).width = _
      simp only [n, f, added, book, Reset.Book.make, cap, Post.record, Post.headerFmt, Format.width_pair,
        Format.width_addr, add_assoc]
    _ ≤ (1 + i.R.tag) * (n + f) := by simp only [add_mul, mul_add, one_mul]; omega
    _ ≤ _ := Nat.mul_le_mul_left _ (h i)

theorem child_bound : Case.Child (fun i : I => next P i.S i.T i.u Δ t i.R i.a)
    (fun i => Reset.Child.extra P Δ i.n) := by
  obtain ⟨k, h⟩ := bits_bound P Δ t d
  have hb := (((short_const 1).add tags).mul ((Poly.of_le short_two rate_short).pow k)).mono h
  refine ⟨fun _ => Nat.sub_le .., fun _ => le_rfl, (child_factor P Δ d).rate.short, fun _ => rfl,
    (spans_bound t d).rate.short, ?_, hb, (meter_bound t d).rate.short⟩
  exact (short_const (2 ^ 2)).mono fun i => (congrArg (2^·) (child_degree Δ d i)).le

end Unification.OmegaNetworks.BatchDescent.Restore
end

/-! # Width of a local reset decision -/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Restore
open Packing Assembly Assembly.History.Reset Phase Phase.Case Coloring

variable {F : Type} [Field F] {Y l : ℕ} (P : Rotor F Y l) (Δ t d : ℕ)
local notation "I" => Case F 1 d

abbrev keyBits (i : I) := Nat.clog 2 (i.height + 1)
abbrev depth (i : I) := i.n + 8
abbrev expansion (i : I) := History.Reset.Child.extra P Δ i.n

theorem walks_bound : Short (fun i : I => 2 ^ ((i.T.scheme.d + 1) * depth d i)) := by
  have h : Short (fun i : I => 2 ^ (i.n + 8)) := tiles.rate.short.exp_add (short_const (2 ^ 8))
  refine (h.pow (d + 1)).mono fun i => ?_
  rw [← pow_mul, mul_comm (i.n + 8)]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (Nat.add_le_add_right i.h.degree 1))

theorem mask_bound : Short (fun i : I => (Tile.coincides i.T.scheme.d (depth d i)).width) := by
  refine ((walks_bound (F := F) d).mul (walks_bound d)).mono fun i => ?_
  rw [Format.width_vec, Format.width_vec, Format.width_bit, mul_one]

theorem stats_bound : Short (fun i : I => (i.T.Statistics (keyBits d i)).width) := by
  have hc : Short (fun i : I => i.T.CountBits) :=
    (spans.short.of_exp.add (short_const 1)).add height_short
  refine (((height_short.add (short_const 1)).clog).add (Case.slots.rate.short.mul hc)).mono fun i => ?_
  rw [Format.width_pair, Format.width_vec, Format.width_addr, Format.width_addr]

theorem row_bound : Short (fun i : I => (Tile.row i.T i.a (keyBits d i)).width) := by
  have hf : Short (fun i : I => (Group.Flags i.T.scheme.d).width) := by
    refine (Case.slots.rate.short.mul (short_const 2)).mono fun i => ?_
    rw [Format.width_vec, Format.width_pair, Format.width_bit]
  refine ((stats_bound d).add (hf.add (tiles.rate.short.mul data_short))).mono fun i => ?_
  rw [Format.width_pair, Format.width_pair (Group.Flags _), Format.width_vec (i.T.scheme.h - i.a)]

theorem history_bound :
    Short (fun i : I => (Window.Walks (depth d i) i.T.scheme.d (Tile.row i.T i.a (keyBits d i))).width) := by
  refine ((walks_bound d).mul (row_bound d)).mono fun i => ?_
  rw [Format.width_vec]

theorem sample_bound : Short (fun i : I =>
    (Tile.sample i.T i.a (keyBits d i) (depth d i) (expansion P Δ d i)).width) := by
  have extra := (child_factor P Δ d).rate.short.of_exp
  have start := (short_const 1).add extra
  have end' := (mask_bound (F := F) d).add (history_bound d)
  refine (start.add ((height_short.add Case.groups.rate.short).add end')).mono fun i => ?_
  simp only [Tile.sample, Format.width_pair, Format.width_addr]
  rfl

variable [Fintype F]

abbrev child (i : I) := next P i.S i.T i.u Δ t i.R i.a

theorem answer_bound : Short (fun i : I => (Tile.output i.T (child P Δ t d i)).width) := by
  have h := child_bound P Δ t d
  have s : Short (fun i : I => (Trail.pointer i.T.scheme 0).width) := by
    refine ((short_const 1).add (height_short.add spans.short.of_exp)).mono fun i => ?_
    simp only [Trail.pointer, Format.width_pair, Format.width_addr, i.h.single]
    rw [Format.width_bit, Format.width_addr 0, zero_add, zero_add]
  refine ((h.bits.add h.count).add (h.spans.mul s)).mono fun i => ?_
  rw [Format.width_pair, Format.width_pair, Format.width_addr, Format.width_addr,
    Format.width_vec, Format.width_vec, show (child P Δ t d i).scheme.k = 0 from rfl, pow_zero, one_mul]

theorem printWidth_bound : Short (fun i : I =>
    Tile.printWidth i.T (child P Δ t d i) (keyBits d i) (depth d i) (expansion P Δ d i)) :=
  (sample_bound P Δ d).add (answer_bound P Δ t d)

end Unification.OmegaNetworks.BatchDescent.Restore
end

/-! # Budgeting the selection of a mixer from position profiles -/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Restore
open Assembly Phase Phase.Case Coloring

variable {F : Type} [Field F] (Δ d : ℕ)
local notation "I" => Case F 1 d
local notation "K" => keyBits d

theorem indices_bound : Short (fun i : I => indices i.S i.r i.R Δ) := by
  have h : Base (fun i : I => i.base) := Poly.of_le base_two (fun _ => le_rfl)
  exact h.rate.short.add (short_const (4 * (Template.Encodes.margin Δ) ^ 2))

theorem keys_bound : Short (fun i : I => 2 ^ (K i)) :=
  (height_short.add (short_const 1)).exp_clog

theorem cols_bound : Short (fun i : I => 2 ^ i.T.widthCols) :=
  Case.slots.rate.short.exp_add (short_const (2 ^ 1))

theorem profile_arity : Short (fun i : I =>
    Mixing.arity i.T.widthCols i.height (K i) i.T.profileBits (indices i.S i.r i.R Δ)) :=
  mixer_arity (cols_bound d) (keys_bound d) (indices_bound Δ d) (Case.bits.add counters)

theorem profile_cost : Cost (fun i : I =>
    Mixing.extractionCost i.m i.T.widthCols i.height (K i) i.T.profileBits (indices i.S i.r i.R Δ)
      + Mixing.cost (i.m + i.T.widthCols) i.height (K i) (indices i.S i.r i.R Δ)) :=
  (mixer_extract (cols_bound d) (keys_bound d) (indices_bound Δ d) (Case.bits.add counters)).add
    (mixer_cost (cols_bound d) (keys_bound d) (indices_bound Δ d))

end Unification.OmegaNetworks.BatchDescent.Restore
end

/-! # Bounds for gathering a reset window -/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Restore
open Packing Assembly Assembly.History.Reset Phase Phase.Case Coloring

variable {F : Type} [Field F] {Y l : ℕ} (P : Rotor F Y l) (Δ t d : ℕ)
local notation "I" => Case F 1 d
local notation "keys" => keyBits d
local notation "walk" => depth d

theorem pair_budget {A B : I → Format}
    (h : Cost (fun i => (A i).width)) (k : Cost (fun i => (B i).width)) :
    Cost (fun i => ((A i).pair (B i)).width) :=
  (h.add k).mono fun _ => (Format.width_pair ..).le

private theorem vec_budget {A : I → Format} (h : Phase.Case.Row (fun i => (A i).width)) :
    Cost (fun i => (Format.vec i.m (A i)).width) :=
  h.hosts.mono fun _ => (Format.width_vec ..).le

private theorem height_budget : Cost (fun i : I => (Format.addr i.height).width) := by
  refine height_short.long.row.cost.mono fun i => ?_
  rw [Format.width_addr]

theorem pair_bound : Cost (fun i : I => (Tile.pair i.T (keys i)).width) :=
  pair_budget d Case.Child.parent.format (pair_budget d (height_budget d) (vec_budget d (stats_bound d).long.row))

theorem window_groups {A : I → Format} (h : Short (fun i => (A i).width)) :
    Cost (fun i : I => (Fmt.groups i.m i.T.scheme.d i.a (A i)).width) := by
  have hc : Long (fun i : I => 2 ^ i.T.scheme.d * i.m) := Case.slots.rate.short.long.mul hosts
  refine (Phase.Case.Row.hosts (hc.row.add h.groups)).mono fun i => ?_
  exact (Fmt.width_rows ..).le

private theorem data_budget : Cost (fun i : I => (Mixing.Data i.height (Tile.data i.T) i.m).width) := by
  refine (data_short.blocks.hosts).mono fun i => ?_
  rw [Format.width_vec, Format.width_vec]

private theorem groups_budget : Cost (fun i : I => (Mixing.Groups i.height i.a (Tile.data i.T) i.m).width) := by
  refine (Phase.Case.Row.hosts (Short.groups (tiles.rate.short.mul data_short))).mono fun i => ?_
  rw [Format.width_vec, Format.width_vec, Format.width_vec]

theorem packet_bound : Cost (fun i : I => Tile.packetCost i.T i.a (keys i)) := by
  have h₁ := pair_budget d (height_budget (F := F) d) (data_budget d)
  have h₂ := window_groups d (row_bound (F := F) d)
  exact (((((pair_bound d).scale 10).add (h₁.scale 2)).add (groups_budget d)).add (h₂.scale 2)).add (apply_bound d)

theorem maskCost_bound : Cost (fun i : I => Tile.maskCost i.T (walk i)) := by
  have h : Long (fun i : I => (100 + (i.m + 2 ^ ((i.T.scheme.d + 1) * walk i))) ^ 50) :=
    ((long_const 100).add (hosts.add (walks_bound d).long)).pow 50
  exact Case.Child.parent.format.add (Mixed.long Case.m h)

variable [Fintype F]
local notation "dest" => child P Δ t d
local notation "shift" => expansion P Δ d

theorem carry_blocks {A : I → Format} (h : Short (fun i => (A i).width)) :
    Cost (fun i : I => (Format.vec (dest i).scheme.m (.vec (dest i).scheme.h (A i))).width) := by
  have H := child_bound P Δ t d
  refine (H.cost (H.layer h)).mono fun i => ?_
  rw [Format.width_vec, Format.width_vec]

def readCost (i : I) := Beat.accessCost (i.m + i.T.scheme.d) (Tile.volume i.T (dest i) (keys i) (walk i))

theorem windowCost_bound : Cost (fun i : I =>
    Tile.windowCost i.T (dest i) (keys i) (walk i) (shift i) (readCost P Δ t d i)) := by
  have hc : Cost (fun i : I => (Tile.gathered i.T (dest i) (keys i) (walk i)).width) :=
    pair_budget d (pair_bound d) (pair_budget d (vec_budget d (mask_bound d).long.row)
      (window_groups d (history_bound d)))
  have hpre := (((pair_bound d).add (packet_bound d)).add (maskCost_bound d)).add hc
  have hquery := carry_blocks P Δ t d (sample_bound P Δ d)
  have hv : Phase.Case.Row (fun i : I => Tile.volume i.T (dest i) (keys i) (walk i)) :=
    (history_bound d).groups
  have hread := Beat.read_bound 1 d Case.slots.rate.short hv
  have hsteps : Short (fun i : I => walk i + 1) :=
    (tiles.rate.short.of_exp.add (short_const 8)).add (short_const 1)
  exact ((hpre.scale 100).add (hquery.scale 136)).add (hread.left hsteps)

end Unification.OmegaNetworks.BatchDescent.Restore
end

/-! # Cost of accumulating the summaries, propagating depths and electing the mixer -/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Restore
open Assembly Phase Phase.Case Coloring Template

variable {F : Type} [Field F] (Δ t d : ℕ)
local notation "I" => Case F 1 d
local notation "K" => keyBits d
private abbrev digits (Δ d : ℕ) (i : Case F 1 d) := indices i.S i.r i.R Δ
local notation "D" => digits Δ d

private theorem counterBits : Short (fun i : I => i.T.CounterBits) :=
  spans.short.of_exp.add (short_const 1)

private theorem headWidth : Short (fun i : I => (Mix.Heads i.T (K i)).width) := by
  refine ((cols_bound d).mul ((short_const 1).add ((short_const 1).add (keys_bound d).of_exp))).mono
    fun i => ?_
  simp only [Mix.Heads, Mixing.Header, Format.width_vec, Format.width_pair, Format.width_addr]
  exact le_rfl

private theorem windowWidth : Short (fun i : I => (Mix.Window i.T (K i)).width) := by
  have a : Short (fun i : I => 2 ^ i.T.scheme.d) := Case.slots.rate.short
  have k := (keys_bound (F := F) d).of_exp
  refine ((short_const 1).add ((a.mul (short_const 2)).add (k.add (a.mul k)))).mono fun i => ?_
  simp only [Mix.Window, Group.Flags, Mixing.Num, Format.width_vec, Format.width_pair, Format.width_addr]
  exact le_rfl

private theorem summandWidth : Short (fun i : I => (i.T.Summand (D i)).width) := by
  refine ((indices_bound Δ d).add (Case.slots.rate.short.mul (counterBits d))).mono fun i => ?_
  rw [Format.width_pair, Format.width_addr, Format.width_vec, Format.width_addr]

theorem summaryWidth : Short (fun i : I => Mix.arity i.T (K i) (indices i.S i.r i.R Δ)) := by
  have a := ((short_const 3).add (data_short (F := F) (d := d))).add (summandWidth Δ d)
  have b := (a.add ((indices_bound Δ d).add height_short)).add (keys_bound d).of_exp
  exact ((((b.add (windowWidth d)).add (headWidth d)).add (Case.bits.add counters)).add (profile_arity Δ d))

private theorem vecSize {A : I → Format} (h : Phase.Case.Row (fun i => (A i).width)) :
    Cost (fun i => (Format.vec i.m (A i)).width) :=
  h.hosts.mono fun _ => (Format.width_vec ..).le

private theorem projectSize {A B : I → Format}
    (h : Cost (fun i => (A i).width)) (j : Cost (fun i => (B i).width)) :
    Cost (fun i => Mix.project (A i) (B i)) :=
  (h.add (j.scale 2)).scale 4

private theorem sourceSize : Cost (fun i : I => (Mix.Sources i.T).width) := by
  refine data_short.blocks.hosts.mono fun i => ?_
  rw [Format.width_vec, Format.width_vec]

private theorem callWidth : Short (fun i : I => 1 + Mix.arity i.T (K i) (D i)) :=
  (short_const 1).add (summaryWidth Δ d)

private theorem tallySize : Cost (fun i : I => Mix.tallyCost i.T (K i) (D i)) := by
  have hd := (summandWidth (F := F) Δ d).blocks
  have h₁ : Phase.Case.Row (fun i : I => (Mix.Digits i.T (D i)).width) :=
    hd.mono fun _ => (Format.width_vec ..).le
  have h₂ : Phase.Case.Row (fun i : I => (Mix.Split i.T (D i)).width) := by
    refine hd.mono fun i => ?_
    simp only [Mix.Split, Summand, Mixing.Matrix, Mixing.Num, Format.width_pair, Format.width_vec,
      Format.width_addr, mul_add, le_refl]
  have hp := (h₁.add (h₂.scale 2)).scale 4
  have c := counterBits (F := F) d
  have hs := Short.blocks (((short_const 3).mul c).add (((short_const 100).add c).pow 5))
  have ht : Phase.Case.Row (fun i : I => Mixing.collectCost i.height i.T.scheme.d i.T.CounterBits) := by
    refine (hs.left Case.slots.rate.short).mono fun i => ?_
    rw [Mixing.collectCost, mul_assoc]
  have hw := callWidth (F := F) Δ d
  have hb := Short.blocks (((short_const 100).add (indices_bound (F := F) Δ d)).pow 5)
  have hl : Phase.Case.Row (fun i : I => Mix.localCost i.T (K i) (D i)) :=
    (hw.blocks.add hp).add (((hb.scale 4).add hw.long.row).add (ht.scale 4))
  exact (projectSize d Case.Child.parent.format (sourceSize d)).add hl.hosts

private theorem depthSize : Cost (fun i : I => (i.T.Depths (K i)).width) := by
  refine (Mixed.long Case.m (Short.long (keys_bound d).of_exp)).mono fun i => ?_
  rw [Format.width_vec, Format.width_addr]

private theorem netSize : Cost (fun i : I => (i.T.NetworkDepths (K i)).width) :=
  pair_budget d Case.Child.parent.format (depthSize d)

private theorem travelSize : Cost (fun i : I => (Mix.Travel i.T (K i)).width) :=
  pair_budget d (netSize d) (depthSize d)

private theorem nearSize : Cost (fun i : I => i.T.nearCost (K i)) := by
  have hq : Cost (fun i : I => (Format.vec i.T.scheme.d (Perm i.m)).width) := by
    refine ((Mixed.long Case.m hosts).left Case.slots.rate.short).mono fun i => ?_
    rw [Format.width_vec, Format.width_vec, Format.width_addr]
  have h := projectSize d (netSize d) (pair_budget d (depthSize d) hq)
  have v := (hosts.add (keys_bound (F := F) d).long.of_exp).add Case.slots.rate.short.long
  exact h.add ((Mixed.long Case.m (((long_const 100).add v).pow 12)).scale 4)

private theorem gatherSize : Cost (fun i : I => Mix.gatherCost i.T (K i)) := by
  have hn : Cost (fun i : I => (i.T.Next (K i)).width) := by
    refine (Mixed.long Case.m (Case.slots.rate.short.long.mul (keys_bound d).long.of_exp)).mono fun i => ?_
    rw [Format.width_vec, Format.width_vec, Format.width_addr]
  have h := travelSize (F := F) d
  exact (((h.scale 24).add (projectSize d h (netSize d))).add (nearSize d)).add
    (projectSize d (pair_budget d h hn) (vecSize d (windowWidth d).long.row))

private theorem waveSize : Cost (fun i : I => Mix.waveCost i.T (K i) (D i) (i.height - t - i.a)) := by
  have hn : Short (fun i : I => i.height - t - i.a) :=
    height_short.mono (fun i => (Nat.sub_le ..).trans (Nat.sub_le ..))
  have h := (((netSize (F := F) d).scale 24).add (gatherSize d)).add (callWidth Δ d).long.row.hosts
  exact (projectSize d (netSize d) (depthSize d)).add (h.left hn)

private theorem profileSize : Cost (fun i : I => Mix.profileCost i.T (K i) (D i)) := by
  have a := (headWidth (F := F) d).long.row
  have b : Phase.Case.Row (fun i : I => (Mixing.Num i.height i.T.profileBits).width) := by
    refine (Short.blocks (Case.bits.add counters)).mono fun i => ?_
    rw [Format.width_vec, Format.width_addr]
  have sides := pair_budget d (vecSize d a) (vecSize d b)
  have rows : Cost (fun i : I => (i.T.profileShape (K i)).width) :=
    vecSize d ((a.add b).mono (fun _ => (Format.width_pair ..).le))
  have w := callWidth (F := F) Δ d
  have n := netSize (F := F) d
  have h₁ := ((projectSize d n (travelSize d)).add (gatherSize d)).add w.long.row.hosts
  have h₂ := (projectSize d n (sourceSize d)).add w.blocks.hosts
  exact (((n.scale 20).add h₁).add h₂).add (projectSize d sides rows)

theorem summaryCost : Cost (fun i : I =>
    Mix.cost i.T (K i) (indices i.S i.r i.R Δ) (i.height - t - i.a)) := by
  have hs := vecSize d (stats_bound (F := F) d).long.row
  have hf := pair_budget d Case.Child.parent.format hs
  have hb := pair_budget d hf (depthSize d)
  have h := ((Case.Child.parent.format.scale 48).add (tallySize (F := F) Δ d)).add (hf.scale 24)
  have h' := ((h.add (projectSize d hf (netSize d))).add (waveSize Δ t d)).add (hb.scale 20)
  have h'' := (h'.add (projectSize d hb (netSize d))).add (profileSize Δ d)
  refine ((h''.add (profile_cost Δ d)).add (projectSize d hb hs)).mono fun i => ?_
  unfold Mix.cost
  rw [add_assoc _ (Mixing.extractionCost ..)]

end Unification.OmegaNetworks.BatchDescent.Restore
end

/-! # Bounds for the complete dictionary writer -/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Restore
open Packing Assembly Assembly.History.Reset Phase Phase.Case Coloring

variable {F : Type}

private theorem graph_le (D : Template F) : (Tile.graph D).width ≤ D.format.width := by
  rw [Template.width]
  simp only [Tile.graph, Neighborhood.Rows, Group.Flags, Format.width_pair, Format.width_vec, Format.width_addr]
  rw [Format.width_bit, ← mul_add]
  apply Nat.mul_le_mul_left
  ring_nf
  omega

variable [Field F] [Fintype F] {Y l : ℕ} (P : Rotor F Y l) (Δ t d : ℕ)
local notation "I" => Case F 1 d
local notation "keys" => keyBits d
local notation "walk" => depth d
local notation "dest" => child P Δ t d
local notation "shift" => expansion P Δ d

theorem graph_bound : Cost (fun i : I => (Tile.graph (dest i)).width) :=
  (child_bound P Δ t d).format.mono (fun i => graph_le (dest i))

theorem whole_bound : Cost (fun i : I => (Tile.whole i.T (dest i)).width) := by
  have H := child_bound P Δ t d
  exact pair_budget d H.format (H.controls (k := fun _ => 0) (short_const 1))

theorem printCost_bound {H : I → ℕ} (hs : Cost H) : Cost (fun i : I =>
    Tile.printCost i.T (dest i) (keys i) (walk i) (shift i) (readCost P Δ t d i) (H i)) := by
  have hd := child_bound P Δ t d
  have hbody := carry_blocks P Δ t d (answer_bound P Δ t d)
  have hj := (pair_budget d (graph_bound P Δ t d) hbody).add ((whole_bound P Δ t d).scale 2)
  have hg := hd.cost (hd.layer ((short_const 1).add (printWidth_bound P Δ t d)))
  have hw := (((pair_bound d).scale 20).add hs).add (windowCost_bound P Δ t d)
  exact (hw.add hg).add (hj.scale 4)

end Unification.OmegaNetworks.BatchDescent.Restore
end

/-! # Charging relative headers to short records -/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Restore
open Packing Assembly Assembly.History.Reset Phase Phase.Case Coloring

variable {F : Type} [Field F] [Fintype F] {Y l : ℕ} (P : Rotor F Y l) (Δ t d : ℕ)
local notation "I" => Case F 1 d
local notation "keys" => keyBits d
local notation "walk" => depth d
local notation "dest" => child P Δ t d
local notation "shift" => expansion P Δ d

theorem vertex_bound : Short (fun i : I => (Tile.vertexFormat i.T (dest i) (keys i) (walk i) (shift i)).width) := by
  refine ((short_const 1).add (sample_bound P Δ d)).mono fun i => ?_
  rw [Format.width_pair, Format.width_bit]

theorem suffix_bound : Short (fun i : I => (History.Reset.Child.Suffix i.T.scheme.d (shift i) (dest i).scheme.d).width) := by
  have H := child_bound P Δ t d
  have addr := ((Case.slots.rate.short.of_exp.add (short_const 1)).add H.growth.of_exp)
  refine ((short_const 2).add (H.neighbors.mul ((short_const 2).add addr))).mono fun i => ?_
  simp only [History.Reset.Child.Suffix, Format.width_pair, Format.width_vec, Format.width_addr]
  rw [Format.width_bit]
  rw [Format.width_addr]

theorem headerWidth_bound : Short (fun i : I => Tile.headerWidth i.T (dest i) (keys i) (walk i) (shift i)) :=
  (vertex_bound P Δ t d).add (suffix_bound P Δ t d)

theorem request_bound : Cost (fun i : I => (Tile.request i.T (dest i) (keys i) (walk i) (shift i)).width) := by
  have nav : Cost (fun i : I => (Neighborhood.Rows i.m i.T.scheme.d).width) := by
    refine (Mixed.long Case.m (Case.slots.rate.short.long.mul hosts)).mono fun i => ?_
    rw [Format.width_vec, Format.width_vec, Format.width_addr]
  have keys' : Cost (fun i : I =>
      (Format.vec (i.m + shift i) (Tile.vertexFormat i.T (dest i) (keys i) (walk i) (shift i))).width) := by
    refine ((vertex_bound P Δ t d).long.row.expand (child_factor P Δ d).rate.short).mono fun i => ?_
    rw [Format.width_vec]
  exact pair_budget d nav keys'

theorem keyCost_bound : Cost (fun i : I =>
    Tile.headerCost i.T (dest i) (keys i) (walk i) (shift i) (readCost P Δ t d i)) := by
  have query := carry_blocks P Δ t d (sample_bound P Δ d)
  have init := (((pair_bound d).add query).add (request_bound P Δ t d)).scale 100
  have gate := ((short_const 1).add (headerWidth_bound P Δ t d))
  exact (init.add (windowCost_bound P Δ t d)).add
    ((Short.long gate).row.expand (child_factor P Δ d).rate.short)

theorem headerCost_bound : Cost (fun i : I =>
    Tile.headerCost i.T (dest i) (keys i) (walk i) (shift i) (readCost P Δ t d i) +
      4 * History.Reset.Child.buildCost i.m i.T.scheme.d (shift i) (dest i).scheme.d) := by
  have old : Long (fun i : I => 2 ^ i.T.scheme.d) := Case.slots.rate.short.long
  have H := child_bound P Δ t d
  have grow : Long (fun i : I => 2 ^ shift i) := H.growth.long
  have new : Long (fun i : I => 2 ^ (dest i).scheme.d) := H.neighbors.long
  have head := ((long_const 1000).mul grow).mul new
  have tail' := ((long_const 4).add grow.of_exp).add hosts
  have h := Mixed.long Case.m (((head.mul old).mul ((long_const 2).add old.of_exp)).mul tail')
  refine ((keyCost_bound P Δ t d).add (h.scale 4)).mono fun i => ?_
  unfold History.Reset.Child.buildCost
  rw [pow_add, pow_add, pow_add]
  exact le_of_eq (by ring)

end Unification.OmegaNetworks.BatchDescent.Restore
end

/-! # Load, width and table budgets of the elected reset -/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Restore
open Assembly Packing Coloring
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {Y l : ℕ} [NeZero Y] [NeZero l]
  {S : Setup F x y} {T : Template F} {u Δ t : ℕ} {R : Budget} {w r d K : ℕ} {σ κ : ℝ}
  (h : Phase.Input S T R w r 1 u u d K σ)
  (s : Slice Δ Y l t) (hk : 2 ^ t ≤ K) (q : (frame S T u Δ R).state)
  (P : Rotor F Y l) (hc : 1 ≤ κ) (cost : (Fintype.card P.E : ℝ) ≤ κ * Y * l)

local notation "a" => (T.scheme.h - r)
local notation "U" => (poll h s hk q)
local notation "hf" => (fits h s hk q P hc cost)
local notation "Q" => (History.Reset.Setup.result U P hf)
local notation "G" => (History.Reset.Setup.graph U P hf)
local notation "D" => (degreeBound S T Δ)
local notation "B₁" => (gain t * R.load)
local notation "b" => (book S T u t R)
local notation "N" => (next P S T u Δ t R a)

omit [NeZero Y] [NeZero l] in
theorem gain_eq (t : ℕ) (R : Budget) (z : ℕ) :
    89 * ((2 : ℝ) ^ t * (R.load * z : ℕ)) = (gain t * R.load : ℕ) * (z : ℝ) := by
  simp only [gain, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc]

theorem estimates :
    (∀ x y, (G).diagram.eval x y = q.val.G.diagram.eval x y) ∧
    (G).Bounded 3 (3 + terminalWidth D Y) ((B₁ : ℕ) * (S.z : ℝ)) ∧
    ((G).X : ℝ) ≤ 2 * resetWidth κ l * R.width + 2 * resetWidth κ l * (S.fringe.Z + σ) ∧
    S.first.Preserves G ∧ ((G).mass : ℝ) ≤ R.mass + 2 * R.width ∧
    S.first.Tracks G ((resetPositions P Δ + 1) * R.reach) := by
  obtain ⟨eval, _, bounds, width, preserve, mass, tracks⟩ := (U).bounds P hf (slack h s hk q)
  refine ⟨eval, ?_, ?_, q.val.preserved.trans preserve, ?_,
    q.property.tracks.trans tracks h.height (Nat.sub_le ..)⟩
  · rw [← gain_eq]; exact bounds
  · have hσ : 0 ≤ σ :=
      nonneg_of_mul_nonneg_left (le_trans (by positivity) h.slack) (by positivity)
    have hc' : 0 ≤ resetWidth κ l := by unfold resetWidth; positivity
    refine width.trans ?_
    calc
      _ ≤ resetWidth κ l * (2 * σ + 2 * R.width + 2 * S.fringe.Z) :=
        mul_le_mul_of_nonneg_left (add_le_add_left
          (add_le_add (by linarith only [hσ]) (mul_le_mul_of_nonneg_left q.property.width (by norm_num))) _) hc'
      _ = _ := by ring
  · rw [mass]
    change ((q.val.G.mass + 2 * q.val.G.X : ℕ) : ℝ) ≤ _
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    exact add_le_add q.property.mass (mul_le_mul_of_nonneg_left q.property.width (by norm_num))

theorem mass : (G).mass ≤ S.cap :=
  Nat.cast_le.mp ((estimates h s hk q P hc cost).2.2.2.2.1.trans h.history)

theorem valid : (meter S t R).Valid G := by
  have hU := (Nat.le_of_dvd h.vpos h.divides).trans h.ceiling
  have hn : 2 ^ S.discount * B₁ * S.z < 2 ^ (c S t R) :=
    (Nat.mul_le_mul_left _ hU).trans_lt (Nat.lt_of_succ_le (Nat.le_pow_clog (by decide) _))
  have ht : (2 : ℝ) ^ S.discount * ((B₁ : ℕ) * (S.z : ℝ)) < 2 ^ (c S t R) := by
    rw [← mul_assoc]
    exact_mod_cast hn
  have scale : (B₁ : ℕ) * (S.z : ℝ) < 1 * (2 : ℝ) ^ (c S t R) := by
    rw [one_mul]
    exact (le_mul_of_one_le_left (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))).trans_lt ht
  exact Template.Meter.valid_of_charge G (c S t R) _ (mass h s hk q P hc cost)
    (estimates h s hk q P hc cost).2.1.2.2 scale ht (fun _ => ⟨1, Nat.cast_one.symm⟩)

omit [NeZero Y] [NeZero l] in
private theorem widths (j : q.val.encodes.post.toPresentation.BorderSpan) :
    q.val.encodes.post.toPresentation.borderWidth j = S.U :=
  q.val.exterior_width _ j.property.2 j.property.1

theorem room (v : Cell a × (Q).vertex) :
    Fintype.card (History.Reset.Visible q.val.encodes.post Q v) ≤ 2 ^ (e t R) := by
  have ht := History.Reset.seats_fit q.val.encodes.post Q v h.zpos (Nat.le_of_dvd h.vpos h.divides)
    (fun j => h.ceiling.trans_eq (widths q j).symm) (gain_eq t R S.z).le
  exact ht.2.2.trans (Nat.le_pow_clog (by decide) _)

theorem ready [Fintype F] (A : History.Reset.Allocation q.val.encodes.post Q (N).scheme)
    (nav : B (N).scheme.m → B (N).scheme.d → B (N).scheme.m)
    (hop : ∀ (i : (Q).Survivors) z,
      let host := History.Reset.Allocation.endHost (q := Q)
      nav (A.host (host i z)) (A.index (host i z) (host i (!z))) = A.host (host i (!z))) :
    (b).Ready A nav := by
  have tag : History.Reset.Charged q.val.encodes.post (b).ord S.z R.tag :=
    fun v => q.property.tagged v.1 v.2
  apply (b).ready A nav _ hop ((U).result_simple P hf) q.property.neutral
    tag h.zpos (Nat.le_of_dvd h.vpos h.divides) (fun j => h.ceiling.trans_eq (widths q j).symm)
    (mass h s hk q P hc cost) (gain_eq t R S.z).le (Nat.le_pow_clog (by decide) _) le_rfl
  intro j
  exact History.Reset.Book.represent T.scheme u (e t R) (cap S T t R) T.order {S.U}
    (Finset.mem_singleton.mpr (widths q j))

end Unification.OmegaNetworks.BatchDescent.Restore
end

/-! # Tracking the exterior and the accumulated history through a reset -/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Restore
open Assembly Packing Coloring
open scoped Classical

variable {F : Type} [Field F] [Fintype F] {x y : Wire} {Y l : ℕ} [NeZero Y] [NeZero l]
  {S : Setup F x y} {T : Template F} {u Δ t : ℕ} {R : Budget} {w r d K : ℕ} {σ κ : ℝ}
  (h : Phase.Input S T R w r 1 u u d K σ)
  (s : Slice Δ Y l t) (hk : 2 ^ t ≤ K) (q : (frame S T u Δ R).state)
  (P : Rotor F Y l) (hc : 1 ≤ κ) (cost : (Fintype.card P.E : ℝ) ≤ κ * Y * l)

omit [Fintype F] in
private theorem swept (M : Snapshot.Data S T u) (B : Budget) {D c : ℕ} (ht : c ≤ B.tag)
    (live : Nonempty M.G.V) (tag : History.Reset.Charged M.encodes.post T.order S.z c)
    (bd : M.G.Bounded 3 D (B.load * S.z)) (tracks : S.first.Tracks M.G B.reach)
    (width : (M.G.X : ℝ) ≤ B.width) (mass : (M.G.mass : ℝ) ≤ B.mass) : Ready 3 B M.sweep := by
  refine ⟨live, M.sweep_neutral, ?_, ⟨bd.1, ?_, bd.2.2⟩, tracks, width, mass⟩
  · apply (M.sweep_tagged _).mpr
    intro v j hv
    exact (tag (v, j) hv).trans (Nat.mul_le_mul_right _ ht)
  · intro j
    have he : Fintype.card M.sweep.G.V ≤ 2 ^ T.scheme.m := by
      simpa using Fintype.card_le_of_injective _ M.sweep.encodes.post.host.injective
    exact (Finset.card_le_univ _).trans (he.trans (Nat.le_add_left _ _))

local notation "a" => (T.scheme.h - r)
local notation "U" => (poll h s hk q)
local notation "hf" => (fits h s hk q P hc cost)
local notation "Q" => (History.Reset.Setup.result U P hf)
local notation "G" => (History.Reset.Setup.graph U P hf)
local notation "N" => (next P S T u Δ t R a)

/-- Information produced by the reset writer on each valid input. -/
structure Print where
  rows : (N).format.obj
  encodes : (N).Encodes rows G
  move : Trail.Move T.scheme (N).scheme 0
  agrees : move.Agrees q.val.encodes.post.toPresentation encodes.post.toPresentation
  charged : History.Reset.Charged encodes.post (N).order S.z (R.tag + added S T Δ t R Y)

namespace Print

variable {h s hk q P hc cost} (m : Print h s hk q P hc cost)
  (hr : resetPositions P Δ + 1 ≤ K)

def result : Snapshot.Data S N u where
  rows := m.rows
  «G» := G
  encodes := m.encodes
  trail := m.move.update S.d q.val.trail
  tracks := by
    obtain ⟨_, _, _, preserve, _, tracks⟩ := estimates h s hk q P hc cost
    have slots : 0 < S.d := by
      have hk' : 0 < K := (Nat.two_pow_pos _).trans_le hk
      exact (Nat.mul_pos (by norm_num) (Nat.mul_pos hk' h.reach)).trans_le h.origins
    have hu := h.vpos.trans_le h.ceiling
    refine q.val.tracks.update m.agrees hu slots ?_
    intro v
    exact (S.origins G m.encodes.post preserve (tracks.mono (Nat.mul_le_mul_right _ hr))
      hu h.trivalent v).trans h.origins
  preserved := (estimates h s hk q P hc cost).2.2.2.1

set_option maxHeartbeats 750000 in
theorem preserved (hg : gain t ≤ K) (ht : added S T Δ t R Y ≤ (Phase.rate S T r R) ^ K) :
    Ready 3 (Phase.after S T r R K (2 * resetWidth κ l) (2 * resetWidth κ l) σ) (m.result hr).sweep := by
  obtain ⟨_, bounds, width, _, mass, tracks⟩ := estimates h s hk q P hc cost
  let E := m.result hr
  have live : Nonempty (G).V := ⟨((Q).owner (Classical.choice q.property.live, 0)).2⟩
  have bd : (G).Bounded 3 (3 + terminalWidth (degreeBound S T Δ) Y) ((K * R.load : ℕ) * (S.z : ℝ)) :=
    ⟨bounds.1, bounds.2.1, fun v j => (bounds.2.2 v j).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.mul_le_mul_right _ hg)) (Nat.cast_nonneg _))⟩
  exact swept E _ (Nat.add_le_add_left ht R.tag) live m.charged bd
    (tracks.mono (Nat.mul_le_mul_right R.reach hr)) width mass

end Print
end Unification.OmegaNetworks.BatchDescent.Restore
end

/-! # Validating one elected reset layout at the phase scale -/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Restore
open Assembly Packing Coloring
open scoped Classical

variable {F : Type} [Field F] [Fintype F] {x y : Wire} {Y l : ℕ} [NeZero Y] [NeZero l]
  {S : Setup F x y} {T : Template F} {u Δ t : ℕ} {R : Budget} {w r d K : ℕ} {σ κ : ℝ}
  (h : Phase.Input S T R w r 1 u u d K σ)
  (s : Slice Δ Y l t) (hk : 2 ^ t ≤ K) (q : (frame S T u Δ R).state)
  (P : Rotor F Y l) (hc : 1 ≤ κ) (cost : (Fintype.card P.E : ℝ) ≤ κ * Y * l)

local notation "a" => (T.scheme.h - r)
local notation "U" => (poll h s hk q)
local notation "hf" => (fits h s hk q P hc cost)
local notation "Q" => (History.Reset.Setup.result U P hf)
local notation "G" => (History.Reset.Setup.graph U P hf)
local notation "D" => (degreeBound S T Δ)
local notation "b" => (book S T u t R)
local notation "N" => (next P S T u Δ t R a)
local notation "shift" => History.Reset.Child.extra P Δ (T.scheme.h - a)
local notation "mx" => T.scheme.m + shift
local notation "dx" => History.Reset.Child.width D Y T.full
local notation "M" => (meter S t R)
local notation "par" => (History.Reset.Setup.parent T shift)

def assemble (A : (U).Layout P hf b mx dx) (g : (History.Reset.Child.Graph mx dx).obj)
    (blk : A.block = (cellIndex a).toEmbedding)
    (parent : ∀ i, par (A.host i) = q.val.encodes.post.host ((Q).origin i))
    (head : History.Reset.Child.Describes (m:=mx) (d:=dx) T.full G A.host A.index g) :
    Print h s hk q P hc cost := by
  have H := ready h s hk q P hc cost A g.1 (History.Reset.Setup.hop A g head)
  refine ⟨History.Reset.Setup.printed M A g,
    History.Reset.Setup.outputEncodes M A g H blk head (valid h s hk q P hc cost),
    A.move par, A.move_agrees H.lengths H.agrees par parent, ?_⟩
  have tag : History.Reset.Charged q.val.encodes.post (b).ord S.z R.tag :=
    fun v => q.property.tagged v.1 v.2
  have floor : ∀ j, u ≤ q.val.encodes.post.toPresentation.borderWidth j :=
    fun j => h.ceiling.trans_eq (q.val.exterior_width _ j.property.2 j.property.1).symm
  rw [added, ← add_assoc]
  exact H.charged tag h.zpos (Nat.le_of_dvd h.vpos h.divides) floor

end Unification.OmegaNetworks.BatchDescent.Restore
end

/-! # A deterministic reset followed by scalar withdrawal -/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Restore
open Assembly Coloring
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {S : Setup F x y} {T N : Template F}
  {u Δ : ℕ} {R R' : Budget} {L : Set (Table F)} {k size : ℕ}
local notation "X" => frame S T u Δ R

private theorem transfer (f : (X).state → Snapshot.Data S N u)
    (hr : ∀ i, Ready 3 R' (f i).sweep)
    (he : ∀ i x y, (f i).G.diagram.eval x y = i.val.G.diagram.eval x y)
    (net : Computes F k L (S.format T) (S.format N) (fun i => i.val.code)
      (fun i => (f i).code) (fun _ => 1) size)
    (hk : 3 ≤ k) (hw : 2 * N.scheme.ℓ ≤ k) (hs : Snapshot.sweepTable N ∈ L) :
    Transforms F k L X (frame S N.sweep u 3 R') (size + Snapshot.sweepCost S N) := by
  let W := Snapshot.restrict (fun j : Snapshot.Data S N u => Ready 3 R' j.sweep)
  have hw' : Transforms F k L X W size := by
    obtain ⟨g, ng, hg⟩ := net
    refine ⟨g, ng, fun i => ⟨Unit, inferInstance, fun _ => ⟨f i, hr i⟩, fun _ => 1, ?_, ?_⟩⟩
    · intro x y
      rw [Fintype.sum_unique, one_mul]
      exact (he i x y).symm
    · intro x y r
      rw [Fintype.sum_unique]
      exact hg i r
  exact hw'.comp (Snapshot.sweep (fun _ h => h) hk hw hs)

end Unification.OmegaNetworks.BatchDescent.Restore

namespace Unification.OmegaNetworks.BatchDescent.Restore
open Assembly Packing Coloring
open scoped Classical

variable {F : Type} [Field F] [Fintype F] {x y : Wire} {Y l : ℕ} [NeZero Y] [NeZero l]
  {S : Setup F x y} {T : Template F} {u Δ t : ℕ} {R : Budget} {w r d K : ℕ} {σ κ : ℝ}
  (h : Phase.Input S T R w r 1 u u d K σ)
  (s : Slice Δ Y l t) (hk : 2 ^ t ≤ K)
  (P : Rotor F Y l) (hc : 1 ≤ κ) (cost : (Fintype.card P.E : ℝ) ≤ κ * Y * l)

local notation "N" => (next P S T u Δ t R (T.scheme.h - r))

/-- The writing circuit has to work only on the valid phase states.
The three numerical bounds describe fresh tables and the network cost. -/
structure Writer (few arity size : ℕ) where
  emit : ∀ q, Print h s hk q P hc cost
  scale : ℕ
  labels : Finset (Table F)
  count : labels.card ≤ few
  bound : ∀ i ∈ labels, Processor.arity i ≤ arity
  net : Computes F scale (Allowed F w ∪ (labels : Set (Table F))) (S.format T) (S.format N)
    (fun i => i.val.code) (fun i => ((emit i).rows, (emit i).move.update S.d i.val.trail)) (fun _ => 1) size

namespace Writer
variable {h s hk P hc cost} {few arity size : ℕ} (z : Writer h s hk P hc cost few arity size)

local notation "R'" => Phase.after S T r R K (2 * resetWidth κ l) (2 * resetWidth κ l) σ

theorem finish (hr : resetPositions P Δ + 1 ≤ K) (hg : gain t ≤ K)
    (ht : added S T Δ t R Y ≤ (Phase.rate S T r R) ^ K) :
    Transforms F (3 + 2 * (N).scheme.ℓ + z.scale)
      (Allowed F w ∪ (↑(insert (Snapshot.sweepTable N) z.labels) : Set (Table F)))
      (frame S T u Δ R) (frame S (N).sweep u 3 R') (size + Snapshot.sweepCost S N) := by
  let k := 3 + 2 * (N).scheme.ℓ + z.scale
  let L := Allowed F w ∪ (↑(insert (Snapshot.sweepTable N) z.labels) : Set (Table F))
  let f (i : (frame S T u Δ R).state) := (z.emit i).result hr
  have net : Computes F k L (S.format T) (S.format N) (fun i => i.val.code)
      (fun i => (f i).code) (fun _ => 1) size := by
    obtain ⟨g, hg, eqn⟩ := z.net
    exact ⟨g, hg.widen (Nat.le_add_left ..) (Set.union_subset_union_right _ (fun _ ht =>
      Finset.mem_insert_of_mem ht)), eqn⟩
  exact transfer f (fun i => (z.emit i).preserved hr hg ht)
    (fun i => (estimates h s hk i P hc cost).1) net
    ((Nat.le_add_right ..).trans (Nat.le_add_right ..))
    ((Nat.le_add_left ..).trans (Nat.le_add_right ..)) (Or.inr (Finset.mem_insert_self ..))

end Writer
end Unification.OmegaNetworks.BatchDescent.Restore
end

/-!
# Uniformizing the parameters of a reset

The next degree allowance is independent of the incoming degree
allowance. The constants in the resource bounds can depend on both.
-/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Restore
open Assembly Packing Phase Phase.Case Coloring
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {S : Setup F x y} {T : Template F}
  {u d : ℕ} {R : Budget} {w r K : ℕ} {σ : ℝ}

abbrev sample (h : Input S T R w r 1 u u d K σ) : Case F 1 d :=
  ⟨x, y, S, T, R, w, r, u, u, K, σ, h⟩

variable [Fintype F] {Y l : ℕ} [NeZero Y] [NeZero l] {Δ t : ℕ}
  (P : Rotor F Y l) (s : Slice Δ Y l t) {κ : ℝ}
  (hc : 1 ≤ κ) (cost : (Fintype.card P.E : ℝ) ≤ κ * Y * l)

local notation "I" => Case F 1 d

theorem rule_of_bounds {few arity size : I → ℕ} (M : ℕ)
    (hcount : Short few) (hwidth : Short arity) (hsize : Cost size)
    (build : ∀ {x y : Wire} {S : Setup F x y} {T : Template F} {R : Budget}
      {w r u K : ℕ} {σ : ℝ} (h : Input S T R w r 1 u u d K σ) (hk : 2 ^ t ≤ K), M ≤ K →
      Nonempty (Writer h s hk P hc cost (few (sample h)) (arity (sample h)) (size (sample h)))) :
    ∃ K, 0 < K ∧ Phase F Δ 3 d 2 1 K (2 * resetWidth κ l) (2 * resetWidth κ l) := by
  have child := child_bound P Δ t d
  obtain ⟨j₁, h₁⟩ := (added_bound (F := F) Δ t d Y).bound
  obtain ⟨j₂, h₂⟩ := (spans_bound (F := F) t d).bound
  obtain ⟨j₃, h₃⟩ := (meter_bound (F := F) t d).bound
  obtain ⟨j₄, h₄⟩ := bits_bound P Δ t d
  obtain ⟨j₅, h₅⟩ := (hcount.add (short_const 1)).bound
  obtain ⟨j₆, h₆⟩ := (hwidth.add (child.bits.add child.bits)).bound
  obtain ⟨j₇, h₇⟩ := hsize.add child.sweep
  let K := M + (resetPositions P Δ + 1) + Nat.clog 2 (resetPositions P Δ)
    + gain t + 2 ^ t + j₁ + j₂ + j₃ + j₄ + j₅ + j₆ + j₇
  have hp := Nat.two_pow_pos t
  have hk : 2 ^ t ≤ K := by unfold K; omega
  refine ⟨K, hp.trans_le hk, ?_⟩
  intro x y S T R w r u v σ h
  have he : u = v := h.units.trans (one_mul _)
  subst v
  let i := sample h
  let N := next P S T u Δ t R (T.scheme.h - r)
  obtain ⟨z⟩ := build h hk (by unfold K; omega)
  have raised {n j : ℕ} (hn : 2 ≤ n) (hj : j ≤ K) : n ^ j ≤ n ^ K :=
    Nat.pow_le_pow_right (by omega) hj
  have ht := (h₁ i).trans (raised i.rate_two (by unfold K; omega))
  have run := z.finish (by unfold K; omega) (by unfold K; omega) ht
  refine ⟨⟨N.sweep, Nat.sub_add_cancel h.group, Nat.le_add_right .., ?_, (child_degree Δ d i).le,
    h.core, rfl, ?_, ?_, ?_, insert (Snapshot.sweepTable N) z.labels, ?_, ?_, _, _, ?_, run⟩⟩
  · change T.scheme.m + (T.scheme.h - (T.scheme.h - r) + Nat.clog 2 (resetPositions P Δ)) ≤ _
    rw [Nat.sub_sub_self h.group]
    unfold K
    omega
  · exact (h₂ i).trans (raised i.base_two (by unfold K; omega))
  · exact (h₃ i).trans (raised i.base_two (by unfold K; omega))
  · exact (h₄ i).trans (Nat.mul_le_mul_left _ (raised i.rate_two (by unfold K; omega)))
  · exact (Finset.card_insert_le ..).trans ((Nat.add_le_add_right z.count 1).trans
      ((h₅ i).trans (raised i.short_two (by unfold K; omega))))
  · intro k hmem
    refine le_trans ?_ ((h₆ i).trans (raised i.short_two (by unfold K; omega)))
    change Processor.arity k ≤ arity i + (N.scheme.ℓ + N.scheme.ℓ)
    rcases Finset.mem_insert.mp hmem with rfl | h'
    · simp only [Snapshot.sweepTable, Processor.arity, weightTable, Assembly.lookup, wd_word, Format.width_addr]
      exact Nat.le_add_left ..
    · exact (z.bound k h').trans (Nat.le_add_right ..)
  · exact (h₇ i).trans (Nat.add_le_add
      (Nat.mul_le_mul_left _ (raised i.long_two (by unfold K; omega)))
      (Nat.mul_le_mul_left _ (raised i.short_two (by unfold K; omega))))

end Unification.OmegaNetworks.BatchDescent.Restore
end

/-! # Input records, exchange capacity and local reset costs -/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Restore
open Assembly Packing Coloring
open scoped Classical

variable {F : Type} [Field F] [Fintype F] {x y : Wire} {Y l : ℕ} [NeZero Y] [NeZero l]
  {S : Setup F x y} {T : Template F} {u Δ t : ℕ} {R : Budget} {w r d K : ℕ} {σ κ : ℝ}
  (h : Phase.Input S T R w r 1 u u d K σ)
  (s : Slice Δ Y l t) (hk : 2 ^ t ≤ K) (q : (frame S T u Δ R).state)
  (P : Rotor F Y l) (hc : 1 ≤ κ) (cost : (Fintype.card P.E : ℝ) ≤ κ * Y * l)

local notation "a" => (T.scheme.h - r)
local notation "N" => (next P S T u Δ t R a)
open History.Reset

abbrev board := History.Reset.electedBoard q.val.encodes (ok h s hk q) s.enough s.space (unit h s)

include h in
omit [Fintype F] in
theorem access (j v scale : ℕ) (hj : j ≤ K * (S.h + 1)) (L : Set (Table F))
    (hw : 2 * 2 ^ (2 * w) * (4 * w) ≤ scale) :
    Access F scale (Allowed F w ∪ L) (T.scheme.m + j) v (Beat.accessCost (T.scheme.m + j) v) := by
  have htop : T.scheme.m + j ≤ 2 * w := (Nat.add_le_add_left hj _).trans h.upper
  have pos : 0 < w := by
    have hh : 0 < K * (S.h + 1) := Nat.mul_pos h.positive (Nat.zero_lt_succ S.h)
    have := h.upper
    omega
  have big : 2 * 2 ^ (T.scheme.m + j) * (4 * w) ≤ scale :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) htop))).trans hw
  exact (exchange F v pos (h.lower.trans (Nat.le_add_right ..)) htop big).widen le_rfl
    (fun _ ht => Or.inl (sort_allowed ht))

abbrev issueWidth (i : Phase.Case F 1 d) :=
  Tile.printWidth i.T (next P i.S i.T i.u Δ t i.R i.a) (Nat.clog 2 (i.height + 1))
    (i.n + 8) (History.Reset.Child.extra P Δ i.n)

abbrev issueCost (i : Phase.Case F 1 d) (head : ℕ) :=
  let U := next P i.S i.T i.u Δ t i.R i.a
  let p := Nat.clog 2 (i.height + 1)
  Tile.printCost i.T U p (i.n + 8) (History.Reset.Child.extra P Δ i.n)
    (Beat.accessCost (i.m + i.T.scheme.d) (Tile.volume i.T U p (i.n + 8))) head

variable {h s hk q P hc cost}

abbrev Print.whole (z : Print h s hk q P hc cost) : (Tile.whole T N).obj :=
  (z.rows, z.move.commands)

end Unification.OmegaNetworks.BatchDescent.Restore
end

/-! # Local information needed for one deterministic reset -/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Restore
open Assembly Packing Coloring
open scoped Classical

variable {F : Type} [Field F] [Fintype F] {x y : Wire} {Y l : ℕ} [NeZero Y] [NeZero l]
  {S : Setup F x y} {T : Template F} {u Δ t : ℕ} {R : Budget} {w r d K : ℕ} {σ κ : ℝ}
  (h : Phase.Input S T R w r 1 u u d K σ)
  (s : Slice Δ Y l t) (hk : 2 ^ t ≤ K)
  (P : Rotor F Y l) (hc : 1 ≤ κ) (cost : (Fintype.card P.E : ℝ) ≤ κ * Y * l)

open History.Reset
local notation "a" => (T.scheme.h - r)
local notation "N" => (next P S T u Δ t R a)
local notation "X" => (frame S T u Δ R)
local notation "k" => Nat.clog 2 (T.scheme.h + 1)
local notation "n" => (T.scheme.h - a + 8)
local notation "extra" => History.Reset.Child.extra P Δ (T.scheme.h - a)
local notation "mx" => T.scheme.m + extra
local notation "dx" => History.Reset.Child.width (degreeBound S T Δ) Y T.full
local notation "par" => (History.Reset.Setup.parent T extra)

structure LocalPrint where
  out : ∀ i : (X).state, Print h s hk i P hc cost
  nav : ∀ i : (X).state, (out i).move.nav = fun j _ => par j
  fields : Tile.Local T N k n extra (Nat.sub_le ..) rfl
    (fun i : (X).state => (board h s hk i).tape) (fun i => (out i).whole)
  headers : (X).state → (Tile.headers T N extra).obj
  control : Tile.HeaderLocal T N k n extra (Nat.sub_le ..)
    (fun i : (X).state => (board h s hk i).tape) headers
  build : ∀ i : (X).state, Child.build T.scheme.m T.scheme.d extra dx
    (T.nav i.val.rows, headers i) = Tile.header N (out i).rows

end Unification.OmegaNetworks.BatchDescent.Restore
end

/-! # Sufficient local allocation properties for the two dictionary gates -/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Restore
open Assembly Packing Coloring
open scoped Classical

variable {F : Type} [Field F] [Fintype F] {x y : Wire} {Y l : ℕ} [NeZero Y] [NeZero l]
  {S : Setup F x y} {T : Template F} {u Δ t : ℕ} {R : Budget} {w r d K : ℕ} {σ κ : ℝ}
  (h : Phase.Input S T R w r 1 u u d K σ)
  (s : Slice Δ Y l t) (hk : 2 ^ t ≤ K)
  (P : Rotor F Y l) (hc : 1 ≤ κ) (cost : (Fintype.card P.E : ℝ) ≤ κ * Y * l)

open History.Reset

abbrev selection := History.Reset.Setup.Selection
  (poll h s hk) P (fun i => fits h s hk i P hc cost) (board h s hk)
  (book S T u t R) (meter S t R) (Nat.sub_le T.scheme.h r)

variable {h s hk P hc cost}

def arrange (A : selection h s hk P hc cost) : LocalPrint h s hk P hc cost where
  out i := assemble h s hk i P hc cost (A.layout i) (A.graph i)
    (A.placed i).block (A.placed i).parent (A.describes i)
  nav _ := rfl
  fields := by
    intro i
    have d := ok h s hk i
    exact A.fields (d.corePos.trans_le d.full) d.late (fun j => j.property.neutral)
      (fun j => ready h s hk j P hc cost (A.layout j) (A.graph j).1
        (History.Reset.Setup.hop _ _ (A.describes j))) i
  headers := A.headers
  control := A.control
  build := A.build

end Unification.OmegaNetworks.BatchDescent.Restore
end

/-! # Controller combining the mixer and the two local dictionary gates -/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Restore
open Assembly Packing Coloring
open scoped Classical

variable {F : Type} [Field F] [Fintype F] {x y : Wire} {Y l : ℕ} [NeZero Y] [NeZero l]
  {S : Setup F x y} {T : Template F} {u Δ t : ℕ} {R : Budget} {w r d K : ℕ} {σ κ : ℝ}
  (h : Phase.Input S T R w r 1 u u d K σ)
  (s : Slice Δ Y l t) (hk : 2 ^ t ≤ K)
  (P : Rotor F Y l) (hc : 1 ≤ κ) (cost : (Fintype.card P.E : ℝ) ≤ κ * Y * l)

open History.Reset
local notation "a" => (T.scheme.h - r)
local notation "N" => (next P S T u Δ t R a)
local notation "X" => (frame S T u Δ R)
local notation "k" => Nat.clog 2 (T.scheme.h + 1)
local notation "n" => (T.scheme.h - a + 8)
local notation "extra" => History.Reset.Child.extra P Δ (T.scheme.h - a)
local notation "mx" => T.scheme.m + extra
local notation "dx" => History.Reset.Child.width (degreeBound S T Δ) Y T.full
local notation "par" => (History.Reset.Setup.parent T extra)

abbrev setupWidth (i : Phase.Case F 1 d) := Template.Mix.arity i.T (keyBits d i) (indices i.S i.r i.R Δ)
abbrev setupCost (i : Phase.Case F 1 d) :=
  Template.Mix.cost i.T (keyBits d i) (indices i.S i.r i.R Δ) (i.height - t - i.a)
abbrev graphWidth (i : Phase.Case F 1 d) :=
  Tile.headerWidth i.T (child P Δ t d i) (keyBits d i) (depth d i) (expansion P Δ d i)
abbrev graphCost (i : Phase.Case F 1 d) :=
  Tile.headerCost i.T (child P Δ t d i) (keyBits d i) (depth d i) (expansion P Δ d i) (readCost P Δ t d i) +
    4 * Child.buildCost i.m i.T.scheme.d (expansion P Δ d i) (child P Δ t d i).scheme.d

abbrev width (i : Phase.Case F 1 d) := setupWidth (Δ:=Δ) i + graphWidth (Δ:=Δ) (t:=t) P i +
    issueWidth (Δ:=Δ) (t:=t) P i
abbrev total (i : Phase.Case F 1 d) := setupCost (Δ:=Δ) (t:=t) i +
    issueCost (Δ:=Δ) (t:=t) P i (graphCost (Δ:=Δ) (t:=t) P i) + applyCost i.S i.T (child P Δ t d i)

variable {h s hk P hc cost}
local notation "z" => indices S r R Δ
local notation "i₀" => sample h

set_option maxHeartbeats 900000 in
theorem LocalPrint.write (L : LocalPrint h s hk P hc cost) (hd : d ≤ K) :
    Nonempty (Writer h s hk P hc cost 14 (width (Δ:=Δ) (t:=t) P i₀) (total (Δ:=Δ) (t:=t) P i₀)) := by
  obtain ⟨body, gate, hbody, eqn, net⟩ := Tile.writer_net T N k n extra (Nat.sub_le ..) rfl
    (fun i : (X).state => (board h s hk i).tape) (fun i : (X).state => (L.out i).whole)
    L.headers L.fields L.control L.build (fun i => i.val.encodes.reciprocal) (by omega)
  let C : Template.Mix.Params :=
    ⟨a, u, Δ, degreeBound S T Δ, 2 ^ S.discount, Template.Encodes.margin Δ, (2 : ℝ) ^ t * (R.load * S.z : ℕ)⟩
  let keys := Template.Mix.keys T k z C
  let labels := insert body (insert gate keys)
  let allow := Allowed F w ∪ (labels : Set (Table F))
  let g := Template.Mix.arity T k z
  let f := Tile.headerWidth T N k n extra
  let b := Tile.printWidth T N k n extra
  let v := 3 + g + f + b + 2 * 2 ^ (2 * w) * (4 * w)
  have three : 3 ≤ v := by unfold v; omega
  have gf : g ≤ v := by unfold v; omega
  have ff : f ≤ v := by unfold v; omega
  have bf : b ≤ v := by unfold v; omega
  have acc := access h T.scheme.d (Tile.volume T N k n) v
    (h.degree.trans (hd.trans (Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ _))))
    (↑labels) (Nat.le_add_left ..)
  have pre : Computes F v allow T.format (Tile.pair T k)
      (fun i : (X).state => i.val.rows) (fun i => (board h s hk i).tape)
      (fun _ => 1) (setupCost (Δ:=Δ) (t:=t) i₀) := by
    have kernels : (keys : Set (Table F)) ⊆ allow :=
      fun _ ht => Or.inr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ht))
    have hkey : T.scheme.h < 2 ^ k := Nat.le_pow_clog (by decide : 1 < 2) _
    exact Computes.of_map (Template.Mix.prepare_net T k z C gf kernels t hkey) (fun _ => rfl)
  have both := net (L:=allow) three bf ff (Or.inr (Finset.mem_insert_self ..))
    (Or.inr (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))) acc
  have run := pre.comp both
  simp only [one_mul] at run
  have final := apply_net three (fun i : (X).state => i.val) (fun i => (L.out i).rows)
    (fun i => (L.out i).move) par L.nav run
  have count : labels.card ≤ 14 := by
    iterate 2
      apply (Finset.card_insert_le ..).trans
      apply Nat.add_le_add_right
    exact Template.Mix.few T k z C
  have narrow : ∀ v ∈ labels, Processor.arity v ≤ g + f + b := by
    intro v hv
    simp only [labels, Finset.mem_insert] at hv
    rcases hv with rfl | rfl | hv
    · exact hbody.le.trans (Nat.le_add_left ..)
    · exact (eqn.le.trans (Nat.le_add_left ..)).trans (Nat.le_add_right ..)
    · exact ((Template.Mix.narrow T k z C hv).trans (Nat.le_add_right ..)).trans (Nat.le_add_right ..)
  exact ⟨⟨L.out, v, labels, count, narrow, final⟩⟩

end Unification.OmegaNetworks.BatchDescent.Restore
end

/-! # Closing the uniform reset bounds -/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Restore
open Assembly Packing Phase Phase.Case
variable {F : Type} [Field F] [Fintype F]

theorem phase_of_local {Y l Δ t d : ℕ} [NeZero Y] [NeZero l] (P : Rotor F Y l)
    (s : Slice Δ Y l t) {κ : ℝ} (hc : 1 ≤ κ) (cost : (Fintype.card P.E : ℝ) ≤ κ * Y * l)
    (build : ∀ {x y : Wire} {S : Setup F x y} {T : Template F} {R : Budget}
      {w r u K : ℕ} {σ : ℝ} (h : Input S T R w r 1 u u d K σ) (hk : 2 ^ t ≤ K),
      Nonempty (LocalPrint h s hk P hc cost)) :
    ∃ K, 0 < K ∧ Phase F Δ 3 d 2 1 K (2 * resetWidth κ l) (2 * resetWidth κ l) := by
  have hw : Short (width (Δ:=Δ) (t:=t) (d:=d) P) :=
    ((summaryWidth Δ d).add (headerWidth_bound P Δ t d)).add (printWidth_bound P Δ t d)
  have hm : Cost (total (Δ:=Δ) (t:=t) (d:=d) P) :=
    ((summaryCost Δ t d).add (printCost_bound P Δ t d (headerCost_bound P Δ t d))).add
      (applyCost_bound (child_bound P Δ t d))
  refine rule_of_bounds P s hc cost d (short_const 14) hw hm ?_
  intro x y S T R w r u K σ h hk hd
  obtain ⟨out⟩ := build h hk
  exact out.write hd

end Unification.OmegaNetworks.BatchDescent.Restore
end

/-!
# A controlled degree reset over a finite field

The elected layout supplies both the local tensor description and
the graph header. The two resulting gates work on every input
branch of the phase with the same cost bounds.
-/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Restore
open Assembly Packing Coloring
open scoped Classical

variable {F : Type} [Field F] [Fintype F] {x y : Wire} {Y l : ℕ} [NeZero Y] [NeZero l]
  {S : Setup F x y} {T : Template F} {u Δ t : ℕ} {R : Budget} {w r d K : ℕ} {σ κ : ℝ}
  (h : Phase.Input S T R w r 1 u u d K σ)
  (s : Slice Δ Y l t) (hk : 2 ^ t ≤ K)
  (P : Rotor F Y l) (hc : 1 ≤ κ) (cost : (Fintype.card P.E : ℝ) ≤ κ * Y * l)

theorem choose_layout : Nonempty (LocalPrint h s hk P hc cost) := by
  have enough (i : (frame S T u Δ R).state) : (poll h s hk i).Room P (fits h s hk i P hc cost)
      (next P S T u Δ t R (T.scheme.h - r)).scheme := room h s hk i P hc cost
  let A : selection h s hk P hc cost := History.Reset.Setup.select
    (poll h s hk) P (fun i => fits h s hk i P hc cost) (board h s hk)
    (book S T u t R) (meter S t R) (Nat.sub_le T.scheme.h r) enough
  exact ⟨arrange A⟩

end Unification.OmegaNetworks.BatchDescent.Restore

namespace Unification.OmegaNetworks.BatchDescent
open Restore Packing

theorem resetRule (F : Type) [Field F] [Fintype F] : ResetRule F := by
  intro y w Δ P κ hw hΔ hy hc hcost
  let _ : NeZero w := ⟨hw.ne'⟩
  have cost : (Fintype.card P.E : ℝ) ≤ κ * (2 ^ y : ℕ) * w := by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hcost
  obtain ⟨t, s⟩ := exists_slice Δ (2 ^ y) w hy hΔ
  refine ⟨2, fun d => phase_of_local P s hc cost ?_⟩
  intro x y S T R w r u K σ h hk
  exact choose_layout h s hk P hc cost

end Unification.OmegaNetworks.BatchDescent
end
