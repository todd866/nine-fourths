-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local tensor and price definitions.
import Unification.OmegaNetworks.PriceShipment

open Unification.OmegaNetworks.Compression.Rounds

/-! # A single path through the full and short trees of a tether -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Packing.Tether.Plan
open Finset
open scoped Classical

variable {V G I : Type} {r s w : ℕ} {sw : Detour.Switch (End V r s) w}
    (P : Plan sw G I)

abbrev length (w s : ℕ) := Detour.steps w + Nat.clog 2 s

def walk (i : I) (k : ℕ) :=
  if k < Detour.steps w then (P.group i, sw.path (P.ok i) k)
  else P.climb (k - Detour.steps w) i

theorem low (i : I) {k : ℕ} (h : k ≤ Detour.steps w) :
    P.walk i k = (P.group i, sw.path (P.ok i) k) := by
  unfold walk
  rcases h.eq_or_lt with rfl|hk
  · simp [climb]
  · exact ite_eq_left hk

theorem high (i : I) (k : ℕ) : P.walk i (Detour.steps w + k) = P.climb k i := by
  simp [walk]

@[simp] theorem walk_first (i : I) : P.walk i 0 = P.terminal i := by
  rw [low _ _ (Nat.zero_le _), Detour.Switch.path_zero]; rfl

@[simp] theorem walk_last (i : I) : P.walk i (length w s) = P.frozen i := by
  unfold length
  rw [high, climb, Tree.climb_top]; rfl

theorem walk_step (i : I) (k : Fin (length w s)) :
    (P.walk i k.val, P.walk i (k.val + 1)) =
      P.supply ((finSumFinEquiv.symm k).map (fun t => (t, i)) (fun t => (t, i))) := by
  obtain ⟨t, rfl⟩ := finSumFinEquiv.surjective k
  rw [Equiv.symm_apply_apply]
  rcases t with t|t
  · change (P.walk i t.val, P.walk i (t.val + 1)) = P.cold (t, i)
    rw [low _ _ t.isLt.le, low _ _ t.isLt]; rfl
  · change (P.walk i (Detour.steps w + t.val), P.walk i (Detour.steps w + t.val + 1)) = P.hot (t, i)
    rw [Nat.add_assoc, high, high]; rfl

theorem walk_simple (i : I) {k l : ℕ} (hk : k ≤ length w s) (hl : l ≤ length w s)
    (he : P.walk i k = P.walk i l) : k = l := by
  have cold {j q : ℕ} (hj : j ≤ Detour.steps w) (hq : q ≤ Detour.steps w)
      (h : P.walk i j = P.walk i q) : j = q := by
    rw [low _ _ hj, low _ _ hq] at h
    have e := (Prod.mk.inj h).2
    apply sw.path_inj _ hj hq _ e
    have ho := congrArg Detour.owner e
    rw [sw.path_owner, sw.path_owner] at ho
    cases a : Detour.Switch.side w j <;> cases b : Detour.Switch.side w q <;> simp_all
  have tip {j q : ℕ} (hj : j < Detour.steps w) (hq : Detour.steps w ≤ q)
      (h : P.walk i j = P.walk i q) : False := by
    have ho := congrArg (fun t => Detour.owner t.2) h
    simp only [walk, ite_eq_left hj, ite_eq_right hq.not_gt, climb, sw.path_owner] at ho
    cases e : Detour.Switch.side w j
    · simp [e, Detour.owner] at ho
    · have hu : P.walk i q = P.walk i (Detour.steps w) := by
        rw [walk, ite_eq_right hq.not_gt, low _ _ le_rfl, sw.path_last]
        unfold climb
        have ht : (Sum.inr (P.src i, Tree.tip (P.pin i)) : End V r s) =
            .inr (P.src i, Tree.climb (P.pin i) (q - Detour.steps w)) := by
          simpa [e, Detour.owner] using ho
        rw [ht]
      exact hj.ne (cold hj.le le_rfl (h.trans hu))
  by_cases a : k < Detour.steps w <;> by_cases b : l < Detour.steps w
  · exact cold a.le b.le he
  · exact (tip a (by omega) he).elim
  · exact (tip b (by omega) he.symm).elim
  · simp only [walk, ite_eq_right a, ite_eq_right b, climb, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, true_and] at he
    unfold length at hk hl
    have eq := congrArg Fin.val (Tree.climb_injective (P.pin i)
      (a₁ := ⟨k - Detour.steps w, by omega⟩) (a₂ := ⟨l - Detour.steps w, by omega⟩) he)
    change k - Detour.steps w = l - Detour.steps w at eq
    omega

end Unification.OmegaNetworks.Compression.Packing.Tether.Plan
end

/-!
# The directed layout of the restored network

Input tethers run from core to border and output tethers run in
reverse. This preserves direction at every surviving port.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Packing.HostNet.Restore
open Assembly.Restore Finset
open scoped Classical

variable {F T : Type} [Fintype T] {a b x y : Wire} {h u D r s : ℕ}
  {L : Fringe x y T} {G : HostNet F L h u} (A : G.Restore D r s)
  (B : Border F T a b x y) (he : L.tensor = B.tensor)

local notation "H" => B.attach G.diagram
local notation "n" => Tether.Plan.length (Tether.width D r s) s

private theorem length_pos : 0 < n := by unfold Tether.Plan.length Detour.steps; omega

def travel (i : slots x ⊕ slots y) (j : ℕ) :=
  A.plan.walk i (if i.isRight then n - j else j)

private theorem travel_start (i : slots x ⊕ slots y) (he : L.tensor = B.tensor) :
    A.travel i 0 = A.owner ((H).source (.inr i)) := by
  cases i with
  | inl i => exact A.plan.walk_first _
  | inr j =>
    change A.plan.walk (.inr j) n = A.toFrozen (B.tensor (.inr j))
    rw [Tether.Plan.walk_last, A.frozen_eq, he]

private theorem travel_last (i : slots x ⊕ slots y) (he : L.tensor = B.tensor) :
    A.travel i n = A.owner ((H).target (.inr i)) := by
  cases i with
  | inl i =>
    change A.plan.walk (.inl i) n = A.toFrozen (B.tensor (.inl i))
    rw [Tether.Plan.walk_last, A.frozen_eq, he]
  | inr j =>
    change A.plan.walk (.inr j) (n - n) = A.plan.terminal (.inr j)
    rw [Nat.sub_self, Tether.Plan.walk_first]

def route : Chain H (Cell h × A.Space) where
  owner := A.owner
  turns := Sum.elim (fun _ => 0) (fun _ => n - 1)
  node := Sum.elim (fun e i => if i = 0 then (A.oldCore e).1 else (A.oldCore e).2) A.travel
  start
    | .inl _ => rfl
    | .inr i => A.travel_start B i he
  finish
    | .inl _ => rfl
    | .inr i => by
      change A.travel i (n - 1 + 1) = _
      rw [Nat.sub_add_cancel length_pos]
      exact A.travel_last B i he

local notation "C" => A.route B he

private def index (i : slots x ⊕ slots y) : Fin (n - 1 + 1) ≃ Fin n :=
  (finCongr (Nat.sub_add_cancel length_pos)).trans (if i.isRight then Fin.revPerm else .refl _)

private def into : (C).Edge → A.Wires
  | ⟨.inl e, _⟩ => .inr e
  | ⟨.inr i, j⟩ =>
    .inl ((finSumFinEquiv.symm (index i j)).map (fun k => (k, i)) (fun k => (k, i)))

private def pick : A.Wires → (C).Edge
  | .inr e => ⟨.inl e, ⟨0, Nat.zero_lt_succ _⟩⟩
  | .inl (.inl (j, i)) => ⟨.inr i, (index i).symm (finSumFinEquiv (.inl j))⟩
  | .inl (.inr (j, i)) => ⟨.inr i, (index i).symm (finSumFinEquiv (.inr j))⟩

def arrows : (C).Edge ≃ A.Wires where
  toFun := A.into B he
  invFun := A.pick B he
  left_inv := by
    rintro ⟨e|i, j⟩
    · have hz : (j : Fin 1) = 0 := Fin.eq_zero j
      cases hz; rfl
    · obtain ⟨k, hk⟩ := ((index (D := D) (r := r) (s := s) i).symm).surjective j
      subst j
      obtain ⟨k, rfl⟩ := finSumFinEquiv.surjective k
      cases k <;> simp [pick, into]
  right_inv := by rintro ((⟨k, i⟩|⟨k, i⟩)|e) <;> simp [pick, into]

theorem links (e : (C).Edge) :
    ((C).src (.inr e), (C).dst (.inr e)) = A.supply (A.arrows B he e) ∨
    ((C).src (.inr e), (C).dst (.inr e)) = (A.supply (A.arrows B he e)).swap := by
  rcases e with ⟨e|i, k⟩
  · have hz : (k : Fin 1) = 0 := Fin.eq_zero k
    cases hz; exact .inl rfl
  · let j : Fin n := index i k
    let g := A.plan.supply ((finSumFinEquiv.symm j).map (fun k => (k, i)) (fun k => (k, i)))
    have eq : g = (A.plan.walk i j.val, A.plan.walk i (j.val + 1)) := (A.plan.walk_step i j).symm
    change (A.travel i k.val, A.travel i (k.val + 1)) = g ∨
      (A.travel i k.val, A.travel i (k.val + 1)) = g.swap
    rw [eq]
    cases i with
    | inl i => exact .inl rfl
    | inr i =>
      right
      have hk : k.val < n - 1 + 1 := k.isLt
      have hp : 0 < n := length_pos
      have eqj : j.val = n - (k.val + 1) := rfl
      change (A.plan.walk _ (n - k.val), A.plan.walk _ (n - (k.val + 1))) =
        (A.plan.walk _ (j.val + 1), A.plan.walk _ j.val)
      rw [eqj, show n - (k.val + 1) + 1 = n - k.val by omega]

theorem simple (hc : ∀ e, (A.oldCore e).1 ≠ (A.oldCore e).2)
    {e : (H).E} {i j : ℕ} (hi : i ≤ (C).turns e + 1) (hj : j ≤ (C).turns e + 1)
    (hij : (C).node e i = (C).node e j) : i = j := by
  cases e with
  | inl e =>
    change i ≤ 1 at hi
    change j ≤ 1 at hj
    interval_cases i <;> interval_cases j <;> first | rfl | exact (hc e hij).elim | exact (hc e hij.symm).elim
  | inr t =>
    change i ≤ n - 1 + 1 at hi
    change j ≤ n - 1 + 1 at hj
    rw [Nat.sub_add_cancel length_pos] at hi hj
    change A.travel t i = A.travel t j at hij
    unfold travel at hij
    split_ifs at hij
    · have := A.plan.walk_simple t (Nat.sub_le _ _) (Nat.sub_le _ _) hij
      omega
    · exact A.plan.walk_simple t hi hj hij

end Unification.OmegaNetworks.Compression.Packing.HostNet.Restore
end

/-! # All charge estimates for the directed restoration -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Packing.HostNet.Restore
open Assembly.Restore Finset
open scoped Classical

variable {F T : Type} [Field F] [Fintype T] {a b x y : Wire} {h u D r s : ℕ}
  {L : Fringe x y T} {G : HostNet F L h u} (A : G.Restore D r s)
  (B : Border F T a b x y) (he : L.tensor = B.tensor)
  (cap : ∀ t, ((B.attach G.diagram).arity (.inr t) : ℝ) ≤ L.charge t)

local notation "H" => B.attach G.diagram
local notation "C" => A.route B he

theorem route_support (e : (C).graph.E) :
    ((C).graph.target e).1 = ((C).graph.source e).1 ∧
      ((C).graph.target e).2 ∈ A.adj ((C).graph.source e).2 := by
  let P (z : (Cell h × A.Space) × (Cell h × A.Space)) :=
    z.2.1 = z.1.1 ∧ z.2.2 ∈ A.adj z.1.2
  change P ((C).src (.inr e), (C).dst (.inr e))
  have l := A.support (A.arrows B he e)
  rcases A.links B he e with hh|hh <;> rw [hh]
  · exact ⟨l.1.symm, l.2⟩
  · exact ⟨l.1, Tether.adj_symm _ _ G.cs _ _ l.2⟩

theorem route_loopless (hl : ∀ e, G.src e ≠ G.dst e) (e : (C).graph.E) :
    (C).graph.source e ≠ (C).graph.target e := by
  have hc (e : G.diagram.E) : (A.oldCore e).1 ≠ (A.oldCore e).2 := by
    intro hp
    have h := A.core_injective hp
    rw [G.units.left, G.units.right] at h
    exact hl _ (congrArg Prod.fst h)
  intro hh
  exact Nat.ne_of_lt (Nat.lt_succ_self _) (A.simple B he hc e.2.isLt.le e.2.isLt hh)

theorem route_arity (v : Cell h × A.Space) :
    (C).graph.arity v = exterior H A.owner v + Packing.degree A.supply v := by
  let pair := fun e : (C).Edge => ((C).src (.inr e), (C).dst (.inr e))
  have eq : Packing.degree pair v = Packing.degree A.supply v := by
    simp only [degree_sum]
    apply Fintype.sum_equiv (A.arrows B he)
    intro e
    unfold pair
    rcases A.links B he e with he|he <;> rw [he]
    exact Nat.add_comm _ _
  have push_id {X : Type} [Fintype X] (l : X → ℝ) (x : X) : push id l x = l x := by simp [push]
  have hh := site_arity (C).graph id v
  rw [push_id] at hh
  change ((C).graph.arity v : ℝ) = (exterior H A.owner v : ℝ) + Packing.degree pair v at hh
  rw [eq] at hh
  exact_mod_cast hh

abbrev board : Rounds.Board F a b h where
  V := A.Space
  diagram := (C).graph
  place := Prod.swap
  one := Prod.swap_injective
  adj := A.adj
  sym := Tether.adj_symm A.sw G.C G.cs
  edge := A.route_support B he
  charge := A.charge
  cover v := by
    rw [A.route_arity B he, Nat.cast_add]
    exact add_le_add_left (A.exterior_covers B cap v) _

end Unification.OmegaNetworks.Compression.Packing.HostNet.Restore
end

/-! # Anchors of the core, contact trees and splitting trees -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Packing.HostNet.Restore
open Assembly.Restore
open scoped Classical

variable {F T : Type} [Fintype T] {a b x y : Wire} {h u D r s : ℕ}
  {L : Fringe x y T} {G : HostNet F L h u} (A : G.Restore D r s)
  (B : Border F T a b x y) (he : L.tensor = B.tensor)

local notation "H" => B.attach G.diagram
local notation "C" => A.route B he

def root (v : Cell h × A.Space) : Cell h × A.Space :=
  (v.1, (Detour.owner v.2).elim Tether.core (fun p => Tether.member p.1))

omit [Fintype T] in
theorem root_owner (v : G.diagram.V ⊕ T) : A.root (A.owner v) = A.owner v := by cases v <;> rfl

omit [Fintype T] in
theorem owner_inj (hp : Function.Injective G.units.place) : Function.Injective A.owner := by
  rintro (v|t) (w|z) e
  · exact congrArg Sum.inl (hp (A.core_injective e))
  · cases (congrArg Prod.snd e)
  · cases (congrArg Prod.snd e)
  · exact congrArg Sum.inr (A.frozen_injective e)

omit [Fintype T] in
theorem root_walk (i : slots x ⊕ slots y) (k : ℕ) :
    A.root (A.plan.walk i k) = A.plan.terminal i ∨ A.root (A.plan.walk i k) = A.plan.frozen i := by
  unfold Tether.Plan.walk
  split
  · unfold root
    simp only [Detour.Switch.path_owner]
    split <;> first | exact .inl rfl | exact .inr rfl
  · exact .inr rfl

omit [Fintype T] in
theorem travel_eq {i j : slots x ⊕ slots y} (hi : i.isRight = j.isRight)
    (hc : portEnd G.diagram i = portEnd G.diagram j) (ht : L.tensor i = L.tensor j) :
    A.travel i = A.travel j := by
  have hf : G.far i = G.far j := congrArg G.units.place hc
  have hp := (A.outlet i j ht).mpr hf
  funext k
  simp only [travel, hi, Tether.Plan.walk, Tether.Plan.climb, plan, ht, hf, hp]

theorem agree (e e' : (H).E) (hv : (H).source e = (H).source e')
    (hw : (H).target e = (H).target e') :
    (C).turns e = (C).turns e' ∧ (C).node e = (C).node e' := by
  rcases e with e|i|j <;> rcases e' with e'|i'|j' <;>
    try (first | exact (Sum.inl_ne_inr hv).elim | exact (Sum.inr_ne_inl hv).elim |
      exact (Sum.inl_ne_inr hw).elim | exact (Sum.inr_ne_inl hw).elim)
  · have es : G.diagram.source e = G.diagram.source e' := Sum.inl.inj hv
    have et : G.diagram.target e = G.diagram.target e' := Sum.inl.inj hw
    exact ⟨rfl, by simp [route, oldCore, es, et]⟩
  · refine ⟨rfl, A.travel_eq (i := .inl i) (j := .inl i') rfl (Sum.inl.inj hv) ?_⟩
    rw [he]; exact Sum.inr.inj hw
  · refine ⟨rfl, A.travel_eq (i := .inr j) (j := .inr j') rfl (Sum.inl.inj hw) ?_⟩
    rw [he]; exact Sum.inr.inj hv

def frame (hp : Function.Injective G.units.place) (hl : ∀ e, G.src e ≠ G.dst e) : (C).Frame where
  root := A.root
  one := A.owner_inj hp
  fix := A.root_owner
  agrees := A.agree B he
  simple := by
    intro e i j hi hj hij
    refine A.simple B he ?_ hi hj hij
    intro e he
    have hh := A.core_injective he
    rw [G.units.left, G.units.right] at hh
    exact hl _ (congrArg Prod.fst hh)
  atJoint := by
    rintro ⟨e|q, j⟩
    · exact Fin.elim0 j
    · let k := if q.isRight then Tether.Plan.length (Tether.width D r s) s - (j.val + 1) else j.val + 1
      have ht := A.root_walk q k
      rw [A.frozen_eq, he] at ht
      cases q
      · exact ht
      · exact ht.symm

end Unification.OmegaNetworks.Compression.Packing.HostNet.Restore
end

/-!
# Local names for the tether switch

A location splits into its old host and a suffix of bounded size.
Number the switch pins using the channel leading to the remote host
and its suffix. No ordering of the long host addresses is involved.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly
open Packing Coloring Finset
open History.Reset
open scoped Classical

def Template.Encodes.fullChart {F T : Type} [Field F] [Fintype T] {x y : Wire}
    {L : Fringe x y T} {u : ℕ} {D : Template F} {G : HostNet F L D.scheme.h u}
    {r : D.format.obj} (p : D.Encodes r G) (full : D.full = true) : Chart G.N D.scheme.d :=
  chart p.post.nav fun v w he => by
    have hm : w ∈ D.adj G v := by simpa [Template.adj, full] using he
    obtain ⟨i, hi, _⟩ := (p.edge v w).mp hm
    exact ⟨i, p.post.host.injective ((p.host_nav v i).trans hi)⟩

namespace Restore
variable {V V' : Type} {r s w d m D : ℕ}

def ends : Tether.End V r s ≃ V × Tether.End Unit r s where
  toFun
    | .inl v => (v, .inl ())
    | .inr ((v, i), p) => (v, .inr (((), i), p))
  invFun
    | (v, .inl _) => .inl v
    | (v, .inr ((_, i), p)) => .inr ((v, i), p)
  left_inv := by rintro (v|⟨⟨v, i⟩, p⟩) <;> rfl
  right_inv := by rintro ⟨v, _|⟨⟨_, i⟩, p⟩⟩ <;> rfl

def cells : Tether.Host V r s w ≃ V × Tether.Host Unit r s w where
  toFun
    | .inl x => ((ends x).1, .inl (ends x).2)
    | .inr (x, i) => ((ends x).1, .inr ((ends x).2, i))
  invFun
    | (v, .inl x) => .inl (ends.symm (v, x))
    | (v, .inr (x, i)) => .inr (ends.symm (v, x), i)
  left_inv := by rintro (x|⟨x, i⟩) <;> simp
  right_inv := by rintro ⟨v, x|⟨x, i⟩⟩ <;> simp

def bits (r s w : ℕ) := Nat.clog 2 (Fintype.card (Tether.Host Unit r s w))

def suffix (r s w : ℕ) : Tether.Host Unit r s w ↪ B (bits r s w) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin]; exact Nat.le_pow_clog (by decide) _))

def host (e : V ↪ B m) (r s w : ℕ) : Tether.Host V r s w ↪ B (m + bits r s w) :=
  cells.toEmbedding.trans ((e.prodMap (suffix r s w)).trans (Match.rowIndex _ _).symm.toEmbedding)

theorem host_parts (e : V ↪ B m) (x : Tether.Host V r s w) :
    Match.rowIndex _ _ (host e r s w x) = (e (cells x).1, suffix r s w (cells x).2) :=
  (Match.rowIndex _ _).apply_symm_apply _

theorem near_iff (N : V → Finset V) (x y : Tether.End V r s) :
    y ∈ Tether.near N r s x ↔ (ends y).1 ∈ N (ends x).1 ∧ (ends y).2.isLeft ≠ (ends x).2.isLeft := by
  rcases x with v | ⟨⟨v, i⟩, k⟩ <;> rcases y with u | ⟨⟨u, j⟩, l⟩ <;> simp [Tether.near, ends]

variable {N : V → Finset V} (H : Chart N d)

def pinKey (x : Tether.End V r s) :
    ↥(Tether.near N r s x) ↪ Option (B d) × Tether.End Unit r s where
  toFun y := (H.label (ends x).1 (ends y.val).1, (ends y.val).2)
  inj' p q eq := by
    obtain ⟨hl, hp⟩ := Prod.mk.inj eq
    exact Subtype.ext (ends.injective (Prod.ext (H.inj _ (mem_insert_of_mem ((near_iff ..).mp p.property).1)
      (mem_insert_of_mem ((near_iff ..).mp q.property).1) hl) hp))

def pins (hd : ∀ v, (N v).card ≤ D) (x : Tether.End V r s) :
    ↥(Tether.near N r s x) ↪ Fin (Tether.width D r s) :=
  rank (pinKey H x) (by simpa using Tether.near_card N D hd x)

variable {N' : V' → Finset V'} (K : Chart N' d)
  {x : Tether.End V r s} {x' : Tether.End V' r s}

private theorem pin_maps (hs : H.Maps K (ends x).1 (ends x').1) (he : (ends x).2 = (ends x').2)
    (y : ↥(Tether.near N r s x)) :
    ∃ y' : ↥(Tether.near N' r s x'), pinKey H x y = pinKey K x' y' := by
  obtain ⟨hy, hc⟩ := (near_iff ..).mp y.property
  obtain ⟨v, hv, hk⟩ := hs _ hy
  let z := ends.symm (v, (ends y.val).2)
  have hz : ends z = (v, (ends y.val).2) := ends.apply_symm_apply _
  refine ⟨⟨z, (near_iff ..).mpr ?_⟩, ?_⟩
  · rw [hz, ←he]; exact ⟨hv, hc⟩
  · change (_, _) = (K.label _ (ends z).1, (ends z).2)
    rw [hz, hk]

theorem pins_eq (hd : ∀ v, (N v).card ≤ D) (hd' : ∀ v, (N' v).card ≤ D)
    (hs : H.Maps K (ends x).1 (ends x').1) (hs' : K.Maps H (ends x').1 (ends x).1)
    (he : (ends x).2 = (ends x').2)
    (y : ↥(Tether.near N r s x)) (y' : ↥(Tether.near N' r s x'))
    (hk : pinKey H x y = pinKey K x' y') : pins H hd x y = pins K hd' x' y' :=
  rank_eq (pin_maps H K hs he) (pin_maps K H hs' he.symm) hk

end Restore
end Unification.OmegaNetworks.Compression.Assembly
end

/-! # Transport of restored adjacency between matching neighborhoods -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Restore
open Packing Coloring History.Reset Finset
open scoped Classical

variable {V V' : Type} {r s d D : ℕ} {N : V → Finset V}
local notation "W" => Tether.width D r s

def sw (H : Chart N d) (hn : ∀ v u, u ∈ N v → v ∈ N u) (hd : ∀ v, (N v).card ≤ D) :
    Detour.Switch (Tether.End V r s) W :=
  ⟨Tether.near N r s, Tether.near_symm N hn, pins H hd⟩

theorem sw_eq {F T : Type} {a b : Wire} {h u : ℕ} {L : Fringe a b T}
    {G : HostNet F L h u} (H : Chart G.N d) (A : G.Restore D r s) (hpin : A.pins = pins H A.degree) :
    A.sw = sw H G.ns A.degree := by
  unfold HostNet.Restore.sw sw
  rw [hpin]

variable [Fintype V] (C : V → Finset V) (q : Detour.Switch (Tether.End V r s) (Tether.width D r s))

private def branch : Tether.End V r s → Tether.End V r s → Prop
  | .inl v, .inl w => w ∈ C v
  | .inr (i, p), .inr (j, t) => i = j ∧ t ∈ Tree.adj p
  | _, _ => False

private def linked : Tether.Host V r s W → Tether.Host V r s W → Prop
  | .inl x, .inl y => branch C x y
  | .inl x, .inr (y, t) => x = y ∧ t = Tree.root W
  | .inr (x, p), .inl y => x = y ∧ p = Tree.root W
  | .inr (x, p), .inr (y, t) => (x = y ∧ t ∈ Tree.adj p) ∨ ∃ h : y ∈ q.near x,
      Tree.tip (q.pin x ⟨y, h⟩) = p ∧ Tree.tip (q.pin y ⟨x, q.sym _ _ h⟩) = t

private theorem linked_iff (x y : Tether.Host V r s W) :
    y ∈ Tether.adj q C x ↔ linked C q x y := by
  rcases x with x|⟨x, p⟩ <;> rcases y with y|⟨y, t⟩
  · rcases x with x|⟨x, i⟩ <;> rcases y with y|⟨y, j⟩ <;>
      simp [Tether.adj, linked, branch]
    · change Sum.inl y ∈ (C x).image Sum.inl ↔ _
      simp
    · change Sum.inr (y, j) ∉ (C x).image Sum.inl
      simp
    · change Sum.inl y ∉ (Tree.adj i).image (fun k => Sum.inr (x, k))
      simp
    · change Sum.inr (y, j) ∈ (Tree.adj i).image (fun k => Sum.inr (x, k)) ↔ _
      simp [and_comm]
  · simp [Tether.adj, linked, eq_comm]
  · by_cases hp : p = Tree.root W <;> simp [Tether.adj, Detour.Switch.adj, hp, linked, eq_comm]
  · by_cases hp : p = Tree.root W <;> simp [Tether.adj, Detour.Switch.adj, hp, linked]
    all_goals
      refine or_congr (by tauto) ?_
      let : DecidableEq (Tether.End V r s) := Classical.typeDecidableEq _
      exact mem_filter_univ _

variable {C} (H : Chart N d) (hn : ∀ v u, u ∈ N v → v ∈ N u) (hd : ∀ v, (N v).card ≤ D)

/-- All restored neighbors project to the previous closed one-neighborhood. -/
theorem project (hc : ∀ v, C v ⊆ N v) {x y : Tether.Host V r s W}
    (h : y ∈ Tether.adj (sw H hn hd) C x) :
    (cells y).1 ∈ insert (cells x).1 (N (cells x).1) := by
  rw [linked_iff] at h
  rcases x with x|⟨x, p⟩ <;> rcases y with y|⟨y, t⟩
  · rcases x with v|⟨⟨v, i⟩, p⟩ <;> rcases y with u|⟨⟨u, j⟩, t⟩
    · exact mem_insert_of_mem (hc v h)
    · exact h.elim
    · exact h.elim
    · exact mem_insert.mpr (.inl (congrArg (fun z : V × Fin r => z.1) h.1.symm))
  · rw [h.1]; exact mem_insert_self _ _
  · rw [h.1]; exact mem_insert_self _ _
  · rcases h with ⟨rfl, _⟩|⟨hy, _⟩
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem ((near_iff N x y).mp hy).1

variable [Fintype V'] {N' C' : V' → Finset V'} (K : Chart N' d)
  (hn' : ∀ v u, u ∈ N' v → v ∈ N' u) (hd' : ∀ v, (N' v).card ≤ D)

structure LocalPair (v u : V) (v' u' : V') : Prop where
  same : v = u ↔ v' = u'
  full : u ∈ N v ↔ u' ∈ N' v'
  label : H.label v u = K.label v' u'
  forth : H.Maps K v v'
  back : K.Maps H v' v

omit [Fintype V] [Fintype V'] in
theorem LocalPair.pin {v u : V} {v' u' : V'} (h : LocalPair H K v u v' u')
    (x y : Tether.End Unit r s)
    (e : ends.symm (u, y) ∈ Tether.near N r s (ends.symm (v, x)))
    (e' : ends.symm (u', y) ∈ Tether.near N' r s (ends.symm (v', x))) :
    pins H hd _ ⟨_, e⟩ = pins K hd' _ ⟨_, e'⟩ := by
  apply pins_eq
  · simpa using h.forth
  · simpa using h.back
  · simp
  · change (H.label _ _, _) = (K.label _ _, _)
    simp [h.label]

theorem links_eq {v u : V} {v' u' : V'} (h : LocalPair H K v u v' u')
    (h' : LocalPair H K u v u' v') (hc : u ∈ C v ↔ u' ∈ C' v')
    (x y : Tether.Host Unit r s W) :
    cells.symm (u, y) ∈ Tether.adj (sw H hn hd) C (cells.symm (v, x)) ↔
      cells.symm (u', y) ∈ Tether.adj (sw K hn' hd') C' (cells.symm (v', x)) := by
  have heq (i j : Tether.End Unit r s) :
      ends.symm (v, i) = ends.symm (u, j) ↔ ends.symm (v', i) = ends.symm (u', j) := by
    simp [h.same]
  rw [linked_iff, linked_iff]
  rcases x with x|⟨x, p⟩ <;> rcases y with y|⟨y, t⟩
  · rcases x with _|⟨⟨_, i⟩, p⟩ <;> rcases y with _|⟨⟨_, j⟩, t⟩ <;>
      simp [cells, ends, linked, branch, h.same, hc]
  · exact and_congr (heq x y) Iff.rfl
  · exact and_congr (heq x y) Iff.rfl
  · refine or_congr (and_congr (heq x y) Iff.rfl) ?_
    have hm : ends.symm (u, y) ∈ Tether.near N r s (ends.symm (v, x)) ↔
        ends.symm (u', y) ∈ Tether.near N' r s (ends.symm (v', x)) := by simp [near_iff, h.full]
    constructor
    · rintro ⟨e, l, r⟩
      refine ⟨hm.mp e, ?_, ?_⟩
      · exact (congrArg Tree.tip (h.pin H hd K hd' x y e _)).symm.trans l
      · exact (congrArg Tree.tip (h'.pin H hd K hd' y x _ _)).symm.trans r
    · rintro ⟨e, l, r⟩
      refine ⟨hm.mpr e, ?_, ?_⟩
      · exact (congrArg Tree.tip (h.pin H hd K hd' x y _ e)).trans l
      · exact (congrArg Tree.tip (h'.pin H hd K hd' y x _ _)).trans r

end Unification.OmegaNetworks.Compression.Assembly.Restore
end

/-! # The base and short address of a moving tether -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Restore
open Packing History.Reset

variable {V I U : Type} {r s w : ℕ} {q : Detour.Switch (Tether.End V r s) w}
  (P : Tether.Plan q U I)

private def front (i : I) := q.pin (.inl (P.dst i)) ⟨_, P.ok i⟩
private def back (i : I) := q.pin (.inr (P.src i, Tree.tip (P.pin i))) ⟨_, q.sym _ _ (P.ok i)⟩

private def arm (x : Tether.End V r s) (p : Fin w) (k : ℕ) : Tether.Host V r s w :=
  if k ≤ Nat.clog 2 w then .inr (x, Tree.climb p k) else .inl x

private theorem arm_cells (x : Tether.End V r s) (p : Fin w) (k : ℕ) :
    cells (arm x p k) = ((ends x).1, arm (ends x).2 p k) := by
  unfold arm
  split_ifs <;> rfl

private def position (j : Fin r) (x : Fin s) (p p' : Fin w) (k : ℕ) :
    Tether.Host Unit r s w :=
  if k ≤ Nat.clog 2 w + 1 then arm (.inl ()) p (Nat.clog 2 w + 1 - k)
  else if k < Detour.steps w then arm (.inr (((), j), Tree.tip x)) p' (k - (Nat.clog 2 w + 2))
  else .inl (.inr (((), j), Tree.climb x (k - Detour.steps w)))

private theorem split_walk (i : I) (k : ℕ) :
    cells (P.walk i k).2 =
      ((if k ≤ Nat.clog 2 w + 1 then P.dst i else (P.src i).1),
        position (P.src i).2 (P.pin i) (front P i) (back P i) k) := by
  have hc : q.path (P.ok i) k =
      if k ≤ Nat.clog 2 w + 1 then arm (.inl (P.dst i)) (front P i) (Nat.clog 2 w + 1 - k)
      else arm (.inr (P.src i, Tree.tip (P.pin i))) (back P i) (k - (Nat.clog 2 w + 2)) := rfl
  unfold Tether.Plan.walk position
  by_cases h : k < Detour.steps w
  · simp only [ite_eq_left h, hc]
    split_ifs <;> rw [arm_cells] <;> rfl
  · have hn : ¬k ≤ Nat.clog 2 w + 1 := by unfold Detour.steps at h; omega
    simp only [ite_eq_right h, ite_eq_right hn]
    rfl

variable {F T F' T' : Type} {a b a' b' : Wire} {h u h' u' D d : ℕ}
  {L : Fringe a b T} {L' : Fringe a' b' T'}
  {G : HostNet F L h u} {G' : HostNet F' L' h' u'}
  (A : G.Restore D r s) (A' : G'.Restore D r s)
local notation "W" => Tether.width D r s

theorem travel_base (i : slots a ⊕ slots b) (k : ℕ) :
    (cells (A.travel i k).2).1 =
      if (if i.isRight then Tether.Plan.length W s - k else k) ≤ Nat.clog 2 W + 1
      then A.plan.dst i else (A.plan.src i).1 := by
  unfold HostNet.Restore.travel
  rw [split_walk]

theorem travel_suffix (H : Chart G.N d) (H' : Chart G'.N d)
    (pin : A.pins = pins H A.degree) (pin' : A'.pins = pins H' A'.degree)
    (i : slots a ⊕ slots b) (j : slots a' ⊕ slots b')
    (forward : LocalPair H H' (A.plan.dst i) (A.plan.src i).1 (A'.plan.dst j) (A'.plan.src j).1)
    (reverse : LocalPair H H' (A.plan.src i).1 (A.plan.dst i) (A'.plan.src j).1 (A'.plan.dst j))
    (hs : (A.plan.src i).2 = (A'.plan.src j).2) (hp : A.pin i = A'.pin j)
    (hi : i.isRight = j.isRight) (k : ℕ) :
    (cells (A.travel i k).2).2 = (cells (A'.travel j k).2).2 := by
  let x : Tether.End Unit r s := .inl ()
  let y : Tether.End Unit r s := .inr (((), (A.plan.src i).2), Tree.tip (A.pin i))
  have yh : ends.symm ((A'.plan.src j).1, y) = .inr (A'.plan.src j, Tree.tip (A'.pin j)) := by
    unfold y
    rw [hs, hp]
    rfl
  have e : ends.symm ((A.plan.src i).1, y) ∈ Tether.near G.N r s (ends.symm (A.plan.dst i, x)) := A.plan.ok i
  have e' : ends.symm ((A'.plan.src j).1, y) ∈ Tether.near G'.N r s (ends.symm (A'.plan.dst j, x)) := by
    rw [yh]; exact A'.plan.ok j
  have hf := forward.pin H A.degree H' A'.degree x y e e'
  have hb := reverse.pin H A.degree H' A'.degree y x (Tether.near_symm _ G.ns _ _ e)
    (Tether.near_symm _ G'.ns _ _ e')
  simp only [← pin, ← pin', yh] at hf hb
  change front A.plan i = front A'.plan j at hf
  have hb : back A.plan i = back A'.plan j := by
    let z : Tether.End G'.V r s := .inl (A'.plan.dst j)
    have aux (a b : Tether.End G'.V r s) (h : a = b)
        (e : z ∈ Tether.near G'.N r s a) (e' : z ∈ Tether.near G'.N r s b) :
        A'.pins a ⟨z, e⟩ = A'.pins b ⟨z, e'⟩ := by subst b; rfl
    exact hb.trans (aux _ _ yh _ _)
  have out : A.plan.pin i = A'.plan.pin j := hp
  simp only [HostNet.Restore.travel, split_walk, hi, hs, hf, hb, out]

end Unification.OmegaNetworks.Compression.Assembly.Restore
end

/-!
# Reading the full neighborhood from two-step walks

Equality of addresses is needed only once per host. The block
records see the resulting bits and the short edge masks.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Restore
open Coloring Packing History.Reset
open scoped Classical

abbrev radius (d : ℕ) := (d + 1) * 2
abbrev Equalities (d : ℕ) := Format.vec (radius d) (.vec (radius d) .bit)
abbrev Preview (d : ℕ) := Format.pair (Equalities d) (.vec (radius d) (Group.Flags d))

variable {F : Type} {D : Template F}
local notation "d" => D.scheme.d

def preview (D : Template F) (r : D.format.obj) (v : B D.scheme.m) : (Preview D.scheme.d).obj :=
  let walk := Neighborhood.walks 2 (D.nav r) v
  (fun i j => decide (walk i = walk j), fun i => D.flags r (walk i))

def step {V : Type} {n : ℕ} (f : V → B n → V) (v : V) (j : Option (B n)) := j.elim v (f v)

def address {n : ℕ} (i j : Option (B n)) : B (radius n) :=
  (Neighborhood.path_surjective n 2 (i, j, ())).choose

variable [Field F] {T T' : Type} [Fintype T] [Fintype T'] {x y x' y' : Wire} {u u' : ℕ}
  {L : Fringe x y T} {L' : Fringe x' y' T'} {r r' : D.format.obj}
  {G : HostNet F L D.scheme.h u} {G' : HostNet F L' D.scheme.h u'}
  (p : D.Encodes r G) (p' : D.Encodes r' G') (v : G.V) (v' : G'.V)

def hop := step p.post.nav v

theorem follows (i j : Option (B d)) :
    Neighborhood.walks 2 (D.nav r) (p.post.host v) (address i j) =
      p.post.host (hop p (hop p v i) j) := by
  have ht : Neighborhood.path d 2 (address i j) = (i, j, ()) :=
    (Neighborhood.path_surjective d 2 (i, j, ())).choose_spec
  unfold Neighborhood.walks
  rw [ht]
  cases i <;> cases j <;> simp [Neighborhood.run, hop, step, p.host_nav]

structure Agree : Prop where
  names : ∀ i j k l, hop p (hop p v i) j = hop p (hop p v k) l ↔
    hop p' (hop p' v' i) j = hop p' (hop p' v' k) l
  flags : ∀ i, D.flags r (p.post.host (hop p v i)) = D.flags r' (p'.post.host (hop p' v' i))

theorem agree (h : preview D r (p.post.host v) = preview D r' (p'.post.host v')) :
    Agree p p' v v' := by
  constructor
  · intro i j k l
    have he := congrArg (fun t => t.1 (address i j) (address k l)) h
    simpa only [preview, follows, decide_eq_decide, p.post.host.injective.eq_iff, p'.post.host.injective.eq_iff] using he
  · intro i
    have he := congrArg (fun t => t.2 (address i none)) h
    simp only [preview, follows] at he
    exact he

variable {p p' v v'} (h : Agree p p' v v')

include h in
theorem Agree.symm : Agree p' p v' v := ⟨fun i j k l => (h.names i j k l).symm, fun i => (h.flags i).symm⟩

variable (full : D.full = true)

include full in
private theorem links (p : D.Encodes r G) (v w : G.V) :
    w ∈ G.N v ↔ ∃ j, p.post.nav v j = w ∧ (D.flags r (p.post.host v) j).1 = true := by
  have hh := p.edge v w
  simp only [Template.adj, full, ite_true, ← p.host_nav, p.post.host.injective.eq_iff] at hh
  exact hh

include h in
theorem Agree.code (i j l : Option (B d)) :
    (p.fullChart full).label (hop p v i) (hop p (hop p v j) l) =
      (p'.fullChart full).label (hop p' v' i) (hop p' (hop p' v' j) l) :=
  label_eq (h.names i none j l) (fun z => h.names i (some z) j l)

include h full in
theorem Agree.edge (i j l : Option (B d)) :
    hop p (hop p v j) l ∈ G.N (hop p v i) ↔ hop p' (hop p' v' j) l ∈ G'.N (hop p' v' i) := by
  rw [links full p, links full p', h.flags i]
  exact exists_congr fun k => and_congr_left' (h.names i (some k) j l)

include h in
theorem Agree.maps (i : Option (B d)) :
    (p.fullChart full).Maps (p'.fullChart full) (hop p v i) (hop p' v' i) := by
  intro t ht
  obtain ⟨j, rfl, _⟩ := (links full p _ _).mp ht
  exact ⟨_, (h.edge full i i (some j)).mp ht, h.code full i i (some j)⟩

include h in
theorem Agree.pair (i j : Option (B d)) :
    LocalPair (p.fullChart full) (p'.fullChart full) (hop p v i) (hop p v j) (hop p' v' i) (hop p' v' j) :=
  ⟨h.names i none j none, h.edge full i j none, h.code full i j none, h.maps full i, h.symm.maps full i⟩

include h in
theorem Agree.core (i j : Option (B d)) :
    hop p v j ∈ G.C (hop p v i) ↔ hop p' v' j ∈ G'.C (hop p' v' i) := by
  rw [p.core, p'.core, h.flags i]
  apply exists_congr
  intro k
  rw [← p.host_nav, ← p'.host_nav, p.post.host.injective.eq_iff, p'.post.host.injective.eq_iff]
  exact and_congr_left' (h.names i (some k) j none)

end Unification.OmegaNetworks.Compression.Assembly.Restore
end

/-!
# Assigning canonical slots and outlets

An arbitrary feasible assignment proves the two capacity bounds.
Renumber using the displayed station slots and neighbor indices.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Attachment.Encloses
open Coloring Packing History.Reset
open scoped Classical

variable {F T : Type} [Field F] [Fintype T] {a b x y : Wire} {u N r s : ℕ}
    {L : Fringe x y T} {D : Template F} {A : Attachment D} {raw : A.format.obj}
    {G : HostNet F L D.scheme.h u} {B' : Border F T a b x y} (q : A.Encloses raw G B')
    (e : G.Restore N r s)

abbrev Members (z : G.V × Cell D.scheme.h) := {t // G.park t = z}

def memberKey (z : G.V × Cell D.scheme.h) : Members z ↪ B A.k where
  toFun t := q.slot t
  inj' i j he := Subtype.ext (q.distinct (i.property.trans j.property.symm) he)

omit [Field F] in
include e in
private theorem members_le (z : G.V × Cell D.scheme.h) : Fintype.card (Members z) ≤ r := by
  let f : Members z → Fin r := fun t => e.slot t.val
  have hf : Function.Injective f := fun i j h =>
    Subtype.ext (e.unique (Prod.ext (i.property.trans j.property.symm) h))
  simpa using Fintype.card_le_of_injective f hf

def number (t : T) : Fin r := rank (q.memberKey (G.park t)) (members_le e _) ⟨t, rfl⟩

theorem number_at (t : T) (z : G.V × Cell D.scheme.h) (h : G.park t = z) :
    q.number e t = rank (q.memberKey z) (members_le e z) ⟨t, h⟩ := by subst z; rfl

abbrev Rack (G : HostNet F L D.scheme.h u) (t : T) :=
  {v // ∃ i, L.tensor i = t ∧ (G.far i).1 = v}

omit [Field F] [Fintype T] in
theorem rack_near {t : T} (v : Rack G t) : v.val ∈ G.N (G.park t).1 := by
  obtain ⟨i, hf, he⟩ := v.property
  rw [← he, ← hf]
  exact G.ns _ _ (G.tether i).2.2

abbrev chart := q.core.fullChart q.full

def rackKey (t : T) : Rack G t ↪ Option (B D.scheme.d) where
  toFun v := q.chart.label (G.park t).1 v.val
  inj' i j h := Subtype.ext (q.chart.inj _ (Finset.mem_insert_of_mem (rack_near i))
    (Finset.mem_insert_of_mem (rack_near j)) h)

omit [Field F] [Fintype T] in
include e in
private theorem rack_le (t : T) : Fintype.card (Rack G t) ≤ s := by
  let f : Rack G t → Fin s := fun v => e.pin v.property.choose
  have hf : Function.Injective f := by
    intro v w h
    have hv := v.property.choose_spec
    have hw := w.property.choose_spec
    have he := (e.outlet _ _ (hv.1.trans hw.1.symm)).mp h
    exact Subtype.ext (hv.2.symm.trans ((congrArg Prod.fst he).trans hw.2))
  simpa using Fintype.card_le_of_injective f hf

def pin (i : slots x ⊕ slots y) : Fin s :=
  rank (q.rackKey (L.tensor i)) (rack_le e _) ⟨(G.far i).1, i, rfl, rfl⟩

theorem pin_at (i : slots x ⊕ slots y) (t : T) (h : L.tensor i = t) :
    q.pin e i = rank (q.rackKey t) (rack_le e _) ⟨(G.far i).1, i, h, rfl⟩ := by subst t; rfl

abbrev canonical : G.Restore N r s where
  degree := e.degree
  slot := q.number e
  unique := by
    intro i j h
    obtain ⟨hv, ht⟩ := Prod.mk.inj h
    rw [number_at q e _ _ hv, number_at q e j _ rfl] at ht
    exact congrArg Subtype.val ((rank (q.memberKey _) _).injective ht)
  pin := q.pin e
  outlet := by
    intro i j h
    rw [pin_at q e _ _ h, pin_at q e j _ rfl, (rank (q.rackKey _) _).injective.eq_iff, Subtype.ext_iff]
    have he : (G.far i).2 = (G.far j).2 :=
      (G.tether i).2.1.trans ((congrArg (fun t => (G.park t).2) h).trans (G.tether j).2.1.symm)
    exact ⟨fun k => Prod.ext k he, congrArg Prod.fst⟩
  pins := Restore.pins q.chart e.degree

include q in
theorem place_inj : Function.Injective G.units.place := by
  intro i j h
  apply Sum.inl.inj (β := T)
  apply q.pres.vertex.injective
  rw [q.internal, q.internal, h]

end Unification.OmegaNetworks.Compression.Assembly.Attachment.Encloses
end

/-!
# Template and load codes on a restored board

At a site with ports, round the arity up to the existing positive
floor. This only lowers the charge and makes it computable from the
same record as the tensor.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Restore
open Coloring Packing Finset
open scoped Classical

def amount (u n : ℕ) : ℝ := if n = 0 then 0 else max (n : ℝ) u

theorem amount_ge (u n : ℕ) : (n : ℝ) ≤ amount u n := by
  unfold amount; split <;> simp_all

theorem amount_le (u n : ℕ) {c : ℝ} (hc : (n : ℝ) ≤ c) (hs : c = 0 ∨ (u : ℝ) ≤ c) :
    amount u n ≤ c := by
  by_cases hn : n = 0
  · simpa [amount, hn] using hc
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  exact (ite_eq_right hn).le.trans (max_le hc (hs.resolve_left (ne_of_gt (hp.trans_le hc))))

variable {F : Type} [Field F] (S : Scheme F)

abbrev template (m h u : ℕ) : Template F where
  scheme := Script.scheme S m h
  count := (script S).width
  load j := amount u (∑ s, Script.size ((script S).serial.symm j) s)
  park _ := 0
  past _ := 0
  order := .refl _

variable {S} {T : Type} [Fintype T] {a b x y : Wire} {u N r s m : ℕ}
    {L : Fringe x y T} {D : Template F} {A : Attachment D} {raw : A.format.obj}
    {G : HostNet F L D.scheme.h u} {B' : Border F T a b x y} (q : A.Encloses raw G B')
    (e : G.Restore N r s) (hl : ∀ i, G.src i ≠ G.dst i) (E : Directory e.adj m)

local notation "C" => e.route B' q.tether
local notation "f" => e.frame B' q.tether q.place_inj hl
local notation "U" => template A.scheme m D.scheme.h u

abbrev board : Rounds.Board F a b D.scheme.h where
  V := e.Space
  diagram := (C).graph
  place := Prod.swap
  one := Prod.swap_injective
  adj := e.adj
  sym := Tether.adj_symm e.sw G.C G.cs
  edge := e.route_support B' q.tether
  charge v := amount u ((C).graph.arity v)
  cover _ := amount_ge _ _

def name : Cell D.scheme.h × e.Space ↪ B m × B D.scheme.h × B 0 where
  toFun z := (E.host z.2, cellIndex _ z.1, 0)
  inj' _ _ he := Prod.ext ((cellIndex _).injective (congrArg (fun v => v.2.1) he))
    (E.host.injective (congrArg Prod.fst he))

def dataAt (v : Cell D.scheme.h × e.Space) := (f).encode q.pres (fun i j => E.index i.2 j.2) v

def tape (i : B m) (j : B D.scheme.h) : Script A.scheme :=
  Function.extend (name e E) (dataAt q e hl E) (fun _ => Script.vacant A.scheme) (i, j, 0)

def display : (U).format.obj :=
  let label i j := (script A.scheme).serial (tape q e hl E i j)
  (fun i => (E.nav i, label i), fun i =>
    ((decide (i ∈ Set.range E.host), false), fun j => (E.flags i j, E.flags i j), label i))

theorem tape_at (v : Cell D.scheme.h × e.Space) :
    tape q e hl E (E.host v.2) (cellIndex _ v.1) = dataAt q e hl E v :=
  (name e E).injective.extend_apply _ _ v

theorem show_label (v : (U).scheme.Vtx) :
    (U).scheme.pattern (display q e hl E).1 v = Script.pattern (tape q e hl E v.1 v.2.1) :=
  congrArg (fun i => Script.pattern i) ((script A.scheme).serial.symm_apply_apply _)

def written : Written (f) q.pres (display q e hl E).1 where
  vertex := name e E
  index i j := E.index i.2 j.2
  dir := q.directed
  code v := by
    rw [show_label]
    exact congrArg (fun i => Script.pattern i) (tape_at q e hl E v)
  idle v hv := by
    obtain ⟨i, j, k⟩ := v
    have : k = 0 := Fin.eq_zero k
    subst k
    rw [show_label]
    exact congrArg (fun a => Script.pattern a)
      (Function.extend_apply' (dataAt q e hl E) (fun _ => Script.vacant A.scheme) _ hv)
  nav i b := by
    have hi := e.route_support B' q.tether i
    cases b
    · exact Prod.ext (E.nav_link _ _ hi.2) (Prod.ext (congrArg (cellIndex _) hi.1.symm) rfl)
    · exact Prod.ext (E.nav_link _ _ (Tether.adj_symm _ _ G.cs _ _ hi.2))
        (Prod.ext (congrArg (cellIndex _) hi.1) rfl)

def presents : (U).Presents (display q e hl E) (board (D := D) q e) where
  pres := (written q e hl E).presentation
  host := E.host
  vertex _ := rfl
  directed := (written q e hl E).directed
  live _ := decide_eq_true_iff
  closed := E.closed
  reciprocal := E.reciprocal
  edge := E.marks
  core := E.marks
  load v i := by
    change amount u (∑ j, Script.size ((script A.scheme).serial.symm
      ((script A.scheme).serial (tape q e hl E (E.host v) (cellIndex _ i)))) j) = _
    rw [Equiv.symm_apply_apply, tape_at q e hl E (i, v)]
    have ht {X Y : Type} [Fintype X] (l : X → ℝ) (g : X → Y) (hg : Function.Injective g) (x : X) :
        push g l (g x) = l x := by simp [push, hg.eq_iff]
    have hi := ht (board (D := D) q e).charge (board (D := D) q e).place (board (D := D) q e).one (i, v)
    refine Eq.trans ?_ hi.symm
    let w := written q e hl E
    have hc := Fintype.card_congr (w.seating.pin (i, v))
    simp only [Diagram.Port, Scheme.LocalPin, Fintype.card_sigma, Fintype.card_sum, card_slots, Fintype.card_fin] at hc
    refine congrArg (amount u) (Eq.trans ?_ hc.symm)
    exact sum_congr rfl fun j _ => (w.width _ j).symm

end Unification.OmegaNetworks.Compression.Assembly.Restore
end

/-! # Data at the end of a wire-saving beat -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Restore
open Coloring Packing
open scoped Classical

variable {F : Type} [Field F] {D : Template F}

structure Data (A : Attachment D) (N r s u : ℕ) (a b : Wire) where
  T : Type
  [finite : Fintype T]
  x : Wire
  y : Wire
  L : Fringe x y T
  G : HostNet F L D.scheme.h u
  border : Border F T a b x y
  raw : A.format.obj
  q : A.Encloses raw G border
  allocation : G.Restore N r s
  core : ∀ v, (G.C v).card ≤ 3
  loopless : ∀ i, G.src i ≠ G.dst i

attribute [instance] Data.finite

namespace Data
variable {A : Attachment D} {N r s u : ℕ} {a b : Wire} (X Y : Data A N r s u a b)

abbrev e := X.q.canonical X.allocation
abbrev old := X.border.attach X.G.diagram
abbrev p := X.q.pres
abbrev host := X.q.core.post.host
abbrev route := X.e.route X.border X.q.tether
abbrev f := X.e.frame X.border X.q.tether X.q.place_inj X.loopless
abbrev Space := Cell D.scheme.h × X.e.Space

def location : X.old.V → X.G.V × Cell D.scheme.h := Sum.elim X.G.units.place X.G.park
def seat : X.old.V → B A.k := Sum.elim (fun _ => 0) X.q.slot
def letter (v : X.G.V) (k : Cell D.scheme.h) := X.raw.2 (X.host v) (cellIndex _ k)

theorem vertex (w : X.old.V) : X.p.vertex w =
    (X.host (X.location w).1, cellIndex _ (X.location w).2, X.seat w) := by
  cases w
  · exact (X.q.internal _).trans (Prod.ext rfl (Prod.ext (X.q.core.block _) rfl))
  · exact (X.q.frozen _).trans (Prod.ext rfl (Prod.ext (X.q.core.block _) rfl))

theorem token (w : X.old.V) :
    Chain.Frame.token X.p w = (X.letter (X.location w).1 (X.location w).2, X.seat w) := by
  unfold Chain.Frame.token
  rw [X.vertex]
  rfl

theorem exists_iff (v : X.G.V) (k : Cell D.scheme.h) (j : B A.k) :
    (∃ w, X.location w = (v, k) ∧ X.seat w = j) ↔ A.live (X.letter v k) j = true := by
  have eq := X.q.occupied (X.host v, cellIndex _ k, j)
  change A.live (X.letter v k) j = true ↔ _ at eq
  rw [eq]
  constructor
  · rintro ⟨w, he, hs⟩
    exact ⟨w, by rw [X.vertex, he, hs]⟩
  · rintro ⟨w, hw⟩
    rw [X.vertex] at hw
    obtain ⟨ha, hb⟩ := Prod.mk.inj hw
    exact ⟨w, Prod.ext (X.host.injective ha) ((cellIndex _).injective (Prod.mk.inj hb).1), (Prod.mk.inj hb).2⟩

theorem seat_core (w : X.old.V) : X.seat w = 0 ↔ w.isLeft := by
  cases w
  · exact iff_of_true rfl rfl
  · exact iff_of_false (X.q.positive _) Bool.false_ne_true

theorem map_member {v : X.G.V} {v' : Y.G.V} {k : Cell D.scheme.h}
    (he : X.letter v k = Y.letter v' k) (i : Attachment.Encloses.Members (G := X.G) (v, k)) :
    ∃ j : Attachment.Encloses.Members (G := Y.G) (v', k),
      X.q.memberKey _ i = Y.q.memberKey _ j := by
  have hi := (X.exists_iff v k (X.q.slot i.val)).mp ⟨.inr i.val, i.property, rfl⟩
  rw [he] at hi
  obtain ⟨w, hw, hs⟩ := (Y.exists_iff _ _ _).mpr hi
  cases w with
  | inl w => exact (X.q.positive _ hs.symm).elim
  | inr j => exact ⟨⟨j, hw⟩, hs.symm⟩

theorem number_eq {v : X.G.V} {v' : Y.G.V} {k : Cell D.scheme.h}
    (he : X.letter v k = Y.letter v' k) {i : X.T} {j : Y.T}
    (hi : X.G.park i = (v, k)) (hj : Y.G.park j = (v', k)) (h : X.q.slot i = Y.q.slot j) :
    X.e.slot i = Y.e.slot j := by
  change X.q.number X.allocation i = Y.q.number Y.allocation j
  rw [X.q.number_at X.allocation i _ hi, Y.q.number_at Y.allocation j _ hj]
  exact History.Reset.rank_eq (X.map_member Y he) (Y.map_member X he.symm) h

theorem owner_base (w : X.old.V) : (cells (X.route.owner w).2).1 = (X.location w).1 := by
  cases w <;> rfl

theorem owner_block (w : X.old.V) : (X.route.owner w).1 = (X.location w).2 := by cases w <;> rfl

theorem owner_eq {v : X.G.V} {v' : Y.G.V} {k : Cell D.scheme.h} {w : X.old.V} {w' : Y.old.V}
    (he : X.letter v k = Y.letter v' k) (hw : X.location w = (v, k)) (hw' : Y.location w' = (v', k))
    (h : X.seat w = Y.seat w') : (cells (X.route.owner w).2).2 = (cells (Y.route.owner w').2).2 := by
  rcases w with w|i <;> rcases w' with w'|j
  · rfl
  · exact (Y.q.positive _ h.symm).elim
  · exact (X.q.positive _ h).elim
  · exact congrArg (fun t => (Tether.member ((), t) : Tether.Host Unit r s (Tether.width N r s)))
      (X.number_eq Y he hw hw' h)

end Data
end Unification.OmegaNetworks.Compression.Assembly.Restore
end

/-! # Matching ports and neighbors from equal short labels -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Restore.Data
open Packing Coloring
open scoped Classical

variable {F : Type} [Field F] {D : Template F} {A : Attachment D} {N r s u : ℕ}
  {a b : Wire} (X Y : Data A N r s u a b)

abbrev tag := Chain.Frame.token X.p
abbrev endAt := endpoint X.old
abbrev plug (e : X.old.E) (b : Bool) := (X.p.wirePin e b).1.2
abbrev base (w : X.old.V) := (X.location w).1
abbrev block (w : X.old.V) := (X.location w).2
abbrev port (q : X.old.End) := (X.p.toSeating.ends q).1.2

theorem span_at (q : X.old.End) :
    (X.p.toSeating.ends q).1 = (X.p.vertex (X.old.station q), X.port q) := by
  obtain ⟨⟨w, i⟩, rfl⟩ := X.old.portEquiv.surjective q
  rw [Scheme.Seating.ends_at, Diagram.station_port]
  unfold port
  rw [Scheme.Seating.ends_at]
  rfl

theorem join (e : X.old.E) (t : Bool) :
    ∃ j, (A.decode (X.tag (X.endAt e t)).1).peer (X.tag (X.endAt e t)).2 (X.plug e t) =
        some (j, X.seat (X.endAt e (!t)), X.plug e (!t)) ∧
      X.q.core.post.nav (X.base (X.endAt e t)) j = X.base (X.endAt e (!t)) ∧
      X.block (X.endAt e t) = X.block (X.endAt e (!t)) := by
  have h := X.p.wirePin_peer e t
  have hs (u : Bool) : (X.p.wirePin e u).1 = (X.p.vertex (X.endAt e u), X.plug e u) :=
    Prod.ext (X.p.wirePin_at _ _) rfl
  rw [hs, hs, Scheme.peer] at h
  change ((A.decode (X.tag (X.endAt e t)).1).peer (X.tag (X.endAt e t)).2 (X.plug e t)).map _ = _ at h
  cases hv : (A.decode (X.tag (X.endAt e t)).1).peer (X.tag (X.endAt e t)).2 (X.plug e t) with
  | none => rw [hv] at h; cases h
  | some z =>
    rw [hv, Option.map_some, Option.some.injEq, X.vertex, X.vertex] at h
    obtain ⟨w, he⟩ := Prod.mk.inj h
    obtain ⟨hn, w⟩ := Prod.mk.inj w
    obtain ⟨hb, ht⟩ := Prod.mk.inj w
    refine ⟨z.1, congrArg some (Prod.ext rfl (Prod.ext ht he)), ?_, (cellIndex _).injective hb⟩
    exact X.host.injective ((X.q.core.host_nav _ _).trans hn)

private theorem incident (w : X.old.V) (j : B A.e)
    (hw : 0 < (A.decode (X.tag w).1).width (X.tag w).2 j) :
    ∃ p, X.old.station p = w ∧ X.port p = j := by
  let k : A.scheme.Pin (A.rows X.raw) := ⟨(X.p.vertex w, j), ⟨0, hw⟩⟩
  obtain ⟨p, hp⟩ := X.p.toSeating.ends.surjective k
  have he := congrArg Sigma.fst hp
  rw [X.span_at] at he
  obtain ⟨hv, hs⟩ := Prod.mk.inj he
  exact ⟨p, X.p.vertex.injective hv, hs⟩

theorem map_port {q : X.old.End} {w : Y.old.V} (he : X.tag (X.old.station q) = Y.tag w) :
    ∃ q' : Y.old.End, Y.old.station q' = w ∧ X.port q = Y.port q' ∧ q.isRight = q'.isRight ∧
      (q ∈ Set.range (boundaryEnd X.old) ↔ q' ∈ Set.range (boundaryEnd Y.old)) := by
  have hw := (X.p.toSeating.ends q).2.pos
  rw [X.span_at] at hw
  change 0 < (A.decode (X.tag (X.old.station q)).1).width (X.tag (X.old.station q)).2 (X.port q) at hw
  rw [he] at hw
  obtain ⟨q', hv, hs⟩ := Y.incident w (X.port q) hw
  subst w
  refine ⟨q', rfl, hs.symm, ?_, ?_⟩
  · rw [← X.q.directed q, ← Y.q.directed q', X.span_at, Y.span_at]
    exact congrArg₂ (fun t j => (A.decode t.1).direction t.2 j) he hs.symm
  · rw [← X.p.no_peer, ← Y.p.no_peer, X.span_at, Y.span_at]
    unfold Scheme.peer
    simp only [Option.map_eq_none_iff]
    exact Iff.of_eq (congrArg₂ (fun (t : B A.ℓ × B A.k) j => (A.decode t.1).peer t.2 j = none) he hs.symm)

theorem map_edge (e : X.old.E) (t : Bool) {w : Y.old.V} (he : X.tag (X.endAt e t) = Y.tag w) :
    ∃ (g : Y.old.E) (j : B D.scheme.d),
      Y.endAt g t = w ∧ X.q.core.post.nav (X.base (X.endAt e t)) j = X.base (X.endAt e (!t)) ∧
      Y.q.core.post.nav (Y.base w) j = Y.base (Y.endAt g (!t)) ∧
      X.seat (X.endAt e (!t)) = Y.seat (Y.endAt g (!t)) ∧ ∀ b, X.plug e b = Y.plug g b := by
  obtain ⟨i, hi, hp, ht, hh⟩ := X.map_port Y (q := tip X.old e t) ((congrArg X.tag (station_tip _ _)).trans he)
  rcases Chain.Frame.either i with ⟨v, hv⟩|⟨g, b, rfl⟩
  · obtain ⟨z, hz⟩ := hh.mpr ⟨v, hv.symm⟩
    cases t <;> cases z <;> cases hz
  rw [side_tip, side_tip] at ht
  subst b
  rw [station_tip] at hi
  subst w
  change X.plug e t = Y.plug g t at hp
  obtain ⟨j, hj, ha, _⟩ := X.join e t
  obtain ⟨k, hk, hb, _⟩ := Y.join g t
  rw [he, hp, hk] at hj
  obtain ⟨rfl, hz⟩ := Prod.mk.inj (Option.some.inj hj)
  obtain ⟨hs, hl⟩ := Prod.mk.inj hz.symm
  exact ⟨g, k, rfl, ha, hb, hs, fun b => by cases t <;> cases b <;> assumption⟩

end Unification.OmegaNetworks.Compression.Assembly.Restore.Data
end

/-! # Computing tether outlet numbers from displayed neighbors -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Restore.Data
open Packing Coloring
open scoped Classical

variable {F : Type} [Field F] {D : Template F} {A : Attachment D} {N r s u : ℕ}
  {a b : Wire} (X Y : Data A N r s u a b)

abbrev nav := X.q.core.post.nav
abbrev Edge := slots X.x ⊕ slots X.y

theorem near_side (i : X.Edge) :
    X.endAt (.inr i) i.isRight = .inl (portEnd X.G.diagram i) := by cases i <;> rfl

theorem far_side (i : X.Edge) :
    X.endAt (.inr i) (!i.isRight) = .inr (X.L.tensor i) := by rw [X.q.tether]; cases i <;> rfl

theorem frozen_end (e : X.old.E) (t : Bool) (v : X.T) (h : X.endAt e t = .inr v) :
    ∃ i, e = .inr i ∧ t = !i.isRight ∧ X.L.tensor i = v := by
  rw [X.q.tether]
  rcases e with e|i|j <;> cases t <;>
    first | exact ⟨_, rfl, rfl, Sum.inr.inj h⟩ | exact (Sum.inl_ne_inr h).elim

def SameLabels (v : X.G.V) (w : Y.G.V) :=
  ∀ j, X.q.chart.label v (X.nav v j) = Y.q.chart.label w (Y.nav w j)

theorem SameLabels.symm {v : X.G.V} {w : Y.G.V} (h : X.SameLabels Y v w) :
    Y.SameLabels X w v := fun j => (h j).symm

theorem rack_map {t : X.T} {t' : Y.T} (ht : X.tag (.inr t) = Y.tag (.inr t'))
    (h : X.SameLabels Y (X.G.park t).1 (Y.G.park t').1)
    (v : Attachment.Encloses.Rack X.G t) :
    ∃ w : Attachment.Encloses.Rack Y.G t', X.q.rackKey t v = Y.q.rackKey t' w := by
  obtain ⟨i, hi, he⟩ := v.property
  have hp : X.endAt (.inr i) (!i.isRight) = .inr t := (X.far_side i).trans (congrArg Sum.inr hi)
  obtain ⟨g, j, hg, ha, hb, _⟩ := X.map_edge Y (.inr i) (!i.isRight) ((congrArg X.tag hp).trans ht)
  obtain ⟨q, rfl, hs, hv⟩ := Y.frozen_end g _ _ hg
  rw [hp, Bool.not_not, X.near_side] at ha
  rw [hs, Bool.not_not, Y.near_side] at hb
  refine ⟨⟨(Y.G.far q).1, q, hv, rfl⟩, ?_⟩
  change X.nav (X.G.park t).1 j = (X.G.far i).1 at ha
  change Y.nav (Y.G.park t').1 j = (Y.G.far q).1 at hb
  exact (congrArg _ (ha.trans he).symm).trans ((h j).trans (congrArg _ hb))

theorem outlet_eq (i : X.Edge) (j : Y.Edge)
    (hh : X.tag (.inr (X.L.tensor i)) = Y.tag (.inr (Y.L.tensor j)))
    (hl : X.SameLabels Y (X.G.park (X.L.tensor i)).1 (Y.G.park (Y.L.tensor j)).1)
    (he : X.q.chart.label (X.G.park (X.L.tensor i)).1 (X.G.far i).1 =
      Y.q.chart.label (Y.G.park (Y.L.tensor j)).1 (Y.G.far j).1) :
    X.e.pin i = Y.e.pin j := by
  change X.q.pin X.allocation i = Y.q.pin Y.allocation j
  unfold Attachment.Encloses.pin
  exact History.Reset.rank_eq (X.rack_map Y hh hl) (Y.rack_map X hh.symm (SameLabels.symm _ _ hl)) he

end Unification.OmegaNetworks.Compression.Assembly.Restore.Data
end

/-! # The parent of each site of a directed path -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Restore.Data
open Packing Coloring Chain.Frame
open scoped Classical

variable {F : Type} [Field F] {D : Template F} {A : Attachment D} {N r s u : ℕ}
  {a b : Wire} (X : Data A N r s u a b)
local notation "W" => Tether.width N r s
local notation "H" => X.route.graph

abbrev part (v : X.Space) := (cells v.2).2
abbrev home (v : X.Space) := (cells v.2).1

def which (e : X.old.E) (k : ℕ) :=
  match e with
  | .inl _ => decide (k ≠ 0)
  | .inr i =>
    if (if i.isRight then Tether.Plan.length W s - k else k) ≤ Nat.clog 2 W + 1 then i.isRight else !i.isRight

theorem node_home (e : X.old.E) (k : ℕ) : X.home (X.route.node e k) = X.base (X.endAt e (X.which e k)) := by
  rcases e with e|i
  · change X.home (if k = 0 then _ else _) = X.base (X.endAt _ (decide (k ≠ 0)))
    by_cases h : k = 0
    · rw [ite_eq_left h, decide_eq_false (not_not.mpr h)]; rfl
    · rw [ite_eq_right h, decide_eq_true h]; rfl
  · change (cells (X.e.travel i k).2).1 = _
    rw [travel_base, which]
    by_cases h : (if i.isRight then Tether.Plan.length W s - k else k) ≤ Nat.clog 2 W + 1
    · rw [ite_eq_left h, ite_eq_left h, X.near_side]; rfl
    · rw [ite_eq_right h, ite_eq_right h, X.far_side]; rfl

theorem node_block (e : X.old.E) (k : ℕ) (z : Bool) :
    (X.route.node e k).1 = X.block (X.endAt e z) := by
  obtain ⟨_, _, _, hg⟩ := X.join e false
  have eq : X.block (X.endAt e false) = X.block (X.endAt e true) := hg
  have hb (t : Bool) : X.block (X.endAt e t) = X.block (X.endAt e z) := by
    cases z <;> cases t <;> first | rfl | exact eq | exact eq.symm
  rcases e with e|i
  · change (if k = 0 then (X.e.oldCore e).1 else (X.e.oldCore e).2).1 = _
    split <;> first | exact hb false | exact hb true
  · refine Eq.trans ?_ (hb i.isRight)
    rw [X.near_side]
    change (X.e.travel i k).1 = (X.G.far i).2
    unfold HostNet.Restore.travel Tether.Plan.walk
    split_ifs <;> rfl

theorem distinct (e : X.old.E) : Function.Injective (fun z => X.base (X.endAt e z)) := by
  have hn : X.base (X.endAt e false) ≠ X.base (X.endAt e true) := by
    rcases e with e|q
    · change (X.G.units.place (X.G.diagram.source e)).1 ≠ (X.G.units.place (X.G.diagram.target e)).1
      rw [X.G.units.left, X.G.units.right]
      exact X.loopless _
    · have hc : X.base (X.endAt (.inr q) q.isRight) ≠ X.base (X.endAt (.inr q) (!q.isRight)) := by
        rw [X.near_side, X.far_side]
        intro hh
        exact (X.G.tether q).1 ((congrArg X.G.frozen hh).mpr (X.G.kept _))
      cases q <;> first | exact hc | exact hc.symm
  intro t z h
  cases t <;> cases z <;> first | rfl | exact (hn h).elim | exact (hn h.symm).elim

theorem root_home (z : X.Space) : X.home (X.f.root z) = X.home z := by
  rcases z with ⟨k, (w|⟨⟨w, t⟩, p⟩)|⟨w|⟨⟨w, t⟩, p⟩, j⟩⟩ <;> rfl

theorem leg_eq (i : X.route.Edge) (b : Bool) : X.f.leg i b = X.which i.1 (point i b) := by
  apply X.distinct
  have h := congrArg X.home (X.f.anchor (tip H i b))
  rw [X.root_home, station_tip, endpoint_node, ref_tip, station_tip] at h
  exact ((X.owner_base _).symm.trans h.symm).trans (X.node_home i.1 _)

end Unification.OmegaNetworks.Compression.Assembly.Restore.Data
end

/-! # Matching a path between two local computations -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Restore.Data
open Packing Coloring
open scoped Classical

variable {F : Type} [Field F] {D : Template F} {A : Attachment D} {N r s u : ℕ}
  {a b : Wire} (X Y : Data A N r s u a b)

structure Link (e : X.old.E) (g : Y.old.E) : Prop where
  tags : ∀ z, X.tag (X.endAt e z) = Y.tag (Y.endAt g z)
  group : ∀ z, X.block (X.endAt e z) = Y.block (Y.endAt g z)
  port : ∀ z, X.plug e z = Y.plug g z
  labels : ∀ z, X.SameLabels Y (X.base (X.endAt e z)) (Y.base (Y.endAt g z))
  paired : ∀ z, LocalPair X.q.chart Y.q.chart (X.base (X.endAt e z)) (X.base (X.endAt e (!z)))
    (Y.base (Y.endAt g z)) (Y.base (Y.endAt g (!z)))

theorem seat_tag (w : X.old.V) : X.seat w = (X.tag w).2 := (congrArg Prod.snd (X.token w)).symm

variable {X Y} {e : X.old.E} {g : Y.old.E}

theorem Link.kind (h : X.Link Y e g) (z : Bool) : (X.endAt e z).isLeft = (Y.endAt g z).isLeft := by
  have ht : X.seat (X.endAt e z) = Y.seat (Y.endAt g z) := by rw [X.seat_tag, Y.seat_tag, h.tags]
  have hh : (X.endAt e z).isLeft = true ↔ (Y.endAt g z).isLeft = true := by
    rw [← X.seat_core, ← Y.seat_core, ht]
  exact Bool.eq_iff_iff.mpr hh

theorem Link.cases (h : X.Link Y e g) :
    (∃ i j, e = .inl i ∧ g = .inl j) ∨ (∃ i j, e = .inr i ∧ g = .inr j ∧ i.isRight = j.isRight) := by
  have ha := h.kind false
  have hb := h.kind true
  rcases e with e|i|j <;> rcases g with e'|i'|j' <;>
    first | exact .inl ⟨_, _, rfl, rfl⟩ | exact .inr ⟨_, _, rfl, rfl, rfl⟩ | (solve | cases ha | cases ha; cases hb)

theorem Link.turns (h : X.Link Y e g) : X.route.turns e = Y.route.turns g := by
  rcases h.cases with ⟨i, j, rfl, rfl⟩ | ⟨i, j, rfl, rfl, eq⟩ <;> rfl

theorem Link.which (h : X.Link Y e g) (k : ℕ) : X.which e k = Y.which g k := by
  rcases h.cases with ⟨i, j, rfl, rfl⟩ | ⟨i, j, rfl, rfl, eq⟩
  · rfl
  · simp only [Data.which, eq]

theorem Link.part (h : X.Link Y e g) (k : ℕ) : X.part (X.route.node e k) = Y.part (Y.route.node g k) := by
  rcases h.cases with ⟨i, j, rfl, rfl⟩ | ⟨i, j, rfl, rfl, dir⟩
  · change X.part (if k = 0 then _ else _) = Y.part (if k = 0 then _ else _)
    split_ifs <;> rfl
  · have ht := h.tags (!i.isRight)
    have hg := h.group (!i.isRight)
    have ha := h.labels (!i.isRight)
    have hf := h.paired i.isRight
    have hb := h.paired (!i.isRight)
    rw [Bool.not_not] at hb
    rw [X.near_side, X.far_side, dir, Y.near_side, Y.far_side] at hf hb
    rw [X.far_side, dir, Y.far_side] at ht hg ha
    have hp := X.outlet_eq Y i j ht ha hb.label
    have eq : X.e.slot (X.L.tensor i) = Y.e.slot (Y.L.tensor j) := by
      simp only [Data.tag, X.token, Y.token] at ht
      obtain ⟨hc, hs⟩ := Prod.mk.inj ht
      change (X.G.park (X.L.tensor i)).2 = (Y.G.park (Y.L.tensor j)).2 at hg
      change X.letter _ (X.G.park (X.L.tensor i)).2 = Y.letter _ (Y.G.park (Y.L.tensor j)).2 at hc
      rw [← hg] at hc
      exact X.number_eq Y hc rfl (Prod.ext rfl hg.symm) hs
    exact travel_suffix X.e Y.e X.q.chart Y.q.chart rfl rfl i j hf hb eq hp dir k

end Unification.OmegaNetworks.Compression.Assembly.Restore.Data
end

/-! # A local view sufficient for restoration -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Restore.Data
open Packing Coloring
open scoped Classical

variable {F : Type} [Field F] {D : Template F} {A : Attachment D} {N r s u : ℕ}
  {a b : Wire} (X Y : Data A N r s u a b)

structure View (v : X.G.V) (w : Y.G.V) (k : Cell D.scheme.h) where
  sees : X.G.V → Y.G.V → Prop
  self : sees v w
  nav : ∀ j, sees (X.nav v j) (Y.nav w j)
  letter : ∀ x y, sees x y → X.letter x k = Y.letter y k
  labels : ∀ x y, sees x y → X.SameLabels Y x y
  pair : ∀ x y t l, sees x y → sees t l → LocalPair X.q.chart Y.q.chart x t y l

namespace View
variable {X Y} {v : X.G.V} {w : Y.G.V} {k : Cell D.scheme.h} (h : X.View Y v w k)

def symm : Y.View X w v k where
  sees x y := h.sees y x
  self := h.self
  nav := h.nav
  letter _ _ he := (h.letter _ _ he).symm
  labels _ _ he := SameLabels.symm _ _ (h.labels _ _ he)
  pair _ _ _ _ he ht :=
    let t := h.pair _ _ _ _ he ht
    ⟨t.same.symm, t.full.symm, t.label.symm, t.back, t.forth⟩

def sites (x : X.Space) (y : Y.Space) : Prop :=
  x.1 = k ∧ y.1 = k ∧ h.sees (X.home x) (Y.home y) ∧ X.part x = Y.part y

theorem sites_unique {x : X.Space} {y z : Y.Space} (ha : h.sites x y) (hb : h.sites x z) : y = z :=
  Prod.ext (ha.2.1.trans hb.2.1.symm)
    (cells.injective (Prod.ext ((h.pair _ _ _ _ ha.2.2.1 hb.2.2.1).same.mp rfl)
      (ha.2.2.2.symm.trans hb.2.2.2)))

def related (x : X.old.V) (y : Y.old.V) : Prop :=
  X.block x = k ∧ Y.block y = k ∧ h.sees (X.base x) (Y.base y) ∧ X.seat x = Y.seat y

theorem tags {x : X.old.V} {y : Y.old.V} (he : h.related x y) : X.tag x = Y.tag y := by
  simp only [Data.tag, X.token, Y.token]
  change (X.letter (X.base x) (X.block x), _) = (Y.letter (Y.base y) (Y.block y), _)
  rw [he.1, he.2.1, h.letter _ _ he.2.2.1, he.2.2.2]

theorem owners {x : X.old.V} {y : Y.old.V} (he : h.related x y) :
    h.sites (X.route.owner x) (Y.route.owner y) := by
  refine ⟨(X.owner_block _).trans he.1, (Y.owner_block _).trans he.2.1, ?_, ?_⟩
  · change h.sees (cells _).1 (cells _).1
    rw [X.owner_base, Y.owner_base]; exact he.2.2.1
  · exact X.owner_eq Y (h.letter _ _ he.2.2.1) (Prod.ext rfl he.1) (Prod.ext rfl he.2.1) he.2.2.2

theorem vertex {x : X.old.V} (hv : X.base x = v) (hk : X.block x = k) :
    ∃ y : Y.old.V, Y.base y = w ∧ h.related x y := by
  have hh := (X.exists_iff v k (X.seat x)).mp ⟨x, Prod.ext hv hk, rfl⟩
  rw [h.letter _ _ h.self] at hh
  obtain ⟨y, hy, hs⟩ := (Y.exists_iff w k _).mpr hh
  have hy₁ : Y.base y = w := congrArg Prod.fst hy
  exact ⟨y, hy₁, hk, congrArg Prod.snd hy, by rw [hv, hy₁]; exact h.self, hs.symm⟩

theorem link (e : X.old.E) (t : Bool) (hv : X.base (X.endAt e t) = v) (hk : X.block (X.endAt e t) = k) :
    ∃ g : Y.old.E, X.Link Y e g ∧ ∀ b, h.related (X.endAt e b) (Y.endAt g b) := by
  obtain ⟨y, hy, hh⟩ := h.vertex hv hk
  obtain ⟨g, j, hg, hx, hy', hs, hp⟩ := X.map_edge Y e t (h.tags hh)
  subst y
  have ht : h.related (X.endAt e (!t)) (Y.endAt g (!t)) := by
    obtain ⟨_, _, _, hx'⟩ := X.join e t
    obtain ⟨_, _, _, hz⟩ := Y.join g t
    refine ⟨hx'.symm.trans hh.1, hz.symm.trans hh.2.1, ?_, hs⟩
    rw [← hx, ← hy', hv, hy]
    exact h.nav j
  have hr (b : Bool) : h.related (X.endAt e b) (Y.endAt g b) := by cases t <;> cases b <;> assumption
  exact ⟨g, ⟨fun z => h.tags (hr z), fun z => (hr z).1.trans (hr z).2.1.symm, hp,
    fun z => h.labels _ _ (hr z).2.2.1, fun z => h.pair _ _ _ _ (hr z).2.2.1 (hr (!z)).2.2.1⟩, hr⟩

theorem node {e : X.old.E} {g : Y.old.E} (l : X.Link Y e g)
    (hr : ∀ b, h.related (X.endAt e b) (Y.endAt g b)) (i : ℕ) :
    h.sites (X.route.node e i) (Y.route.node g i) := by
  refine ⟨(X.node_block e i false).trans (hr false).1, (Y.node_block g i false).trans (hr false).2.1, ?_, l.part _⟩
  rw [X.node_home, Y.node_home, l.which]
  exact (hr _).2.2.1

end View
end Unification.OmegaNetworks.Compression.Assembly.Restore.Data
end

/-! # Comparing the original stations and visible relays of two boards -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Restore.Data
open Packing Coloring Chain.Frame
open scoped Classical

variable {F : Type} [Field F] {D : Template F} {A : Attachment D} {N r s u : ℕ}
  {a b : Wire} {X Y : Data A N r s u a b}
  {v : X.G.V} {w : Y.G.V} {k : Cell D.scheme.h}
  {x : X.Space} {y : Y.Space}
local notation "W" => Tether.width N r s

private def trunk (x : Tether.Host Unit r s W) : Tether.Host Unit r s W :=
  (Detour.owner x).elim Tether.core (fun p => Tether.member p.1)

private theorem root_part (x : X.Space) : X.part (X.f.root x) = trunk (X.part x) := by
  rcases x with ⟨i, (v|⟨⟨v, t⟩, p⟩)|⟨v|⟨⟨v, t⟩, p⟩, j⟩⟩ <;> rfl

namespace View
variable (h : X.View Y v w k)

theorem flip (hs : h.sites x y) : h.symm.sites y x :=
  ⟨hs.2.1, hs.1, hs.2.2.1, hs.2.2.2.symm⟩

theorem homes (hs : h.sites x y) : X.home x = v ↔ Y.home y = w :=
  (h.pair _ _ _ _ hs.2.2.1 h.self).same

theorem roots (hs : h.sites x y) : h.sites (X.f.root x) (Y.f.root y) := by
  refine ⟨hs.1, hs.2.1, ?_, ?_⟩
  · rw [root_home, root_home]; exact hs.2.2.1
  · rw [root_part, root_part, hs.2.2.2]

theorem member (hs : h.sites x y) (hv : X.home x = v) {i : X.old.V} (he : X.route.owner i = x) :
    ∃ j, Y.route.owner j = y ∧ X.tag i = Y.tag j := by
  have hg : X.base i = v := (X.owner_base i).symm.trans ((congrArg X.home he).trans hv)
  have hk : X.block i = k := (X.owner_block i).symm.trans ((congrArg Prod.fst he).trans hs.1)
  obtain ⟨j, _, hj⟩ := h.vertex hg hk
  exact ⟨j, h.sites_unique (he ▸ h.owners hj) hs, h.tags hj⟩

theorem occupies (hs : h.sites x y) (hv : X.home x = v) :
    x ∈ Set.range X.route.owner ↔ y ∈ Set.range Y.route.owner := by
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨j, hj, _⟩ := h.member hs hv hi
    exact ⟨j, hj⟩
  · rintro ⟨j, hj⟩
    obtain ⟨i, hi, _⟩ := h.symm.member (h.flip hs) ((h.homes hs).mp hv) hj
    exact ⟨i, hi⟩

theorem initial (hs : h.sites x y) (hv : X.home x = v) :
    Function.extend X.route.owner X.tag (fun _ => (0, 0)) (X.f.root x) =
    Function.extend Y.route.owner Y.tag (fun _ => (0, 0)) (Y.f.root y) := by
  have eq := h.roots hs
  have hr := (X.root_home x).trans hv
  by_cases he : X.f.root x ∈ Set.range X.route.owner
  · obtain ⟨i, hi⟩ := he
    obtain ⟨j, hj, hp⟩ := h.member eq hr hi
    rw [← hi, ← hj, X.f.one.extend_apply, Y.f.one.extend_apply, hp]
  · rw [Function.extend_apply' _ _ _ he, Function.extend_apply' _ _ _ (mt (h.occupies eq hr).mpr he)]

theorem segment (i : X.route.Edge) (b : Bool) (hv : X.home (endpoint X.route.graph i b) = v)
    (hk : (endpoint X.route.graph i b).1 = k) :
    ∃ j : Y.route.Edge, ∀ t,
      h.sites (endpoint X.route.graph i t) (endpoint Y.route.graph j t) ∧
      X.f.lane X.p (tip X.route.graph i t) = Y.f.lane Y.p (tip Y.route.graph j t) := by
  have ha := X.node_home i.1 (point i b)
  have hb := X.node_block i.1 (point i b) (X.which i.1 (point i b))
  rw [endpoint_node] at hv hk
  obtain ⟨g, hg, hr⟩ := h.link i.1 _ (ha.symm.trans hv) (hb.symm.trans hk)
  let j : Y.route.Edge := ⟨g, i.2.cast (congrArg (· + 1) hg.turns)⟩
  refine ⟨j, fun t => ?_⟩
  have ht : point i t = point j t := rfl
  have hl : X.f.leg i t = Y.f.leg j t := by rw [X.leg_eq, Y.leg_eq, ← ht, hg.which]
  constructor
  · rw [endpoint_node, endpoint_node, ← ht]
    exact h.node hg hr _
  · rw [lane, lane, old_tip, old_tip, side_tip, side_tip, hl]
    exact congrArg (fun q => Chain.Frame.pair A.e (t, q)) (hg.port _)

theorem exterior (i : slots a ⊕ slots b) (hs : h.sites x y) (hv : X.home x = v)
    (hi : X.route.graph.station (boundaryEnd X.route.graph i) = x) :
    ∃ j, Y.route.graph.station (boundaryEnd Y.route.graph j) = y ∧
      X.f.lane X.p (boundaryEnd X.route.graph i) = Y.f.lane Y.p (boundaryEnd Y.route.graph j) := by
  have hx : X.route.owner (X.old.station (boundaryEnd X.old i)) = x := by cases i <;> exact hi
  obtain ⟨z, hz, ht⟩ := h.member hs hv hx
  obtain ⟨_, he, ha, hb, hm⟩ := X.map_port Y ht
  obtain ⟨j, rfl⟩ := hm.mp ⟨i, rfl⟩
  refine ⟨j, ?_, ?_⟩
  · have he := (congrArg Y.route.owner he).trans hz
    cases j <;> exact he
  · rw [lane, lane, old_boundary, old_boundary]
    apply congrArg (Chain.Frame.pair A.e)
    exact Prod.ext (by cases i <;> cases j <;> exact hb) ha

end View
end Unification.OmegaNetworks.Compression.Assembly.Restore.Data
end

/-! # Independence of a restored record from remote names -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Restore.Data.View
open Packing Coloring Chain.Frame
open scoped Classical

variable {F : Type} [Field F] {D : Template F} {A : Attachment D} {N r s u : ℕ}
  {a b : Wire} {X Y : Data A N r s u a b}
  {v : X.G.V} {w : Y.G.V} {k : Cell D.scheme.h}
  {x : X.Space} {y : Y.Space} (h : X.View Y v w k)
  (l : X.Space → X.Space → B 3) (t : Y.Space → Y.Space → B 3)

def Aligned (x : X.Space) (y : Y.Space) : Prop :=
  ∀ z z', h.sites z z' → z.2 ∈ X.e.adj x.2 → z'.2 ∈ Y.e.adj y.2 → l x z = t y z'

theorem reverse (a : h.Aligned l t x y) : h.symm.Aligned t l y x :=
  fun z z' hs ha hb => (a z' z (h.symm.flip hs) hb ha).symm

private theorem adjacent (i : X.route.Edge) (b : Bool) :
    (endpoint X.route.graph i (!b)).2 ∈ X.e.adj (endpoint X.route.graph i b).2 := by
  have he := (X.e.route_support X.border X.q.tether i).2
  cases b
  · exact he
  · exact Tether.adj_symm _ _ X.G.cs _ _ he

theorem reply (hs : h.sites x y) (hv : X.home x = v) (ha : h.Aligned l t x y)
    (q : X.route.graph.End) (hq : X.route.graph.station q = x) :
    X.f.entry X.p l x (X.f.lane X.p q) = Y.f.entry Y.p t y (X.f.lane X.p q) := by
  rcases either q with ⟨i, rfl⟩|⟨e, b, rfl⟩
  · obtain ⟨j, hj, he⟩ := h.exterior i hs hv hq
    rw [← hq, X.f.entry_eq X.p l X.q.directed, he, ← hj, Y.f.entry_eq Y.p t Y.q.directed]
    cases i <;> cases j <;> rfl
  · have hx := (station_tip e b).symm.trans hq
    obtain ⟨g, hg⟩ := h.segment e b ((congrArg X.home hx).trans hv) ((congrArg Prod.fst hx).trans hs.1)
    have hy := h.sites_unique (hx ▸ (hg b).1) hs
    have ht := ha _ _ (hg (!b)).1 (hx ▸ adjacent e b) (hy ▸ adjacent g b)
    rw [← hq, X.f.entry_eq X.p l X.q.directed, (hg b).2, ← (station_tip (G := Y.route.graph) g b).trans hy,
      Y.f.entry_eq Y.p t Y.q.directed, opposite_tip, opposite_tip]
    change (true, true, l _ (X.route.graph.station (tip X.route.graph e (!b))), _) =
      (true, true, t _ (Y.route.graph.station (tip Y.route.graph g (!b))), _)
    simp only [station_tip, hx, hy, ht, (hg (!b)).2]

theorem answer (hs : h.sites x y) (hv : X.home x = v) (ha : h.Aligned l t x y) :
    X.f.encode X.p l x = Y.f.encode Y.p t y := by
  apply Prod.ext
  · exact decide_eq_decide.mpr (h.occupies hs hv)
  refine Prod.ext (h.initial hs hv) ?_
  funext j
  change X.f.entry X.p l x j = Y.f.entry Y.p t y j
  by_cases a : ∃ q, X.f.mark X.p q = (x, j)
  · obtain ⟨q, hq⟩ := a
    obtain ⟨hx, rfl⟩ := Prod.mk.inj hq
    exact h.reply l t hs hv ha q hx
  by_cases b : ∃ q, Y.f.mark Y.p q = (y, j)
  · obtain ⟨q, hq⟩ := b
    obtain ⟨hy, rfl⟩ := Prod.mk.inj hq
    exact (h.symm.reply t l (h.flip hs) ((h.homes hs).mp hv) (h.reverse l t ha) q hy).symm
  rw [entry, entry, dite_eq_right a, dite_eq_right b]

end Unification.OmegaNetworks.Compression.Assembly.Restore.Data.View
end
