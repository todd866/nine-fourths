-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local network namespace and list estimates.
import Unification.OmegaNetworks.HardRoutes
import Unification.OmegaNetworks.HardState

/-!
# Charging decoded histories to current and retired ports

Retired internal ports follow the same assignment as tether
endpoints. New core contacts increase the available budget.
-/

noncomputable section
namespace Unification.OmegaNetworks.Packing.HostNet
open Finset
open scoped Classical

variable {F T : Type} {x y : Wire} {L : Fringe x y T} {h a u z Δ D k : ℕ}
  (G : HostNet F L h u)

def footprint (v : G.V × Cell h) := G.past v + G.tetherLoad v + degree G.pair v * u

theorem regroup_degree (ha : a ≤ h) (v : G.V × Cell h) :
    degree (G.regroup a ha).pair (splitAddr G.V a ha v) = degree G.pair v := by
  let e := splitAddr G.V a ha
  change degree (fun i => Prod.map e e (G.pair i)) (e v) = _
  rw [degree_map]
  simp

theorem regroup_footprint (ha : a ≤ h) (v : G.V × Cell h) :
    (G.regroup a ha).footprint (splitAddr G.V a ha v) = G.footprint v := by
  let e := splitAddr G.V a ha
  have ext : (exterior G.diagram (e ∘ G.units.place) (e v) : ℝ) = G.tetherLoad v := by
    rw [exterior_comp]
    simp [push, tetherLoad]
  unfold footprint
  rw [G.regroup_degree]
  change G.past (e.symm (e v)) + _ + _ = _
  rw [Equiv.symm_apply_apply, show (G.regroup a ha).tetherLoad _ = _ from Nat.cast_injective ext]

variable [Fintype T]

theorem footprint_le (hm : G.mass ≤ L.cap) (v : G.V × Cell h) :
    G.footprint v ≤ (2 : ℝ) ^ L.discount * G.load v.1 v.2 := by
  have hr := G.rate_le
  have hs := mul_nonneg L.pos.le (push_nonneg G.park L.charge L.nonneg v)
  have hi := mul_le_of_le_one_left
    (show 0 ≤ (G.tetherLoad v : ℝ) + degree G.pair v * (u : ℝ) by positivity) hr
  have hv : G.rate * (G.footprint v : ℝ) ≤ G.load v.1 v.2 := by
    simp only [load, footprint, Nat.cast_add, Nat.cast_mul]
    linarith only [hi, hs]
  rw [rate, ite_eq_left hm, one_div_mul_eq_div] at hv
  exact ((div_le_iff₀ (by positivity)).mp hv).trans_eq (mul_comm _ _)

theorem regroup_park (ha : a ≤ h) (v : G.V × Cell h) :
    push (G.regroup a ha).park L.charge (splitAddr G.V a ha v) = push G.park L.charge v := by
  let e := splitAddr G.V a ha
  change push (e ∘ G.park) L.charge (e v) = _
  simp [push]
  congr! 2

variable [Field F] {B : ℝ} {P : Gadget F} {H : HostNet F L h (P.b * z)}
  (s : H.Projection Δ D a) (g : Grouping H.N H.C Δ D k B H.load)
  (m : Matching (g.ends H.src H.ix) (g.ends H.dst H.ix) H.ix)
  (hz : 0 < z) (hle : Δ ≤ D) (i : g.Choice m P) (v : Site H.V h)

local notation "Q" => contracted s g m hz hle i
local notation "f" => Function.uncurry (g.route m (g.layout m P i))

theorem push_route (l : H.V × Cell h → ℝ) :
    push f l v = push (assignment s g m i) l (s.place v) := by
  simp only [push, assignment, s.place.injective.eq_iff, Function.uncurry_def]
  refine Finset.sum_congr rfl fun w _ => ?_
  split_ifs with h
  · exact ite_eq_left h
  · exact ite_eq_right h

theorem park_route : push f (push H.park L.charge) v = push (Q).park L.charge (s.place v) := by
  rw [push_route s g m i, push_comp]
  rfl

theorem past_route :
    push f (fun t => (H.past t + degree H.pair t * (P.b * z) : ℕ)) v = (Q).past (s.place v) := by
  rw [push_route s g m i]
  change _ = (H.carried (assignment s g m i) (s.place v) : ℝ)
  simp only [carried, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, push]

theorem footprint_route : push f (fun t => (H.footprint t : ℝ)) v ≤ (Q).footprint (s.place v) := by
  have ext : push f (fun t => (H.tetherLoad t : ℝ)) v = (Q).tetherLoad (s.place v) := by
    rw [push_route s g m i]
    unfold tetherLoad
    erw [← exterior_comp, port_load]
  have add : push f (fun t => (H.footprint t : ℝ)) v =
      push f (fun t => (H.past t + degree H.pair t * (P.b * z) : ℕ)) v +
        push f (fun t => (H.tetherLoad t : ℝ)) v := by
    unfold push
    rw [← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    split_ifs
    · simp only [footprint, Nat.cast_add]; exact add_right_comm _ _ _
    · exact (add_zero _).symm
  erw [add, ext, past_route s g m hz hle i]
  simp only [footprint, Nat.cast_add]
  exact le_add_of_nonneg_right (Nat.cast_nonneg (α := ℝ) _)

end Unification.OmegaNetworks.Packing.HostNet
end

/-! # Splitting the recorded charge into core arity and frozen weight -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Template.Shows
open Coloring Packing Rounds
open scoped Classical
variable {F : Type} [Field F] {x y : Wire} {u : ℕ}
    {D : Template F} {r : D.format.obj} {Q : LocalTerm F x y D.scheme.h u} (s : D.Shows r Q)

def weight (a : Q.V × Cell D.scheme.h) :=
  D.load (D.counter r (s.host a.1) (cellIndex _ a.2))

theorem weight_eq (a : Q.V × Cell D.scheme.h) : s.weight a = push Q.frame.place Q.charge a := by
  rw [weight, s.amount]
  unfold push
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [s.vertex]
  simp only [s.host.injective.eq_iff, (cellIndex _).injective.eq_iff, ← Prod.ext_iff]
  congr

theorem weight_at (v : Q.diagram.V) : s.weight (Q.frame.place v) = Q.charge v := by
  rw [weight_eq]
  simp [push, Q.one.eq_iff]

theorem amount_at (v : Q.diagram.V) :
    D.load (D.counter r (s.pres.vertex v).1 (s.pres.vertex v).2.1) = Q.charge v := by
  rw [s.vertex]
  exact s.weight_at v

theorem occupied (hu : 0 < u) (i : B D.scheme.m) (j : B D.scheme.h) :
    0 < D.load (D.counter r i j) ↔ (i, j, 0) ∈ Set.range s.pres.vertex := by
  constructor
  · intro h
    by_contra hc
    have hz : D.load (D.counter r i j) = 0 := by
      rw [s.amount]
      refine Finset.sum_eq_zero fun v _ => ite_eq_right ?_
      rintro ⟨hi, hj⟩
      exact hc ⟨v, Prod.ext hi (Prod.ext hj (by rw [s.vertex]))⟩
    linarith
  · rintro ⟨v, hv⟩
    have := s.amount_at v
    rw [hv] at this
    rw [this]
    exact (Nat.cast_pos.mpr hu).trans_le (Q.floor v)

private theorem missing {J I : Type} [Fintype J] {f : J → I} {a : I} (l : J → ℝ)
    (h : ∀ j, f j ≠ a) : push f l a = 0 := by simp [push, h]

theorem frozen_weight (a : Q.V × Cell D.scheme.h) :
    push (fun t : Q.freeze.Fixed => Q.frame.place t.val) (fun t => Q.charge t.val) a =
      if D.frozen r (s.host a.1) then s.weight a else 0 := by
  by_cases h : ∃ v, Q.frame.place v = a
  · obtain ⟨v, rfl⟩ := h
    rw [s.weight_at]
    have hv := (s.frozen (Q.frame.place v).1).trans (Q.frame.keep v)
    by_cases f : Q.freeze.frozen v
    · rw [ite_eq_left (hv.mpr f)]
      let w : Q.freeze.Fixed := ⟨v, f⟩
      change push _ _ (Q.frame.place w.val) = Q.charge w.val
      simp [push, Q.one.eq_iff, Subtype.val_inj]
    · rw [ite_eq_right (mt hv.mp f)]
      exact missing _ fun j he => f (Q.one he ▸ j.property)
  · have ha v : Q.frame.place v ≠ a := fun he => h ⟨v, he⟩
    rw [s.weight_eq, missing Q.charge ha, ite_self]
    exact missing _ fun j => ha j.val

theorem mobile_weight (a : Q.V × Cell D.scheme.h) :
    push (fun t : Q.freeze.Core => Q.frame.place t.val) (fun t => (Q.diagram.arity t.val : ℝ)) a =
      if D.frozen r (s.host a.1) then 0 else max 0 (s.weight a - u) := by
  by_cases h : ∃ v, Q.frame.place v = a
  · obtain ⟨v, rfl⟩ := h
    rw [s.weight_at, s.charge, add_sub_cancel_right, max_eq_right (Nat.cast_nonneg _)]
    have hv := (s.frozen (Q.frame.place v).1).trans (Q.frame.keep v)
    by_cases f : Q.freeze.frozen v
    · rw [ite_eq_left (hv.mpr f)]
      exact missing _ fun j he => j.property ((Q.one he).symm ▸ f)
    · rw [ite_eq_right (mt hv.mp f)]
      let w : Q.freeze.Core := ⟨v, f⟩
      change push _ _ (Q.frame.place w.val) = (Q.diagram.arity w.val : ℝ)
      simp [push, Q.one.eq_iff, Subtype.val_inj]
  · have ha v : Q.frame.place v ≠ a := fun he => h ⟨v, he⟩
    rw [s.weight_eq, missing Q.charge ha, max_eq_left (sub_nonpos.mpr (Nat.cast_nonneg _)), ite_self]
    exact missing _ fun j => ha j.val

end Unification.OmegaNetworks.Assembly.Template.Shows
end

/-! # The core encoded by a cut presentation -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Template.Shows
open Coloring Packing Rounds
open scoped Classical
variable {F : Type} [Field F] {x y : Wire} {u : ℕ}
    {D : Template F} {r : D.format.obj} {Q : LocalTerm F x y D.scheme.h u}
    (s : D.Shows r Q) (hu : 0 < u) (L : Fringe Q.freeze.x Q.freeze.y Q.freeze.Fixed)
    (hL : L.tensor = Q.freeze.border.tensor) (hc : L.charge = fun i => Q.charge i.val)

local notation "G" => Q.frame.hostOf hu L hL s.packets
local notation "Y" => D.cut u L.scale
local notation "t" => D.remove u L.scale r

include hc in
private theorem park_at (v : Q.V) (i : Cell D.scheme.h) :
    (Y).park ((Y).counter t (s.host v) (cellIndex _ i)) = push (G).park L.charge (v, i) := by
  have hf := s.frozen_weight (v, i)
  rw [← hc] at hf
  refine Eq.trans ?_ hf.symm
  simp only [weight, Template.counter, Template.cut, Template.remove, Equiv.symm_apply_apply]

include hc in
private theorem load_at (v : Q.V) (i : Cell D.scheme.h) :
    (Y).load ((Y).counter t (s.host v) (cellIndex _ i)) = (G).load v i := by
  have h := HostNet.load_eq (G) (v, i)
  rw [show (G).past (v, i) = 0 from rfl, Nat.cast_zero, mul_zero, add_zero] at h
  have hf := s.frozen_weight (v, i)
  rw [← hc] at hf
  refine Eq.trans ?_ h.symm
  change _ = push (fun j : Q.freeze.Core => Q.frame.place j.val) (fun j => (Q.diagram.arity j.val : ℝ)) (v, i)
    + L.scale * push (fun j : Q.freeze.Fixed => Q.frame.place j.val) L.charge (v, i)
  rw [s.mobile_weight, hf]
  simp only [weight, Template.counter, Template.cut, Template.remove, Equiv.symm_apply_apply]
  split <;> simp only [zero_add, mul_zero, add_zero]

def encode : (Y).Encodes t (G) where
  post := s.posting hu L hL
  block _ := rfl
  live := s.live
  frozen := s.frozen
  closed := s.closed
  reciprocal := s.reciprocal
  edge := s.edge
  core := s.core
  load := s.load_at hu L hL hc
  park := s.park_at hu L hL hc
  past _ _ := rfl

theorem span (j : (s.encode hu L hL hc).post.toPresentation.BorderSpan) :
    (s.encode hu L hL hc).post.toPresentation.borderWidth j = u :=
  s.pres.freeze_borderWidth Q.freeze (D.mobile r) s.kept s.uniform j

end Unification.OmegaNetworks.Assembly.Template.Shows
end

/-! # Exterior payload height of a presented board -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Template.Presents
open Coloring
open scoped Classical

variable {F : Type} [Field F] {a b : Wire} {D : Template F}
  {r : D.format.obj} {P : Rounds.Board F a b D.scheme.h} (p : D.Presents r P)

include p in
/-- A host has at most one station in each block. Index an exterior bit
by its block and its ordinal among all ports of that station. -/
theorem fits {t : ℕ} (bound : ∀ v, P.diagram.arity v ≤ 2 ^ t) :
    D.scheme.Fits r.1 (2 ^ D.scheme.m + wd a + wd b) (D.scheme.h + t) := by
  refine p.pres.fits le_rfl fun i => ?_
  let e := Equiv.ofBijective p.pres.toSeating.atPin p.pres.toSeating.atPin_bijective
  let locate (q : D.scheme.fiber r.1 i) := e.symm q.val.val
  have loc (q : D.scheme.fiber r.1 i) : (p.pres.vertex (locate q).1).1 = i :=
    (congrArg (fun z => z.1.1.1) (e.apply_symm_apply q.val.val)).trans q.property
  let rank (v : P.diagram.V) : P.diagram.Port v ↪ B t :=
    Classical.choice (Function.Embedding.nonempty_of_card_le
      (by simpa [Diagram.Port, Diagram.arity] using bound v))
  let encode (q : Σ v, P.diagram.Port v) := ((p.pres.vertex q.1).2.1, rank q.1 q.2)
  have eq_of_code (q s : Σ v, P.diagram.Port v)
      (he : (p.pres.vertex q.1).1 = (p.pres.vertex s.1).1) (hh : encode q = encode s) : q = s := by
    obtain ⟨v, k⟩ := q
    obtain ⟨w, l⟩ := s
    have hv : v = w := p.pres.vertex.injective (Prod.ext he
      (Prod.ext (congrArg (fun z : B D.scheme.h × B t => z.1) hh) (by rw [p.vertex, p.vertex])))
    subst w
    exact congrArg (Sigma.mk v) ((rank v).injective (congrArg Prod.snd hh))
  have hinj : Function.Injective (encode ∘ locate) := fun q s h =>
    Subtype.ext (Subtype.ext (e.symm.injective (eq_of_code _ _ ((loc q).trans (loc s).symm) h)))
  simpa [Scheme.load, pow_add] using Fintype.card_le_of_injective _ hinj

end Unification.OmegaNetworks.Assembly.Template.Presents
end

/-! # Encoding arity, parked charge, and accumulated history in one word -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Template
open Coloring Packing
open scoped Classical

structure Meter where
  count : ℕ
  load : B count → ℝ
  park : B count → ℝ
  past : B count → ℕ
  encode : ℕ → ℝ → ℕ → B count

namespace Meter
variable {F T : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {h u : ℕ}
  (M : Meter) (H : HostNet F L h u)

def read (w : H.V × Cell h) :=
  M.encode (H.tetherLoad w + Packing.degree H.pair w * u) (push H.park L.charge w) (H.past w)

def Valid : Prop :=
  ∀ w, M.load (M.read H w) = H.load w.1 w.2 ∧
    M.park (M.read H w) = push H.park L.charge w ∧ M.past (M.read H w) = H.past w

end Meter
end Unification.OmegaNetworks.Assembly.Template
end

/-! # Bounded integer counters for arity, parked charge, and history -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Template.Meter
open Coloring Packing
open scoped Classical

private abbrev words (n : ℕ) := B n × B n × B n

private def pack (n : ℕ) : words n ≃ B (3 * n) := Fintype.equivOfCardEq (by
  simp only [words, Fintype.card_prod, Fintype.card_fin, ← pow_add]
  congr 1; omega)

private def word (n x : ℕ) : B n := if h : x < 2 ^ n then ⟨x, h⟩ else 0

private theorem exact_word {n x : ℕ} (h : x < 2 ^ n) : (word n x).val = x := by simp [word, h]

def bounded (n : ℕ) (scale rate : ℝ) : Meter where
  count := 3 * n
  load i := let w := (pack n).symm i
            w.1.val + scale * w.2.1.val + rate * w.2.2.val
  park i := ((pack n).symm i).2.1.val
  past i := ((pack n).symm i).2.2.val
  encode a p c := pack n (word n a, word n ⌊p⌋₊, word n c)

variable {F T : Type} [Fintype T] {x y : Wire} {L : Fringe x y T} {h u : ℕ}
  (G : HostNet F L h u)

theorem bounded_valid (n : ℕ) (rate : ℝ) (hr : G.rate = rate)
    (hi : ∀ v, G.footprint v < 2 ^ n)
    (hp : ∀ v, ∃ j : ℕ, j < 2 ^ n ∧ push G.park L.charge v = j) :
    (bounded n L.scale rate).Valid G := by
  intro v
  obtain ⟨j, hj, hp⟩ := hp v
  have ha : G.tetherLoad v + Packing.degree G.pair v * u < 2 ^ n := by
    have := hi v; unfold HostNet.footprint at this; omega
  have hc : G.past v < 2 ^ n := by
    have := hi v; unfold HostNet.footprint at this; omega
  simp only [read, bounded, hp, Nat.floor_natCast, Equiv.symm_apply_apply, exact_word ha,
    exact_word hj, exact_word hc, HostNet.load, hr, Prod.mk.eta, Nat.cast_add, Nat.cast_mul, and_self]

theorem parked (n : ℕ) (hl : ∀ v i, G.load v i < L.scale * (2 : ℝ) ^ n)
    (charge : ∀ t, ∃ x : ℕ, L.charge t = x) (v : G.V × Cell h) :
    ∃ j : ℕ, j < 2 ^ n ∧ push G.park L.charge v = j := by
  choose f hf using charge
  let j := ∑ t, if G.park t = v then f t else 0
  have hj : push G.park L.charge v = (j : ℝ) := by
    simp only [push, j, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, hf]
  refine ⟨j, ?_, hj⟩
  have he : L.scale * j ≤ G.load v.1 v.2 := by
    unfold HostNet.load
    rw [hj]
    exact (le_add_of_nonneg_left (by positivity)).trans
      (le_add_of_nonneg_right (mul_nonneg G.rate_nonneg (Nat.cast_nonneg _)))
  have hh := lt_of_mul_lt_mul_left (he.trans_lt (hl _ _)) L.pos.le
  exact_mod_cast hh

theorem valid_of_charge (n : ℕ) (B : ℝ)
    (mass : G.mass ≤ L.cap) (load : ∀ v i, G.load v i ≤ B)
    (scale : B < L.scale * (2 : ℝ) ^ n) (size : (2 : ℝ) ^ L.discount * B < (2 : ℝ) ^ n)
    (charge : ∀ t, ∃ x : ℕ, L.charge t = x) :
    (bounded n L.scale (1 / (2 : ℝ) ^ L.discount)).Valid G := by
  refine bounded_valid G n _ (ite_eq_left mass) ?_ ?_
  · intro v
    have hv := (G.footprint_le mass v).trans (mul_le_mul_of_nonneg_left (load v.1 v.2) (by positivity))
    exact_mod_cast hv.trans_lt size
  · exact parked G n (fun v i => (load v i).trans_lt scale) charge

end Unification.OmegaNetworks.Assembly.Template.Meter
end

/-! # Keeping host metadata while withdrawing isolated scalars -/

noncomputable section
namespace Unification.OmegaNetworks
open Assembly Coloring
open scoped Classical

variable {F : Type} [Field F] {x y : Wire}

namespace Assembly.Template
variable (T : Template F)

abbrev sweep : Template F := { T with scheme := T.scheme.sweep }

variable {T} {Z : Type} [Fintype Z] {L : Packing.Fringe x y Z} {u : ℕ}
  {r : T.format.obj} {G : Packing.HostNet F L T.scheme.h u}

def Encodes.sweep (e : T.Encodes r G) : T.sweep.Encodes r G.sweep :=
  { e with post := e.post.sweep }

end Assembly.Template

end Unification.OmegaNetworks
end

/-! # Combining short controller records and reading neighboring headers -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly
open Coloring

variable {F : Type} [Field F] {u m n k : ℕ} {L : Set (Table F)} {A D E : Format}

theorem Map.pair {f : A.obj → D.obj} {g : A.obj → E.obj} (hu : 3 ≤ u)
    (hf : Map F u L A D f m) (hg : Map F u L A E g n) :
    Map F u L A (.pair D E) (fun x => (f x, g x)) (20 * A.width + m + n) := by
  have h : Circuit F A (.pair A A) (fun x => (x, x)) (5 * A.width) := by
    refine (Circuit.project (D := .pair A A) (Sum.elim id id) ?_).mono ?_
    · rintro x (i|i) <;> rfl
    · simp only [Format.width_pair]; omega
  exact ((Map.circuit hu h).comp (hf.par hg)).mono (by omega)

theorem Map.project {f : A.obj → D.obj} (hu : 3 ≤ u) (e : D.pins → A.pins)
    (he : ∀ x i, D.code (f x) i = A.code x (e i)) :
    Map F u L A D f (4 * (A.width + 2 * D.width)) := Map.circuit hu (Circuit.project e he)

theorem Map.cheap {h b d : ℕ} {f : A.obj → D.obj} (hu : 3 ≤ u) (hf : Cheap F h b A D f d) :
    Map F u L A D f (4 * (2 ^ h * (100 + b) ^ d)) := by
  obtain ⟨_, ht, hc⟩ := hf
  exact Map.circuit hu (ht.mono (by omega))

namespace Template

variable (D : Template F) (k : ℕ)
abbrev Depths := Mixing.Num D.scheme.m k
abbrev Next := Mixing.Matrix D.scheme.m D.scheme.d k
abbrev NetworkDepths := D.format.pair (D.Depths k)
private abbrev Queries := (D.Depths k).pair (.vec D.scheme.d (Perm D.scheme.m))

def nearDepth (x : (D.NetworkDepths k).obj) : (D.Next k).obj :=
  fun i j => x.2 (D.nav x.1 i j)

def nearCost := 4 * ((D.NetworkDepths k).width + 2 * (D.Queries k).width) +
  4 * (2 ^ D.scheme.m * (100 + (D.scheme.m + k + 2 ^ D.scheme.d)) ^ 12)

theorem near_net (hu : 3 ≤ u) :
    Map F u L (D.NetworkDepths k) (D.Next k) (D.nearDepth k) (D.nearCost k) := by
  let X := D.NetworkDepths k
  let Y := D.Queries k
  let b := D.scheme.m + k + 2 ^ D.scheme.d
  have prep : Map F u L X Y (fun x => (x.2, fun i j => D.nav x.1 j i)) (4 * (X.width + 2 * Y.width)) := by
    apply Map.project hu (Sum.elim Sum.inr (fun t => .inl (.inl (t.2.1, .inl (t.1, t.2.2)))))
    rintro x (i|i) <;> rfl
  have he : 0 < 2 ^ D.scheme.d := by positivity
  have hn := Cheap.neighbors F (.addr k) D.scheme.m b D.scheme.d
    (by unfold b; omega) (by rw [Format.width_addr]; unfold b; omega) (by unfold b; omega)
  exact prep.comp (Map.cheap hu hn)

end Template
end Unification.OmegaNetworks.Assembly
end

/-! # Formats and costs for computing the mixer and depth records -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Template.Mix
open Coloring
variable {F : Type} (T : Template F) (k d : ℕ)
local notation "m" => T.scheme.m
local notation "h" => T.scheme.h
local notation "b" => T.scheme.d

abbrev Sources := Format.vec m (.vec h T.MixSource)
abbrev Digits := Format.vec h (T.Summand d)
abbrev Split := Format.pair (Mixing.Num h d) (Mixing.Matrix h b T.CounterBits)
abbrev Stats := Format.vec m (T.Statistics k)
abbrev Window := Format.pair .bit ((Group.Flags b).pair (.pair (.addr k) (Mixing.Num b k)))
abbrev Windows := Format.vec m (Window T k)
abbrev Travel := (T.NetworkDepths k).pair (T.Depths k)
abbrev Heads := Format.vec T.widthCols (Mixing.Header k)
abbrev Sides := Format.pair (.vec m (Heads T k)) (Mixing.Matrix m h T.profileBits)
abbrev First := T.format.pair (Stats T k)
abbrev Both := (First T k).pair (T.Depths k)

def project (A B : Format) := 4 * (A.width + 2 * B.width)

def arity := 3 + T.MixSource.width + (T.Summand d).width + (d + h) + k +
  (Window T k).width + (Heads T k).width + T.profileBits + Mixing.arity T.widthCols h k T.profileBits d

def localCost := 2 ^ h * (1 + arity T k d) + project (Digits T d) (Split T d) +
  (4 * (2 ^ h * (100 + d) ^ 5) + (1 + arity T k d) + 4 * Mixing.collectCost h b T.CounterBits)

def tallyCost := project T.format (Sources T) + 2 ^ m * localCost T k d

def gatherCost := 24 * (Travel T k).width + project (Travel T k) (T.NetworkDepths k) +
  T.nearCost k + project ((Travel T k).pair (T.Next k)) (Windows T k)

def waveCost (n : ℕ) := project (T.NetworkDepths k) (T.Depths k) +
  n * (24 * (T.NetworkDepths k).width + gatherCost T k + 2 ^ m * (1 + arity T k d))

def profileCost := 20 * (T.NetworkDepths k).width +
  (project (T.NetworkDepths k) (Travel T k) + gatherCost T k + 2 ^ m * (1 + arity T k d)) +
  (project (T.NetworkDepths k) (Sources T) + 2 ^ m * (2 ^ h * (1 + arity T k d))) +
  project (Sides T k) (T.profileShape k)

def cost (n : ℕ) := 48 * T.format.width + tallyCost T k d +
  24 * (First T k).width + project (First T k) (T.NetworkDepths k) + waveCost T k d n +
  20 * (Both T k).width + project (Both T k) (T.NetworkDepths k) + profileCost T k d +
  Mixing.extractionCost m T.widthCols h k T.profileBits d + Mixing.cost (m + T.widthCols) h k d +
  project (Both T k) (Stats T k)

end Unification.OmegaNetworks.Assembly.Template.Mix
end

/-! # The short tables used to select a mixer -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Template.Mix
open Coloring
variable {F : Type} (T : Template F) (k d : ℕ)
local notation "m" => T.scheme.m
local notation "h" => T.scheme.h
local notation "b" => T.scheme.d

structure Params where
  a : ℕ
  u : ℕ
  Δ : ℕ
  D : ℕ
  Z : ℕ
  g : ℕ
  W : ℝ

variable (C : Params)

def step (z : (Window T k).obj) : B k :=
  Fin.ofNat _ (Mixing.update C.Δ C.D z.2.1 z.2.2.1.val (fun j => (z.2.2.2 j).val))

def heads (z : (Window T k).obj) : (Heads T k).obj := T.heads z.1 z.2.2.1 z.2.2.2

def pack (z : T.MixSource.obj) : B T.profileBits := (Match.rowIndex _ _).symm z

variable [Field F]
open scoped Classical

abbrev election := Mixing.rowKeys C.g (T.getLoad C.u C.Z d) F h k

def keys :=
  insert (Mixing.graph F T.MixSource (T.Summand d) (T.summand C.Z d))
  (insert (Mixing.graph F (.addr (d + h)) (.addr k) (request C.a C.Z k C.W))
  (insert (Mixing.graph F (Window T k) (.addr k) (step T k C))
  (insert (Mixing.graph F (Window T k) (Heads T k) (heads T k))
  (insert (Mixing.graph F T.MixSource (.addr T.profileBits) (pack T))
    (election T k d C)))))

theorem few : (keys T k d C).card ≤ 12 := by
  unfold keys
  iterate 5
    apply (Finset.card_insert_le _ _).trans
    apply Nat.add_le_add_right
  exact Mixing.rowKeys_size ..

theorem narrow {v : Table F} (hv : v ∈ keys T k d C) :
    wd v.1 + wd v.2.1 ≤ arity T k d := by
  unfold arity
  simp only [keys, Finset.mem_insert] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | hv
  · simp only [Mixing.graph, lookup, wd_word]; omega
  · simp only [Mixing.graph, lookup, wd_word, Format.width_addr]; omega
  · simp only [Mixing.graph, lookup, wd_word, Format.width_addr]; omega
  · simp only [Mixing.graph, lookup, wd_word]; omega
  · simp only [Mixing.graph, lookup, wd_word, Format.width_addr]; omega
  · exact (Mixing.rowKeys_arity _ _ hv).trans (Nat.le_add_left ..)

variable {u : ℕ} {L : Set (Table F)} (ha : arity T k d ≤ u) (hl : (keys T k d C : Set _) ⊆ L)

omit [Field F] in
include ha in
theorem three : 3 ≤ u := by unfold arity at ha; omega

include ha hl in
theorem gate (A D : Format) (f : A.obj → D.obj) (hf : Mixing.graph F A D f ∈ keys T k d C) :
    Map F u L A D f (1 + arity T k d) := by
  have hb : A.width + D.width ≤ arity T k d := by
    simpa only [Mixing.graph, lookup, wd_word] using narrow T k d C hf
  exact (Mixing.gate (hb.trans ha) (hl hf)).mono (by omega)

end Unification.OmegaNetworks.Assembly.Template.Mix
end

/-! # Summing the scaled load and contact counts at each host -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Template.Mix
open Coloring
variable {F : Type} (T : Template F) (k d : ℕ)
local notation "m" => T.scheme.m
local notation "h" => T.scheme.h
local notation "b" => T.scheme.d
variable [Field F] (C : Params) {u : ℕ} {L : Set (Table F)}
  (ha : arity T k d ≤ u) (hl : (keys T k d C : Set _) ⊆ L)
open scoped Classical

def readSource : (Sources T).pins → T.format.pins
  | (i, j, .inl x) => .inl (i, .inr (j, x))
  | (i, j, .inr x) => .inr (i, .inr (.inr (j, x)))

omit [Field F] in
theorem source_read (r : T.format.obj) (i : (Sources T).pins) :
    (Sources T).code (T.source r) i = T.format.code r (readSource T i) := by
  rcases i with ⟨i, j, x|x⟩ <;> rfl

include ha hl in
private theorem summary_net :
    Map F u L (.vec h T.MixSource) (T.Statistics k) (T.summary C.a C.Z k d C.W)
      (localCost T k d) := by
  have hu := three T k d ha
  have h₁ := gate T k d C ha hl T.MixSource (T.Summand d) (T.summand C.Z d)
    (Finset.mem_insert_self ..)
  have h₂ := gate T k d C ha hl (.addr (d + h)) (.addr k) (request C.a C.Z k C.W)
    (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
  have split : Map F u L (Digits T d) (Split T d) (fun q => (fun j => (q j).1, fun j => (q j).2))
      (project (Digits T d) (Split T d)) := by
    refine Map.project hu (Sum.elim (fun p => (p.1, .inl p.2)) (fun p => (p.1, .inr p.2))) ?_
    rintro q (i|i) <;> rfl
  have h₃ := (Map.cheap (L:=L) hu (cheap_total F h d)).comp h₂
  have h₄ := Map.circuit (L:=L) hu (Mixing.collect_net F h b T.CounterBits)
  exact ((Map.vec (t:=h) _ (fun _ => h₁)).comp split).comp (h₃.par h₄)

def tally (r : T.format.obj) : (Stats T k).obj := fun v =>
  (T.startDepth C.a C.Z k d C.W r v, T.unitCount r v)

include ha hl in
theorem tally_net : Map F u L T.format (Stats T k) (tally T k d C) (tallyCost T k d) := by
  have prep := Map.project (L:=L) (three T k d ha) (readSource T) (source_read T)
  exact prep.comp (Map.vec _ (fun _ => summary_net T k d C ha hl))

end Unification.OmegaNetworks.Assembly.Template.Mix
end

/-! # Propagating the base depths through the host graph -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Template.Mix
open Coloring
variable {F : Type} (T : Template F) (k d : ℕ)
local notation "m" => T.scheme.m
local notation "h" => T.scheme.h
local notation "b" => T.scheme.d
variable [Field F] (C : Params) {u : ℕ} {L : Set (Table F)}
  (ha : arity T k d ≤ u) (hl : (keys T k d C : Set _) ⊆ L)
open scoped Classical

def gather (x : (Travel T k).obj) : (Windows T k).obj :=
  fun v => (T.live x.1.1 v, T.flags x.1.1 v, x.1.2 v, x.2 ∘ T.nav x.1.1 v)

theorem gather_net (hu : 3 ≤ u) : Map F u L (Travel T k) (Windows T k) (gather T k)
    (gatherCost T k) := by
  let A := Travel T k
  let B := T.NetworkDepths k
  let D := A.pair (T.Next k)
  have pick : Map F u L A B (fun x => (x.1.1, x.2)) (project A B) := by
    apply Map.project hu (Sum.elim (fun i => .inl (.inl i)) Sum.inr)
    rintro x (i|i) <;> rfl
  let f (x : D.obj) (v : Coloring.B m) := (T.live x.1.1.1 v, T.flags x.1.1.1 v, x.1.1.2 v, x.2 v)
  have last : Map F u L D (Windows T k) f (project D (Windows T k)) := by
    let j : (Windows T k).pins → D.pins
      | (v, .inl i) => .inl (.inl (.inl (.inr (v, .inl (.inl i)))))
      | (v, .inr (.inl i)) => .inl (.inl (.inl (.inr (v, .inr (.inl i)))))
      | (v, .inr (.inr (.inl i))) => .inl (.inl (.inr (v, i)))
      | (v, .inr (.inr (.inr i))) => .inr (v, i)
    apply Map.project hu j
    rintro x ⟨v, i|i|i|i⟩ <;> rfl
  have mid := (Map.circuit hu (Circuit.id F A)).pair hu (pick.comp (T.near_net k hu))
  exact (mid.comp last).mono (by unfold gatherCost; dsimp only [A, B, D]; omega)

def wave (n : ℕ) (x : (T.NetworkDepths k).obj) :=
  Mixing.wave C.Δ C.D (T.nav x.1) (T.flags x.1) x.2 n

include ha hl in
theorem wave_net (n : ℕ) : Map F u L (T.NetworkDepths k) (T.Depths k) (wave T k C n)
    (waveCost T k d n) := by
  have hu := three T k d ha
  induction n with
  | zero =>
    rw [waveCost, zero_mul, add_zero]
    exact Map.project hu Sum.inr (fun _ _ => rfl)
  | succ n ih =>
    have g := gate T k d C ha hl (Window T k) (.addr k) (step T k C) (by simp [keys])
    have upd := (gather_net T k hu).comp (Map.vec (t:=m) _ (fun _ => g))
    have data := (Map.circuit hu (Circuit.id F (T.NetworkDepths k))).pair hu ih
    exact (data.comp upd).mono (by unfold waveCost; rw [Nat.succ_mul n]; omega)

end Unification.OmegaNetworks.Assembly.Template.Mix
end

/-! # Preparing the matrix of rows used by the mixer election -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Template.Mix
open Coloring
variable {F : Type} (T : Template F) (k d : ℕ)
local notation "m" => T.scheme.m
local notation "h" => T.scheme.h
local notation "b" => T.scheme.d
variable [Field F] (C : Params) {u : ℕ} {L : Set (Table F)}
  (ha : arity T k d ≤ u) (hl : (keys T k d C : Set _) ⊆ L)
open scoped Classical

include ha hl in
theorem profile_net : Map F u L (T.NetworkDepths k) (T.profileShape k) (fun x => T.profile x.1 x.2)
    (profileCost T k d) := by
  have hu := three T k d ha
  let A := T.NetworkDepths k
  have dup : Map F u L A (Travel T k) (fun x => (x, x.2)) (project A (Travel T k)) := by
    apply Map.project hu (Sum.elim id Sum.inr)
    rintro x (j|j) <;> rfl
  have head := gate T k d C ha hl (Window T k) (Heads T k) (heads T k) (by simp [keys])
  have first := (dup.comp (gather_net T k hu)).comp (Map.vec (t:=m) _ (fun _ => head))
  have data : Map F u L A (Sources T) (fun x => T.source x.1) (project A (Sources T)) :=
    Map.project hu (Sum.inl ∘ readSource T) (fun x i => source_read T x.1 i)
  have encode := gate T k d C ha hl T.MixSource (.addr T.profileBits) (pack T) (by simp [keys])
  have second := data.comp (Map.vec (t:=m) _ (fun _ => Map.vec (t:=h) _ (fun _ => encode)))
  have zip : Map F u L (Sides T k) (T.profileShape k) (fun x v => (x.1 v, x.2 v))
      (project (Sides T k) (T.profileShape k)) := by
    apply Map.project (A:=Sides T k) hu (fun p : (T.profileShape k).pins => p.2.elim (fun i => .inl (p.1, i)) (fun i => .inr (p.1, i)))
    rintro x ⟨v, i|i⟩ <;> rfl
  exact (Map.pair hu first second).comp zip

end Unification.OmegaNetworks.Assembly.Template.Mix
end

/-! # Joint circuit for the elected mixer, final depths and contact totals -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Template.Mix
open Coloring
variable {F : Type} (T : Template F) (k d : ℕ)
local notation "m" => T.scheme.m
local notation "h" => T.scheme.h
local notation "b" => T.scheme.d
variable [Field F] (C : Params) {u : ℕ} {L : Set (Table F)}
  (ha : arity T k d ≤ u) (hl : (keys T k d C : Set _) ⊆ L)
open scoped Classical

def prepare (t : ℕ) (hk : h < 2 ^ k) (r : T.format.obj) : (History.Reset.Tile.pair T k).obj :=
  (r, T.mixerChoice C.a t C.Δ C.D C.u C.g C.Z k d hk C.W r,
    fun v => (T.baseDepth C.a t C.Δ C.D C.Z k d C.W r v, T.unitCount r v))

include ha hl in
theorem prepare_net (t : ℕ) (hk : h < 2 ^ k) :
    Map F u L T.format (History.Reset.Tile.pair T k) (prepare T k d C t hk) (cost T k d (h - t - C.a)) := by
  have hu := three T k d ha
  let A := First T k
  let D := Both T k
  let Y := T.NetworkDepths k
  have start : Map F u L A Y (fun x => (x.1, fun v => (x.2 v).1)) (project A Y) := by
    apply Map.project hu (Sum.map id (fun p => (p.1, .inl p.2)))
    rintro q (i|⟨i, j⟩) <;> rfl
  have select : Map F u L D Y (fun x => (x.1.1, x.2)) (project D Y) := by
    apply Map.project hu (Sum.map Sum.inl id)
    rintro q (i|i) <;> rfl
  have stats : Map F u L D (Stats T k) (fun x v => (x.2 v, (x.1.2 v).2)) (project D (Stats T k)) := by
    apply Map.project (A:=D) hu (fun p : (Stats T k).pins => p.2.elim (fun i => .inr (p.1, i)) (fun i => .inl (.inr (p.1, .inr i))))
    rintro q ⟨i, j|j⟩ <;> rfl
  have input := Map.circuit (L:=L) hu (Circuit.id F T.format)
  have sums := Map.pair hu input (tally_net T k d C ha hl)
  have run := start.comp (wave_net T k d C ha hl (h - t - C.a))
  have mid := sums.comp (Map.pair hu (Map.circuit hu (Circuit.id F A)) run)
  have prof := select.comp (profile_net T k d C ha hl)
  have keys' : (election T k d C : Set (Table F)) ⊆ L := by
    intro i hi
    apply hl
    iterate 5 apply Finset.mem_insert_of_mem
    exact hi
  have win := Mixing.elect_records («m»:=m) C.g (T.getLoad C.u C.Z d) hk
    ((Nat.le_add_left ..).trans ha) keys'
  have elect := mid.comp (Map.pair hu (prof.comp win) stats)
  exact (Map.pair hu input elect).mono (by unfold cost; dsimp only [A, D, Y, First, Both]; omega)

end Unification.OmegaNetworks.Assembly.Template.Mix
end

/-!
# The opposite end of an emitted wire

A visible supply was issued within two hops, and both endpoints are
within two hops of that issuer. Four more hops recover the compact
dictionary at the opposite end.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly

open Coloring Packing
open scoped Classical

namespace Window

private theorem node_append {V X : Type} {d h e ℓ : ℕ} (α : Env V X d h e ℓ) (p q : List (B d)) :
    α.node (q ++ p) = ({ α with root := α.node p } : Env V X d h e ℓ).node q := by
  simp only [Env.node, visit, List.foldr_append]

theorem Agree.reroot {V W X : Type} {d h e ℓ n m : ℕ} {α : Env V X d h e ℓ} {β : Env W X d h e ℓ}
    {v : V} {w : W} (h : Agree α β (m + n)) (hr : Related α β n v w) :
    Agree { α with root := v } { β with root := w } m := by
  obtain ⟨p, hp, rfl, rfl⟩ := hr
  have bound (q : List (B d)) (hq : q.length ≤ m) : (q ++ p).length ≤ m + n := by
    rw [List.length_append]; exact Nat.add_le_add hq hp
  constructor
  · intro q r hq hr
    simpa only [node_append] using h.same _ _ (bound q hq) (bound r hr)
  · intro q hq
    simpa only [node_append] using h.data _ (bound q hq)
  · intro q hq
    simpa only [node_append] using h.recv _ (bound q hq)
  · intro q hq
    simpa only [node_append] using h.extra _ (bound q hq)

end Window

namespace State
open Window Navigation.Emission

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F} {a h z Δ D k : ℕ} {B' : ℝ}
  (u : State S P a h z Δ D k B')

abbrev endAt (t : u.g.Supply u.m P u.i) (s : Bool) :=
  cond s (u.g.contact u.m u.col t).2 (u.g.contact u.m u.col t).1

abbrev nameAt (t : u.g.Supply u.m P u.i) (s : Bool) := u.q.supplyKey u.g u.m u.col P u.i t s

private theorem in_window (t : u.g.Supply u.m P u.i) (s : Bool) (he : u.endAt t s = u.v) :
    (u.c.event P u.i t).1.1 ∈ u.env.issuers := by
  have hw := u.q.window_supply u.g u.m u.col P u.i t s
  change _ ∈ u.q.neighborhood (u.endAt t s).1 at hw
  rw [he] at hw
  rcases t with ⟨t, j, i⟩ | ⟨t, i⟩ <;> exact hw

variable {u} {v : State S P a h z Δ D k B'} {n : ℕ}

private theorem Same.matched (e : u.Same v n) (hn : 4 ≤ n)
    (s : u.g.Supply u.m P u.i) (b : Bool) (hs : u.endAt s b = u.v) :
    ∃ t : v.g.Supply v.m P v.i, v.endAt t b = v.v ∧ ∀ c,
      u.nameAt s c = v.nameAt t c ∧ Names u.env v.env (u.c.site (u.endAt s c)) (v.c.site (v.endAt t c)) := by
  let A := e.agree.restrict hn
  let j := u.c.event P u.i s
  obtain ⟨w, _, hw⟩ := Related.issuers (β := v.env) (u.in_window s b hs)
  let j' := ((w, j.1.2), j.2)
  have enable := A.enabled hw (fun x i => profileOf P (x.2 i)) j.1.2 j.2
  have ok := (u.c.enabled_iff P u.i (profileOf P ∘ u.selector) u.code j).mpr ⟨s, rfl⟩
  obtain ⟨t, ht⟩ := (v.c.enabled_iff P v.i (profileOf P ∘ v.selector) v.code j').mp (enable.symm.trans ok)
  have keys (c) : u.nameAt s c = v.nameAt t c := by
    have H := A.supplies hw (by decide) u.col j.1.2 j.2
    change u.env.supplies u.col j = v.env.supplies u.col j' at H
    refine (u.p.supply_key u.hu a u.ha u.g u.m u.ctl u.i s c).trans ?_
    refine Eq.trans ?_ (v.p.supply_key v.hu a v.ha v.g v.m v.ctl v.i t c).symm
    change supply u.col (u.env.supplies u.col j) j.2 c =
      supply v.col (v.env.supplies v.col (v.c.event P v.i t)) (v.c.event P v.i t).2 c
    rw [ht, H, e.layout]
  have sites (c) : Names u.env v.env (u.c.site (u.endAt s c)) (v.c.site (v.endAt t c)) := by
    have hu := u.p.newAt_eq u.hu a u.ha u.g u.m u.ctl u.i s c
    have hv := v.p.newAt_eq v.hu a v.ha v.g v.m v.ctl v.i t c
    change newAt u.env.nav u.env.data u.col j c = u.c.site (u.endAt s c) at hu
    change newAt v.env.nav v.env.data v.col (v.c.event P v.i t) c = v.c.site (v.endAt t c) at hv
    rw [← hu, ← hv, ht, ← e.layout]
    exact A.newAt hw u.col j.1.2 j.2 c
  have root : Names u.env v.env (u.c.site u.v) (v.c.site v.v) :=
    ⟨related_root.widen (by decide), e.key⟩
  exact ⟨t, v.c.site.injective ((A.identical (sites b) root).mp (congrArg u.c.site hs)),
    fun c => ⟨keys c, sites c⟩⟩

/-- Keep the diagram and its choices fixed, changing only the queried site. -/
abbrev recenter (u : State S P a h z Δ D k B') (x : Site (u.G.V × Cell a) (h - a)) :=
  { u with v := x }

theorem Same.supply_remote (e : u.Same v n) (hn : 8 ≤ n)
    {s : u.g.Supply u.m P u.i} {t : v.g.Supply v.m P v.i} {b : Bool}
    (hs : u.endAt s b = u.v) (ht : v.endAt t b = v.v) (he : u.nameAt s b = v.nameAt t b) :
    u.nameAt s (!b) = v.nameAt t (!b) ∧
      Related u.env v.env 4 (u.endAt s (!b)).1 (v.endAt t (!b)).1 ∧
      (u.recenter (u.endAt s (!b))).Same (v.recenter (v.endAt t (!b))) 4 := by
  obtain ⟨q, hq, h⟩ := e.matched (by omega) s b hs
  have ha : v.H.anchor v.g v.m v.col (Navigation.supplyAtom (G := v.H) v.g v.m P v.i q b) =
      v.H.anchor v.g v.m v.col (Navigation.supplyAtom (G := v.H) v.g v.m P v.i t b) := by
    have eq := Navigation.supply_anchor (G := v.H) v.g v.m v.col P v.i
    exact (eq q b).trans ((hq.trans ht.symm).trans (eq t b).symm)
  have hqt := v.q.supply_unique v.g v.m v.col P v.i ha ((h b).1.symm.trans he)
  have : q = t := congrArg Prod.fst hqt
  subst q
  obtain ⟨hk, hr, hi⟩ := h (!b)
  exact ⟨hk, hr, (e.agree.restrict hn).reroot (m := 4) hr, e.layout, hi⟩

end State
end Unification.OmegaNetworks.Assembly
end

/-! # Local determination of emitted headers and peer seats -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.State

open Coloring Packing History History.Subround
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F} {a h z Δ D k : ℕ} {B' : ℝ}
  (u : State S P a h z Δ D k B')

abbrev Faces := Face u.g u.m P u.i u.p.toPresentation
abbrev faceName := Navigation.faceKey P u.H u.g u.m u.i u.p.toPresentation u.q
abbrev faceWidth := visibleWidth u.g u.m P u.i u.p.toPresentation z
abbrev localFaces := Visible u.g u.m P u.H.units u.i u.p.toPresentation u.v

variable {m' d' a' e' ℓ n' l s : ℕ} {Y : Format} {M : Menu F l s ℓ}
    {unpack : Y.obj → (History.code n' e' l s ℓ).obj}

abbrev Assignment (hle : Δ ≤ D) (Z : Scheme F) :=
  Allocation P u.H u.g u.m u.i u.p.toPresentation (u.G.project a u.ha Δ D hle) Z

variable {hle : Δ ≤ D}

/-- A compact seat is the rank of the face key in the local list. -/
def Ranked {Z : Scheme F} (A : u.Assignment hle Z) : Prop :=
  ∀ w t, (A.seat w t).val = Navigation.index (u.recenter w).lists.2.2 (u.faceName t.val)

variable {u} {v : State S P a h z Δ D k B'} {n : ℕ}
  (e : u.Same v n) (hn : 8 ≤ n) (α : u.Assignment hle (Post.scheme m' d' a' e' Y M unpack))
  (β : v.Assignment hle (Post.scheme m' d' a' e' Y M unpack))
  (sizeA : u.Faces → B ℓ) (sizeB : v.Faces → B ℓ)
  (hsize : ∀ i j, u.faceWidth i = v.faceWidth j → sizeA i = sizeB j)
  (hindex : ∀ (x : Site (u.G.V × Cell a) (h - a)) (y : Site (v.G.V × Cell a) (h - a)),
    Window.Related u.env v.env 4 x.1 y.1 → intervalCode _ x.2 = intervalCode _ y.2 →
    α.index (u.v.1.1, u.v.2) (x.1.1, x.2) = β.index (v.v.1.1, v.v.2) (y.1.1, y.2))
  (ha : u.Ranked α) (hb : v.Ranked β)

include ha hb in
private theorem seats {x : Site (u.G.V × Cell a) (h - a)} {y : Site (v.G.V × Cell a) (h - a)}
    (hlist : (u.recenter x).lists = (v.recenter y).lists)
    (i : (u.recenter x).localFaces) (j : (v.recenter y).localFaces)
    (hij : u.faceName i.val = v.faceName j.val) : α.seat x i = β.seat y j := by
  apply Fin.ext
  have hl := congrArg (fun t : Window.Lists S.d S.e (h - a) P.b => t.2.2) hlist
  have hi := ha x i
  have hj := hb y j
  exact hi.trans ((congrArg₂ Navigation.index hl hij).trans hj.symm)

private theorem face_mem (u : State S P a h z Δ D k B') (t : Navigation.SpanKey S.d S.e (h - a) P.b) :
    t ∈ u.lists.2.2 ↔ ∃ i : u.localFaces, u.faceName i.val = t := by
  change t ∈ Finset.univ.map (Navigation.visibleNames P u.H u.g u.m u.i u.p.toPresentation u.v u.q) ↔ _
  simp only [Finset.mem_map, Finset.mem_univ, true_and]
  rfl

include e hn ha hb in
theorem match_seat (i : u.localFaces) :
    ∃ j : v.localFaces, u.faceName i.val = v.faceName j.val ∧ α.seat u.v i = β.seat v.v j := by
  have hl := e.lists (by omega)
  have hm := (face_mem u _).mpr ⟨i, rfl⟩
  rw [hl] at hm
  obtain ⟨j, hj⟩ := (face_mem v _).mp hm
  exact ⟨j, hj.symm, seats α β ha hb (x := u.v) (y := v.v) hl i j hj.symm⟩

include e hn hsize hindex ha hb

theorem Same.header {i : u.localFaces} {j : v.localFaces}
    (he : u.faceName i.val = v.faceName j.val) : α.header sizeA i.val = β.header sizeB j.val := by
  rcases i with ⟨i | ⟨i, b⟩, hi⟩ <;> rcases j with ⟨j | ⟨j, c⟩, hj⟩
  · obtain ⟨hw, hd⟩ := e.exterior (by omega) hi hj he
    exact Prod.ext (hsize (.inl i) (.inl j) hw) (Prod.ext hd rfl)
  · cases he
  · cases he
  · have key : u.nameAt i.val b = v.nameAt j.val c := Sum.inr.inj he
    have dir := congrArg Prod.fst key
    change b = c at dir
    subst c
    obtain ⟨hk, hr, h⟩ := e.supply_remote hn hi hj key
    have hs := h.lists le_rfl
    let x := u.endAt i.val (!b)
    let y := v.endAt j.val (!b)
    have seat : α.unitSeat i (!b) = β.unitSeat j (!b) := by
      have he : u.faceName (.inr (i, !b)) = v.faceName (.inr (j, !b)) := congrArg Sum.inr hk
      exact seats α β ha hb (x := x) (y := y) hs ⟨.inr (i, !b), rfl⟩ ⟨.inr (j, !b), rfl⟩ he
    have idx := hindex x y hr h.key
    change u.endAt i.val b = u.v at hi
    change v.endAt j.val b = v.v at hj
    have heq : α.index ((u.endAt i.val b).1.1, (u.endAt i.val b).2) (x.1.1, x.2) =
        β.index ((v.endAt j.val b).1.1, (v.endAt j.val b).2) (y.1.1, y.2) := by
      rw [hi, hj]
      exact idx
    exact Prod.ext (hsize (.inr (i, b)) (.inr (j, b)) rfl) (Prod.ext rfl (Prod.ext rfl (Prod.ext heq seat)))

/-- Equal keys occupy equal seats, with the same unused-seat default. -/
theorem Same.fields : α.fields sizeA u.v = β.fields sizeB v.v := by
  funext r
  unfold Allocation.fields
  by_cases hr : r ∈ Set.range (α.seat u.v)
  · obtain ⟨i, rfl⟩ := hr
    obtain ⟨j, hj, he⟩ := match_seat e hn α β ha hb i
    rw [(α.seat u.v).injective.extend_apply, he]
    refine (e.header hn α β sizeA sizeB hsize hindex ha hb hj).trans ?_
    exact ((β.seat v.v).injective.extend_apply (fun t => β.header sizeB t.val) (fun _ => Post.unused) j).symm
  · have hr' : r ∉ Set.range (β.seat v.v) := by
      rintro ⟨j, hj⟩
      obtain ⟨i, _, he⟩ := match_seat e.symm hn β α hb ha j
      exact hr ⟨i, he.symm.trans hj⟩
    rw [Function.extend_apply' _ _ _ hr, Function.extend_apply' _ _ _ hr']

end Unification.OmegaNetworks.Assembly.State
end

/-! # The actual atomic factors in a wire-saving step -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.State
open Coloring Packing History.Subround
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F} {a h z Δ D k : ℕ} {B' : ℝ}
    (u : State S P a h z Δ D k B')

def atomMap (j : u.H.Atom u.g u.m) (hj : u.H.anchor u.g u.m u.col j = u.v) :
    AtomMap u.g u.m P u.H.units u.hz u.i u.p.toPresentation u.v (History.kind S P z u.hz (u.kind j)) j :=
  match j, hj with
  | .inl w, hw => u.p.oldMap a u.ha u.g u.m u.i u.v w hw u.hz
  | .inr (.inl ⟨t, i⟩), ht => matchMap u.g u.m P u.H.units u.i u.p.toPresentation u.v t i ht u.hz
  | .inr (.inr w), hw => checkMap u.g u.m P u.H.units u.i u.p.toPresentation u.v w hw (u.checkOrder w) u.hz

def bundle : Bundle P u.H u.g u.m u.i u.p.toPresentation u.hz u.v (S.e + 2) where
  label t := u.kind t.val
  arg t := u.atomMap t.val ((anchor_eq _).trans (includeAtom u.hz t).property)

end Unification.OmegaNetworks.Assembly.State
end

/-! # The packed code of a contracted occurrence -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.State
open Coloring Packing History.Subround
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F}
  {a h z Δ D k e l s d : ℕ} {B' : ℝ} (u : State S P a h z Δ D k B')

structure Room (e : ℕ) : Prop where
  budget : Navigation.Budget P u.H Δ k B' e
  contacts : ∀ t, P.b * z ≤ u.H.tetherLoad (u.H.far t)
  floor : ∀ t, z ≤ u.p.toPresentation.borderWidth t

def hiddenSize (old new : B d) (q : Hidden u.g u.m P u.i u.v) : B d :=
  if (u.q.hiddenKey u.g u.m P u.i q.val).isRight then new else old

theorem hiddenSize_spec (old new : B d) (len : B d → ℕ)
    (ho : len old = P.b * z) (hn : len new = z) (q : Hidden u.g u.m P u.i u.v) :
    len (u.hiddenSize old new q) = segmentWidth u.g u.m P u.i z q.val := by
  rcases q with ⟨q|q|q, _⟩
  · exact ho
  · exact ho
  · exact hn

namespace Room
variable {u} (R : u.Room e)

include R in
theorem recenter (x : Site (u.G.V × Cell a) (h - a)) : (u.recenter x).Room e :=
  ⟨R.budget, R.contacts, R.floor⟩

abbrev atoms := u.q.atoms u.g u.m u.i R.budget R.contacts u.v
abbrev hidden := u.q.hidden u.g u.m u.i R.budget u.v
abbrev visible := u.q.visible u.g u.m u.i u.p.toPresentation R.budget R.floor u.v
end Room

def packedCode (R : u.Room e) (names : History.Kind S P (S.e + 2) ↪ B l)
    (index : ∀ j : History.Kind S P (S.e + 2), (History.kind S P z u.hz j).Span ↪ B s)
    (old new : B d) : (History.code e e l s d).obj :=
  (u.bundle.packed names index R.visible (u.hiddenSize old new)).encode R.atoms R.hidden

end Unification.OmegaNetworks.Assembly.State
end

/-!
# The common dictionary and record of a contracted occurrence

Indices and length codes are chosen once, independently of the
number of hosts, the occurrence, and the local packet choices.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly
open Coloring Packing History History.Subround
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F} {z : ℕ} {hz : 0 < z}

namespace History

structure Book (S : Scheme F) (P : Gadget F) (z : ℕ) (hz : 0 < z) where
  ord : B S.ℓ ≃ B S.ℓ
  s : ℕ
  index : ∀ j : Kind S P (S.e + 2), (kind S P z hz j).Span ↪ B s
  d : ℕ
  len : B d → ℕ
  put : ℕ → B d
  zero : len 0 = 0
  old : len (put (P.b * z)) = P.b * z
  unit : len (put z) = z

namespace Book
variable (b : Book S P z hz)

abbrev names := Kind.names S P (S.e + 2) b.ord
abbrev menu := History.menu (kind S P z hz) b.names b.index b.len
abbrev scheme (m d h e cap : ℕ) := Post.scheme m d h e (.addr cap) b.menu (Dense.unpack (m := e) cap)
abbrev overhead (e : ℕ) := Post.bookkeeping e e b.s b.d S.ℓ (Kind.width S P (S.e + 2))

end Book
end History

namespace State
variable {a h Δ D k e m' d' h' : ℕ} {B' : ℝ} {hle : Δ ≤ D}
    (u : State S P a h z Δ D k B') (b : Book S P z hz) (r : u.Room e)

abbrev codeAt := u.packedCode r b.names b.index (b.put (P.b * z)) (b.put z)

def data (cap : ℕ) : B cap := Dense.encode cap (u.codeAt b r)

theorem unpack_data (cap : ℕ) (h : b.overhead e + u.inherited b.ord ≤ cap) :
    Dense.unpack cap (u.data b r cap) = u.codeAt b r := by
  apply Dense.unpack_encode
  exact (Post.packed_length S P b.ord _ _ _ _ rfl).trans h

abbrev sizes (j : Face u.g u.m P u.i u.p.toPresentation) :=
  b.put (visibleWidth u.g u.m P u.i u.p.toPresentation z j)

def payload (cap : ℕ) (v : Site u.H.V (h - a)) : B cap :=
  (u.recenter v).data b (r.recenter v) cap

variable (cap : ℕ)
    (A : Allocation P u.H u.g u.m u.i u.p.toPresentation (u.G.project a u.ha Δ D hle)
      (b.scheme m' d' h' e cap))

def localRecord : (Post.record d' e b.d (.addr cap)).obj :=
  (true, A.fields (u.sizes b) u.v, u.data b r cap)

abbrev records := A.records (u.sizes b) (u.payload b r cap)

theorem record_at (v : Site u.H.V (h - a)) :
    u.records b r cap A (A.vertex v).1 (A.vertex v).2.1 =
      (u.recenter v).localRecord b (r.recenter v) cap A := A.record_at _ _ _

end State
end Unification.OmegaNetworks.Assembly
end

/-!
# Common dictionaries of factor spans and lengths

Exterior widths use a fixed palette. The two interior lengths and the
idle length cost at most three further entries.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Book
open Coloring Packing
open scoped Classical

variable {F : Type} [Field F] (S : Scheme F) (P : Gadget F) (z : ℕ) (hz : 0 < z)

abbrev spanBits := S.e + 2 + Nat.clog 2 (P.b + 1)

private theorem role_card (t : Role P) : Fintype.card t.Port ≤ 4 * (P.b + 1) := by
  have hd : Fintype.card t.Demand ≤ 4 :=
    (Fintype.card_subtype_le _).trans_eq (by simp)
  have hs : Fintype.card t.Supply ≤ ∑ j, t.1.2.val j :=
    (Fintype.card_subtype_le _).trans_eq (by simp)
  have hb := P.cost t.1.2.val t.1.2.property
  change Fintype.card (t.Demand ⊕ t.Supply) ≤ _
  rw [Fintype.card_sum]
  omega

private theorem exists_index (j : Kind S P (S.e + 2)) :
    Nonempty ((kind S P z hz j).Span ↪ B (spanBits S P)) := by
  have h : 2 ^ (S.e + 2) * (P.b + 1) ≤ 2 ^ spanBits S P := by
    rw [spanBits, pow_add 2 (S.e + 2)]
    exact Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide) _)
  have hf : 4 ≤ 2 ^ (S.e + 2) := by
    rw [pow_add]
    have hpos : 0 < 2 ^ S.e := by positivity
    omega
  rcases j with t|t|q
  · exact ⟨Fin.castLEEmb (Nat.pow_le_pow_right (by decide) (by unfold spanBits; omega))⟩
  · change Nonempty (t.Port ↪ B (spanBits S P))
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin]
    exact (role_card P t).trans ((Nat.mul_le_mul_right _ hf).trans h)
  · change Nonempty (Fin q.val × Option (Fin P.b) ↪ B (spanBits S P))
    apply Function.Embedding.nonempty_of_card_le
    simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
    exact (Nat.mul_le_mul_right _ q.isLt.le).trans h

abbrev lenBits (W : Finset ℕ) := Nat.clog 2 (W.card + 3)

private theorem exists_lengths (W : Finset ℕ) :
    ∃ f : (ℕ → B (lenBits W)) × (B (lenBits W) → ℕ), f.2 0 = 0 ∧
      f.2 (f.1 (P.b * z)) = P.b * z ∧ f.2 (f.1 z) = z ∧ ∀ j ∈ W, f.2 (f.1 j) = j := by
  let U := insert 0 (insert z (insert (P.b * z) W))
  have hc : U.card ≤ W.card + 3 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_insert_le _ _))))
  obtain ⟨i⟩ : Nonempty (↥U ↪ B (lenBits W)) :=
    Function.Embedding.nonempty_of_card_le (by
      simp only [Fintype.card_coe, Fintype.card_fin]
      exact hc.trans (Nat.le_pow_clog (by decide) _))
  let a : ↥U := ⟨0, by simp [U]⟩
  let e := i.trans (Equiv.swap (i a) 0).toEmbedding
  have he : e a = 0 := Equiv.swap_apply_left _ _
  let len := Function.extend e Subtype.val (fun _ => 0)
  let put (j : ℕ) := if h : j ∈ U then e ⟨j, h⟩ else 0
  have hu (j : ℕ) (h : j ∈ U) : len (put j) = j := by
    simp only [put, dite_eq_left h, len, e.injective.extend_apply]
  have h0 : len 0 = 0 := by
    rw [← he]
    exact e.injective.extend_apply _ _ a
  exact ⟨(put, len), h0, hu _ (by simp [U]), hu _ (by simp [U]), fun j hj => hu j (by simp [U, hj])⟩

variable (ord : B S.ℓ ≃ B S.ℓ) (W : Finset ℕ)

def make : Book S P z hz where
  ord := ord
  s := spanBits S P
  index j := Classical.choice (exists_index S P z hz j)
  d := lenBits W
  len := (exists_lengths P z W).choose.2
  put := (exists_lengths P z W).choose.1
  zero := (exists_lengths P z W).choose_spec.1
  old := (exists_lengths P z W).choose_spec.2.1
  unit := (exists_lengths P z W).choose_spec.2.2.1

theorem represent {j : ℕ} (hj : j ∈ W) :
    let b := make S P z hz ord W
    b.len (b.put j) = j :=
  (exists_lengths P z W).choose_spec.2.2.2 _ hj

end Unification.OmegaNetworks.Assembly.History.Book
end

/-! # Locality of every nonempty atom argument in the packed history -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.State
open Coloring Packing
open scoped Classical

private theorem pair_eq {m n : ℕ} {A : Type} (h : m = n)
    (i : Fin m × A) (j : Fin n × A) (e : HEq i j) : i.1.val = j.1.val ∧ i.2 = j.2 := by
  subst n
  rw [eq_of_heq e]
  exact ⟨rfl, rfl⟩

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F} {a h z Δ D k n : ℕ} {B' : ℝ}
    {u v : State S P a h z Δ D k B'}

theorem Same.atom_slot (e : u.Same v n) (hn : 4 ≤ n)
    {i : u.H.Atom u.g u.m} {j : v.H.Atom v.g v.m}
    (hu : u.H.anchor u.g u.m u.col i = u.v) (hv : v.H.anchor v.g v.m v.col j = v.v)
    (hk : u.q.atomKey u.g u.m u.col i = v.q.atomKey v.g v.m v.col j)
    (x : (History.kind S P z u.hz (u.kind i)).Span)
    (y : (History.kind S P z v.hz (v.kind j)).Span)
    (he : HEq x y) (hx : 0 < (History.kind S P z u.hz (u.kind i)).width x)
    (hy : 0 < (History.kind S P z v.hz (v.kind j)).width y) :
    u.q.portKey P u.g u.m u.i u.p.toPresentation u.v ((u.atomMap i hu).slot x hx) =
      v.q.portKey P v.g v.m v.i v.p.toPresentation v.v ((v.atomMap j hv).slot y hy) := by
  have hr := (Prod.mk.inj hk).2
  rcases i with i|⟨i, r⟩|i <;> rcases j with j|⟨j, t⟩|j <;>
    simp only [Navigation.role, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Prod.mk.injEq] at hr
  · change B S.e at x y
    have eq : x = y := eq_of_heq he
    subst y
    exact e.oldMap_key hn hu hv hk x hx hy
  · exact e.match_key hn hu hv hk x y he
  · have hs := congrArg Prod.fst hk
    have hc := e.checkCount hn hu hv hs
    change Fin (Fintype.card (u.CheckRow i)) × Option (Fin P.b) at x
    change Fin (Fintype.card (v.CheckRow j)) × Option (Fin P.b) at y
    obtain ⟨b, l⟩ := x
    obtain ⟨c, r⟩ := y
    obtain ⟨h₁, h₂⟩ := pair_eq hc (b, l) (c, r) he
    change l = r at h₂
    subst r
    exact e.check_key hn hu hv hs b c h₁ l

end Unification.OmegaNetworks.Assembly.State
end

/-!
# Equal local windows emit identical packed histories

Compact each of the three name dictionaries in its fixed order.
Raw key equality then gives equality of numerical labels and links.
The padding conventions agree also on unused keys and empty spans.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.State
open Coloring Packing History.Subround Navigation Finset
open scoped Classical

private theorem compact_extend {A T K Z : Type} [Fintype A] [Fintype T] [Encodable K] {e : ℕ}
    {f : A ↪ K} {g : T ↪ K} {hf : Fintype.card A ≤ 2 ^ e} {hg : Fintype.card T ≤ 2 ^ e}
    (h : univ.map f = univ.map g) (a : A → Z) (t : T → Z) (base : B e → Z)
    (he : ∀ i j, f i = g j → a i = t j) :
    Function.extend (compact f hf) a base = Function.extend (compact g hg) t base := by
  funext x
  by_cases hx : x ∈ Set.range (compact f hf)
  · obtain ⟨i, rfl⟩ := hx
    obtain ⟨j, _, hj⟩ := mem_map.mp (h ▸ mem_map_of_mem f (mem_univ i))
    rw [(compact f hf).injective.extend_apply, compact_eq (hg := hg) h hj.symm,
      (compact g hg).injective.extend_apply]
    exact he i j hj.symm
  have hy : x ∉ Set.range (compact g hg) := by
    rintro ⟨j, rfl⟩
    obtain ⟨i, _, hi⟩ := mem_map.mp (h.symm ▸ mem_map_of_mem g (mem_univ j))
    exact hx ⟨i, compact_eq h hi⟩
  rw [Function.extend_apply' _ _ _ hx, Function.extend_apply' _ _ _ hy]

private theorem extend_slot {F L X Y Z : Type} {s : ℕ} (a : L → History.Atom F)
    (index : ∀ i, (a i).Span ↪ B s) {i j : L} (e : i = j)
    (f : ∀ x, 0 < (a i).width x → X) (g : ∀ y, 0 < (a j).width y → Y)
    (p : X → Z) (q : Y → Z) (x : X) (y : Y) (he : p x = q y)
    (hs : ∀ b c, HEq b c → ∀ h h', p (f b h) = q (g c h')) (t : B s) :
    p (Function.extend (index i) (fun b => if h : 0 < (a i).width b then f b h else x) (fun _ => x) t) =
    q (Function.extend (index j) (fun c => if h : 0 < (a j).width c then g c h else y) (fun _ => y) t) := by
  subst j
  by_cases h : t ∈ Set.range (index i)
  · obtain ⟨b, rfl⟩ := h
    simp only [(index i).injective.extend_apply]
    by_cases hb : 0 < (a i).width b
    · rw [dite_eq_left hb, dite_eq_left hb]
      exact hs _ _ HEq.rfl _ _
    · simpa only [dite_eq_right hb] using he
  simpa only [Function.extend_apply' _ _ _ h] using he

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F}
  {a h z Δ D k n e l s d : ℕ} {B' : ℝ} {u v : State S P a h z Δ D k B'}

private theorem compact_val {A K : Type} [Fintype A] [Encodable K]
    (f : A ↪ K) (h : Fintype.card A ≤ 2 ^ e) (x : A) :
    (compact f h x).val = Navigation.index (univ.map f) (f x) := rfl

theorem visible_index (R : u.Room e) (x : Visible u.g u.m P u.H.units u.i u.p.toPresentation u.v) :
    (R.visible x).val = Navigation.index u.lists.2.2 (u.q.faceKey P u.H u.g u.m u.i u.p.toPresentation x.val) := by
  unfold Room.visible Navigation.visible lists Scheme.Posting.dictionaries
  erw [@compact_val]
  congr 3
  exact Subsingleton.elim _ _

private theorem Same.link (same : u.Same v n) (hn : 4 ≤ n) (R : u.Room e) (T : v.Room e)
    {x : PortMap.Port u.g u.m P u.H.units u.i u.p.toPresentation u.v}
    {y : PortMap.Port v.g v.m P v.H.units v.i v.p.toPresentation v.v}
    (he : u.q.portKey P u.g u.m u.i u.p.toPresentation u.v x =
      v.q.portKey P v.g v.m v.i v.p.toPresentation v.v y) :
    History.Packed.link R.hidden (x.map R.visible id, (0 : B d)) =
      History.Packed.link T.hidden (y.map T.visible id, (0 : B d)) := by
  have hs := same.lists hn
  rcases x with x|x <;> rcases y with y|y
  · have hv : R.visible x = T.visible y := by
      apply Fin.ext
      rw [visible_index, visible_index]
      exact congrArg₂ Navigation.index (congrArg (fun p => p.2.2) hs) (congrArg Prod.snd he)
    exact congrArg (fun i => (false, i, (0 : B d))) hv
  · exact (Bool.false_ne_true (congrArg Prod.fst he)).elim
  · exact (Bool.false_ne_true (congrArg Prod.fst he.symm)).elim
  · have hv : R.hidden x = T.hidden y :=
      compact_eq (congrArg (fun p => p.2.1) hs) (congrArg Prod.snd he)
    exact congrArg (fun i => (true, i, (0 : B d))) hv

theorem Same.packedCode (same : u.Same v n) (hn : 4 ≤ n) (R : u.Room e) (T : v.Room e)
    (names : History.Kind S P (S.e + 2) ↪ B l)
    (index : ∀ j : History.Kind S P (S.e + 2), (History.kind S P z u.hz j).Span ↪ B s)
    (old new : B d) :
    u.packedCode R names index old new = v.packedCode T names index old new := by
  have keys := same.lists hn
  apply Prod.ext
  · apply compact_extend (congrArg (fun p => p.2.1) keys)
    intro i j hij
    exact congrArg (fun x => if x.isRight then new else old) hij
  · unfold State.packedCode History.Packed.encode Room.atoms Navigation.atoms
    dsimp only
    refine compact_extend (congrArg Prod.fst keys) _ _ _ ?_
    intro i j hij
    have hu : u.H.anchor u.g u.m u.col i.val = u.v :=
      (anchor_eq _).trans (includeAtom u.hz i).property
    have hv : v.H.anchor v.g v.m v.col j.val = v.v :=
      (anchor_eq _).trans (includeAtom v.hz j).property
    have he := same.kind hn hu hv hij
    refine Prod.ext rfl (Prod.ext (congrArg names he) (funext fun q => ?_))
    refine extend_slot (History.kind S P z u.hz) index he
      (fun x h => ((u.atomMap i.val hu).slot x h).map R.visible id)
      (fun x h => ((v.atomMap j.val hv).slot x h).map T.visible id)
      (fun x => History.Packed.link R.hidden (x, (0 : B d)))
      (fun x => History.Packed.link T.hidden (x, (0 : B d)))
      (.inl 0) (.inl 0) rfl ?_ q
    intro x y hxy hx hy
    exact same.link hn R T (same.atom_slot hn hu hv hij x y hxy hx hy)

end Unification.OmegaNetworks.Assembly.State
end

/-! # Local determination of a complete contraction record -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.State
open Coloring Packing History

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F} {a h z Δ D k : ℕ} {B' : ℝ}
    {u v : State S P a h z Δ D k B'} {m' d' h' e n : ℕ} {hz : 0 < z} {hle : Δ ≤ D}

theorem Same.localRecord (same : u.Same v n) (hn : 8 ≤ n) (b : Book S P z hz)
    (ru : u.Room e) (rv : v.Room e) (cap : ℕ)
    (α : u.Assignment hle (b.scheme m' d' h' e cap)) (β : v.Assignment hle (b.scheme m' d' h' e cap))
    (hindex : ∀ (x : Site (u.G.V × Cell a) (h - a)) (y : Site (v.G.V × Cell a) (h - a)),
      Window.Related u.env v.env 4 x.1 y.1 → intervalCode _ x.2 = intervalCode _ y.2 →
      α.index (u.v.1.1, u.v.2) (x.1.1, x.2) = β.index (v.v.1.1, v.v.2) (y.1.1, y.2))
    (ha : u.Ranked α) (hb : v.Ranked β) :
    u.localRecord b ru cap α = v.localRecord b rv cap β := by
  have hp := same.packedCode (by omega) ru rv b.names b.index (b.put (P.b * z)) (b.put z)
  have hf := same.fields hn α β (u.sizes b) (v.sizes b) (fun _ _ he => congrArg b.put he) hindex ha hb
  exact Prod.ext rfl (Prod.ext hf (congrArg (Dense.encode cap) hp))

end Unification.OmegaNetworks.Assembly.State
end

/-! # Posting a contracted host from its local histories -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.State
open Coloring Packing History History.Subround
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F} {a h z Δ D k : ℕ} {B' : ℝ}
  {hz : 0 < z} {e m' d' h' : ℕ}
  (u : State S P a h z Δ D k B') (b : Book S P z hz) (r : u.Room e) (cap : ℕ)
  (hle : Δ ≤ D)

abbrev allocate (host : Site u.G.V (h - a) ↪ B m') (block : Cell a ↪ B h')
    (slot : Site u.G.V (h - a) → Site u.G.V (h - a) → B d') :
    u.Assignment hle (b.scheme m' d' h' e cap) :=
  ⟨host, block, slot, fun v => (r.recenter v).visible⟩

variable {hle} (A : u.Assignment hle (b.scheme m' d' h' e cap)) (nav : B m' → B d' → B m')

abbrev output := Post.write b.menu (Dense.unpack (m := e) cap) nav (u.records b r cap A)

/-- The bounds necessary to store this family of local histories. -/
structure Ready : Prop where
  seat : ∀ v, A.seat v = (r.recenter v).visible
  sizes : ∀ j, b.len (b.put (u.p.toPresentation.borderWidth j)) = u.p.toPresentation.borderWidth j
  hop : ∀ v w, w ∈ (u.G.project a u.ha Δ D hle).C v → nav (A.host v) (A.index v w) = A.host w
  neutral : ∀ v, u.G.diagram.arity v = 0 → ∀ x, Transcript.sample (u.G.diagram.table v) x = 1
  budget : ∀ v, b.overhead e + (u.recenter v).inherited b.ord ≤ cap

private theorem offsets {e : ℕ} (w : B e → ℕ) {x y : B e} (he : x = y)
    {n : ℕ} (i : Fin n) (hx : n = w x) (hy : n = w y) :
    (⟨x, i.cast hx⟩ : Σ j, Fin (w j)) = ⟨y, i.cast hy⟩ := by subst y; rfl

namespace Ready

variable {u b r cap A nav} (H : Ready u b r cap A nav)

include H in
theorem emitted : A.Emitted (u.sizes b) nav (u.records b r cap A) := by
  refine A.emitted _ _ _ b.zero ?_ (A.end_nav nav H.hop)
  rintro (j|j)
  · exact H.sizes j
  · exact b.unit

include H in
theorem ranked : u.Ranked A := by
  intro v j
  rw [H.seat v]
  exact visible_index (r.recenter v) j

local notation "Z" => b.scheme m' d' h' e cap
local notation "out" => u.output b r cap A nav
local notation "len" => H.emitted.lengths

include H in
set_option maxHeartbeats 800000 in
theorem agrees : A.Agrees len u.hz := by
  apply H.emitted.agrees
  intro v t
  rw [u.record_at b r cap A v]
  let u' := u.recenter v
  let r' := r.recenter v
  let w := fun j => (Z).width out (A.vertex v, j)
  change b.menu.decode w (Dense.unpack (m := e) cap (u'.data b r' cap)) t = _
  rw [u'.unpack_data b r' cap (H.budget v)]
  have ho (j : Visible u.g u.m P u.H.units u.i u.p.toPresentation v) :
      w (r'.visible j) = visibleWidth u.g u.m P u.i u.p.toPresentation z j.val := by
    rw [show r'.visible = A.seat v from (H.seat v).symm]
    exact A.length_at len v j
  let pin := A.pin len u.hz v
  have hp (j : Visible u.g u.m P u.H.units u.i u.p.toPresentation v)
      (k : Fin (visibleWidth u.g u.m P u.i u.p.toPresentation z j.val)) :
      pin (visibleBits u.g u.m P u.H.units u.hz u.i u.p.toPresentation v ⟨j, k⟩) =
        ⟨r'.visible j, k.cast (ho j).symm⟩ := by
    refine (A.pin_at len u.hz v j k).trans ?_
    exact offsets w (congrArg (· j) (H.seat v)) k _ _
  exact u'.bundle.decode b.names b.index r'.visible (u'.hiddenSize (b.put (P.b * z)) (b.put z))
    b.len w b.zero (u'.hiddenSize_spec _ _ b.len b.old b.unit) ho pin hp H.neutral r'.atoms r'.hidden t

include H in
def posting : (Z).Posting out (HostNet.contracted (u.G.project a u.ha Δ D hle) u.g u.m u.hz hle u.i) :=
  A.posting len u.hz H.agrees hle

theorem floor {w : ℕ} (hw : ∀ j, w ≤ u.p.toPresentation.borderWidth j) :
    ∀ j, w ≤ H.posting.toPresentation.borderWidth j :=
  H.emitted.floor u.hz H.agrees hw

theorem palette (W : Finset ℕ) (hw : ∀ j, u.p.toPresentation.borderWidth j ∈ W) :
    ∀ j, H.posting.toPresentation.borderWidth j ∈ W := by
  let p' := A.presentation len u.hz H.agrees
  intro j
  let x : p'.BorderBit := ⟨j, ⟨0, j.property.1⟩⟩
  obtain ⟨t, ht⟩ := u.p.toPresentation.exteriorBits.surjective (p'.exteriorBits x)
  have h := (H.emitted.boundary u.hz H.agrees (p'.exteriorBits x)).1
  rw [p'.border_pin, ← ht] at h
  have h := h.trans (congrArg (fun q : S.Pin u.r => S.width u.r q.1) (u.p.toPresentation.border_pin t))
  exact Eq.mp (congrArg (· ∈ W) h.symm) (hw t.1)

include H in
theorem stored (v : Site u.H.V (h - a)) :
    Dense.used (Post.order d' e b.d cap ((out (A.vertex v).1).2 (A.vertex v).2.1)).val ≤
      (Post.headerFmt d' e b.d).width + b.overhead e + (u.recenter v).inherited b.ord := by
  let u' := u.recenter v
  let r' := r.recenter v
  let p := u'.bundle.packed b.names b.index r'.visible (u'.hiddenSize (b.put (P.b * z)) (b.put z))
  let q := u'.localRecord b r' cap A
  have h := u'.stored b.ord p (fun _ => rfl) r'.atoms r'.hidden (H.budget v) q rfl
  change Dense.used (Post.order d' e b.d cap ((Post.record _ _ _ _).serial
    (u.records b r cap A (A.vertex v).1 (A.vertex v).2.1))).val ≤ _
  rw [u.record_at]
  exact h.2

end Ready
end Unification.OmegaNetworks.Assembly.State
end

/-!
# Amortizing the length of a contraction history

Charge an old table name just once against its occurrence's current
and retired ports. In particular, the previous maximum name length
is not multiplied by the number of contributing stations.
-/

noncomputable section
namespace Unification.OmegaNetworks
open Packing
open scoped Classical

namespace Packing.HostNet

variable {F T : Type} {x y : Wire} {L : Fringe x y T} {h u : ℕ} (G : HostNet F L h u)

theorem active_floor (he : ∀ t, u ≤ G.tetherLoad (G.far t)) (w : G.V × Cell h)
    (hp : 0 < G.tetherLoad w + degree G.pair w * u) : u ≤ G.footprint w := by
  by_cases hx : G.tetherLoad w = 0
  · have hh : 0 < degree G.pair w := by
      by_contra! hz
      simp [hx, Nat.eq_zero_of_le_zero hz] at hp
    have := Nat.le_mul_of_pos_left u hh
    unfold footprint
    omega
  · have hf : ∃ t, G.far t = w := by
      by_contra! hn
      have hv : (G.tetherLoad w : ℝ) = 0 := by
        rw [tetherLoad, port_load]
        change push G.far (fun _ => 1) w = 0
        simp [push, hn]
      exact hx (Nat.cast_eq_zero.mp hv)
    obtain ⟨t, rfl⟩ := hf
    have := he t
    unfold footprint
    omega

theorem arity_active [Fintype T] (v : G.diagram.V) (hv : 0 < G.diagram.arity v) :
    0 < G.tetherLoad (G.units.place v) + degree G.pair (G.units.place v) * u := by
  let w := G.units.place v
  have ht : (G.diagram.arity v : ℝ) ≤ push G.units.place (fun i => (G.diagram.arity i : ℝ)) w := by
    unfold push
    refine le_trans ?_ (Finset.single_le_sum (fun i _ => by split_ifs <;> positivity) (Finset.mem_univ v))
    simp [w]
  have he := G.load_eq w
  simp only [load, Prod.mk.eta] at he
  have hp : (0 : ℝ) < (G.diagram.arity v : ℝ) := Nat.cast_pos.mpr hv
  have h : 0 < (G.tetherLoad w : ℝ) + degree G.pair w * (u : ℝ) := by linarith only [ht, he, hp]
  exact_mod_cast h

end Packing.HostNet

namespace Assembly.State
open Coloring History

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F} {a h z Δ D k : ℕ} {B' : ℝ}
  (u : State S P a h z Δ D k B') (o : B S.ℓ ≃ B S.ℓ) (unit cost : ℕ)

def Charged := ∀ w : u.G.V × Cell h, 0 < u.G.tetherLoad w + degree u.G.pair w * (P.b * z) →
  Dense.used (o ((u.r (u.p.host w.1)).2 (u.p.block w.2))).val * unit ≤ cost * u.G.footprint w

variable {o unit cost} (hc : Δ ≤ D)

local notation "pr" => u.G.project a u.ha Δ D hc
local notation "Q" => HostNet.contracted pr u.g u.m u.hz hc u.i

theorem inherited_charge (tag : u.Charged o unit cost) (hu : 0 < unit) :
    u.inherited o * unit ≤ cost * (Q).footprint ((pr).place u.v) := by
  let c : ℝ := (cost : ℝ) / unit
  have hc' : 0 ≤ c := by unfold c; positivity
  have hu' : (0 : ℝ) < unit := Nat.cast_pos.mpr hu
  let mass (p : u.H.V × Cell (h - a)) := c * (u.H.footprint p : ℝ)
  have hh := u.inherited_le o mass (fun t => mul_nonneg hc' (Nat.cast_nonneg _)) (by
    intro v hv
    let w := u.G.units.place v
    have ht := tag w (u.G.arity_active v hv)
    rw [oldTag, u.p.vertex_eq]
    change (Dense.used (o ((u.r (u.p.host w.1)).2 (u.p.block w.2))).val : ℝ) ≤
      (cost : ℝ) / unit * (u.G.regroup a u.ha).footprint (splitAddr u.G.V a u.ha w)
    rw [u.G.regroup_footprint, div_mul_eq_mul_div, le_div_iff₀ hu']
    exact_mod_cast ht)
  have hf := HostNet.footprint_route pr u.g u.m u.hz hc u.i u.v
  have hm : push (fun t => u.g.route u.m u.col t.1 t.2) mass u.v ≤ c * (Q).footprint ((pr).place u.v) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hf hc')
    have ee := push_div (Function.uncurry (u.g.route u.m u.col))
      (fun t => (u.H.footprint t : ℝ)) c⁻¹ u.v
    simp only [div_inv_eq_mul, mul_comm _ c] at ee
    exact ee.le
  have hh := hh.trans hm
  rw [show c = (cost : ℝ) / unit from rfl, div_mul_eq_mul_div, le_div_iff₀ hu'] at hh
  exact_mod_cast hh

theorem inherited_bound (tag : u.Charged o unit cost) (hu : 0 < unit) (B : ℕ)
    (hm : (Q).mass ≤ u.L.cap) (hl : ∀ v i, (Q).load v i ≤ (B : ℝ) * unit) :
    u.inherited o ≤ cost * (2 ^ u.L.discount * B) := by
  let w := (pr).place u.v
  have hp : (Q).footprint w ≤ 2 ^ u.L.discount * B * unit := by
    have he := ((Q).footprint_le hm w).trans (mul_le_mul_of_nonneg_left (hl w.1 w.2) (by positivity))
    rw [← mul_assoc] at he
    exact_mod_cast he
  apply Nat.le_of_mul_le_mul_right _ hu
  rw [mul_assoc]
  exact (u.inherited_charge hc tag hu).trans (Nat.mul_le_mul_left _ hp)

end Assembly.State
end Unification.OmegaNetworks
end

/-!
# A short dictionary input at a child occurrence

An interval code and group index specify the occurrence within the
parent. Equality tests on the surrounding addresses are encoded in
the common mask. No global host name enters the dictionary.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Window.Tile
open Coloring

abbrev radius (d : ℕ) := (d + 1) * 8
abbrev mask (d n k : ℕ) := Format.vec (radius d + (n + 1)) (.vec k (.vec (radius d + (n + 1)) .bit))
abbrev word (d a n k : ℕ) (A : Format) :=
  Format.pair .bit (.pair .bit (.pair (.addr a)
    (.pair (.addr (n + 1)) (.pair (mask d n k) (.vec (radius d) A)))))

abbrev incoming (m d a n k : ℕ) (A : Format) :=
  Format.pair (.vec (m + (n + 1)) .bit) (.pair .bit
    (.pair (.vec m (mask d n k)) (Fmt.groups m d a (.vec (radius d) A))))

variable {m d a n k : ℕ} {A : Format}

def tile (x : (incoming m d a n k A).obj) (v : B (m + (n + 1))) (b : B a) : (word d a n k A).obj :=
  let p := Match.rowIndex m (n + 1) v
  (x.1 v, x.2.1, b, p.2, x.2.2.1 p.1, (x.2.2.2 p.1).2 b)

def bank (live : B (m + (n + 1)) → Bool) (col : Bool) (nav : (Neighborhood.Rows (m + (n + 1)) k).obj)
    (x : (Fmt.groups m d a A).obj) : (incoming m d a n k A).obj :=
  (live, col, Child.mask (Neighborhood.walks 8 (fun v => (x v).1)) nav, reads 8 x)

theorem width : (word d a n k A).width = 2 + a + (n + 1) +
    2 ^ (radius d + (n + 1)) * (2 ^ k * 2 ^ (radius d + (n + 1))) + 2 ^ (radius d) * A.width := by
  simp only [word, mask, Format.width_pair, Format.width_vec, Format.width_addr]
  rw [Format.width_bit, Format.width_addr (n + 1)]
  ring

def atHost (p : B m × B a) (label : B (n + 1)) : B (m + (n + 1)) :=
  (Match.rowIndex m (n + 1)).symm (p.1, label)

theorem tile_at (x : (incoming m d a n k A).obj) (p : B m × B a) (label : B (n + 1)) :
    tile x (atHost p label) p.2 =
      (x.1 (atHost p label), x.2.1, p.2, label, x.2.2.1 p.1, (x.2.2.2 p.1).2 p.2) := by
  simp only [tile, atHost, Equiv.apply_symm_apply]

end Unification.OmegaNetworks.Assembly.Window.Tile
end

/-! # One shared dictionary gate per child and group -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Window.Tile
open Coloring
open scoped Classical

variable {F : Type} [Field F] {u m d a n k : ℕ} {A H : Format} {L : Set (Table F)}

theorem project_const {f : A.obj → H.obj}
    (hf : ∀ i, (∃ j, ∀ x, H.code (f x) i = A.code x j) ∨ ∃ b, ∀ x, H.code (f x) i = b) :
    Circuit F A H f (A.width + 34 * H.width) := by
  have h : Install.Depends (H.code ∘ f ∘ A.code.symm) 1 := by
    intro i
    rcases hf i with ⟨j, hj⟩ | ⟨b, hb⟩
    · refine ⟨{j}, by simp, fun x y e => ?_⟩
      simpa only [Function.comp_apply, hj, Equiv.apply_symm_apply] using e j (by simp)
    · exact ⟨∅, by simp, fun x y _ => (hb _).trans (hb _).symm⟩
  exact h.bnet F

abbrev output (m a n : ℕ) (H : Format) := Format.vec (m + (n + 1)) (.vec a H)

private theorem prepare :
    Circuit F (incoming m d a n k A) (output m a n (word d a n k A)) tile
      ((incoming m d a n k A).width + 34 * (output m a n (word d a n k A)).width) := by
  apply project_const
  rintro ⟨v, b, i | i | i | i | i | i⟩
  · exact .inl ⟨.inl (v, i), fun _ => rfl⟩
  · exact .inl ⟨.inr (.inl i), fun _ => rfl⟩
  · exact .inr ⟨(Format.addr a).code b i, fun _ => rfl⟩
  · exact .inr ⟨(Format.addr (n + 1)).code (Match.rowIndex m (n + 1) v).2 i, fun _ => rfl⟩
  · exact .inl ⟨.inr (.inr (.inl ((Match.rowIndex m (n + 1) v).1, i))), fun _ => rfl⟩
  · exact .inl ⟨.inr (.inr (.inr ((Match.rowIndex m (n + 1) v).1, .inr (b, i)))), fun _ => rfl⟩

def cost (m d a n k : ℕ) (A H : Format) :=
  4 * (incoming m d a n k A).width +
    2 ^ (m + (n + 1)) * 2 ^ a * (1 + 137 * (word d a n k A).width + H.width)

def gate (F : Type) [Field F] (g : (word d a n k A).obj → H.obj) :=
  lookup F (word d a n k A) H (fun x y => if g x = y then 1 else 0)

theorem computes (hu : 3 ≤ u) (g : (word d a n k A).obj → H.obj)
    (fit : (word d a n k A).width + H.width ≤ u) (allowed : gate F g ∈ L) :
    Map F u L (incoming m d a n k A) (output m a n H)
      (fun x v b => g (tile x v b)) (cost m d a n k A H) := by
  have one : Map F u L (word d a n k A) H g (1 + (word d a n k A).width + H.width) :=
    Kernel.lookup fit allowed
  have run := Map.vec _ (fun _ : B (m + (n + 1)) => Map.vec _ (fun _ : B a => one))
  refine ((Map.circuit hu prepare).comp run).mono ?_
  simp only [cost, output, Format.width_vec]
  exact le_of_eq (by ring)

end Unification.OmegaNetworks.Assembly.Window.Tile
end

/-!
# Printing child records from their parent bank

The walk table and the mask of address coincidences are computed once
per host. Eight grouped reads share the long addresses across all groups.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Window.Tile

open Coloring

abbrev raw (m d a n k : ℕ) (A : Format) :=
  Format.pair (.vec (m + (n + 1)) .bit) (.pair .bit
    (.pair (Neighborhood.Rows (m + (n + 1)) k) (Fmt.groups m d a A)))

def bankCost (m d a n k : ℕ) (A : Format) (v N t : ℕ) :=
  24 * (raw m d a n k A).width +
    4 * (2 ^ m * (100 + (m + 2 ^ radius d)) ^ 20 + 2 ^ (m + (n + 1)) * (100 + t) ^ 40) + 9 * readCost m d v N

variable {F : Type} [Field F] {u m d a n k v N t : ℕ} {L : Set (Table F)} {A H : Format}

def fill (x : (raw m d a n k A).obj) : (incoming m d a n k A).obj :=
  bank x.1 x.2.1 x.2.2.1 x.2.2.2

variable {I : Type*} (hu : 3 ≤ u) (ht : Access F u L (m + d) v N)
    (cap : 2 ^ a * (Walks 8 d A).width ≤ v)
    (hm : m + (n + 1) ≤ t) (hq : 2 ^ (radius d + (n + 1)) ≤ t) (hk : 2 ^ k ≤ t)
    (X : I → (raw m d a n k A).obj)
    (recip : ∀ i, Fmt.Reciprocal (.vec a A) (X i).2.2.2)

include hu ht cap hm hq hk recip

theorem bank_net :
    Computes F u L (raw m d a n k A) (incoming m d a n k A) X (fill ∘ X) (fun _ => 1)
      (bankCost m d a n k A v N t) := by
  let R := raw m d a n k A
  let T := Format.vec (m + (n + 1)) .bit
  let W := Neighborhood.Rows m d
  let C := Neighborhood.Rows (m + (n + 1)) k
  let G := Fmt.groups m d a A
  let M := Format.pair T (.pair .bit (.pair (.pair W C) G))
  let nav (x : R.obj) : W.obj := fun i => (x.2.2.2 i).1
  let prepare (x : R.obj) : M.obj := (x.1, x.2.1, (nav x, x.2.2.1), x.2.2.2)
  have pre : Circuit F R M prepare (R.width + 2 * M.width) := by
    let idx : M.pins → R.pins
      | .inl i => .inl i
      | .inr (.inl i) => .inr (.inl i)
      | .inr (.inr (.inl (.inl (i, j)))) => .inr (.inr (.inr (i, .inl j)))
      | .inr (.inr (.inl (.inr i))) => .inr (.inr (.inl i))
      | .inr (.inr (.inr i)) => .inr (.inr (.inr i))
    exact Circuit.project idx (by rintro x (i | i | (⟨i, j⟩ | i) | i) <;> rfl)
  obtain ⟨s, hs, h₁⟩ := Neighborhood.cheap_walks F m d 8 (by decide)
  obtain ⟨p, hp, h₂⟩ := Child.cheap_mask F hm hq hk
  have run := (hs.par (Circuit.id F C)).comp hp
  have moves := reads_net hu ht (fun i => (X i).2.2.2) recip cap
  have mask := Computes.of_map (x := fun i => (nav (X i), (X i).2.2.1))
    (Map.circuit (L := L) hu run) (fun _ => rfl)
  have live := Computes.of_map (x := fun i => (X i).1)
    (Map.circuit (L := L) hu (Circuit.id F T)) (fun _ => rfl)
  have col := Computes.of_map (x := fun i => (X i).2.1)
    (Map.circuit (L := L) hu (Circuit.id F .bit)) (fun _ => rfl)
  have post := live.par (col.par (mask.par moves))
  have done := (Computes.of_map (x := X) (Map.circuit hu pre) (fun _ => rfl)).comp post
  simp only [one_mul] at done
  refine done.mono ?_
  have hr : R.width = T.width + Format.bit.width + C.width + G.width := by
    simp only [R, raw, T, C, G, Format.width_pair]
    omega
  have hd : M.width = R.width + W.width := by
    simp only [M, Format.width_pair, hr]
    omega
  have hv : W.width ≤ G.width := by
    unfold W G Neighborhood.Rows Fmt.groups Fmt.bank
    simp only [Format.width_vec, Format.width_pair]
    exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  change _ ≤ 24 * R.width + 4 * (2 ^ m * (100 + (m + 2 ^ ((d + 1) * 8))) ^ 20 +
    2 ^ (m + (n + 1)) * (100 + t) ^ 40) + 9 * readCost m d v N
  omega

theorem print_net (g : (word d a n k A).obj → H.obj)
    (fit : (word d a n k A).width + H.width ≤ u) (ok : gate F g ∈ L) :
    Computes F u L (raw m d a n k A) (output m a n H) X
      (fun i w j => g (tile (fill (X i)) w j)) (fun _ => 1)
      (bankCost m d a n k A v N t + cost m d a n k A H) := by
  have b := bank_net hu ht cap hm hq hk X recip
  have p := Computes.of_map (x := fill ∘ X) (y := fun i w j => g (tile (fill (X i)) w j))
    (computes hu g fit ok) (fun _ => rfl)
  simpa only [mul_one] using b.comp p

end Unification.OmegaNetworks.Assembly.Window.Tile
end

/-! # Comparing local windows from gathered records and child masks -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Window

open Coloring

variable {V W X : Type} {A : Format} {d h e ℓ a m m' k t r : ℕ}

/-- The group coordinate stays fixed along each walk. The record
decoders are common to all host names and both environments. -/
structure View (α : Env V X d h e ℓ) (loc : V ↪ B m × B a) (T : (Fmt.groups m d a A).obj)
    (D : A.obj → (Match.Input d h e e ℓ).obj) (R : A.obj → B h → B e → Option (B d))
    (Z : A.obj → X) : Prop where
  nav : ∀ v j, loc (α.nav v j) = ((T (loc v).1).1 j, (loc v).2)
  data : ∀ v, α.data v = D ((T (loc v).1).2 (loc v).2)
  recv : ∀ v, α.recv v = R ((T (loc v).1).2 (loc v).2)
  extra : ∀ v, α.extra v = Z ((T (loc v).1).2 (loc v).2)

variable {α : Env V X d h e ℓ} {β : Env W X d h e ℓ} {loc : V ↪ B m × B a} {loc' : W ↪ B m' × B a}
  {T : (Fmt.groups m d a A).obj} {T' : (Fmt.groups m' d a A).obj}
  {D : A.obj → (Match.Input d h e e ℓ).obj} {R : A.obj → B h → B e → Option (B d)} {Z : A.obj → X}
  (H : View α loc T D R Z) (H' : View β loc' T' D R Z)

include H in
theorem View.node (p : List (B d)) :
    loc (α.node p) = (visit (fun v => (T v).1) (loc α.root).1 p, (loc α.root).2) := by
  induction p with
  | nil => rfl
  | cons j p ih => rw [show α.node (j :: p) = α.nav (α.node p) j from rfl, H.nav, ih]; rfl

variable {b : (Neighborhood.Rows (m + t) k).obj} {b' : (Neighborhood.Rows (m' + t) k).obj}
  (hmask : Child.mask (Neighborhood.walks r (fun v => (T v).1)) b (loc α.root).1 =
    Child.mask (Neighborhood.walks r (fun v => (T' v).1)) b' (loc' β.root).1)

include H H' hmask

theorem View.index_agree {v v' : V} {w w' : W} (hv : Related α β r v w)
    (hv' : Related α β r v' w') (i j : B t) :
    Child.index b ((Match.rowIndex m t).symm ((loc v).1, i)) ((Match.rowIndex m t).symm ((loc v').1, j)) =
      Child.index b' ((Match.rowIndex m' t).symm ((loc' w).1, i))
        ((Match.rowIndex m' t).symm ((loc' w').1, j)) := by
  obtain ⟨p, hp, rfl, rfl⟩ := hv
  obtain ⟨q, hq, rfl, rfl⟩ := hv'
  simp only [H.node, H'.node]
  exact Child.index_agree hmask hp hq i j

theorem View.agree (hself : ∀ i, b i 0 = i) (hself' : ∀ i, b' i 0 = i)
    (hr : (reads r T (loc α.root).1).2 (loc α.root).2 =
      (reads r T' (loc' β.root).1).2 (loc' β.root).2) : Agree α β r := by
  have recs (p : List (B d)) (hp : p.length ≤ r) :
      (T (loc (α.node p)).1).2 (loc (α.node p)).2 =
      (T' (loc' (β.node p)).1).2 (loc' (β.node p)).2 := by
    obtain ⟨i, hi⟩ := Child.visit_slot p hp
    simpa only [reads, hi, H.node, H'.node] using congrFun hr i
  refine ⟨fun p q hp hq => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · rw [← loc.injective.eq_iff, ← loc'.injective.eq_iff]
    simp only [H.node, H'.node, Prod.mk.injEq, and_true]
    exact Child.visit_agree hmask hp hq hself hself'
  · rw [H.data, H'.data, recs p hp]
  · rw [H.recv, H'.recv, recs p hp]
  · rw [H.extra, H'.extra, recs p hp]

end Unification.OmegaNetworks.Assembly.Window
end

/-!
# The window input for a grouped contraction

The host record keeps the original pattern codes, the local selectors
and one matching input. The latter contains the neighboring interval
labels, with no long host name in a block record.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Window
open Coloring Packing

variable {F : Type} (S : Scheme F) (a n b : ℕ)

abbrev Tags := Format.vec S.m (.vec a (.vec n (.addr (n + 1))))
abbrev Fields := Format.pair S.format
  (.pair (Tags S a n) (.pair (.vec n .bit) (Branches.format S.m a (n + S.e) b)))

abbrev Source := Format.pair (.vec n (.addr S.ℓ)) (.pair (.vec (n + S.e) (.addr b))
  (Match.Input S.d n S.e S.e (n + 1)))

def gather (order : B a → B n → B S.h) (x : (Fields S a n b).obj) :
    (Fmt.groups S.m S.d a (Source S n b)).obj :=
  fun v =>
    let nav := (x.1 v).1
    (nav, fun i =>
      let atom j := (x.1 v).2 (order i j)
      (atom, fun j => x.2.2.2 ((v, i), j), x.2.2.1,
       fun j => (x.2.1 v i j, (S.decode (atom j)).outgoing),
       fun j w => x.2.1 (nav w) i j))

variable {n b}

def matching (x : (Source S n b).obj) := x.2.2

def receiving (x : (Source S n b).obj) (j : B n) (i : B S.e) :=
  ((S.decode (x.1 j)).peer 0 i).map Prod.fst

def detail [Field F] (P : Gadget F) (x : (Source S n b).obj) :
    Scheme.Posting.Detail S (ChoiceTag P) n :=
  (x.1, fun j => Branches.read P (x.2.1 j))

end Unification.OmegaNetworks.Assembly.Window
end

/-!
# Forming the grouped window records

Use one exchange for all neighboring labels. Pattern decoding is local
to one old occurrence. The other operations only copy or permute bits.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Window
open Coloring
open scoped Classical

variable {F : Type} (S : Scheme F) (a n b : ℕ)

abbrev Outgoing := Format.vec S.e (.pair .bit (.pair (.addr S.d) (.addr S.e)))
abbrev LabelSet := Format.vec a (.vec n (.addr (n + 1)))
private abbrev ByBlock (A : Format) := Format.vec S.m (.vec a (.vec n A))
private abbrev Remote := Format.vec S.m (.vec S.d (LabelSet a n))

def labelBank (x : (Fields S a n b).obj) : (Fmt.bank S.m S.d (LabelSet a n)).obj :=
  fun i => ((x.1 i).1, x.2.1 i)

def collectCost (v N p : ℕ) :=
  gatherCost S.m S.d v N + 100 * ((Fields S a n b).width + (Fmt.groups S.m S.d a (Source S n b)).width)
    + 2 ^ S.m * 2 ^ a * 2 ^ n * p

variable [Field F] {u v N p : ℕ} {L : Set (Table F)} {I : Type*}

def outgoingGate : Table F :=
  letI : DecidableEq (Outgoing S).obj := Classical.typeDecidableEq _
  lookup F (.addr S.ℓ) (Outgoing S) (fun i y => if (S.decode i).outgoing = y then 1 else 0)

theorem map_outgoing (fit : S.ℓ + (Outgoing S).width ≤ u) (ok : outgoingGate S ∈ L) :
    Map F u L (.addr S.ℓ) (Outgoing S) (fun i => (S.decode i).outgoing)
      (1 + S.ℓ + (Outgoing S).width) := by
  have hw : (Format.addr S.ℓ).width + (Outgoing S).width ≤ u := by rwa [Format.width_addr]
  have hg := Kernel.lookup hw ok
  rw [Format.width_addr] at hg
  exact hg

/-- The arbitrary function in the hypothesis is evaluated on one old
pattern code, independently of the number of hosts and blocks. -/
theorem computes_gather (hu : 3 ≤ u) (ht : Access F u L (S.m + S.d) v N)
    (cap : (LabelSet a n).width ≤ v)
    (out : Map F u L (.addr S.ℓ) (Outgoing S) (fun i => (S.decode i).outgoing) p)
    (order : B a → B n → B S.h) (X : I → (Fields S a n b).obj)
    (recip : ∀ i, Fmt.Reciprocal (LabelSet a n) (labelBank S a n b (X i))) :
    Computes F u L (Fields S a n b) (Fmt.groups S.m S.d a (Source S n b))
      X (gather S a n b order ∘ X) (fun _ => 1) (collectCost S a n b v N p) := by
  let A := Fields S a n b
  let H := Fmt.bank S.m S.d (LabelSet a n)
  let C := ByBlock S a n (.addr S.ℓ)
  let O := ByBlock S a n (Outgoing S)
  let R := Remote S a n
  let D := Fmt.groups S.m S.d a (Source S n b)
  have label : Circuit F A H (labelBank S a n b) (A.width + 2 * H.width) := by
    let pins : H.pins → A.pins
      | (i, .inl t) => .inl (i, .inl t)
      | (i, .inr t) => .inr (.inl (i, t))
    apply Circuit.project pins
    rintro x ⟨i, t|t⟩ <;> rfl
  let pattern (x : A.obj) : C.obj := fun i j k => (x.1 i).2 (order j k)
  have locate : Circuit F A C pattern (A.width + 2 * C.width) :=
    Circuit.project (fun z => .inl (z.1, .inr (order z.2.1 z.2.2.1, z.2.2.2))) (fun _ _ => rfl)
  have expand : Map F u L C O (fun x i j k => (S.decode (x i j k)).outgoing)
      (2 ^ S.m * (2 ^ a * (2 ^ n * p))) :=
    Map.vec _ fun _ => Map.vec _ fun _ => Map.vec _ fun _ => out
  let Y := labelBank S a n b ∘ X
  have relay := (Computes.of_map (x := X) (y := Y) (Map.circuit (L := L) hu label) (fun _ => rfl)).comp
    (gather_neighbors (LabelSet a n) hu ht cap Y recip)
  have keep := Computes.of_map (x := X) (y := X) (Map.circuit (L := L) hu (Circuit.id F A)) (fun _ => rfl)
  have localMap := (Map.circuit hu locate).comp expand
  have middle := keep.pair hu ((Computes.of_map (x := X) localMap (fun _ => rfl)).pair hu relay)
  let W := Format.pair A (.pair O R)
  let join (x : W.obj) : D.obj := fun i =>
    ((x.1.1 i).1, fun j =>
      (pattern x.1 i j, fun t => x.1.2.2.2 ((i, j), t), x.1.2.2.1,
       fun k => (x.1.2.1 i j k, x.2.1 i j k), fun k w => x.2.2 i w j k))
  have post : Circuit F W D join (W.width + 2 * D.width) := by
    let pins : D.pins → W.pins
      | (i, .inl s) => .inl (.inl (i, .inl s))
      | (i, .inr (j, .inl (k, s))) => .inl (.inl (i, .inr (order j k, s)))
      | (i, .inr (j, .inr (.inl (t, s)))) => .inl (.inr (.inr (.inr ⟨((i, j), t), s⟩)))
      | (_, .inr (_, .inr (.inr (.inl s)))) => .inl (.inr (.inr (.inl s)))
      | (i, .inr (j, .inr (.inr (.inr (.inl (k, .inl s)))))) => .inl (.inr (.inl (i, j, k, s)))
      | (i, .inr (j, .inr (.inr (.inr (.inl (k, .inr s)))))) => .inr (.inl (i, j, k, s))
      | (i, .inr (j, .inr (.inr (.inr (.inr (k, w, s)))))) => .inr (.inr (i, w, j, k, s))
    apply Circuit.project pins
    rintro x ⟨i, s | ⟨j, ⟨k, s⟩ | ⟨t, s⟩ | s | ⟨k, s | s⟩ | ⟨k, w, s⟩⟩⟩ <;> rfl
  have H' := middle.comp (Computes.of_map (Map.circuit hu post) (y := gather S a n b order ∘ X)
    (fun _ => rfl))
  simp only [one_mul] at H'
  refine H'.mono ?_
  have hsize : H.width + C.width + O.width + R.width ≤ D.width := by
    simp only [H, C, O, R, D, Remote, LabelSet, ByBlock, Fmt.groups, Fmt.bank, Source,
      Match.Input, Fmt.occ, Outgoing, Format.width_vec, Format.width_pair]
    ring_nf
    omega
  change _ ≤ gatherCost _ _ _ _ + 100 * (A.width + D.width) + _
  rw [show W.width = A.width + (O.width + R.width) by simp only [W, Format.width_pair]]
  simp only [mul_assoc, A]
  omega

end Unification.OmegaNetworks.Assembly.Window
end

/-!
# Reading a state from its window tape

The block permutation and the letter decoders are common to all terms.
The state supplies the chosen grouping, color and selectors.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.State
open Coloring Packing Window
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F} {a h z Δ D k b : ℕ} {B' : ℝ}
  (u : State S P a h z Δ D k B')
  (order : B a → B (h - a) → B S.h) (x : (Fields S a (h - a) b).obj)

structure Supplied : Prop where
  old : x.1 = u.r
  closed : ∀ v j, (u.r (u.p.host v)).1 j ∈ Set.range u.p.host
  index : ∀ v i, order (cellIndex a v) i = u.p.block ((splitCell a u.ha).symm (v, (cellIndex _).symm i))
  label : ∀ v i j, x.2.1 (u.p.host v) (cellIndex a i) j =
    Scheme.Posting.label a u.g (v, i) ((cellIndex _).symm j)
  color : ∀ i, x.2.2.1 i = decide (thick u.m.color ((cellIndex _).symm i))
  choice : ∀ v i, Branches.read P (x.2.2.2 (u.p.placeGroup a v, i)) = u.selector (v, i)

variable {u order x} (hs : u.Supplied order x)
include hs

theorem Supplied.navigate (v : u.G.V) (j : B S.d) :
    u.p.host (u.p.nav v j) = (u.r (u.p.host v)).1 j := by
  have h : ∃ w, u.p.host w = (u.r (u.p.host v)).1 j := hs.closed v j
  rw [Scheme.Posting.nav, dite_eq_left h]
  exact h.choose_spec

theorem Supplied.view :
    Window.View u.env (u.p.placeGroup a) (Window.gather S a (h - a) b order x)
      (Window.matching S) (Window.receiving S) (Window.detail S P) := by
  let tape := Window.gather S a (h - a) b order x
  have layer v i j : ((tape (u.p.host v)).2 (cellIndex a i)).1 j =
      (u.r (u.p.host v)).2 (u.p.block ((splitCell a u.ha).symm (i, (cellIndex _).symm j))) := by
    change (x.1 (u.p.host v)).2 (order (cellIndex a i) j) = _
    rw [hs.old, hs.index]
  constructor
  · rintro ⟨v, i⟩ j
    change (u.p.host (u.p.nav v j), cellIndex a i) = ((x.1 (u.p.host v)).1 j, cellIndex a i)
    rw [hs.old, hs.navigate]
  · rintro ⟨v, i⟩
    change u.p.records a u.ha u.g u.m.color (v, i) =
      (x.2.2.1, fun j => (x.2.1 (u.p.host v) (cellIndex a i) j,
        (S.decode (((tape (u.p.host v)).2 (cellIndex a i)).1 j)).outgoing),
      fun j w => x.2.1 ((x.1 (u.p.host v)).1 w) (cellIndex a i) j)
    simp only [layer, hs.old, ← hs.navigate, hs.label, show x.2.2.1 = _ from funext hs.color]
    rfl
  · rintro ⟨v, i⟩
    funext j t
    change _ = ((S.decode (((tape (u.p.host v)).2 (cellIndex a i)).1 j)).peer 0 t).map Prod.fst
    rw [layer]
    rfl
  · rintro ⟨v, i⟩
    exact Prod.ext (funext fun j => (layer v i j).symm) (funext fun j => (hs.choice (v, i) j).symm)

end Unification.OmegaNetworks.Assembly.State
end

/-! # The short inputs that determine a local contraction record -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.State
open Coloring Packing Window
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F} {a h z Δ D k b : ℕ} {B' : ℝ}
  (u : State S P a h z Δ D k B')

/-- A parent-group record may include additional counters along with
the source packet. The last field allows the long host names to be
compared using short masks. -/
structure Board (d : ℕ) (A : Format) (read : A.obj → (Source S (h - a) b).obj) where
  parent : (Fmt.groups S.m S.d a A).obj
  child : (Neighborhood.Rows (S.m + ((h - a) + 1)) d).obj
  live : B (S.m + ((h - a) + 1)) → Bool
  self : ∀ i, child i 0 = i
  view : Window.View u.env (u.p.placeGroup a) parent
    (matching S ∘ read) (receiving S ∘ read) (detail S P ∘ read)

variable {u} {v : State S P a h z Δ D k B'} {d : ℕ} {A : Format}
  {read : A.obj → (Source S (h - a) b).obj}

namespace Board
variable (p : u.Board d A read)

abbrev tape := Tile.bank p.live u.col p.child p.parent

def childAt (t : Site (u.G.V × Cell a) (h - a)) :=
  Child.host u.p.host (h - a) (t.1.1, t.2)

def look := Tile.tile p.tape (childAt u.v) (cellIndex a u.v.1.2)

private theorem look_eq :
    p.look = (p.live (childAt u.v), u.col, cellIndex a u.v.1.2, intervalCode _ u.v.2,
      Child.mask (Neighborhood.walks 8 (fun w => (p.parent w).1)) p.child (u.p.host u.v.1.1),
      (reads 8 p.parent (u.p.host u.v.1.1)).2 (cellIndex a u.v.1.2)) :=
  Tile.tile_at p.tape (u.p.placeGroup a u.v.1) (intervalCode _ u.v.2)

variable {p} {q : v.Board d A read}

theorem agrees (he : p.look = q.look) : u.Same v 8 ∧ u.v.1.2 = v.v.1.2 := by
  rw [look_eq, look_eq] at he
  simp only [Prod.mk.injEq] at he
  obtain ⟨_, hc, hg, hl, hm, hr⟩ := he
  exact ⟨⟨p.view.agree q.view hm p.self q.self hr, hc, hl⟩, (cellIndex a).injective hg⟩

theorem index_eq (he : p.look = q.look)
    (x : Site (u.G.V × Cell a) (h - a)) (y : Site (v.G.V × Cell a) (h - a))
    (hr : Related u.env v.env 4 x.1 y.1) (hk : intervalCode _ x.2 = intervalCode _ y.2) :
    Child.index p.child (childAt u.v) (childAt x) = Child.index q.child (childAt v.v) (childAt y) := by
  rw [look_eq, look_eq] at he
  simp only [Prod.mk.injEq] at he
  obtain ⟨_, _, _, hl, hm, _⟩ := he
  have hi := p.view.index_agree q.view hm (related_root.widen (by decide)) (hr.widen (by decide))
    (intervalCode _ u.v.2) (intervalCode _ x.2)
  exact hi.trans (congrArg₂ (fun i j => Child.index q.child (Tile.atHost (v.p.placeGroup a v.v.1) i)
    (Tile.atHost (v.p.placeGroup a y.1) j)) hl hk)

end Board
end Unification.OmegaNetworks.Assembly.State
end

/-! # Canonical host, block, and span addresses for a contraction -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.State.Board
open Coloring Packing History Window
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F} {a h z Δ D k b : ℕ} {B' : ℝ}
  {u : State S P a h z Δ D k B'} {d : ℕ} {A : Format}
  {read : A.obj → (Source S (h - a) b).obj}
  (p : u.Board d A read)

def recenter (v : Site (u.G.V × Cell a) (h - a)) : (u.recenter v).Board d A read :=
  ⟨p.parent, p.child, p.live, p.self, ⟨p.view.nav, p.view.data, p.view.recv, p.view.extra⟩⟩

def Live : Prop := ∀ i, p.live i = true ↔ i ∈ Set.range (Child.host u.p.host (h - a))

variable {hz : 0 < z} {e : ℕ} (M : Book S P z hz) (room : u.Room e) (cap : ℕ) (le : Δ ≤ D)

abbrev assign : u.Assignment le (M.scheme (S.m + ((h - a) + 1)) d a e cap) :=
  let address := Child.host u.p.host (h - a)
  ⟨address, (cellIndex a).toEmbedding, fun v w => Child.index p.child (address v) (address w),
    fun v => (room.recenter v).visible⟩

theorem look_at (v : Site (u.G.V × Cell a) (h - a)) :
    Tile.tile p.tape ((p.assign M room cap le).vertex v).1 ((p.assign M room cap le).vertex v).2.1 =
      (p.recenter v).look := rfl

theorem live_at (live : p.Live) (i : B (S.m + ((h - a) + 1))) (j : B a) :
    p.live i = true ↔ (i, j, 0) ∈ Set.range (p.assign M room cap le).vertex := by
  rw [live]
  constructor
  · rintro ⟨⟨v, w⟩, rfl⟩
    obtain ⟨b, rfl⟩ := (cellIndex a).surjective j
    exact ⟨((v, b), w), rfl⟩
  · rintro ⟨v, hv⟩
    exact ⟨(v.1.1, v.2), congrArg Prod.fst hv⟩

end Unification.OmegaNetworks.Assembly.State.Board
end

/-!
# Transport of charges to a contracted occurrence

Agreement on the local records identifies the contributors to an
occurrence, counting each host once even if several walks reach it.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.State
open Coloring Packing Window Finset
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F} {a h z Δ D k b : ℕ} {B' : ℝ}
    {u v : State S P a h z Δ D k B'}

theorem Same.route_iff (e : u.Same v 8) {i : u.H.V} {j : v.H.V}
    (hr : Related u.env v.env 2 i j) (t : Cell (h - a)) :
    u.g.route u.m u.col i t = u.v ↔ v.g.route v.m v.col j t = v.v := by
  let w := e.agree.restrict (by decide : 4 ≤ 8)
  have center : Names u.env v.env (u.c.site u.v) (v.c.site v.v) :=
    ⟨related_root.widen (by decide), e.key⟩
  have move : Names u.env v.env
      (u.c.site (u.g.route u.m u.col i t)) (v.c.site (v.g.route v.m v.col j t)) := by
    have hm := w.motion hr u.col (cellIndex _ t)
    have hv := v.c.moved v.col j t
    rw [← e.layout] at hv
    rw [← e.layout]
    exact (u.c.moved u.col i t) ▸ hv ▸ hm
  simpa only [u.c.site.injective.eq_iff, v.c.site.injective.eq_iff] using w.identical move center

namespace Board
variable {d : ℕ} {A : Format} {read : A.obj → (Source S (h - a) b).obj}
    {p : u.Board d A read} {q : v.Board d A read}

/-- Agreement preserves the complete parent record, including any counters
in addition to the fields consumed by the history decoder. -/
theorem source_eq (he : p.look = q.look) {i : u.H.V} {j : v.H.V}
    (hr : Related u.env v.env 2 i j) :
    (p.parent (u.p.placeGroup a i).1).2 (u.p.placeGroup a i).2 =
      (q.parent (v.p.placeGroup a j).1).2 (v.p.placeGroup a j).2 := by
  obtain ⟨path, hp, rfl, rfl⟩ := hr
  have ha := Tile.tile_at p.tape (u.p.placeGroup a u.v.1) (intervalCode _ u.v.2)
  have hb := Tile.tile_at q.tape (v.p.placeGroup a v.v.1) (intervalCode _ v.v.2)
  have hrec := congrArg (fun z => z.2.2.2.2.2) (ha.symm.trans (he.trans hb))
  change (reads 8 p.parent (u.p.placeGroup a u.env.root).1).2 (u.p.placeGroup a u.env.root).2 =
    (reads 8 q.parent (v.p.placeGroup a v.env.root).1).2 (v.p.placeGroup a v.env.root).2 at hrec
  obtain ⟨t, ht⟩ := Child.visit_slot path (hp.trans (by decide : 2 ≤ 8))
  simpa only [reads, ht, p.view.node, q.view.node] using congrFun hrec t

private def inbound (u : State S P a h z Δ D k B') :=
  univ.filter fun t : u.H.V × Cell (h - a) => u.g.route u.m u.col t.1 t.2 = u.v

private theorem inbound_eq (u : State S P a h z Δ D k B') (l : u.H.V × Cell (h - a) → ℝ) :
    push (Function.uncurry (u.g.route u.m u.col)) l u.v = ∑ i ∈ inbound u, l i := by
  unfold Packing.push inbound
  rw [sum_filter]
  apply sum_congr rfl
  rintro ⟨i, b⟩ _
  by_cases he : u.g.route u.m u.col i b = u.v <;> simp [he]

private theorem counterpart (e : u.Same v 8) (i : u.H.V × Cell (h - a)) (hi : i ∈ inbound u) :
    ∃ j ∈ inbound v, Related u.env v.env 2 i.1 j.1 ∧ i.2 = j.2 := by
  have hloc := (mem_filter.mp hi).2
  have place : (u.g.route u.m u.col i.1 i.2).1 = u.v.1 := congrArg Prod.fst hloc
  have win : i.1 ∈ u.env.issuers :=
    (congrArg (fun x => i.1 ∈ u.q.neighborhood x) place).mp (u.q.window_move u.g u.m u.col i.1 i.2)
  obtain ⟨j, _, hj⟩ := Related.issuers (β := v.env) win
  exact ⟨(j, i.2), mem_filter.mpr ⟨mem_univ _, (e.route_iff hj _).mp hloc⟩, hj, rfl⟩

/-- Pushforward adds the charges on the entire fiber of the receiving site. -/
theorem push_eq (he : p.look = q.look) (l : u.H.V × Cell (h - a) → ℝ) (r : v.H.V × Cell (h - a) → ℝ)
    (agree : ∀ i j, Related u.env v.env 2 i j → ∀ t, l (i, t) = r (j, t)) :
    push (Function.uncurry (u.g.route u.m u.col)) l u.v =
      push (Function.uncurry (v.g.route v.m v.col)) r v.v := by
  have e := (agrees he).1
  have same {i i' : u.H.V} {j j' : v.H.V}
      (hi : Related u.env v.env 2 i j) (hj : Related u.env v.env 2 i' j') :
      i = i' ↔ j = j' := (e.agree.restrict (by decide : 2 ≤ 8)).equal hi hj
  choose f hf hrel hblk using counterpart e
  rw [inbound_eq, inbound_eq]
  apply sum_bij f hf
  · intro i hi j hj eq
    exact Prod.ext ((same (hrel _ hi) (hrel _ hj)).mpr (congrArg Prod.fst eq))
      ((hblk _ hi).trans ((congrArg Prod.snd eq).trans (hblk _ hj).symm))
  · intro j hj
    obtain ⟨i, hi, ⟨path, hs, hj', hi'⟩, hb⟩ := counterpart e.symm j hj
    have h : Related u.env v.env 2 i.1 j.1 := ⟨path, hs, hi', hj'⟩
    exact ⟨i, hi, Prod.ext ((same (hrel _ hi) h).mp rfl) ((hblk _ hi).symm.trans hb.symm)⟩
  · intro i hi
    exact (agree _ _ (hrel i hi) i.2).trans (congrArg (fun b => r ((f i hi).1, b)) (hblk i hi))

end Board
end Unification.OmegaNetworks.Assembly.State
end

/-! # One local lookup table for every reachable contraction branch -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.State.Board
open Coloring Packing History Window
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F} {a h z Δ D k b : ℕ} {B' : ℝ}
  {d : ℕ} {A : Format} {read : A.obj → (Source S (h - a) b).obj}
  {hz : 0 < z} {e : ℕ} (M : Book S P z hz) (cap : ℕ) (le : Δ ≤ D)
  {I : Type*} (U : I → State S P a h z Δ D k B')
  (board : ∀ i, (U i).Board d A read) (room : ∀ i, (U i).Room e)
  {Y : Type} (blank : Y)
  (post : I → B (S.m + ((h - a) + 1)) → B a → (Post.record d e M.d (.addr cap)).obj → Y)

theorem print_table (live : ∀ i, (board i).Live)
    (agree : ∀ i j t u, ((board i).recenter t).look = ((board j).recenter u).look →
      ∀ v, post i (childAt t) (cellIndex a t.1.2) v = post j (childAt u) (cellIndex a u.1.2) v)
    (vacant : ∀ i x y, (board i).live x = false → post i x y Post.vacant = blank) :
    ∃ f : (Tile.word S.d a (h - a) d A).obj → Y, ∀ i x y,
      f (Tile.tile (board i).tape x y) =
        post i x y ((U i).records M (room i) cap ((board i).assign M (room i) cap le) x y) := by
  let g i := (board i).assign M (room i) cap le
  have ranked (i : I) : (U i).Ranked (g i) :=
    fun v j => visible_index ((room i).recenter v) j
  let J := Σ i : I, Site ((U i).G.V × Cell a) (h - a)
  let key (x : J) := ((board x.1).recenter x.2).look
  let value (x : J) := post x.1 (childAt x.2) (cellIndex a x.2.1.2)
    (((U x.1).recenter x.2).localRecord M ((room x.1).recenter x.2) cap (g x.1))
  have eqn : Function.FactorsThrough value key := by
    rintro ⟨i, t⟩ ⟨j, u⟩ he
    change ((board i).recenter t).look = ((board j).recenter u).look at he
    have H := (agrees he).1.localRecord (le_refl 8) M ((room i).recenter t) ((room j).recenter u)
      cap (g i) (g j) (index_eq he) (ranked i) (ranked j)
    exact (congrArg _ H).trans (agree i j t u he _)
  let f := Function.extend key value (fun _ => blank)
  refine ⟨f, fun i x y => ?_⟩
  have ht := (board i).live_at M (room i) cap le (live i) x y
  by_cases hl : (board i).live x = true
  · obtain ⟨t, he⟩ := ht.mp hl
    have h₁ : ((g i).vertex t).1 = x := congrArg Prod.fst he
    have h₂ : ((g i).vertex t).2.1 = y := congrArg (fun z => z.2.1) he
    rw [← h₁, ← h₂]
    exact (eqn.extend_apply (fun _ => blank) ⟨i, t⟩).trans
      (congrArg _ ((U i).record_at M (room i) cap (g i) t).symm)
  · have he : Tile.tile (board i).tape x y ∉ Set.range key := by
      rintro ⟨⟨j, t⟩, hq⟩
      have hq' : (board j).live (childAt t) = (board i).live x := congrArg Prod.fst hq
      exact hl (hq' ▸ (live j _).mpr ⟨(t.1.1, t.2), rfl⟩)
    have hv : (U i).records M (room i) cap (g i) x y = Post.vacant :=
      (g i).record_vacant _ _ (x, y, 0) (mt ht.mpr hl)
    exact (Function.extend_apply' _ _ _ he).trans
      ((congrArg _ hv).trans (vacant i x y (Bool.eq_false_iff.mpr hl))).symm

end Unification.OmegaNetworks.Assembly.State.Board
end

/-! # Cost of producing every child record with one additional table label -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.State.Board
open Coloring Packing History Window
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F} {a h z Δ D k b : ℕ} {B' : ℝ}
  {u : State S P a h z Δ D k B'} {d : ℕ} {A : Format}
  {read : A.obj → (Source S (h - a) b).obj}

def raw (p : u.Board d A read) : (Tile.raw S.m S.d a (h - a) d A).obj :=
  (p.live, u.col, p.child, p.parent)

variable {hz : 0 < z} {e : ℕ} (M : Book S P z hz) (cap : ℕ) (le : Δ ≤ D)
    {I : Type*} (U : I → State S P a h z Δ D k B')
    (board : ∀ i, (U i).Board d A read) (room : ∀ i, (U i).Room e)
    (Y : Format) (blank : Y.obj)
    (post : I → B (S.m + ((h - a) + 1)) → B a → (Post.record d e M.d (.addr cap)).obj → Y.obj)

/-- The table is fixed for the entire family, before choosing the
routing bound or admissible dictionary. -/
theorem print_net (live : ∀ i, (board i).Live)
    (agree : ∀ i j t u, ((board i).recenter t).look = ((board j).recenter u).look →
      ∀ v, post i (childAt t) (cellIndex a t.1.2) v = post j (childAt u) (cellIndex a u.1.2) v)
    (vacant : ∀ i x y, (board i).live x = false → post i x y Post.vacant = blank)
    (recip : ∀ i, Fmt.Reciprocal (.vec a A) (board i).parent) :
    ∃ table : Table F, wd table.1 + wd table.2.1 = (Tile.word S.d a (h - a) d A).width + Y.width ∧
      ∀ {u v N t : ℕ} {L : Set (Table F)},
      3 ≤ u → table ∈ L → (Tile.word S.d a (h - a) d A).width + Y.width ≤ u →
      Access F u L (S.m + S.d) v N → 2 ^ a * (Walks 8 S.d A).width ≤ v →
      S.m + ((h - a) + 1) ≤ t → 2 ^ (Tile.radius S.d + ((h - a) + 1)) ≤ t → 2 ^ d ≤ t →
      Computes F u L (Tile.raw S.m S.d a (h - a) d A) (Tile.output S.m a (h - a) Y)
        (fun i => (board i).raw)
        (fun i x y => post i x y ((U i).records M (room i) cap ((board i).assign M (room i) cap le) x y))
        (fun _ => 1) (Tile.bankCost S.m S.d a (h - a) d A v N t + Tile.cost S.m S.d a (h - a) d A Y) := by
  obtain ⟨f, hf⟩ := print_table M cap le U board room blank post live agree vacant
  refine ⟨Tile.gate F (H := Y) f, by simp only [Tile.gate, lookup, wd_word], ?_⟩
  intro u v N t L hu allowed fit access send hm hq hd
  have H := Tile.print_net hu access send hm hq hd (fun i => (board i).raw) recip f fit allowed
  have eqn : (fun i x y => f (Tile.tile (Tile.fill (board i).raw) x y)) =
      fun i x y => post i x y ((U i).records M (room i) cap ((board i).assign M (room i) cap le) x y) :=
    funext fun i => funext fun x => funext fun y => hf i x y
  rwa [eqn] at H

end Unification.OmegaNetworks.Assembly.State.Board
end
