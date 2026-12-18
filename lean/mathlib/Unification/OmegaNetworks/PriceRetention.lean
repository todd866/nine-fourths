-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local tensor and price definitions.
import Unification.OmegaNetworks.PriceFragments
import Unification.OmegaNetworks.PriceParcels

open Unification.OmegaNetworks.Compression.Rounds

/-!
# Charging decoded histories to current and retired ports

Retired internal ports follow the same assignment as tether
endpoints. New core contacts increase the available budget.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Packing.HostNet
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

end Unification.OmegaNetworks.Compression.Packing.HostNet
end

/-! # Splitting the recorded charge into core arity and frozen weight -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Template.Shows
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

end Unification.OmegaNetworks.Compression.Assembly.Template.Shows
end

/-! # The core encoded by a cut presentation -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Template.Shows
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

end Unification.OmegaNetworks.Compression.Assembly.Template.Shows
end

/-! # Exterior payload height of a presented board -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Template.Presents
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

end Unification.OmegaNetworks.Compression.Assembly.Template.Presents
end

/-! # Encoding arity, parked charge, and accumulated history in one word -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Template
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
end Unification.OmegaNetworks.Compression.Assembly.Template
end

/-! # Bounded integer counters for arity, parked charge, and history -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Template.Meter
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

end Unification.OmegaNetworks.Compression.Assembly.Template.Meter
end

/-! # Keeping host metadata while withdrawing isolated scalars -/

noncomputable section
namespace Unification.OmegaNetworks.Compression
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

end Unification.OmegaNetworks.Compression
end

/-! # Combining short controller records and reading neighboring headers -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly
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
end Unification.OmegaNetworks.Compression.Assembly
end

/-! # Formats and costs for computing the mixer and depth records -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Template.Mix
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

end Unification.OmegaNetworks.Compression.Assembly.Template.Mix
end

/-! # The short tables used to select a mixer -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Template.Mix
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

end Unification.OmegaNetworks.Compression.Assembly.Template.Mix
end

/-! # Summing the scaled load and contact counts at each host -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Template.Mix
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

end Unification.OmegaNetworks.Compression.Assembly.Template.Mix
end

/-! # Propagating the base depths through the host graph -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Template.Mix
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

end Unification.OmegaNetworks.Compression.Assembly.Template.Mix
end

/-! # Preparing the matrix of rows used by the mixer election -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Template.Mix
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

end Unification.OmegaNetworks.Compression.Assembly.Template.Mix
end

/-! # Joint circuit for the elected mixer, final depths and contact totals -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Template.Mix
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

end Unification.OmegaNetworks.Compression.Assembly.Template.Mix
end

/-! # Certifying a directed presentation by checking individual bits -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Scheme.Seating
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
end Unification.OmegaNetworks.Compression.Assembly.Scheme.Seating
end

section
/-! # Comparing the two address lists at one host -/

namespace Unification.OmegaNetworks.Compression.Assembly.Attachment.Alias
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

end Unification.OmegaNetworks.Compression.Assembly.Attachment.Alias
end

/-! # Ordered reads from the short records of neighboring hosts -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Attachment
open Coloring

private theorem read_budget (n u v l : ℕ) :
    (100 + (n + u + v + l + u * l)) ^ 50 ≤ (100 + n + u + v + l) ^ 100 := by
  rw [show 100 = 2 * 50 from rfl, pow_mul]
  gcongr
  ring_nf
  omega

set_option maxHeartbeats 800000 in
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

end Unification.OmegaNetworks.Compression.Assembly.Attachment
end

/-! # Reattaching the frozen tables in their original port order -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Scheme.Presentation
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

end Unification.OmegaNetworks.Compression.Assembly.Scheme.Presentation
end

section
/-!
# Reading neighboring rows and comparing old host addresses

The comparison bits are computed once per host and reused in every row.
The width of an address therefore contributes independently of the row count.
-/

namespace Unification.OmegaNetworks.Compression.Assembly.Attachment.Inspect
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

end Unification.OmegaNetworks.Compression.Assembly.Attachment.Inspect
end

/-!
# Keeping a full presentation beside a frozen core

The status mask sends mobile vertices to lane zero and frozen
vertices to lane one. The bit order within each span is unchanged.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly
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
end Unification.OmegaNetworks.Compression.Assembly
end

/-! # Widths, peers and table values under the two-lane placement -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Template.FreezeInput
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

end Unification.OmegaNetworks.Compression.Assembly.Template.FreezeInput
end

/-!
# Computing both records at the input to a frozen round

Ask for the cut on the first copy and carry the status bits and
original labels on the second. Serializing a short label only
reindexes its positions.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Template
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

end Unification.OmegaNetworks.Compression.Assembly.Template
end

/-! # Presenting the attached diagram on two station lanes -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Template.FreezeInput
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

end Unification.OmegaNetworks.Compression.Assembly.Template.FreezeInput
end

/-!
# The two presentations of a concentrated term

The mobile part retains the order of each unit packet. The full
presentation restores the frozen tables and their tethers.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Template.Shows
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

end Unification.OmegaNetworks.Compression.Assembly.Template.Shows
end

/-! # The retained exterior payload needs no further permutation -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Template.Shows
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

end Unification.OmegaNetworks.Compression.Assembly.Template.Shows
end

/-!
# Encoding the active atoms and local wire spans

Unused atom slots are turned off. Unused hidden slots have zero
width. Counting them as unused but positive-width wires would
multiply a contraction by an unwanted power of two.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.History
open Classical Coloring

structure Packed (A T : Type) (e l s d : ℕ) where
  tag : A → B l
  width : T → B d
  ptr : A → B s → (B e ⊕ T) × B d

namespace Packed
variable {A T F : Type} {m e l s d : ℕ}
  (p : Packed A T e l s d) (g : A ↪ B m) (f : T ↪ B e)

def link (r : (B e ⊕ T) × B d) : (pointer e d).obj :=
  (r.1.isRight, Sum.elim id f r.1, r.2)

def encode : (code m e l s d).obj :=
  (Function.extend f p.width (fun _ => 0),
   Function.extend g (fun i => (true, p.tag i, link f ∘ p.ptr i))
     (fun _ => (false, 0, fun _ => (false, 0, 0))))

theorem store (i : A) :
    ((p.encode g f).2 (g i)) = (true, p.tag i, link f ∘ p.ptr i) :=
  by simp only [encode, g.injective.extend_apply]

def atoms : A ≃ Menu.Atom (p.encode g f) := Equiv.ofBijective
  (fun i => ⟨g i, by rw [store]⟩) ⟨fun _ _ h => g.injective (congrArg Subtype.val h), by
    rintro ⟨j, hj⟩
    by_cases he : j ∈ Set.range g
    · obtain ⟨i, rfl⟩ := he
      exact ⟨i, rfl⟩
    · simp only [encode] at hj
      rw [Function.extend_apply' _ _ _ he] at hj
      cases hj⟩

@[simp] theorem tag_eq (i : A) : Menu.label (p.encode g f) (p.atoms g f i) = p.tag i :=
  congrArg (fun a => a.2.1) (p.store g f i)

@[simp] theorem ref_eq (i : A) (j : B s) :
    Menu.ref (p.encode g f) (p.atoms g f i) j = link f (p.ptr i j) :=
  congrArg (fun a => a.2.2 j) (p.store g f i)

variable (M : Menu F l s d) (w : B e → ℕ)

abbrev Inner := Σ t : T, Fin (M.length (p.width t))

@[simp] theorem hidden_eq (t : T) :
    M.hidden (p.encode g f) (f t) = M.length (p.width t) :=
  by simp only [Menu.hidden, encode, f.injective.extend_apply]

def inner (h₀ : M.length 0 = 0) : p.Inner M ≃ Positions (M.hidden (p.encode g f)) :=
  Equiv.ofBijective (fun t => ⟨f t.1, (t.2.cast (p.hidden_eq g f M t.1).symm)⟩) ⟨by
    rintro ⟨i, n⟩ ⟨j, r⟩ h
    have hi : i = j := f.injective (congrArg Sigma.fst h)
    subst j
    have hr : n.val = r.val := congrArg (fun x => x.2.val) h
    rw [Fin.ext hr], by
    rintro ⟨j, r⟩
    by_cases he : j ∈ Set.range f
    · obtain ⟨i, rfl⟩ := he
      exact ⟨⟨i, r.cast (p.hidden_eq g f M i)⟩, rfl⟩
    · have ht : M.hidden (p.encode g f) j = 0 := by
        simp only [Menu.hidden, encode]
        rw [Function.extend_apply' _ _ _ he, h₀]
      exact (Fin.elim0 (r.cast ht))⟩

def cap (r : (B e ⊕ T) × B d) := Sum.elim w (M.length ∘ p.width) r.1

theorem cap_eq (r : (B e ⊕ T) × B d) :
    M.capacity w (p.encode g f) (link f r) = p.cap M w r := by
  rcases r with ⟨i|t, x⟩
  · rfl
  · exact p.hidden_eq g f M t

def Fits := ∀ i j (t : Fin (M.width (p.tag i) j)),
  M.length (p.ptr i j).2 + t.val < p.cap M w (p.ptr i j)

theorem fits_code (h : p.Fits M w) : M.Fits w (p.encode g f) := by
  intro i
  obtain ⟨t, rfl⟩ := (p.atoms g f).surjective i
  intro j
  rw [tag_eq, ref_eq, cap_eq]
  exact h t j

def resolve (r : (B e ⊕ T) × B d) (i : Fin (p.cap M w r)) : Positions w ⊕ p.Inner M :=
  match r with
  | (.inl b, _) => .inl ⟨b, i⟩
  | (.inr t, _) => .inr ⟨t, i⟩

theorem resolve_eq (h₀ : M.length 0 = 0) (r : (B e ⊕ T) × B d)
    (i : Fin (p.cap M w r)) :
    M.resolve w (p.encode g f) (link f r) (i.cast (p.cap_eq g f M w r).symm) =
      (p.resolve M w r i).map id (p.inner g f M h₀) := by
  rcases r with ⟨b|t, x⟩ <;> rfl

variable [Fintype A] [Fintype T]

def history (h : p.Fits M w) : History F (Positions w) where
  A := A
  E := p.Inner M
  I i := Positions (M.width (p.tag i))
  value i := M.value (p.tag i)
  read i t := p.resolve M w (p.ptr i t.1) ⟨_, h i t.1 t.2⟩

private theorem value_congr {a b : B l} (he : a = b)
    {x : Positions (M.width a) → Bool} {y : Positions (M.width b) → Bool}
    (h : ∀ j t, x ⟨j, t⟩ = y ⟨j, t.cast (congrArg (fun a => M.width a j) he)⟩) :
    M.value a x = M.value b y := by
  subst b
  exact congrArg _ (funext (fun ⟨j, t⟩ => h j t))

omit [Fintype A] [Fintype T] in
private theorem resolve_congr {i j : (pointer e d).obj} (he : i = j)
    {v : Fin (M.capacity w (p.encode g f) i)} {u : Fin (M.capacity w (p.encode g f) j)}
    (hv : v.val = u.val) :
    M.resolve w (p.encode g f) i v = M.resolve w (p.encode g f) j u := by
  subst j
  rw [Fin.ext hv]

private theorem eval_equiv [Field F] {X : Type} (U V : History F X)
    (a : U.A ≃ V.A) (t : U.E ≃ V.E) (x : X → Bool)
    (h : ∀ z i, U.value i (Sum.elim x z ∘ U.read i) =
      V.value (a i) (Sum.elim x (z ∘ t.symm) ∘ V.read (a i))) :
    U.eval x = V.eval x := by
  unfold eval
  apply Fintype.sum_equiv (t.arrowCongr (Equiv.refl Bool))
  intro z
  exact Fintype.prod_equiv a _ _ (h z)

theorem decode [Field F] (h₀ : M.length 0 = 0) (h : p.Fits M w) (x : Positions w → Bool) :
    M.decode w (p.encode g f) x = (p.history M w h).eval x := by
  let c := p.encode g f
  let e := p.inner g f M h₀
  let hc := p.fits_code g f M w h
  rw [Menu.decode, dite_eq_left hc]
  symm
  refine eval_equiv (p.history M w h) (M.history w c hc) (p.atoms g f) e x ?_
  intro z i
  apply value_congr M (p.tag_eq g f i).symm
  intro j t
  let r := p.ptr i j
  let q : Fin (p.cap M w r) := ⟨_, h i j t⟩
  let u := Menu.ref c (p.atoms g f i) j
  have hu : u = link f r := p.ref_eq g f i j
  let k := t.cast (congrArg (fun a => M.width a j) (p.tag_eq g f i).symm)
  let o : Fin (M.capacity w c u) := ⟨_, hc (p.atoms g f i) j k⟩
  have ho : M.resolve w c u o = (p.resolve M w r q).map id e := by
    rw [← p.resolve_eq g f M w h₀]
    apply p.resolve_congr g f M w hu
    change M.length u.2.2 + t.val = M.length r.2 + t.val
    rw [hu]; rfl
  change Sum.elim x z (p.resolve M w r q) =
    Sum.elim x (z ∘ e.symm) (M.resolve w c u o)
  rw [ho]
  cases p.resolve M w r q with
  | inl a => rfl
  | inr a => exact (congrArg z (e.symm_apply_apply a)).symm

end Packed
end Unification.OmegaNetworks.Compression.Assembly.History
end

/-!
# A common menu for heterogeneous atomic factors

Spans of different types share one address space. The description
contains no array of scalar coefficients. A label fixes both the
span widths and the function of their bits.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.History
open Coloring Classical

structure Atom (F : Type) where
  Span : Type
  width : Span → ℕ
  weight : ((j : Span) → Fin (width j) → Bool) → F

variable {F : Type} {s l d : ℕ}

structure Entry (F : Type) (s : ℕ) where
  width : B s → ℕ
  weight : (Positions width → Bool) → F

def Atom.pack (a : Atom F) (index : a.Span ↪ B s) : Entry F s where
  width := Function.extend index a.width (fun _ => 0)
  weight x := a.weight fun j t => x ⟨index j, t.cast (index.injective.extend_apply _ _ _).symm⟩

def Entry.eval (e : Entry F s) (x : B s → ℕ → Bool) := e.weight fun j => x j.1 j.2.val

theorem Atom.eval_pack (a : Atom F) (index : a.Span ↪ B s) (x : B s → ℕ → Bool) :
    (a.pack index).eval x = a.weight (fun j t => x (index j) t.val) := rfl

variable {L : Type} [Field F] (a : L → Atom F)
    (names : L ↪ B l) (index : ∀ i, (a i).Span ↪ B s) (len : B d → ℕ)

private def entries := Function.extend names (fun i => (a i).pack (index i))
  (fun _ => (⟨fun _ => 0, fun _ => 1⟩ : Entry F s))

def menu : Menu F l s d where
  width i := (entries a names index i).width
  value i := (entries a names index i).weight
  length := len

theorem menu_width (i : L) (j : (a i).Span) :
    (menu a names index len).width (names i) (index i j) = (a i).width j := by
  simp only [menu, entries, names.injective.extend_apply, Atom.pack, (index i).injective.extend_apply]

theorem menu_empty (i : L) (j : B s) (hj : j ∉ Set.range (index i)) :
    (menu a names index len).width (names i) j = 0 := by
  simp only [menu, entries, names.injective.extend_apply, Atom.pack]
  exact Function.extend_apply' _ _ _ hj

theorem menu_value (i : L) (x : B s → ℕ → Bool) :
    (menu a names index len).value (names i) (fun j => x j.1 j.2.val) =
      (a i).weight (fun j t => x (index i j) t.val) := by
  change (entries a names index (names i)).eval x = _
  rw [entries, names.injective.extend_apply, Atom.eval_pack]

end Unification.OmegaNetworks.Compression.Assembly.History
end
