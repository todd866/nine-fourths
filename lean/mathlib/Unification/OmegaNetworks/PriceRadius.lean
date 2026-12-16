-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local tensor and price definitions.
import Unification.OmegaNetworks.PriceRetention

open Unification.OmegaNetworks.Compression.Rounds

/-!
# Standardized factors of a wire-saving step

An old station is named by its pattern and its station index. A
six-party role is named by one selector and a site number. A product
of untouched wire checks only needs its number of incidences.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.History
open Coloring Packing Classical Spectral.Tensor

variable {F : Type} [Field F] (S : Scheme F) (P : Gadget F) (z : ℕ) (hz : 0 < z)

abbrev Role := (Fin P.copies × ↥P.shapes) × Fin 6
abbrev Kind (c : ℕ) := (B S.ℓ × B S.k) ⊕ Role P ⊕ B c

def original (p : B S.ℓ × B S.k) : Atom F where
  Span := B S.e
  width := (S.decode p.1).width p.2
  weight := (S.decode p.1).value p.2

namespace Role
variable {P} (r : Role P)

abbrev Demand := {q : Fin 2 × Bool //
  (if q.2 then (sixDemandPair q.1).2 else (sixDemandPair q.1).1) = r.2}

abbrev Supply := {q : Σ j : Fin 8, Fin (r.1.2.val j) //
  (sixPair q.1).1 = r.2 ∨ (sixPair q.1).2 = r.2}

abbrev Port := r.Demand ⊕ r.Supply
def width : r.Port → ℕ := Sum.elim (fun _ => P.b * z) (fun _ => z)

variable {z}

private def demands (x : ∀ j : r.Port, Fin (width z r j) → Bool) (s : Bool)
    (q : Fin 2 × Fin (P.b * z)) : Bool :=
  if h : (if s then (sixDemandPair q.1).2 else (sixDemandPair q.1).1) = r.2
    then x (.inl ⟨(q.1, s), h⟩) q.2 else false

private def supplies (x : ∀ j : r.Port, Fin (width z r j) → Bool)
    (q : Σ j : Fin 8, Fin (r.1.2.val j * z)) : Bool :=
  if h : (sixPair q.1).1 = r.2 ∨ (sixPair q.1).2 = r.2
    then x (.inr ⟨⟨q.1, (finProdFinEquiv.symm q.2).1⟩, h⟩) (finProdFinEquiv.symm q.2).2
    else false

def atom (hz : 0 < z) : Atom F where
  Span := r.Port
  width := width z r
  weight x := (P.packet z hz).rule.entry r.1 r.2 (r.demands x false) (r.demands x true) (r.supplies x)

theorem eval (hz : 0 < z) (x : ∀ j : r.Port, Fin (width z r j) → Bool)
    (L R : Fin 2 × Fin (P.b * z) → Bool) (U : (Σ j : Fin 8, Fin (r.1.2.val j * z)) → Bool)
    (hd : ∀ (p : r.Demand) t, x (.inl p) t = (if p.1.2 then R else L) (p.1.1, t))
    (hs : ∀ (p : r.Supply) t, x (.inr p) t = U ⟨p.1.1, finProdFinEquiv (p.1.2, t)⟩) :
    (r.atom hz).weight x = (P.packet z hz).rule.entry r.1 r.2 L R U := by
  apply (P.packet z hz).rule.local'
  · rintro ⟨j, t⟩ h
    simp only [demands, Bool.false_eq_true, ite_false, dite_eq_left h]
    exact hd ⟨(j, false), h⟩ t
  · rintro ⟨j, t⟩ h
    simp only [demands, ite_true, dite_eq_left h]
    exact hd ⟨(j, true), h⟩ t
  · rintro ⟨j, t⟩ h
    simp only [supplies, dite_eq_left h]
    refine (hs ⟨⟨j, (finProdFinEquiv.symm t).1⟩, h⟩ (finProdFinEquiv.symm t).2).trans ?_
    exact congrArg (fun t => U ⟨j, t⟩) (finProdFinEquiv.apply_symm_apply t)

end Role

def checks (n : ℕ) : Atom F where
  Span := Fin n × Option (Fin P.b)
  width j := j.2.elim (P.b * z) (fun _ => z)
  weight x := if ∀ (j : Fin n) (b : Fin P.b) (t : Fin z),
    x (j, none) (finProdFinEquiv (b, t)) = x (j, some b) t then 1 else 0

def kind {c : ℕ} : Kind S P c → Atom F
  | .inl p => original S p
  | .inr (.inl r) => r.atom hz
  | .inr (.inr q) => checks P z q.val

end Unification.OmegaNetworks.Compression.Assembly.History
end

/-! # A live tether carries at least one complete exterior span -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Scheme.Presentation
open Packing
open scoped Classical
variable {F T : Type} [Field F] {x y : Wire} {L : Fringe x y T}
  {h u : ℕ} {H : HostNet F L h u} {S : Scheme F} {r : S.format.obj}
  (p : S.Presentation r H.diagram)

theorem contacts {n : ℕ} (h : ∀ j, n ≤ p.borderWidth j) (i : slots x ⊕ slots y) :
    n ≤ H.tetherLoad (H.far i) := by
  obtain ⟨⟨j, t⟩, rfl⟩ := p.exteriorBits.surjective i
  have eqn (t) : H.far (p.exteriorBits ⟨j, t⟩) = H.units.place j.val.1 :=
    congrArg H.units.place (p.border_station _)
  rw [eqn]
  let w := H.units.place j.val.1
  let e (t : Fin (p.borderWidth j)) : {q // H.far q = w} := ⟨p.exteriorBits ⟨j, t⟩, eqn t⟩
  have he : Function.Injective e := by
    intro l k hh
    exact eq_of_heq (Sigma.mk.inj (p.exteriorBits.injective (congrArg Subtype.val hh))).2
  have hc := Fintype.card_le_of_injective e he
  rw [Fintype.card_fin] at hc
  refine ((h j).trans hc).trans_eq ?_
  apply Nat.cast_injective (R := ℝ)
  rw [HostNet.tetherLoad, port_load]
  change _ = push H.far (fun _ => 1) w
  simp only [push, Finset.sum_boole, Fintype.card_subtype]

end Unification.OmegaNetworks.Compression.Assembly.Scheme.Presentation
end

/-! # Assigning the exposed spans and arguments to a new record -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.History.Subround
open Coloring Packing
open scoped Classical

variable {T F : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {h z a : ℕ}
  (P : Gadget F) (G : HostNet F L h (P.b * z))
  {Δ D k : ℕ} {B' : ℝ} (g : Grouping G.N G.C Δ D k B' G.load)
  (m : Matching (g.ends G.src G.ix) (g.ends G.dst G.ix) G.ix) (i : g.Choice m P)
  {S : Scheme F} {r : S.format.obj} (p : S.Presentation r G.diagram)
  (q : G.Projection Δ D a) (U : Scheme F)

/-- Outgoing and incoming spans share one local address list. -/
structure Allocation where
  host : q.W ↪ B U.m
  block : Cell a ↪ B U.h
  index : q.W → q.W → B U.d
  seat : ∀ v, Visible g m P G.units i p v ↪ B U.e

namespace Allocation
variable {P G g m i p q U} (A : Allocation P G g m i p q U)

def vertex : Site G.V h ↪ U.Vtx where
  toFun v := (A.host (q.place v).1, A.block (q.place v).2, 0)
  inj' _ _ he := q.place.injective (Prod.ext (A.host.injective (Prod.mk.inj he).1)
    (A.block.injective (Prod.mk.inj (Prod.mk.inj he).2).1))

local notation "atSite" => whereAt g m P G.units i p

def slot (j : Face g m P i p) := A.seat (atSite j) ⟨j, rfl⟩

theorem slot_eq (v : Site G.V h) (j : Visible g m P G.units i p v) :
    A.slot j.val = A.seat v j := by
  obtain ⟨j, rfl⟩ := j
  rfl

def span (j : Face g m P i p) : U.Span := (A.vertex (atSite j), A.slot j)

theorem span_injective : Function.Injective A.span := by
  intro j k he
  have hk := A.vertex.injective (Prod.mk.inj he).1
  let t : Visible g m P G.units i p (atSite k) := ⟨j, hk⟩
  have h : A.seat _ t = A.seat _ ⟨k, rfl⟩ := (A.slot_eq _ t).symm.trans (Prod.mk.inj he).2
  exact congrArg Subtype.val ((A.seat _).injective h)

structure Lengths (out : U.format.obj) : Prop where
  used : ∀ j, U.width out (A.span j) = visibleWidth g m P i p z j
  idle : ∀ t ∉ Set.range A.span, U.width out t = 0

variable {out : U.format.obj} (l : A.Lengths out)

include l in
theorem length_at (v : Site G.V h) (j : Visible g m P G.units i p v) :
    U.width out (A.vertex v, A.seat v j) = visibleWidth g m P i p z j.val := by
  obtain ⟨j, rfl⟩ := j
  exact l.used j

def orderPins (v : Site G.V h) :
    (Σ j : Visible g m P G.units i p v, Fin (visibleWidth g m P i p z j.val)) ≃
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
    let t : Visible g m P G.units i p v := ⟨k, A.vertex.injective (Prod.mk.inj hk).1⟩
    have he : A.seat v t = j := (A.slot_eq v t).symm.trans (Prod.mk.inj hk).2
    have hl : b.val < visibleWidth g m P i p z t.val := by rw [← A.length_at l, he]; exact b.isLt
    refine ⟨⟨t, ⟨b.val, hl⟩⟩, Sigma.ext he ?_⟩
    exact (Fin.heq_ext_iff (congrArg (fun j => U.width out (A.vertex v, j)) he)).mpr rfl⟩

def pin (hz : 0 < z) (v : Site G.V h) :
    (g.contract m P G.units hz i).Port v ≃ U.LocalPin out (A.vertex v) :=
  (visibleBits g m P G.units hz i p v).symm.trans (A.orderPins l v)

theorem pin_at (hz : 0 < z) (v : Site G.V h) (j : Visible g m P G.units i p v)
    (k : Fin (visibleWidth g m P i p z j.val)) :
    A.pin l hz v (visibleBits g m P G.units hz i p v ⟨j, k⟩) =
      ⟨A.seat v j, k.cast (A.length_at l v j).symm⟩ := by
  rw [pin, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

end Allocation
end Unification.OmegaNetworks.Compression.Assembly.History.Subround
end

/-!
# Span addresses in a matched subround

Demands and merged supplies have the same hidden address at both
ends. A surviving supply and an exterior span keep their visible
offsets. These statements also cover wires whose ends coincide.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.History.Subround.PortMap

open Packing
open scoped Classical

variable {F V E : Type} [Field F] [Fintype V] [Fintype E] {a b : Wire}
  {N C : V → Finset V} {Δ D h k : ℕ} {B : ℝ} {l : V → Cell h → ℝ}
  (g : Grouping N C Δ D k B l) {src dst : E → V} {ix : E → Cell h}
  (m : Matching (g.ends src ix) (g.ends dst ix) ix)
  (P : Gadget F) {G : Diagram F a b} {z : ℕ}
  (s : Bundles G src dst ix (P.b * z)) (i : g.Choice m P)
  {S : Scheme F} {r : S.format.obj} (p : S.Presentation r G) (v : Site V h)

abbrev Port := Visible g m P s i p v ⊕ Hidden g m P i v

def width : Port g m P s i p v → ℕ :=
  Sum.elim (fun j => visibleWidth g m P i p z j.val) (fun j => segmentWidth g m P i z j.val)

def bit (hz : 0 < z) : (j : Port g m P s i p v) → Fin (width g m P s i p v j) →
    Bit (cluster g m P s hz i)
  | .inl q, b => .inl (faceBits g m P s hz i p ⟨q.val, b⟩)
  | .inr q, b => .inr ⟨v, hiddenBits g m P s hz i v ⟨q, b⟩⟩

def exterior (x : p.BorderSpan) (he : g.assign m P s i x.val.1 = v) : Port g m P s i p v :=
  .inl ⟨.inl x, he⟩

theorem width_exterior (x : p.BorderSpan) (he : g.assign m P s i x.val.1 = v) :
    width g m P s i p v (exterior g m P s i p v x he) = p.borderWidth x := rfl

def demand (e : E) (t : Bool)
    (he : g.route m (g.layout m P i) (cond t (dst e) (src e)) (ix e) = v) : Port g m P s i p v :=
  .inr ⟨cond t (.inr (.inl e)) (.inl e), by cases t <;> exact Prod.ext he he⟩

theorem width_demand (e : E) (t : Bool)
    (he : g.route m (g.layout m P i) (cond t (dst e) (src e)) (ix e) = v) :
    width g m P s i p v (demand g m P s i p v e t he) = P.b * z := by cases t <;> rfl

abbrev supplySite (e : g.Supply m P i) (t : Bool) :=
  cond t (g.contact m (g.layout m P i) e).2 (g.contact m (g.layout m P i) e).1

def supply (e : g.Supply m P i) (t : Bool) (he : supplySite g m P i e t = v) :
    Port g m P s i p v :=
  if h : (g.contact m (g.layout m P i) e).1 = (g.contact m (g.layout m P i) e).2
  then .inr ⟨.inr (.inr e), by
    cases t
    · exact Prod.ext he (h.symm.trans he)
    · exact Prod.ext (h.trans he) he⟩
  else .inl ⟨.inr (⟨e, h⟩, t), he⟩

theorem width_supply (e : g.Supply m P i) (t : Bool) (he : supplySite g m P i e t = v) :
    width g m P s i p v (supply g m P s i p v e t he) = z := by
  unfold supply
  split <;> rfl

variable (hz : 0 < z)
local notation "H" => cluster g m P s hz i

theorem address_exterior (x : p.BorderSpan) (he : g.assign m P s i x.val.1 = v)
    (j : Fin (p.borderWidth x)) :
    address H (old g m P s hz i (boundaryEnd G (p.exteriorBits ⟨x, j⟩))) =
      bit g m P s i p v hz (exterior g m P s i p v x he) (j.cast (width_exterior g m P s i p v x he).symm) := by
  change _ = (Sum.inl (boundaryEnd (g.contract m P s hz i) (p.exteriorBits ⟨x, j⟩)) : Bit H)
  cases p.exteriorBits ⟨x, j⟩ <;> rfl

private theorem address_internal (q : Hidden g m P i v) (j : Fin (segmentWidth g m P i z q.val))
    (t : Bool) :
    let b := segmentBits g m P s hz i ⟨q.val, j⟩
    address H (cond t (.inr (.inr b)) (.inl (.inr b))) =
      .inr ⟨v, hiddenBits g m P s hz i v ⟨q, j⟩⟩ := by
  have e : (H).edges.symm (segmentBits g m P s hz i ⟨q.val, j⟩) =
      .inr ⟨v, hiddenBits g m P s hz i v ⟨q, j⟩⟩ :=
    (H).edges.symm_apply_eq.mpr rfl
  cases t <;> simp only [cond, address, e, Sum.map_inr, id_eq]

theorem address_demand_old (e : E) (t : Bool)
    (he : g.route m (g.layout m P i) (cond t (dst e) (src e)) (ix e) = v) (j : Fin (P.b * z)) :
    let b := s.bits.symm (e, j)
    address H (old g m P s hz i (cond t (.inr (.inr b)) (.inl (.inr b)))) =
      bit g m P s i p v hz (demand g m P s i p v e t he) (j.cast (width_demand g m P s i p v e t he).symm) := by
  cases t
  · exact address_internal g m P s i v hz ⟨.inl e, Prod.ext he he⟩ j false
  · exact address_internal g m P s i v hz ⟨.inr (.inl e), Prod.ext he he⟩ j true

theorem address_demand_new (e : E) (t : Bool)
    (he : g.route m (g.layout m P i) (cond t (dst e) (src e)) (ix e) = v) (j : Fin (P.b * z)) :
    let b := s.bits.symm (e, j)
    address H (cond t (right g m P s hz i b) (left g m P s hz i b)) =
      bit g m P s i p v hz (demand g m P s i p v e t he) (j.cast (width_demand g m P s i p v e t he).symm) := by
  cases t
  · exact address_internal g m P s i v hz ⟨.inl e, Prod.ext he he⟩ j true
  · exact address_internal g m P s i v hz ⟨.inr (.inl e), Prod.ext he he⟩ j false

theorem bit_congr {x y : Port g m P s i p v} (h : x = y)
    {u : Fin (width g m P s i p v x)} {w : Fin (width g m P s i p v y)} (e : u.val = w.val) :
    bit g m P s i p v hz x u = bit g m P s i p v hz y w := by
  subst y
  rw [Fin.ext e]

theorem address_supply (e : g.Supply m P i) (t : Bool) (he : supplySite g m P i e t = v) (j : Fin z) :
    address H (Subround.supply g m P s hz i (cond t (g.supplies m e).2 (g.supplies m e).1) (e, j)) =
      bit g m P s i p v hz (supply g m P s i p v e t he) (j.cast (width_supply g m P s i p v e t he).symm) := by
  let c := g.layout m P i
  by_cases h : (g.contact m c e).1 = (g.contact m c e).2
  · have hh : g.contact m c e = (v, v) := by
      cases t
      · exact Prod.ext he (h.symm.trans he)
      · exact Prod.ext (h.trans he) he
    let q : Hidden g m P i v := ⟨.inr (.inr e), hh⟩
    have eq : supply g m P s i p v e t he = .inr q := dite_eq_left h
    refine Eq.trans ?_ (bit_congr g m P s i p v hz eq.symm (u := j) rfl)
    unfold Subround.supply
    split
    · exact address_internal g m P s i v hz q j false
    · exact address_internal g m P s i v hz q j true
  · let r : g.Survivors m P i := ⟨e, h⟩
    let q : Visible g m P s i p v := ⟨.inr (r, t), he⟩
    have eq : supply g m P s i p v e t he = .inl q := dite_eq_right h
    refine Eq.trans ?_ (bit_congr g m P s i p v hz eq.symm (u := j) rfl)
    have hn : (g.supplies m e).1 ≠ (g.supplies m e).2 := by
      rw [← g.locate_supply m c e] at h
      exact fun hh => h (congrArg (g.locate m c) hh)
    have hx : (H).edges.symm (.inr (.inr (e, j))) = .inl (g.remaining m P s hz i (r, j)) :=
      (H).edges.symm_apply_eq.mpr rfl
    cases t <;> simp only [cond, Subround.supply, hn, ↓reduceIte, address, hx] <;> rfl

end Unification.OmegaNetworks.Compression.Assembly.History.Subround.PortMap
end

/-! # Local argument maps for a contraction code -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.History.Subround
open Packing
open scoped Classical

variable {F V E : Type} [Field F] [Fintype V] [Fintype E] {x y : Wire}
  {N C : V → Finset V} {Δ D h k : ℕ} {B : ℝ} {l : V → Cell h → ℝ}
  (g : Grouping N C Δ D k B l) {src dst : E → V} {ix : E → Cell h}
  (m : Matching (g.ends src ix) (g.ends dst ix) ix)
  (P : Gadget F) {G : Diagram F x y} {z : ℕ}
  (s : Bundles G src dst ix (P.b * z)) (hz : 0 < z) (i : g.Choice m P)
  {S : Scheme F} {r : S.format.obj} (p : S.Presentation r G) (v : Site V h)

/-- Every nonempty span of the atom reads one full span in the new
station, either visible or summed over internally. -/
structure AtomMap (a : History.Atom F) (u : (before g m P s hz i).V) where
  slot (j : a.Span) (h : 0 < a.width j) : PortMap.Port g m P s i p v
  size (j) (h) : PortMap.width g m P s i p v (slot j h) = a.width j
  value (w : Bit (cluster g m P s hz i) → Bool) :
    a.weight (fun j t => w (PortMap.bit g m P s i p v hz
      (slot j (Nat.zero_lt_of_lt t.isLt)) (t.cast (size _ _).symm))) =
      factor (cluster g m P s hz i) u w

end Unification.OmegaNetworks.Compression.Assembly.History.Subround
end

/-! # Span links for an actual six-party gadget -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.History
open Packing Spectral.Tensor Classical

variable {F : Type} [Field F] {P : Gadget F}

def Role.side (r : Role P) (p : r.Supply) : Bool :=
  decide ((sixPair p.val.1).2 = r.2)

theorem Role.end_eq (r : Role P) (p : r.Supply) :
    cond (r.side p) (sixPair p.val.1).2 (sixPair p.val.1).1 = r.2 := by
  by_cases h : (sixPair p.val.1).2 = r.2
  · simp [side, h]
  · simpa [side, h] using p.property.resolve_right h

namespace Subround

variable {V E : Type} [Fintype V] [Fintype E] {a b : Wire}
  {N C : V → Finset V} {Δ D h k : ℕ} {B : ℝ} {l : V → Cell h → ℝ}
  (g : Grouping N C Δ D k B l) {src dst : E → V} {ix : E → Cell h}
  (m : Matching (g.ends src ix) (g.ends dst ix) ix)
  (P : Gadget F) {G : Diagram F a b} {z : ℕ}
  (s : Bundles G src dst ix (P.b * z)) (i : g.Choice m P)
  {S : Scheme F} {r : S.format.obj} (p : S.Presentation r G) (v : Site V h)

local notation "col" => g.layout m P i

theorem supply_at (e : g.Supply m P i) (t : Bool) :
    PortMap.supplySite g m P i e t =
      g.locate m col (cond t (g.supplies m e).2 (g.supplies m e).1) := by
  have he := g.locate_supply m col e
  cases t
  · exact congrArg Prod.fst he.symm
  · exact congrArg Prod.snd he.symm

variable (e : m.items) (j : Fin 6) (hv : g.party m (g.layout m P i) e j = v)

abbrev role : Role P := (i e, j)
local notation "R" => role g m P i e j

def roleEdge (u : (R).Supply) : g.Supply m P i := .inl ⟨e, u.val⟩

theorem match_demand (q : (R).Demand) :
    let f := m.pairEdge (e, q.val.1)
    g.route m col (cond q.val.2 (dst f) (src f)) (ix f) = g.party m col e j := by
  rcases q with ⟨⟨q, d⟩, hq⟩
  have he := g.rep_demand m col e q
  cases d
  · change (sixDemandPair q).1 = j at hq
    subst j
    exact congrArg (fun p => g.route m col p.1 p.2) (congrArg Prod.fst he.symm)
  · change (sixDemandPair q).2 = j at hq
    subst j
    exact congrArg (fun p => g.route m col p.1 p.2) (congrArg Prod.snd he.symm)

omit [Fintype E] in
theorem match_supply (u : (R).Supply) :
    let f := g.supplies m (roleEdge g m P i e j u)
    cond ((R).side u) f.2 f.1 = .inl ⟨e, j⟩ := by
  have he := (R).end_eq u
  cases h : (R).side u <;> rw [h] at he <;>
    exact congrArg (fun j : Fin 6 => (.inl ⟨e, j⟩ : g.Parties m)) he

include hv in
theorem match_site (u : (R).Supply) :
    PortMap.supplySite g m P i (roleEdge g m P i e j u) ((R).side u) = v := by
  rw [supply_at, match_supply]
  exact hv

def matchLinks : (R).Port → PortMap.Port g m P s i p v
  | .inl q => PortMap.demand g m P s i p v (m.pairEdge (e, q.val.1)) q.val.2
      ((match_demand g m P i e j q).trans hv)
  | .inr u => PortMap.supply g m P s i p v (roleEdge g m P i e j u) ((R).side u)
      (match_site g m P i v e j hv u)

theorem match_width (q : (R).Port) :
    PortMap.width g m P s i p v (matchLinks g m P s i p v e j hv q) = Role.width z (R) q := by
  rcases q with q | u
  · exact PortMap.width_demand g m P s i p v _ _ ((match_demand g m P i e j q).trans hv)
  · exact PortMap.width_supply g m P s i p v _ _ (match_site g m P i v e j hv u)

theorem match_weight (hz : 0 < z) (w : Bit (cluster g m P s hz i) → Bool) :
    ((R).atom hz).weight (fun q t => w (PortMap.bit g m P s i p v hz
      (matchLinks g m P s i p v e j hv q) (t.cast (match_width g m P s i p v e j hv q).symm))) =
      factor (cluster g m P s hz i) (.inr (.inl ⟨e, j⟩)) w := by
  rw [paired_factor]
  refine Role.eval (R) hz _ _ _ _ ?_ ?_
  · intro q t
    have he := PortMap.address_demand_new g m P s i p v hz (m.pairEdge (e, q.val.1)) q.val.2
      ((match_demand g m P i e j q).trans hv) t
    rcases q with ⟨⟨q, d⟩, hq⟩
    cases d <;> exact congrArg w he.symm
  · intro u t
    let f := roleEdge g m P i e j u
    have he := PortMap.address_supply g m P s i p v hz f ((R).side u) (match_site g m P i v e j hv u) t
    rw [match_supply] at he
    have eb : inserted g m P i e ⟨u.val.1, finProdFinEquiv (u.val.2, t)⟩ = (f, t) := by
      simp only [inserted, Equiv.symm_apply_apply]
      rfl
    exact (congrArg w he.symm).trans
      (congrArg (read g m P s hz i w ∘ supply g m P s hz i (.inl ⟨e, j⟩)) eb.symm)

def matchMap (hz : 0 < z) :
    AtomMap g m P s hz i p v ((R).atom hz) (.inr (.inl ⟨e, j⟩)) where
  slot q _ := matchLinks g m P s i p v e j hv q
  size q _ := match_width g m P s i p v e j hv q
  value := match_weight g m P s i p v e j hv hz

end Subround
end Unification.OmegaNetworks.Compression.Assembly.History
end

/-! # One checker row per incidence of an untouched wire -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.History.Subround
open Packing Classical

variable {F V E : Type} [Field F] [Fintype V] [Fintype E] {a b : Wire}
  {N C : V → Finset V} {Δ D h k : ℕ} {B : ℝ} {l : V → Cell h → ℝ}
  (g : Grouping N C Δ D k B l) {src dst : E → V} {ix : E → Cell h}
  (m : Matching (g.ends src ix) (g.ends dst ix) ix)
  (P : Gadget F) {G : Diagram F a b} {z : ℕ}
  (s : Bundles G src dst ix (P.b * z)) (i : g.Choice m P)

abbrev CheckRow (v : V × Cell h) :=
  {q : m.unpaired × Bool // (cond q.2 (dst q.1.val) (src q.1.val), ix q.1.val) = v}

theorem checks_eval {v : V × Cell h} {n : ℕ} (e : Fin n ≃ CheckRow g m v)
    (x : ∀ j : Fin n × Option (Fin P.b), Fin ((checks P z n).width j) → Bool)
    (L R U : m.unpaired × Fin (P.b * z) → Bool)
    (hd : ∀ j (t : Fin (P.b * z)), x (j, none) t = cond (e j).val.2 (R ((e j).val.1, t)) (L ((e j).val.1, t)))
    (hs : ∀ j b (t : Fin z), x (j, some b) t = U ((e j).val.1, finProdFinEquiv (b, t))) :
    (checks P z n).weight x =
      Spectral.Packet.checkAt F (fun r => (src r.1, ix r.1)) v L U *
      Spectral.Packet.checkAt F (fun r => (dst r.1, ix r.1)) v R U := by
  have he : (∀ (j : Fin n) (b : Fin P.b) (t : Fin z),
      x (j, none) (finProdFinEquiv (b, t)) = x (j, some b) t) ↔
      (∀ q : m.unpaired × Fin (P.b * z), (src q.1, ix q.1) = v → L q = U q) ∧
      (∀ q : m.unpaired × Fin (P.b * z), (dst q.1, ix q.1) = v → R q = U q) := by
    simp only [hd, hs]
    constructor
    · intro H
      have hall (j : CheckRow g m v) (t : Fin (P.b * z)) :
          cond j.val.2 (R (j.val.1, t)) (L (j.val.1, t)) = U (j.val.1, t) := by
        obtain ⟨j, rfl⟩ := e.surjective j
        obtain ⟨⟨b, t⟩, rfl⟩ := finProdFinEquiv.surjective t
        exact H j b t
      exact ⟨fun q h => hall ⟨(q.1, false), h⟩ q.2, fun q h => hall ⟨(q.1, true), h⟩ q.2⟩
    · rintro ⟨hl, hr⟩ j b t
      obtain ⟨⟨q, s⟩, hq⟩ := e j
      cases s
      · exact hl _ hq
      · exact hr _ hq
  simp only [checks, Spectral.Packet.checkAt, he, ite_and, ite_mul, one_mul, zero_mul]
  split_ifs <;> rfl

variable {S : Scheme F} {r : S.format.obj} (p : S.Presentation r G) (v : Site V h)
  (o : V × Cell h) (hv : g.route m (g.layout m P i) o.1 o.2 = v)
  {n : ℕ} (e : Fin n ≃ CheckRow g m o)

def checkEdge (q : CheckRow g m o) (b : Fin P.b) : g.Supply m P i := .inr (q.val.1, b)

omit [Fintype E] in
theorem check_supply (q : CheckRow g m o) (b : Fin P.b) :
    let f := g.supplies m (checkEdge g m P i o q b)
    cond q.val.2 f.2 f.1 = .inr o := by
  rcases q with ⟨⟨q, _|_⟩, h⟩ <;> exact congrArg Sum.inr h

include hv in
theorem check_site (q : CheckRow g m o) (b : Fin P.b) :
    PortMap.supplySite g m P i (checkEdge g m P i o q b) q.val.2 = v := by
  rw [supply_at, check_supply]
  exact hv

include hv in
theorem check_demand (q : CheckRow g m o) :
    g.route m (g.layout m P i) (cond q.val.2 (dst q.val.1) (src q.val.1)) (ix q.val.1) = v :=
  (congrArg (fun t => g.route m (g.layout m P i) t.1 t.2) q.property).trans hv

def checkLinks : Fin n × Option (Fin P.b) → PortMap.Port g m P s i p v
  | (j, none) => PortMap.demand g m P s i p v (e j).val.1 (e j).val.2
      (check_demand g m P i v o hv (e j))
  | (j, some b) => PortMap.supply g m P s i p v (checkEdge g m P i o (e j) b) (e j).val.2
      (check_site g m P i v o hv (e j) b)

theorem check_width (q : Fin n × Option (Fin P.b)) :
    PortMap.width g m P s i p v (checkLinks g m P s i p v o hv e q) = (checks P z n).width q := by
  rcases q with ⟨j, _|b⟩
  · exact PortMap.width_demand g m P s i p v _ _ (check_demand g m P i v o hv (e j))
  · exact PortMap.width_supply g m P s i p v _ _ (check_site g m P i v o hv (e j) b)

theorem check_weight (hz : 0 < z) (w : Bit (cluster g m P s hz i) → Bool) :
    (checks P z n).weight (fun q t => w (PortMap.bit g m P s i p v hz
      (checkLinks g m P s i p v o hv e q) (t.cast (check_width g m P s i p v o hv e q).symm))) =
      factor (cluster g m P s hz i) (.inr (.inr o)) w := by
  rw [unpaired_factor]
  refine checks_eval g m P e _ _ _ _ ?_ ?_
  · intro j t
    have he := PortMap.address_demand_new g m P s i p v hz (e j).val.1 (e j).val.2
      (check_demand g m P i v o hv (e j)) t
    refine (congrArg w he.symm).trans ?_
    cases (e j).val.2 <;> rfl
  · intro j b t
    let f := checkEdge g m P i o (e j) b
    have he := PortMap.address_supply g m P s i p v hz f (e j).val.2
      (check_site g m P i v o hv (e j) b) t
    rw [check_supply] at he
    have eb : carry g m P i ((e j).val.1, finProdFinEquiv (b, t)) = (f, t) := by
      simp only [carry, Equiv.symm_apply_apply]
      rfl
    exact (congrArg w he.symm).trans
      (congrArg (read g m P s hz i w ∘ supply g m P s hz i (.inr o)) eb.symm)

def checkMap (hz : 0 < z) :
    AtomMap g m P s hz i p v (checks P z n) (.inr (.inr o)) where
  slot q _ := checkLinks g m P s i p v o hv e q
  size q _ := check_width g m P s i p v o hv e q
  value := check_weight g m P s i p v o hv e hz

end Unification.OmegaNetworks.Compression.Assembly.History.Subround
end

/-! # Certifying a posting from its local records and visible span names -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.History.Subround.Allocation
open Coloring Packing
open scoped Classical

variable {T F : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {h z a : ℕ}
  {P : Gadget F} {G : HostNet F L h (P.b * z)}
  {Δ D k : ℕ} {B' : ℝ} {g : Grouping G.N G.C Δ D k B' G.load}
  {m : Matching (g.ends G.src G.ix) (g.ends G.dst G.ix) G.ix} {i : g.Choice m P}
  {S : Scheme F} {r : S.format.obj} {p : S.Presentation r G.diagram}
  {q : G.Projection Δ D a} {U : Scheme F}
  (A : Allocation P G g m i p q U) {out : U.format.obj} (l : A.Lengths out) (hz : 0 < z)

abbrev unitSeat (e : g.Survivors m P i) (t : Bool) := A.slot (.inr (e, t))

abbrev endHost (e : g.Survivors m P i) (t : Bool) :=
  (q.place (whereAt g m P G.units i p (.inr (e, t)))).1

private theorem site_end (e : g.Survivors m P i) (t : Bool) :
    (A.span (.inr (e, t))).1 =
      (A.host (endHost (p := p) (q := q) e t), A.block (q.place (g.ends' m P i e).1).2, 0) := by
  cases t
  · rfl
  · have eq := (q.core _ _ (g.contact_mem m G.cs G.sub G.edge (g.layout m P i) e.val)).1
    change (q.place (g.ends' m P i e).1).2 = (q.place (g.ends' m P i e).2).2 at eq
    rw [eq]
    rfl

/-- Conditions on decoded local patterns. No names of remote hosts
are needed by a station's tensor table. -/
structure Agrees : Prop where
  sample : ∀ v t, U.table out (A.vertex v) t =
    Transcript.sample ((g.contract m P G.units hz i).table v) (t ∘ A.pin l hz v)
  vacant : ∀ v ∉ Set.range A.vertex, ∀ t, U.table out v t = 1
  outside : ∀ j, U.peer out (A.span (.inl j)) = none
  idle : ∀ t ∉ Set.range A.span, U.peer out t = none
  dir : ∀ e t, U.direction out (A.span (.inr (e, t))) = t
  link : ∀ e t, let v := A.span (.inr (e, t))
    (U.pattern out v.1).peer v.1.2.2 v.2 =
      some (A.index (endHost (p := p) (q := q) e t) (endHost (p := p) (q := q) e (!t)),
        0, A.unitSeat e (!t))
  nav : ∀ (e : g.Survivors m P i) t, let v := endHost (p := p) (q := q) e t
    let w := endHost (p := p) (q := q) e (!t)
    (out (A.host v)).1 (A.index v w) = A.host w

variable (H : A.Agrees l hz)

def seating : U.Seating out (g.contract m P G.units hz i) where
  vertex := A.vertex
  pin := A.pin l hz
  cover v := by
    obtain ⟨j, he⟩ : v.1 ∈ Set.range A.span := by
      by_contra h
      have := l.idle _ h
      have := v.2.isLt
      omega
    exact ⟨_, congrArg Prod.fst he⟩
  sample := H.sample
  vacant := H.vacant

theorem end_pin (j : Face g m P i p) (b : Fin (visibleWidth g m P i p z j)) :
    let y := faceBits g m P G.units hz i p ⟨j, b⟩
    (A.seating l hz H).ends y = ⟨A.span j, b.cast (l.used j).symm⟩ := by
  let v := whereAt g m P G.units i p j
  let r : Visible g m P G.units i p v := ⟨j, rfl⟩
  let o := visibleBits g m P G.units hz i p v ⟨r, b⟩
  have he := visible_pin g m P G.units hz i p v ⟨r, b⟩
  change (g.contract m P G.units hz i).portEquiv ⟨v, o⟩ = faceBits g m P G.units hz i p ⟨j, b⟩ at he
  dsimp only
  rw [← he, Scheme.Seating.ends_at]
  change U.port out (A.vertex v) (A.pin l hz v o) = _
  rw [show A.pin l hz v o = _ from A.pin_at l hz v r b]
  rfl

include H in
theorem peer_end (e : g.Survivors m P i) (t : Bool) :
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
  rw [A.peer_end l hz H, Option.some.injEq] at h
  subst b
  rw [A.peer_end l hz H, Bool.not_not, l.used, l.used, H.dir, H.dir]
  exact ⟨rfl, rfl, by cases t <;> decide⟩

theorem exposed_pin (j : p.BorderBit) :
    let G' := g.contract m P G.units hz i
    (A.seating l hz H).ends (boundaryEnd G' (p.exteriorBits j)) =
      ⟨A.span (.inl j.1), j.2.cast (l.used (.inl j.1)).symm⟩ :=
  A.end_pin l hz H (.inl j.1) j.2

theorem unit_pin (e : g.Survivors m P i) (b : Bool) (j : Fin z) :
    let e' := g.remaining m P G.units hz i (e, j)
    (A.seating l hz H).ends (cond b (.inr (.inr e')) (.inl (.inr e'))) =
      ⟨A.span (.inr (e, b)), j.cast (l.used (.inr (e, b))).symm⟩ :=
  A.end_pin l hz H (.inr (e, b)) j

private theorem exposed_none (j : slots x ⊕ slots y) :
    U.peer out ((A.seating l hz H).ends (boundaryEnd _ j)).1 = none := by
  obtain ⟨t, rfl⟩ := p.exteriorBits.surjective j
  rw [A.exposed_pin]
  exact H.outside t.1

def presentation : U.Presentation out (g.contract m P G.units hz i) where
  toSeating := A.seating l hz H
  proper := A.proper l hz H
  input t := A.exposed_none l hz H (.inl t)
  output t := A.exposed_none l hz H (.inr t)
  internal e := by
    obtain ⟨⟨a, j⟩, rfl⟩ := (g.remaining m P G.units hz i).surjective e
    have hs := A.unit_pin l hz H a false j
    have ht := A.unit_pin l hz H a true j
    dsimp only [cond] at hs ht
    rw [hs, ht]
    exact ⟨A.peer_end l hz H a false, rfl⟩

variable (hle : Δ ≤ D)

private theorem unit_span (e : g.Survivors m P i) (b : Bool) :
    U.spanAt (HostNet.contracted q g m hz hle i) A.host A.block A.unitSeat e b = A.span (.inr (e, b)) := by
  refine Prod.ext ?_ rfl
  cases b
  · exact (A.site_end e false).symm
  · exact (A.site_end e true).symm

def posting : U.Posting out (HostNet.contracted q g m hz hle i) where
  toPresentation := A.presentation l hz H
  host := A.host
  block := A.block
  stub := A.unitSeat
  index := A.index
  vertex_eq _ := rfl
  ordered e b j := by
    change g.Survivors m P i at e
    let s := (A.seating l hz H).ends (Scheme.endBit (HostNet.contracted q g m hz hle i) e b j)
    have he : s = ⟨A.span (.inr (e, b)), j.cast (l.used (.inr (e, b))).symm⟩ := A.unit_pin l hz H e b j
    change s.1 = _ ∧ s.2.val = j.val
    rw [he]
    exact ⟨(A.unit_span hz hle e b).symm, rfl⟩
  length e t := (congrArg (U.width out) (A.unit_span hz hle e t)).trans (l.used _)
  dir e t := (congrArg (U.direction out) (A.unit_span hz hle e t)).trans (H.dir e t)
  link e t := by
    change g.Survivors m P i at e
    rw [unit_span]
    cases t
    · exact H.link e false
    · exact H.link e true

end Unification.OmegaNetworks.Compression.Assembly.History.Subround.Allocation
end

/-! # Projected endpoints are covered by the common host lists -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.History.Subround.Allocation
open Coloring Packing
open scoped Classical

variable {T F : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {h z a : ℕ}
  {P : Gadget F} {G : HostNet F L h (P.b * z)} {Δ D k : ℕ} {B' : ℝ}
  {g : Grouping G.N G.C Δ D k B' G.load}
  {m : Matching (g.ends G.src G.ix) (g.ends G.dst G.ix) G.ix} {i : g.Choice m P}
  {S : Scheme F} {r : S.format.obj} {p : S.Presentation r G.diagram} {q : G.Projection Δ D a}

theorem end_contact (e : g.Survivors m P i) (t : Bool) :
    endHost (p := p) (q := q) e (!t) ∈ q.C (endHost (p := p) (q := q) e t) := by
  have h := (q.core _ _ (g.contact_mem m G.cs G.sub G.edge (g.layout m P i) e.val)).2
  cases t
  · exact h
  · exact q.cs _ _ h

theorem end_nav {U : Scheme F} (A : Allocation P G g m i p q U) (nav : B U.m → B U.d → B U.m)
    (cover : ∀ v w, w ∈ q.C v → nav (A.host v) (A.index v w) = A.host w)
    (e : g.Survivors m P i) (t : Bool) :
    let v := endHost (p := p) (q := q) e t
    let w := endHost (p := p) (q := q) e (!t)
    nav (A.host v) (A.index v w) = A.host w :=
  cover _ _ (end_contact e t)

end Unification.OmegaNetworks.Compression.Assembly.History.Subround.Allocation
end

/-! # Bounding the number of hidden spans by earlier incidences -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.History.Subround
open Finset Packing
open scoped Classical

private theorem loops {E V : Type} [Fintype E] (f : E → V × V) (v : V) :
    Fintype.card {e // f e = (v, v)} ≤ degree f v := by
  rw [Fintype.card_subtype, card_eq_sum_ones, sum_filter, degree_sum]
  apply sum_le_sum
  intro e _
  by_cases he : f e = (v, v) <;> simp [he, arityCost]

variable {T F : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {h z : ℕ}
  (P : Gadget F) (G : HostNet F L h (P.b * z))
  {Δ D k : ℕ} {B : ℝ} (g : Grouping G.N G.C Δ D k B G.load)
  (m : Matching (g.ends G.src G.ix) (g.ends G.dst G.ix) G.ix) (i : g.Choice m P)
  (v : Site G.V h)

private theorem degree_ends :
    degree (ends g m P i) v = 2 * degree (g.oldContact m (g.layout m P i)) v +
      degree (g.contact (b := P.b) (f := g.profile m i) m (g.layout m P i)) v := by
  let f := g.oldContact m (g.layout m P i)
  rw [degree_sum, degree_sum, degree_sum, Fintype.sum_sum_type, Fintype.sum_sum_type,
    ← add_assoc, ← sum_add_distrib, mul_sum]
  congr 1
  apply sum_congr rfl
  intro j _
  change arityCost v ((f j).1, (f j).1) + arityCost v ((f j).2, (f j).2) = 2 * arityCost v (f j)
  simp only [arityCost]
  omega

theorem hidden_bound (hB : 0 ≤ B) :
    Fintype.card (Hidden g m P i v) * (z : ℝ) ≤ 10 * (near G.C Δ v).card * ((2 : ℝ) ^ k * B) := by
  let col := g.layout m P i
  let n := degree (g.oldContact m col) v
  have hi : Fintype.card (Hidden g m P i v) ≤ 10 * P.b * n := calc
    _ ≤ degree (ends g m P i) v := by convert! loops (ends g m P i) v using 2
    _ = _ := degree_ends P G g m i v
    _ ≤ 2 * n + 8 * P.b * n := Nat.add_le_add_left
      (g.contact_degree m P.b (g.profile m i) (fun e => P.cost _ (i e).2.property) col v) _
    _ ≤ _ := by
      have ht := Nat.le_mul_of_pos_left n P.pos
      rw [mul_assoc 8, mul_assoc 10]
      omega
  let f (p : G.V × Cell h) := g.route m col p.1 p.2
  have hn : (n : ℝ) * (P.b * z : ℕ) ≤ (near G.C Δ v).card * ((2 : ℝ) ^ k * B) := by
    refine le_trans ?_ (g.route_load m G.cs G.sub G.edge G.load_nonneg hB col v)
    change degree (fun e => Prod.map f f (G.pair e)) v * ((P.b * z : ℕ) : ℝ) ≤ _
    rw [degree_map, Nat.cast_sum, sum_mul]
    apply sum_le_sum
    intro p _
    by_cases he : g.route m col p.1 p.2 = v
    · simp only [f, ite_eq_left he]
      exact (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (G.core_le_load _ _)
    · simp [f, he]
  calc
    _ ≤ ((10 * P.b * n : ℕ) : ℝ) * z :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) (Nat.cast_nonneg _)
    _ = 10 * ((n : ℝ) * (P.b * z : ℕ)) := by push_cast; ring
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hn (by norm_num)

end Unification.OmegaNetworks.Compression.Assembly.History.Subround
end

/-!
# Packing the active factors of a contracted station

Each argument names a whole visible or hidden span. Empty and
unused arguments need no pointer. The arbitrary enumerations of
atoms and hidden spans do not affect the decoded value.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.History
open Coloring Packing
open scoped Classical

theorem menu_read {F L : Type} [Field F] {s l d : ℕ} (a : L → Atom F)
    (names : L ↪ B l) (index : ∀ i, (a i).Span ↪ B s) (len : B d → ℕ)
    (i : L) (x : Positions ((menu a names index len).width (names i)) → Bool) :
    (menu a names index len).value (names i) x = (a i).weight
      (fun j t => x ⟨index i j, t.cast (menu_width a names index len i j).symm⟩) := by
  let u j k := if h : k < (menu a names index len).width (names i) j then x ⟨j, ⟨k, h⟩⟩ else false
  have h := menu_value a names index len i u
  have he : (fun j => u j.1 j.2.val) = x := by
    funext j
    simp [u, j.2.isLt]
  rw [he] at h
  refine h.trans (congrArg _ (funext fun j => funext fun t => ?_))
  have hu : t.val < (menu a names index len).width (names i) (index i j) := by
    rw [menu_width]
    exact t.isLt
  exact dite_eq_left hu

namespace Subround

variable {T F : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {h z : ℕ}
  (P : Gadget F) (G : HostNet F L h (P.b * z))
  {Δ D k : ℕ} {B' : ℝ} (g : Grouping G.N G.C Δ D k B' G.load)
  (m : Matching (g.ends G.src G.ix) (g.ends G.dst G.ix) G.ix) (i : g.Choice m P)
  {S : Scheme F} {r : S.format.obj} (p : S.Presentation r G.diagram) (hz : 0 < z)
  (v : Site G.V h)

abbrev Receipt := ↥(G.receipts g m (g.layout m P i) v)

structure Bundle (c : ℕ) where
  label : Receipt P G g m i v → Kind S P c
  arg (t : Receipt P G g m i v) :
    AtomMap g m P G.units hz i p v (kind S P z hz (label t)) t.val

variable {P G g m i p hz v}
local notation "J" => Receipt P G g m i v
local notation "H" => Hidden g m P i v
local notation "V" => Visible g m P G.units i p v
local notation "W" => PortMap.Port g m P G.units i p v
local notation "Q" => cluster g m P G.units hz i

theorem anchor_eq (t : G.Atom g m) : G.anchor g m (g.layout m P i) t = (Q).owner t := by
  rcases t with a | (b | c) <;> rfl

def includeAtom (hz : 0 < z) : J ↪ {u // (cluster g m P G.units hz i).owner u = v} where
  toFun t := ⟨t.val, (anchor_eq _).symm.trans (Finset.mem_filter.mp t.2).2.2⟩
  inj' _ _ h := Subtype.ext (Subtype.mk.inj h)

theorem idle_atoms
    (neutral : ∀ u, G.diagram.arity u = 0 → ∀ x, Transcript.sample (G.diagram.table u) x = 1)
    (t : {u // (Q).owner u = v}) (ht : t ∉ Set.range (includeAtom hz)) (w : Bit Q → Bool) :
    factor Q t.val w = 1 := by
  have hn : ¬ G.live g m t.val := by
    intro h
    have he : t.val ∈ G.receipts g m (g.layout m P i) v :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, (anchor_eq _).trans t.property⟩
    exact ht ⟨⟨_, he⟩, rfl⟩
  rcases t with ⟨u | (e | r), _⟩
  · rw [old_factor]
    exact neutral u (Nat.eq_zero_of_not_pos hn) _
  · exact (hn trivial).elim
  · exact unpaired_idle g m P G.units hz i w r (fun e h => hn ⟨e, .inl h⟩) (fun e h => hn ⟨e, .inr h⟩)

namespace Bundle
variable {c e l s d : ℕ} (b : Bundle P G g m i p hz v c)
  (names : Kind S P c ↪ B l) (index : ∀ a : Kind S P c, (kind S P z hz a).Span ↪ B s)
  (seat : Visible g m P G.units i p v ↪ B e) (size : Hidden g m P i v → B d)

def ptr (t : J) : B s → B e ⊕ H :=
  Function.extend (index (b.label t))
    (fun j => if h : 0 < (kind S P z hz (b.label t)).width j then
      ((b.arg t).slot j h).map seat id else .inl 0) (fun _ => .inl 0)

def packed : Packed J H e l s d where
  tag t := names (b.label t)
  width := size
  ptr t j := (b.ptr index seat t j, 0)

theorem ptr_at (t : J) (j : (kind S P z hz (b.label t)).Span) (h : 0 < (kind S P z hz (b.label t)).width j) :
    b.ptr index seat t (index (b.label t) j) = ((b.arg t).slot j h).map seat id := by
  rw [ptr, (index _).injective.extend_apply, dite_eq_left h]

variable (len : B d → ℕ) (w : B e → ℕ) (h₀ : len 0 = 0)
    (hi : ∀ q : Hidden g m P i v, len (size q) = segmentWidth g m P i z q.val)
    (ho : ∀ q : Visible g m P G.units i p v, w (seat q) = visibleWidth g m P i p z q.val)
local notation "pack" => b.packed names index seat size
local notation "M" => menu (kind S P z hz) names index len

include hi ho in
theorem capacity (q : W) :
    (pack).cap M w (q.map seat id, 0) = PortMap.width g m P G.units i p v q := by
  cases q with
  | inl q => exact ho q
  | inr q => exact hi q

include h₀ hi ho in
theorem fits : (pack).Fits M w := by
  intro t j a
  have ha := a.isLt
  change a.val < (M).width (names (b.label t)) j at ha
  have hj : j ∈ Set.range (index (b.label t)) := by
    by_contra h
    have h' := menu_empty (kind S P z hz) names index len (b.label t) j h
    omega
  obtain ⟨q, rfl⟩ := hj
  have hq := menu_width (kind S P z hz) names index len (b.label t) q
  have hp : 0 < (kind S P z hz (b.label t)).width q := by omega
  change len 0 + a.val < (pack).cap M w (b.ptr index seat t _, 0)
  rw [h₀, zero_add, ptr_at _ _ _ _ _ hp, capacity _ _ _ _ _ _ _ hi ho, (b.arg t).size]
  exact ha.trans_eq hq

end Bundle
end Subround
end Unification.OmegaNetworks.Compression.Assembly.History
end

/-! # Correctness of the packed local history -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.History.Subround.Bundle
open Coloring Packing
open scoped Classical

variable {T F : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {h z : ℕ}
  {P : Gadget F} {G : HostNet F L h (P.b * z)}
  {Δ D k : ℕ} {B' : ℝ} {g : Grouping G.N G.C Δ D k B' G.load}
  {m : Matching (g.ends G.src G.ix) (g.ends G.dst G.ix) G.ix} {i : g.Choice m P}
  {S : Scheme F} {r : S.format.obj} {p : S.Presentation r G.diagram} {hz : 0 < z}
  {v : Site G.V h}
  {c e l s d : ℕ} (b : Bundle P G g m i p hz v c)
  (names : Kind S P c ↪ B l) (index : ∀ a : Kind S P c, (kind S P z hz a).Span ↪ B s)
  (seat : Visible g m P G.units i p v ↪ B e) (size : Hidden g m P i v → B d)
  (len : B d → ℕ) (w : B e → ℕ) (h₀ : len 0 = 0)
  (hi : ∀ q : Hidden g m P i v, len (size q) = segmentWidth g m P i z q.val)
  (ho : ∀ q : Visible g m P G.units i p v, w (seat q) = visibleWidth g m P i p z q.val)
  (p' : (g.contract m P G.units hz i).Port v ≃ Positions w)
  (hp : ∀ j : Visible g m P G.units i p v, ∀ t : Fin (visibleWidth g m P i p z j.val),
    p' (visibleBits g m P G.units hz i p v ⟨j, t⟩) = ⟨seat j, t.cast (ho j).symm⟩)

local notation "pack" => b.packed names index seat size
local notation "M" => menu (kind S P z hz) names index len
local notation "Q" => cluster g m P G.units hz i

local notation "N" => g.contract m P G.units hz i

private def inner : (pack).Inner M ≃ (Q).hidden v :=
  (Equiv.sigmaCongrRight (fun j => finCongr (hi j))).trans (hiddenBits g m P G.units hz i v)

include hp in
private theorem resolve (q : PortMap.Port g m P G.units i p v)
    (t : Fin (PortMap.width g m P G.units i p v q))
    (r : (B e ⊕ Hidden g m P i v) × B d) (he : r = (q.map seat id, 0))
    (a : Fin ((pack).cap M w r)) (ha : a.val = t.val) :
    Sum.map (fun u => named N v (p'.symm u))
      (fun j => (⟨v, b.inner names index seat size len hi j⟩ : Σ u, (Q).hidden u)) ((pack).resolve M w r a) =
        PortMap.bit g m P G.units i p v hz q t := by
  subst r
  cases q with
  | inl q =>
    have e : p' (visibleBits g m P G.units hz i p v ⟨q, t⟩) = ⟨seat q, a⟩ :=
      (hp q t).trans (congrArg (fun s : Fin (w (seat q)) => (⟨seat q, s⟩ : Positions w)) (Fin.ext ha.symm))
    change Sum.inl (named _ _ (p'.symm ⟨seat q, a⟩)) = _
    rw [← e, Equiv.symm_apply_apply, visible_pin]
    rfl
  | inr q =>
    have eq : (finCongr (hi q)) a = t := Fin.ext ha
    change Sum.inr (⟨v, hiddenBits g m P G.units hz i v ⟨q, (finCongr (hi q)) a⟩⟩ : Σ u, (Q).hidden u) = _
    rw [eq]
    rfl

variable (neutral : ∀ u, G.diagram.arity u = 0 → ∀ x, Transcript.sample (G.diagram.table u) x = 1)

include hp h₀ hi ho neutral in
theorem decode {t : ℕ} (atoms : Receipt P G g m i v ↪ B t) (hidden : Hidden g m P i v ↪ B e)
    (x : Positions w → Bool) :
    (M).decode w ((pack).encode atoms hidden) x =
      Transcript.sample ((g.contract m P G.units hz i).table v) (x ∘ p') := by
  have ht := b.fits names index seat size len w h₀ hi ho
  rw [Packed.decode _ _ _ _ _ h₀ ht]
  let _ : Fintype ((before g m P G.units hz i).Between (Sum.elim (g.assign m P G.units i) (g.locate m (g.layout m P i)))) := (N).fe
  refine Traces.correct (C := Q) (out := p') ?_ x
  refine ⟨includeAtom hz, b.inner names index seat size len hi, ?_, fun t ht w => idle_atoms neutral t ht w⟩
  intro j y
  let Y := (pack).history M w ht
  let e := b.inner names index seat size len hi
  let k := y ∘ embed Q Y v p' e ∘ Y.read j
  change (M).value (names (b.label j)) k = _
  refine (menu_read (kind S P z hz) names index len (b.label j) k).trans ?_
  refine Eq.trans ?_ ((b.arg j).value y)
  refine congrArg _ (funext fun u => funext fun t => ?_)
  let q := (b.arg j).slot u (Nat.zero_lt_of_lt t.isLt)
  let a := index (b.label j) u
  let r := (pack).ptr j a
  have hr : r = (q.map seat id, 0) := by
    change (b.ptr index seat j a, 0) = _
    rw [show a = index (b.label j) u from rfl, b.ptr_at index seat j u (Nat.zero_lt_of_lt t.isLt)]
  let t' : Fin ((M).width (names (b.label j)) a) :=
    t.cast (menu_width _ names index len _ u).symm
  let n : Fin ((pack).cap M w r) := ⟨_, ht j a t'⟩
  have hn : n.val = t.val := by change len 0 + t.val = _; rw [h₀, zero_add]
  exact congrArg y (b.resolve names index seat size len w hi ho p' hp q
    (t.cast ((b.arg j).size u _).symm) r hr n hn)

end Unification.OmegaNetworks.Compression.Assembly.History.Subround.Bundle
end

/-!
# Compact local numbering for contraction histories

Rank each key within the finite set of keys actually present, using the
fixed order of their encodings. Only the resulting rank is stored. Neither
the enumeration of the objects nor the proof of the size bound affects it.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Navigation
open Coloring Packing HostNet History.Subround Finset
open scoped Classical

variable {A A' K : Type} [Fintype A] [Fintype A'] [Encodable K] {H : ℕ}

def index (s : Finset K) (x : K) : ℕ :=
  (s.filter fun y => Encodable.encode y < Encodable.encode x).card

private theorem index_lt (s : Finset K) (x : K) (hx : x ∈ s) : index s x < s.card := by
  apply card_lt_card
  exact Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _, fun he => by
    have := congrArg (x ∈ ·) he
    simp [hx] at this⟩

private theorem index_strict (s : Finset K) (x y : K) (hx : x ∈ s)
    (he : Encodable.encode x < Encodable.encode y) : index s x < index s y := by
  apply card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro i hi
    obtain ⟨hi, h⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi, h.trans he⟩
  · intro h
    have hh := congrArg (x ∈ ·) h
    simp [hx, he] at hh

def compact (key : A ↪ K) (bound : Fintype.card A ≤ 2 ^ H) : A ↪ B H where
  toFun x := ⟨index (univ.map key) (key x),
    (index_lt _ _ (mem_map_of_mem key (mem_univ x))).trans_le (by simpa using bound)⟩
  inj' x y he := by
    have h := congrArg Fin.val he
    rcases lt_trichotomy (Encodable.encode (key x)) (Encodable.encode (key y)) with hr | hr | hr
    · exact ((index_strict _ _ _ (mem_map_of_mem key (mem_univ x)) hr).ne h).elim
    · exact key.injective (Encodable.encode_injective hr)
    · exact ((index_strict _ _ _ (mem_map_of_mem key (mem_univ y)) hr).ne h.symm).elim

theorem compact_eq {f : A ↪ K} {g : A' ↪ K}
    {hf : Fintype.card A ≤ 2 ^ H} {hg : Fintype.card A' ≤ 2 ^ H}
    (hs : univ.map f = univ.map g) {x : A} {y : A'} (he : f x = g y) :
    compact f hf x = compact g hg y := by
  apply Fin.ext
  exact congrArg₂ index hs he

theorem compact_relabel (e : A ≃ A') {f : A ↪ K} {g : A' ↪ K}
    {hf : Fintype.card A ≤ 2 ^ H} {hg : Fintype.card A' ≤ 2 ^ H}
    (he : ∀ x, f x = g (e x)) (x : A) :
    compact f hf x = compact g hg (e x) := by
  refine compact_eq ?_ (he x)
  ext q
  simp only [mem_map, mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ => ⟨e i, (he i).symm.trans hi⟩,
    fun ⟨i, hi⟩ => ⟨e.symm i, by rw [he, e.apply_symm_apply, hi]⟩⟩

variable {T F : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {h z d w : ℕ}

structure Budget (P : Gadget F) (G : HostNet F L h (P.b * z)) (Δ k : ℕ) (B' : ℝ) (H : ℕ) : Prop where
  pos : 0 < z
  nonneg : 0 ≤ B'
  core : 0 < Δ
  deg : ∀ v, (G.C v).card ≤ Δ
  bound : (10 : ℝ) * (4 * Δ) ^ 300 * 2 ^ k * B' ≤ 2 ^ H * z

variable {P : Gadget F} {G : HostNet F L h (P.b * z)} {Δ D k : ℕ} {B' : ℝ}

omit [Fintype T] in
private theorem Budget.fit (b : Budget P G Δ k B' H) (v : Site G.V h) (n : ℕ) {c : ℝ}
    (hc : c ≤ 10) (hn : n * (z : ℝ) ≤ c * (near G.C Δ v).card * ((2 : ℝ) ^ k * B')) : n ≤ 2 ^ H := by
  have ha : ((near G.C Δ v).card : ℝ) ≤ (4 * Δ) ^ 300 := by
    exact_mod_cast near_card G.C Δ b.core b.deg v
  have hs : n * (z : ℝ) ≤ 2 ^ H * z := calc
    _ ≤ _ := hn
    _ ≤ 10 * (4 * Δ) ^ 300 * ((2 : ℝ) ^ k * B') := mul_le_mul_of_nonneg_right
      (mul_le_mul hc ha (Nat.cast_nonneg _) (by norm_num)) (mul_nonneg (by positivity) b.nonneg)
    _ ≤ _ := by simpa only [mul_assoc] using b.bound
  exact_mod_cast le_of_mul_le_mul_right hs (Nat.cast_pos.mpr b.pos)

variable (q : Navigation G d w) (g : Grouping G.N G.C Δ D k B' G.load)
  (m : Matching (g.ends G.src G.ix) (g.ends G.dst G.ix) G.ix) (i : g.Choice m P)

def atoms (b : Budget P G Δ k B' H) (contacts : ∀ t, P.b * z ≤ G.tetherLoad (G.far t))
    (v : Site G.V h) : ↥(G.receipts g m (g.layout m P i) v) ↪ B H :=
  compact (q.atomNames g m (g.layout m P i) v) (by
    rw [Fintype.card_coe]
    refine b.fit v _ (by norm_num : (8 : ℝ) ≤ 10) (le_trans ?_
      (G.receipts_bound g m contacts q.one b.nonneg (g.layout m P i) v))
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ P.pos))
      (Nat.cast_nonneg _))

def hidden (b : Budget P G Δ k B' H) (v : Site G.V h) : Hidden g m P i v ↪ B H :=
  compact (q.hiddenNames g m P i v) (b.fit v _ le_rfl (hidden_bound P G g m i v b.nonneg))

variable {S : Scheme F} {r : S.format.obj}

def visible (q : Navigation G d S.e) (p : S.Presentation r G.diagram)
    (b : Budget P G Δ k B' H) (floor : ∀ t, z ≤ p.borderWidth t)
    (v : Site G.V h) : Visible g m P G.units i p v ↪ B H :=
  compact (visibleNames P G g m i p v q)
    (b.fit v _ (by norm_num : (9 : ℝ) ≤ 10) (visible_bound P G g m i p v b.pos b.nonneg floor))

end Unification.OmegaNetworks.Compression.Assembly.Navigation
end

/-! # Span links at a live station of the previous presentation -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Scheme.Posting
open Coloring Packing History History.Subround
open scoped Classical

variable {F T : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T}
  {h z : ℕ} {P : Gadget F} {S : Scheme F} {r : S.format.obj}
  {G : HostNet F L h (P.b * z)} (p : S.Posting r G)
  (a : ℕ) (ha : a ≤ h) {Δ D k : ℕ} {B' : ℝ}
  (g : Grouping (inGroup a G.N) (inGroup a G.C) Δ D k B' (G.regroup a ha).load)
  (m : Matching (g.ends (G.regroup a ha).src (G.regroup a ha).ix)
    (g.ends (G.regroup a ha).dst (G.regroup a ha).ix) (G.regroup a ha).ix)
  (i : g.Choice m P) (v : Site (G.V × Cell a) (h - a)) (w : G.diagram.V)
  (hw : g.assign m P (G.regroup a ha).units i w = v)

local notation "H" => G.regroup a ha
local notation "V" => PortMap.Port g m P (HostNet.units H) i p.toPresentation v
local notation "W" => PortMap.width g m P (HostNet.units H) i p.toPresentation v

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

omit [Fintype T] in
theorem station_place {j : B S.e} {e : G.E} {t : Bool} (he : p.span e t = (p.vertex w, j)) :
    (H).units.place w = (side H e t, (H).ix e) := by
  rw [p.vertex_eq] at he
  have h₁ := p.host.injective (congrArg (fun i : S.Span => i.1.1) he)
  have h₂ := p.block.injective (congrArg (fun i : S.Span => i.1.2.1) he)
  have h : G.units.place w = (side G e t, G.ix e) := Prod.ext h₁.symm h₂.symm
  change splitAddr G.V a ha (G.units.place w) = _
  rw [h]
  cases t <;> rfl

include hw in
private theorem station_location {j : B S.e} {e : G.E} {t : Bool} (he : p.span e t = (p.vertex w, j)) :
    g.route m (g.layout m P i) (side H e t) ((H).ix e) = v := by
  unfold Grouping.assign at hw
  rw [p.station_place a ha w he] at hw
  exact hw

variable (j : B S.e) (hj : 0 < S.width r (p.vertex w, j))

inductive Origin : V → Prop
  | outside (q : p.toPresentation.BorderSpan) (hq : q.val = (w, j)) (he) :
    Origin (PortMap.exterior g m P (H).units i p.toPresentation v q he)
  | inside (e : G.E) (t : Bool) (he : p.span e t = (p.vertex w, j)) (hs) :
    Origin (PortMap.demand g m P (H).units i p.toPresentation v e t hs)

include hw hj in
private theorem exists_origin : ∃ q, p.Origin a ha g m i v w j q := by
  by_cases h : S.peer r (p.vertex w, j) = none
  · exact ⟨_, .outside ⟨(w, j), hj, h⟩ rfl hw⟩
  · obtain ⟨e, t, he⟩ := p.span_end _ hj h
    exact ⟨_, .inside e t he (p.station_location a ha g m i v w hw he)⟩

def stationPort : V := (p.exists_origin a ha g m i v w hw j hj).choose

theorem station_origin : p.Origin a ha g m i v w j (p.stationPort a ha g m i v w hw j hj) :=
  (p.exists_origin a ha g m i v w hw j hj).choose_spec

theorem origin_width {s : V} (hs : p.Origin a ha g m i v w j s) :
    W s = S.width r (p.vertex w, j) := by
  cases hs with
  | outside q hq he =>
    erw [PortMap.width_exterior g m P (H).units i p.toPresentation v q he, Presentation.borderWidth, hq]
    rfl
  | inside e t he hs =>
    erw [PortMap.width_demand g m P (H).units i p.toPresentation v e t hs, ← he]
    exact (p.length e t).symm

variable (hz : 0 < z)

theorem origin_address {s : V} (hs : p.Origin a ha g m i v w j s)
    (b : Fin (S.width r (p.vertex w, j))) :
    address (cluster g m P (H).units hz i) (old g m P (H).units hz i
      (p.toSeating.ends.symm ⟨(p.vertex w, j), b⟩)) =
      PortMap.bit g m P (H).units i p.toPresentation v hz s
        (b.cast (p.origin_width a ha g m i v w j hs).symm) := by
  cases hs with
  | outside q hq he =>
    rcases q with ⟨⟨u, l⟩, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq
    let q : p.toPresentation.BorderSpan := ⟨(u, l), h⟩
    have eq := p.toPresentation.border_pin (⟨q, b⟩ : p.toPresentation.BorderBit)
    have hh : p.toSeating.ends.symm ⟨(p.vertex u, l), b⟩ =
        boundaryEnd _ (p.toPresentation.exteriorBits ⟨q, b⟩) := p.toSeating.ends.symm_apply_eq.mpr eq.symm
    rw [hh]
    exact PortMap.address_exterior g m P (H).units i p.toPresentation v hz q he b
  | inside e t he hm =>
    let c := b.cast ((congrArg (S.width r) he.symm).trans (p.length e t))
    have hh : p.toSeating.ends (endBit G e t c) = ⟨(p.vertex w, j), b⟩ := by
      have he' := (p.ordered e t c).1.trans he
      exact Sigma.ext he' ((Fin.heq_ext_iff (congrArg (S.width r) he')).mpr (p.ordered e t c).2)
    rw [p.toSeating.ends.symm_apply_eq.mpr hh.symm]
    exact PortMap.address_demand_old g m P (H).units i p.toPresentation v hz e t hm c

abbrev oldLabel := ((r (p.vertex w).1).2 (p.vertex w).2.1, (p.vertex w).2.2)

def oldMap : AtomMap g m P (H).units hz i p.toPresentation v (History.original S (p.oldLabel w)) (.inl w) where
  slot j h := p.stationPort a ha g m i v w hw j h
  size j h := p.origin_width a ha g m i v w j (p.station_origin a ha g m i v w hw j h)
  value b := by
    erw [old_factor g m P (H).units hz i b w]
    change S.table r (p.vertex w) (fun u => b (PortMap.bit g m P (H).units i p.toPresentation v hz
      (p.stationPort a ha g m i v w hw u.1 u.2.pos) (u.2.cast
        (p.origin_width a ha g m i v w u.1 (p.station_origin a ha g m i v w hw u.1 u.2.pos)).symm))) = _
    rw [p.sample]
    apply congrArg
    funext k
    let u := p.pin w k
    have ht := p.origin_address a ha g m i v w u.1 hz (p.station_origin a ha g m i v w hw u.1 u.2.pos) u.2
    have he : p.toSeating.ends.symm ⟨(p.vertex w, u.1), u.2⟩ = named G.diagram w k :=
      p.toSeating.ends.symm_apply_eq.mpr (p.toSeating.ends_at w k).symm
    rw [he] at ht
    exact congrArg b ht.symm

end Unification.OmegaNetworks.Compression.Assembly.Scheme.Posting
end

/-! # A two-hop bound on the sources of all receipts at a site -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Navigation
open Coloring Packing Finset
open scoped Classical

variable {T F : Type} {x y : Wire} {L : Fringe x y T} {h u d w : ℕ}
  {G : HostNet F L h u} (p : Navigation G d w)

def neighborhood (root : G.V) :=
  univ.image fun i : Option (B d) × Option (B d) => p.recover (p.recover root i.1) i.2

theorem neighborhood_card (v : G.V) : (p.neighborhood v).card ≤ (2 ^ d + 1) ^ 2 := by
  unfold neighborhood
  exact card_image_le.trans_eq (by simp [pow_two])

variable [Fintype T] {Δ D k : ℕ} {B' : ℝ} (g : Grouping G.N G.C Δ D k B' G.load)
  (m : Matching (g.ends G.src G.ix) (g.ends G.dst G.ix) G.ix) (col : Bool)

private theorem reachable (v : G.V) (b : Cell h) (j : Option (B d)) :
    p.recover v j ∈ p.neighborhood (g.route m col v b).1 := by
  let z := (g.route m col v b).1
  refine mem_image.mpr ⟨(p.reverse z v, j), mem_univ _, ?_⟩
  exact congrArg (fun u => p.recover u j) (p.recover_reverse g m col v b)

theorem window_move (v : G.V) (b : Cell h) :
    v ∈ p.neighborhood (g.route m col v b).1 :=
  p.reachable g m col v b none

theorem window_end (i : G.E) (b : Bool) :
    G.src i ∈ p.neighborhood (g.route m col (Scheme.side G i b) (G.ix i)).1 := by
  cases b
  · exact p.window_move g m col _ _
  · rw [← p.back i]
    exact p.reachable g m col (G.dst i) (G.ix i) (some _)

theorem window_party (i : m.items) (j : Fin 6) :
    G.src i.val ∈ p.neighborhood (g.party m col i j).1 := by
  let e := G.via g m col j i
  let b := (HostNet.roleCode col j).2
  have hs : G.src e = G.src i.val := by
    have he : G.src (m.mate i) = G.src i.val := congrArg Sigma.fst (m.spec i).2.1
    unfold e HostNet.via Matching.pairEdge
    change G.src (if (HostNet.roleCode col j).1 = 0 then m.mate i else i.val) = _
    split_ifs <;> first | exact he | rfl
  have he : g.rep m col i j = (Scheme.side G e b, G.ix e) := by
    rw [G.role]
    dsimp only [b, e]
    cases (HostNet.roleCode col j).2 <;> rfl
  rw [Grouping.party, he, ←hs]
  exact p.window_end g m col e b

variable [Field F] (P : Gadget F) (i : g.Choice m P)

def issuer : g.Supply m P i → G.V
  | .inl e => G.src e.1.val
  | .inr e => G.src e.1.val

theorem window_supply (e : g.Supply m P i) (b : Bool) :
    issuer g m P i e ∈ p.neighborhood
      (cond b (g.contact m col e).2 (g.contact m col e).1).1 := by
  rcases e with ⟨e, j, t⟩|⟨e, t⟩
  · cases b <;> exact p.window_party g m col e _
  · cases b
    · exact p.window_end g m col e.val false
    · exact p.window_end g m col e.val true

end Unification.OmegaNetworks.Compression.Assembly.Navigation
end
