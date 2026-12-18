-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local tensor and price definitions.
import Unification.OmegaNetworks.PriceSquares

import Unification.OmegaNetworks.PriceMatching

open Unification.OmegaNetworks.Compression.Rounds

/-!
# Printing one station from its intrinsic star

Each internal bundle has a short name shared by its two ends. Split
it into equal units, preserving the order of the bits. Two additional
spans contain all exterior bits, one per side of the station.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Print
open Coloring Classical Assembly

abbrev Band (A : Type) (c : ℕ) := Bool × Option (A × Fin c)

structure Star (F A : Type) (d : ℕ) where
  ext : Bool → ℕ
  link : Bool → A → Option (B d × ℕ)
  value : List Bool → List Bool → (Bool → A → List Bool) → F

variable {F A : Type} {d c e : ℕ}

namespace Star
variable (S : Star F A d) (ix : Band A c ↪ B e) (u : ℕ)

abbrev Port (d e : ℕ) := ℕ × Bool × Option (B d × B 0 × B e)

def spec (s : Band A c) : Port d e :=
  match s with
  | (b, none) => (S.ext b, b, none)
  | (b, some (i, j)) => match S.link b i with
    | some (q, n) => if j.val < n / u then (u, b, some (q, 0, ix (!b, some (i, j)))) else (0, b, none)
    | none => (0, b, none)

def desc : B e → Port d e := Function.extend ix (S.spec ix u) (fun _ => (0, false, none))

theorem desc_band (s : Band A c) : S.desc ix u (ix s) = S.spec ix u s :=
  ix.injective.extend_apply _ _ _

theorem desc_ext (b : Bool) : S.desc ix u (ix (b, none)) = (S.ext b, b, none) := S.desc_band ix u _

theorem desc_link {b : Bool} {i : A} {q : B d} {n : ℕ}
    (h : S.link b i = some (q, n)) (j : Fin c) (hj : j.val < n / u) :
    S.desc ix u (ix (b, some (i, j))) = (u, b, some (q, 0, ix (!b, some (i, j)))) := by
  rw [desc_band]; simp only [spec, h, ite_eq_left hj]

def body (f : B e → ℕ → Bool) (b : Bool) (l : A) : List Bool :=
  match S.link b l with
  | none => []
  | some (_, n) => List.ofFn fun i : Fin n =>
    if h : i.val / u < c then f (ix (b, some (l, ⟨i.val / u, h⟩))) (i.val % u) else false

def output (f : B e → ℕ → Bool) : F :=
  let ext b := List.ofFn fun i : Fin (S.ext b) => f (ix (b, none)) i
  S.value (ext false) (ext true) (S.body ix u f)

def pattern : Assembly.Pattern F d 0 e where
  width _ s := (S.desc ix u s).1
  direction _ s := (S.desc ix u s).2.1
  peer _ s := (S.desc ix u s).2.2
  value _ t := S.output ix u (fun j k => if h : k < (S.desc ix u j).1 then t j ⟨k, h⟩ else false)

def vacant [One F] : Assembly.Pattern F d 0 e :=
  {width := fun _ _ => 0, direction := fun _ _ => false, peer := fun _ _ => none, value := fun _ _ => 1}

theorem active {i : B e} (h : 0 < (S.desc ix u i).1 ∨ (S.desc ix u i).2.2 ≠ none) :
    (∃ b, i = ix (b, none)) ∨
      ∃ b l j q n, i = ix (b, some (l, j)) ∧ S.link b l = some (q, n) ∧ j.val < n / u := by
  by_cases hi : ∃ s, ix s = i
  swap
  · simp [desc, Function.extend, hi] at h
  obtain ⟨⟨b, _ | ⟨l, j⟩⟩, rfl⟩ := hi
  · exact .inl ⟨b, rfl⟩
  · right
    rw [desc_band] at h
    cases hn : S.link b l with
    | none => simp [spec, hn] at h
    | some p =>
      refine ⟨b, l, j, p.1, p.2, rfl, hn, ?_⟩
      by_contra hg
      simp [spec, hn, hg] at h

end Star
end Unification.OmegaNetworks.Compression.Sphere.Print
end

/-! Construct a seating by assigning addresses to global wire ends. -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Print
open Assembly Classical

variable {F : Type} [Field F] {a b : Wire}
  (S : Scheme F) (r : S.format.obj) (G : Diagram F a b)

structure Seating where
  vertex : G.V ↪ S.Vtx
  ends : G.End ≃ S.Pin r
  station : ∀ p, (ends p).1.1 = vertex (G.station p)
  value : ∀ (t : S.Pin r → Bool) (v : G.V),
    S.table r (vertex v) (t ∘ S.port r (vertex v)) =
      G.weight v (t ∘ ends ∘ .inl) (t ∘ ends ∘ .inr)
  empty : ∀ v ∉ Set.range vertex, ∀ t, S.table r v t = 1

namespace Seating
variable {S r G} (H : Seating S r G) (v : G.V)

omit [Field F] in
private theorem port_injective (u : S.Vtx) : Function.Injective (S.port r u) := by
  rintro ⟨s, i⟩ ⟨t, j⟩ h
  have hs : s = t := congrArg (fun p => p.1.2) h
  subst t
  have : i = j := Fin.ext (congrArg (fun p => p.2.val) h)
  rw [this]

private def localSlots : S.LocalPin r (H.vertex v) ≃ {i : S.Pin r // i.1.1 = H.vertex v} :=
  Equiv.ofBijective (fun i => ⟨S.port r (H.vertex v) i, rfl⟩)
    ⟨fun _ _ h => port_injective _ (congrArg Subtype.val h), by
      rintro ⟨⟨⟨u, j⟩, l⟩, he⟩
      change u = H.vertex v at he
      subst u
      exact ⟨⟨j, l⟩, rfl⟩⟩

def pin : G.Port v ≃ S.LocalPin r (H.vertex v) :=
  (G.incident v).trans <| (H.ends.subtypeEquiv (fun _ => by
    rw [H.station, H.vertex.injective.eq_iff])).trans (H.localSlots v).symm

theorem pin_eq (i : G.Port v) :
    S.port r (H.vertex v) (H.pin v i) = H.ends (G.portEquiv ⟨v, i⟩) :=
  congrArg Subtype.val ((H.localSlots v).apply_symm_apply _)

def seat : S.Seating r G where
  vertex := H.vertex
  pin := H.pin
  cover j := by
    obtain ⟨t, rfl⟩ := H.ends.surjective j
    exact ⟨_, (H.station t).symm⟩
  vacant := H.empty
  sample v t := by
    let f := Function.extend (S.port r (H.vertex v)) t (fun _ => false)
    have hf : f ∘ S.port r (H.vertex v) = t :=
      funext fun i => (port_injective (S := S) (r := r) (H.vertex v)).extend_apply t (fun _ => false) i
    have h := H.value f v
    rw [hf] at h
    rw [h]
    change Transcript.sample (G.table v) (fun i => f (H.ends (G.portEquiv ⟨v, i⟩))) = _
    congr 1
    funext i
    rw [← H.pin_eq]
    exact congrFun hf _

theorem ends_eq : H.seat.ends = H.ends := by
  apply Equiv.ext
  intro t
  obtain ⟨⟨v, i⟩, rfl⟩ := G.portEquiv.surjective t
  exact (H.seat.ends_at v i).trans (H.pin_eq v i)

end Seating
end Unification.OmegaNetworks.Compression.Sphere.Print
end

/-!
# Replacing directed wires by chains of equality tests

An old table and arbitrarily many equality tests may occupy a
station simultaneously. Testing consecutive bits on every chain
gives exactly one extension of each original assignment.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Restore
open Finset
open scoped Classical

variable {F : Type} {x y : Wire} (G : Diagram F x y) (V : Type)

structure Chain where
  owner : G.V → V
  turns : G.E → ℕ
  node : G.E → ℕ → V
  start : ∀ e, node e 0 = owner (G.source e)
  finish : ∀ e, node e (turns e + 1) = owner (G.target e)

namespace Chain
variable {G V} (C : Chain G V)

abbrev Edge := Σ e, Fin (C.turns e + 1)
abbrev Turn := Σ e, Fin (C.turns e)

def before (t : C.Turn) : C.Edge := ⟨t.1, t.2.castSucc⟩
def after (t : C.Turn) : C.Edge := ⟨t.1, t.2.succ⟩
def joint (t : C.Turn) := C.node t.1 (t.2.val + 1)
def first (e : G.E) : C.Edge := ⟨e, 0⟩
def last (e : G.E) : C.Edge := ⟨e, Fin.last _⟩

def src : slots x ⊕ C.Edge → V
  | .inl i => C.owner (G.src.symm (.inl i)).1
  | .inr e => C.node e.1 e.2.val

def dst : slots y ⊕ C.Edge → V
  | .inl i => C.owner (G.dst.symm (.inl i)).1
  | .inr e => C.node e.1 (e.2.val + 1)

def left (p : slots x ⊕ G.E) := p.map id C.first
def right (p : slots y ⊕ G.E) := p.map id C.last

theorem src_left (p : slots x ⊕ G.E) : C.src (C.left p) = C.owner (G.src.symm p).1 := by
  cases p <;> first | rfl | exact C.start _

theorem dst_right (p : slots y ⊕ G.E) : C.dst (C.right p) = C.owner (G.dst.symm p).1 := by
  cases p <;> first | rfl | exact C.finish _

variable [Field F]

def factor (v : V) (a : slots x ⊕ C.Edge → Bool) (b : slots y ⊕ C.Edge → Bool) :=
  (∏ w : {w // C.owner w = v}, G.weight w (a ∘ C.left) (b ∘ C.right)) *
  (∏ t : {t // C.joint t = v}, if b (.inr (C.before t)) = a (.inr (C.after t)) then (1 : F) else 0)

theorem local_factor : Diagram.Local C.src C.dst C.factor := by
  intro v a b a' b' ha hb
  unfold factor
  refine congrArg₂ (· * ·) (prod_congr rfl fun w _ => ?_) (prod_congr rfl fun t _ => ?_)
  · exact G.local_weight _ _ _ _ _
      (fun p hp => ha _ ((C.src_left p).trans ((congrArg C.owner hp).trans w.property)))
      (fun p hp => hb _ ((C.dst_right p).trans ((congrArg C.owner hp).trans w.property)))
  · rw [hb (.inr (C.before t)) t.property, ha (.inr (C.after t)) t.property]

variable [Fintype V]
abbrev graph := Diagram.ofLocal C.src C.dst C.factor

def original : G.End → C.graph.End := Sum.map C.left C.right

theorem station_original (i : G.End) : C.graph.station (C.original i) = C.owner (G.station i) := by
  cases i <;> first | exact C.src_left _ | exact C.dst_right _

private def consistent (z : C.Edge → Bool) := ∀ t, z (C.before t) = z (C.after t)

omit [Fintype V] [Field F] in
private theorem constant (z : C.Edge → Bool) (hz : C.consistent z) (e : C.Edge) :
    z e = z (C.first e.1) := by
  obtain ⟨e, k⟩ := e
  induction k using Fin.induction with
  | zero => rfl
  | succ i hi => exact (hz ⟨e, i⟩).symm.trans hi

private def repeatBits : (G.E → Bool) ≃ {z : C.Edge → Bool // C.consistent z} where
  toFun z := ⟨fun e => z e.1, fun _ => rfl⟩
  invFun z := z.val ∘ C.first
  left_inv _ := rfl
  right_inv z := Subtype.ext (funext fun e => (C.constant z.val z.property e).symm)

private theorem product (a : Val x) (b : Val y) (z : C.Edge → Bool) :
    (∏ v, C.graph.vertex a b z v) =
      if C.consistent z then ∏ v, G.vertex a b (z ∘ C.first) v else 0 := by
  have he (v : V) : C.graph.vertex a b z v =
      C.factor v (Sum.elim (bits x a) z) (Sum.elim (bits y b) z) :=
    Diagram.vertex_ofLocal _ _ _ C.local_factor a b z v
  simp only [he, factor, prod_mul_distrib]
  change (_ * ∏ v, ∏ t : {t // C.joint t = v}, if z (C.before t) = z (C.after t) then (1 : F) else 0) = _
  rw [Fintype.prod_fiberwise C.owner (fun v => G.weight v _ _),
    Fintype.prod_fiberwise C.joint (fun t => if z (C.before t) = z (C.after t) then (1 : F) else 0)]
  by_cases h : C.consistent z
  · rw [ite_eq_left h]
    have hl : Sum.elim (bits x a) z ∘ C.left = Sum.elim (bits x a) (z ∘ C.first) := by
      funext p; cases p <;> rfl
    have hr : Sum.elim (bits y b) z ∘ C.right = Sum.elim (bits y b) (z ∘ C.first) := by
      funext p; cases p with
      | inl _ => rfl
      | inr e => exact C.constant z h (C.last e)
    simp only [show ∀ t, z (C.before t) = z (C.after t) from h, ite_true, prod_const_one, mul_one, hl, hr]
    rfl
  · rw [ite_eq_right h]
    obtain ⟨t, ht⟩ := not_forall.mp h
    rw [prod_eq_zero (mem_univ t) (ite_eq_right ht), mul_zero]

theorem eval : C.graph.eval = G.eval := by
  let : DecidableEq C.Edge := Classical.typeDecidableEq _
  funext a b
  unfold Diagram.eval
  simp only [C.product]
  rw [← sum_filter]
  refine (sum_subtype (p := C.consistent) (F := inferInstance) _ mem_filter_univ (fun z => ∏ v, G.vertex a b (z ∘ C.first) v)).trans ?_
  exact (Fintype.sum_equiv C.repeatBits _ _ (fun _ => rfl)).symm

end Chain
end Unification.OmegaNetworks.Compression.Assembly.Restore
end

/-! # Original and relay ports on a network of chains -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Restore
open Finset
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {G : Diagram F x y} {V : Type} [Fintype V]

def tip (G : Diagram F x y) (e : G.E) (b : Bool) : G.End :=
  cond b (.inr (.inr e)) (.inl (.inr e))

def endpoint (G : Diagram F x y) (e : G.E) (b : Bool) := cond b (G.target e) (G.source e)

omit [Field F] in
theorem station_tip (e : G.E) (b : Bool) : G.station (tip G e b) = endpoint G e b := by cases b <;> rfl

omit [Field F] in
theorem side_tip (e : G.E) (b : Bool) : (tip G e b).isRight = b := by cases b <;> rfl

omit [Field F] in
theorem tip_inj {e e' : G.E} {b b' : Bool} (h : tip G e b = tip G e' b') : e = e' ∧ b = b' := by
  cases b <;> cases b' <;> cases h <;> exact ⟨rfl, rfl⟩

namespace Chain
variable (C : Chain G V)
local notation "H" => C.graph

def relay (t : C.Turn) (b : Bool) : (H).End :=
  cond b (.inr (.inr (C.before t))) (.inl (.inr (C.after t)))

theorem station_relay (t : C.Turn) (b : Bool) : (H).station (C.relay t b) = C.joint t := by
  cases b <;> rfl

theorem side_relay (t : C.Turn) (b : Bool) : (C.relay t b).isRight = b := by cases b <;> rfl

theorem side_original (e : G.End) : (C.original e).isRight = e.isRight := by cases e <;> rfl

abbrev Place := G.End ⊕ C.Turn × Bool

def use : C.Place → (H).End := Sum.elim C.original (Function.uncurry C.relay)

def parse : (H).End → C.Place
  | .inl (.inl i) => .inl (.inl (.inl i))
  | .inr (.inl i) => .inl (.inr (.inl i))
  | .inl (.inr ⟨e, k⟩) => Fin.cases (.inl (tip G e false)) (fun j => .inr (⟨e, j⟩, false)) k
  | .inr (.inr ⟨e, k⟩) => Fin.lastCases (.inl (tip G e true)) (fun j => .inr (⟨e, j⟩, true)) k

theorem parse_original (e : G.End) : C.parse (C.original e) = .inl e := by
  rcases e with (i|e)|(j|e) <;> first | rfl | simp [original, right, last, parse, tip]

theorem parse_relay (t : C.Turn) (b : Bool) : C.parse (C.relay t b) = .inr (t, b) := by
  cases b
  · exact Fin.cases_succ _
  · simp [relay, before, parse]

def positions : C.Place ≃ (H).End where
  toFun := C.use
  invFun := C.parse
  left_inv
    | .inl e => C.parse_original e
    | .inr (t, b) => C.parse_relay t b
  right_inv := by
    rintro ((i|⟨e, k⟩)|(j|⟨e, k⟩))
    · rfl
    · induction k using Fin.cases with
      | zero => rfl
      | succ k =>
        change C.use (C.parse (C.relay ⟨e, k⟩ false)) = _
        rw [parse_relay]; rfl
    · rfl
    · induction k using Fin.lastCases with
      | last =>
        change C.use (C.parse (C.original (tip G e true))) = _
        rw [parse_original]; rfl
      | cast k =>
        change C.use (C.parse (C.relay ⟨e, k⟩ true)) = _
        rw [parse_relay]; rfl

theorem cases_end (e : (H).End) :
    (∃ q, e = C.original q) ∨ (∃ t b, e = C.relay t b) := by
  obtain ⟨q | ⟨t, b⟩, rfl⟩ := C.positions.surjective e
  · exact .inl ⟨q, rfl⟩
  · exact .inr ⟨t, b, rfl⟩

def value (G : Diagram F x y) (v : G.V) (z : G.End → Bool) :=
  Transcript.sample (G.table v) (fun i => z (G.portEquiv ⟨v, i⟩))

theorem test (v : V) (z : (H).End → Bool) :
    value H v z = (∏ w : {w // C.owner w = v}, value G w (z ∘ C.original)) *
      if ∀ t, C.joint t = v → z (C.relay t true) = z (C.relay t false) then 1 else 0 := by
  change (H).weight v (z ∘ Sum.inl) (z ∘ Sum.inr) = _
  rw [Diagram.weight_ofLocal _ _ _ C.local_factor]
  apply congrArg₂ (· * ·)
  · rfl
  · change (∏ t : {t // C.joint t = v}, if z (C.relay t true) = z (C.relay t false) then (1 : F) else 0) = _
    split
    · rename_i h
      exact prod_eq_one (fun t _ => ite_eq_left (h _ t.property))
    · rename_i h
      push Not at h
      obtain ⟨t, hv, ht⟩ := h
      exact prod_eq_zero (mem_univ ⟨t, hv⟩) (ite_eq_right ht)

end Chain
end Unification.OmegaNetworks.Compression.Assembly.Restore
end

/-!
# Anchors for reading labels at relay sites

All routes joining the same ordered pair follow the same simple
path. Each intermediate site belongs to the tree of just one old
station, whose span numbers therefore identify every passing wire.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Restore.Chain
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {G : Diagram F x y} {V : Type} [Fintype V]
  (C : Chain G V)

structure Frame where
  root : V → V
  one : Function.Injective C.owner
  fix : ∀ v, root (C.owner v) = C.owner v
  agrees : ∀ e e', G.source e = G.source e' → G.target e = G.target e' →
    C.turns e = C.turns e' ∧ C.node e = C.node e'
  simple : ∀ e i j, i ≤ C.turns e + 1 → j ≤ C.turns e + 1 → C.node e i = C.node e j → i = j
  atJoint : ∀ t, root (C.joint t) = C.owner (G.source t.1) ∨ root (C.joint t) = C.owner (G.target t.1)

namespace Frame
variable {C} (f : C.Frame)

def side (t : C.Turn) := decide (f.root (C.joint t) = C.owner (G.target t.1))

omit [Field F] [Fintype V] in
theorem side_eq (t : C.Turn) : f.root (C.joint t) = C.owner (endpoint G t.1 (f.side t)) := by
  unfold side endpoint
  by_cases h : f.root (C.joint t) = C.owner (G.target t.1)
  · simp [h]
  · simp only [decide_eq_false h, Bool.cond_false]
    exact (f.atJoint t).resolve_right h

omit [Field F] [Fintype V] in
theorem away (t : C.Turn) : f.root (C.joint t) ≠ C.joint t := by
  intro e
  have h := t.2.isLt
  rcases f.atJoint t with hp|hp
  · have := f.simple t.1 (t.2.val + 1) 0 (by omega) (by omega) (e.symm.trans (hp.trans (C.start _).symm))
    omega
  · have := f.simple t.1 (t.2.val + 1) (C.turns t.1 + 1) (by omega) le_rfl
      (e.symm.trans (hp.trans (C.finish _).symm))
    omega

omit [Field F] [Fintype V] in
include f in
theorem joints {t t' : C.Turn} (e : t.1 = t'.1) (h : C.joint t = C.joint t') : t = t' := by
  obtain ⟨i, j⟩ := t
  obtain ⟨k, l⟩ := t'
  change i = k at e
  subst k
  have eq := f.simple i (j.val + 1) (l.val + 1) (by omega) (by omega) h
  rw [show j = l by apply Fin.ext; omega]

def fromTurn (t : C.Turn) := tip G t.1 (f.side t)

def ref (p : C.graph.End) := (C.parse p).elim id (fun t => f.fromTurn t.1)

theorem orig (p : G.End) : f.ref (C.original p) = p := by rw [ref, parse_original]; rfl

theorem pass (t : C.Turn) (b : Bool) : f.ref (C.relay t b) = f.fromTurn t := by
  rw [ref, parse_relay]; rfl

theorem anchor (p : C.graph.End) : f.root (C.graph.station p) = C.owner (G.station (f.ref p)) := by
  rcases C.cases_end p with ⟨q, rfl⟩|⟨t, b, rfl⟩
  · rw [orig, station_original, f.fix]
  · rw [pass, station_relay, fromTurn, station_tip]; exact f.side_eq t

theorem unique {p q : C.graph.End} (hv : C.graph.station p = C.graph.station q)
    (hd : p.isRight = q.isRight) (hr : f.ref p = f.ref q) : p = q := by
  rcases C.cases_end p with ⟨p, rfl⟩|⟨t, b, rfl⟩ <;> rcases C.cases_end q with ⟨q, rfl⟩|⟨t', b', rfl⟩
  · rw [orig, orig] at hr
    rw [hr]
  · rw [station_original, station_relay] at hv
    exact (f.away t' (hv ▸ f.fix _)).elim
  · rw [station_relay, station_original] at hv
    exact (f.away t (hv.symm ▸ f.fix _)).elim
  · rw [station_relay, station_relay] at hv
    rw [side_relay, side_relay] at hd
    rw [pass, pass] at hr
    rw [f.joints (tip_inj hr).1 hv, hd]

end Frame
end Unification.OmegaNetworks.Compression.Assembly.Restore.Chain
end

/-! # The old port controlling a directed segment of a path -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Restore.Chain.Frame
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {G : Diagram F x y} {V : Type} [Fintype V]
  {C : Chain G V} (f : C.Frame)
local notation "H" => C.graph

def point (i : C.Edge) (b : Bool) := cond b (i.2.val + 1) i.2.val

omit [Field F] [Fintype V] in
theorem point_le (i : C.Edge) (b : Bool) : point i b ≤ C.turns i.1 + 1 := by
  cases b <;> first | exact i.2.isLt.le | exact i.2.isLt

theorem endpoint_node (i : C.Edge) (b : Bool) : endpoint H i b = C.node i.1 (point i b) := by
  cases b <;> rfl

def leg (i : C.Edge) (b : Bool) := decide (f.root (C.node i.1 (point i b)) = C.owner (G.target i.1))

omit [Field F] [Fintype V] in
include f in
theorem separate (e : G.E) : C.owner (G.source e) ≠ C.owner (G.target e) := by
  intro h
  have := f.simple e 0 (C.turns e + 1) (by omega) le_rfl ((C.start _).trans (h.trans (C.finish _).symm))
  omega

theorem ref_tip (i : C.Edge) (b : Bool) : f.ref (tip H i b) = tip G i.1 (f.leg i b) := by
  obtain ⟨e, k⟩ := i
  cases b
  · induction k using Fin.cases with
    | zero =>
      change f.ref (C.original (tip G e false)) = tip G e (decide (f.root (C.node e 0) = C.owner (G.target e)))
      rw [orig, C.start, f.fix, decide_eq_false (f.separate e)]
    | succ k => exact f.pass ⟨e, k⟩ false
  · induction k using Fin.lastCases with
    | last =>
      change f.ref (C.original (tip G e true)) =
        tip G e (decide (f.root (C.node e (C.turns e + 1)) = C.owner (G.target e)))
      simp only [orig, C.finish, f.fix, decide_true]
    | cast k => exact f.pass ⟨e, k⟩ true

variable {S : Scheme F} {r : S.format.obj} (p : S.Presentation r G)

def old (z : (H).End) := p.toSeating.ends (f.ref z)

theorem old_tip (i : C.Edge) (b : Bool) : f.old p (tip H i b) = p.wirePin i.1 (f.leg i b) := by
  unfold old
  rw [ref_tip]; rfl

theorem old_here {q q' : (H).End} (h : (H).station q = (H).station q') :
    (f.old p q).1.1 = (f.old p q').1.1 := by
  have hv (e : G.End) : (p.toSeating.ends e).1.1 = p.vertex (G.station e) := by
    obtain ⟨⟨u, i⟩, rfl⟩ := G.portEquiv.surjective e
    rw [Scheme.Seating.ends_at, G.station_port]; rfl
  have e := f.one ((f.anchor q).symm.trans ((congrArg f.root h).trans (f.anchor q')))
  rw [old, old, hv, hv, e]

theorem parallel {e e' : G.E} {t t' : Bool} (hd : p.Directed)
    (h : (p.wirePin e t).1 = (p.wirePin e' t').1) :
    G.source e = G.source e' ∧ G.target e = G.target e' ∧
      ∀ b, (p.wirePin e b).1 = (p.wirePin e' b).1 := by
  have he : t = t' := (p.wirePin_dir hd _ _).symm.trans ((congrArg (S.direction r) h).trans (p.wirePin_dir hd _ _))
  subst t'
  have ht : (p.wirePin e (!t)).1 = (p.wirePin e' (!t)).1 :=
    Option.some.inj ((p.wirePin_peer _ _).symm.trans ((congrArg (S.peer r) h).trans (p.wirePin_peer _ _)))
  have pair (b : Bool) : (p.wirePin e b).1 = (p.wirePin e' b).1 := by cases t <;> cases b <;> assumption
  have eq (b : Bool) := p.vertex.injective ((p.wirePin_at _ _).symm.trans
    ((congrArg Prod.fst (pair b)).trans (p.wirePin_at _ _)))
  exact ⟨eq false, eq true, pair⟩

theorem align {i j : C.Edge} (hu : G.source i.1 = G.source j.1) (hv : G.target i.1 = G.target j.1)
    (hk : i.2.val = j.2.val) (b : Bool) :
    endpoint H i b = endpoint H j b ∧ f.leg i b = f.leg j b := by
  have hp : point i b = point j b := by unfold point; rw [hk]
  have he : C.node i.1 (point i b) = C.node j.1 (point j b) := by rw [(f.agrees _ _ hu hv).2, hp]
  rw [endpoint_node, endpoint_node]
  exact ⟨he, by simp only [leg, he, hv]⟩

theorem other {i j : C.Edge} (b : Bool) (hd : p.Directed)
    (hv : endpoint H i b = endpoint H j b)
    (hs : (f.old p (tip H i b)).1 = (f.old p (tip H j b)).1) :
    endpoint H i (!b) = endpoint H j (!b) ∧
      (f.old p (tip H i (!b))).1 = (f.old p (tip H j (!b))).1 := by
  rw [old_tip, old_tip] at hs
  obtain ⟨hc, ht, hp⟩ := parallel p hd hs
  obtain ⟨hn, he⟩ := f.agrees _ _ hc ht
  rw [endpoint_node, endpoint_node, he] at hv
  have hh := f.simple j.1 _ _ ((point_le i b).trans_eq (congrArg (·+1) hn)) (point_le j b) hv
  have hi : i.2.val = j.2.val := by cases b <;> simpa [point] using hh
  obtain ⟨hz, hl⟩ := f.align hc ht hi (!b)
  rw [old_tip, old_tip, hl]
  exact ⟨hz, hp _⟩

end Unification.OmegaNetworks.Compression.Assembly.Restore.Chain.Frame
end

/-! # Parallel bits follow a common relay span in order -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Restore.Chain.Frame
open Coloring
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {G : Diagram F x y} {V : Type} [Fintype V]
  {C : Chain G V} (f : C.Frame) {S : Scheme F} {r : S.format.obj} (p : S.Presentation r G)
local notation "H" => C.graph

def pair (e : ℕ) : Bool × B e ≃ B (1 + e) := Fintype.equivOfCardEq (by simp [pow_add])

def lane (q : (H).End) := pair S.e (q.isRight, (f.old p q).1.2)

def mark (q : (H).End) := ((H).station q, f.lane p q)

def offset (q : (H).End) := (f.old p q).2.val

theorem equal_mark {q q' : (H).End} (h : f.mark p q = f.mark p q') :
    (H).station q = (H).station q' ∧ q.isRight = q'.isRight ∧ (f.old p q).1 = (f.old p q').1 := by
  obtain ⟨hv, he⟩ := Prod.mk.inj h
  obtain ⟨hs, ht⟩ := Prod.mk.inj ((pair _).injective he)
  exact ⟨hv, hs, Prod.ext (f.old_here p hv) ht⟩

theorem mark_inj {q q' : (H).End} (h : f.mark p q = f.mark p q')
    (hn : f.offset p q = f.offset p q') : q = q' := by
  obtain ⟨hv, hd, hs⟩ := f.equal_mark p h
  exact f.unique hv hd (p.toSeating.ends.injective (Sigma.ext hs ((Fin.heq_ext_iff (congrArg (S.width r) hs)).mpr hn)))

private theorem parallel_bit (hd : p.Directed) (e : G.E) (b : Bool)
    (a : Fin (S.width r (p.wirePin e b).1)) :
    ∃ k, (p.wirePin k b).1 = (p.wirePin e b).1 ∧ (p.wirePin k b).2.val = a.val := by
  obtain ⟨q, hq⟩ := p.toSeating.ends.surjective ⟨(p.wirePin e b).1, a⟩
  have hv : (p.toSeating.ends q).1 = (p.wirePin e b).1 := by rw [hq]
  have dir : q.isRight = b := (hd q).symm.trans ((congrArg (S.direction r) hv).trans (p.wirePin_dir hd e b))
  have inside : S.peer r (p.toSeating.ends q).1 ≠ none := by rw [hv, p.wirePin_peer]; simp
  have hw := congrArg (fun t => t.2.val) hq
  rcases q with (i|k)|(i|k)
  · exact (inside (p.input i)).elim
  · subst b; exact ⟨k, hv, hw⟩
  · exact (inside (p.output i)).elim
  · subst b; exact ⟨k, hv, hw⟩

theorem covers (hd : p.Directed) (q : (H).End) (k : ℕ) (hk : k < S.width r (f.old p q).1) :
    ∃ z, f.mark p z = f.mark p q ∧ f.offset p z = k := by
  rcases C.cases_end q with ⟨e, rfl⟩|⟨t, b, rfl⟩
  · rw [old, orig] at hk
    obtain ⟨j, hj⟩ := p.toSeating.ends.surjective ⟨(p.toSeating.ends e).1, ⟨k, hk⟩⟩
    have hs : (p.toSeating.ends j).1 = (p.toSeating.ends e).1 := by rw [hj]
    have hv : G.station j = G.station e := by
      obtain ⟨⟨a, i⟩, rfl⟩ := G.portEquiv.surjective j
      obtain ⟨⟨b, l⟩, rfl⟩ := G.portEquiv.surjective e
      rw [G.station_port, G.station_port]
      rw [Scheme.Seating.ends_at, Scheme.Seating.ends_at] at hs
      exact p.vertex.injective (congrArg Prod.fst hs)
    have hb : j.isRight = e.isRight := (hd j).symm.trans ((congrArg (S.direction r) hs).trans (hd e))
    refine ⟨C.original j, ?_, ?_⟩
    · simp only [mark, lane, station_original, hv, C.side_original j, C.side_original e, hb, old, orig, hs]
    · rw [offset, old, orig, hj]
  · rw [old, pass] at hk
    obtain ⟨e, hs, hk⟩ := parallel_bit p hd t.1 (f.side t) ⟨k, hk⟩
    obtain ⟨hc, ht, hp⟩ := parallel p hd hs
    obtain ⟨hn, he⟩ := f.agrees e t.1 hc ht
    let u : C.Turn := ⟨e, t.2.cast hn.symm⟩
    have hv : C.joint u = C.joint t := congrFun he (t.2.val + 1)
    have hb : f.side u = f.side t := by unfold side; rw [hv, show G.target u.1 = _ from ht]
    have hu : f.old p (C.relay u b) = p.wirePin e (f.side t) := by rw [old, pass, fromTurn, hb]; rfl
    have hq : f.old p (C.relay t b) = p.wirePin t.1 (f.side t) := by rw [old, pass]; rfl
    refine ⟨C.relay u b, ?_, ?_⟩
    · simp only [mark, lane, station_relay, hv, C.side_relay u b, C.side_relay t b, hu, hq, hs]
    · rw [offset, hu]; exact hk

def opposite (G : Diagram F x y) : G.End → Option G.End
  | .inl (.inr e) => some (tip G e true)
  | .inr (.inr e) => some (tip G e false)
  | _ => none

omit [Field F] in
theorem opposite_tip (e : G.E) (b : Bool) : opposite G (tip G e b) = some (tip G e (!b)) := by cases b <;> rfl

theorem old_boundary (i : slots x ⊕ slots y) :
    f.old p (boundaryEnd H i) = p.toSeating.ends (boundaryEnd G i) := by
  have hi : boundaryEnd H i = C.original (boundaryEnd G i) := by cases i <;> rfl
  rw [hi, old, orig]

omit [Field F] in
theorem either (j : G.End) : (∃ i, j = boundaryEnd G i) ∨ (∃ e b, j = tip G e b) := by
  rcases j with (i|e)|(i|e)
  · exact .inl ⟨.inl i, rfl⟩
  · exact .inr ⟨e, false, rfl⟩
  · exact .inl ⟨.inr i, rfl⟩
  · exact .inr ⟨e, true, rfl⟩

theorem contacts (hd : p.Directed) {q q' : (H).End} (h : f.mark p q = f.mark p q') :
    (opposite H q).map (f.mark p) = (opposite H q').map (f.mark p) := by
  obtain ⟨hv, hb, hs⟩ := f.equal_mark p h
  have ne (i : slots x ⊕ slots y) (e : C.Edge) (b : Bool) :
      (f.old p (boundaryEnd H i)).1 ≠ (f.old p (tip H e b)).1 := by
    rw [old_boundary, old_tip]
    intro he
    have hh := (p.no_peer _).mpr ⟨i, rfl⟩
    rw [he, p.wirePin_peer] at hh
    cases hh
  rcases either q with ⟨i, rfl⟩ | ⟨e, b, rfl⟩ <;> rcases either q' with ⟨j, rfl⟩ | ⟨d, c, rfl⟩
  · cases i <;> cases j <;> rfl
  · exact (ne _ _ _ hs).elim
  · exact (ne _ _ _ hs.symm).elim
  · rw [side_tip, side_tip] at hb
    subst c
    rw [station_tip, station_tip] at hv
    obtain ⟨hx, hy⟩ := f.other p b hd hv hs
    simp only [opposite_tip, Option.map_some, mark, lane, station_tip, side_tip e (!b), side_tip d (!b), hx, hy]

end Unification.OmegaNetworks.Compression.Assembly.Restore.Chain.Frame
end

/-!
# Merging stations in different suffix blocks

No edge joins different blocks. When the original board has no loops
every wire therefore survives the merge, including each newly attached
boundary wire. Pruning a neutral scalar needs no correction.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Diagram
open Finset
open scoped Classical

variable {F X : Type} [Field F] [Fintype X] {a b : Wire}
    {G : Diagram F a b} {f : G.V → X}

def Separated (G : Diagram F a b) (f : G.V → X) :=
  ∀ i, f (G.source i) ≠ f (G.target i)

namespace Separated
variable (h : G.Separated f)

abbrev edges : G.E ≃ G.Between f where
  toFun i := ⟨i, h i⟩
  invFun := Subtype.val
  left_inv _ := rfl
  right_inv _ := rfl

abbrev ends : G.End ≃ (G.coarsen f).End :=
  ((Equiv.refl _).sumCongr h.edges).sumCongr ((Equiv.refl _).sumCongr h.edges)

theorem station (t : G.End) : (G.coarsen f).station (h.ends t) = f (G.station t) := by
  rcases t with (_|_)|(_|_) <;> rfl

omit [Field F] [Fintype X] in
private theorem lift {Y : Type} (t : Y ⊕ G.Between f → Bool) (w : (G.partition f).Inside) :
    (G.partition f).lift t w = t ∘ Sum.map id h.edges := by
  funext i
  rcases i with i|i
  · rfl
  have he : (G.partition f).edges.symm i = .inl (h.edges i) :=
    (G.partition f).edges.symm_apply_eq.mpr rfl
  change Sum.elim (t ∘ .inr) _ ((G.partition f).edges.symm i) = _
  rw [he]
  rfl

theorem weight (q : X) (w : (G.coarsen f).End → Bool) :
    (G.coarsen f).weight q (w ∘ .inl) (w ∘ .inr) =
      ∏ v : {v // f v = q}, G.weight v (w ∘ h.ends ∘ .inl) (w ∘ h.ends ∘ .inr) := by
  let _ : IsEmpty ((G.partition f).hidden q) := ⟨fun i => h i.val.val i.val.property⟩
  rw [Clustering.weight_collapse, Fintype.sum_unique]
  simp only [h.lift]
  rfl

include h in
theorem zero (v : G.V) (hv : (G.coarsen f).arity (f v) = 0) : G.arity v = 0 := by
  by_contra! hn
  have hdeg : 0 < Fintype.card {q : G.End // G.station q = v} := by rw [G.degree v]; omega
  obtain ⟨q, hq⟩ := Classical.choice (Fintype.card_pos_iff.mp hdeg)
  have hc : 0 < Fintype.card {z // (G.coarsen f).station z = f v} :=
    Fintype.card_pos_iff.mpr ⟨⟨h.ends q, by rw [h.station, hq]⟩⟩
  rw [(G.coarsen f).degree (f v), hv] at hc
  exact lt_irrefl _ hc

include h in
theorem prune_eval (neutral : ∀ v, G.arity v = 0 → ∀ t, Transcript.sample (G.table v) t = 1) :
    (G.coarsen f).prune.eval = G.eval := by
  let K := G.coarsen f
  have hz (q : X) (hq : ¬ 0 < K.arity q) (u : Val a) (v : Val b) (z : K.E → Bool) :
      K.vertex u v z q = 1 := by
    let w : K.End → Bool := Sum.elim (Sum.elim (bits a u) z) (Sum.elim (bits b v) z)
    change (G.coarsen f).weight q (w ∘ .inl) (w ∘ .inr) = 1
    rw [h.weight]
    refine prod_eq_one fun i _ => ?_
    have he : G.arity i = 0 := h.zero i (i.2.symm ▸ Nat.eq_zero_of_not_pos hq)
    exact neutral i he (fun j => w (h.ends (G.portEquiv ⟨i.val, j⟩)))
  refine Eq.trans ?_ (G.eval_coarsen f)
  funext u v
  change K.prune.eval u v = K.eval u v
  unfold eval
  apply sum_congr rfl
  intro z _
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun v => 0 < K.arity v) (K.vertex u v z)]
  rw [show (∏ q : {q // ¬0 < K.arity q}, K.vertex u v z q) = 1 from
    prod_eq_one fun q _ => hz _ q.2 _ _ _, mul_one]
  rfl

end Separated
end Unification.OmegaNetworks.Compression.Rounds.Diagram
end

/-!
# Local choice of bins

Each colony uses only its own suffix-indexed charge vector.
Padding empty suffixes by zero preserves the quadratic estimate.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Cells
open Finset Packing
open scoped Classical

variable {D T : ℕ} {U X Y : Type} [Fintype U] [Fintype X] [Fintype Y]

private theorem per_cell (l : U → ℝ) (hD : 0 < D) (hl : ∀ u, 0 ≤ l u)
    (hm : ∑ u, l u ≤ (D : ℝ) * T) :
    ∃ b : U → Fin D, ∑ i, (push b l i) ^ 2 ≤ (∑ u, (l u) ^ 2) + 2 * T*∑ u, l u := by
  obtain ⟨b, hb⟩ := bins (fun _ : U => ()) l D T hD hl (by simpa [push] using hm)
  refine ⟨b, ?_⟩
  have eq (i : Fin D) : push (fun x => ((), b x)) l ((), i) = push b l i := by
    apply sum_congr rfl
    intro j _
    by_cases h : b j = i <;> simp [h]
  rw [Fintype.sum_prod_type] at hb
  simpa only [Fintype.sum_unique, eq] using hb

def chooseBin (D T : ℕ) (hD : 0 < D) (l : U → ℝ) : U → Fin D :=
  if h : (∀ u, 0 ≤ l u) ∧ (∑ u, l u) ≤ (D : ℝ) * T
  then (per_cell l hD h.1 h.2).choose else fun _ => ⟨0, hD⟩

omit [Fintype Y] in
private theorem push_column (b : X → U → Y) (l : X × U → ℝ) (x : X) (i : Y) :
    push (fun p : X × U => (p.1, b p.1 p.2)) l (x, i) = push (b x) (fun u => l (x, u)) i := by
  unfold push
  rw [Fintype.sum_prod_type, sum_eq_single x]
  · simp
  · intro y _ hy; simp [hy]
  · simp

private theorem squares (f : X → Y) (l : X → ℝ) (hf : Function.Injective f) :
    (∑ y, (push f l y) ^ 2) = ∑ x, (l x) ^ 2 := by
  rw [← sum_push f (fun x => (l x) ^ 2)]
  apply sum_congr rfl
  intro y _
  by_cases h : y ∈ Set.range f
  · obtain ⟨x, rfl⟩ := h
    simp [push, hf.eq_iff]
  · have hn : ∀ x, f x ≠ y := fun x he => h ⟨x, he⟩
    simp [push, hn]

variable {F : Type} {x y : Wire} {h a g : ℕ} {L θ : ℝ} {P : Board F x y h}
    (C : Cells P a g D T L) (row : P.diagram.V → U)

def column (c : C.A) (u : U) := push (fun i => (C.cell i, row i)) P.charge (c, u)
def bin (hD : 0 < D) (v : P.diagram.V) := chooseBin D T hD (C.column row (C.cell v)) (row v)

theorem bin_sq (hD : 0 < D) (hr : Function.Injective (fun i => (C.cell i, row i)))
    (h₁ : ∑ v, P.charge v ≤ L) (h₂ : ∑ v, P.charge v ^ 2 ≤ L * T) :
    ∑ z, (push (C.pack (C.bin row hD)) P.charge z) ^ 2 ≤ 3 * L * T := by
  let f := fun v => (C.cell v, row v)
  let l := push f P.charge
  let b := fun c => chooseBin D T hD (C.column row c)
  have hb (c : C.A) : ∑ i, (push (b c) (C.column row c) i) ^ 2 ≤
      (∑ u, (l (c, u)) ^ 2) + 2 * T*∑ u, l (c, u) := by
    have hp u := push_nonneg f P.charge P.charge_nonneg (c, u)
    have hm : (∑ u, l (c, u)) ≤ (D : ℝ) * T := by
      rw [← push_fst, show l = push f P.charge from rfl, push_comp]
      exact C.mass c
    have h : (∀ u, 0 ≤ C.column row c u) ∧ (∑ u, C.column row c u) ≤ (D : ℝ) * T := ⟨hp, hm⟩
    simp only [b, chooseBin, dite_eq_left h]
    exact (per_cell _ hD h.1 h.2).choose_spec
  let merge := fun p : C.A × U => (p.1, b p.1 p.2)
  change (∑ z, (push (merge ∘ f) P.charge z) ^ 2) ≤ _
  simp only [← push_comp, Fintype.sum_prod_type, merge, push_column]
  refine (sum_le_sum (fun c _ => hb c)).trans ?_
  simp only [sum_add_distrib, ← mul_sum]
  rw [← Fintype.sum_prod_type (fun p => (l p) ^ 2), ← Fintype.sum_prod_type l]
  unfold l
  rw [squares f P.charge hr, sum_push]
  linarith only [h₂, mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) T)]

end Unification.OmegaNetworks.Compression.Rounds.Cells
end

/-!
# The local order of a station's ports

Each side begins with its exterior bits. Named internal bundles follow
in the chosen order, with ascending offsets inside each bundle.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Order
open Transcript Finset

abbrev View := List Bool × List (List Bool)
abbrev Recipe (F : Type) := View → View → F

structure Panel where
  ext : ℕ
  count : ℕ
  width : Fin count → ℕ

namespace Panel
variable (P : Panel)

def size := ∑ i, P.width i
abbrev Inner := Σ i, Fin (P.width i)
abbrev Port := Fin P.ext ⊕ P.Inner

def wire := Wire.pair (word P.ext) (word P.size)

theorem wd_wire : wd P.wire = P.ext + P.size := by simp [wire, wd, wd_word]

private def bitOrder (n : ℕ) := (positions (word n)).trans (finCongr (wd_word n))

private def serial : Fin P.size ≃ P.Inner :=
  (Fintype.orderIsoFinOfCardEq (Lex P.Inner) (by simp [size, Inner])).toEquiv.trans ofLex

def port : slots P.wire ≃ P.Port :=
  (bitOrder P.ext).sumCongr ((bitOrder P.size).trans P.serial)

def number (i : P.Port) := ((positions P.wire) (P.port.symm i)).val

def block : P.Port → ℕ := Sum.elim (fun _ => 0) (fun i => i.1.val + 1)

theorem block_le (i : P.Port) : P.block i ≤ P.count := by
  cases i with
  | inl _ => exact Nat.zero_le _
  | inr i => exact i.1.isLt

private theorem bitOrder_val (n : ℕ) (i : Fin n) :
    ((positions (word n)) ((bitOrder n).symm i)).val = i.val := by
  simp [bitOrder]

theorem number_ext (i : Fin P.ext) : P.number (.inl i) = i.val := by
  change ((positions (word P.ext)) ((bitOrder P.ext).symm i)).val = _
  exact bitOrder_val _ _

theorem number_inner (i : P.Inner) :
    P.number (.inr i) = P.ext + Processor.start P.width i.1 + i.2.val := by
  change wd (word P.ext) + ((positions (word P.size)) ((bitOrder P.size).symm (P.serial.symm i))).val = _
  rw [wd_word, bitOrder_val, Nat.add_assoc]
  congr 1
  exact Processor.serial_rank _ _ (toLex i)

theorem monotone (i j : P.Port) (h : P.number i ≤ P.number j) : P.block i ≤ P.block j := by
  cases i with
  | inl _ => exact Nat.zero_le _
  | inr i =>
    rw [number_inner] at h
    cases j with
    | inl j => rw [number_ext] at h; have := j.isLt; omega
    | inr j =>
      rw [number_inner] at h
      change i.1.val + 1 ≤ j.1.val + 1
      by_contra! he
      have hj : j.1 < i.1 := Fin.lt_def.mpr (by omega)
      have hh := Processor.start_left P.width _ _ hj
      have := j.2.isLt
      omega

def view (x : Val P.wire) : View :=
  (List.ofFn fun i => bits P.wire x (P.port.symm (.inl i)),
    List.ofFn fun j : Fin P.count => List.ofFn fun i => bits P.wire x (P.port.symm (.inr ⟨j, i⟩)))

def table {F : Type} (Q : Panel) (f : Recipe F) : Table F :=
  ⟨P.wire, Q.wire, fun x y => f (P.view x) (Q.view y)⟩

end Panel
end Unification.OmegaNetworks.Compression.Sphere.Order
end

/-! Incidence bijections with independently prescribed local orders. -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Order
open Transcript Finset Classical

variable {X V E : Type} {f : X → V}

structure Enum (f : X → V) where
  count : V → ℕ
  elem : ∀ v, Fin (count v) ≃ {x // f x = v}

namespace Enum
def any [Fintype X] (f : X → V) : Enum f :=
  ⟨fun v => Fintype.card {x // f x = v}, fun _ => (Fintype.equivFin _).symm⟩

variable (B : Enum f)

def full : (Σ v, Fin (B.count v)) ≃ X :=
  (Equiv.sigmaCongrRight B.elem).trans (Equiv.sigmaFiberEquiv f)

abbrev get (v : V) (i : Fin (B.count v)) := B.full ⟨v, i⟩

def index (x : X) := (B.elem (f x)).symm ⟨x, rfl⟩

theorem owner (v : V) (i : Fin (B.count v)) : f (B.get v i) = v := (B.elem v i).property

@[simp] theorem get_index (x : X) : B.get (f x) (B.index x) = x :=
  congrArg Subtype.val ((B.elem (f x)).apply_symm_apply ⟨x, rfl⟩)

theorem count_eq [Fintype X] (v : V) : B.count v = Fintype.card {x // f x = v} :=
  (Fintype.card_fin _).symm.trans (Fintype.card_congr (B.elem v))

end Enum

structure Side (f : X → V) (g : E → V) where
  ext : Enum f
  inner : Enum g

namespace Side

variable {g : E → V} (S : Side f g) (w : E → ℕ)

abbrev panel (v : V) : Panel :=
  ⟨S.ext.count v, S.inner.count v, fun j => w (S.inner.get v j)⟩

abbrev Bit := Σ e, Fin (w e)

def ports : (Σ v, slots (S.panel w v).wire) ≃ X ⊕ Bit w :=
  (Equiv.sigmaCongrRight fun v => (S.panel w v).port).trans <|
    (Equiv.sigmaSumDistrib _ _).trans <|
      S.ext.full.sumCongr ((Equiv.sigmaAssoc fun v j => Fin (w (S.inner.get v j))).symm.trans
        (Equiv.sigmaCongrLeft (β := fun e => Fin (w e)) S.inner.full))

theorem ports_ext (v : V) (i : Fin (S.ext.count v)) :
    S.ports w ⟨v, (S.panel w v).port.symm (.inl i)⟩ = .inl (S.ext.get v i) := by
  simp [ports, Enum.get, Equiv.sigmaAssoc]

theorem ports_inner (v : V) (i : Fin (S.inner.count v)) (k : Fin (w (S.inner.get v i))) :
    S.ports w ⟨v, (S.panel w v).port.symm (.inr ⟨i, k⟩)⟩ = .inr ⟨S.inner.get v i, k⟩ := by
  simp [ports, Enum.get, Equiv.sigmaAssoc]

theorem owner (i : X ⊕ Bit w) :
    ((S.ports w).symm i).1 = Sum.elim f (fun e => g e.1) i := by
  obtain ⟨⟨v, k⟩, rfl⟩ := (S.ports w).surjective i
  rw [Equiv.symm_apply_apply]
  obtain ⟨j|⟨j, l⟩, rfl⟩ := (S.panel w v).port.symm.surjective k
  · rw [S.ports_ext w v j]; exact (S.ext.owner _ _).symm
  · rw [S.ports_inner w v j l]; exact (S.inner.owner _ _).symm

def peer (i : Bit w) : V × ℕ :=
  let s := (S.ports w).symm (.inr i)
  (s.1, (positions (S.panel w s.1).wire s.2).val)

theorem peer_offset (e : E) : ∃ n : ℕ, ∀ k, S.peer w ⟨e, k⟩ = (g e, n + k.val) := by
  obtain ⟨⟨v, i⟩, rfl⟩ := S.inner.full.surjective e
  refine ⟨S.ext.count v + Processor.start (S.panel w v).width i, fun k => ?_⟩
  change S.peer w ⟨S.inner.get v i, k⟩ = (g (S.inner.get v i), _)
  unfold peer
  rw [← ports_inner, Equiv.symm_apply_apply, S.inner.owner]
  exact congrArg (fun n => (v, n)) ((S.panel w v).number_inner ⟨i, k⟩)

def view (v : V) (x : X → Bool) (y : Bit w → Bool) : View :=
  (List.ofFn (fun i => x (S.ext.get v i)),
    List.ofFn (fun i => List.ofFn (fun k => y ⟨S.inner.get v i, k⟩)))

theorem read (v : V) (x : X → Bool) (z : Bit w → Bool) :
    (S.panel w v).view ((bits (S.panel w v).wire).symm (fun i => Sum.elim x z (S.ports w ⟨v, i⟩))) =
      S.view w v x z := by
  simp only [Panel.view, Equiv.apply_symm_apply, view]
  refine Prod.ext (congrArg List.ofFn (funext fun i => ?_))
    (congrArg List.ofFn (funext fun i => congrArg List.ofFn (funext fun j => ?_)))
  · rw [S.ports_ext w v i]; rfl
  · rw [S.ports_inner w v i j]; rfl

theorem wd_panel [Fintype X] [Fintype E] (v : V) :
    wd (S.panel w v).wire = Fintype.card {x // f x = v} + ∑ e, if g e = v then w e else 0 := by
  rw [Panel.wd_wire]
  change S.ext.count v + (∑ i, w (S.inner.get v i)) = _
  rw [S.ext.count_eq, ← sum_filter, sum_subtype _ (by simp : ∀ e, e ∈ univ.filter (fun e => g e = v) ↔ g e = v) w]
  exact congrArg _ ((S.inner.elem v).sum_comp (fun j => w j.val))

end Side
end Unification.OmegaNetworks.Compression.Sphere.Order
end

/-!
# Ordered bundles presented to local concentration

The table label includes any local permutation of its arguments.
The decoder reads only this label, the lengths and directions of
the bundles, and their bits in order. It never reads a remote
vertex name or an exterior wire name.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly
open Coloring Restore Restore.Chain.Frame
open scoped Classical

abbrev BundleReader (F : Type) (a e : ℕ) :=
  B a → (B e → ℕ) → (B e → Bool) → (B e → ℕ → Bool) → F

variable {F : Type} {x y : Wire} (G : Diagram F x y) {a e : ℕ} (read : BundleReader F a e)

structure BundleOrder where
  label : G.V → B a
  width : G.V × B e → ℕ
  dir : G.V × B e → Bool
  place : G.End ≃ Σ j, Fin (width j)
  station : ∀ i, (place i).1.1 = G.station i
  direction : ∀ i, dir (place i).1 = i.isRight
  paired : ∀ i j, (place i).1 = (place j).1 →
    (opposite G i).map (fun t => (place t).1) = (opposite G j).map (fun t => (place t).1)
  aligned : ∀ i, (place (tip G i false)).2.val = (place (tip G i true)).2.val
  sample : ∀ v z, read (label v) (fun j => width (v, j)) (fun j => dir (v, j)) z =
    Transcript.sample (G.table v) (fun i =>
      let t := place (G.portEquiv ⟨v, i⟩)
      z t.1.2 t.2.val)

namespace BundleOrder
variable {G read} (o : BundleOrder G read)

def lane (i : G.End) := (o.place i).1.2
def offset (i : G.End) := (o.place i).2.val

theorem position (i : G.End) : (o.place i).1 = (G.station i, o.lane i) := Prod.ext (o.station i) rfl

theorem fills {s : G.V × B e} {n : ℕ} (hn : n < o.width s) :
    ∃ i, (o.place i).1 = s ∧ o.offset i = n := by
  obtain ⟨i, hi⟩ := o.place.surjective ⟨s, ⟨n, hn⟩⟩
  exact ⟨i, by rw [hi], by rw [offset, hi]⟩

theorem size (v : G.V) (s : B e) : o.width (v, s) ≤ G.arity v := by
  let take (t : Fin (o.width (v, s))) : {i // G.station i = v} :=
    ⟨o.place.symm ⟨(v, s), t⟩, by rw [← o.station, Equiv.apply_symm_apply]⟩
  have inj : Function.Injective take := fun _ _ h =>
    eq_of_heq (Sigma.mk.inj (o.place.symm.injective (congrArg Subtype.val h))).2
  simpa only [Fintype.card_fin, G.degree] using Fintype.card_le_of_injective take inj

def peer (s : G.V × B e) :=
  if h : 0 < o.width s then
    (opposite G (o.place.symm ⟨s, ⟨0, h⟩⟩)).map (fun t => (o.place t).1)
  else none

theorem peer_at (i : G.End) :
    o.peer (o.place i).1 = (opposite G i).map (fun t => (o.place t).1) := by
  rw [peer, dite_eq_left (o.place i).2.pos]
  exact o.paired _ _ (by rw [Equiv.apply_symm_apply])

theorem peer_edge (i : G.E) (b : Bool) :
    o.peer (o.place (tip G i b)).1 = some (o.place (tip G i (!b))).1 := by
  rw [peer_at, opposite_tip]; rfl

theorem width_le {s t : G.V × B e} (h : o.peer s = some t) : o.width s ≤ o.width t := by
  by_contra! hn
  obtain ⟨i, hs, hi⟩ := o.fills hn
  rw [← hs, peer_at] at h
  rcases either i with ⟨j, rfl⟩|⟨j, b, rfl⟩
  · cases j <;> cases h
  rw [opposite_tip, Option.map_some, Option.some.injEq] at h
  have hh : o.offset (tip G j b) = o.offset (tip G j (!b)) := by
    cases b <;> first | exact o.aligned _ | exact (o.aligned _).symm
  have ht := (o.place (tip G j (!b))).2.isLt
  exact (Nat.lt_irrefl _ ((hi.symm.trans hh).trans_lt (ht.trans_eq (congrArg o.width h))))

theorem peer_source {s t : G.V × B e} (h : o.peer s = some t) :
    ∃ i b, (o.place (tip G i b)).1 = s ∧ (o.place (tip G i (!b))).1 = t := by
  have hw : 0 < o.width s := by by_contra he; simp [peer, he] at h
  obtain ⟨i, rfl, _⟩ := o.fills hw
  rcases either i with ⟨j, rfl⟩|⟨j, b, rfl⟩
  · rw [peer_at] at h
    cases j <;> cases h
  exact ⟨j, b, rfl, Option.some.inj ((o.peer_edge j b).symm.trans h)⟩

end BundleOrder
end Unification.OmegaNetworks.Compression.Assembly
end
