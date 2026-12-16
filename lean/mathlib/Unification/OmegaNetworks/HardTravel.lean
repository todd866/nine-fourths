-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local network namespace and list estimates.
import Unification.OmegaNetworks.HardRoutes
import Unification.OmegaNetworks.HardScale

/-!
# Replacing directed wires by chains of equality tests

An old table and arbitrarily many equality tests may occupy a
station simultaneously. Testing consecutive bits on every chain
gives exactly one extension of each original assignment.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Restore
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
end Unification.OmegaNetworks.Assembly.Restore
end

/-! # Original and relay ports on a network of chains -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Restore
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
end Unification.OmegaNetworks.Assembly.Restore
end

/-!
# Anchors for reading labels at relay sites

All routes joining the same ordered pair follow the same simple
path. Each intermediate site belongs to the tree of just one old
station, whose span numbers therefore identify every passing wire.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Restore.Chain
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
end Unification.OmegaNetworks.Assembly.Restore.Chain
end

/-! # The old port controlling a directed segment of a path -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Restore.Chain.Frame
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

end Unification.OmegaNetworks.Assembly.Restore.Chain.Frame
end

/-! # Parallel bits follow a common relay span in order -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Restore.Chain.Frame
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

end Unification.OmegaNetworks.Assembly.Restore.Chain.Frame
end

/-!
# Merging stations in different suffix blocks

No edge joins different blocks. When the original board has no loops
every wire therefore survives the merge, including each newly attached
boundary wire. Pruning a neutral scalar needs no correction.
-/

noncomputable section
namespace Unification.OmegaNetworks.Diagram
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
end Unification.OmegaNetworks.Diagram
end

/-!
# Local choice of bins

Each colony uses only its own suffix-indexed charge vector.
Padding empty suffixes by zero preserves the quadratic estimate.
-/

noncomputable section
namespace Unification.OmegaNetworks.Rounds.Cells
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

end Unification.OmegaNetworks.Rounds.Cells
end

/-! # A single path through the full and short trees of a tether -/

noncomputable section
namespace Unification.OmegaNetworks.Packing.Tether.Plan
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

end Unification.OmegaNetworks.Packing.Tether.Plan
end

/-!
# The directed layout of the restored network

Input tethers run from core to border and output tethers run in
reverse. This preserves direction at every surviving port.
-/

noncomputable section
namespace Unification.OmegaNetworks.Packing.HostNet.Restore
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

end Unification.OmegaNetworks.Packing.HostNet.Restore
end

/-! # All charge estimates for the directed restoration -/

noncomputable section
namespace Unification.OmegaNetworks.Packing.HostNet.Restore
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

end Unification.OmegaNetworks.Packing.HostNet.Restore
end

/-! # Anchors of the core, contact trees and splitting trees -/

noncomputable section
namespace Unification.OmegaNetworks.Packing.HostNet.Restore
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
    try first | exact (Sum.inl_ne_inr hv).elim | exact (Sum.inr_ne_inl hv).elim |
      exact (Sum.inl_ne_inr hw).elim | exact (Sum.inr_ne_inl hw).elim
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

end Unification.OmegaNetworks.Packing.HostNet.Restore
end

/-!
# Local names for the tether switch

A location splits into its old host and a suffix of bounded size.
Number the switch pins using the channel leading to the remote host
and its suffix. No ordering of the long host addresses is involved.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly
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
end Unification.OmegaNetworks.Assembly
end

/-! # Transport of restored adjacency between matching neighborhoods -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Restore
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

end Unification.OmegaNetworks.Assembly.Restore
end

/-! # The base and short address of a moving tether -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Restore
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

end Unification.OmegaNetworks.Assembly.Restore
end

/-!
# Reading the full neighborhood from two-step walks

Equality of addresses is needed only once per host. The block
records see the resulting bits and the short edge masks.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Restore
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

end Unification.OmegaNetworks.Assembly.Restore
end

/-!
# Keeping frozen tables while the core moves

A second local record contains the full border and the tether endpoints.
Host addresses and the block number are shared with the core record. The
first station slot is reserved for the core, even if it is empty.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly
open Coloring Packing

structure Attachment {F : Type} (D : Template F) where
  k : ℕ
  e : ℕ
  ℓ : ℕ
  decode : B ℓ → Pattern F D.scheme.d k e
  live : B ℓ → B k → Bool
  charge : B ℓ → B k → ℝ
  coreSpan : B D.scheme.e ↪ B e

namespace Attachment

variable {F T : Type} {D : Template F} (A : Attachment D)

abbrev scheme : Scheme F :=
  ⟨D.scheme.m, D.scheme.d, D.scheme.h, A.k, A.e, A.ℓ, A.decode⟩

abbrev label := Format.vec D.scheme.m (.vec D.scheme.h (.addr A.ℓ))

abbrev format := D.format.pair A.label

def rows (r : A.format.obj) : A.scheme.format.obj :=
  fun v => (D.nav r.1 v, r.2 v)

theorem width : A.format.width = D.format.width + 2 ^ D.scheme.m * (2 ^ D.scheme.h * A.ℓ) := by
  simp only [format, label, Format.width_pair, Format.width_vec, Format.width_addr]

variable [Field F] [Fintype T] {x y a b : Wire} {u : ℕ} {L : Fringe x y T}
variable (r : A.format.obj) (G : HostNet F L D.scheme.h u) (Z : Border F T a b x y)

/-- The core and the border records must describe the same individual
core bits, in order. A frozen table is kept on its own assigned slot. -/
structure Encloses where
  full : D.full = true
  tether : L.tensor = Z.tensor
  core : D.Encodes r.1 G
  pres : A.scheme.Presentation (A.rows r) (Z.attach G.diagram)
  directed : pres.Directed
  occupied : ∀ v : A.scheme.Vtx, A.live (r.2 v.1 v.2.1) v.2.2 = true ↔ v ∈ Set.range pres.vertex
  slot : T → B A.k
  positive : ∀ t, slot t ≠ 0
  internal : ∀ v, pres.vertex (.inl v) =
    (core.post.host (G.units.place v).1, core.post.block (G.units.place v).2, 0)
  frozen : ∀ t, pres.vertex (.inr t) =
    (core.post.host (G.park t).1, core.post.block (G.park t).2, slot t)
  charge : ∀ t, A.charge (r.2 (core.post.host (G.park t).1) (core.post.block (G.park t).2))
    (slot t) = L.charge t
  ordered : ∀ v (j : G.diagram.Port v),
    (pres.pin (.inl v) j).1 = A.coreSpan (core.post.pin v j).1 ∧
      (pres.pin (.inl v) j).2.val = (core.post.pin v j).2.val

variable {r G Z A}

theorem Encloses.distinct (q : A.Encloses r G Z) {v w : T}
    (h : G.park v = G.park w) (hs : q.slot v = q.slot w) : v = w := by
  apply Sum.inr.inj
  apply q.pres.vertex.injective
  rw [q.frozen, q.frozen, h, hs]

end Attachment
end Unification.OmegaNetworks.Assembly
end

/-! # Common stage boundary while the border is retained -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Attachment
open Packing Coloring

variable {F : Type} [Field F] {D : Template F} (A : Attachment D)
    (x y : Wire) (u height : ℕ)

structure Data where
  T : Type
  [finite : Fintype T]
  a : Wire
  b : Wire
  L : Fringe a b T
  G : HostNet F L D.scheme.h u
  Z : Border F T x y a b
  raw : A.format.obj
  q : A.Encloses raw G Z

attribute [instance] Data.finite

abbrev volume (m : ℕ) := 2 ^ m + wd x + wd y
abbrev payload (m : ℕ) := Fmt.payload m (volume x y m) height
abbrev port := A.format.pair (payload x y height D.scheme.m)

namespace Data
variable {A x y u height} (X : Data A x y u)

abbrev diagram := X.Z.attach X.G.diagram
abbrev Fits (height : ℕ) := A.scheme.Fits (A.rows X.raw) (volume x y D.scheme.m) height

def data (fit : X.Fits height) (i : Val x) (j : Val y) : (payload x y height D.scheme.m).obj :=
  A.scheme.store _ fit (X.q.pres.exterior i j)

def Neutral := ∀ v, X.G.diagram.arity v = 0 → ∀ t, Transcript.sample (X.G.diagram.table v) t = 1

end Data

def frame (P : Data A x y u → Prop) : Assembly.Snapshot.{1} F x y where
  state := {X : Data A x y u // P X ∧ X.Fits height}
  eval i := i.val.diagram.eval
  port := A.port x y height
  encode i a b := (i.val.raw, i.val.data i.property.2 a b)

end Unification.OmegaNetworks.Assembly.Attachment
end

/-! # Logical fragments at a slot and their packed coordinates -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Bank

open Coloring
open scoped Classical

variable {A D : Format} (P : Bank A D) {k d p w n : ℕ}

abbrev records (w p n : ℕ) := Fmt.pi (fun _ : P.Slot => Fragments.Input w p n)

def distribute (x : (P.records w p n).obj) : (P.intervals k d (fun _ => n)).obj :=
  fun i => Fragments.runs i.1.1.val (P.localWidth k d i) (x i.2.val)

namespace Links
variable {P} (L : P.Links k d) (hd : d ≤ 2 ^ p) (x : (P.records w p n).obj)

def portName (e : L.E × Bool) : B p := (L.place e).2.castLE hd

/-- All lengths and offsets are local to a host. The disjointness
and coverage conditions concern logical packet offsets. -/
structure Pieces : Prop where
  lengths : ∀ s, L.FitsLengths s hd (x s).1
  inside : ∀ s i, let a := (x s).2 i
    a.2.1.val + a.2.2.1.val ≤ ((x s).1 a.1).val
  apart : ∀ s i j t, ((x s).2 i).1 = ((x s).2 j).1 →
    Intervals.covers ((x s).2 i).2 t → Intervals.covers ((x s).2 j).2 t → j = i
  live : ∀ (e : L.E × Bool) (t : Fin (L.length e.1)), let s := (L.place e).1
    ∃ i, ((x s).2 i).1 = L.portName hd e ∧ Intervals.covers ((x s).2 i).2 t.val ∧
      ((x s).2 i).2.2.2.val + (t.val - ((x s).2 i).2.1.val) = (L.pointer e.1 e.2 t).val

def base (i : P.Level k d) (e : L.At i × Bool) := 2 ^ i.1.val * (L.location i e).2.val

abbrev pair {i : P.Level k d} (e : L.At i × Bool) : L.E × Bool := (e.1.val, e.2)

def assigned (i : P.Endpoint k d) (a : B n) (e : L.At i.1 × Bool) : Prop :=
  L.site i.1 e = i.2 ∧ ((x i.2.val).2 a).1 = L.portName hd (L.pair e)

variable {L hd x} (h : L.Pieces hd x)

theorem end_lt (L : P.Links k d) (i : P.Level k d) (e : L.At i × Bool) :
    L.base i e + L.length e.1.val < 2 ^ (P.depth (L.site i e).val + 1) := by
  have hb := L.lane_end i e
  have he : L.depth e.1.val = i.1.val := congrArg (fun i : P.Level k d => i.1.val) e.1.2.1
  have hf := L.fits e.1.val
  rw [he] at hf
  simp only [mul_add, mul_one] at hb
  exact lt_of_le_of_lt (Nat.add_le_add_left hf _) hb

include h in
theorem Pieces.bound {i : P.Endpoint k d} {a : B n} {e : L.At i.1 × Bool}
    (he : L.assigned hd x i a e) :
    ((x i.2.val).2 a).2.1.val + ((x i.2.val).2 a).2.2.1.val ≤ L.length e.1.val := by
  have hu : (L.place (L.pair e)).1 = i.2.val := congrArg Subtype.val he.1
  have hv := (h.lengths _).1 _ hu
  have hb := h.inside i.2.val a
  change _ ≤ ((x i.2.val).1 ((x i.2.val).2 a).1).val at hb
  rw [he.2] at hb
  exact hb.trans_eq hv

include h in
theorem Pieces.shifted {i : P.Endpoint k d} {a : B n} {e : L.At i.1 × Bool}
    (he : L.assigned hd x i a e) :
    let v := P.distribute x i a
    let u := ((x i.2.val).2 a).2
    v.1.val = u.1.val + L.base i.1 e ∧ v.2.1.val = u.2.1.val ∧
      v.2.2.val = u.2.2.val % 2 ^ P.localWidth k d i := by
  have hr := L.lanes_correct i.1 e (he.1.symm ▸ h.lengths i.2.val)
  rw [he.1] at hr
  have hend := L.end_lt i.1 e
  rw [he.1] at hend
  have hb := h.bound he
  change _ < 2 ^ P.localWidth k d i at hend
  have h₁ : ((x i.2.val).2 a).2.1.val + L.base i.1 e < 2 ^ P.localWidth k d i := by omega
  have h₂ : ((x i.2.val).2 a).2.2.1.val < 2 ^ P.localWidth k d i := by omega
  have hv := Fragments.adjust_val i.1.1.val (P.localWidth k d i) (Fragments.items (x i.2.val) a)
  have eq : (Fragments.items (x i.2.val) a).1 = PackRank.lanes (x i.2.val).1 (L.portName hd (L.pair e)) :=
    congrArg (PackRank.lanes (x i.2.val).1) he.2
  rw [eq] at hv
  simp only [portName, pair, hr.1, hr.2, ite_true] at hv
  exact ⟨hv.1.trans (Nat.mod_eq_of_lt h₁), hv.2.1.trans (Nat.mod_eq_of_lt h₂), hv.2.2⟩

include h in
theorem Pieces.active (i : P.Endpoint k d) (a : B n) (hu : 0 < (P.distribute x i a).2.1.val) :
    ∃ e, L.assigned hd x i a e := by
  let u := (x i.2.val).2 a
  have hv := (Fragments.adjust_val i.1.1.val (P.localWidth k d i) (Fragments.items (x i.2.val) a)).2.1
  change (P.distribute x i a).2.1.val =
    if Nat.clog 2 ((x i.2.val).1 u.1).val = i.1.1.val then u.2.2.1.val % _ else 0 at hv
  split at hv
  swap
  · omega
  rename_i hl
  have hp : 0 < ((x i.2.val).1 u.1).val := by
    have he : u.2.1.val + u.2.2.1.val ≤ ((x i.2.val).1 u.1).val := h.inside _ _
    have hm := Nat.mod_le u.2.2.1.val (2 ^ P.localWidth k d i)
    omega
  obtain ⟨⟨e, b⟩, hs, ha⟩ := (h.lengths _).2 u.1 hp
  have hi := (h.lengths _).1 (e, b) hs
  rw [ha] at hi
  have he : L.level e = i.1 := by
    apply Subtype.ext
    apply Fin.ext
    change Nat.clog 2 (L.length e) = _
    rwa [hi] at hl
  exact ⟨(⟨e, he, hi ▸ hp⟩, b), Subtype.ext hs, ha.symm⟩

end Links
end Unification.OmegaNetworks.Assembly.Bank
end

/-! # The local gather checks from logical packet fragments -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Bank.Links

open Coloring
open scoped Classical

variable {A D : Format} {P : Bank A D} {k d p w n : ℕ}
  {L : P.Links k d} {hd : d ≤ 2 ^ p} {x : (P.records w p n).obj} (h : L.Pieces hd x)

private def interval (L : P.Links k d) {i : P.Level k d} (e : L.At i × Bool) (t : ℕ) :=
  L.base i e ≤ t ∧ t < L.base i e + 2 ^ i.1.val

private theorem lane_eq {q : ℕ} {i : P.Level k d} {a b : L.At i × Bool}
    (hs : L.site i a = L.site i b) (ha : L.interval a q) (hb : L.interval b q) : a = b := by
  have hf : (L.location i a).1 = (L.location i b).1 := hs
  have ht : (L.location i a).2.val = (L.location i b).2.val := by
    unfold interval base at ha hb
    rcases lt_trichotomy (L.location i a).2.val (L.location i b).2.val with h | h | h
    · have := Nat.mul_le_mul_left (2 ^ i.1.val) (Nat.succ_le_of_lt h)
      rw [Nat.mul_succ] at this
      omega
    · exact h
    · have := Nat.mul_le_mul_left (2 ^ i.1.val) (Nat.succ_le_of_lt h)
      rw [Nat.mul_succ] at this
      omega
  exact (L.location i).injective (Sigma.ext hf ((Fin.heq_ext_iff (congrArg (P.lanes d _) hf)).mpr ht))

include h in
private theorem Pieces.logical (i : P.Endpoint k d) (a : B n) (t : ℕ)
    (hc : Intervals.covers (P.distribute x i a) t) :
    ∃ e : L.At i.1 × Bool, L.assigned hd x i a e ∧ L.interval e t ∧
      Intervals.covers ((x i.2.val).2 a).2 (t - L.base i.1 e) := by
  unfold Intervals.covers at hc
  obtain ⟨e, he⟩ := h.active i a (by omega)
  obtain ⟨h₁, h₂, _⟩ := h.shifted he
  rw [h₁, h₂] at hc
  have hlen : L.length e.1.val ≤ 2 ^ i.1.1.val := by
    have he : L.depth e.1.val = i.1.1.val := congrArg (fun j : P.Level k d => j.1.val) e.1.2.1
    rw [← he]
    exact L.fits _
  have hb := h.bound he
  refine ⟨e, he, ?_, ?_⟩
  · unfold interval; omega
  · unfold Intervals.covers; omega

include h in
theorem Pieces.runs : L.Runs (fun _ => n) (P.distribute x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i a
    cases (Nat.zero_le (P.distribute x i a).2.1.val).eq_or_lt with
    | inl hz => rw [← hz, add_zero]; exact (P.distribute x i a).1.isLt
    | inr hp =>
      obtain ⟨e, he⟩ := h.active _ _ hp
      obtain ⟨h₁, h₂, _⟩ := h.shifted he
      rw [h₁, h₂]
      have hlen := L.end_lt i.1 e
      rw [he.1] at hlen
      have hb := h.bound he
      change _ < 2 ^ (P.depth i.2.val + 1)
      omega
  · intro i a b t ha hb
    obtain ⟨e, h₁, h₂, h₃⟩ := h.logical _ _ _ ha
    obtain ⟨f, h₄, h₅, h₆⟩ := h.logical _ _ _ hb
    have := lane_eq (h₁.1.trans h₄.1.symm) h₂ h₅
    subst f
    exact h.apart _ _ _ _ (h₁.2.trans h₄.2.symm) h₃ h₆
  · intro i e b hb
    let t := L.vector i e
    have he : (L.place (L.pair e)).1 = t.2.val := rfl
    obtain ⟨a, h₁, h₂, h₃⟩ := h.live (L.pair e) ⟨b.val, hb⟩
    have ha : L.assigned hd x t a e := ⟨rfl, h₁⟩
    obtain ⟨hs, hl, hpos⟩ := h.shifted ha
    have ht : (L.offset i e b).val = b.val + L.base i e := L.offset_val _ _ _
    change Intervals.covers ((x t.2.val).2 a).2 b.val at h₂
    change ((x t.2.val).2 a).2.2.2.val + (b.val - ((x t.2.val).2 a).2.1.val) =
      (L.pointer e.1.val e.2 ⟨b.val, hb⟩).val at h₃
    change _ = _ + L.base i e at hs
    have hbnd : (L.pointer e.1.val e.2 ⟨b.val, hb⟩).val < 2 ^ P.localWidth k d t :=
      (L.pointer _ _ _).isLt.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
    rw [Nat.mod_eq_of_lt (show ((x t.2.val).2 a).2.2.2.val < 2 ^ P.localWidth k d t by omega)] at hpos
    refine ⟨a, ?_, ?_⟩
    · change Intervals.covers (P.distribute x t a) _
      unfold Intervals.covers at h₂ ⊢
      rw [hs, hl, ht]
      omega
    · change (P.distribute x t a).2.2.val + (_ - (P.distribute x t a).1.val) = _
      rw [hpos, ht, hs, Nat.add_sub_add_right]
      exact h₃
  · intro i e b hb v hcov
    obtain ⟨a, h₁, h₂, h₃⟩ := h.logical _ _ _ hcov
    have ht : (L.offset i e b).val = b.val + L.base i e := L.offset_val _ _ _
    have he : L.interval e (L.offset i e b).val := by
      unfold interval
      have := b.isLt
      omega
    have eq : a = e := lane_eq h₁.1 h₂ he
    subst a
    have hu := h.bound h₁
    unfold Intervals.covers at h₃
    change _ ∧ (L.offset i e b).val - L.base i e < _ at h₃
    change _ ≤ L.length e.1.val at hu
    omega

end Unification.OmegaNetworks.Assembly.Bank.Links
end

/-! # Forming short interval descriptions at every eligible level -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Bank

open Coloring
open scoped Classical
variable {A D : Format} (P : Bank A D) (k d w p n : ℕ)

abbrev copies := Fmt.pi (fun _ : P.Endpoint k d => Fragments.Input w p n)
def distributionCost :=
  4 * ((P.records w p n).width + 2 * (P.copies k d w p n).width) +
    Fintype.card (P.Endpoint k d) * (4 * (2 ^ max p n * (100 + (n + 4 * w + 2 * p + k + 2)) ^ 118))

theorem distribute_net {F : Type} [Field F] {u : ℕ} {L : Set (Table F)}
    (hu : 3 ≤ u) (hk : ∀ i, P.depth i ≤ k) :
    Map F u L (P.records w p n) (P.intervals k d (fun _ => n))
      P.distribute (P.distributionCost k d w p n) := by
  let X := P.records w p n
  let Y := P.copies k d w p n
  let f := fun (x : X.obj) (i : P.Endpoint k d) => x i.2.val
  have hc : Circuit F X Y f (X.width + 2 * Y.width) :=
    Circuit.project (fun v => ⟨v.1.2.val, v.2⟩) fun _ _ => rfl
  let b := n + 4 * w + 2 * p + k + 2
  have hd (i : P.Endpoint k d) : Map F u L (Fragments.Input w p n) (.vec n (Intervals.span (P.localWidth k d i)))
      (Fragments.runs i.1.1.val (P.localWidth k d i)) (4 * (2 ^ max p n * (100 + b) ^ 118)) := by
    obtain ⟨s, hs, ht⟩ := Fragments.cheap F (p := p) (n := n) (w := w) (b := b) i.1.1.val
      (P.localWidth k d i) (by unfold b; have := i.1.1.isLt; omega)
      (by unfold b localWidth; have := hk i.2.val; omega)
    exact (Map.circuit hu hs).mono (by omega)
  have he := ((Map.circuit (L := L) hu hc).comp (Map.family hd))
  simp only [Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul] at he
  exact he

end Unification.OmegaNetworks.Assembly.Bank
end

/-! The commands generated by the logical host layout agree with the physical plan. -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.PeerLayout
open Coloring
open scoped Classical

variable {m m' V V' k k' d p w : ℕ} {x : Payload m V k} {y : Payload m' V' k'}
  {L : Payload.Traffic x y d} {hd : d ≤ 2 ^ p} {v : (input m m' p w).obj}

local notation "bank" => P m V k m' V' k'
local notation "H" => host m V k m' V' k'
local notation "n" => max m m'
local notation "b" => bits k k'

theorem Fits.left (h : Fits L hd v) (a : B m) :
    L.links.FitsLengths (.inl (x.seat.write a)) hd (v.1.1.2 a) := by
  constructor
  · rintro ⟨e, _ | _⟩ he
    · have ha := x.seat.injective (Sum.inl.inj he)
      change (L.src e).1 = a at ha
      subst a
      exact h.send e
    · exact (Sum.inr_ne_inl he).elim
  · intro j hj
    obtain ⟨e, he, he'⟩ := h.all_send a j hj
    exact ⟨(e, false), congrArg (fun a => Sum.inl (x.seat.write a)) he, he'⟩

theorem Fits.right (h : Fits L hd v) (a : B m') :
    L.links.FitsLengths (.inr (y.seat.write a)) hd (v.1.2.2 a) := by
  constructor
  · rintro ⟨e, _ | _⟩ he
    · exact (Sum.inl_ne_inr he).elim
    · have ha := y.seat.injective (Sum.inr.inj he)
      change (L.dst e).1 = a at ha
      subst a
      exact h.receive e
  · intro j hj
    obtain ⟨e, he, he'⟩ := h.all_receive a j hj
    exact ⟨(e, true), congrArg (fun a => Sum.inr (y.seat.write a)) he, he'⟩

variable (i : (P m V k m' V' k').Level (max k k') d)

theorem Fits.source (h : Fits L hd v) (e : L.links.At i) :
    address n b false v.1.1 (post hd (L.src e.val)) =
      (bank).codePort i H hd (L.links.location i (e, false)) := by
  rw [L.links.codePort_of_fits i H hd (e, false) _ (h.left (L.src e.val).1)]
  simp only [address, post, Equiv.apply_symm_apply, assigned_slot _ _ _ _ _ h.from_size]
  rfl

theorem Fits.destination (h : Fits L hd v) (e : L.links.At i) :
    address n b true v.1.2 (post hd (L.dst e.val)) =
      (bank).codePort i H hd (L.links.location i (e, true)) := by
  rw [L.links.codePort_of_fits i H hd (e, true) _ (h.right (L.dst e.val).1)]
  simp only [address, post, Equiv.apply_symm_apply, assigned_slot _ _ _ _ _ h.to_size]
  rfl

theorem Fits.active (h : Fits L hd v) (a : B (m + p)) :
    PeerLayout.active i.1.val v.1.1 a = true ↔ ∃ e : L.links.At i, post hd (L.src e.val) = a := by
  simp only [PeerLayout.active, enabled, decide_eq_true_eq]
  constructor
  · rintro ⟨hp, he⟩
    obtain ⟨e, he₁, he₂⟩ := h.all_send _ _ hp
    have eq : post hd (L.src e) = a := (Match.rowIndex m p).symm_apply_eq.mpr (Prod.ext he₁ he₂)
    rw [← he₁, ← he₂, h.send] at hp he
    exact ⟨⟨e, Subtype.ext (Fin.ext he), hp⟩, eq⟩
  · rintro ⟨e, rfl⟩
    simp only [post, Equiv.apply_symm_apply]
    rw [h.send e.val]
    exact ⟨e.2.2, congrArg (fun i : (bank).Level (max k k') d => i.1.val) e.2.1⟩

private theorem Fits.rows_at (h : Fits L hd v) (e : L.links.At i) (z : B 1) :
    rows n b i.1.val v ((Match.rowIndex (m + p) 1).symm (post hd (L.src e.val), z)) =
      L.links.descriptor i H hd (e, decide (z ≠ 0)) := by
  have ha := (h.active i _).mpr ⟨e, rfl⟩
  simp only [rows, Equiv.apply_symm_apply, ha, h.peer e.val e.2.2, h.source i e, h.destination i e]
  by_cases hz : z = 0 <;> simp [hz, Bank.Links.descriptor, Bank.Links.opposite]

theorem Fits.correct (h : Fits L hd v) : control hd v = L.links.plan.control.2.1 := by
  funext i
  apply L.links.decoded
  · intro j hj
    let u := Match.rowIndex (m + p) 1 j
    obtain ⟨e, he⟩ := (h.active i u.1).mp hj
    have eq : (Match.rowIndex (m + p) 1).symm (post hd (L.src e.val), u.2) = j :=
      (Match.rowIndex (m + p) 1).symm_apply_eq.mpr (Prod.ext he rfl)
    exact ⟨(e, decide (u.2 ≠ 0)), eq ▸ h.rows_at i e u.2⟩
  · rintro ⟨e, _|_⟩
    · exact ⟨_, h.rows_at i e 0⟩
    · exact ⟨_, h.rows_at i e 1⟩

end Unification.OmegaNetworks.Assembly.PeerLayout
end

/-!
# Packing transfer metadata from logical hosts

Each record travels with its host's extent. Empty physical slots
receive zero lengths and empty fragments. The original peer grid
is available unchanged after packing.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Payload
open Coloring Transcript

abbrev Script (m m' p w n : ℕ) :=
  Format.pair (PeerLayout.input m m' p w)
    (.pair (.vec m (.vec n (Fragments.Entry w p))) (.vec m' (.vec n (Fragments.Entry w p))))

namespace Script
variable {m V k m' V' k' d p w n : ℕ}

abbrev item (w p n : ℕ) := Format.pair (Fragments.Input w p n) (.addr w)
abbrev Out (m V k m' V' k' p w n : ℕ) :=
  Format.pair ((payloadBank m V k m' V' k').records w p n)
    (.pair (PeerLayout.input m m' p w) (Lengths m' V' k'))

def empty (w p n : ℕ) : (Fragments.Input w p n).obj :=
  (fun _ => 0, fun _ => (0, 0, 0, 0))

def pad (w p n : ℕ) : (item w p n).obj := (empty w p n, 0)

def left (v : (Script m m' p w n).obj) : (Redistribute.input m w (item w p n)).obj :=
  (v.1.1.1.1, fun i => ((v.1.1.1.2 i, v.2.1 i), v.1.1.1.1 i))

def right (v : (Script m m' p w n).obj) : (Redistribute.input m' w (item w p n)).obj :=
  (v.1.1.2.1, fun i => ((v.1.1.2.2 i, v.2.2 i), v.1.1.2.1 i))

def pack (v : (Script m m' p w n).obj) : (Out m V k m' V' k' p w n).obj :=
  let l := Redistribute.eval (V := V) (k := k) _ (pad w p n) (left v)
  let r := Redistribute.eval (V := V') (k := k') _ (pad w p n) (right v)
  (Sum.elim (fun i => (l i).1) (fun i => (r i).1), v.1, fun i => Intervals.shrink (k' + 1) (r i).2)

variable {x : Payload m V k} {y : Payload m' V' k'} {M : Traffic x y d}
    {hd : d ≤ 2 ^ p} {v : (Script m m' p w n).obj} (h : PeerLayout.Fits M hd v.1)

local notation "packed" => pack (V := V) (k := k) (V' := V') (k' := k') v

include h

theorem source (i : B m) : (packed).1 (.inl (x.seat.write i)) = (v.1.1.1.2 i, v.2.1 i) := by
  have he := congrFun (Redistribute.correct x _ (pad w p n) (left v) h.from_size) (x.seat.write i)
  rw [(x.seat.valid _ _).mpr rfl] at he
  exact congrArg Prod.fst he

theorem destination (i : B m') : (packed).1 (.inr (y.seat.write i)) = (v.1.1.2.2 i, v.2.2 i) := by
  have he := congrFun (Redistribute.correct y _ (pad w p n) (right v) h.to_size) (y.seat.write i)
  rw [(y.seat.valid _ _).mpr rfl] at he
  exact congrArg Prod.fst he

theorem empty_source (s : Slot (2 ^ m) V k) (hs : x.seat.read s = none) :
    (packed).1 (.inl s) = empty w p n := by
  have he := congrFun (Redistribute.correct x _ (pad w p n) (left v) h.from_size) s
  rw [hs] at he
  exact congrArg Prod.fst he

theorem empty_destination (s : Slot (2 ^ m') V' k') (hs : y.seat.read s = none) :
    (packed).1 (.inr s) = empty w p n := by
  have he := congrFun (Redistribute.correct y _ (pad w p n) (right v) h.to_size) s
  rw [hs] at he
  exact congrArg Prod.fst he

theorem lengths : (packed).2.2 = y.lengths := by
  funext s
  have he := congrFun (Redistribute.correct y _ (pad w p n) (right v) h.to_size) s
  apply Fin.ext
  change (Redistribute.eval _ (pad w p n) (right v) s).2.val % 2 ^ (k' + 1) = y.used s
  rw [he, used]
  cases hr : y.seat.read s with
  | none => simp [pad]
  | some i =>
    change (v.1.1.2.1 i).val % 2 ^ (k' + 1) = y.length i
    rw [h.to_size, Nat.mod_eq_of_lt ((y.longest i).trans_lt (Nat.pow_lt_pow_right (by decide) (by omega)))]

theorem fits (s : (payloadBank m V k m' V' k').Slot) :
    M.links.FitsLengths s hd ((packed).1 s).1 := by
  have absent (s : (payloadBank m V k m' V' k').Slot)
      (ha : ∀ a, (M.links.place a).1 ≠ s) : M.links.FitsLengths s hd (empty w p n).1 :=
    ⟨fun a h => (ha a h).elim, fun _ h => (Nat.lt_irrefl _ h).elim⟩
  rcases s with s|s
  · cases he : x.seat.read s with
    | some i => rw [(x.seat.valid _ _).mp he, source h i]; exact h.left i
    | none =>
      rw [empty_source h s he]
      apply absent
      rintro ⟨e, _|_⟩ he'
      · have hh := (x.seat.valid s (M.src e).1).mpr (Sum.inl.inj he').symm
        rw [he] at hh
        contradiction
      · exact Sum.inr_ne_inl he'
  · cases he : y.seat.read s with
    | some i => rw [(y.seat.valid _ _).mp he, destination h i]; exact h.right i
    | none =>
      rw [empty_destination h s he]
      apply absent
      rintro ⟨e, _|_⟩ he'
      · exact Sum.inl_ne_inr he'
      · have hh := (y.seat.valid s (M.dst e).1).mpr (Sum.inr.inj he').symm
        rw [he] at hh
        contradiction

end Script
end Unification.OmegaNetworks.Assembly.Payload
end

/-! Form both directions of each active peer descriptor. -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.PeerLayout
open Coloring
variable (F : Type) [Field F] {m m' a b p w n t : ℕ}

theorem input_bound (hm : m + p ≤ n) (hm' : m' + p ≤ n) (hw : w ≤ t) (hn : n ≤ t) :
    (input m m' p w).width ≤ 2 ^ n * (100 + t) ^ 3 := by
  let C := 2 ^ n * (100 + t) ^ 2
  have h (k : ℕ) (hk : k + p ≤ n) : (lengths k p w).width ≤ C :=
    (lengths_bound hw).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hk))
  have h₁ : (Column (m + p) (m' + p)).width ≤ C :=
    (Peers.bound_vec _ (by simpa using hm'.trans hn) hm).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by omega) (by decide)))
  have h₂ : C * 3 ≤ 2 ^ n * (100 + t) ^ 3 := calc
    _ ≤ C * (100 + t) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by unfold C; rw [mul_assoc, ← pow_succ]
  unfold input
  rw [Format.width_pair, Format.width_pair]
  exact (Nat.add_le_add (Nat.add_le_add (h m hm) (h m' hm')) h₁).trans (by omega)

private def turn {R : Format} (side : B 1) (x : (Peers.desc R).obj) : (Peers.desc R).obj :=
  (x.1, if side = 0 then x.2 else (x.2.2, x.2.1))

private theorem cheap_turn (R : Format) (side : B 1) (hr : (Peers.desc R).width ≤ t) :
    Cheap F 0 t (Peers.desc R) (Peers.desc R) (turn side) 6 := by
  have x := Cheap.id F (show (Peers.desc R).width ≤ 2 ^ 0 * (100 + t) ^ 1 by simp only [pow_zero, pow_one, one_mul]; omega)
  by_cases h : side = 0
  · rw [show turn (R := R) side = id by funext x; simp [turn, h]]
    exact x.mono (by decide)
  · rw [show turn (R := R) side = fun x => (x.1, (x.2.2, x.2.1)) by funext x; simp [turn, h]]
    exact x.fst.pair (x.snd.snd.pair x.snd.fst)

private def straight (a b l : ℕ) (x : (input m m' p w).obj) (i : B (m + p)) :
    (Peers.desc (keyFmt a b p)).obj :=
  (active l x.1.1 i, address a b false x.1.1 i, address a b true x.1.2 (x.2 i))

private theorem cheap_straight (hm : m + p ≤ n) (hm' : m' + p ≤ n)
    (h : n + w + a + b + 1 ≤ t) (ht : (Peers.desc (keyFmt a b p)).width ≤ t) (l : ℕ) :
    Cheap F n t (input m m' p w) (.vec (m + p) (Peers.desc (keyFmt a b p))) (straight a b l) 130 := by
  have hw : w ≤ t := by omega
  have hn : n ≤ t := by omega
  let K := keyFmt a b p
  have hK : K.width ≤ t := by change (Peers.desc K).width ≤ t at ht; simp only [Peers.desc, Format.width_pair] at ht; omega
  have x := Cheap.id F (input_bound hm hm' hw hn)
  have old := x.fst.fst
  have flag := old.comp (Peers.lift F (cheap_active F l hw (m := m) (p := p)) hm)
  have a₁ := cheap_address F false (show m + p + w + a + b + 1 ≤ t by omega)
  have a₂ := cheap_address F true (show m' + p + w + a + b + 1 ≤ t by omega)
  have src := old.comp (Peers.lift F a₁ hm)
  have dst := x.fst.snd.comp (Peers.lift F a₂ hm')
  have remote := (dst.pair x.snd).comp (Peers.read F K hK hm' hm hn)
  have hay : Format.bit.width + (Format.pair K K).width ≤ (100 + t) ^ 2 :=
    (by rw [← Format.width_pair]; exact ht.trans (by ring_nf; omega))
  have hk' : K.width + K.width ≤ (100 + t) ^ 2 := by rw [Format.width_pair] at hay; omega
  have pair := (src.pair remote).comp (Peers.zipper F _ hm K K hk')
  have res := (flag.pair pair).comp (Peers.zipper F _ hm .bit (.pair K K) hay)
  exact res.mono (by decide)

theorem cheap_rows (hm : m + p + 1 ≤ n) (hm' : m' + p ≤ n)
    (h : n + w + a + b + 1 ≤ t) (ht : (Peers.desc (keyFmt a b p)).width ≤ t) (l : ℕ) :
    Cheap F n t (input m m' p w) (.vec (m + p + 1) (Peers.desc (keyFmt a b p))) (rows a b l) 132 := by
  have hh : m + p ≤ n := by omega
  have prep := cheap_straight F hh hm' h ht l
  let z := Match.rowIndex (m + p) 1
  have spread := Peers.reindex F (Peers.desc (keyFmt a b p)) ht hh hm (fun i => (z i).1)
  have tw := Cheap.map _ (fun i : B (m + p + 1) => cheap_turn F (keyFmt a b p) (z i).2 ht)
  have finish := Peers.lift F tw hm
  have done := (prep.comp spread).comp finish
  exact done.mono (by decide)

end Unification.OmegaNetworks.Assembly.PeerLayout
end

/-!
# Global peer commands from host extents and contact lengths

The two host banks can have different sizes. The table height uses
only the logarithm of the number of dyadic levels.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.PeerLayout

open Coloring
open scoped Classical
variable {m V k m' V' k' d p w : ℕ}

def height (m k m' k' p : ℕ) := max m m' + bits k k' + p + 2
def size (m k m' k' p w : ℕ) :=
  let n := height m k m' k' p
  16 * (max k k' + 2) * (2 ^ n * (101 + 5 * n + w) ^ 134)

theorem count_bound (hd : d ≤ 2 ^ p) (i : (P m V k m' V' k').Level (max k k') d) :
    (P m V k m' V' k').count _ d i ≤ height m k m' k' p := by
  let K := keyFmt (max m m') (bits k k') p
  let e := ((P m V k m' V' k').codePort i (host _ _ _ _ _ _) hd).trans K.serial.toEmbedding
  have h := Fintype.card_le_of_injective e e.injective
  rw [Fintype.card_fin] at h
  have he : height m k m' k' p = K.width + 1 := by simp [K, height, keyFmt, Bank.pairCode, hostFmt]; omega
  unfold Bank.count
  apply Nat.clog_le_of_le_pow
  rw [he, pow_succ]
  have := Nat.two_pow_pos K.width
  omega

private theorem level_cost (F : Type) [Field F] (hd : d ≤ 2 ^ p)
    (i : (P m V k m' V' k').Level (max k k') d) :
    let n := height m k m' k' p
    Cheap F n (1 + 5 * n + w) (input m m' p w) (Perm ((P m V k m' V' k').count _ d i))
      (fun x => control (V := V) (k := k) (V' := V') (k' := k') hd x i) 134 := by
  intro n
  let t := 1 + 5 * n + w
  let K := keyFmt (max m m') (bits k k') p
  let q := (P m V k m' V' k').count _ d i
  have hK : K.width ≤ n := by simp [K, keyFmt, Bank.pairCode, hostFmt, n, height]; omega
  have hq : q ≤ n := count_bound hd i
  have h₁ : m + p + 1 ≤ n := by unfold n height; omega
  have h₂ : m' + p ≤ n := by unfold n height; omega
  have h₃ : n + w + max m m' + bits k k' + 1 ≤ t := by unfold t n height; omega
  have h₄ : (Peers.desc K).width ≤ t := by simp only [Peers.desc, Format.width_pair]; change 1 + (K.width + K.width) ≤ _; omega
  have gen := cheap_rows F h₁ h₂ h₃ h₄ i.1.val
  have hn : Peers.height (m + p + 1) q K ≤ n := max_le h₁ (max_le hq hK)
  have ht : Peers.width (m + p + 1) q K ≤ t := by unfold Peers.width; omega
  let tab := (P m V k m' V' k').portTable i (host _ _ _ _ _ _) hd
  have dec := (Peers.lift F (Peers.cheap_decode F (m + p + 1) K tab) hn).widen ht
  exact (gen.comp dec).mono (by decide)

private theorem broadcast {F I : Type} [Field F] [Fintype I] {u : ℕ} {L : Set (Table F)}
    (hu : 3 ≤ u) (A : Format) (X : I → Format) (f : A.obj → (Fmt.pi X).obj) (J C : ℕ)
    (hI : Fintype.card I ≤ J + 1) (hA : A.width ≤ C)
    (hslot : ∀ i : I, Map F u L A (X i) (fun x => f x i) (4 * C)) :
    Map F u L A (Fmt.pi X) f (16 * (J + 2) * C) := by
  let R := Fmt.pi (fun _ : I => A)
  have hc := Map.family hslot
  have copy : Circuit F A R (fun x _ => x) (A.width + 2 * R.width) :=
    Circuit.project (A := A) (D := R) (fun v => v.2) (fun _ _ => rfl)
  have h := ((Map.circuit (L := L) hu copy).comp hc)
  have hR : R.width ≤ (J + 1) * C := by
    simp only [R, Fmt.width_pi, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    exact Nat.mul_le_mul hI hA
  refine h.mono ?_
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  linarith only [hR, hA, Nat.mul_le_mul_right C hI, Nat.zero_le (J * C), Nat.zero_le C]

theorem realize {F : Type} [Field F] {u : ℕ} {L : Set (Table F)} (hu : 3 ≤ u) (hd : d ≤ 2 ^ p) :
    Map F u L (input m m' p w) (S m V k m' V' k' d).peers (control hd) (size m k m' k' p w) := by
  let n := height m k m' k' p
  let t := 1 + 5 * n + w
  let C := 2 ^ n * (100 + t) ^ 134
  let A := input m m' p w
  let Z := S m V k m' V' k' d
  let I := Z.Levels
  have hslot (i : I) : Map F u L A (Perm (Z.count i))
      (fun x => control (V := V) (k := k) (V' := V') (k' := k') hd x i) (4 * C) := by
    obtain ⟨r, hr, hb⟩ := level_cost F hd i (w := w)
    change _ + _ + r ≤ C at hb
    have H := Map.circuit (L := L) hu hr
    have ht : r ≤ C := (Nat.le_add_left _ _).trans hb
    exact H.mono (Nat.mul_le_mul_left 4 ht)
  have hI : Fintype.card I ≤ max k k' + 1 := by
    let f : Z.Levels → Fin (max k k' + 1) := fun i => i.1
    have hf : Function.Injective f := Subtype.val_injective
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf
  have hA : A.width ≤ C := by
    unfold A C
    refine (input_bound (n := n) (t := t) (by unfold n height; omega)
      (by unfold n height; omega) (by unfold t; omega) (by unfold t; omega)).trans ?_
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))
  have he : size m k m' k' p w = 16 * (max k k' + 2) * C := by
    unfold size
    dsimp only
    rw [show 101 + 5 * height m k m' k' p + w = 100 + t by unfold t n; omega]
  rw [he]
  have done := broadcast (F := F) (L := L) hu A (fun i : I => Perm (Z.count i))
    (control (m := m) (m' := m') (V := V) (k := k) (V' := V') (k' := k') (w := w) hd) (max k k') C hI hA hslot
  dsimp only [I, Z, A] at done
  unfold Channels.peers
  exact done

/-- Polynomial overhead above the number of padded contacts. -/
theorem size_le {t : ℕ} (hm : max m m' ≤ t) (hk : max k k' ≤ t)
    (hp : p ≤ t) (hw : w ≤ t) :
    size m k m' k' p w ≤ 2 ^ (max m m' + p) * (100 + t) ^ 274 := by
  let n := height m k m' k' p
  let a := 100 + t
  have hb : 2 ^ bits k k' ≤ 2 * (max k k' + 1) := Transcript.pow_clog_le_twice (by omega)
  have hc := Nat.lt_two_pow_self (n := bits k k')
  have hn : n ≤ 4 * t + 4 := by unfold n height; omega
  have hu : 101 + 5 * n + w ≤ a ^ 2 := by unfold a; ring_nf; omega
  have hv : 16 * (max k k' + 2) ≤ a ^ 2 := by unfold a; ring_nf; omega
  have ha : 2 ^ (bits k k' + 2) ≤ a ^ 4 := by
    have hh : 2 ^ bits k k' * 4 ≤ a ^ 2 := by unfold a; ring_nf; omega
    rw [pow_add]
    exact hh.trans (Nat.pow_le_pow_right (by omega) (by decide))
  have he : 2 ^ n = 2 ^ (max m m' + p) * 2 ^ (bits k k' + 2) := by
    rw [← pow_add]; congr 1; unfold n height; omega
  change 16 * (max k k' + 2) * (2 ^ n * (101 + 5 * n + w) ^ 134) ≤ _
  rw [he]
  calc
    _ ≤ a ^ 2 * ((2 ^ (max m m' + p) * a ^ 4) * (a ^ 2) ^ 134) :=
      Nat.mul_le_mul hv (Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) (Nat.pow_le_pow_left hu 134))
    _ = _ := by rw [← pow_mul, mul_assoc _ (a ^ 4), mul_left_comm, ← pow_add, ← pow_add]

end Unification.OmegaNetworks.Assembly.PeerLayout
end

/-!
# Compiling a payload transfer

The global list has one entry per contact. Locally the address
stream is supplied as disjoint intervals, without a global
address for each transmitted bit.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Payload.Script

open Coloring PeerLayout
open scoped Classical
variable {m V k m' V' k' d p w n : ℕ} (hd : d ≤ 2 ^ p)

private def prepare : (Out m V k m' V' k' p w n).obj →
    ((S m V k m' V' k' d).shortControl (fun _ => n)).obj :=
  Prod.map (P m V k m' V' k').distribute (Prod.map (PeerLayout.control hd) mask)

def command : (Out m V k m' V' k' p w n).obj → (S m V k m' V' k' d).control.obj :=
  (S m V k m' V' k' d).expandControl (fun _ => n) (fun _ => id)
    ((P m V k m' V' k').sentinel (max k k') d) ∘ prepare hd

private def setupCost (m V k m' V' k' d p w n : ℕ) :=
  (P m V k m' V' k').distributionCost (max k k') d w p n +
    (PeerLayout.size m k m' k' p w + 8000 * (k' + 2) * (Fmt.payload m' V' k').width)

def commandCost (m V k m' V' k' d p w n : ℕ) :=
  setupCost m V k m' V' k' d p w n + (S m V k m' V' k' d).expandCost (fun _ => n)

private theorem setup_net {F : Type} [Field F] {u : ℕ} {L : Set (Table F)} (hu : 3 ≤ u) :
    Map F u L (Out m V k m' V' k' p w n) ((S m V k m' V' k' d).shortControl (fun _ => n))
      (prepare hd) (setupCost m V k m' V' k' d p w n) := by
  let b := P m V k m' V' k'
  have hk (i : b.Slot) : b.depth i ≤ max k k' := by
    rcases i with i | i
    · exact (Nat.lt_succ_iff.mp i.1.isLt).trans (le_max_left _ _)
    · exact (Nat.lt_succ_iff.mp i.1.isLt).trans (le_max_right _ _)
  have ha := b.distribute_net (max k k') d w p n (F := F) (L := L) hu hk
  have hp := PeerLayout.realize (F := F) (L := L) (m := m) (m' := m') (V := V) (V' := V')
    (k := k) (k' := k') (w := w) hu hd
  have hm := mask_net (F := F) (L := L) (m := m') (V := V') (k := k') hu
  have h := ha.par (hp.par hm)
  intro a b i j
  exact h a b i j

theorem command_net {F : Type} [Field F] {u : ℕ} {L : Set (Table F)} (hu : 3 ≤ u) :
    Map F u L (Out m V k m' V' k' p w n) (S m V k m' V' k' d).control
      (command hd) (commandCost m V k m' V' k' d p w n) := by
  have h := setup_net (m := m) (m' := m') (V := V) (V' := V') (k := k) (k' := k')
    (w := w) (n := n) hd (F := F) (L := L) hu
  have he := (S m V k m' V' k' d).expand_control (fun _ => n) (F := F) (L := L) hu
    (fun _ => id) ((P m V k m' V' k').sentinel (max k k') d)
  exact h.comp he

variable {x : Payload m V k} {y : Payload m' V' k'} (M : Traffic x y d)

theorem represents {q : (Script m m' p w n).obj} (hq : PeerLayout.Fits M hd q.1)
    (h : M.links.Pieces hd (pack q).1) : M.links.Represents (command hd (pack q)) := by
  have hm : mask (pack (V := V) (k := k) (V' := V') (k' := k') q).2.2 = M.links.pad := by
    rw [Script.lengths hq]
    exact funext y.mask_eq
  have he : prepare hd (pack q) = ((P m V k m' V' k').distribute (pack q).1, M.links.plan.control.2) :=
    Prod.ext rfl (Prod.ext hq.correct hm)
  rw [command, Function.comp_apply, he]
  exact Bank.Links.Runs.represents (fun _ => n) M.links _ h.runs

end Unification.OmegaNetworks.Assembly.Payload.Script
end

/-! Two independent host redistributions and fixed reindexings of the metadata. -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Payload.Script
open Coloring Transcript

abbrev first (m m' p w n : ℕ) :=
  Format.pair (.pair (Redistribute.input m w (item w p n)) (Redistribute.input m' w (item w p n)))
    (PeerLayout.input m m' p w)

abbrev moved (m V k m' V' k' p w n : ℕ) :=
  Format.pair (.pair (Redistribute.output m V k (item w p n)) (Redistribute.output m' V' k' (item w p n)))
    (PeerLayout.input m m' p w)

abbrev staged (m V k m' V' k' p w n : ℕ) :=
  Format.pair ((payloadBank m V k m' V' k').records w p n)
    (.pair (PeerLayout.input m m' p w) (Fmt.pi (fun _ : Slot (2 ^ m') V' k' => .addr w)))

variable {F : Type} [Field F] {m V k m' V' k' p w n : ℕ}

private def firstPin : (first m m' p w n).pins → (Script m m' p w n).pins
  | .inr j => .inl j
  | .inl (.inl (.inl j)) => .inl (.inl (.inl (.inl j)))
  | .inl (.inl (.inr (i, .inl (.inl j)))) => .inl (.inl (.inl (.inr (i, j))))
  | .inl (.inl (.inr (i, .inl (.inr j)))) => .inr (.inl (i, j))
  | .inl (.inl (.inr (i, .inr j))) => .inl (.inl (.inl (.inl (i, j))))
  | .inl (.inr (.inl j)) => .inl (.inl (.inr (.inl j)))
  | .inl (.inr (.inr (i, .inl (.inl j)))) => .inl (.inl (.inr (.inr (i, j))))
  | .inl (.inr (.inr (i, .inl (.inr j)))) => .inr (.inr (i, j))
  | .inl (.inr (.inr (i, .inr j))) => .inl (.inl (.inr (.inl (i, j))))

private theorem first_net :
    Circuit F (Script m m' p w n) (first m m' p w n) (fun x => ((left x, right x), x.1))
      ((Script m m' p w n).width + 2 * (first m m' p w n).width) := by
  apply Circuit.project firstPin
  rintro x (((j | ⟨i, (t|t)|t⟩) | (j | ⟨i, (t|t)|t⟩)) | j) <;> rfl

private def stage (x : (moved m V k m' V' k' p w n).obj) :
    (staged m V k m' V' k' p w n).obj :=
  (Sum.elim (fun i => (x.1.1 i).1) (fun i => (x.1.2 i).1), x.2, fun i => (x.1.2 i).2)

private def stagePin : (staged m V k m' V' k' p w n).pins → (moved m V k m' V' k' p w n).pins
  | .inl ⟨.inl s, j⟩ => .inl (.inl ⟨s, .inl j⟩)
  | .inl ⟨.inr s, j⟩ => .inl (.inr ⟨s, .inl j⟩)
  | .inr (.inl j) => .inr j
  | .inr (.inr ⟨s, j⟩) => .inl (.inr ⟨s, .inr j⟩)

private theorem stage_net :
    Circuit F (moved m V k m' V' k' p w n) (staged m V k m' V' k' p w n) stage
      ((moved m V k m' V' k' p w n).width + 2 * (staged m V k m' V' k' p w n).width) := by
  apply Circuit.project stagePin
  rintro x (⟨s|s, j⟩|j|⟨s, j⟩) <;> rfl

variable {u v c c' : ℕ} {L : Set (Table F)}

def rawCost (m V k m' V' k' p w n v c c' : ℕ) :=
  4 * ((Script m m' p w n).width + 2 * (first m m' p w n).width) +
  (Redistribute.cost m k w v c + Redistribute.cost m' k' w v c' + 4 * (PeerLayout.input m m' p w).width) +
  4 * ((moved m V k m' V' k' p w n).width + 2 * (staged m V k m' V' k' p w n).width) +
  (4 * ((payloadBank m V k m' V' k').records w p n).width +
    (4 * (PeerLayout.input m m' p w).width + Fintype.card (Slot (2 ^ m') V' k') * (4 * (100 + (w + k' + 1)) ^ 2)))

theorem build (hu : 3 ≤ u) (ht : Radix.Tag F m v c) (ht' : Radix.Tag F m' v c')
    (ha : (item w p n).width ≤ v) :
    Map F u L (Script m m' p w n) (Out m V k m' V' k' p w n) pack (rawCost m V k m' V' k' p w n v c c') := by
  let mid := PeerLayout.input m m' p w
  have peer := Map.circuit (L := L) hu (Circuit.id F mid)
  have entries := Map.circuit (L := L) hu (Circuit.id F ((payloadBank m V k m' V' k').records w p n))
  obtain ⟨r, hr, hb⟩ := Intervals.cheap_shrink F (show w ≤ w + k' + 1 by omega) (show k' + 1 ≤ w + k' + 1 by omega)
  have hs := (Map.circuit (L := L) hu hr).mono (n := 4 * (100 + (w + k' + 1)) ^ 2) (by omega)
  have hall := Map.family (fun _ : Slot (2 ^ m') V' k' => hs)
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hall
  have r₁ := Redistribute.realize (L := L) (V := V) (k := k) (w := w) hu ht _ ha (pad w p n)
  have r₂ := Redistribute.realize (L := L) (V := V') (k := k') (w := w) hu ht' _ ha (pad w p n)
  have pre := Map.circuit (L := L) hu (first_net (F := F) (m := m) (m' := m') (p := p) (w := w) (n := n))
  have rows := pre.comp ((r₁.par r₂).par peer)
  have after := rows.comp (Map.circuit hu stage_net)
  have result := after.comp (entries.par (peer.par hall))
  exact result

end Unification.OmegaNetworks.Assembly.Payload.Script
end
