-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local network namespace and list estimates.
import Unification.OmegaNetworks.HardFrame
import Unification.OmegaNetworks.HardPad
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Log
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Relation

section
/-!
# Numbering within capacity buckets

The decoder at a bucket first range-checks the index, then reads
the entry at that rank in the ordered list for the bucket.
-/

namespace Unification.OmegaNetworks.Transcript.Selector

variable {I A C : Type}

def domain (S : Selector I C) (e : A ≃ I) : Selector A C where
  write a := S.write (e a)
  read c := (S.read c).map e.symm
  valid c a := by
    rw [Option.map_eq_some_iff]
    simp only [e.symm_apply_eq, exists_eq_right, S.valid]

def fiber {C : A → Type} (k : I → A) (S : ∀ a, Selector {i // k i = a} (C a)) :
    Selector I (Σ a, C a) where
  write i := ⟨k i, (S (k i)).write ⟨i, rfl⟩⟩
  read a := ((S a.1).read a.2).map Subtype.val
  valid a i := by
    rcases a with ⟨a, c⟩
    constructor
    · intro he
      obtain ⟨⟨j, hj⟩, hc, rfl⟩ := Option.map_eq_some_iff.mp he
      change k j = a at hj
      subst a
      exact congrArg (Sigma.mk (k j)) (((S _).valid _ _).mp hc)
    · intro he
      cases he
      rw [((S _).valid _ _).mpr rfl]
      rfl

noncomputable section
open scoped Classical
variable {P V k : ℕ} [Fintype I] [LinearOrder I]

/-- A deterministic ordinal per bucket. -/
def ranked {n : ℕ} (h : Fintype.card I ≤ n) : Selector I (Fin n) :=
  (ordinal _ _ h).domain (Fintype.orderIsoFinOfCardEq I rfl).symm.toEquiv

private def level (f : I → ℕ) (hk : ∀ i, f i ≤ 2 ^ k) (i : I) : Fin (k + 1) :=
  ⟨Nat.clog 2 (f i), Nat.lt_succ_of_le (Nat.clog_le_of_le_pow (hk i))⟩

omit [LinearOrder I] in
private theorem fits (f : I → ℕ) (hp : ∀ i, 0 < f i) (hn : Fintype.card I ≤ P)
    (hs : ∑ i, f i ≤ V) (hk : ∀ i, f i ≤ 2 ^ k) (b : Fin (k + 1)) :
    Fintype.card {i // level f hk i = b} ≤ seats P V b.val := by
  rw [Fintype.card_subtype]
  let S := Finset.univ.filter (fun i => level f hk i = b)
  have hb (i : I) (hi : i ∈ S) : 2 ^ b.val ≤ 2 * f i := by
    have he := congrArg Fin.val (Finset.mem_filter.mp hi).2
    rw [← he]
    exact pow_clog_le_twice (hp i)
  refine le_min ((Finset.card_le_univ _).trans hn) ((Nat.le_div_iff_mul_le (by positivity)).mpr ?_)
  calc
    S.card * 2 ^ b.val = ∑ _ ∈ S, 2 ^ b.val := by simp
    _ ≤ ∑ i ∈ S, 2 * f i := Finset.sum_le_sum hb
    _ ≤ ∑ i, 2 * f i := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ ≤ 2 * V := by rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left _ hs

def packed (f : I → ℕ) (hp : ∀ i, 0 < f i) (hn : Fintype.card I ≤ P)
    (hs : ∑ i, f i ≤ V) (hk : ∀ i, f i ≤ 2 ^ k) : Selector I (Slot P V k) :=
  fiber (level f hk) (fun b => ranked (fits f hp hn hs hk b))

theorem packed_size (f : I → ℕ) (hp : ∀ i, 0 < f i) (hn : Fintype.card I ≤ P)
    (hs : ∑ i, f i ≤ V) (hk : ∀ i, f i ≤ 2 ^ k) (i : I) :
    f i ≤ capacity ((packed f hp hn hs hk).write i) :=
  Nat.le_pow_clog (by decide) _

end
end Unification.OmegaNetworks.Transcript.Selector
end

section
/-!
# Named chains of equalities

Each free bit has a distinguished root. All positions must be connected
to their named source and no equality may connect different names.
Redundant checks and changes of edge orientation are harmless.
-/

namespace Unification.OmegaNetworks.Transcript

variable {X E T : Type}

structure Copies (X E T : Type) where
  link : X ⊕ T → X ⊕ T → Prop
  root : E → T
  origin : T → X ⊕ E
  root_name : ∀ i, origin (root i) = .inr i
  compatible : ∀ a b, link a b → Sum.elim Sum.inl origin a = Sum.elim Sum.inl origin b
  reaches : ∀ i, Relation.EqvGen link (.inr i) (Sum.map id root (origin i))

namespace Copies
variable (C : Copies X E T) (x : X → Bool)

def source := Sum.elim Sum.inl C.origin

def assign (b : E → Bool) : T → Bool := Sum.elim x b ∘ C.origin

def Agrees (t : T → Bool) : Prop := ∀ a b, C.link a b → Sum.elim x t a = Sum.elim x t b

theorem assign_root (b : E → Bool) : C.assign x b ∘ C.root = b := by
  funext i
  simp [assign, C.root_name]

theorem read (b : E → Bool) (a : X ⊕ T) :
    Sum.elim x (C.assign x b) a = Sum.elim x b (C.source a) := by
  cases a <;> rfl

theorem agrees_assign (b : E → Bool) : C.Agrees x (C.assign x b) := by
  intro i j he
  rw [C.read, C.read, show C.source i = C.source j from C.compatible _ _ he]

theorem determines {t : T → Bool} (h : C.Agrees x t) : t = C.assign x (t ∘ C.root) := by
  have he (i j : X ⊕ T) (hij : Relation.EqvGen C.link i j) : Sum.elim x t i = Sum.elim x t j := by
    induction hij with
    | refl => rfl
    | rel a b hab => exact h a b hab
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  funext i
  have hi := he _ _ (C.reaches i)
  unfold assign Function.comp
  cases ha : C.origin i <;> simpa only [ha, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr, id_eq] using hi

def assignments : (E → Bool) ≃ {t // C.Agrees x t} where
  toFun b := ⟨C.assign x b, C.agrees_assign x b⟩
  invFun t := t.val ∘ C.root
  left_inv b := C.assign_root x b
  right_inv t := Subtype.ext (C.determines x t.2).symm

noncomputable section
open scoped Classical

/-- Internal summation over physical tape bits is exactly summation
over the independent roots. -/
theorem contract [Fintype E] [Fintype T] {F : Type} [AddCommMonoid F] (f : (T → Bool) → F) :
    (∑ t, if C.Agrees x t then f t else 0) = ∑ b, f (C.assign x b) := by
  rw [← Finset.sum_filter, Finset.sum_subtype (p := C.Agrees x) _ Finset.mem_filter_univ f]
  exact (Fintype.sum_equiv (C.assignments x) _ _ (fun _ => rfl)).symm

end
end Copies
end Unification.OmegaNetworks.Transcript
end

/-! # Transporting diagram ports on a fixed private tape -/

noncomputable section
namespace Unification.OmegaNetworks.Transcript
open scoped Classical

variable {F : Type} {x y : Wire}

abbrev Boundary (x y : Wire) := Bool ⊕ (slots x ⊕ slots y)

def exterior (a : Val x) (b : Val y) : Boundary x y → Bool :=
  Sum.elim id (Sum.elim (bits x a) (bits y b))

abbrev Ports (T : Table F) := slots T.1 ⊕ slots T.2.1

def sample (T : Table F) (z : Ports T → Bool) :=
  T.2.2 ((bits T.1).symm (z ∘ Sum.inl)) ((bits T.2.1).symm (z ∘ Sum.inr))

def wires (G : Diagram F x y) (v : G.V) : Ports (G.table v) → Boundary x y ⊕ G.E
  | .inl i => Sum.map (fun p => .inr (.inl p)) id (G.src ⟨v, i⟩)
  | .inr i => Sum.map (fun p => .inr (.inr p)) id (G.dst ⟨v, i⟩)

theorem sample_wires (G : Diagram F x y) (v : G.V) (a : Val x) (b : Val y) (z : G.E → Bool) :
    sample (G.table v) (Sum.elim (exterior a b) z ∘ wires G v) = G.vertex a b z v := by
  unfold sample Diagram.vertex
  apply congrArg₂ (G.table v).2.2 <;> apply congrArg <;> funext i
  · simp only [Function.comp_apply, wires]
    cases G.src ⟨v, i⟩ <;> rfl
  · simp only [Function.comp_apply, wires]
    cases G.dst ⟨v, i⟩ <;> rfl

/-- Taps name physical bit positions. The origin of each must be the
specified exterior bit or internal edge of the diagram. -/
structure Route (G : Diagram F x y) (T : Type) where
  copies : Copies (Boundary x y) G.E T
  tap : ∀ v, Ports (G.table v) → Boundary x y ⊕ T
  source : ∀ v i, copies.source (tap v i) = wires G v i

namespace Route
variable {G : Diagram F x y} {T : Type} (r : Route G T)

def vertex (a : Val x) (b : Val y) (t : T → Bool) (v : G.V) :=
  sample (G.table v) (Sum.elim (exterior a b) t ∘ r.tap v)

theorem vertex_assign (a : Val x) (b : Val y) (z : G.E → Bool) (v : G.V) :
    r.vertex a b (r.copies.assign (exterior a b) z) v = G.vertex a b z v := by
  rw [← sample_wires]
  unfold vertex
  congr 1
  funext i
  simp only [Function.comp_apply, Copies.read, r.source]

variable [Field F]

def value (a : Val x) (b : Val y) (t : T → Bool) : F :=
  if r.copies.Agrees (exterior a b) t then ∏ v, r.vertex a b t v else 0

theorem contract [Fintype T] (a : Val x) (b : Val y) :
    ∑ t, r.value a b t = G.eval a b := by
  unfold value
  rw [Copies.contract]
  simp only [vertex_assign, Diagram.eval]

end Route
end Unification.OmegaNetworks.Transcript
end

section
/-!
# A single dictionary for a whole family of station tables

Use the left-to-right order of the named bit positions. The
argument length is exactly the label length plus the station arity.
-/

namespace Unification.OmegaNetworks.Transcript

def positions : (a : Wire) → slots a ≃ Fin (wd a)
  | .unit => Equiv.equivOfIsEmpty Empty (Fin 0)
  | .bit => (Equiv.equivPUnit.{1, 1} Unit).trans (Equiv.equivPUnit (Fin 1)).symm
  | .pair a b => ((positions a).sumCongr (positions b)).trans finSumFinEquiv

variable {F : Type} {d : ℕ}

def query (name : Fin d → Bool) (T : Table F) (u : Ports T → Bool) : List Bool :=
  List.ofFn name ++ List.ofFn (u ∘ (positions (.pair T.1 T.2.1)).symm)

theorem query_length (name : Fin d → Bool) (T : Table F) (u : Ports T → Bool) :
    (query name T u).length = d + (wd T.1 + wd T.2.1) := by simp [query, wd]

noncomputable section
open scoped Classical

/-- Valid labels need only distinguish different station tables. -/
structure Dictionary (F : Type) (d : ℕ) where
  table : (Fin d → Bool) → Table F

namespace Dictionary
variable (D : Dictionary F d)

private abbrev Request := Σ c, Ports (D.table c) → Bool

private def encode (u : D.Request) := query u.1 (D.table u.1) u.2

private theorem injected : Function.Injective D.encode := by
  rintro ⟨a, x⟩ ⟨b, y⟩ he
  unfold encode query at he
  have h : a = b := by
    apply List.ofFn_injective
    simpa using congrArg (List.take d) he
  subst b
  have hy := List.ofFn_injective (List.append_cancel_left he)
  have hxy : x = y := by
    funext i
    simpa using congrFun hy (positions (.pair (D.table a).1 (D.table a).2.1) i)
  subst y
  rfl

def eval [Zero F] : List Bool → F :=
  Function.extend D.encode (fun u => sample (D.table u.1) u.2) (fun _ => 0)

theorem eval_query [Zero F] (name : Fin d → Bool) (T : Table F)
    (h : D.table name = T) (u : Ports T → Bool) : D.eval (query name T u) = sample T u := by
  subst T
  exact D.injected.extend_apply _ _ ⟨name, u⟩

theorem of_card [Zero F] (s : Finset (Table F)) (h : s.card ≤ 2 ^ d) :
    ∃ (D : Dictionary F d) (name : s → Fin d → Bool), ∀ a, D.table (name a) = a.val := by
  obtain ⟨f⟩ : Nonempty (s ↪ (Fin d → Bool)) := by
    apply Function.Embedding.nonempty_of_card_le
    simpa using h
  let z : Table F := ⟨.unit, .unit, fun _ _ => 0⟩
  refine ⟨⟨Function.extend f Subtype.val (fun _ => z)⟩, f, ?_⟩
  exact fun a => f.injective.extend_apply Subtype.val (fun _ => z) a

end Dictionary
end
end Unification.OmegaNetworks.Transcript
end

section
/-!
# Ordered bundles at a station

Positions use the left-to-right order of the incoming and then
outgoing ports. An internal bundle occupies a contiguous interval
at each end. Exterior positions may have arbitrary global names.
-/

namespace Unification.OmegaNetworks.Diagram

open Transcript

variable {F : Type} {a b : Wire} (G : Diagram F a b)

/-- Side of the local port and, for an internal edge, the remote
station and the offset on the opposite side of that station. -/
def portPeer (v : G.V) : Ports (G.table v) → Bool × Option (G.V × ℕ)
  | .inl i => (false, (G.src ⟨v, i⟩).elim (fun _ => none) fun e =>
      let p := G.dst.symm (.inr e)
      some (p.1, (positions (G.table p.1).2.1 p.2).val))
  | .inr i => (true, (G.dst ⟨v, i⟩).elim (fun _ => none) fun e =>
      let p := G.src.symm (.inr e)
      some (p.1, (positions (G.table p.1).1 p.2).val))

def peer (v : G.V) (i : Fin (G.arity v)) :=
  G.portPeer v ((positions (.pair (G.table v).1 (G.table v).2.1)).symm i)

def advance {V : Type} (p : Bool × Option (V × ℕ)) : Bool × Option (V × ℕ) :=
  (p.1, p.2.map (fun t => (t.1, t.2 + 1)))

def PortOrder (R : ℕ) : Prop :=
  ∀ v, ∃ block : Fin (G.arity v) → Fin R, Monotone block ∧
    ∀ i j, i.val + 1 = j.val → block i = block j → G.peer v j = advance (G.peer v i)

theorem portOrder_of_arity {R : ℕ} (h : ∀ v, G.arity v ≤ R) : G.PortOrder R := by
  intro v
  refine ⟨Fin.castLE (h v), fun _ _ he => he, fun i j he hh => ?_⟩
  have := congrArg Fin.val hh
  change i.val = j.val at this
  omega

end Unification.OmegaNetworks.Diagram
end

section
/-! # Source offsets in ordered runs of parallel wires -/

namespace Unification.OmegaNetworks.Diagram
open Transcript

variable {F : Type} {a b : Wire} (G : Diagram F a b)

def srcOffset (e : G.E) : ℕ :=
  let p := G.src.symm (.inr e)
  (positions (G.table p.1).1 p.2).val

theorem srcOffset_inj {e f : G.E} (hs : G.source e = G.source f)
    (ho : G.srcOffset e = G.srcOffset f) : e = f := by
  apply Sum.inr.inj
  apply G.src.symm.injective
  unfold source at hs
  unfold srcOffset at ho
  generalize G.src.symm (.inr e) = p, G.src.symm (.inr f) = q at hs ho ⊢
  rcases p with ⟨v, i⟩
  rcases q with ⟨w, j⟩
  change v = w at hs
  subst w
  have he : i = j := (positions (G.table v).1).injective (Fin.ext ho)
  rw [he]

private abbrev indexAt (v : G.V) : Ports (G.table v) ≃ Fin (G.arity v) :=
  positions (.pair (G.table v).1 (G.table v).2.1)

def wireAt (v : G.V) (i : Fin (G.arity v)) : Boundary a b ⊕ G.E :=
  wires G v ((G.indexAt v).symm i)

private theorem port_next (v : G.V) (i j : Ports (G.table v))
    (hs : (positions (.pair (G.table v).1 (G.table v).2.1) i).val + 1 =
      (positions (.pair (G.table v).1 (G.table v).2.1) j).val)
    (hn : G.portPeer v j = advance (G.portPeer v i)) :
    (∃ x y, wires G v i = .inl x ∧ wires G v j = .inl y) ∨
    (∃ e f, wires G v i = .inr e ∧ wires G v j = .inr f ∧
      G.source e = G.source f ∧ G.target e = G.target f ∧ G.srcOffset e + 1 = G.srcOffset f) := by
  rcases i with i | i <;> rcases j with j | j
  · cases hi : G.src ⟨v, i⟩ <;> cases hj : G.src ⟨v, j⟩ <;>
      simp only [portPeer, advance, hi, hj, Sum.elim_inl, Sum.elim_inr, Option.map_none,
        Option.map_some, Prod.mk.injEq, Option.some.injEq, reduceCtorEq, true_and] at hn
    · exact .inl ⟨_, _, by rw [wires, hi]; rfl, by rw [wires, hj]; rfl⟩
    · rename_i e f
      refine .inr ⟨e, f, by rw [wires, hi]; rfl, by rw [wires, hj]; rfl, ?_, hn.1.symm, ?_⟩
      · simp only [source, ←hi, ←hj, Equiv.symm_apply_apply]
      · unfold srcOffset
        rw [←hi, ←hj, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        exact hs
  · cases congrArg Prod.fst hn
  · cases congrArg Prod.fst hn
  · cases hi : G.dst ⟨v, i⟩ <;> cases hj : G.dst ⟨v, j⟩ <;>
      simp only [portPeer, advance, hi, hj, Sum.elim_inl, Sum.elim_inr, Option.map_none,
        Option.map_some, Prod.mk.injEq, Option.some.injEq, reduceCtorEq, true_and] at hn
    · exact .inl ⟨_, _, by rw [wires, hi]; rfl, by rw [wires, hj]; rfl⟩
    · rename_i e f
      refine .inr ⟨e, f, by rw [wires, hi]; rfl, by rw [wires, hj]; rfl, hn.1.symm, ?_, hn.2.symm⟩
      simp only [target, ←hi, ←hj, Equiv.symm_apply_apply]

/-- On adjacent ports within an ordered block, the side stays fixed
and the source offset of an internal wire advances by one. -/
theorem wireAt_next (v : G.V) {i j : Fin (G.arity v)}
    (hs : i.val + 1 = j.val) (hn : G.peer v j = advance (G.peer v i)) :
    (∃ x y, G.wireAt v i = .inl x ∧ G.wireAt v j = .inl y) ∨
    (∃ e f, G.wireAt v i = .inr e ∧ G.wireAt v j = .inr f ∧
      G.source e = G.source f ∧ G.target e = G.target f ∧ G.srcOffset e + 1 = G.srcOffset f) := by
  apply G.port_next _ _ _ _ hn
  change (G.indexAt v ((G.indexAt v).symm i)).val + 1 = (G.indexAt v ((G.indexAt v).symm j)).val
  simpa only [Equiv.apply_symm_apply] using hs

/-- All indexed positions, including both ends of a loop, are distinct. -/
def endAt : (Σ v, Fin (G.arity v)) ≃ G.End :=
  (Equiv.sigmaCongrRight (fun v => (G.indexAt v).symm)).trans G.portEquiv

theorem station_endAt (p : Σ v, Fin (G.arity v)) : G.station (G.endAt p) = p.1 :=
  G.station_port _

def endWire : G.End → Boundary a b ⊕ G.E
  | .inl i => Sum.map (fun t => .inr (.inl t)) id i
  | .inr j => Sum.map (fun t => .inr (.inr t)) id j

theorem wireAt_eq (v : G.V) (i : Fin (G.arity v)) :
    G.wireAt v i = G.endWire (G.endAt ⟨v, i⟩) := by
  change wires G v _ = G.endWire (G.portEquiv ⟨v, (G.indexAt v).symm i⟩)
  cases (G.indexAt v).symm i <;> rfl

theorem peer_side (v : G.V) (i : Fin (G.arity v)) :
    (G.peer v i).1 = (G.endAt ⟨v, i⟩).isRight := by
  change (G.portPeer v ((G.indexAt v).symm i)).1 = (G.portEquiv ⟨v, (G.indexAt v).symm i⟩).isRight
  cases (G.indexAt v).symm i <;> rfl

theorem wireAt_incident (v : G.V) (i : Fin (G.arity v)) {e : G.E} (h : G.wireAt v i = .inr e) :
    G.source e = v ∨ G.target e = v := by
  have hv := G.station_endAt ⟨v, i⟩
  rw [wireAt_eq] at h
  generalize G.endAt ⟨v, i⟩ = z at hv h
  rcases z with (x|e') | (y|e') <;> cases h
  · exact .inl hv
  · exact .inr hv

theorem wireAt_inj (loopless : ∀ e, G.source e ≠ G.target e) (v : G.V) :
    Function.Injective (G.wireAt v) := by
  intro i j h
  have hi := G.station_endAt ⟨v, i⟩
  have hj := G.station_endAt ⟨v, j⟩
  rw [wireAt_eq, wireAt_eq] at h
  have eq : G.endAt ⟨v, i⟩ = G.endAt ⟨v, j⟩ := by
    generalize G.endAt ⟨v, i⟩ = z at hi h ⊢
    generalize G.endAt ⟨v, j⟩ = w at hj h ⊢
    rcases z with (x|e) | (y|e) <;> rcases w with (x'|e') | (y'|e') <;> cases h <;> try rfl
    · exact (loopless _ (hi.trans hj.symm)).elim
    · exact (loopless _ (hj.trans hi.symm)).elim
  exact eq_of_heq (Sigma.mk.inj (G.endAt.injective eq)).2

end Unification.OmegaNetworks.Diagram
end

section
/-! # Exterior names in station port order -/

namespace Unification.OmegaNetworks.Diagram
open Transcript

variable {F E : Type} {a b : Wire}

def pickLeft : Boundary a b ⊕ E → Option (slots a)
  | .inl (.inr (.inl i)) => some i
  | _ => none

def pickRight : Boundary a b ⊕ E → Option (slots b)
  | .inl (.inr (.inr j)) => some j
  | _ => none

variable (G : Diagram F a b) (v : G.V)

def extLeft := (List.ofFn (G.wireAt v)).filterMap pickLeft
def extRight := (List.ofFn (G.wireAt v)).filterMap pickRight

private theorem exterior_spec {X : Type} (pick : Boundary a b ⊕ G.E → Option X)
    (side : X → G.End) (hs : ∀ e t, pick (G.endWire e) = some t ↔ e = side t) :
    ((List.ofFn (G.wireAt v)).filterMap pick).Nodup ∧
      ∀ t, t ∈ (List.ofFn (G.wireAt v)).filterMap pick ↔ G.station (side t) = v := by
  have he i t : pick (G.wireAt v i) = some t ↔ G.endAt ⟨v, i⟩ = side t := by
    rw [wireAt_eq, hs]
  constructor
  · rw [List.ofFn_eq_map, List.filterMap_map]
    apply List.Nodup.filterMap _ (List.nodup_finRange _)
    intro i j t hi hj
    have h := G.endAt.injective (((he i t).mp hi).trans ((he j t).mp hj).symm)
    exact eq_of_heq (Sigma.mk.inj h).2
  · intro t
    constructor
    · rintro ht
      obtain ⟨w, hw, heq⟩ := List.mem_filterMap.mp ht
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
      rw [← (he i t).mp heq, station_endAt]
    · intro ht
      obtain ⟨⟨w, i⟩, hi⟩ := G.endAt.surjective (side t)
      have hw : w = v := (G.station_endAt ⟨w, i⟩).symm.trans (hi ▸ ht)
      subst w
      exact List.mem_filterMap.mpr ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, (he i t).mpr hi⟩

private theorem left_spec : (G.extLeft v).Nodup ∧
    ∀ i, i ∈ G.extLeft v ↔ Packing.portEnd G (.inl i) = v := by
  apply G.exterior_spec v pickLeft (fun i => .inl (.inl i))
  rintro ((i|e)|(j|e)) t <;> simp [endWire, pickLeft]

private theorem right_spec : (G.extRight v).Nodup ∧
    ∀ j, j ∈ G.extRight v ↔ Packing.portEnd G (.inr j) = v := by
  apply G.exterior_spec v pickRight (fun j => .inr (.inl j))
  rintro ((i|e)|(j|e)) t <;> simp [endWire, pickRight]

theorem extLeft_nodup : (G.extLeft v).Nodup := (G.left_spec v).1

theorem extRight_nodup : (G.extRight v).Nodup := (G.right_spec v).1

@[simp] theorem mem_extLeft (i : slots a) : i ∈ G.extLeft v ↔ Packing.portEnd G (.inl i) = v :=
  (G.left_spec v).2 i

@[simp] theorem mem_extRight (j : slots b) : j ∈ G.extRight v ↔ Packing.portEnd G (.inr j) = v :=
  (G.right_spec v).2 j

end Unification.OmegaNetworks.Diagram
end

section
/-! # Reading a table from local labels and its two exterior strings -/

namespace Unification.OmegaNetworks.Diagram
open Transcript

variable {F α : Type} {a b : Wire}

/-- A tagged position reads an internal bit. An untagged position
consumes the next exterior bit on its side. -/
def restore (x : α → Bool) : List (Bool × Option α) → List Bool → List Bool → List Bool
  | [], _, _ => []
  | (_, some i) :: ps, l, r => x i :: restore x ps l r
  | (false, none) :: ps, l, r => l.headD false :: restore x ps l.tail r
  | (true, none) :: ps, l, r => r.headD false :: restore x ps l r.tail

def fromList (T : Table F) (l : List Bool) :=
  sample T (fun i => (l[(positions (.pair T.1 T.2.1) i).val]?).getD false)

variable (G : Diagram F a b) (v : G.V)

theorem exterior_side (i : Fin (G.arity v)) {k : slots a ⊕ slots b}
    (he : G.wireAt v i = .inl (.inr k)) : (G.peer v i).1 = k.isRight := by
  rw [peer_side]
  rw [wireAt_eq] at he
  generalize G.endAt ⟨v, i⟩ = j at he ⊢
  rcases j with (u|e)|(t|e) <;> cases he <;> rfl

theorem vertex_restore (p : Fin (G.arity v) → Bool × Option α) (x : α → Bool)
    (s : Val a) (t : Val b) (z : G.E → Bool)
    (hp : ∀ i e, G.wireAt v i = .inr e → ∃ j, (p i).2 = some j ∧ z e = x j)
    (hl : ∀ i k, G.wireAt v i = .inl (.inr k) → p i = (k.isRight, none)) :
    G.vertex s t z v = fromList (G.table v) (restore x (List.ofFn p)
      ((G.extLeft v).map (bits a s)) ((G.extRight v).map (bits b t))) := by
  let read i := Sum.elim (exterior s t) z (G.wireAt v i)
  have go (l : List (Fin (G.arity v))) :
      restore x (l.map p) (((l.map (G.wireAt v)).filterMap pickLeft).map (bits a s))
        (((l.map (G.wireAt v)).filterMap pickRight).map (bits b t)) = l.map read := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      cases he : G.wireAt v i with
      | inl k =>
        rcases k with c | (u | w)
        · rw [wireAt_eq] at he
          generalize G.endAt ⟨v, i⟩ = j at he
          rcases j with (u|e)|(t|e) <;> cases he
        · simp [he, hl i _ he, restore, read, exterior, pickLeft, pickRight, -List.filterMap_map]
          exact ih
        · simp [he, hl i _ he, restore, read, exterior, pickLeft, pickRight, -List.filterMap_map]
          exact ih
      | inr e =>
        obtain ⟨j, hj, hz⟩ := hp i e he
        obtain ⟨d, hd⟩ : ∃ d, p i = (d, some j) := ⟨_, Prod.ext rfl hj⟩
        simp [he, hd, restore, read, hz, pickLeft, pickRight, -List.filterMap_map]
        exact ih
  have hr : restore x (List.ofFn p) ((G.extLeft v).map (bits a s))
      ((G.extRight v).map (bits b t)) = List.ofFn read := by
    simpa only [extLeft, extRight, List.ofFn_eq_map] using go (List.finRange _)
  rw [hr, ← sample_wires, fromList]
  apply congrArg
  funext i
  let ord : Ports (G.table v) ≃ Fin (G.arity v) := positions (.pair (G.table v).1 (G.table v).2.1)
  change _ = ((List.ofFn read)[(ord i).val]?).getD false
  simp only [List.getElem?_ofFn, dite_eq_left (ord i).isLt, Option.getD_some]
  change _ = Sum.elim (exterior s t) z (wires G v (ord.symm (ord i)))
  rw [Equiv.symm_apply_apply]
  rfl

end Unification.OmegaNetworks.Diagram
end

/-!
# Transposing a stack of parallel ports

At each layer one bit of the copy address is exchanged with the
corresponding bit of the port address. The remaining bits record the
order inside the bundle. This gives bounded degree without requiring
adjacent original stations to have comparable arities.
-/

noncomputable section
namespace Unification.OmegaNetworks.Rounds
open Packing Classical

variable {V : Type} {t : ℕ} (d : V → ℕ)

abbrev Node := (Σ v, Cell (d v)) × Fin (t + 1)

namespace Node

variable {d} (hd : ∀ v, d v ≤ t)

def address (k : ℕ) (v : V) (x : Cell t) (p : Cell (d v)) : Cell (d v) :=
  fun i => if i.val < k then p i else x (i.castLE (hd v))

def residue (k : ℕ) (v : V) (x : Cell t) (p : Cell (d v)) : Cell t :=
  fun i => if h : k ≤ i.val ∧ i.val < d v then p ⟨i.val, h.2⟩ else x i

theorem inject (k : ℕ) (v : V) {x y : Cell t} {p q : Cell (d v)}
    (h₁ : address hd k v x p = address hd k v y q)
    (h₂ : residue k v x p = residue k v y q) : x = y ∧ p = q := by
  constructor
  · funext i
    by_cases h : k ≤ i.val ∧ i.val < d v
    · simpa only [address, ite_eq_right h.1.not_gt, Fin.castLE_mk, Fin.eta] using
        congrFun h₁ (⟨i, h.2⟩ : Fin (d v))
    · simpa [residue, h] using congrFun h₂ i
  · funext i
    by_cases h : i.val < k
    · simpa [address, h] using congrFun h₁ i
    · simpa [residue, not_lt.mp h] using congrFun h₂ (i.castLE (hd v))

def atLayer (k : Fin (t + 1)) (x : Cell t) (p : Σ v, Cell (d v)) : Node (t := t) d :=
  (⟨p.1, address hd k.val p.1 x p.2⟩, k)

def start (v : V) (x : Cell t) : Node (t := t) d := (⟨v, ancestor (hd v) x⟩, 0)

@[simp] theorem layer_zero (x : Cell t) (p : Σ v, Cell (d v)) :
    atLayer hd 0 x p = start hd p.1 x := rfl

@[simp] theorem layer_last (x : Cell t) (p : Σ v, Cell (d v)) :
    atLayer hd (Fin.last t) x p = (p, Fin.last t) := by
  have he : address hd t p.1 x p.2 = p.2 := by
    funext i; exact ite_eq_left (i.isLt.trans_le (hd _))
  simp only [atLayer, Fin.val_last, he, Sigma.eta]

/-- At most one endpoint uses a given position and residual bit address. -/
theorem layer_inj {i j : Fin (t + 1)} {x y : Cell t} {p q : Σ v, Cell (d v)}
    (hp : atLayer hd i x p = atLayer hd j y q)
    (hr : residue i.val p.1 x p.2 = residue j.val q.1 y q.2) :
    i = j ∧ x = y ∧ p = q := by
  have hij : i = j := congrArg Prod.snd hp
  subst j
  rcases p with ⟨u, p⟩; rcases q with ⟨v, q⟩
  have huv : u = v := congrArg (fun z => z.1.1) hp
  subst v
  have h : address hd i u x p = address hd i u y q := by
    simpa [atLayer] using congrArg Prod.fst hp
  obtain ⟨rfl, rfl⟩ := inject hd i u h hr
  exact ⟨rfl, rfl, rfl⟩

-- Neighbours on adjacent layers can differ at only one coordinate.
def next (p : Node (t := t) d) (j : Fin (t + 1)) (b : ZMod 2) : Node (t := t) d :=
  (⟨p.1.1, fun i => if i.val = min p.2.val j.val then b else p.1.2 i⟩, j)

def links (p : Node (t := t) d) : Finset (Node (t := t) d) :=
  (Finset.univ.image (next p ⟨p.2.val - 1, by have := p.2.isLt; omega⟩)) ∪
    (Finset.univ.image (next p ⟨min t (p.2.val + 1), by omega⟩))

theorem links_card (p : Node (t := t) d) : (links p).card ≤ 4 := by
  unfold links
  refine (Finset.card_union_le _ _).trans ?_
  have h (j) : (Finset.univ.image (next p j)).card ≤ 2 :=
    Finset.card_image_le.trans (by simp)
  exact Nat.add_le_add (h _) (h _)

theorem layer_link (i j : Fin (t + 1)) (hc : i.val + 1 = j.val ∨ j.val + 1 = i.val)
    (x : Cell t) (p : Σ v, Cell (d v)) : atLayer hd j x p ∈ links (atLayer hd i x p) := by
  let v := p.1
  let k := min i.val j.val
  let b := if h : k < d v then address hd j.val v x p.2 ⟨k, h⟩ else 0
  have hm : next (atLayer hd i x p) j b = atLayer hd j x p := by
    unfold next atLayer
    congr 2
    funext e
    change (if e.val = k then b else address hd i.val v x p.2 e) = address hd j.val v x p.2 e
    by_cases he : e.val = k
    · have hv : e.val < d v := e.isLt
      simp [he.symm, b, hv]
    · have : (e.val < i.val) = (e.val < j.val) := propext (by unfold k at he; omega)
      simp only [ite_eq_right he, address, this]
  unfold links
  apply Finset.mem_union.mpr
  rcases hc with h|h
  · right
    have h' : min t ((atLayer hd i x p).2.val + 1) = j.val := by
      change min t (i.val + 1) = _; have := j.isLt; omega
    simp only [h', Fin.eta]
    exact Finset.mem_image.mpr ⟨b, Finset.mem_univ _, hm⟩
  · left
    have h' : (atLayer hd i x p).2.val - 1 = j.val := by change i.val - 1 = _; omega
    simp only [h', Fin.eta]
    exact Finset.mem_image.mpr ⟨b, Finset.mem_univ _, hm⟩

end Node
end Unification.OmegaNetworks.Rounds
end

/-!
# Packing stations without losing the square budget

At each cell place the next station in any slot of load at most
the final average bound. This avoids a separate case for large stations.
-/

noncomputable section
namespace Unification.OmegaNetworks.Rounds
open Packing Finset
open scoped Classical

theorem bins {A B : Type} [Fintype A] [Fintype B] (f : A → B) (l : A → ℝ)
    (D : ℕ) (T : ℝ) (hD : 0 < D) (hl : ∀ x, 0 ≤ l x) (hb : ∀ b, push f l b ≤ D * T) :
    ∃ s : A → Fin D, (∑ z, (push (fun x => (f x, s x)) l z) ^ 2) ≤
      (∑ x, l x ^ 2) + 2 * T * (∑ x, l x) := by
  have : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
  let mass (S : Finset A) (s : A → Fin D) (z : B × Fin D) :=
    ∑ x ∈ S, if (f x, s x) = z then l x else 0
  have cap S s b : (∑ i, mass S s (b, i)) ≤ D * T := by
    unfold mass
    rw [sum_comm]
    simp only [Prod.mk.injEq, ite_and, sum_ite_irrel, sum_ite_eq, mem_univ, ite_true, sum_const_zero]
    refine le_trans ?_ (hb b)
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => by
      split_ifs <;> first | exact hl x | exact le_rfl
  have aux (S : Finset A) : ∃ s, (∑ z, (mass S s z) ^ 2) ≤
      (∑ x ∈ S, l x ^ 2) + 2 * T * (∑ x ∈ S, l x) := by
    induction S using Finset.induction with
    | empty => exact ⟨fun _ => ⟨0, hD⟩, by simp [mass]⟩
    | @insert x S hx ih =>
      obtain ⟨s, hs⟩ := ih
      have he : (∑ i, mass S s (f x, i)) ≤ ∑ _i : Fin D, T := by simpa using cap S s (f x)
      obtain ⟨i, _, hi⟩ := exists_le_of_sum_le univ_nonempty he
      let s' := Function.update s x i
      have eq z : mass (insert x S) s' z = (if (f x, i) = z then l x else 0) + mass S s z := by
        unfold mass
        rw [sum_insert hx, show s' x = i by simp [s']]
        congr 1
        apply sum_congr rfl
        intro y hy
        rw [show s' y = s y from Function.update_of_ne (show y ≠ x from fun e => hx (e ▸ hy)) _ _]
      have sq z : (mass (insert x S) s' z) ^ 2 ≤
          (if (f x, i) = z then l x ^ 2 + 2 * T * l x else 0) + (mass S s z) ^ 2 := by
        rw [eq]
        split_ifs with h
        · subst z
          nlinarith only [mul_le_mul_of_nonneg_right hi (hl x)]
        · simp
      refine ⟨s', ?_⟩
      have := sum_le_sum (s := univ) (fun z _ => sq z)
      simp only [sum_add_distrib, sum_ite_eq, mem_univ, ite_true] at this
      rw [sum_insert hx, sum_insert hx]
      linarith
  obtain ⟨s, hs⟩ := aux univ
  refine ⟨s, ?_⟩
  have he z : push (fun x => (f x, s x)) l z = mass univ s z := by
    apply sum_congr rfl
    intro x _
    split_ifs <;> rfl
  simpa only [he] using hs

end Unification.OmegaNetworks.Rounds
end

/-!
# A bounded-degree host for an initial stack

The links along one station form a butterfly. On its last layer,
distinct original port addresses can each be joined to at most one
other address. This works also for parallel edges and loops.
-/

noncomputable section
namespace Unification.OmegaNetworks.Rounds.Stack
open Packing Classical

variable {F : Type} {a b : Wire} (G : Diagram F a b) {h t : ℕ}

def dim (v : G.V) := Nat.clog 2 (G.arity v)

abbrev Site (t : ℕ) := Node (t := t) (dim G)

theorem card (t : ℕ) : Fintype.card (Site G t) ≤ 2 * G.cost * (t + 1) := by
  rw [Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin, Diagram.cost, Finset.mul_sum]
  refine Nat.mul_le_mul_right _ (Finset.sum_le_sum (fun v _ => ?_))
  rw [card_cell, dim]
  by_cases h : G.arity v = 0
  · simp [h]
  · exact (Transcript.pow_clog_le_twice (Nat.pos_of_ne_zero h)).trans (by omega)

private def address (v : G.V) : G.Port v ↪ Cell (dim G v) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_sum, card_slots, card_slots, card_cell]
    exact Nat.le_pow_clog (by decide) _))

def port : G.End ↪ Σ v, Cell (dim G v) :=
  G.portEquiv.symm.toEmbedding.trans
    ⟨fun z => ⟨z.1, address G z.1 z.2⟩, by
      rintro ⟨v, p⟩ ⟨w, q⟩ he
      have hv : v = w := congrArg Sigma.fst he
      subst w
      have hp := (address G v).injective (eq_of_heq (Sigma.mk.inj_iff.mp he).2)
      exact congrArg (Sigma.mk v) hp⟩

theorem station (e : G.End) : (port G e).1 = G.station e := by
  have := (G.station_port (G.portEquiv.symm e)).symm
  rwa [Equiv.apply_symm_apply] at this

def other : G.End → G.End
  | .inl (.inr e) => .inr (.inr e)
  | .inr (.inr e) => .inl (.inr e)
  | x => x

def peer (z : Site G t) : Site G t :=
  if h : ∃ e, port G e = z.1 then (port G (other G h.choose), z.2) else z

theorem peer_port (e : G.End) (i : Fin (t + 1)) :
    peer G (port G e, i) = (port G (other G e), i) := by
  have h : ∃ z, port G z = port G e := ⟨e, rfl⟩
  simp only [peer, dite_eq_left h, (port G).injective h.choose_spec]

-- Require mutual inclusion so the host is symmetric by construction.
def adjacent (z : Site G t) :=
  (insert (peer G z) (Node.links z)).filter fun w => z ∈ insert (peer G w) (Node.links w)

theorem adj_sym (v z : Site G t) (hv : z ∈ adjacent G v) : v ∈ adjacent G z := by
  simpa only [adjacent, Finset.mem_filter, and_comm] using hv

theorem adj_card (v : Site G t) : (adjacent G v).card ≤ 5 :=
  (Finset.card_filter_le _ _).trans ((Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right (Node.links_card v) 1))

variable (bound : ∀ v, dim G v ≤ t)

def place (i : Fin (t + 1)) (x : Cell t) (e : G.End) : Site G t :=
  Node.atLayer bound i x (port G e)

theorem line (i j : Fin (t + 1)) (h : i.val + 1 = j.val ∨ j.val + 1 = i.val) (x : Cell t) (e : G.End) :
    place G bound j x e ∈ adjacent G (place G bound i x e) :=
  Finset.mem_filter.mpr
    ⟨Finset.mem_insert_of_mem (Node.layer_link bound i j h x _),
     Finset.mem_insert_of_mem (Node.layer_link bound j i h.symm x _)⟩

def endpoint {t : ℕ} (e : G.E) (k : ℕ) : G.End :=
  if k ≤ t then .inl (.inr e) else .inr (.inr e)

def level (t k : ℕ) : Fin (t + 1) := ⟨min k (2 * t + 1 - k), by omega⟩

def walk (k : ℕ) (x : Cell t) (e : G.E) : Site G t :=
  place G bound (level t k) x (endpoint (t := t) G e k)

theorem walk_start (x : Cell t) (e : G.E) :
    walk G bound 0 x e = Node.start bound (G.source e) x := by
  rw [walk, place, show level t 0 = 0 by ext; simp [level], Node.layer_zero, station]
  simp [endpoint, Diagram.station, Diagram.source]

theorem walk_end (x : Cell t) (e : G.E) :
    walk G bound (2 * t + 1) x e = Node.start bound (G.target e) x := by
  rw [walk, place, show level t (2 * t + 1) = 0 by ext; simp [level], Node.layer_zero, station]
  simp [endpoint, Diagram.station, Diagram.target, show ¬ 2 * t + 1 ≤ t by omega]

theorem walk_adj (x : Cell t) (e : G.E) (k : ℕ) (hk : k < 2 * t + 1) :
    walk G bound (k + 1) x e ∈ adjacent G (walk G bound k x e) := by
  rcases lt_trichotomy k t with h | he | h
  · unfold walk endpoint
    rw [ite_eq_left (show k + 1 ≤ t by omega), ite_eq_left h.le]
    exact line G bound _ _ (by left; dsimp [level]; omega) _ _
  · subst k
    have h₁ : level t t = Fin.last t := Fin.ext (by simp [level]; omega)
    have h₂ : level t (t + 1) = Fin.last t := Fin.ext (by simp [level]; omega)
    simp only [walk, h₁, h₂, endpoint, ite_eq_left le_rfl, ite_eq_right (show ¬t + 1 ≤ t by omega),
      place, Node.layer_last, adjacent, Finset.mem_filter, Finset.mem_insert, peer_port, other]
    simp
  · unfold walk endpoint
    rw [ite_eq_right (show ¬ k + 1 ≤ t by omega), ite_eq_right h.not_ge]
    exact line G bound _ _ (by right; dsimp [level]; omega) _ _

end Unification.OmegaNetworks.Rounds.Stack
end

/-! # Bounding port occupancy in a stack -/

noncomputable section
namespace Unification.OmegaNetworks.Rounds.Stack
open Packing Classical

variable {F : Type} {a b : Wire} (G : Diagram F a b) {t h : ℕ} (bound : ∀ v, dim G v ≤ t)

abbrev Index (t h : ℕ) := Cell t × Cell h
abbrev Task := Fin (t + 1) × Index t h × G.End

def atTask (e : Task G (t := t) (h := h)) : Site G t × Cell h :=
  (place G bound e.1 e.2.1.1 e.2.2, e.2.1.2)

private def rest (e : Task G (t := t) (h := h)) : Cell t :=
  Node.residue e.1.val (port G e.2.2).1 e.2.1.1 (port G e.2.2).2

private theorem unique_task {e f : Task G (t := t) (h := h)}
    (he : atTask G bound e = atTask G bound f) (hr : rest G e = rest G f) : e = f := by
  obtain ⟨h₁, h₂, h₃⟩ := Node.layer_inj bound (congrArg Prod.fst he) hr
  have h₄ := congrArg Prod.snd he
  exact Prod.ext h₁ (Prod.ext (Prod.ext h₂ h₄) ((port G).injective h₃))

theorem capacity {X : Type} [Fintype X] (f : X ↪ Task G (t := t) (h := h))
    (k : X → Site G t × Cell h) (eqn : ∀ x, atTask G bound (f x) = k x)
    (y : Site G t × Cell h) : Fintype.card {x // k x = y} ≤ 2 ^ t := by
  rw [← card_cell t]
  apply Fintype.card_le_of_injective (fun x : {x // k x = y} => rest G (f x))
  intro x z hr
  exact Subtype.ext (f.injective (unique_task G bound
    (by rw [eqn, eqn, x.property, z.property]) hr))

abbrev Channel := Fin (2 * t + 1) × Index t h × G.E

def route (j : ℕ) (e : Index t h × G.E) : Site G t × Cell h :=
  (walk G bound j e.1.1 e.2, e.1.2)

private def task (s : ℕ) (e : Channel G (t := t) (h := h)) : Task G (t := t) (h := h) :=
  (level t (e.1.val + s), e.2.1, endpoint (t := t) G e.2.2 (e.1.val + s))

private theorem task_inj (s : ℕ) (hs : s ≤ 1) :
    Function.Injective (task (t := t) (h := h) G s) := by
  rintro ⟨i, x, e⟩ ⟨j, y, f⟩ he
  have h₁ : min (i.val + s) (2 * t + 1 - (i.val + s)) = min (j.val + s) (2 * t + 1 - (j.val + s)) :=
    congrArg (fun z => z.1.val) he
  have h₂ : x = y := congrArg (fun z => z.2.1) he
  have h₃ : endpoint (t := t) G e (i.val + s) = endpoint (t := t) G f (j.val + s) :=
    congrArg (fun z => z.2.2) he
  by_cases hi : i.val + s ≤ t <;> by_cases hj : j.val + s ≤ t
  all_goals simp [endpoint, hi, hj] at h₃
  all_goals have : i = j := Fin.ext (by have := i.isLt; have := j.isLt; omega)
  all_goals simp only [this, h₂, h₃]

theorem edge_capacity (s : ℕ) (hs : s ≤ 1) (y : Site G t × Cell h) :
    Fintype.card {e : Channel G (t := t) (h := h) // route G bound (e.1.val + s) e.2 = y} ≤ 2 ^ t :=
  capacity G bound ⟨_, task_inj G s hs⟩ _ (fun _ => rfl) y

def owner (p : Index t h × G.V) : Site G t × Cell h :=
  (Node.start bound p.2 p.1.1, p.1.2)

theorem exterior_capacity {n : ℕ} (c : Index t h ≃ Fin n) (y : Site G t × Cell h) :
    Fintype.card {i : slots (copies a n) // owner G bound ((G.replicate c).src.symm (.inl i)).1 = y}
      ≤ 2 ^ t ∧
    Fintype.card {i : slots (copies b n) // owner G bound ((G.replicate c).dst.symm (.inl i)).1 = y}
      ≤ 2 ^ t := by
  have aux (w : Wire) (f : slots w ↪ G.End) :
      Fintype.card {i : slots (copies w n) //
        owner G bound (c.symm (Diagonal.port w n i).1, G.station (f (Diagonal.port w n i).2)) = y}
        ≤ 2 ^ t := by
    let e : slots (copies w n) ↪ Task G (t := t) (h := h) :=
      ((Diagonal.port w n).toEmbedding.trans (c.symm.toEmbedding.prodMap f)).trans
        ⟨fun p => (0, p), fun _ _ h => congrArg Prod.snd h⟩
    refine capacity G bound e _ ?_ y
    intro i
    change (Node.atLayer bound 0 _ _, _) = _
    rw [Node.layer_zero, station]
    rfl
  exact ⟨aux a (Function.Embedding.inl.trans Function.Embedding.inl),
    aux b (Function.Embedding.inl.trans Function.Embedding.inr)⟩

end Unification.OmegaNetworks.Rounds.Stack
end

section
/-!
# The invariants at the boundary of each round

There is at most one station per occurrence. Empty hardware can carry
a scalar with zero charge. Positive charge covers the arity and has
a lower bound proportional to the current width.
-/

namespace Unification.OmegaNetworks.Rounds
open Packing Finset

structure Board (F : Type) (x y : Wire) (h : ℕ) where
  V : Type
  [fv : Fintype V]
  diagram : Diagram F x y
  place : diagram.V → V × Cell h
  one : Function.Injective place
  adj : V → Finset V
  sym : ∀ v z, z ∈ adj v → v ∈ adj z
  edge : ∀ e, let q := place (diagram.source e)
    let p := place (diagram.target e)
    p.2 = q.2 ∧ p.1 ∈ adj q.1
  charge : diagram.V → ℝ
  cover : ∀ v, diagram.arity v ≤ charge v

attribute [instance] Board.fv

namespace Board

variable {F : Type} {x y : Wire} {h : ℕ} (P : Board F x y h)

def seats := Fintype.card P.V * 2 ^ h

def Ready (g D T : ℕ) (L θ : ℝ) : Prop :=
  (∀ v, (P.adj v).card ≤ g) ∧
  (∑ v, P.charge v) ≤ L ∧ (∑ v, P.charge v ^ 2) ≤ L * T ∧
  ∀ v, P.charge v ≤ (D : ℝ) * T / 2 ∧ (P.charge v = 0 ∨ θ * T ≤ P.charge v)

end Board
end Unification.OmegaNetworks.Rounds
end

/-!
# The initial bounded-degree stack

Each original wire is replaced by a path between the appropriate
addresses. Contracting its vertices layer by layer gives an exact
power, with all external bits of every copy exposed.
-/

noncomputable section
namespace Unification.OmegaNetworks.Rounds.Stack
open Packing Classical

variable {F : Type} [Field F] {a b : Wire} (G : Diagram F a b) {t h n : ℕ}
    (bound : ∀ v, dim G v ≤ t) (c : Index t h ≃ Fin n)

private abbrev paths := Spectral.Packet.Rule.path F (route (h := h) G bound) (2 * t + 1)

omit [Field F] in
private theorem aligned :
    (G.replicate c).Aligned (fun _ : Unit => owner G bound) (fun _ => id)
      (fun e => (route G bound 0 e, route G bound (2 * t + 1) e)) := by
  rintro _ ⟨⟨x, y⟩, e⟩
  simp only [Diagram.source_replicate, Diagram.target_replicate, owner, route, id_eq,
    walk_start, walk_end, and_self]

abbrev diagram := (G.replicate c).replaced (paths G bound) (fun _ => owner G bound) (fun _ => id) ()

theorem eval : (diagram G bound c).eval = power G.eval n := by
  funext x y
  have he := (G.replicate c).eval_replaced (paths G bound)
    (fun _ => owner G bound) (fun _ => id) x y
  rw [Fintype.sum_unique, Diagram.eval_replicate] at he
  exact he

theorem linked (e : (diagram G bound c).E) :
    let p := (diagram G bound c).source e
    let q := (diagram G bound c).target e
    q.2 = p.2 ∧ q.1 ∈ adjacent G p.1 := by
  obtain ⟨⟨⟨k, x, w⟩, he⟩, rfl⟩ := ((G.replicate c).cutEdges (paths G bound) _ _ (aligned G bound c) ()).surjective e
  exact ⟨rfl, walk_adj G bound x.1 w _ k.isLt⟩

theorem arity (v : Site G t × Cell h) :
    (diagram G bound c).arity v ≤ 4 * 2 ^ t := by
  have hw := (G.replicate c).arity_replaced (paths G bound) _ _ (aligned G bound c) () v
  obtain ⟨hin, hout⟩ := exterior_capacity G bound c v
  have hs := edge_capacity G bound 0 (by decide) v
  have ht := edge_capacity G bound 1 le_rfl v
  have hy := Nat.add_le_add (Nat.add_le_add hin hout) (Nat.add_le_add hs ht)
  simp only [← Nat.card_eq_fintype_card, id_eq, add_zero] at hw hy
  refine hw.trans ?_
  refine hy.trans ?_
  omega

def board : Board F (copies a n) (copies b n) h where
  V := Site G t
  diagram := diagram G bound c
  place := id
  one := Function.injective_id
  adj := adjacent G
  sym := adj_sym G
  edge := linked G bound c
  charge _ := 4 * (2 : ℝ) ^ t
  cover := by
    intro v
    exact_mod_cast arity G bound c v

theorem ready {D : ℕ} {θ : ℝ} (hD : 8 ≤ D) (hθ : θ ≤ (4 : ℝ)) :
    (board G bound c).Ready 5 D (2 ^ t) (16 * (2 : ℝ) ^ t * (Fintype.card (Site G t) * 2 ^ h : ℕ)) θ := by
  have hv : Fintype.card (diagram G bound c).V = Fintype.card (Site G t) * 2 ^ h := by
    change Fintype.card (Site G t × Cell h) = _
    rw [Fintype.card_prod, card_cell]
  have hD' : 8 ≤ (D : ℝ) := by exact_mod_cast hD
  refine ⟨adj_card G, ?_, ?_, ?_⟩
  · change (∑ _ : (diagram G bound c).V, 4 * (2 : ℝ) ^ t) ≤ _
    rw [Finset.sum_const, Finset.card_univ, hv, nsmul_eq_mul, mul_comm]
    gcongr; norm_num
  · change (∑ _ : (diagram G bound c).V, (4 * (2 : ℝ) ^ t) ^ 2) ≤ _
    rw [Finset.sum_const, Finset.card_univ, hv, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact le_of_eq (by ring)
  · intro v
    change 4 * (2 : ℝ) ^ t ≤ _ ∧ (_ ∨ θ * _ ≤ 4 * (2 : ℝ) ^ t)
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    exact ⟨by rw [le_div_iff₀ (by norm_num)]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) t],
      Or.inr (mul_le_mul_of_nonneg_right hθ (by positivity))⟩

/-- The host cost per station is linear in its arity times the stack
address length. Its degree is bounded independently of that length. -/
theorem initial (G : Diagram F a b) (t h D : ℕ) (θ : ℝ)
    (hu : ∀ v, G.arity v ≤ 2 ^ t) (hD : 8 ≤ D) (hθ : θ ≤ 4) :
    ∃ P : Board F (copies a (2 ^ t * 2 ^ h)) (copies b (2 ^ t * 2 ^ h)) h,
      P.diagram.eval = power G.eval (2 ^ t * 2 ^ h) ∧
      Fintype.card P.V ≤ 2 * G.cost * (t + 1) ∧
      P.Ready 5 D (2 ^ t) (16 * (2 : ℝ) ^ t * P.seats) θ := by
  have bound (v) : dim G v ≤ t := (Nat.clog_le_iff_le_pow (by decide)).mpr (hu v)
  let c : Index t h ≃ Fin (2 ^ t * 2 ^ h) := Fintype.equivOfCardEq (by simp [Index, Cell])
  exact ⟨board G bound c, eval G bound c, card G t, ready G bound c hD hθ⟩

end Unification.OmegaNetworks.Rounds.Stack
end
