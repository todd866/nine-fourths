-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local network namespace and list estimates.
import Unification.OmegaNetworks.Tagged
import Unification.OmegaNetworks.HardTensor
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Bit networks as finite directed multigraphs

Every argument slot belongs either to a named exterior position or to
one end of an internal edge. The two bijections specify this incidence
without requiring a topological order. In particular, loops are allowed.
-/

namespace Unification.OmegaNetworks

structure Diagram (F : Type) (a b : Wire) where
  V : Type
  [fv : Fintype V]
  E : Type
  [fe : Fintype E]
  table : V → Table F
  src : (Σ v, slots (table v).1) ≃ slots a ⊕ E
  dst : (Σ v, slots (table v).2.1) ≃ slots b ⊕ E

attribute [instance] Diagram.fv Diagram.fe

namespace Diagram
variable {F : Type} {a b : Wire} (G : Diagram F a b)

def arity (v : G.V) : ℕ := wd (G.table v).1 + wd (G.table v).2.1
def cost : ℕ := ∑ v, (1 + G.arity v)

def Trivalent : Prop := ∀ v, G.arity v ≤ 3
def Admits (u : ℕ) (L : Set (Table F)) : Prop :=
  ∀ v, G.arity v ≤ u ∧ (G.arity v ≤ 3 ∨ G.table v ∈ L)

def source (e : G.E) : G.V := (G.src.symm (.inr e)).1
def target (e : G.E) : G.V := (G.dst.symm (.inr e)).1

/-- Weight of one station before the internal edge bits are summed. -/
def vertex (x : Val a) (y : Val b) (z : G.E → Bool) (v : G.V) : F :=
  (G.table v).2.2
    ((bits (G.table v).1).symm (fun i => Sum.elim (bits a x) z (G.src ⟨v, i⟩)))
    ((bits (G.table v).2.1).symm (fun i => Sum.elim (bits b y) z (G.dst ⟨v, i⟩)))

noncomputable def eval [Field F] (x : Val a) (y : Val b) : F := by
  classical
  exact ∑ z : G.E → Bool, ∏ v, G.vertex x y z v

end Diagram
end Unification.OmegaNetworks

section
/-! # Comparing size and volume conventions -/

namespace Unification.OmegaNetworks.Diagram

variable {F : Type} {a b : Wire} (G : Diagram F a b)

/-- Each internal edge contributes two argument positions and each
exterior bit contributes one. -/
theorem sum_arity : ∑ v, G.arity v = wd a + wd b + 2 * Fintype.card G.E := by
  have hi := Fintype.card_congr G.src
  have ho := Fintype.card_congr G.dst
  simp only [Fintype.card_sigma, Fintype.card_sum, card_slots] at hi ho
  simp only [arity, Finset.sum_add_distrib]
  omega

theorem cost_eq : G.cost = Fintype.card G.V + wd a + wd b + 2 * Fintype.card G.E := by
  simp [cost, Finset.sum_add_distrib, G.sum_arity, add_assoc]

theorem cost_trivalent (h : G.Trivalent) : G.cost ≤ 4 * Fintype.card G.V := by
  calc
    _ ≤ ∑ _ : G.V, 4 := Finset.sum_le_sum (fun v _ => Nat.add_le_add_left (h v) 1)
    _ = _ := by simp [mul_comm]

/-- Wire-inclusive volume is at most three times vertices plus exterior bits. -/
theorem volume_trivalent (h : G.Trivalent) :
    Fintype.card G.V + Fintype.card G.E + wd a + wd b ≤
      3 * (Fintype.card G.V + wd a + wd b) := by
  have := G.cost_trivalent h
  rw [cost_eq] at this
  omega

end Unification.OmegaNetworks.Diagram
end

section
/-!
# A bipartite presentation

Insert one binary equality table on each internal and external wire.
Each of the original argument positions now has its own edge. All
these edges join an original vertex and a junction. Exterior positions
have distinct equality leaves and even an old loop is subdivided.
-/

namespace Unification.OmegaNetworks.Diagram

variable {F : Type} {a b : Wire} (G : Diagram F a b)

abbrev Joint := slots a ⊕ slots b ⊕ G.E
abbrev End := (slots a ⊕ G.E) ⊕ slots b ⊕ G.E

def junction : G.End → G.Joint
  | .inl (.inl i) => .inl i
  | .inl (.inr e) => .inr (.inr e)
  | .inr (.inl j) => .inr (.inl j)
  | .inr (.inr e) => .inr (.inr e)

def station : G.End → G.V :=
  Sum.elim (fun i => (G.src.symm i).1) (fun j => (G.dst.symm j).1)

private def srcNorm : (slots a ⊕ G.E) ⊕ G.Joint ≃ slots a ⊕ G.End where
  toFun
    | .inl i => .inr (.inl i)
    | .inr (.inl i) => .inl i
    | .inr (.inr j) => .inr (.inr j)
  invFun
    | .inl i => .inr (.inl i)
    | .inr (.inl i) => .inl i
    | .inr (.inr j) => .inr (.inr j)
  left_inv := by rintro (i | i | j) <;> rfl
  right_inv := by rintro (i | i | j) <;> rfl

private def dstNorm : (slots b ⊕ G.E) ⊕ G.Joint ≃ slots b ⊕ G.End where
  toFun
    | .inl j => .inr (.inr j)
    | .inr (.inl i) => .inr (.inl (.inl i))
    | .inr (.inr (.inl j)) => .inl j
    | .inr (.inr (.inr e)) => .inr (.inl (.inr e))
  invFun
    | .inl j => .inr (.inr (.inl j))
    | .inr (.inl (.inl i)) => .inr (.inl i)
    | .inr (.inl (.inr e)) => .inr (.inr (.inr e))
    | .inr (.inr j) => .inl j
  left_inv := by rintro (j | i | j | e) <;> rfl
  right_inv := by rintro (j | (i | e) | j) <;> rfl

abbrev normalized [Field F] : Diagram F a b where
  V := G.V ⊕ G.Joint
  E := G.End
  table := Sum.elim G.table (fun _ => ⟨.bit, .bit, fun i j => if i = j then 1 else 0⟩)
  src := (Equiv.sumSigmaDistrib _).trans
    ((G.src.sumCongr (Equiv.sigmaUnique G.Joint (fun _ => Unit))).trans G.srcNorm)
  dst := (Equiv.sumSigmaDistrib _).trans
    ((G.dst.sumCongr (Equiv.sigmaUnique G.Joint (fun _ => Unit))).trans G.dstNorm)

theorem card_end : Fintype.card G.End = wd a + wd b + 2 * Fintype.card G.E := by
  simp only [End, Fintype.card_sum, card_slots]
  omega

theorem card_joint : Fintype.card G.Joint = wd a + wd b + Fintype.card G.E := by
  simp only [Joint, Fintype.card_sum, card_slots, add_assoc]

variable [Field F]

theorem cost_normalized : G.normalized.cost ≤ 4 * G.cost := by
  rw [cost_eq, cost_eq, Fintype.card_sum, card_joint, card_end]
  omega

theorem allowed_normalized {u : ℕ} {L : Set (Table F)} (hu : 2 ≤ u) (h : G.Admits u L) :
    G.normalized.Admits u L := by
  rintro (v|v)
  · exact h v
  · exact ⟨hu, Or.inl (by change 2 ≤ 3; decide)⟩

theorem trivalent_normalized (h : G.Trivalent) : G.normalized.Trivalent := by
  rintro (v|v)
  · exact h v
  · change 2 ≤ 3
    decide

theorem bipartite (e : G.End) :
    G.normalized.source e = Sum.inl (G.station e) ∧
      G.normalized.target e = Sum.inr (G.junction e) ∨
    G.normalized.target e = Sum.inl (G.station e) ∧
      G.normalized.source e = Sum.inr (G.junction e) := by
  rcases e with (i | e) | (j | e)
  · exact .inl ⟨rfl, rfl⟩
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨rfl, rfl⟩
  · exact .inr ⟨rfl, rfl⟩

theorem normalized_loopless (e : G.End) : G.normalized.source e ≠ G.normalized.target e := by
  rcases G.bipartite e with ⟨h, g⟩ | ⟨g, h⟩ <;> rw [h, g] <;> simp

end Unification.OmegaNetworks.Diagram
end

section
/-! # The degree of an original station in the subdivided network -/

namespace Unification.OmegaNetworks.Diagram

variable {F : Type} {a b : Wire} (G : Diagram F a b)

abbrev Port (v : G.V) := slots (G.table v).1 ⊕ slots (G.table v).2.1

def portEquiv : (Σ v, G.Port v) ≃ G.End :=
  (Equiv.sigmaSumDistrib _ _).trans (G.src.sumCongr G.dst)

theorem station_port (p : Σ v, G.Port v) : G.station (G.portEquiv p) = p.1 := by
  rcases p with ⟨v, i|j⟩
  · exact congrArg Sigma.fst (G.src.symm_apply_apply ⟨v, i⟩)
  · exact congrArg Sigma.fst (G.dst.symm_apply_apply ⟨v, j⟩)

private def atStation (v : G.V) : G.Port v ≃ {p : Σ x, G.Port x // p.1 = v} where
  toFun i := ⟨⟨v, i⟩, rfl⟩
  invFun p := p.2 ▸ p.1.2
  left_inv _ := rfl
  right_inv := by rintro ⟨⟨x, i⟩, rfl⟩; rfl

def incident (v : G.V) : G.Port v ≃ {e : G.End // G.station e = v} :=
  (G.atStation v).trans (G.portEquiv.subtypeEquiv (fun p => by rw [station_port]))

theorem degree [DecidableEq G.V] (v : G.V) :
    Fintype.card {e : G.End // G.station e = v} = G.arity v := by
  rw [← Fintype.card_congr (G.incident v)]
  simp only [Port, Fintype.card_sum, card_slots, arity]

end Unification.OmegaNetworks.Diagram
end

/-!
# Networks with unoriented local functions

Use one owner per port rather than specifying a local port order. Evaluating
a station only needs the values on its own ports. Choosing an enumeration
converts such a description into a diagram with the same edges and weights.
-/

noncomputable section
namespace Unification.OmegaNetworks.Diagram
open Classical

variable {V E I F : Type} [Fintype V] [Fintype E] {a b : Wire}

private abbrev bundle [Fintype I] (f : I → V) (v : V) :=
  word (Fintype.card {i // f i = v})

private def port [Fintype I] (f : I → V) (v : V) :
    slots (bundle f v) ≃ {i // f i = v} :=
  Fintype.equivOfCardEq (by rw [card_slots, wd_word])

private def connect [Fintype I] (f : I → V) : (Σ v, slots (bundle f v)) ≃ I :=
  (Equiv.sigmaCongrRight (port f)).trans (Equiv.sigmaFiberEquiv f)

private def fill [Fintype I] (f : I → V) (v : V) (x : Val (bundle f v)) (i : I) :=
  if h : f i = v then bits (bundle f v) x ((port f v).symm ⟨i, h⟩) else false

omit [Fintype V] in
private theorem fill_read [Fintype I] (f : I → V) (v : V) (x : I → Bool)
    (i : I) (hi : f i = v) :
    fill f v ((bits (bundle f v)).symm (fun j => x (connect f ⟨v, j⟩))) i = x i := by
  rw [fill, dite_eq_left hi, Equiv.apply_symm_apply]
  change x ((port f v) ((port f v).symm ⟨i, hi⟩)).val = _
  rw [Equiv.apply_symm_apply]

variable (src : slots a ⊕ E → V) (dst : slots b ⊕ E → V)
variable (k : V → (slots a ⊕ E → Bool) → (slots b ⊕ E → Bool) → F)

def Local : Prop :=
  ∀ v x y x' y', (∀ i, src i = v → x i = x' i) → (∀ i, dst i = v → y i = y' i) →
    k v x y = k v x' y'

abbrev ofLocal : Diagram F a b where
  V := V
  E := E
  table v := ⟨bundle src v, bundle dst v, fun x y => k v (fill src v x) (fill dst v y)⟩
  src := connect src
  dst := connect dst

theorem arity_ofLocal (v : V) :
    (ofLocal src dst k).arity v =
      Fintype.card {i // src i = v} + Fintype.card {i // dst i = v} := by
  simp only [arity, wd_word]

theorem source_ofLocal (e : E) : (ofLocal src dst k).source e = src (.inr e) := rfl

theorem target_ofLocal (e : E) : (ofLocal src dst k).target e = dst (.inr e) := rfl

theorem vertex_ofLocal (hk : Local src dst k)
    (x : Val a) (y : Val b) (z : E → Bool) (v : V) :
    (ofLocal src dst k).vertex x y z v =
      k v (Sum.elim (bits a x) z) (Sum.elim (bits b y) z) :=
  hk _ _ _ _ _ (fill_read src _ _) (fill_read dst _ _)

variable (G : Diagram F a b)

/-- Allow the two ends of an edge to carry different values until contraction. -/
def weight (v : G.V) (x : slots a ⊕ G.E → Bool) (y : slots b ⊕ G.E → Bool) : F :=
  (G.table v).2.2
    ((bits (G.table v).1).symm (fun i => x (G.src ⟨v, i⟩)))
    ((bits (G.table v).2.1).symm (fun j => y (G.dst ⟨v, j⟩)))

theorem local_weight :
    Local (fun i => (G.src.symm i).1) (fun j => (G.dst.symm j).1) G.weight := by
  intro v x y x' y' hx hy
  unfold weight
  apply congrArg₂ (G.table v).2.2 <;> apply congrArg
  · funext i; exact hx _ (by simp)
  · funext i; exact hy _ (by simp)

/-- Local weights are independent of the chosen enumeration of ports. -/
theorem weight_ofLocal (hk : Local src dst k) (v : V) (x : slots a ⊕ E → Bool)
    (y : slots b ⊕ E → Bool) : (ofLocal src dst k).weight v x y = k v x y :=
  hk _ _ _ _ _ (fill_read src _ _) (fill_read dst _ _)

end Unification.OmegaNetworks.Diagram
end

/-!
# Contracting clusters

Split the old edges into the visible edges and a disjoint family of
edges internal to the clusters. Sum the latter inside each new table.
This identity allows loops, empty clusters and scalar vertices.
-/

noncomputable section
namespace Unification.OmegaNetworks.Diagram
open Classical

variable {F : Type} {a b : Wire} (G : Diagram F a b) (V E : Type)

structure Clustering where
  owner : G.V → V
  hidden : V → Type
  [finite : ∀ v, Fintype (hidden v)]
  edges : E ⊕ (Σ v, hidden v) ≃ G.E
  src_hidden : ∀ v e, owner (G.source (edges (.inr ⟨v, e⟩))) = v
  dst_hidden : ∀ v e, owner (G.target (edges (.inr ⟨v, e⟩))) = v

attribute [instance] Clustering.finite

namespace Clustering

variable {G V E} (C : Clustering G V E)

def src (i : slots a ⊕ E) : V :=
  C.owner (G.src.symm (i.map id (fun e => C.edges (.inl e)))).1

def dst (i : slots b ⊕ E) : V :=
  C.owner (G.dst.symm (i.map id (fun e => C.edges (.inl e)))).1

abbrev Inside := ∀ v, C.hidden v → Bool

private def assignments : (E → Bool) × C.Inside ≃ (G.E → Bool) :=
  ((Equiv.refl _).prodCongr (Equiv.piCurry (fun v (_ : C.hidden v) => Bool)).symm).trans
    ((Equiv.sumArrowEquivProdArrow _ _ _).symm.trans (C.edges.arrowCongr (Equiv.refl _)))

def lift {X : Type} (x : X ⊕ E → Bool) (w : C.Inside) : X ⊕ G.E → Bool :=
  Sum.elim (x ∘ Sum.inl) (C.assignments (x ∘ Sum.inr, w))

private theorem lift_local {X : Type} (o : X ⊕ G.E → V)
    (ho : ∀ v e, o (.inr (C.edges (.inr ⟨v, e⟩))) = v)
    {v : V} {x x' : X ⊕ E → Bool} {w w' : C.Inside}
    (hx : ∀ i, o (i.map id (fun e => C.edges (.inl e))) = v → x i = x' i)
    (hw : w v = w' v) (i : X ⊕ G.E) (hi : o i = v) : C.lift x w i = C.lift x' w' i := by
  rcases i with i|e
  · exact hx (.inl i) hi
  obtain ⟨j, rfl⟩ := C.edges.surjective e
  change Sum.elim (x ∘ Sum.inr) _ (C.edges.symm (C.edges j)) =
    Sum.elim (x' ∘ Sum.inr) _ (C.edges.symm (C.edges j))
  rw [Equiv.symm_apply_apply]
  rcases j with j|⟨u, t⟩
  · exact hx (.inr j) hi
  · rw [ho] at hi
    subst u
    exact congrFun hw t

variable [Field F]

private def term (v : V) (x : slots a ⊕ E → Bool) (y : slots b ⊕ E → Bool)
    (w : C.Inside) : F :=
  ∏ t : {t // C.owner t = v}, G.weight t (C.lift x w) (C.lift y w)

private theorem term_local {v : V} {x x' y y'} {w w' : C.Inside}
    (hx : ∀ i, C.src i = v → x i = x' i) (hy : ∀ i, C.dst i = v → y i = y' i)
    (hw : w v = w' v) : C.term v x y w = C.term v x' y' w' := by
  apply Finset.prod_congr rfl
  intro t _
  apply G.local_weight
  · intro i hi
    exact C.lift_local (fun i => C.owner (G.src.symm i).1) C.src_hidden hx hw i
      ((congrArg C.owner hi).trans t.property)
  · intro i hi
    exact C.lift_local (fun i => C.owner (G.dst.symm i).1) C.dst_hidden hy hw i
      ((congrArg C.owner hi).trans t.property)

private def total (v : V) (x : slots a ⊕ E → Bool) (y : slots b ⊕ E → Bool) : F :=
  ∑ w : C.hidden v → Bool, C.term v x y (Function.update (fun _ _ => false) v w)

private theorem total_local : Local C.src C.dst C.total := by
  intro v x y x' y' hx hy
  exact Finset.sum_congr rfl fun _ _ => C.term_local hx hy rfl

variable [Fintype V] [Fintype E]

abbrev collapse : Diagram F a b := ofLocal C.src C.dst C.total

/-- The local kernel at one cluster uses only its own hidden bits.
It can be read in any port order. -/
theorem weight_collapse (v : V) (x : slots a ⊕ E → Bool) (y : slots b ⊕ E → Bool) :
    C.collapse.weight v x y =
      ∑ z : C.hidden v → Bool, ∏ t : {t // C.owner t = v},
        G.weight t (C.lift x (Function.update (fun _ _ => false) v z))
          (C.lift y (Function.update (fun _ _ => false) v z)) :=
  weight_ofLocal _ _ _ C.total_local _ _ _

theorem eval_collapse : C.collapse.eval = G.eval := by
  funext x y
  have prod_eq (z : E → Bool) :
      (∏ v, C.collapse.vertex x y z v) =
        ∑ w : C.Inside, ∏ v, G.vertex x y (C.assignments (z, w)) v := by
    simp only [collapse, vertex_ofLocal _ _ _ C.total_local, total, Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro w _
    rw [← Fintype.prod_fiberwise C.owner]
    apply Finset.prod_congr rfl
    intro v _
    change C.term v _ _ _ = C.term v (Sum.elim (bits a x) z) (Sum.elim (bits b y) z) w
    exact C.term_local (fun _ _ => rfl) (fun _ _ => rfl) (Function.update_self _ _ _)
  unfold eval
  simp_rw [prod_eq]
  rw [← Equiv.sum_comp C.assignments, Fintype.sum_prod_type]

end Clustering

variable {V} (o : G.V → V)

/-- Keep only wires that cross the partition. -/
abbrev Between := {e : G.E // o (G.source e) ≠ o (G.target e)}

def partition : Clustering G V (G.Between o) where
  owner := o
  hidden v := {e : {e : G.E // o (G.source e) = o (G.target e)} // o (G.source e) = v}
  edges :=
    ((Equiv.refl _).sumCongr (Equiv.sigmaFiberEquiv _)).trans
      ((Equiv.sumComm _ _).trans (Equiv.sumCompl (fun e => o (G.source e) = o (G.target e))))
  src_hidden _ e := e.property
  dst_hidden _ e := e.val.property.symm.trans e.property

variable [Field F] [Fintype V]

abbrev coarsen := (G.partition o).collapse

theorem eval_coarsen : (G.coarsen o).eval = G.eval := (G.partition o).eval_collapse

theorem source_coarsen (e : G.Between o) : (G.coarsen o).source e = o (G.source e) := rfl

theorem target_coarsen (e : G.Between o) : (G.coarsen o).target e = o (G.target e) := rfl

theorem cost_coarsen : (G.coarsen o).cost =
    Fintype.card V + wd a + wd b + 2 * Fintype.card (G.Between o) :=
  (G.coarsen o).cost_eq

end Unification.OmegaNetworks.Diagram
end

/-!
# Expanding a network by a simultaneous wire identity

Cut each edge into two half-edges. Insert the two copies of its bit
into the demand ports of the packet. The new sites and the old stations
are disjoint, even when several demands have a common endpoint.
-/

noncomputable section
namespace Unification.OmegaNetworks.Diagram
open Classical

variable {F : Type} [Field F] {a b : Wire} (G : Diagram F a b)
variable {S I : Type} {J : I → Type} [Fintype S] [Fintype I] [∀ i, Fintype (J i)]
variable {D : G.E → S × S} {W : (i : I) → J i → S × S}

namespace Expansion

abbrev Edge (T : Type) := G.E ⊕ G.E ⊕ T

def src {T : Type} (D : G.E → S × S) (w : T → S × S) : slots a ⊕ Edge G T → G.V ⊕ S
  | .inl i => .inl (G.src.symm (.inl i)).1
  | .inr (.inl e) => .inl (G.source e)
  | .inr (.inr (.inl e)) => .inr (D e).2
  | .inr (.inr (.inr j)) => .inr (w j).1

def dst {T : Type} (D : G.E → S × S) (w : T → S × S) : slots b ⊕ Edge G T → G.V ⊕ S
  | .inl i => .inl (G.dst.symm (.inl i)).1
  | .inr (.inl e) => .inr (D e).1
  | .inr (.inr (.inl e)) => .inl (G.target e)
  | .inr (.inr (.inr j)) => .inr (w j).2

def entry (P : Spectral.Packet.Rule F D W) (i : I) (v : G.V ⊕ S)
    (x : slots a ⊕ Edge G (J i) → Bool) (y : slots b ⊕ Edge G (J i) → Bool) : F :=
  match v with
  | .inl t => G.weight t (Sum.elim (x ∘ Sum.inl) (fun e => x (.inr (.inl e))))
      (Sum.elim (y ∘ Sum.inl) (fun e => y (.inr (.inr (.inl e)))))
  | .inr s => P.entry i s (fun e => y (.inr (.inl e))) (fun e => x (.inr (.inr (.inl e))))
      (fun j => if (W i j).1 = s then x (.inr (.inr (.inr j))) else y (.inr (.inr (.inr j))))

theorem entry_local (P : Spectral.Packet.Rule F D W) (i : I) :
    Local (src G D (W i)) (dst G D (W i)) (entry G P i) := by
  rintro (v|s) x y x' y' hx hy
  · apply G.local_weight
    · rintro (t|e) he
      · exact hx (.inl t) (congrArg Sum.inl he)
      · exact hx (.inr (.inl e)) (congrArg Sum.inl he)
    · rintro (t|e) he
      · exact hy (.inl t) (congrArg Sum.inl he)
      · exact hy (.inr (.inr (.inl e))) (congrArg Sum.inl he)
  · apply P.local'
    · exact fun e he => hy (.inr (.inl e)) (congrArg Sum.inr he)
    · exact fun e he => hx (.inr (.inr (.inl e))) (congrArg Sum.inr he)
    · intro j hj
      by_cases h : (W i j).1 = s
      · simpa only [ite_eq_left h] using hx (.inr (.inr (.inr j))) (congrArg Sum.inr h)
      · simpa only [ite_eq_right h] using hy (.inr (.inr (.inr j))) (congrArg Sum.inr (hj.resolve_left h))

end Expansion

abbrev expanded (P : Spectral.Packet.Rule F D W) (i : I) :=
  ofLocal (Expansion.src G D (W i)) (Expansion.dst G D (W i)) (Expansion.entry G P i)


theorem weight_expanded (P : Spectral.Packet.Rule F D W) (i : I) (v : G.V ⊕ S)
    (x : slots a ⊕ Expansion.Edge G (J i) → Bool)
    (y : slots b ⊕ Expansion.Edge G (J i) → Bool) :
    (G.expanded P i).weight v x y = Expansion.entry G P i v x y :=
  weight_ofLocal _ _ _ (Expansion.entry_local G P i) v x y

private theorem eval_split {U V T : Type} [Fintype U] [Fintype V] [Fintype T]
    (g : G.E ≃ U ⊕ V ⊕ T) (x : Val a) (y : Val b) :
    G.eval x y = ∑ l : U → Bool, ∑ r : V → Bool, ∑ z : T → Bool,
      ∏ v, G.vertex x y (Sum.elim l (Sum.elim r z) ∘ g) v := by
  let e : (G.E → Bool) ≃ (U → Bool) × (V → Bool) × (T → Bool) :=
    ((g.arrowCongr (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow _ _ _)).trans
      ((Equiv.refl _).prodCongr (Equiv.sumArrowEquivProdArrow _ _ _))
  unfold eval
  rw [← Equiv.sum_comp e.symm]
  simp only [Fintype.sum_prod_type]
  rfl

theorem eval_expanded (P : Spectral.Packet.Rule F D W) (x : Val a) (y : Val b) :
    ∑ i, (G.expanded P i).eval x y = G.eval x y := by
  let H (l r : G.E → Bool) := ∏ v, G.weight v (Sum.elim (bits a x) l) (Sum.elim (bits b y) r)
  have each (i : I) : (G.expanded P i).eval x y =
      ∑ l, ∑ r, H l r * ∑ z, ∏ s, P.entry i s l r z := by
    rw [eval_split (G.expanded P i) (U := G.E) (V := G.E) (T := J i) (Equiv.refl _)]
    simp_rw [expanded, vertex_ofLocal _ _ _ (Expansion.entry_local G P i)]
    refine Finset.sum_congr rfl fun l _ => ?_
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Fintype.prod_sum_type]
    simp only [Expansion.entry, Function.comp_apply, Equiv.refl_apply, Sum.elim_inl, Sum.elim_inr, ite_self]
    rfl
  simp_rw [each]
  rw [Finset.sum_comm]
  unfold eval
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, ← P.eval]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rfl

end Unification.OmegaNetworks.Diagram
end

/-!
# Contracting a summand of the simultaneous wire identity

The partition may depend on the selector. When each cut end meets its
assigned packet site, the surviving graph has just the crossing supplies.
-/

noncomputable section
namespace Unification.OmegaNetworks.Diagram
open Classical

variable {F : Type} [Field F] {a b : Wire} (G : Diagram F a b)
variable {S I : Type} {J : I → Type} [Fintype S] [Fintype I] [∀ i, Fintype (J i)]
variable {D : G.E → S × S} {W : (i : I) → J i → S × S} (P : Spectral.Packet.Rule F D W)
variable {V : Type} [Fintype V] (o : I → G.V → V) (q : I → S → V)

abbrev replaced (i : I) := (G.expanded P i).coarsen (Sum.elim (o i) (q i))

theorem eval_replaced (x : Val a) (y : Val b) :
    ∑ i, (G.replaced P o q i).eval x y = G.eval x y := by
  simp only [replaced, eval_coarsen, eval_expanded]

def Aligned (D : G.E → S × S) : Prop :=
  ∀ i e, o i (G.source e) = q i (D e).1 ∧ o i (G.target e) = q i (D e).2

abbrev Cut (i : I) := {e : J i // q i (W i e).1 ≠ q i (W i e).2}

def cutEdges (h : G.Aligned o q D) (i : I) :
    Cut (W := W) q i ≃ (G.replaced P o q i).E := by
  let f : Cut (W := W) q i → (G.replaced P o q i).E :=
    fun e => ⟨.inr (.inr e.val), e.property⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro e t he
    exact Subtype.ext (Sum.inr.inj (Sum.inr.inj (congrArg Subtype.val he)))
  · rintro ⟨e | e | j, he⟩
    · exact (he (h i e).1).elim
    · exact (he (h i e).2.symm).elim
    · exact ⟨⟨j, he⟩, rfl⟩

theorem source_cut (h : G.Aligned o q D) (i : I) (e : Cut (W := W) q i) :
    (G.replaced P o q i).source (G.cutEdges P o q h i e) = q i (W i e).1 := rfl

theorem target_cut (h : G.Aligned o q D) (i : I) (e : Cut (W := W) q i) :
    (G.replaced P o q i).target (G.cutEdges P o q h i e) = q i (W i e).2 := rfl

theorem cost_replaced (h : G.Aligned o q D) (i : I) :
    (G.replaced P o q i).cost =
      Fintype.card V + wd a + wd b + 2 * Fintype.card (Cut (W := W) q i) := by
  rw [cost_eq, Fintype.card_congr (G.cutEdges P o q h i)]

theorem source_exterior (i : I) (t : slots a) :
    ((G.replaced P o q i).src.symm (.inl t)).1 = o i (G.src.symm (.inl t)).1 := rfl

theorem target_exterior (i : I) (t : slots b) :
    ((G.replaced P o q i).dst.symm (.inl t)).1 = o i (G.dst.symm (.inl t)).1 := rfl

omit [Fintype V] in
private theorem ends_le {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    (u : X ⊕ Y → V) (f : X → V) (g : Z → V) (m : Y ↪ Z)
    (he : ∀ x, u (.inl x) = f x) (hi : ∀ y, u (.inr y) = g (m y)) (v : V) :
    Fintype.card {t // u t = v} ≤ Fintype.card {t // f t = v} + Fintype.card {t // g t = v} := by
  let p : {t // u t = v} → {t // f t = v} ⊕ {t // g t = v}
    | ⟨.inl x, h⟩ => .inl ⟨x, (he x).symm.trans h⟩
    | ⟨.inr y, h⟩ => .inr ⟨m y, (hi y).symm.trans h⟩
  rw [← Fintype.card_sum]
  apply Fintype.card_le_of_injective p
  rintro ⟨x|y, h⟩ ⟨x'|y', h'⟩ eq
  · exact Subtype.ext (congrArg Sum.inl (congrArg Subtype.val (Sum.inl.inj eq)))
  · cases eq
  · cases eq
  · exact Subtype.ext (congrArg Sum.inr (m.injective (congrArg Subtype.val (Sum.inr.inj eq))))

/-- Including all local supplies only increases the bound on a cluster's arity. -/
theorem arity_replaced (h : G.Aligned o q D) (i : I) (v : V) :
    (G.replaced P o q i).arity v ≤
      (Fintype.card {t : slots a // o i (G.src.symm (.inl t)).1 = v} +
       Fintype.card {t : slots b // o i (G.dst.symm (.inl t)).1 = v}) +
      (Fintype.card {e : J i // q i (W i e).1 = v} +
       Fintype.card {e : J i // q i (W i e).2 = v}) := by
  let c := (G.expanded P i).partition (Sum.elim (o i) (q i))
  let inj := (G.cutEdges P o q h i).symm.toEmbedding.trans
    (Function.Embedding.subtype (fun j : J i => q i (W i j).1 ≠ q i (W i j).2))
  have h₁ := ends_le c.src (fun t => o i (G.src.symm (.inl t)).1) (fun e => q i (W i e).1) inj
    (fun _ => rfl) (fun e => by
      obtain ⟨t, rfl⟩ := (G.cutEdges P o q h i).surjective e
      simp only [inj, Function.Embedding.trans_apply, Equiv.toEmbedding_apply, Equiv.symm_apply_apply,
        Function.Embedding.subtype_apply]
      rfl) v
  have h₂ := ends_le c.dst (fun t => o i (G.dst.symm (.inl t)).1) (fun e => q i (W i e).2) inj
    (fun _ => rfl) (fun e => by
      obtain ⟨t, rfl⟩ := (G.cutEdges P o q h i).surjective e
      simp only [inj, Function.Embedding.trans_apply, Equiv.toEmbedding_apply, Equiv.symm_apply_apply,
        Function.Embedding.subtype_apply]
      rfl) v
  change (ofLocal c.src c.dst _).arity v ≤ _
  rw [arity_ofLocal]
  exact (Nat.add_le_add h₁ h₂).trans_eq (add_add_add_comm _ _ _ _)

end Unification.OmegaNetworks.Diagram
end

section
/-! # Subdivision preserves the contraction in every characteristic -/

namespace Unification.OmegaNetworks.Diagram

variable {F : Type} [Field F] {a b : Wire} (G : Diagram F a b) (x : Val a) (y : Val b)

private def inflate (s : G.E → Bool) : G.End → Bool :=
  Sum.elim (Sum.elim (bits a x) s) (Sum.elim (bits b y) s)

private theorem joint_one (s : G.E → Bool) (j : G.Joint) :
    G.normalized.vertex x y (G.inflate x y s) (.inr j) = 1 := by
  rcases j with i | j | e
  · change (if bits a x i = bits a x i then 1 else 0) = 1
    simp
  · change (if bits b y j = bits b y j then 1 else 0) = 1
    simp
  · change (if s e = s e then 1 else 0) = 1
    simp

private theorem product_inflate (s : G.E → Bool) :
    ∏ v, G.normalized.vertex x y (G.inflate x y s) v = ∏ v, G.vertex x y s v := by
  rw [Fintype.prod_sum_type]
  have hj : (∏ j : G.Joint, G.normalized.vertex x y (G.inflate x y s) (.inr j)) = 1 :=
    Finset.prod_eq_one (fun j _ => G.joint_one x y s j)
  rw [hj, mul_one]
  rfl

private theorem exists_inflate (z : G.End → Bool)
    (hz : ∏ v, G.normalized.vertex x y z v ≠ 0) :
    ∃ s, G.inflate x y s = z := by
  classical
  have ne (j : G.Joint) := Finset.prod_ne_zero_iff.mp hz (.inr j) (Finset.mem_univ _)
  refine ⟨fun e => z (.inl (.inr e)), funext ?_⟩
  rintro ((i|e)|(j|e))
  · have h := ne (.inl i)
    change (if bits a x i = z (.inl (.inl i)) then (1 : F) else 0) ≠ 0 at h
    simpa [inflate] using h
  · rfl
  · have h := ne (.inr (.inl j))
    change (if z (.inr (.inl j)) = bits b y j then (1 : F) else 0) ≠ 0 at h
    simpa [inflate, eq_comm] using h
  · have h := ne (.inr (.inr e))
    change (if z (.inr (.inr e)) = z (.inl (.inr e)) then (1 : F) else 0) ≠ 0 at h
    simpa [inflate, eq_comm] using h

/-- Any nonzero assignment agrees on both halves of every subdivided
edge, so it comes from a unique assignment of the original edges. -/
theorem eval_normalized : G.normalized.eval x y = G.eval x y := by
  classical
  unfold eval
  let _ : DecidableEq G.End := fun _ _ => Classical.propDecidable _
  let e : (G.E → Bool) ↪ (G.End → Bool) := ⟨G.inflate x y,
    fun _ _ h => funext (fun i => congrFun h (.inl (.inr i)))⟩
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)), Finset.sum_map]
  · exact Finset.sum_congr rfl (fun s _ => G.product_inflate x y s)
  · intro z _ h
    by_contra hn
    obtain ⟨s, rfl⟩ := G.exists_inflate x y z hn
    exact h (Finset.mem_map.mpr ⟨s, Finset.mem_univ s, rfl⟩)

end Unification.OmegaNetworks.Diagram
end

/-! # Contracting a self-loop inside its station's table -/

noncomputable section
namespace Unification.OmegaNetworks.Diagram
open Finset
open scoped Classical

variable {F : Type} {a b : Wire} (G : Diagram F a b)

private abbrev Cross := {e : G.E // G.source e ≠ G.target e}
private abbrev Loop (v : G.V) := {e : G.E // G.source e = v ∧ G.target e = v}

private def loopSrc : slots a ⊕ G.Cross → G.V :=
  Sum.elim (fun i => (G.src.symm (.inl i)).1) (fun e => G.source e.val)

private def loopDst : slots b ⊕ G.Cross → G.V :=
  Sum.elim (fun i => (G.dst.symm (.inl i)).1) (fun e => G.target e.val)

private def extendPort {I : Type} (v : G.V) (z : I ⊕ G.Cross → Bool)
    (l : G.Loop v → Bool) : I ⊕ G.E → Bool
  | .inl i => z (.inl i)
  | .inr e => if h : G.source e ≠ G.target e then z (.inr ⟨e, h⟩)
    else if hv : G.source e = v ∧ G.target e = v then l ⟨e, hv⟩ else false

variable [Field F]

private def loopWeight (v : G.V) (x : slots a ⊕ G.Cross → Bool) (y : slots b ⊕ G.Cross → Bool) : F :=
  ∑ l : G.Loop v → Bool, G.weight v (G.extendPort v x l) (G.extendPort v y l)

private theorem loopWeight_local : Local G.loopSrc G.loopDst G.loopWeight := by
  intro v x y x' y' hx hy
  apply sum_congr rfl
  intro l _
  apply G.local_weight
  · rintro (i|e) hi
    · exact hx (.inl i) hi
    · by_cases h : G.source e ≠ G.target e
      · simpa only [extendPort, dite_eq_left h] using hx (.inr ⟨e, h⟩) hi
      · simp only [extendPort, dite_eq_right h]
  · rintro (i|e) hi
    · exact hy (.inl i) hi
    · by_cases h : G.source e ≠ G.target e
      · simpa only [extendPort, dite_eq_left h] using hy (.inr ⟨e, h⟩) hi
      · simp only [extendPort, dite_eq_right h]

/-- The vertex indices and exterior ports stay in place. Every self-loop
is summed inside a single table, with no scalar divisions. -/
abbrev removeLoops : Diagram F a b := ofLocal G.loopSrc G.loopDst G.loopWeight

theorem removeLoops_loopless (e : G.removeLoops.E) : G.removeLoops.source e ≠ G.removeLoops.target e := e.2

theorem arity_removeLoops (v : G.V) : G.removeLoops.arity v ≤ G.arity v := by
  let c : G.Cross ↪ G.E := ⟨Subtype.val, Subtype.val_injective⟩
  let f := ((Function.Embedding.refl (slots a)).sumMap c).sumMap
    ((Function.Embedding.refl (slots b)).sumMap c)
  have same (p : G.removeLoops.End) : G.station (f p) = G.removeLoops.station p := by
    rcases p with (p|p)|(p|p) <;> rfl
  rw [← G.degree, ← G.removeLoops.degree]
  apply Fintype.card_le_of_injective
    (fun p : {p : G.removeLoops.End // G.removeLoops.station p = v} =>
      (⟨f p.val, (same p.val).trans p.property⟩ : {p : G.End // G.station p = v}))
  intro p q hpq
  exact Subtype.ext (f.injective (congrArg Subtype.val hpq))

private def fuse (z : G.Cross → Bool) (l : ∀ v, G.Loop v → Bool) (e : G.E) : Bool :=
  if h : G.source e ≠ G.target e then z ⟨e, h⟩
  else l (G.source e) ⟨e, rfl, (not_ne_iff.mp h).symm⟩

private def split : (G.E → Bool) ≃ (G.Cross → Bool) × (∀ v, G.Loop v → Bool) where
  toFun z := (fun e => z e.val, fun _ e => z e.val)
  invFun p := G.fuse p.1 p.2
  left_inv z := by
    funext e
    by_cases h : G.source e ≠ G.target e <;> simp [fuse, h]
  right_inv p := by
    apply Prod.ext
    · funext e
      simp [fuse, e.property]
    · funext v e
      rcases e with ⟨e, h₁, h₂⟩
      have he : G.source e = G.target e := h₁.trans h₂.symm
      subst v
      simp [fuse, he]

omit [Field F] in
private theorem read_fuse {I : Type} (f : G.E → G.V) (hf : f = G.source ∨ f = G.target)
    (x : I → Bool) (z : G.Cross → Bool) (l : ∀ v, G.Loop v → Bool) (v : G.V) (e : G.E)
    (he : f e = v) :
    G.extendPort v (Sum.elim x z) (l v) (.inr e) = G.fuse z l e := by
  by_cases h : G.source e ≠ G.target e
  · simp [extendPort, fuse, h]
  · have H : G.source e = G.target e := not_ne_iff.mp h
    have h₁ : G.source e = v := by rcases hf with rfl|rfl <;> simpa [H] using he
    have hv : G.source e = v ∧ G.target e = v := ⟨h₁, H.symm.trans h₁⟩
    rw [extendPort, dite_eq_right h, dite_eq_left hv, fuse, dite_eq_right h]
    cases h₁
    rfl

set_option maxHeartbeats 1500000 in
theorem eval_removeLoops : G.removeLoops.eval = G.eval := by
  classical
  let : DecidableEq G.Cross := fun _ _ => Classical.propDecidable _
  funext x y
  rw [eval, eval]
  calc
    (∑ z : G.Cross → Bool, ∏ v, G.removeLoops.vertex x y z v) =
        ∑ z : G.Cross → Bool, ∑ l : ∀ v, G.Loop v → Bool, ∏ v,
          G.weight v (G.extendPort v (Sum.elim (bits a x) z) (l v))
            (G.extendPort v (Sum.elim (bits b y) z) (l v)) := by
      apply sum_congr rfl
      intro z _
      simp only [vertex_ofLocal _ _ _ G.loopWeight_local, loopWeight]
      exact Fintype.prod_sum _
    _ = ∑ z : G.Cross → Bool, ∑ l : ∀ v, G.Loop v → Bool, ∏ v, G.vertex x y (G.fuse z l) v := by
      apply sum_congr rfl
      intro z _
      apply sum_congr rfl
      intro l _
      apply prod_congr rfl
      intro v _
      change G.weight v _ _ = G.weight v (Sum.elim (bits a x) (G.fuse z l))
        (Sum.elim (bits b y) (G.fuse z l))
      apply G.local_weight
      · rintro (i|e) hi
        · rfl
        · exact G.read_fuse G.source (.inl rfl) _ z l v e hi
      · rintro (i|e) hi
        · rfl
        · exact G.read_fuse G.target (.inr rfl) _ z l v e hi
    _ = _ := by
      let f (p : (G.Cross → Bool) × (∀ v, G.Loop v → Bool)) :=
        ∏ v, G.vertex x y (G.fuse p.1 p.2) v
      calc
        _ = ∑ p, f p := (Fintype.sum_prod_type f).symm
        _ = _ := Fintype.sum_equiv G.split.symm _ _ (fun _ => rfl)

end Unification.OmegaNetworks.Diagram
end

section
/-!
# Realizing a directed multigraph by structural network operations

Juxtapose the tables, keeping track of where each argument slot went.
Reorder the slots to expose the exterior bits and a copy of the internal
edge bundle on each side. One trace now sums over all edge assignments.
-/

namespace Unification.OmegaNetworks.Diagram

variable {V : Type} (T : V → Wire)

/-- A bundle containing exactly the argument positions indexed by `s`. -/
private structure Bundle (s : Finset V) where
  wire : Wire
  slot : slots wire → Σ v, slots (T v)
  inj : Function.Injective slot
  image : ∀ i, (∃ j, slot j = i) ↔ i.1 ∈ s

namespace Bundle

private def empty : Bundle T ∅ where
  wire := .unit
  slot := Empty.elim
  inj i := i.elim
  image i := by simp

variable {T} {s : Finset V}

private def cons [DecidableEq V] (v : V) (hv : v ∉ s) (b : Bundle T s) :
    Bundle T (insert v s) where
  wire := .pair (T v) b.wire
  slot := Sum.elim (fun i => ⟨v, i⟩) b.slot
  inj := by
    have h (i) : (b.slot i).1 ≠ v := fun e => hv (e ▸ (b.image _).mp ⟨i, rfl⟩)
    rintro (i | i) (j | j) he
    · cases he; rfl
    · exact (h j (congrArg Sigma.fst he.symm)).elim
    · exact (h i (congrArg Sigma.fst he)).elim
    · exact congrArg Sum.inr (b.inj he)
  image := by
    rintro ⟨w, i⟩
    rw [Finset.mem_insert, ← b.image]
    constructor
    · rintro ⟨j | j, he⟩
      · exact .inl (congrArg Sigma.fst he.symm)
      · exact .inr ⟨j, he⟩
    · rintro (rfl | ⟨j, he⟩)
      · exact ⟨.inl i, rfl⟩
      · exact ⟨.inr j, he⟩

private def read (b : Bundle T s) (x : (Σ v, slots (T v)) → Bool) : Val b.wire :=
  (bits b.wire).symm (x ∘ b.slot)

private noncomputable def equiv [Fintype V] (b : Bundle T Finset.univ) :
    slots b.wire ≃ Σ v, slots (T v) :=
  Equiv.ofBijective b.slot ⟨b.inj, fun i => (b.image i).mpr (Finset.mem_univ _)⟩

end Bundle

variable {F : Type} [Field F] {a b : Wire}

theorem realize
    (N : (a b : Wire) → (Val a → Val b → F) → ℕ → Prop)
    (empty : N .unit .unit (fun _ _ => 1) 0)
    (par : ∀ {a b c d k l m n}, N a b k m → N c d l n →
      N (.pair a c) (.pair b d) (fun x y => k x.1 y.1 * l x.2 y.2) (m + n))
    (pre : ∀ {a b c f k m}, N b c k m → Rewire a b f → N a c (fun x y => k (f x) y) m)
    (post : ∀ {a b c f k m}, N a b k m → Rewire c b f → N a c (fun x y => k x (f y)) m)
    (trace : ∀ {a b c k m}, N (.pair a c) (.pair b c) k m →
      N a b (fun x y => ∑ z : Val c, k (x, z) (y, z)) m)
    (G : Diagram F a b) (m : G.V → ℕ)
    (ht : ∀ v, N (G.table v).1 (G.table v).2.1 (G.table v).2.2 (m v)) :
    N a b G.eval (∑ v, m v) := by
  classical
  let A v := (G.table v).1
  let B v := (G.table v).2.1
  have collect (s : Finset G.V) :
      ∃ (u : Bundle A s) (v : Bundle B s) (k : Val u.wire → Val v.wire → F),
        N u.wire v.wire k (∑ i ∈ s, m i) ∧
        ∀ x y z, k (u.read (Sum.elim (bits a x) z ∘ G.src))
          (v.read (Sum.elim (bits b y) z ∘ G.dst)) = ∏ i ∈ s, G.vertex x y z i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨.empty A, .empty B, _, empty, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨u, v, k, hk, he⟩ := ih
      rw [Finset.sum_insert hi]
      refine ⟨u.cons i hi, v.cons i hi, _, par (ht i) hk, ?_⟩
      intro x y z
      rw [Finset.prod_insert hi, ← he]
      rfl
  obtain ⟨u, v, k, hk, he⟩ := collect Finset.univ
  obtain ⟨c, hc⟩ : ∃ c, wd c = Fintype.card G.E := ⟨_, wd_word _⟩
  let e : G.E ≃ slots c := Fintype.equivOfCardEq ((card_slots c).trans hc).symm
  let h := (bits c).trans (e.symm.arrowCongr (Equiv.refl Bool))
  let index {T : G.V → Wire} {d : Wire} (w : Bundle T Finset.univ)
      (t : (Σ v, slots (T v)) ≃ slots d ⊕ G.E) : slots w.wire ≃ slots (.pair d c) :=
    (w.equiv.trans t).trans ((Equiv.refl _).sumCongr e)
  have read {T : G.V → Wire} {d : Wire} (w : Bundle T Finset.univ)
      (t : (Σ v, slots (T v)) ≃ slots d ⊕ G.E) (x : Val d) (z : Val c) :
      reindex (index w t) (x, z) = w.read (Sum.elim (bits d x) (h z) ∘ t) := by
    unfold reindex Bundle.read
    congr 1
    funext i
    change Sum.elim (bits d x) (bits c z) ((Sum.map id e) (t (w.slot i))) =
      Sum.elim (bits d x) (h z) (t (w.slot i))
    cases t (w.slot i) <;> rfl
  have eqn : G.eval = fun x y => ∑ z : Val c,
      k (reindex (index u G.src) (x, z)) (reindex (index v G.dst) (y, z)) := by
    funext x y
    simp_rw [read, he]
    exact (Equiv.sum_comp h _).symm
  rw [eqn]
  exact trace (post (pre hk (rewire_reindex (index u G.src))) (rewire_reindex (index v G.dst)))

theorem net (G : Diagram F a b) (h : G.Trivalent) :
    Net F a b G.eval (Fintype.card G.V) := by
  simpa using realize (Net F) Net.empty Net.par Net.pre Net.post Net.trace G
    (fun _ => 1) (fun i => Net.table _ _ _ (h i))

theorem wide (G : Diagram F a b) {u : ℕ} {L : Set (Table F)} (h : G.Admits u L) :
    Wide F u L a b G.eval G.cost :=
  realize (Wide F u L) Wide.empty Wide.par Wide.pre Wide.post Wide.trace G
    (fun i => 1 + G.arity i) (fun i => Wide.table _ _ _ (h i).1 (h i).2)

end Unification.OmegaNetworks.Diagram
end

section
/-! # Disjoint unions of networks -/

namespace Unification.OmegaNetworks.Diagram

variable {F : Type} {a b c d : Wire} (G : Diagram F a b) (H : Diagram F c d)

abbrev par : Diagram F (.pair a c) (.pair b d) where
  V := G.V ⊕ H.V
  E := G.E ⊕ H.E
  table := Sum.elim G.table H.table
  src := (Equiv.sumSigmaDistrib _).trans ((G.src.sumCongr H.src).trans (Equiv.sumSumSumComm _ _ _ _))
  dst := (Equiv.sumSigmaDistrib _).trans ((G.dst.sumCongr H.dst).trans (Equiv.sumSumSumComm _ _ _ _))

theorem cost_par : (G.par H).cost = G.cost + H.cost :=
  Fintype.sum_sum_type _

theorem card_par : Fintype.card (G.par H).V = Fintype.card G.V + Fintype.card H.V :=
  Fintype.card_sum

theorem allowed_par {u : ℕ} {L : Set (Table F)} (hg : G.Admits u L) (hh : H.Admits u L) :
    (G.par H).Admits u L := by
  rintro (i | i)
  · exact hg i
  · exact hh i

theorem trivalent_par (hg : G.Trivalent) (hh : H.Trivalent) : (G.par H).Trivalent := by
  rintro (i | i)
  · exact hg i
  · exact hh i

private theorem value_left {A B : Wire} {X Y : Type} (x : Val (.pair A B))
    (s : X → Bool) (t : Y → Bool) (i : slots A ⊕ X) :
    Sum.elim (bits (.pair A B) x) (Sum.elim s t)
      (Equiv.sumSumSumComm (slots A) X (slots B) Y (.inl i)) = Sum.elim (bits A x.1) s i := by
  cases i <;> rfl

private theorem value_right {A B : Wire} {X Y : Type} (x : Val (.pair A B))
    (s : X → Bool) (t : Y → Bool) (i : slots B ⊕ Y) :
    Sum.elim (bits (.pair A B) x) (Sum.elim s t)
      (Equiv.sumSumSumComm (slots A) X (slots B) Y (.inr i)) = Sum.elim (bits B x.2) t i := by
  cases i <;> rfl

theorem vertex_left (x : Val (.pair a c)) (y : Val (.pair b d))
    (s : G.E → Bool) (t : H.E → Bool) (v : G.V) :
    (G.par H).vertex x y (Sum.elim s t) (.inl v) = G.vertex x.1 y.1 s v := by
  unfold vertex
  apply congrArg₂ (G.table v).2.2
  · exact congrArg (bits (G.table v).1).symm (funext fun i => value_left x s t (G.src ⟨v, i⟩))
  · exact congrArg (bits (G.table v).2.1).symm (funext fun i => value_left y s t (G.dst ⟨v, i⟩))

theorem vertex_right (x : Val (.pair a c)) (y : Val (.pair b d))
    (s : G.E → Bool) (t : H.E → Bool) (v : H.V) :
    (G.par H).vertex x y (Sum.elim s t) (.inr v) = H.vertex x.2 y.2 t v := by
  unfold vertex
  apply congrArg₂ (H.table v).2.2
  · exact congrArg (bits (H.table v).1).symm (funext fun i => value_right x s t (H.src ⟨v, i⟩))
  · exact congrArg (bits (H.table v).2.1).symm (funext fun i => value_right y s t (H.dst ⟨v, i⟩))

theorem eval_par [Field F] (x : Val (.pair a c)) (y : Val (.pair b d)) :
    (G.par H).eval x y = G.eval x.1 y.1 * H.eval x.2 y.2 := by
  classical
  unfold eval
  let _ : DecidableEq (G.E ⊕ H.E) := fun _ _ => Classical.propDecidable _
  let e := (Equiv.sumPiEquivProdPi (fun _ : G.E ⊕ H.E => Bool)).symm
  rw [← e.sum_comp, Fintype.sum_prod_type, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro t _
  change (∏ v, (G.par H).vertex x y (Sum.elim s t) v) = _
  rw [Fintype.prod_sum_type]
  exact congrArg₂ (· * ·)
    (Finset.prod_congr rfl (fun v _ => vertex_left G H x y s t v))
    (Finset.prod_congr rfl (fun v _ => vertex_right G H x y s t v))

end Unification.OmegaNetworks.Diagram
end

section
/-! # Closing and permuting exterior slots -/

namespace Unification.OmegaNetworks.Diagram

variable {F : Type} {a b c d : Wire}

abbrev close (G : Diagram F (.pair a c) (.pair b c)) : Diagram F a b where
  V := G.V
  E := slots c ⊕ G.E
  table := G.table
  src := G.src.trans (Equiv.sumAssoc _ _ _)
  dst := G.dst.trans (Equiv.sumAssoc _ _ _)

private theorem value_close {E : Type} (x : Val a) (z : Val c)
    (s : E → Bool) (i : (slots a ⊕ slots c) ⊕ E) :
    Sum.elim (bits a x) (Sum.elim (bits c z) s) (Equiv.sumAssoc _ _ _ i) =
      Sum.elim (bits (.pair a c) (x, z)) s i := by
  rcases i with (i | i) | i <;> rfl

theorem vertex_close (G : Diagram F (.pair a c) (.pair b c))
    (x : Val a) (y : Val b) (z : Val c) (s : G.E → Bool) (v : G.V) :
    G.close.vertex x y (Sum.elim (bits c z) s) v = G.vertex (x, z) (y, z) s v := by
  unfold vertex
  apply congrArg₂ (G.table v).2.2
  · exact congrArg (bits (G.table v).1).symm (funext fun i => value_close x z s (G.src ⟨v, i⟩))
  · exact congrArg (bits (G.table v).2.1).symm (funext fun i => value_close y z s (G.dst ⟨v, i⟩))

theorem eval_close [Field F] (G : Diagram F (.pair a c) (.pair b c)) (x : Val a) (y : Val b) :
    G.close.eval x y = ∑ z : Val c, G.eval (x, z) (y, z) := by
  classical
  unfold eval
  let _ : DecidableEq (slots c ⊕ G.E) := fun _ _ => Classical.propDecidable _
  let e := ((bits c).prodCongr (Equiv.refl (G.E → Bool))).trans
    (Equiv.sumPiEquivProdPi (fun _ : slots c ⊕ G.E => Bool)).symm
  rw [← e.sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro s _
  exact Finset.prod_congr rfl (fun v _ => vertex_close G x y z s v)

abbrev rename (G : Diagram F a b) (f : slots a ≃ slots c) (g : slots b ≃ slots d) :
    Diagram F c d where
  V := G.V
  E := G.E
  table := G.table
  src := G.src.trans (f.sumCongr (.refl _))
  dst := G.dst.trans (g.sumCongr (.refl _))

private theorem value_rename {E : Type} (f : slots a ≃ slots c) (x : Val c)
    (s : E → Bool) (i : slots a ⊕ E) :
    Sum.elim (bits c x) s ((f.sumCongr (.refl _)) i) = Sum.elim (bits a (reindex f x)) s i := by
  rcases i with i | i
  · exact (bits_reindex f x i).symm
  · rfl

theorem eval_rename [Field F] (G : Diagram F a b) (f : slots a ≃ slots c) (g : slots b ≃ slots d)
    (x : Val c) (y : Val d) : (G.rename f g).eval x y = G.eval (reindex f x) (reindex g y) := by
  classical
  unfold eval
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.prod_congr rfl
  intro v _
  unfold vertex
  apply congrArg₂ (G.table v).2.2
  · exact congrArg (bits (G.table v).1).symm (funext fun i => value_rename f x s (G.src ⟨v, i⟩))
  · exact congrArg (bits (G.table v).2.1).symm (funext fun i => value_rename g y s (G.dst ⟨v, i⟩))

end Unification.OmegaNetworks.Diagram
end

section
/-! # Networks with zero or one station -/

namespace Unification.OmegaNetworks.Diagram

variable {F : Type} {a b : Wire}

abbrev empty (F : Type) : Diagram F .unit .unit where
  V := Empty
  E := Empty
  table := Empty.elim
  src := ⟨fun i => i.1.elim, Sum.elim Empty.elim Empty.elim,
    fun i => i.1.elim, fun i => (Sum.elim id id i).elim⟩
  dst := ⟨fun i => i.1.elim, Sum.elim Empty.elim Empty.elim,
    fun i => i.1.elim, fun i => (Sum.elim id id i).elim⟩

theorem eval_empty [Field F] (x y : Val .unit) : (empty F).eval x y = 1 := by
  simp [eval]

private def singlePort (X : Type) : (Σ _ : Unit, X) ≃ X ⊕ Empty :=
  ⟨fun i => .inl i.2, Sum.elim (fun i => ⟨(), i⟩) Empty.elim,
    fun _ => rfl, by rintro (i|i); rfl; exact i.elim⟩

abbrev single (k : Val a → Val b → F) : Diagram F a b where
  V := Unit
  E := Empty
  table _ := ⟨a, b, k⟩
  src := singlePort _
  dst := singlePort _

theorem eval_single [Field F] (k : Val a → Val b → F) (x : Val a) (y : Val b) :
    (single k).eval x y = k x y := by
  unfold eval
  rw [Fintype.sum_unique, Fintype.prod_unique]
  change k ((bits a).symm (bits a x)) ((bits b).symm (bits b y)) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

end Unification.OmegaNetworks.Diagram
end

section
/-! # From compositional networks to indexed wiring diagrams -/

namespace Unification.OmegaNetworks

variable {F : Type} [Field F] {a b c d : Wire} {m n : ℕ}

private def Presents (P : Table F → Prop) (price : Table F → ℕ)
    (a b : Wire) (k : Val a → Val b → F) (m : ℕ) : Prop :=
  ∃ G : Diagram F a b, G.eval = k ∧ (∀ v, P (G.table v)) ∧ ∑ v, price (G.table v) = m

namespace Presents

variable {P : Table F → Prop} {price : Table F → ℕ} {k : Val a → Val b → F}

private theorem empty : Presents P price .unit .unit (fun _ _ => 1) 0 :=
  ⟨.empty F, funext fun x => funext (Diagram.eval_empty x), fun v => v.elim, by simp⟩

private theorem table (h : P ⟨a, b, k⟩) : Presents P price a b k (price ⟨a, b, k⟩) :=
  ⟨.single k, funext fun x => funext (Diagram.eval_single k x), fun _ => h, Fintype.sum_unique _⟩

private theorem par {l : Val c → Val d → F}
    (h : Presents P price a b k m) (g : Presents P price c d l n) :
    Presents P price (.pair a c) (.pair b d) (fun x y => k x.1 y.1 * l x.2 y.2) (m + n) := by
  obtain ⟨G, rfl, hk, rfl⟩ := h
  obtain ⟨H, rfl, hl, rfl⟩ := g
  refine ⟨G.par H, funext fun x => funext (Diagram.eval_par G H x), ?_, Fintype.sum_sum_type _⟩
  rintro (v | v)
  · exact hk v
  · exact hl v

private theorem trace {l : Val (.pair a c) → Val (.pair b c) → F}
    (h : Presents P price (.pair a c) (.pair b c) l m) :
    Presents P price a b (fun x y => ∑ z : Val c, l (x, z) (y, z)) m := by
  obtain ⟨G, rfl, hp, hm⟩ := h
  exact ⟨G.close, funext fun x => funext (G.eval_close x), hp, hm⟩

private theorem rename {f : Val c → Val a} {g : Val d → Val b}
    (h : Presents P price a b k m) (hf : Rewire c a f) (hg : Rewire d b g) :
    Presents P price c d (fun x y => k (f x) (g y)) m := by
  obtain ⟨G, rfl, hp, hm⟩ := h
  obtain ⟨f, rfl⟩ := hf.reindex_exists
  obtain ⟨g, rfl⟩ := hg.reindex_exists
  exact ⟨G.rename f g, funext fun x => funext (G.eval_rename f g x), hp, hm⟩

private theorem comp {l : Val b → Val c → F}
    (h : Presents P price a b k m) (g : Presents P price b c l n) :
    Presents P price a c (fun x y => ∑ z : Val b, k x z * l z y) (m + n) :=
  ((h.par g).rename (.id _) (.swap _ _)).trace

end Presents

private def arity (A : Table F) := wd A.1 + wd A.2.1

variable {k : Val a → Val b → F}

theorem Net.diagram (h : Net F a b k m) :
    ∃ G : Diagram F a b, G.eval = k ∧ G.Trivalent ∧ Fintype.card G.V = m := by
  have hp : Presents (fun A => arity A ≤ 3) (fun _ => 1) a b k m := by
    induction h with
    | empty => exact .empty
    | table _ _ _ h => exact .table h
    | par _ _ ih ig => exact ih.par ig
    | comp _ _ ih ig => exact ih.comp ig
    | trace _ ih => exact ih.trace
    | pre _ hr ih => exact ih.rename hr (.id _)
    | post _ hr ih => exact ih.rename (.id _) hr
  obtain ⟨G, hg, ht, hm⟩ := hp
  exact ⟨G, hg, ht, by simpa using hm⟩

theorem Wide.diagram {u : ℕ} {L : Set (Table F)} (h : Wide F u L a b k m) :
    ∃ G : Diagram F a b, G.eval = k ∧ G.Admits u L ∧ G.cost = m := by
  change Presents (fun A => arity A ≤ u ∧ (arity A ≤ 3 ∨ A ∈ L))
    (fun A => 1 + arity A) a b k m
  induction h with
  | empty => exact .empty
  | table _ _ _ ht hl => exact .table ⟨ht, hl⟩
  | par _ _ ih ig => exact ih.par ig
  | comp _ _ ih ig => exact ih.comp ig
  | trace _ ih => exact ih.trace
  | pre _ hr ih => exact ih.rename hr (.id _)
  | post _ hr ih => exact ih.rename (.id _) hr

end Unification.OmegaNetworks
end

/-! # Indexing independent copies of a bit bundle -/

namespace Unification.OmegaNetworks.Diagonal

private def nextPort {α β : Type} {d : ℕ} (e : β ≃ Fin d × α) :
    α ⊕ β ≃ Fin (d + 1) × α where
  toFun := Sum.elim (fun i => (0, i)) (fun j => ((e j).1.succ, (e j).2))
  invFun := fun p => Fin.cases (.inl p.2) (fun i => .inr (e.symm (i, p.2))) p.1
  left_inv := by rintro (i | j) <;> simp
  right_inv := by
    rintro ⟨j, i⟩
    induction j using Fin.cases <;> simp

/-- The first copy has index zero. Positions inside each copy are unchanged. -/
def port (a : Wire) : (d : ℕ) → slots (copies a d) ≃ Fin d × slots a
  | 0 => (Equiv.equivEmpty _).symm
  | d + 1 => nextPort (port a d)

def bundle (a : Wire) : (d : ℕ) → (Fin d → Val a) → Val (copies a d)
  | 0, _ => ()
  | d + 1, x => (x 0, bundle a d (fun i => x i.succ))

theorem bits_bundle (a : Wire) (d : ℕ) (x : Fin d → Val a) (i : slots (copies a d)) :
    bits (copies a d) (bundle a d x) i = bits a (x (port a d i).1) (port a d i).2 := by
  induction d with
  | zero => exact i.elim
  | succ d ih =>
    cases i with
    | inl i => rfl
    | inr i => exact ih (fun j => x j.succ) i

theorem power_bundle {F : Type} [Field F] {a b : Wire} (k : Val a → Val b → F)
    (d : ℕ) (x : Fin d → Val a) (y : Fin d → Val b) :
    power k d (bundle a d x) (bundle b d y) = ∏ i, k (x i) (y i) := by
  induction d with
  | zero => simp [power]
  | succ d ih => rw [Fin.prod_univ_succ, bundle, bundle, power, ih]

end Unification.OmegaNetworks.Diagonal
