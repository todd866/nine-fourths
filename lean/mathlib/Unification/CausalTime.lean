import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Relation
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.Order.Extension.Linear
import Mathlib.Tactic
import Mathlib.Topology.Defs.Basic
import Unification.MeasurementAsErasure
import Unification.Rivals.CausalSetTheory
import Unification.Simultaneity

/-!
# Atemporal Causation and Random Roots Grounding Time

Formalises the mathematical spine behind the premise that causation is an atemporal
relation and that exogenous variation at causal roots plus structural dependence induces
temporal order along records, without assuming a fundamental global clock.

## Scope and ontological labels

- **Sections 1–5:** every theorem is proved unconditionally in Lean 4.36.0 / Mathlib
  using only standard axioms (`propext`, `Classical.choice`, `Quot.sound`), zero
  `sorry`, zero `admit`, and zero `native_decide`. Packaging a field or an `Iff.rfl`
  is **DEFINITION**, not a theorem: `linearOrder`, `orderEmbedding`, `lt_iff_ancestor`,
  `toCausalSet`, `ofCausalPath`, and `minkowskiFiniteCausalGraph`.
- **Section 6 (`NAMED PREMISE`):** `MalamentTimelikeTopologyPremise` records Malament's
  (1977) theorem that continuous timelike curves determine the topology. This module
  does **not** prove that theorem, and it does not state a conformal-isometry claim.
- **Ontological reading (`THESIS`):** reading the causal graph as upstream of spacetime,
  the roots as exogenous randomness prior to time, and block-diagonalising cuts as
  physical measurement records is a philosophical **THESIS**. These results establish
  consistency and sufficiency of the atemporal account; they cannot rule out a rival
  ontology in which time is fundamental.

## Summary

1. **Causal order without time (`CausalGraph`):**
   In any finite acyclic directed graph `(V, edge)`, the transitive closure
   `Ancestor := Relation.TransGen edge` is a strict partial order
   (`isStrictOrder_ancestor`), `CausalLe := Relation.ReflTransGen edge` defines a
   `PartialOrder V` (`causalPartialOrder`) and a locally finite
   `Rivals.CausalSetTheory.CausalSet V` (`toCausalSet`), and `Ancestor` is well-founded
   (`ancestor_wellFounded`).
2. **Random roots and structural factorisation (`StructuralCausalModel`):**
   Root nodes (`IsRoot v := ∀ u, ¬ edge u v`) are precisely the minimal elements of the
   causal strict partial order (`isRoot_iff_minimal`), and every node lies downstream of
   at least one root (`exists_root_causalLe`). For any deterministic structural equations
   `M` on non-root nodes, there exists a unique reduced-form map `Φ` factoring every
   solution through the root assignment (`scm_root_factorisation`), each node depends only
   on roots in its causal past (`eval_depends_only_on_ancestral_roots`), and any exogenous
   root process `U : Ω → Root → Val` determines the entire downstream process via
   `X = M.eval ∘ U` (`scm_exogenous_process_factorisation`).
3. **A record inherits its order (`CausalRecord`):**
   `CausalRecord.chained` assumes that distinct observation nodes are causally comparable.
   `linearOrder` packages that field as a `LinearOrder` (**DEFINITION**); `orderEmbedding`
   and `lt_iff_ancestor` are `Iff.rfl` (**DEFINITION**). The ancestor-respecting linear
   order on the record is unique (`linearOrder_lt_unique`), and along a causal path the
   index order is `Ancestor` (`causalPath_order_iff`). `exists_unique_fin_enumeration` is
   the unique order-isomorphism of that finite linear order onto `Fin k`; its statement
   does not mention `Ancestor`. `ofCausalPath` builds a record from a path (**DEFINITION**).
4. **Relativity of simultaneity from partial orders (`LinearTimeExtension`):**
   - *Impossibility for causally related events:* no two causal linear time extensions
     (and no two `CausalRecord`s) can reverse `G.Ancestor u v`
     (`causally_related_never_reversed`, `records_agree_on_shared_events`).
   - *Existence for causally unrelated events:* for any finite acyclic causal graph `G`
     and any causally unrelated pair `a, b`, there exist linear time extensions ordering
     `a < b` and `b < a` (`unrelated_events_orderable_oppositely`). The concrete witness
     `two_event_unrelated_witness` is a three-event graph with one causal edge beside an
     incomparable pair (`causalEdgeBesideUnrelated`).
   - *Link to `Unification.Simultaneity` (cf. Einstein 1905):* finite configurations in
     1+1 Minkowski space under future light-cone precedence `minkowskiCausalLt` form a
     `CausalGraph` (`minkowskiFiniteCausalGraph`, **DEFINITION**). Every subluminal
     Lorentz boost preserves `minkowskiCausalLt`
     (`boost_preserves_minkowskiCausalLt`). Coordinate time along ancestry is the
     weaker projection `minkowski_boost_respects_ancestor`. A rest-frame simultaneous,
     spatially separated pair is causally unrelated and flips time order
     (`minkowski_spacelike_flips`, via `Simultaneity.simultaneous_order_flips`).
     Absence of a boost-invariant central clock is the unconditional import
     `Simultaneity.no_central_clock`, not a consequence of that pair.
5. **Arrow from information refinement (`IsRefiningSequence`, `blockSigma`):**
   - Any refining sequence of σ-algebras `ℱ n ≤ ℱ (n + 1)` is monotone
     (`refiningSequence_monotone`), cumulative observations form a monotone filtration
     (`cumulativeSigma_monotone`), and strictly refining steps are irreversible
     (`strictlyRefining_irreversible`).
   - For finite-dimensional block-diagonalising cuts (`Unification.MeasurementAsErasure`),
     σ-algebra inclusion `blockSigma blk₁ ≤ blockSigma blk₂` is equivalent to block
     refinement `BlockRefines blk₁ blk₂` (`blockSigma_le_iff_blockRefines`), refining
     cuts absorb coarser pinches (`pinch_comp_of_blockRefines`), and both von Neumann and
     Rényi-2 entropies are monotone non-decreasing while purity is antitone
     (`pinchDensity_entropy_mono_of_blockRefines`).
   - Totality on a family of information states needs an extra hypothesis.
     `IsSingleRecordFamily` puts every state on one refining record
     (`single_record_gives_linear_order`). `HasOrderReflectingClock` is an
     order-embedding of information inclusion into `ℕ`; `clock_synced_gives_linear_order`
     unpacks that embedding into totality. Without either hypothesis, two records on
     `Bool × Bool` are incomparable (`two_record_incomparable_sigma`,
     `two_record_no_linear_refinement`, `two_cut_incomparable`).
6. **Malament's timelike-curve theorem (`MalamentTimelikeTopologyPremise`, `NAMED PREMISE`):**
   Malament (1977), DOI `10.1063/1.523436`, states that in past- and future-distinguishing
   spacetimes a bijection preserving continuous timelike curves in both directions is a
   homeomorphism. The structure records that statement and does not prove it.
-/

namespace Unification.CausalTime

open Set MeasureTheory
open Unification

/-! ## Section 1: Causal Order Without Time -/

/-- A finite acyclic causal graph on vertices `V`: `edge u v` denotes direct atemporal
causal dependence of `v` on `u`, with no temporal coordinate assumed. -/
structure CausalGraph (V : Type*) [Fintype V] where
  /-- Direct causal dependence relation (`edge u v`: `u` is a direct parent of `v`). -/
  edge : V → V → Prop
  /-- Acyclicity: no node is a strict causal ancestor of itself. -/
  acyclic : ∀ v : V, ¬ Relation.TransGen edge v v

namespace CausalGraph

variable {V : Type*} [Fintype V] (G : CausalGraph V)

/-- Strict causal ancestry: transitive closure of direct causal dependence (`Relation.TransGen`). -/
def Ancestor (u v : V) : Prop :=
  Relation.TransGen G.edge u v

/-- Reflexive causal precedence: reflexive-transitive closure (`Relation.ReflTransGen`). -/
def CausalLe (u v : V) : Prop :=
  Relation.ReflTransGen G.edge u v

theorem ancestor_of_edge {u v : V} (h : G.edge u v) : G.Ancestor u v :=
  Relation.TransGen.single h

theorem ancestor_irrefl (v : V) : ¬ G.Ancestor v v :=
  G.acyclic v

theorem ancestor_trans {u v w : V} (huv : G.Ancestor u v) (hvw : G.Ancestor v w) :
    G.Ancestor u w :=
  Relation.TransGen.trans huv hvw

theorem ancestor_asymm {u v : V} (huv : G.Ancestor u v) : ¬ G.Ancestor v u :=
  fun hvu => G.acyclic u (Relation.TransGen.trans huv hvu)

theorem ancestor_ne {u v : V} (huv : G.Ancestor u v) : u ≠ v :=
  fun h => G.acyclic u (h ▸ huv)

/-- In a finite acyclic causal graph, "is an ancestor of" (`G.Ancestor`) is
a strict partial order (irreflexive and transitive). -/
theorem isStrictOrder_ancestor : IsStrictOrder V G.Ancestor where
  irrefl := G.ancestor_irrefl
  trans _ _ _ := G.ancestor_trans

theorem causalLe_refl (v : V) : G.CausalLe v v :=
  Relation.ReflTransGen.refl

theorem causalLe_trans {u v w : V} (huv : G.CausalLe u v) (hvw : G.CausalLe v w) :
    G.CausalLe u w :=
  Relation.ReflTransGen.trans huv hvw

theorem causalLe_of_ancestor {u v : V} (h : G.Ancestor u v) : G.CausalLe u v :=
  h.to_reflTransGen

theorem ancestor_iff_causalLe_and_ne {u v : V} :
    G.Ancestor u v ↔ G.CausalLe u v ∧ u ≠ v := by
  constructor
  · intro h
    exact ⟨h.to_reflTransGen, G.ancestor_ne h⟩
  · rintro ⟨hle, hne⟩
    exact (Relation.reflTransGen_iff_eq_or_transGen.mp hle).resolve_left hne.symm

theorem causalLe_antisymm {u v : V} (huv : G.CausalLe u v) (hvu : G.CausalLe v u) :
    u = v := by
  by_contra hne
  have ha1 : G.Ancestor u v := G.ancestor_iff_causalLe_and_ne.mpr ⟨huv, hne⟩
  have ha2 : G.Ancestor v u := G.ancestor_iff_causalLe_and_ne.mpr ⟨hvu, Ne.symm hne⟩
  exact G.ancestor_asymm ha1 ha2

theorem ancestor_iff_causalLe_not_causalLe {u v : V} :
    G.Ancestor u v ↔ G.CausalLe u v ∧ ¬ G.CausalLe v u := by
  constructor
  · intro h
    refine ⟨h.to_reflTransGen, fun hvu => ?_⟩
    have heq : u = v := G.causalLe_antisymm h.to_reflTransGen hvu
    exact G.ancestor_ne h heq
  · rintro ⟨huv, hnot⟩
    exact G.ancestor_iff_causalLe_and_ne.mpr ⟨huv, fun heq => hnot (heq ▸ G.causalLe_refl u)⟩

/-- The partial order on `V` induced by a finite acyclic causal graph, with
weak order `CausalLe` and strict order `Ancestor`. -/
@[instance_reducible]
def causalPartialOrder : PartialOrder V where
  le := G.CausalLe
  lt := G.Ancestor
  le_refl := G.causalLe_refl
  le_trans _ _ _ := G.causalLe_trans
  le_antisymm _ _ := G.causalLe_antisymm
  lt_iff_le_not_ge _ _ := G.ancestor_iff_causalLe_not_causalLe

/-- Link to `Unification.Rivals.CausalSetTheory`: every finite acyclic causal graph defines
a locally finite `CausalSet V`. -/
def toCausalSet : Rivals.CausalSetTheory.CausalSet V where
  ord := G.causalPartialOrder
  locallyFinite _ _ := Set.toFinite _

/-- On a finite acyclic causal graph, strict causal ancestry is well-founded (enabling
structural recursion from exogenous roots downstream). -/
theorem ancestor_wellFounded : WellFounded G.Ancestor := by
  have : IsTrans V G.Ancestor := ⟨fun _ _ _ => G.ancestor_trans⟩
  have : Std.Irrefl G.Ancestor := ⟨G.ancestor_irrefl⟩
  exact Finite.wellFounded_of_trans_of_irrefl G.Ancestor

/-! ## Section 2: Random Roots and Structural Causal Factorisation -/

/-- An exogenous (root) node: no node in the graph has a direct causal edge into it. -/
def IsRoot (v : V) : Prop :=
  ∀ u : V, ¬ G.edge u v

/-- The subtype of exogenous (root) nodes of `G`. -/
abbrev Root := { v : V // G.IsRoot v }

/-- The subtype of direct causal parents of `v` in `G`. -/
abbrev Parents (v : V) := { u : V // G.edge u v }

/-- A node is a root iff nothing in the causal graph is
upstream of it (i.e., it is minimal in the strict causal partial order). -/
theorem isRoot_iff_minimal (v : V) : G.IsRoot v ↔ ∀ u : V, ¬ G.Ancestor u v := by
  constructor
  · intro hroot u huv
    cases huv with
    | single h => exact hroot u h
    | tail _ hwv => exact hroot _ hwv
  · intro hmin u huv
    exact hmin u (Relation.TransGen.single huv)

/-- Every node in a finite acyclic causal graph lies causally downstream of (or is) at least
one exogenous root node. -/
theorem exists_root_causalLe (v : V) : ∃ r : G.Root, G.CausalLe r.1 v := by
  induction v using G.ancestor_wellFounded.induction with
  | h w ih =>
    by_cases hroot : G.IsRoot w
    · exact ⟨⟨w, hroot⟩, G.causalLe_refl w⟩
    · unfold IsRoot at hroot
      push Not at hroot
      rcases hroot with ⟨u, huv⟩
      obtain ⟨r, hru⟩ := ih u (Relation.TransGen.single huv)
      exact ⟨r, G.causalLe_trans hru (Relation.ReflTransGen.single huv)⟩

/-- Every nonempty finite acyclic causal graph contains at least one exogenous root. -/
theorem nonempty_root [Nonempty V] : Nonempty G.Root := by
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨r, _⟩ := G.exists_root_causalLe v
  exact ⟨r⟩

end CausalGraph

/-- A Structural Causal Model (SCM; Pearl 2009) over a finite acyclic causal graph `G`:
each endogenous (non-root) node `v` carries a deterministic structural equation `eq v hv`
computing its value in `Val v` from the values of its direct parents `G.Parents v`. -/
structure StructuralCausalModel {V : Type*} [Fintype V] (G : CausalGraph V)
    (Val : V → Type*) where
  /-- Deterministic structural equation for each endogenous (non-root) node `v`. -/
  eq : ∀ (v : V), ¬ G.IsRoot v → ((u : G.Parents v) → Val u.1) → Val v

namespace StructuralCausalModel

variable {V : Type*} [Fintype V] {G : CausalGraph V} {Val : V → Type*}

/-- An assignment `x : (v : V) → Val v` solves `M` for root values `ω : (r : G.Root) → Val r.1`
when `x` agrees with `ω` on every root and satisfies every endogenous structural equation. -/
def IsSolution (M : StructuralCausalModel G Val)
    (ω : (r : G.Root) → Val r.1) (x : (v : V) → Val v) : Prop :=
  (∀ r : G.Root, x r.1 = ω r) ∧
  (∀ (v : V) (hv : ¬ G.IsRoot v), x v = M.eq v hv (fun u => x u.1))

/-- The reduced-form evaluation map constructed by well-founded recursion along `G.Ancestor`:
given values `ω` at the exogenous roots, recursively evaluates every downstream node through
the structural equations `M.eq`. -/
noncomputable def eval (M : StructuralCausalModel G Val)
    (ω : (r : G.Root) → Val r.1) : (v : V) → Val v :=
  G.ancestor_wellFounded.fix (C := Val) fun v ih => by
    classical
    exact if h : G.IsRoot v then ω ⟨v, h⟩
      else M.eq v h (fun u => ih u.1 (Relation.TransGen.single u.2))

theorem eval_root (M : StructuralCausalModel G Val)
    (ω : (r : G.Root) → Val r.1) (r : G.Root) :
    M.eval ω r.1 = ω r := by
  unfold eval
  rw [WellFounded.fix_eq]
  simp [r.2]

theorem eval_endogenous (M : StructuralCausalModel G Val)
    (ω : (r : G.Root) → Val r.1) {v : V} (hv : ¬ G.IsRoot v) :
    M.eval ω v = M.eq v hv (fun u => M.eval ω u.1) := by
  unfold eval
  rw [WellFounded.fix_eq]
  simp [hv]

/-- The reduced-form evaluation `M.eval ω` solves the structural equations for root values `ω`. -/
theorem eval_isSolution (M : StructuralCausalModel G Val)
    (ω : (r : G.Root) → Val r.1) :
    M.IsSolution ω (M.eval ω) :=
  ⟨M.eval_root ω, fun _ hv => M.eval_endogenous ω hv⟩

/-- Uniqueness of SCM solutions: two solutions agreeing on the exogenous roots agree at every
node in the causal graph. -/
theorem solution_unique (M : StructuralCausalModel G Val)
    (ω : (r : G.Root) → Val r.1) {x y : (v : V) → Val v}
    (hx : M.IsSolution ω x) (hy : M.IsSolution ω y) :
    x = y := by
  funext v
  induction v using G.ancestor_wellFounded.induction with
  | h w ih =>
    by_cases hroot : G.IsRoot w
    · rw [hx.1 ⟨w, hroot⟩, hy.1 ⟨w, hroot⟩]
    · rw [hx.2 w hroot, hy.2 w hroot]
      congr 1
      funext u
      exact ih u.1 (Relation.TransGen.single u.2)

theorem solution_eq_eval (M : StructuralCausalModel G Val)
    (ω : (r : G.Root) → Val r.1) {x : (v : V) → Val v}
    (hx : M.IsSolution ω x) :
    x = M.eval ω :=
  M.solution_unique ω hx (M.eval_isSolution ω)

/-- In a finite acyclic structural causal model,
there exists a unique reduced-form map `Φ` from root assignments to full graph assignments
such that `x` solves the structural equations for root values `ω` if and only if `x = Φ ω`.
Thus the structural equations plus the random roots determine everything downstream. -/
theorem scm_root_factorisation (M : StructuralCausalModel G Val) :
    ∃! Φ : ((r : G.Root) → Val r.1) → ((v : V) → Val v),
      ∀ (ω : (r : G.Root) → Val r.1) (x : (v : V) → Val v),
        M.IsSolution ω x ↔ x = Φ ω := by
  refine ⟨M.eval, ?_, ?_⟩
  · intro ω x
    constructor
    · exact M.solution_eq_eval ω
    · rintro rfl
      exact M.eval_isSolution ω
  · intro Φ hΦ
    funext ω
    exact ((hΦ ω (M.eval ω)).mp (M.eval_isSolution ω)).symm

/-- Each node's evaluated value depends only on the
exogenous root values in its causal past (`G.CausalLe r.1 v`). -/
theorem eval_depends_only_on_ancestral_roots (M : StructuralCausalModel G Val)
    {ω₁ ω₂ : (r : G.Root) → Val r.1} (v : V)
    (hagree : ∀ r : G.Root, G.CausalLe r.1 v → ω₁ r = ω₂ r) :
    M.eval ω₁ v = M.eval ω₂ v := by
  induction v using G.ancestor_wellFounded.induction with
  | h w ih =>
    by_cases hroot : G.IsRoot w
    · rw [M.eval_root ω₁ ⟨w, hroot⟩, M.eval_root ω₂ ⟨w, hroot⟩]
      exact hagree ⟨w, hroot⟩ (G.causalLe_refl w)
    · rw [M.eval_endogenous ω₁ hroot, M.eval_endogenous ω₂ hroot]
      congr 1
      funext u
      refine ih u.1 (Relation.TransGen.single u.2) ?_
      intro r hru
      exact hagree r (G.causalLe_trans hru (Relation.ReflTransGen.single u.2))

/-- Given any sample space `Ω` of exogenous
variation driving the roots via `U : Ω → (r : G.Root) → Val r.1`, every system-wide
solution `X : Ω → (v : V) → Val v` factors uniquely as `X = M.eval ∘ U`. -/
theorem scm_exogenous_process_factorisation {Ω : Type*} (M : StructuralCausalModel G Val)
    (U : Ω → (r : G.Root) → Val r.1) (X : Ω → (v : V) → Val v)
    (hsol : ∀ s : Ω, M.IsSolution (U s) (X s)) :
    X = M.eval ∘ U := by
  funext s
  exact M.solution_eq_eval (U s) (hsol s)

end StructuralCausalModel

/-! ## Section 3: A Record Inherits Its Order -/

/-- A measurement record in a causal graph `G`: a set of observation nodes in which every
pair of distinct nodes is linked by causal dependence. No pre-existing temporal coordinate
is assumed in this definition. -/
structure CausalRecord {V : Type*} [Fintype V] (G : CausalGraph V) where
  /-- Observation nodes comprising the record. -/
  nodes : Set V
  /-- Pairwise causal comparability of distinct observation nodes. -/
  chained : ∀ {u v : V}, u ∈ nodes → v ∈ nodes → u ≠ v → G.Ancestor u v ∨ G.Ancestor v u

namespace CausalRecord

variable {V : Type*} [Fintype V] {G : CausalGraph V}

/-- **DEFINITION.** The record order is `(G.CausalLe, G.Ancestor)` on `R.nodes`.
Totality (`le_total`) is the field `CausalRecord.chained`, not a derived fact. -/
@[instance_reducible]
noncomputable def linearOrder (R : CausalRecord G) : LinearOrder R.nodes where
  le a b := G.CausalLe a.1 b.1
  lt a b := G.Ancestor a.1 b.1
  le_refl a := G.causalLe_refl a.1
  le_trans _ _ _ := G.causalLe_trans
  le_antisymm a b hab hba := Subtype.ext (G.causalLe_antisymm hab hba)
  lt_iff_le_not_ge _ _ := G.ancestor_iff_causalLe_not_causalLe
  le_total a b := by
    by_cases h : a.1 = b.1
    · exact Or.inl (h ▸ G.causalLe_refl a.1)
    · rcases R.chained a.2 b.2 h with hab | hba
      · exact Or.inl hab.to_reflTransGen
      · exact Or.inr hba.to_reflTransGen
  toDecidableLE := Classical.decRel _

/-- **DEFINITION.** Inclusion of the record into `V` is an `OrderEmbedding` because
`map_rel_iff'` is `Iff.rfl`: the record order is the causal order on the nose. -/
noncomputable def orderEmbedding (R : CausalRecord G) :
    @OrderEmbedding R.nodes V R.linearOrder.toLE G.causalPartialOrder.toLE where
  toFun := Subtype.val
  inj' := Subtype.val_injective
  map_rel_iff' := Iff.rfl

/-- **DEFINITION.** `R.linearOrder.lt` is `G.Ancestor` by the definition of `linearOrder`
(`Iff.rfl`). -/
theorem lt_iff_ancestor (R : CausalRecord G) (a b : R.nodes) :
    R.linearOrder.lt a b ↔ G.Ancestor a.1 b.1 :=
  Iff.rfl

/-- Any linear order `L` on a
measurement record `R.nodes` that respects strict causal ancestry `G.Ancestor` must
coincide with `G.Ancestor` on every pair of nodes in `R`. -/
theorem linearOrder_lt_unique (R : CausalRecord G) (L : LinearOrder R.nodes)
    (hresp : ∀ a b : R.nodes, G.Ancestor a.1 b.1 → L.lt a b) (a b : R.nodes) :
    L.lt a b ↔ G.Ancestor a.1 b.1 := by
  let _ : LinearOrder R.nodes := L
  refine ⟨fun hab => ?_, hresp a b⟩
  have hne : a.1 ≠ b.1 := fun heq => lt_irrefl a (Subtype.ext heq ▸ hab)
  rcases R.chained a.2 b.2 hne with h | h
  · exact h
  · exact absurd (hresp b a h) (lt_asymm hab)

private theorem orderIso_fin_aut_eq_refl {k : ℕ} (e : Fin k ≃o Fin k) : e = OrderIso.refl _ := by
  ext i
  change (e i).val = i.val
  have hle : ∀ n : ℕ, (hn : n < k) → n ≤ (e ⟨n, hn⟩).val := by
    intro n
    induction n with
    | zero => intro _; exact Nat.zero_le _
    | succ m ih =>
      intro hm
      have hlt : (e ⟨m, Nat.lt_of_succ_lt hm⟩).val < (e ⟨m + 1, hm⟩).val :=
        e.strictMono (show (⟨m, Nat.lt_of_succ_lt hm⟩ : Fin k) < ⟨m + 1, hm⟩ from Nat.lt_succ_self m)
      have hm_le := ih (Nat.lt_of_succ_lt hm)
      omega
  have hge : ∀ n : ℕ, (hn : n < k) → n ≤ (e.symm ⟨n, hn⟩).val := by
    intro n
    induction n with
    | zero => intro _; exact Nat.zero_le _
    | succ m ih =>
      intro hm
      have hlt : (e.symm ⟨m, Nat.lt_of_succ_lt hm⟩).val < (e.symm ⟨m + 1, hm⟩).val :=
        e.symm.strictMono
          (show (⟨m, Nat.lt_of_succ_lt hm⟩ : Fin k) < ⟨m + 1, hm⟩ from Nat.lt_succ_self m)
      have hm_le := ih (Nat.lt_of_succ_lt hm)
      omega
  have h1 : i.val ≤ (e i).val := hle i.val i.isLt
  have h2 : (e i).val ≤ i.val := by
    have htmp := hge (e i).val (e i).isLt
    rw [Fin.eta, e.symm_apply_apply] at htmp
    exact htmp
  omega

/-- **PROVED**, as a corollary of the induced linear order. A finite linear order has a
unique order-isomorphism onto `Fin k`. The statement is `∃! _e, True` after installing
`R.linearOrder`; it does not mention `Ancestor`. Uniqueness of the ancestor-respecting
order is `linearOrder_lt_unique`, and path index order is `causalPath_order_iff`. -/
theorem exists_unique_fin_enumeration (R : CausalRecord G) :
    letI : LinearOrder R.nodes := R.linearOrder
    letI : Fintype R.nodes := Fintype.ofFinite R.nodes
    ∃! _e : R.nodes ≃o Fin (Fintype.card R.nodes), True := by
  let _ : LinearOrder R.nodes := R.linearOrder
  let _ : Fintype R.nodes := Fintype.ofFinite R.nodes
  let e₀ : R.nodes ≃o Fin (Fintype.card R.nodes) := (Fintype.orderIsoFinOfCardEq R.nodes rfl).symm
  refine ⟨e₀, trivial, fun e _ => ?_⟩
  have haut : e₀.symm.trans e = OrderIso.refl _ := orderIso_fin_aut_eq_refl (e₀.symm.trans e)
  exact OrderIso.ext (funext fun x => by
    have hx := congrArg (fun f : Fin (Fintype.card R.nodes) ≃o Fin (Fintype.card R.nodes) => f (e₀ x)) haut
    simpa using hx)

end CausalRecord

/-- Along any causally chained sequence `obs : Fin n → V` where each step is a strict causal
ancestor of the next, `i < j` implies `G.Ancestor (obs i) (obs j)`. -/
theorem causalPath_strictMono {V : Type*} [Fintype V] (G : CausalGraph V) {n : ℕ}
    (obs : Fin n → V)
    (hstep : ∀ (i : ℕ) (hi : i + 1 < n),
      G.Ancestor (obs ⟨i, Nat.lt_of_succ_lt hi⟩) (obs ⟨i + 1, hi⟩)) :
    ∀ {i j : Fin n}, i < j → G.Ancestor (obs i) (obs j) := by
  intro i j hij
  have hij_val : i.val < j.val := hij
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hij_val
  have hrec : ∀ d : ℕ, ∀ (hd : i.val + d + 1 < n),
      G.Ancestor (obs i) (obs ⟨i.val + d + 1, hd⟩) := by
    intro d
    induction d with
    | zero =>
      intro hd
      simpa using hstep i.val hd
    | succ d ih =>
      intro hd
      have hd' : i.val + d + 1 < n := by omega
      have h1 := ih hd'
      have h2 := hstep (i.val + d + 1) hd
      exact G.ancestor_trans h1 h2
  have hlt_n : i.val + k + 1 < n := by
    have hj := j.isLt
    omega
  have hfin : (⟨i.val + k + 1, hlt_n⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
  rw [← hfin]
  exact hrec k hlt_n

/-- Any causally chained observation sequence `obs : Fin n → V` is injective and its index
order coincides with the causal order (`i < j ↔ G.Ancestor (obs i) (obs j)` and
`i ≤ j ↔ G.CausalLe (obs i) (obs j)`). -/
theorem causalPath_order_iff {V : Type*} [Fintype V] (G : CausalGraph V) {n : ℕ}
    (obs : Fin n → V)
    (hstep : ∀ (i : ℕ) (hi : i + 1 < n),
      G.Ancestor (obs ⟨i, Nat.lt_of_succ_lt hi⟩) (obs ⟨i + 1, hi⟩)) :
    Function.Injective obs ∧
    (∀ i j : Fin n, i < j ↔ G.Ancestor (obs i) (obs j)) ∧
    (∀ i j : Fin n, i ≤ j ↔ G.CausalLe (obs i) (obs j)) := by
  have hmono : ∀ {i j : Fin n}, i < j → G.Ancestor (obs i) (obs j) :=
    causalPath_strictMono G obs hstep
  have hinj : Function.Injective obs := by
    intro i j hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd (hij ▸ hmono hlt) (G.ancestor_irrefl _)
    · rfl
    · exact absurd (hij ▸ hmono hgt) (G.ancestor_irrefl _)
  have hlt_iff : ∀ i j : Fin n, i < j ↔ G.Ancestor (obs i) (obs j) := by
    intro i j
    refine ⟨hmono, fun hanc => ?_⟩
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact hlt
    · exact absurd hanc (G.ancestor_irrefl _)
    · exact absurd hanc (G.ancestor_asymm (hmono hgt))
  have hle_iff : ∀ i j : Fin n, i ≤ j ↔ G.CausalLe (obs i) (obs j) := by
    intro i j
    constructor
    · intro hle
      rcases lt_or_eq_of_le hle with hlt | rfl
      · exact (hmono hlt).to_reflTransGen
      · exact G.causalLe_refl _
    · intro hcle
      by_cases heq : i = j
      · exact heq ▸ le_rfl
      · have hne : obs i ≠ obs j := fun h => heq (hinj h)
        have hanc := G.ancestor_iff_causalLe_and_ne.mpr ⟨hcle, hne⟩
        exact le_of_lt ((hlt_iff i j).mpr hanc)
  exact ⟨hinj, hlt_iff, hle_iff⟩

/-- The range of any causally chained observation sequence forms a `CausalRecord G`. -/
def CausalRecord.ofCausalPath {V : Type*} [Fintype V] (G : CausalGraph V) {n : ℕ}
    (obs : Fin n → V)
    (hstep : ∀ (i : ℕ) (hi : i + 1 < n),
      G.Ancestor (obs ⟨i, Nat.lt_of_succ_lt hi⟩) (obs ⟨i + 1, hi⟩)) :
    CausalRecord G where
  nodes := Set.range obs
  chained := by
    rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩ hne
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact Or.inl (causalPath_strictMono G obs hstep hlt)
    · exact absurd rfl hne
    · exact Or.inr (causalPath_strictMono G obs hstep hgt)

/-! ## Section 4: Relativity of Simultaneity as a Theorem About Partial Orders -/

/-- Two events in a causal graph `G` are causally unrelated (spacelike) when neither lies
in the causal past of the other. -/
def CausalGraph.Unrelated {V : Type*} [Fintype V] (G : CausalGraph V) (u v : V) : Prop :=
  ¬ G.CausalLe u v ∧ ¬ G.CausalLe v u

/-- A linear time extension (observer ordering) of a causal graph `G`: a total order on `V`
that respects strict causal ancestry `G.Ancestor`. -/
structure LinearTimeExtension {V : Type*} [Fintype V] (G : CausalGraph V) where
  /-- Total temporal order assigned by the observer across all events in `V`. -/
  lin : LinearOrder V
  /-- Causal consistency: every strict causal ancestor precedes its descendant. -/
  respects_causal : ∀ {u v : V}, G.Ancestor u v → lin.lt u v

/-- No two linear time extensions of `G` can order
causally related events oppositely: whenever `G.Ancestor u v`, every observer places `u`
strictly before `v` and never `v` before `u`. -/
theorem causally_related_never_reversed {V : Type*} [Fintype V] (G : CausalGraph V)
    (O₁ O₂ : LinearTimeExtension G) {u v : V} (huv : G.Ancestor u v) :
    O₁.lin.lt u v ∧ O₂.lin.lt u v ∧ ¬ O₂.lin.lt v u := by
  have h1 : O₁.lin.lt u v := O₁.respects_causal huv
  have h2 : O₂.lin.lt u v := O₂.respects_causal huv
  let _ : LinearOrder V := O₂.lin
  exact ⟨h1, h2, lt_asymm h2⟩

/-- Any two causally consistent linear orders on two `CausalRecord`s in `G` necessarily
agree on the temporal order of all shared observation nodes. -/
theorem records_agree_on_shared_events {V : Type*} [Fintype V] (G : CausalGraph V)
    (R₁ R₂ : CausalRecord G)
    (L₁ : LinearOrder R₁.nodes) (h₁ : ∀ a b : R₁.nodes, G.Ancestor a.1 b.1 → L₁.lt a b)
    (L₂ : LinearOrder R₂.nodes) (h₂ : ∀ a b : R₂.nodes, G.Ancestor a.1 b.1 → L₂.lt a b)
    {u v : V}
    (hu₁ : u ∈ R₁.nodes) (hv₁ : v ∈ R₁.nodes)
    (hu₂ : u ∈ R₂.nodes) (hv₂ : v ∈ R₂.nodes) :
    L₁.lt ⟨u, hu₁⟩ ⟨v, hv₁⟩ ↔ L₂.lt ⟨u, hu₂⟩ ⟨v, hv₂⟩ := by
  rw [R₁.linearOrder_lt_unique L₁ h₁, R₂.linearOrder_lt_unique L₂ h₂]

/-- Adjoining `a ≤ b` to `G.CausalLe` when `¬ G.CausalLe b a` yields a partial order
extending `G.CausalLe` in which `a` strictly precedes `b`, and therefore extends to a
`LinearTimeExtension G` with `a < b` (via Mathlib's `extend_partialOrder`). -/
private theorem exists_linearTimeExtension_with_lt {V : Type*} [Fintype V] (G : CausalGraph V)
    {a b : V} (hnot : ¬ G.CausalLe b a) :
    ∃ O : LinearTimeExtension G, O.lin.lt a b := by
  let r : V → V → Prop := fun x y => G.CausalLe x y ∨ (G.CausalLe x a ∧ G.CausalLe b y)
  have hr_po : IsPartialOrder V r := by
    refine
      { refl := fun x => Or.inl (G.causalLe_refl x)
        trans := ?_
        antisymm := ?_ }
    · rintro x y z (hxy | ⟨hxa, hby⟩) (hyz | ⟨hya, hbz⟩)
      · exact Or.inl (G.causalLe_trans hxy hyz)
      · exact Or.inr ⟨G.causalLe_trans hxy hya, hbz⟩
      · exact Or.inr ⟨hxa, G.causalLe_trans hby hyz⟩
      · exact Or.inr ⟨hxa, hbz⟩
    · rintro x y (hxy | ⟨hxa, hby⟩) (hyx | ⟨hya, hbx⟩)
      · exact G.causalLe_antisymm hxy hyx
      · exact (hnot (G.causalLe_trans hbx (G.causalLe_trans hxy hya))).elim
      · exact (hnot (G.causalLe_trans hby (G.causalLe_trans hyx hxa))).elim
      · exact (hnot (G.causalLe_trans hby hya)).elim
  obtain ⟨s, hs_lin, hrs⟩ := @extend_partialOrder V r hr_po
  let lin : LinearOrder V :=
    { le := s
      le_refl := hs_lin.refl
      le_trans := fun a b c => hs_lin.trans a b c
      le_antisymm := fun a b => hs_lin.antisymm a b
      le_total := hs_lin.total
      toDecidableLE := Classical.decRel _ }
  have hresp : ∀ {u v : V}, G.Ancestor u v → lin.lt u v := by
    intro u v huv
    rw [lin.lt_iff_le_not_ge]
    refine ⟨hrs u v (Or.inl huv.to_reflTransGen), fun hvu => ?_⟩
    have heq : u = v := lin.le_antisymm u v (hrs u v (Or.inl huv.to_reflTransGen)) hvu
    exact G.ancestor_ne huv heq
  refine ⟨⟨lin, hresp⟩, ?_⟩
  rw [lin.lt_iff_le_not_ge]
  refine ⟨hrs a b (Or.inr ⟨G.causalLe_refl a, G.causalLe_refl b⟩), fun hba => ?_⟩
  have heq : a = b :=
    lin.le_antisymm a b (hrs a b (Or.inr ⟨G.causalLe_refl a, G.causalLe_refl b⟩)) hba
  exact hnot (heq ▸ G.causalLe_refl a)

/-- In any finite acyclic causal graph `G`, any two causally unrelated events `a, b` can be
ordered oppositely by two causally consistent linear time extensions: there exist
`O₁, O₂ : LinearTimeExtension G` with `O₁.lin.lt a b` and `O₂.lin.lt b a`. -/
theorem unrelated_events_orderable_oppositely {V : Type*} [Fintype V] (G : CausalGraph V)
    {a b : V} (hunrel : G.Unrelated a b) :
    ∃ O₁ O₂ : LinearTimeExtension G, O₁.lin.lt a b ∧ O₂.lin.lt b a := by
  obtain ⟨O₁, h₁⟩ := exists_linearTimeExtension_with_lt G hunrel.2
  obtain ⟨O₂, h₂⟩ := exists_linearTimeExtension_with_lt G hunrel.1
  exact ⟨O₁, O₂, h₁, h₂⟩

/-- The only direct causal edge on the witness graph: `0` causes `1`. -/
private def edgeBeside (u v : Fin 3) : Prop :=
  u = 0 ∧ v = 1

private theorem edgeBeside_transGen {u v : Fin 3} :
    Relation.TransGen edgeBeside u v ↔ u = 0 ∧ v = 1 := by
  constructor
  · intro h
    induction h with
    | single h =>
      exact h
    | tail _ hstep ih =>
      rcases hstep with ⟨hb0, hv1⟩
      rcases ih with ⟨-, hb1⟩
      exact absurd (hb0.symm.trans hb1) (by decide : (0 : Fin 3) ≠ 1)
  · rintro ⟨rfl, rfl⟩
    exact Relation.TransGen.single ⟨rfl, rfl⟩

private theorem edgeBeside_reflTransGen {u v : Fin 3} :
    Relation.ReflTransGen edgeBeside u v ↔ u = v ∨ u = 0 ∧ v = 1 := by
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl rfl
    | tail _ hstep ih =>
      rcases hstep with ⟨hb0, hv1⟩
      rcases ih with hrefl | ⟨-, hb1⟩
      · subst hrefl
        exact Or.inr ⟨hb0, hv1⟩
      · exact absurd (hb1.symm.trans hb0) (by decide : (1 : Fin 3) ≠ 0)
  · rintro (rfl | ⟨rfl, rfl⟩)
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single ⟨rfl, rfl⟩

/-- Rank for the extension that places the unrelated event `2` before `0`,
while keeping the causal edge `0 < 1`: order `2 < 0 < 1`. -/
private def rankAfter (x : Fin 3) : ℕ :=
  match x with
  | 0 => 1
  | 1 => 2
  | 2 => 0

private theorem rankAfter_injective : Function.Injective rankAfter := by
  intro a b h
  fin_cases a <;> fin_cases b <;> first | rfl | simp [rankAfter] at h

/-- Three events with one causal edge `0 → 1` beside the incomparable pair `0`, `2`. -/
def causalEdgeBesideUnrelated : CausalGraph (Fin 3) where
  edge := edgeBeside
  acyclic v h := by
    rcases edgeBeside_transGen.mp h with ⟨hv0, hv1⟩
    exact absurd (hv0.symm.trans hv1) (by decide : (0 : Fin 3) ≠ 1)

/-- **PROVED.** On `causalEdgeBesideUnrelated`, `0` causes `1`, `0` and `2` are causally
unrelated, and two causally consistent extensions order that pair oppositely. Both
extensions keep `0 < 1`, so `respects_causal` is not discharged by an empty edge set. -/
theorem two_event_unrelated_witness :
    causalEdgeBesideUnrelated.edge 0 1 ∧
    causalEdgeBesideUnrelated.Unrelated 0 2 ∧
    ∃ O₁ O₂ : LinearTimeExtension causalEdgeBesideUnrelated,
      O₁.lin.lt 0 2 ∧ O₂.lin.lt 2 0 ∧ O₁.lin.lt 0 1 ∧ O₂.lin.lt 0 1 := by
  have hedge : causalEdgeBesideUnrelated.edge 0 1 := ⟨rfl, rfl⟩
  have hunrel : causalEdgeBesideUnrelated.Unrelated 0 2 := by
    constructor
    · intro h
      rcases edgeBeside_reflTransGen.mp h with heq | hanc
      · exact absurd heq (by decide : (0 : Fin 3) ≠ 2)
      · exact absurd hanc.2 (by decide : (2 : Fin 3) ≠ 1)
    · intro h
      rcases edgeBeside_reflTransGen.mp h with heq | hanc
      · exact absurd heq (by decide : (2 : Fin 3) ≠ 0)
      · exact absurd hanc.1 (by decide : (2 : Fin 3) ≠ 0)
  have hanc : causalEdgeBesideUnrelated.Ancestor 0 1 :=
    edgeBeside_transGen.mpr ⟨rfl, rfl⟩
  let O₁ : LinearTimeExtension causalEdgeBesideUnrelated :=
    { lin := inferInstance
      respects_causal := by
        intro u v h
        rcases edgeBeside_transGen.mp h with ⟨rfl, rfl⟩
        decide }
  let lin₂ : LinearOrder (Fin 3) := LinearOrder.lift' rankAfter rankAfter_injective
  let O₂ : LinearTimeExtension causalEdgeBesideUnrelated :=
    { lin := lin₂
      respects_causal := by
        intro u v h
        rcases edgeBeside_transGen.mp h with ⟨rfl, rfl⟩
        show rankAfter 0 < rankAfter 1
        decide }
  refine ⟨hedge, hunrel, O₁, O₂, ?_, ?_, O₁.respects_causal hanc, O₂.respects_causal hanc⟩
  · decide
  · show rankAfter 2 < rankAfter 0
    decide

/-! ### Link to `Unification.Simultaneity` (1+1 Minkowski space) -/

/-- Strict future causal precedence in 1+1 Minkowski space (`c = 1`, `Simultaneity.Event`):
`e₂` lies in the future causal light cone of `e₁` (`t₁ < t₂` and `|x₂ - x₁| ≤ t₂ - t₁`). -/
def minkowskiCausalLt (e₁ e₂ : Simultaneity.Event) : Prop :=
  e₁.1 < e₂.1 ∧ |e₂.2 - e₁.2| ≤ e₂.1 - e₁.1

theorem minkowskiCausalLt_irrefl (e : Simultaneity.Event) : ¬ minkowskiCausalLt e e :=
  fun h => lt_irrefl e.1 h.1

theorem minkowskiCausalLt_trans {e₁ e₂ e₃ : Simultaneity.Event}
    (h₁₂ : minkowskiCausalLt e₁ e₂) (h₂₃ : minkowskiCausalLt e₂ e₃) :
    minkowskiCausalLt e₁ e₃ := by
  refine ⟨lt_trans h₁₂.1 h₂₃.1, ?_⟩
  have htri : |e₃.2 - e₁.2| ≤ |e₃.2 - e₂.2| + |e₂.2 - e₁.2| := by
    have hsplit : e₃.2 - e₁.2 = (e₃.2 - e₂.2) + (e₂.2 - e₁.2) := by ring
    rw [hsplit]
    exact abs_add_le _ _
  linarith [h₁₂.2, h₂₃.2]

/-- **PROVED** (cf. Einstein 1905, the Lorentz boost `Simultaneity.boost`).
Every subluminal boost preserves future causal precedence in 1+1 Minkowski space:
`minkowskiCausalLt e₁ e₂` implies
`minkowskiCausalLt (Simultaneity.boost v e₁) (Simultaneity.boost v e₂)`,
both the strict time order and the spatial cone bound. -/
theorem boost_preserves_minkowskiCausalLt (v : Simultaneity.Velocity)
    {e₁ e₂ : Simultaneity.Event} (hc : minkowskiCausalLt e₁ e₂) :
    minkowskiCausalLt (Simultaneity.boost v e₁) (Simultaneity.boost v e₂) := by
  have hdt : 0 < e₂.1 - e₁.1 := sub_pos.mpr hc.1
  have hdiff := Simultaneity.boost_time_diff v e₁ e₂
  have hv := abs_lt.mp v.abs_lt_one
  have hγ : 0 < Simultaneity.gamma v := Simultaneity.gamma_pos v
  have hbound : v.val * (e₂.2 - e₁.2) < e₂.1 - e₁.1 := by
    have h1 : v.val * (e₂.2 - e₁.2) ≤ |v.val| * |e₂.2 - e₁.2| := by
      calc
        v.val * (e₂.2 - e₁.2) ≤ |v.val * (e₂.2 - e₁.2)| := le_abs_self _
        _ = |v.val| * |e₂.2 - e₁.2| := abs_mul _ _
    have h2 : |v.val| * |e₂.2 - e₁.2| ≤ |v.val| * (e₂.1 - e₁.1) :=
      mul_le_mul_of_nonneg_left hc.2 (abs_nonneg _)
    have h3 : |v.val| * (e₂.1 - e₁.1) < 1 * (e₂.1 - e₁.1) :=
      mul_lt_mul_of_pos_right v.abs_lt_one hdt
    linarith
  have hdx' : (Simultaneity.boost v e₂).2 - (Simultaneity.boost v e₁).2 =
      Simultaneity.gamma v * ((e₂.2 - e₁.2) - v.val * (e₂.1 - e₁.1)) := by
    simp only [Simultaneity.boost]
    ring
  have hcore : |(e₂.2 - e₁.2) - v.val * (e₂.1 - e₁.1)| ≤
      (e₂.1 - e₁.1) - v.val * (e₂.2 - e₁.2) := by
    rw [abs_le]
    constructor
    · have hdx_ge : -(e₂.1 - e₁.1) ≤ e₂.2 - e₁.2 := (abs_le.mp hc.2).1
      nlinarith [hv.1, hdx_ge]
    · have hdx_le : e₂.2 - e₁.2 ≤ e₂.1 - e₁.1 := (abs_le.mp hc.2).2
      nlinarith [hv.2, hdx_le]
  refine ⟨?_, ?_⟩
  · have hpos : 0 < (Simultaneity.boost v e₂).1 - (Simultaneity.boost v e₁).1 := by
      rw [hdiff]
      exact mul_pos hγ (sub_pos.mpr hbound)
    linarith
  · rw [hdx', hdiff, abs_mul, abs_of_pos hγ]
    exact mul_le_mul_of_nonneg_left hcore hγ.le

private theorem minkowskiCausalLt_of_transGen {n : ℕ} (E : Fin n → Simultaneity.Event)
    {i j : Fin n} (h : Relation.TransGen (fun a b => minkowskiCausalLt (E a) (E b)) i j) :
    minkowskiCausalLt (E i) (E j) := by
  induction h with
  | single h1 => exact h1
  | tail _ h2 ih => exact minkowskiCausalLt_trans ih h2

/-- Any finite configuration of events `E : Fin n → Simultaneity.Event` in 1+1 Minkowski space
forms a finite acyclic `CausalGraph (Fin n)` under `minkowskiCausalLt`. -/
def minkowskiFiniteCausalGraph {n : ℕ} (E : Fin n → Simultaneity.Event) :
    CausalGraph (Fin n) where
  edge i j := minkowskiCausalLt (E i) (E j)
  acyclic i h := minkowskiCausalLt_irrefl (E i) (minkowskiCausalLt_of_transGen E h)

/-- **PROVED.** Coordinate time of a Lorentz boost strictly respects ancestry in
`minkowskiFiniteCausalGraph E`. This is the time component of
`boost_preserves_minkowskiCausalLt`, not a separate cone theorem. -/
theorem minkowski_boost_respects_ancestor {n : ℕ} (E : Fin n → Simultaneity.Event)
    (v : Simultaneity.Velocity) {i j : Fin n}
    (hanc : (minkowskiFiniteCausalGraph E).Ancestor i j) :
    (Simultaneity.boost v (E i)).1 < (Simultaneity.boost v (E j)).1 := by
  induction hanc with
  | single h1 => exact (boost_preserves_minkowskiCausalLt v h1).1
  | tail _ h2 ih => exact lt_trans ih (boost_preserves_minkowskiCausalLt v h2).1

/-- **PROVED** (cf. Einstein 1905, via `Simultaneity.simultaneous_order_flips`).
Rest-frame simultaneous, spatially separated events are causally unrelated and flip
time order across opposite boosts. Causal pairs do not flip time order. The absence of
a boost-invariant central clock is the unconditional import `Simultaneity.no_central_clock`;
it does not use `hdt` or `hdx` and is not a conjunct here. -/
theorem minkowski_spacelike_flips {e₁ e₂ : Simultaneity.Event}
    (hdt : e₁.1 = e₂.1) (hdx : e₁.2 < e₂.2) :
    (¬ minkowskiCausalLt e₁ e₂ ∧ ¬ minkowskiCausalLt e₂ e₁) ∧
    ((∃ v : Simultaneity.Velocity, (Simultaneity.boost v e₂).1 < (Simultaneity.boost v e₁).1) ∧
     (∃ v : Simultaneity.Velocity, (Simultaneity.boost v e₁).1 < (Simultaneity.boost v e₂).1)) ∧
    (∀ (a b : Simultaneity.Event), minkowskiCausalLt a b →
      ∀ v₁ v₂ : Simultaneity.Velocity,
        (Simultaneity.boost v₁ a).1 < (Simultaneity.boost v₁ b).1 ∧
        ¬ (Simultaneity.boost v₂ b).1 < (Simultaneity.boost v₂ a).1) := by
  refine ⟨⟨fun h => lt_irrefl e₁.1 (hdt ▸ h.1), fun h => lt_irrefl e₁.1 (hdt ▸ h.1)⟩,
    Simultaneity.simultaneous_order_flips hdt hdx, ?_⟩
  intro a b hab v₁ v₂
  exact ⟨(boost_preserves_minkowskiCausalLt v₁ hab).1,
    lt_asymm (boost_preserves_minkowskiCausalLt v₂ hab).1⟩

/-! ## Section 5: Arrow From Information Refinement -/

/-- A sequence of σ-algebras on `Ω` is refining when each step contains all information
(measurable events) of the previous step. -/
def IsRefiningSequence {Ω : Type*} (ℱ : ℕ → MeasurableSpace Ω) : Prop :=
  ∀ n : ℕ, ℱ n ≤ ℱ (n + 1)

/-- A sequence of σ-algebras is strictly refining when each step strictly enlarges the
measurable information. -/
def IsStrictlyRefiningSequence {Ω : Type*} (ℱ : ℕ → MeasurableSpace Ω) : Prop :=
  ∀ n : ℕ, ℱ n < ℱ (n + 1)

/-- Every refining measurement sequence forms a monotone chain under
information inclusion (`≤` on `MeasurableSpace Ω`). -/
theorem refiningSequence_monotone {Ω : Type*} {ℱ : ℕ → MeasurableSpace Ω}
    (h : IsRefiningSequence ℱ) : Monotone ℱ :=
  monotone_nat_of_le_succ h

/-- Every strictly refining measurement sequence is strictly monotone (`StrictMono`). -/
theorem strictlyRefiningSequence_strictMono {Ω : Type*} {ℱ : ℕ → MeasurableSpace Ω}
    (h : IsStrictlyRefiningSequence ℱ) : StrictMono ℱ :=
  strictMono_nat_of_lt_succ h

/-- Along a strictly refining sequence,
a later σ-algebra is never contained in an earlier one: the arrow is fixed by information
inclusion. -/
theorem strictlyRefining_irreversible {Ω : Type*} {ℱ : ℕ → MeasurableSpace Ω}
    (h : IsStrictlyRefiningSequence ℱ) {m n : ℕ} (hmn : m < n) :
    ¬ (ℱ n ≤ ℱ m) :=
  not_le_of_gt (strictlyRefiningSequence_strictMono h hmn)

/-- Cumulative σ-algebra (filtration) generated by a sequence of observations
`obs k : Ω → O k` up to step `n`. -/
@[instance_reducible]
def cumulativeSigma {Ω : Type*} {O : ℕ → Type*} (obs : ∀ k : ℕ, Ω → O k) (n : ℕ) :
    MeasurableSpace Ω :=
  ⨆ k ≤ n, MeasurableSpace.comap (obs k) ⊤

/-- Accumulating observations always yields a monotone refining chain of σ-algebras. -/
theorem cumulativeSigma_monotone {Ω : Type*} {O : ℕ → Type*} (obs : ∀ k : ℕ, Ω → O k) :
    Monotone (cumulativeSigma obs) := by
  intro m n hmn
  unfold cumulativeSigma
  refine iSup₂_le fun k hk => ?_
  exact le_iSup₂_of_le k (le_trans hk hmn) le_rfl

/-! ### Connection to `Unification.MeasurementAsErasure` (Block-Diagonalising Cuts) -/

/-- The σ-algebra on a basis `ι` generated by a block-diagonalising measurement cut
`blk : ι → β` (all unions of blocks). -/
@[instance_reducible]
def blockSigma {ι β : Type*} (blk : ι → β) : MeasurableSpace ι :=
  MeasurableSpace.comap blk ⊤

/-- Partition refinement for block-diagonalising cuts: `blk₂` refines `blk₁` when sharing a
`blk₂`-block implies sharing a `blk₁`-block (equivalently, `blk₁` factors through `blk₂`). -/
def BlockRefines {ι β₁ β₂ : Type*} (blk₁ : ι → β₁) (blk₂ : ι → β₂) : Prop :=
  ∀ i j : ι, blk₂ i = blk₂ j → blk₁ i = blk₁ j

/-- For any two block-labellings `blk₁`, `blk₂`,
information inclusion `blockSigma blk₁ ≤ blockSigma blk₂` holds if and only if `blk₂`
refines the block partition of `blk₁`. -/
theorem blockSigma_le_iff_blockRefines {ι β₁ β₂ : Type*} (blk₁ : ι → β₁) (blk₂ : ι → β₂) :
    blockSigma blk₁ ≤ blockSigma blk₂ ↔ BlockRefines blk₁ blk₂ := by
  constructor
  · intro hle i j hij
    have hm1 : @MeasurableSet ι (blockSigma blk₁) (blk₁ ⁻¹' {blk₁ i}) :=
      ⟨{blk₁ i}, trivial, rfl⟩
    obtain ⟨B, -, hB⟩ := hle _ hm1
    have hi : i ∈ blk₂ ⁻¹' B := by
      rw [hB]
      exact Set.mem_singleton _
    have hj : j ∈ blk₂ ⁻¹' B := by
      change blk₂ j ∈ B
      rw [← hij]
      exact hi
    rw [hB] at hj
    exact hj.symm
  · intro href s hs
    obtain ⟨A, -, rfl⟩ := hs
    refine ⟨{ b : β₂ | ∃ i : ι, blk₂ i = b ∧ blk₁ i ∈ A }, trivial, ?_⟩
    ext j
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨i, hij, hiA⟩
      have h1 : blk₁ i = blk₁ j := href i j hij
      rwa [← h1]
    · intro hjA
      exact ⟨j, rfl, hjA⟩

/-- When cut `blk₂` refines cut `blk₁`, block-diagonalising
with `blk₂` absorbs `blk₁` in both orders (`pinch blk₂ (pinch blk₁ ρ) = pinch blk₂ ρ` and
`pinch blk₁ (pinch blk₂ ρ) = pinch blk₂ ρ`). -/
theorem pinch_comp_of_blockRefines {ι β₁ β₂ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype β₁] [DecidableEq β₁] [Fintype β₂] [DecidableEq β₂]
    {blk₁ : ι → β₁} {blk₂ : ι → β₂} (href : BlockRefines blk₁ blk₂) (ρ : Matrix ι ι ℂ) :
    MeasurementAsErasure.pinch blk₂ (MeasurementAsErasure.pinch blk₁ ρ) =
      MeasurementAsErasure.pinch blk₂ ρ ∧
    MeasurementAsErasure.pinch blk₁ (MeasurementAsErasure.pinch blk₂ ρ) =
      MeasurementAsErasure.pinch blk₂ ρ := by
  constructor <;> ext i j
  · simp only [MeasurementAsErasure.pinch_apply]
    by_cases h2 : blk₂ i = blk₂ j
    · simp [h2, href i j h2]
    · simp [h2]
  · simp only [MeasurementAsErasure.pinch_apply]
    by_cases h2 : blk₂ i = blk₂ j
    · simp [h2, href i j h2]
    · simp [h2]

/-- Along any refinement of
block-diagonalising cuts (`blockSigma blk₁ ≤ blockSigma blk₂`), purity is non-increasing
and both Rényi-2 entropy and von Neumann entropy are non-decreasing (reusing
`Unification.MeasurementAsErasure`). -/
theorem pinchDensity_entropy_mono_of_blockRefines {ι β₁ β₂ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype β₁] [DecidableEq β₁] [Fintype β₂] [DecidableEq β₂]
    {blk₁ : ι → β₁} {blk₂ : ι → β₂} (hle : blockSigma blk₁ ≤ blockSigma blk₂)
    (ρ : MeasurementAsErasure.DensityMatrix ι) :
    MeasurementAsErasure.purity (MeasurementAsErasure.pinchDensity blk₂ ρ).mat ≤
      MeasurementAsErasure.purity (MeasurementAsErasure.pinchDensity blk₁ ρ).mat ∧
    MeasurementAsErasure.renyi2Entropy (MeasurementAsErasure.pinchDensity blk₁ ρ).mat ≤
      MeasurementAsErasure.renyi2Entropy (MeasurementAsErasure.pinchDensity blk₂ ρ).mat ∧
    MeasurementAsErasure.vonNeumannEntropy (MeasurementAsErasure.pinchDensity blk₁ ρ) ≤
      MeasurementAsErasure.vonNeumannEntropy (MeasurementAsErasure.pinchDensity blk₂ ρ) := by
  have href : BlockRefines blk₁ blk₂ := (blockSigma_le_iff_blockRefines blk₁ blk₂).mp hle
  have hcomp : MeasurementAsErasure.pinchDensity blk₂ (MeasurementAsErasure.pinchDensity blk₁ ρ) =
      MeasurementAsErasure.pinchDensity blk₂ ρ := by
    ext i j
    simp only [MeasurementAsErasure.pinchDensity_mat]
    exact congrFun (congrFun (pinch_comp_of_blockRefines href ρ.mat).1 i) j
  refine ⟨?_, ?_, ?_⟩
  · rw [← hcomp]
    exact MeasurementAsErasure.purity_pinch_le blk₂
      (MeasurementAsErasure.pinchDensity blk₁ ρ).isHermitian
  · rw [← hcomp]
    exact MeasurementAsErasure.renyi2Entropy_pinch_ge blk₂
      (MeasurementAsErasure.pinchDensity blk₁ ρ)
  · rw [← hcomp]
    exact MeasurementAsErasure.vonNeumann_pinch_ge blk₂
      (MeasurementAsErasure.pinchDensity blk₁ ρ)

/-! ### Extra Hypothesis Needed for Linear Time, and Two-Record Counterexample -/

/-- Exact extra hypothesis yielding linear time from refinement: every information state in
`S` belongs to a single refining measurement record `ℱ : ℕ → MeasurableSpace Ω`. -/
def IsSingleRecordFamily {Ω : Type*} (S : Set (MeasurableSpace Ω)) : Prop :=
  ∃ ℱ : ℕ → MeasurableSpace Ω, IsRefiningSequence ℱ ∧ S ⊆ Set.range ℱ

/-- Order-embedding of information inclusion into `ℕ`: a map `τ : S → ℕ` with
`a.1 ≤ b.1 ↔ τ a ≤ τ b`. The name records the reading of `τ` as a clock; the
statement is the embedding. -/
def HasOrderReflectingClock {Ω : Type*} (S : Set (MeasurableSpace Ω)) : Prop :=
  ∃ τ : S → ℕ, ∀ a b : S, a.1 ≤ b.1 ↔ τ a ≤ τ b

/-- Under the extra hypothesis
`IsSingleRecordFamily S`, information inclusion is total on `S` (`IsChain (· ≤ ·) S`) and
induces a `LinearOrder S`. -/
theorem single_record_gives_linear_order {Ω : Type*} {S : Set (MeasurableSpace Ω)}
    (h : IsSingleRecordFamily S) :
    IsChain (· ≤ ·) S ∧ Nonempty (LinearOrder S) := by
  rcases h with ⟨ℱ, href, hsub⟩
  have hmono := refiningSequence_monotone href
  have hchain : IsChain (· ≤ ·) S := by
    intro m₁ hm₁ m₂ hm₂ _
    obtain ⟨n₁, rfl⟩ := hsub hm₁
    obtain ⟨n₂, rfl⟩ := hsub hm₂
    rcases le_total n₁ n₂ with hle | hle
    · exact Or.inl (hmono hle)
    · exact Or.inr (hmono hle)
  have htot : ∀ a b : S, a.1 ≤ b.1 ∨ b.1 ≤ a.1 := by
    intro a b
    by_cases heq : a.1 = b.1
    · exact Or.inl (heq ▸ le_rfl)
    · exact hchain a.2 b.2 heq
  let lin : LinearOrder S :=
    { (inferInstance : PartialOrder S) with
      le_total := htot
      toDecidableLE := Classical.decRel _ }
  exact ⟨hchain, ⟨lin⟩⟩

/-- **PROVED.** If information inclusion on `S` order-embeds into `ℕ`
(`HasOrderReflectingClock`), then inclusion is total on `S`. Totality is the
embedding into a linear order, unpacked here into `IsChain` and a `LinearOrder`. -/
theorem clock_synced_gives_linear_order {Ω : Type*} {S : Set (MeasurableSpace Ω)}
    (h : HasOrderReflectingClock S) :
    IsChain (· ≤ ·) S ∧ Nonempty (LinearOrder S) := by
  rcases h with ⟨τ, hτ⟩
  have htot : ∀ a b : S, a.1 ≤ b.1 ∨ b.1 ≤ a.1 := by
    intro a b
    rcases le_total (τ a) (τ b) with hle | hle
    · exact Or.inl ((hτ a b).mpr hle)
    · exact Or.inr ((hτ b a).mpr hle)
  have hchain : IsChain (· ≤ ·) S := fun m₁ hm₁ m₂ hm₂ _ => htot ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩
  let lin : LinearOrder S :=
    { (inferInstance : PartialOrder S) with
      le_total := htot
      toDecidableLE := Classical.decRel _ }
  exact ⟨hchain, ⟨lin⟩⟩

/-- Record A on the two-bit space `Bool × Bool`: refines from trivial `⊥` to reading the
first bit (`Prod.fst`). -/
@[instance_reducible]
def twoBitRecordA : Fin 2 → MeasurableSpace (Bool × Bool)
  | ⟨0, _⟩ => ⊥
  | ⟨1, _⟩ => blockSigma Prod.fst

/-- Record B on the two-bit space `Bool × Bool`: refines from trivial `⊥` to reading the
second bit (`Prod.snd`). -/
@[instance_reducible]
def twoBitRecordB : Fin 2 → MeasurableSpace (Bool × Bool)
  | ⟨0, _⟩ => ⊥
  | ⟨1, _⟩ => blockSigma Prod.snd

/-- On `Bool × Bool`, `twoBitRecordA` and
`twoBitRecordB` are each strictly refining (`⊥ < m`), yet their post-measurement
σ-algebras `blockSigma Prod.fst` and `blockSigma Prod.snd` are incomparable under
information inclusion. -/
theorem two_record_incomparable_sigma :
    twoBitRecordA 0 < twoBitRecordA 1 ∧
    twoBitRecordB 0 < twoBitRecordB 1 ∧
    ¬ (twoBitRecordA 1 ≤ twoBitRecordB 1) ∧
    ¬ (twoBitRecordB 1 ≤ twoBitRecordA 1) := by
  have hAB : ¬ (blockSigma (Prod.fst : Bool × Bool → Bool) ≤ blockSigma Prod.snd) := by
    rw [blockSigma_le_iff_blockRefines]
    intro href
    have h := href (false, false) (true, false) rfl
    exact Bool.false_ne_true h
  have hBA : ¬ (blockSigma (Prod.snd : Bool × Bool → Bool) ≤ blockSigma Prod.fst) := by
    rw [blockSigma_le_iff_blockRefines]
    intro href
    have h := href (false, false) (false, true) rfl
    exact Bool.false_ne_true h
  have hA_strict : (⊥ : MeasurableSpace (Bool × Bool)) < blockSigma Prod.fst := by
    refine lt_of_le_of_ne bot_le ?_
    intro heq
    have hm : @MeasurableSet (Bool × Bool) (blockSigma Prod.fst) (Prod.fst ⁻¹' {true}) :=
      ⟨{true}, trivial, rfl⟩
    rw [← heq] at hm
    rcases MeasurableSpace.measurableSet_bot_iff.mp hm with hemp | huniv
    · have hmem : (true, false) ∈ (∅ : Set (Bool × Bool)) := hemp ▸ rfl
      exact hmem
    · have hmem : (false, false) ∈ (Prod.fst ⁻¹' {true} : Set (Bool × Bool)) := by
        rw [huniv]; trivial
      exact Bool.false_ne_true hmem
  have hB_strict : (⊥ : MeasurableSpace (Bool × Bool)) < blockSigma Prod.snd := by
    refine lt_of_le_of_ne bot_le ?_
    intro heq
    have hm : @MeasurableSet (Bool × Bool) (blockSigma Prod.snd) (Prod.snd ⁻¹' {true}) :=
      ⟨{true}, trivial, rfl⟩
    rw [← heq] at hm
    rcases MeasurableSpace.measurableSet_bot_iff.mp hm with hemp | huniv
    · have hmem : (false, true) ∈ (∅ : Set (Bool × Bool)) := hemp ▸ rfl
      exact hmem
    · have hmem : (false, false) ∈ (Prod.snd ⁻¹' {true} : Set (Bool × Bool)) := by
        rw [huniv]; trivial
      exact Bool.false_ne_true hmem
  exact ⟨hA_strict, hB_strict, hAB, hBA⟩

/-- Without the single-record hypothesis or an order-embedding of inclusion into `ℕ`,
the two-record set `{twoBitRecordA 1, twoBitRecordB 1}` is not a chain. -/
theorem two_record_no_linear_refinement :
    let S : Set (MeasurableSpace (Bool × Bool)) := {twoBitRecordA 1, twoBitRecordB 1}
    ¬ IsChain (· ≤ ·) S ∧
    ¬ IsSingleRecordFamily S ∧
    ¬ HasOrderReflectingClock S := by
  intro S
  have ⟨_, _, hAB, hBA⟩ := two_record_incomparable_sigma
  have hne : twoBitRecordA 1 ≠ twoBitRecordB 1 := fun heq => hAB (heq ▸ le_rfl)
  have hnot_chain : ¬ IsChain (· ≤ ·) S := by
    intro hch
    rcases hch (Set.mem_insert _ _) (Set.mem_insert_of_mem _ (Set.mem_singleton _)) hne with h | h
    · exact hAB h
    · exact hBA h
  exact ⟨hnot_chain,
    fun hsingle => hnot_chain (single_record_gives_linear_order hsingle).1,
    fun hclk => hnot_chain (clock_synced_gives_linear_order hclk).1⟩

/-- The same two-record counterexample expressed directly on block-diagonalising cuts:
neither `Prod.fst` nor `Prod.snd` refines the other on `Bool × Bool`. -/
theorem two_cut_incomparable :
    ¬ BlockRefines (Prod.fst : Bool × Bool → Bool) Prod.snd ∧
    ¬ BlockRefines (Prod.snd : Bool × Bool → Bool) Prod.fst := by
  have ⟨_, _, hAB, hBA⟩ := two_record_incomparable_sigma
  exact ⟨mt (blockSigma_le_iff_blockRefines Prod.fst Prod.snd).mpr hAB,
    mt (blockSigma_le_iff_blockRefines Prod.snd Prod.fst).mpr hBA⟩

/-! ## Section 6: Malament's Timelike-Curve Theorem (`NAMED PREMISE`) -/

/-- **NAMED PREMISE (Malament 1977, *J. Math. Phys.* 18, 1399–1404,
"The class of continuous timelike curves determines the topology of spacetime",
DOI `10.1063/1.523436`):**

In past- and future-distinguishing spacetimes, a bijection that preserves and reflects
the class of continuous timelike curves is a homeomorphism.

`pastFutureDistinguishing` is Malament's hypothesis, supplied rather than defined: this
module has no Lorentzian metric. The curve classes are data. The conclusion is a
homeomorphism (`Continuous` in both directions) for the supplied topologies, not an
uninterpreted predicate. This is not the claim that causal bijections are conformal
isometries. The theorem is NOT proved in this module. -/
structure MalamentTimelikeTopologyPremise (M₁ M₂ : Type*)
    [TopologicalSpace M₁] [TopologicalSpace M₂] where
  /-- Continuous timelike curves of the first spacetime. -/
  timelikeCurve₁ : Set (ℝ → M₁)
  /-- Continuous timelike curves of the second spacetime. -/
  timelikeCurve₂ : Set (ℝ → M₂)
  /-- Both spacetimes are past- and future-distinguishing (Malament 1977 hypothesis). -/
  pastFutureDistinguishing : Prop
  /-- Malament 1977: under that hypothesis, a bijection preserving continuous timelike
  curves in both directions is a homeomorphism. -/
  timelikeCurves_determine_topology :
    pastFutureDistinguishing →
    ∀ f : M₁ ≃ M₂,
      (∀ γ : ℝ → M₁, γ ∈ timelikeCurve₁ ↔ (⇑f ∘ γ) ∈ timelikeCurve₂) →
      Continuous (⇑f) ∧ Continuous (⇑f.symm)

end Unification.CausalTime

/-! ## Kernel Axiom Audits -/

#print axioms Unification.CausalTime.CausalGraph.isStrictOrder_ancestor
#print axioms Unification.CausalTime.CausalGraph.causalLe_antisymm
#print axioms Unification.CausalTime.CausalGraph.ancestor_wellFounded
#print axioms Unification.CausalTime.CausalGraph.isRoot_iff_minimal
#print axioms Unification.CausalTime.CausalGraph.exists_root_causalLe
#print axioms Unification.CausalTime.CausalGraph.nonempty_root
#print axioms Unification.CausalTime.StructuralCausalModel.eval_isSolution
#print axioms Unification.CausalTime.StructuralCausalModel.solution_unique
#print axioms Unification.CausalTime.StructuralCausalModel.scm_root_factorisation
#print axioms Unification.CausalTime.StructuralCausalModel.eval_depends_only_on_ancestral_roots
#print axioms Unification.CausalTime.StructuralCausalModel.scm_exogenous_process_factorisation
#print axioms Unification.CausalTime.CausalRecord.linearOrder_lt_unique
#print axioms Unification.CausalTime.CausalRecord.exists_unique_fin_enumeration
#print axioms Unification.CausalTime.causalPath_strictMono
#print axioms Unification.CausalTime.causalPath_order_iff
#print axioms Unification.CausalTime.causally_related_never_reversed
#print axioms Unification.CausalTime.records_agree_on_shared_events
#print axioms Unification.CausalTime.unrelated_events_orderable_oppositely
#print axioms Unification.CausalTime.two_event_unrelated_witness
#print axioms Unification.CausalTime.boost_preserves_minkowskiCausalLt
#print axioms Unification.CausalTime.minkowski_boost_respects_ancestor
#print axioms Unification.CausalTime.minkowski_spacelike_flips
#print axioms Unification.CausalTime.refiningSequence_monotone
#print axioms Unification.CausalTime.strictlyRefiningSequence_strictMono
#print axioms Unification.CausalTime.strictlyRefining_irreversible
#print axioms Unification.CausalTime.cumulativeSigma_monotone
#print axioms Unification.CausalTime.blockSigma_le_iff_blockRefines
#print axioms Unification.CausalTime.pinch_comp_of_blockRefines
#print axioms Unification.CausalTime.pinchDensity_entropy_mono_of_blockRefines
#print axioms Unification.CausalTime.single_record_gives_linear_order
#print axioms Unification.CausalTime.clock_synced_gives_linear_order
#print axioms Unification.CausalTime.two_record_incomparable_sigma
#print axioms Unification.CausalTime.two_record_no_linear_refinement
#print axioms Unification.CausalTime.two_cut_incomparable
