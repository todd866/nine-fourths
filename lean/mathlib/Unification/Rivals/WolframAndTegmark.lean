import Mathlib.Basic.Countable.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Unification.Rivals.Interface

/-!
# Rival 7: Wolfram's Hypergraph Model and Tegmark's Mathematical Universe Hypothesis

Formalises the core ontological commitments of two radical mathematical/computational
proposals in their strongest published forms:

- **Stephen Wolfram (2020)**, *"A Class of Models with the Potential to Represent
  Fundamental Physics"*, *Complex Systems* 29(2), 107–536.
- **Max Tegmark (2008)**, *"The Mathematical Universe"*, *Foundations of Physics* 38,
  101–150.

## Core commitments (entered as structure fields, never global postulates)
1. **Wolfram (`RewriteSystem`):** Space is a discrete hypergraph (collection of hyperedge
   tuples) evolving via local non-deterministic rewrite rules (`Step : S → S → Prop`),
   generating a multiway branching graph (`MultiStep := Relation.ReflTransGen Step`).
   Relativistic foliation independence enters via **causal invariance** (confluence /
   Church–Rosser property: `CausalInvariance`).
2. **Tegmark (`MathStructure`):** Under the Mathematical Universe Hypothesis (MUH),
   physical existence coincides with mathematical existence: every consistent relational
   structure `(Carrier, Rel)` exists equally in the Level IV ensemble up to isomorphism
   (`StructIso`).

## Summary of proved results
- **Derived strengths (Wolfram):**
  - `causal_invariance_of_diamond`: full multi-step Church–Rosser confluence from the local
    diamond property (`HasDiamond → IsCausallyInvariant`).
- **Derived properties & bridge (Tegmark):**
  - `muh_iso_preserves_basic_properties`: `StructIso S₁ S₂` preserves reflexivity, symmetry,
    and transitivity of `Rel` (explicitly these three relational properties, not an
    unformalised metatheorem over all first-order formulas).
  - `bridge_reversibleWhole_is_mathStructure`: under `reversibleWholeToMathStructure W`, the
    induced relation `Rel x y ↔ W.T x = y` is both functional (`∀ x, ∃! y, Rel x y`) and
    co-functional (`∀ y, ∃! x, Rel x y`), using bijectivity of `W.T : Ω ≃ Ω`.
- **Separating theorems:**
  - `hypergraph_countable`: for any countable atom type `V` (in particular `ℕ`), the
    hypergraph state space `Hypergraph V := List (List V)` is countable.
  - `nonconfluent_hypergraph_rule_exists`: an explicit `RewriteSystem (Hypergraph ℕ)` fails
    `IsCausallyInvariant` (a starting hypergraph `[[0, 1]]` branches to two distinct terminal
    hypergraphs `[[0, 2]]` and `[[0, 3]]` with no common descendant).
  - `nonconfluent_rule_exists`: minimal 3-state (`Fin 3`) witness failing `IsCausallyInvariant`.
  - `wolfram_causal_invariance_admits_all_dimensions`: for every `d : ℕ`, the coordinate
    increment rule `gridGrowthSystem d` on `Fin d → ℕ` satisfies `IsCausallyInvariant`.
  - `muh_non_selectivity`: `MathStructure` simultaneously admits a globally reflexive
    structure, a nonempty globally irreflexive structure, and a structure with carrier
    `Fin d → ℝ` for every `d : ℕ`.
-/

namespace Unification.Rivals.WolframAndTegmark

open Unification
open Unification.TimeFromReversibleWhole

noncomputable section

/-! ## Part A: Wolfram's Hypergraph / Multiway Rewriting Model (Wolfram 2020) -/

/-- A discrete hypergraph on atom type `V`: a finite list of hyperedges (tuples of atoms). -/
abbrev Hypergraph (V : Type*) := List (List V)

/-- **Countability of the Wolfram hypergraph state space (`hypergraph_countable`):**
Whenever the atom alphabet `V` is countable (e.g. `ℕ`), the entire state space
`Hypergraph V := List (List V)` of finite hypergraphs is countable. -/
theorem hypergraph_countable {V : Type*} [Countable V] : Countable (Hypergraph V) :=
  inferInstance

/-- Abstract multiway rewriting system (Wolfram 2020): states (such as hypergraphs) and a
local non-deterministic one-step rewrite relation `Step`. -/
structure RewriteSystem (S : Type*) where
  /-- One-step local rewrite relation `a → b`. -/
  Step : S → S → Prop

/-- Multi-step multiway evolution `a →* b` (reflexive-transitive closure of `Step`). -/
def RewriteSystem.MultiStep {S : Type*} (R : RewriteSystem S) : S → S → Prop :=
  Relation.ReflTransGen R.Step

/-- Local diamond property (one-step confluence): any two immediate rewrites from `a`
rejoin in at most one step. -/
def RewriteSystem.HasDiamond {S : Type*} (R : RewriteSystem S) : Prop :=
  ∀ {a b c : S}, R.Step a b → R.Step a c → ∃ d : S, R.Step b d ∧ R.Step c d

/-- Global causal invariance (Church–Rosser confluence, Wolfram 2020): any two finite
multiway rewrite sequences starting from `a` share a common descendant `d`. -/
def RewriteSystem.IsCausallyInvariant {S : Type*} (R : RewriteSystem S) : Prop :=
  ∀ {a b c : S}, R.MultiStep a b → R.MultiStep a c →
    ∃ d : S, R.MultiStep b d ∧ R.MultiStep c d

/-- Helper lemma (strip lemma): if `R.HasDiamond`, `a → b`, and `a →* c`,
then there exists `d` with `b →* d` and either `c = d` or `c → d`. -/
theorem diamond_strip_one_step {S : Type*} {R : RewriteSystem S} (hD : R.HasDiamond)
    {a b c : S} (hab : R.Step a b) (hac : R.MultiStep a c) :
    ∃ d : S, R.MultiStep b d ∧ (c = d ∨ R.Step c d) := by
  induction hac generalizing b with
  | refl =>
    exact ⟨b, Relation.ReflTransGen.refl, Or.inr hab⟩
  | @tail x y hax hxy ih =>
    obtain ⟨w, hbw, hxw⟩ := ih hab
    rcases hxw with rfl | hstep
    · exact ⟨y, Relation.ReflTransGen.tail hbw hxy, Or.inl rfl⟩
    · obtain ⟨d, hwd, hyd⟩ := hD hstep hxy
      exact ⟨d, Relation.ReflTransGen.tail hbw hwd, Or.inr hyd⟩

/-- **Wolfram Causal Invariance Theorem (`causal_invariance_of_diamond`):**
Every rewrite system satisfying the local diamond property is globally causally invariant
(Church–Rosser confluent): different update orders along the multiway graph always
converge to a common hypergraph state. -/
theorem causal_invariance_of_diamond {S : Type*} {R : RewriteSystem S} (hD : R.HasDiamond) :
    R.IsCausallyInvariant := by
  intro a b c hab hac
  induction hab generalizing c with
  | refl =>
    exact ⟨c, hac, Relation.ReflTransGen.refl⟩
  | @tail x y hax hxy ih =>
    obtain ⟨w, hxw, hcw⟩ := ih hac
    obtain ⟨d, hyd, hwd⟩ := diamond_strip_one_step hD hxy hxw
    refine ⟨d, hyd, ?_⟩
    rcases hwd with rfl | hstep
    · exact hcw
    · exact Relation.ReflTransGen.tail hcw hstep

/-- **Separating Theorem A1 (`nonconfluent_rule_exists`):**
Causal invariance is an extra dynamical assumption, not a theorem of generic rewrite rules:
there exists a 3-state rewrite system (`Fin 3`) that fails `IsCausallyInvariant`. -/
theorem nonconfluent_rule_exists :
    ∃ R : RewriteSystem (Fin 3), ¬ R.IsCausallyInvariant := by
  let R : RewriteSystem (Fin 3) := {
    Step := fun x y => (x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = 2)
  }
  refine ⟨R, fun hci => ?_⟩
  have h01 : R.MultiStep 0 1 := Relation.ReflTransGen.single (Or.inl ⟨rfl, rfl⟩)
  have h02 : R.MultiStep 0 2 := Relation.ReflTransGen.single (Or.inr ⟨rfl, rfl⟩)
  obtain ⟨d, h1d, h2d⟩ := hci h01 h02
  have hno1 : ∀ z, ¬ R.Step 1 z := by
    intro z hz
    rcases hz with ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
  have hno2 : ∀ z, ¬ R.Step 2 z := by
    intro z hz
    rcases hz with ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
  have hd1 : d = 1 := by
    cases (Relation.ReflTransGen.cases_head h1d) with
    | inl h => exact h.symm
    | inr h =>
      rcases h with ⟨w, hw, _⟩
      exact absurd hw (hno1 w)
  have hd2 : d = 2 := by
    cases (Relation.ReflTransGen.cases_head h2d) with
    | inl h => exact h.symm
    | inr h =>
      rcases h with ⟨w, hw, _⟩
      exact absurd hw (hno2 w)
  have h12 : (1 : Fin 3) = 2 := hd1.symm.trans hd2
  exact absurd h12 (by decide)

/-- **Separating Theorem A1b (`nonconfluent_hypergraph_rule_exists`):**
There exists a concrete hypergraph rewrite system `R : RewriteSystem (Hypergraph ℕ)` that
fails `IsCausallyInvariant`: starting from `[[0, 1]]`, two one-step edge rewrites produce
distinct terminal hypergraphs `[[0, 2]]` and `[[0, 3]]` with no common descendant (so the
resulting multiway causal history is not uniquely confluent). -/
theorem nonconfluent_hypergraph_rule_exists :
    ∃ (R : RewriteSystem (Hypergraph ℕ)) (h₀ h₁ h₂ : Hypergraph ℕ),
      R.Step h₀ h₁ ∧ R.Step h₀ h₂ ∧ h₁ ≠ h₂ ∧
      (∀ z, ¬ R.Step h₁ z) ∧ (∀ z, ¬ R.Step h₂ z) ∧ ¬ R.IsCausallyInvariant := by
  let h₀ : Hypergraph ℕ := [[0, 1]]
  let h₁ : Hypergraph ℕ := [[0, 2]]
  let h₂ : Hypergraph ℕ := [[0, 3]]
  let R : RewriteSystem (Hypergraph ℕ) := {
    Step := fun x y => (x = h₀ ∧ y = h₁) ∨ (x = h₀ ∧ y = h₂)
  }
  have h10 : h₁ ≠ h₀ := by decide
  have h20 : h₂ ≠ h₀ := by decide
  have h12 : h₁ ≠ h₂ := by decide
  have hno1 : ∀ z, ¬ R.Step h₁ z := by
    intro z hz
    rcases hz with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h10 h
  have hno2 : ∀ z, ¬ R.Step h₂ z := by
    intro z hz
    rcases hz with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h20 h
  refine ⟨R, h₀, h₁, h₂, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩, h12, hno1, hno2, fun hci => ?_⟩
  obtain ⟨d, h1d, h2d⟩ := hci (Relation.ReflTransGen.single (Or.inl ⟨rfl, rfl⟩))
                              (Relation.ReflTransGen.single (Or.inr ⟨rfl, rfl⟩))
  have hd1 : d = h₁ := by
    cases (Relation.ReflTransGen.cases_head h1d) with
    | inl h => exact h.symm
    | inr h => rcases h with ⟨w, hw, _⟩; exact absurd hw (hno1 w)
  have hd2 : d = h₂ := by
    cases (Relation.ReflTransGen.cases_head h2d) with
    | inl h => exact h.symm
    | inr h => rcases h with ⟨w, hw, _⟩; exact absurd hw (hno2 w)
  exact h12 (hd1.symm.trans hd2)

/-- Coordinatewise `d`-dimensional discrete lattice growth rule: increment any single
coordinate by `1` (models a `d`-dimensional causally invariant spatial growth grid). -/
def gridGrowthSystem (d : ℕ) : RewriteSystem (Fin d → ℕ) where
  Step x y := ∃ i : Fin d, y = Function.update x i (x i + 1)

/-- **Separating Theorem A2 (`wolfram_causal_invariance_admits_all_dimensions`):**
For every natural number `d`, the `d`-dimensional coordinate-increment rewrite system
`gridGrowthSystem d` on `Fin d → ℕ` satisfies global causal invariance (`IsCausallyInvariant`). -/
theorem wolfram_causal_invariance_admits_all_dimensions (d : ℕ) :
    (gridGrowthSystem d).IsCausallyInvariant := by
  -- Use `diamond_strip_one_step` style via the weak diamond property (allowing `b = c`):
  have hweak : ∀ {a b c : Fin d → ℕ},
      (gridGrowthSystem d).Step a b → (gridGrowthSystem d).Step a c →
      ∃ d' : Fin d → ℕ, (gridGrowthSystem d).MultiStep b d' ∧
        (c = d' ∨ (gridGrowthSystem d).Step c d') := by
    rintro a b c ⟨i, rfl⟩ ⟨j, rfl⟩
    by_cases hij : i = j
    · subst hij
      exact ⟨Function.update a i (a i + 1), Relation.ReflTransGen.refl, Or.inl rfl⟩
    · refine ⟨Function.update (Function.update a i (a i + 1)) j (a j + 1), ?_, Or.inr ?_⟩
      · refine Relation.ReflTransGen.single ⟨j, ?_⟩
        rw [Function.update_of_ne (Ne.symm hij)]
      · refine ⟨i, ?_⟩
        rw [Function.update_of_ne hij, Function.update_comm (Ne.symm hij)]
  have hstrip' : ∀ {a b c : Fin d → ℕ},
      (gridGrowthSystem d).Step a b → (gridGrowthSystem d).MultiStep a c →
      ∃ d' : Fin d → ℕ, (gridGrowthSystem d).MultiStep b d' ∧
        (c = d' ∨ (gridGrowthSystem d).Step c d') := by
    intro a b c hab hac
    induction hac generalizing b with
    | refl => exact ⟨b, Relation.ReflTransGen.refl, Or.inr hab⟩
    | @tail x y hax hxy ih =>
      obtain ⟨w, hbw, hxw⟩ := ih hab
      rcases hxw with rfl | hstep
      · exact ⟨y, Relation.ReflTransGen.tail hbw hxy, Or.inl rfl⟩
      · obtain ⟨d', hwd', hyd'⟩ := hweak hstep hxy
        exact ⟨d', Relation.ReflTransGen.trans hbw hwd', hyd'⟩
  intro a b c hab hac
  induction hab generalizing c with
  | refl => exact ⟨c, hac, Relation.ReflTransGen.refl⟩
  | @tail x y hax hxy ih =>
    obtain ⟨w, hxw, hcw⟩ := ih hac
    obtain ⟨d', hyd', hwd'⟩ := hstrip' hxy hxw
    refine ⟨d', hyd', ?_⟩
    rcases hwd' with rfl | hstep
    · exact hcw
    · exact Relation.ReflTransGen.tail hcw hstep

/-! ## Part B: Tegmark's Mathematical Universe Hypothesis (Tegmark 2008) -/

/-- An abstract relational mathematical structure (Tegmark 2008, §II): a carrier set
equipped with a binary relation (the "bird's-eye view" free of human notation). -/
structure MathStructure where
  /-- Underlying abstract set of entities. -/
  Carrier : Type
  /-- Fundamental structural relation on `Carrier`. -/
  Rel : Carrier → Carrier → Prop

/-- Structural isomorphism between two `MathStructure`s (Tegmark 2008: isomorphic
structures represent the exact same physical reality). -/
structure StructIso (S₁ S₂ : MathStructure) where
  /-- Bijection between carriers. -/
  equiv : S₁.Carrier ≃ S₂.Carrier
  /-- Preservation and reflection of the structural relation. -/
  map_rel : ∀ x y : S₁.Carrier, S₁.Rel x y ↔ S₂.Rel (equiv x) (equiv y)

/-- **Tegmark Structural Invariance (basic relational properties):**
A `StructIso S₁ S₂` preserves and reflects reflexivity, symmetry, and transitivity of `Rel`. -/
theorem muh_iso_preserves_basic_properties {S₁ S₂ : MathStructure} (e : StructIso S₁ S₂) :
    ((∀ x : S₁.Carrier, S₁.Rel x x) ↔ (∀ y : S₂.Carrier, S₂.Rel y y)) ∧
    ((∀ x y : S₁.Carrier, S₁.Rel x y → S₁.Rel y x) ↔
      (∀ u v : S₂.Carrier, S₂.Rel u v → S₂.Rel v u)) ∧
    ((∀ x y z : S₁.Carrier, S₁.Rel x y → S₁.Rel y z → S₁.Rel x z) ↔
      (∀ u v w : S₂.Carrier, S₂.Rel u v → S₂.Rel v w → S₂.Rel u w)) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro h y
    have := h (e.equiv.symm y)
    rwa [e.map_rel, e.equiv.apply_symm_apply] at this
  · intro h x
    exact (e.map_rel x x).mpr (h (e.equiv x))
  · intro h u v huv
    have h1 := (e.map_rel (e.equiv.symm u) (e.equiv.symm v)).mpr (by simpa using huv)
    have h2 := h _ _ h1
    simpa using (e.map_rel (e.equiv.symm v) (e.equiv.symm u)).mp h2
  · intro h x y hxy
    exact (e.map_rel y x).mpr (h _ _ ((e.map_rel x y).mp hxy))
  · intro h u v w huv hvw
    have h1 := (e.map_rel (e.equiv.symm u) (e.equiv.symm v)).mpr (by simpa using huv)
    have h2 := (e.map_rel (e.equiv.symm v) (e.equiv.symm w)).mpr (by simpa using hvw)
    simpa using (e.map_rel (e.equiv.symm u) (e.equiv.symm w)).mp (h _ _ _ h1 h2)
  · intro h x y z hxy hyz
    exact (e.map_rel x z).mpr (h _ _ _ ((e.map_rel x y).mp hxy) ((e.map_rel y z).mp hyz))

/-- Compatibility alias: `StructIso` preserves reflexivity. -/
theorem muh_iso_preserves_reflexivity {S₁ S₂ : MathStructure} (e : StructIso S₁ S₂) :
    (∀ x : S₁.Carrier, S₁.Rel x x) ↔ (∀ y : S₂.Carrier, S₂.Rel y y) :=
  (muh_iso_preserves_basic_properties e).1

/-- **Definition (`reversibleWholeToMathStructure`):**
Embeds any Nine-Fourths `ReversibleWhole Ω` as the relational `MathStructure`
`(Ω, fun x y => W.T x = y)`. -/
def reversibleWholeToMathStructure {Ω : Type} (W : ReversibleWhole Ω) : MathStructure where
  Carrier := Ω
  Rel x y := W.T x = y

/-- **Bridge (`bridge_reversibleWhole_is_mathStructure`):**
Under `reversibleWholeToMathStructure W`, the induced relation is single-valued (functional)
and bijective (co-functional): every `x` has a unique image `W.T x` and every `y` has a
unique preimage `W.T.symm y`. -/
theorem bridge_reversibleWhole_is_mathStructure {Ω : Type} (W : ReversibleWhole Ω) :
    (∀ x : Ω, ∃! y : Ω, (reversibleWholeToMathStructure W).Rel x y) ∧
    (∀ y : Ω, ∃! x : Ω, (reversibleWholeToMathStructure W).Rel x y) := by
  constructor
  · intro x
    refine ⟨W.T x, rfl, fun y hy => hy.symm⟩
  · intro y
    refine ⟨W.T.symm y, W.T.apply_symm_apply y, fun x hx => ?_⟩
    exact ((W.T.symm_apply_eq).mpr hx.symm).symm

/-- **Separating Theorem B1 (`muh_non_selectivity`):**
Because Tegmark's Level IV ensemble grants equal physical existence to every consistent
`MathStructure`, it simultaneously contains structures realising incompatible laws
(for instance, both a globally reflexive structure and a globally irreflexive structure,
and finite structures of every dimension `d : ℕ`). Consequently MUH makes zero
unconditional physical selections without an external observer-measure hypothesis. -/
theorem muh_non_selectivity :
    (∃ S₁ : MathStructure, ∀ x : S₁.Carrier, S₁.Rel x x) ∧
    (∃ S₂ : MathStructure, Nonempty S₂.Carrier ∧ ∀ x : S₂.Carrier, ¬ S₂.Rel x x) ∧
    (∀ d : ℕ, ∃ S : MathStructure, S.Carrier = (Fin d → ℝ)) := by
  refine ⟨⟨⟨Unit, fun _ _ => True⟩, fun _ => trivial⟩,
          ⟨⟨Unit, fun _ _ => False⟩, ⟨()⟩, fun _ h => h⟩,
          fun d => ⟨⟨Fin d → ℝ, fun x y => x = y⟩, rfl⟩⟩

/-- Instantiated ontology profile for Wolfram's Hypergraph Model. -/
def wolframProfile : OntologyProfile where
  name := "Wolfram's Hypergraph / Multiway Model"
  citation := "Wolfram (2020), Complex Systems 29(2):107–536"
  arena := .multiwayHypergraph
  upstreamOfSpacetime := true
  dynamics := .hypergraphRewriting
  spacetimeOrigin := .emergentCausalGraph
  derivesTimeArrowFromRecords := false
  recordMechanism := .observerCoarseGraining
  derivesLandauerRecordCost := false
  pins := [.causalInvarianceRelativity]

/-- Instantiated ontology profile for Tegmark's Mathematical Universe Hypothesis. -/
def tegmarkProfile : OntologyProfile where
  name := "Tegmark's Mathematical Universe (MUH)"
  citation := "Tegmark (2008), Foundations of Physics 38:101–150"
  arena := .universalMathEnsemble
  upstreamOfSpacetime := true
  dynamics := .timelessMathematical
  spacetimeOrigin := .timelessEnsemble
  derivesTimeArrowFromRecords := false
  recordMechanism := .selfAwareSubstructure
  derivesLandauerRecordCost := false
  pins := []

end

end Unification.Rivals.WolframAndTegmark
