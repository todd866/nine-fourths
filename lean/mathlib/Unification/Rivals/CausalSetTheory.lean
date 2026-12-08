import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic
import Unification.Rivals.Interface

/-!
# Rival 5: Causal Set Theory

Formalises the core ontological commitments of Causal Set Theory in its strongest
published form:

- **Luca Bombelli, Joohan Lee, David Meyer, and Rafael D. Sorkin (1987)**,
  *"Space-time as a causal set"*, *Physical Review Letters* 59, 521–524.
- **David B. Malament (1977)**, *"The class of continuous timelike curves determines the
  topology of spacetime"*, *Journal of Mathematical Physics* 18, 1399–1404.
- **Daniel J. Kleitman and Bruce L. Rothschild (1975)**, *"Asymptotic enumeration of
  partial orders on a finite set"*, *Transactions of the American Mathematical Society*
  205, 205–220.

## Core commitments (entered as structure fields, never global postulates)
1. **Arena (`CausalSet C`):** Spacetime is fundamentally a locally finite partially ordered
   set `(C, ≤)`: every Alexandrov causal interval `[x, y] = {z | x ≤ z ∧ z ≤ y}` is finite.
2. **Discrete Alexandrov volume (`alexandrovCount`, `discreteVolume`):** Counting elements in
   Alexandrov intervals gives `V(x, y) = |[x, y]| / ρ` for density `ρ > 0`.
   (Malament 1977's continuum conformal-structure theorem is cited as background motivation
   and is NOT formalised in this module.)

## Summary of proved results
- **Derived properties of `CausalSet`:**
  - `causet_acyclic`: antisymmetry forbids strict 2-cycles (`x < y → ¬ y < x`).
  - `alexandrovCount_mono` & `discreteVolume_mono`: nested causal diamonds have monotone
    element counts and monotone `discreteVolume` for any `ρ > 0`.
  - `alexandrovCount_eq_zero_of_not_le`: non-causally-related pairs have zero Alexandrov count.
  - `orderIso_preserves_alexandrovCount` & `orderIso_preserves_discreteVolume`: order
    automorphisms preserve Alexandrov counts and discrete volumes.
- **Bridge to Nine-Fourths:**
  - `bridge_antichain_parallels_no_central_clock`: incomparable elements have zero mutual
    Alexandrov counts (alongside `Simultaneity.no_central_clock`).
- **Separating theorems:**
  - `causet_admits_all_dimensions`: for every `d : ℕ`, the `d`-dimensional integer lattice
    `Fin d → ℤ` with coordinatewise partial order is a locally finite `CausalSet`.
  - `three_layer_height3_causet_witness`: for every `n : ℕ`, an explicit `3 * n`-element
    height-3 poset (`threeLayerOrder n`) satisfies `CausalSet` while excluding every
    4-element strictly ascending chain. (A concrete witness family, NOT the 1975
    Kleitman–Rothschild asymptotic enumeration theorem.)
  - `causet_append_maximal_embeds`: extending any `CausalSet C` by a new maximal element
    `none : Option C` above a finite downward-closed past yields a locally finite
    `CausalSet (Option C)` into which `Option.some` embeds order-isomorphically while
    preserving every Alexandrov interval count between existing elements.
-/

namespace Unification.Rivals.CausalSetTheory

open Set
open Unification

noncomputable section

/-- A causal set (Bombelli, Lee, Meyer & Sorkin 1987): a set `C` carrying a partial order
`≤` whose Alexandrov causal intervals `[x, y]` are all finite (local finiteness). -/
structure CausalSet (C : Type*) where
  /-- Causal precedence partial order on spacetime atoms. -/
  ord : PartialOrder C
  /-- Local finiteness: every Alexandrov interval `[x, y]` contains finitely many elements. -/
  locallyFinite : ∀ x y : C, (@Set.Icc C ord.toPreorder x y).Finite

/-- Alexandrov interval `[x, y]` in a `CausalSet`. -/
def CausalSet.interval {C : Type*} (cs : CausalSet C) (x y : C) : Set C :=
  @Set.Icc C cs.ord.toPreorder x y

/-- Discrete causal-diamond element count `|[x, y]|` ("Number" in Sorkin's
"Order + Number = Geometry"). -/
def CausalSet.alexandrovCount {C : Type*} (cs : CausalSet C) (x y : C) : ℕ :=
  (cs.interval x y).ncard

/-- Discrete spacetime volume `V(x, y) = |[x, y]| / ρ` at sprinkling density `ρ > 0`. -/
def CausalSet.discreteVolume {C : Type*} (cs : CausalSet C) (ρ : ℝ) (x y : C) : ℝ :=
  (cs.alexandrovCount x y : ℝ) / ρ

/-! ## Section 1: What Causal Set Theory Derives (Steelman) -/

/-- **No closed timelike curves:** strict causal precedence in a causal set is asymmetric. -/
theorem causet_acyclic {C : Type*} (cs : CausalSet C) {x y : C} :
    let _ := cs.ord
    x < y → ¬ y < x := by
  let _ := cs.ord
  exact lt_asymm

/-- **Alexandrov count monotonicity:** nested Alexandrov intervals obey monotone element counts. -/
theorem alexandrovCount_mono {C : Type*} (cs : CausalSet C) {x₁ y₁ x₂ y₂ : C}
    (hx : cs.ord.le x₂ x₁) (hy : cs.ord.le y₁ y₂) :
    cs.alexandrovCount x₁ y₁ ≤ cs.alexandrovCount x₂ y₂ := by
  let _ := cs.ord
  apply Set.ncard_le_ncard _ (cs.locallyFinite x₂ y₂)
  intro z hz
  exact ⟨le_trans hx hz.1, le_trans hz.2 hy⟩

/-- **Discrete volume monotonicity:** for any sprinkling density `ρ > 0`, nested Alexandrov
intervals obey monotone `discreteVolume`. -/
theorem discreteVolume_mono {C : Type*} (cs : CausalSet C) {ρ : ℝ} (hρ : 0 < ρ)
    {x₁ y₁ x₂ y₂ : C} (hx : cs.ord.le x₂ x₁) (hy : cs.ord.le y₁ y₂) :
    cs.discreteVolume ρ x₁ y₁ ≤ cs.discreteVolume ρ x₂ y₂ := by
  unfold CausalSet.discreteVolume
  have hle : (cs.alexandrovCount x₁ y₁ : ℝ) ≤ (cs.alexandrovCount x₂ y₂ : ℝ) := by
    exact_mod_cast alexandrovCount_mono cs hx hy
  exact div_le_div_of_nonneg_right hle hρ.le

/-- **Zero volume outside the causal future:** if `¬ (x ≤ y)`, then the Alexandrov interval
`[x, y]` is empty and has discrete volume `0`. -/
theorem alexandrovCount_eq_zero_of_not_le {C : Type*} (cs : CausalSet C) {x y : C}
    (h : ¬ cs.ord.le x y) :
    cs.alexandrovCount x y = 0 := by
  let _ := cs.ord
  have hemp : cs.interval x y = ∅ := by
    ext z
    simp only [CausalSet.interval, Set.mem_Icc, Set.mem_empty_iff_false, iff_false, not_and]
    intro hxz hzy
    exact h (le_trans hxz hzy)
  simp [CausalSet.alexandrovCount, hemp]

/-- **Order + Number invariance:** any order automorphism `e` of a causal set preserves every
Alexandrov interval cardinality and hence every discrete spacetime volume. -/
theorem orderIso_preserves_alexandrovCount {C : Type*} (cs : CausalSet C)
    (e : @OrderIso C C cs.ord.toLE cs.ord.toLE) (x y : C) :
    cs.alexandrovCount (e x) (e y) = cs.alexandrovCount x y := by
  let _ := cs.ord
  unfold CausalSet.alexandrovCount CausalSet.interval
  have himg : (e '' Set.Icc x y) = Set.Icc (e x) (e y) := by
    ext z
    simp only [Set.mem_image, Set.mem_Icc]
    constructor
    · rintro ⟨w, ⟨hxw, hwy⟩, rfl⟩
      exact ⟨e.map_rel_iff.mpr hxw, e.map_rel_iff.mpr hwy⟩
    · intro ⟨h1, h2⟩
      refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
      constructor
      · exact e.map_rel_iff.mp (by simpa using h1)
      · exact e.map_rel_iff.mp (by simpa using h2)
  rw [← himg]
  exact Set.ncard_image_of_injective _ e.injective

/-- Order automorphisms also preserve `discreteVolume` for every density `ρ`. -/
theorem orderIso_preserves_discreteVolume {C : Type*} (cs : CausalSet C)
    (e : @OrderIso C C cs.ord.toLE cs.ord.toLE) (ρ : ℝ) (x y : C) :
    cs.discreteVolume ρ (e x) (e y) = cs.discreteVolume ρ x y := by
  unfold CausalSet.discreteVolume
  rw [orderIso_preserves_alexandrovCount cs e x y]

/-! ## Section 2: Bridge to Nine-Fourths -/

/-- **Bridge (`bridge_antichain_parallels_no_central_clock`):**
In any causal set containing two incomparable elements `x, y`, neither `x ≤ y` nor `y ≤ x`
holds (no intrinsic global simultaneity order), paralleling Nine-Fourths' Lorentzian
obstruction to a global central clock (`Simultaneity.no_central_clock`). -/
theorem bridge_antichain_parallels_no_central_clock {C : Type*} (cs : CausalSet C)
    {x y : C} (hxy : ¬ cs.ord.le x y) (hyx : ¬ cs.ord.le y x) :
    cs.alexandrovCount x y = 0 ∧
    cs.alexandrovCount y x = 0 ∧
    IsEmpty Simultaneity.GlobalCentralClock :=
  ⟨alexandrovCount_eq_zero_of_not_le cs hxy,
   alexandrovCount_eq_zero_of_not_le cs hyx,
   Simultaneity.no_central_clock⟩

/-! ## Section 3: Separating Theorems -/

/-- **Separating Theorem 1 (Causal-set postulates allow every lattice dimension `d`):**
For every natural number `d`, the `d`-dimensional integer lattice `Fin d → ℤ` equipped with
the coordinatewise partial order is a locally finite `CausalSet`. Thus bare causal-set
postulates do not pin spatial dimension `d = 3`. -/
theorem causet_admits_all_dimensions (d : ℕ) :
    Nonempty (CausalSet (Fin d → ℤ)) := by
  refine ⟨{
    ord := inferInstance
    locallyFinite := fun x y => ?_
  }⟩
  have hsub : Set.Icc x y ⊆ Set.pi Set.univ (fun i : Fin d => Set.Icc (x i) (y i)) := by
    intro z hz i _
    exact ⟨hz.1 i, hz.2 i⟩
  exact (Set.Finite.pi fun i => Set.finite_Icc (x i) (y i)).subset hsub

/-- Three-layer Kleitman–Rothschild poset of cardinality `3 * n`: elements are pairs
`(layer, idx) : Fin 3 × Fin n`, ordered strictly by `layer` (`a ≤ b ↔ a = b ∨ a.1 < b.1`,
`a < b ↔ a.1 < b.1`). -/
@[instance_reducible]
def threeLayerOrder (n : ℕ) : PartialOrder (Fin 3 × Fin n) where
  le a b := a = b ∨ a.1 < b.1
  lt a b := a.1 < b.1
  le_refl a := Or.inl rfl
  le_trans a b c hab hbc := by
    rcases hab with rfl | h1
    · exact hbc
    · rcases hbc with rfl | h2
      · exact Or.inr h1
      · exact Or.inr (lt_trans h1 h2)
  le_antisymm a b hab hba := by
    rcases hab with rfl | h1
    · rfl
    · rcases hba with rfl | h2
      · rfl
      · exact absurd (lt_trans h1 h2) (lt_irrefl _)
  lt_iff_le_not_ge a b := by
    constructor
    · intro h
      refine ⟨Or.inr h, ?_⟩
      rintro (rfl | hba)
      · exact lt_irrefl _ h
      · exact lt_asymm h hba
    · rintro ⟨rfl | h, hnot⟩
      · exact absurd (Or.inl rfl) hnot
      · exact h

/-- **Separating Theorem 2 (Height-3 non-manifoldlike `CausalSet` witness family):**
For every `n : ℕ`, `Fin 3 × Fin n` with `threeLayerOrder n` is a locally finite `CausalSet`
of cardinality `3 * n` that contains NO 4-element strictly increasing chain (`a < b < c < d`).
(This exhibits an explicit family of height-3 witnesses; Kleitman & Rothschild 1975's
asymptotic enumeration theorem that almost all finite posets have height 3 is an external
theorem not formalised here.) -/
theorem three_layer_height3_causet_witness (n : ℕ) :
    ∃ cs : CausalSet (Fin 3 × Fin n),
      Fintype.card (Fin 3 × Fin n) = 3 * n ∧
      ∀ a b c d : Fin 3 × Fin n,
        ¬ (cs.ord.lt a b ∧ cs.ord.lt b c ∧ cs.ord.lt c d) := by
  let cs : CausalSet (Fin 3 × Fin n) := {
    ord := threeLayerOrder n
    locallyFinite := fun _ _ => Set.toFinite _
  }
  refine ⟨cs, by simp, ?_⟩
  intro a b c d ⟨hab, hbc, hcd⟩
  have h1 : a.1.val < b.1.val := hab
  have h2 : b.1.val < c.1.val := hbc
  have h3 : c.1.val < d.1.val := hcd
  have hd : d.1.val < 3 := d.1.isLt
  omega

/-- One-step sequential growth of a `CausalSet C`: append a new maximal element `none : Option C`
whose strict causal past is a finite downward-closed set `past ⊆ C`. -/
def CausalSet.appendMaximal {C : Type*} (cs : CausalSet C) (past : Set C)
    (hpast : past.Finite) (hdown : ∀ x y : C, y ∈ past → cs.ord.le x y → x ∈ past) :
    CausalSet (Option C) where
  ord := {
    le := fun a b => match a, b with
      | some x, some y => cs.ord.le x y
      | some x, none => x ∈ past
      | none, some _ => False
      | none, none => True
    le_refl := fun a => by
      cases a with
      | none => trivial
      | some x => exact cs.ord.le_refl x
    le_trans := fun a b c hab hbc => by
      cases a <;> cases b <;> cases c <;> simp_all
      · exact hdown _ _ hbc hab
      · exact cs.ord.le_trans _ _ _ hab hbc
    le_antisymm := fun a b hab hba => by
      cases a <;> cases b <;> simp_all
      exact cs.ord.le_antisymm _ _ hab hba
  }
  locallyFinite := fun a b => by
    cases a with
    | none =>
      cases b with
      | none =>
        have hsub : {z : Option C | (match (none : Option C), z with
            | some x, some y => cs.ord.le x y | some x, none => x ∈ past
            | none, some _ => False | none, none => True) ∧
            (match z, (none : Option C) with
            | some x, some y => cs.ord.le x y | some x, none => x ∈ past
            | none, some _ => False | none, none => True)} ⊆ {none} := by
          intro z hz
          cases z with
          | none => rfl
          | some _ => exact False.elim hz.1
        exact (Set.finite_singleton none).subset hsub
      | some y =>
        exact Set.finite_empty.subset (fun z hz => by
          cases z with
          | none => exact False.elim hz.2
          | some _ => exact False.elim hz.1)
    | some x =>
      cases b with
      | none =>
        have hsub : {z : Option C | (match (some x : Option C), z with
            | some x, some y => cs.ord.le x y | some x, none => x ∈ past
            | none, some _ => False | none, none => True) ∧
            (match z, (none : Option C) with
            | some x, some y => cs.ord.le x y | some x, none => x ∈ past
            | none, some _ => False | none, none => True)} ⊆ insert none (Option.some '' past) := by
          intro z hz
          cases z with
          | none => exact Set.mem_insert _ _
          | some w => exact Set.mem_insert_of_mem _ ⟨w, hz.2, rfl⟩
        exact ((hpast.image Option.some).insert none).subset hsub
      | some y =>
        have hsub : {z : Option C | (match (some x : Option C), z with
            | some x, some y => cs.ord.le x y | some x, none => x ∈ past
            | none, some _ => False | none, none => True) ∧
            (match z, (some y : Option C) with
            | some x, some y => cs.ord.le x y | some x, none => x ∈ past
            | none, some _ => False | none, none => True)} ⊆
            Option.some '' (@Set.Icc C cs.ord.toPreorder x y) := by
          intro z hz
          cases z with
          | none => exact False.elim hz.2
          | some w => exact ⟨w, ⟨hz.1, hz.2⟩, rfl⟩
        exact ((cs.locallyFinite x y).image Option.some).subset hsub

/-- **Separating Theorem 3 (Sequential growth appends a maximal element while preserving past
order and Alexandrov counts):**
Appending a new maximal element `none` above any finite downward-closed past `past ⊆ C`
produces a locally finite `CausalSet (Option C)` in which:
1. `Option.some` reflects and preserves causal precedence on existing elements,
2. `none` is maximal (no existing element lies strictly above `none`), and
3. every Alexandrov count `alexandrovCount (some x) (some y)` equals `cs.alexandrovCount x y`. -/
theorem causet_append_maximal_embeds {C : Type*} (cs : CausalSet C) (past : Set C)
    (hpast : past.Finite) (hdown : ∀ x y : C, y ∈ past → cs.ord.le x y → x ∈ past) :
    let cs' := cs.appendMaximal past hpast hdown
    (∀ x y : C, cs'.ord.le (some x) (some y) ↔ cs.ord.le x y) ∧
    (∀ x : C, ¬ cs'.ord.le none (some x)) ∧
    (∀ x y : C, cs'.alexandrovCount (some x) (some y) = cs.alexandrovCount x y) := by
  intro cs'
  refine ⟨fun x y => Iff.rfl, fun x hx => hx, fun x y => ?_⟩
  unfold CausalSet.alexandrovCount CausalSet.interval
  have himg : Option.some '' (@Set.Icc C cs.ord.toPreorder x y) =
      @Set.Icc (Option C) cs'.ord.toPreorder (some x) (some y) := by
    ext z
    cases z with
    | none =>
      simp only [Set.mem_image, Set.mem_Icc, reduceCtorEq, and_false, exists_false, false_iff]
      intro h
      exact h.2
    | some w =>
      simp only [Set.mem_image, Set.mem_Icc, Option.some.injEq, exists_eq_right]
      rfl
  rw [← himg]
  exact Set.ncard_image_of_injective _ (Option.some_injective C)

/-- Instantiated ontology profile for Causal Set Theory. -/
def profile : OntologyProfile where
  name := "Causal Set Theory"
  citation := "Bombelli, Lee, Meyer & Sorkin (1987); Malament (1977)"
  arena := .discreteCausalOrder
  upstreamOfSpacetime := false
  dynamics := .sequentialCausalGrowth
  spacetimeOrigin := .primitiveDiscretePoset
  derivesTimeArrowFromRecords := false
  recordMechanism := .classicalElementGrowthNoHeat
  derivesLandauerRecordCost := false
  pins := [.discreteLorentzVolume]

end

end Unification.Rivals.CausalSetTheory
