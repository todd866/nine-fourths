import Mathlib.Data.Set.Basic
import Mathlib.Tactic
import Unification.Rivals.Interface

/-!
# Rival 6: Constructor Theory

Formalises the core ontological commitments of Constructor Theory in its strongest
published form:

- **David Deutsch (2013)**, *"Constructor theory"*, *Synthese* 190, 4331–4359.
- **David Deutsch and Chiara Marletto (2015)**, *"Constructor theory of information"*,
  *Proceedings of the Royal Society A* 471, 20140540.

## Core commitments (entered as structure fields, never global postulates)
1. **Counterfactual dichotomy (`ConstructorSystem S`):** Physical laws are expressed not
   primarily as initial conditions plus equations of motion, but as a strict partition of
   physical transformation specifications (`Task S := Set (S × S)`) into `Possible` and
   `Impossible := ¬ Possible`, closed under identity, sequential composition, and
   sub-task restriction.
2. **Information and superinformation media (`CopyTask`, `SuperinformationMedium`):**
   Following Deutsch & Marletto (2015), an information medium admits copying of a variable
   onto a blank target; a *superinformation medium* has two individually cloneable
   variables `X, Y` whose union `X ∪ Y` is impossible to clone jointly (characterising
   quantum information without assuming Hilbert spaces or equations of motion).

## Summary of proved results
- **Derived strengths (dynamics-independent!):**
  - `superinfo_forbids_universal_cloner`: any `SuperinformationMedium` forbids a universal
    cloner on `Set.univ` purely from counterfactual sub-task monotonicity (no Hilbert space
    or unitary dynamics assumed).
  - `superinfo_variables_incomparable`: the two cloneable variables `X, Y` of a
    superinformation medium must satisfy `¬ (X ⊆ Y) ∧ ¬ (Y ⊆ X)` (incompatible observables).
  - `possible_seq_compose`: sequential composition preserves possibility of information tasks.
- **Bridge to Nine-Fourths:**
  - `bridge_zero_heat_erasure_impossible`: under Clausius's second law, the task of erasing
    a uniform bit into a thermal bath at `kT > 0` with nonpositive heat (`Q ≤ 0`) is
    strictly impossible, matching `Landauer.landauer_bit_erasure`.
- **Separating theorems:**
  - `constructor_laws_admit_arbitrary_dim_and_trivial_models`: the counterfactual
    composition laws hold on `Fin d → ℝ` for every `d : ℕ` (both for the all-possible model
    and the identity-only model), so constructor theory alone does not pin `d = 3`, a
    specific dynamics, or the branching exponent `9/4`.
  - `constructor_substrate_split_vs_cut_relativity`: defining `CopyTask` on `S × S`
    presupposes a fixed decomposition into distinct source and target substrates, whereas
    Nine-Fourths proves factorisations are cut-relative
    (`EntanglementSharedStructure.entanglement_is_cut_relative`) and cuts never fix the
    whole (`Whole.cuts_do_not_fix_whole`).
-/

namespace Unification.Rivals.ConstructorTheory

open Set
open Unification
open Unification.Landauer
open Unification.EntanglementSharedStructure

noncomputable section

/-- A constructor-theoretic transformation task on substrate `S`: a set of input-output
state pairs `(x, y)` (Deutsch 2013). -/
abbrev Task (S : Type*) := Set (S × S)

/-- Identity task leaving every substrate state unchanged. -/
def idTask (S : Type*) : Task S :=
  {p | p.1 = p.2}

/-- Sequential composition of two tasks: `(x, z)` belongs to `seqTask T₁ T₂` iff there
exists an intermediate state `y` with `(x, y) ∈ T₁` and `(y, z) ∈ T₂`. -/
def seqTask {S : Type*} (T₁ T₂ : Task S) : Task S :=
  {p | ∃ y : S, (p.1, y) ∈ T₁ ∧ (y, p.2) ∈ T₂}

/-- Counterfactual task-possibility structure (Deutsch 2013): partitions tasks on substrate
`S` into `Possible` and `Impossible`, closed under identity, sequential composition, and
sub-task restriction. -/
structure ConstructorSystem (S : Type*) where
  /-- Primitive counterfactual predicate: task `T` can be performed to arbitrary accuracy
  by a constructor that retains its capacity to act again. -/
  Possible : Task S → Prop
  /-- The identity (no-op) task is possible. -/
  id_possible : Possible (idTask S)
  /-- Sequential composition of possible tasks is possible. -/
  seq_possible : ∀ {T₁ T₂ : Task S}, Possible T₁ → Possible T₂ → Possible (seqTask T₁ T₂)
  /-- If a task is possible, any restricted sub-task is also possible. -/
  sub_possible : ∀ {T₁ T₂ : Task S}, T₁ ⊆ T₂ → Possible T₂ → Possible T₁

/-- Counterfactual impossibility predicate (`¬ Possible T`). -/
def ConstructorSystem.Impossible {S : Type*} (cs : ConstructorSystem S) (T : Task S) : Prop :=
  ¬ cs.Possible T

/-- The copying (cloning) task on paired substrates `S × S` for attribute set `X : Set S`
onto a fixed blank target state `b₀ : S`: maps `(x, b₀) ↦ (x, x)` for every `x ∈ X`
(Deutsch & Marletto 2015). -/
def CopyTask (S : Type*) (X : Set S) (b₀ : S) : Task (S × S) :=
  {p | ∃ x ∈ X, p.1 = (x, b₀) ∧ p.2 = (x, x)}

/-- A **Superinformation Medium** (Deutsch & Marletto 2015): a paired substrate `S × S`
with blank state `b₀` and two attribute sets `X, Y` that are each individually cloneable
while their union `X ∪ Y` is impossible to clone jointly. -/
structure SuperinformationMedium (S : Type*) (cs : ConstructorSystem (S × S)) where
  /-- Blank target state used for copying. -/
  b₀ : S
  /-- First individually cloneable observable variable. -/
  X : Set S
  /-- Second individually cloneable observable variable. -/
  Y : Set S
  /-- `X` is an information variable (cloneable onto `b₀`). -/
  clone_X : cs.Possible (CopyTask S X b₀)
  /-- `Y` is an information variable (cloneable onto `b₀`). -/
  clone_Y : cs.Possible (CopyTask S Y b₀)
  /-- Superinformation condition: the union `X ∪ Y` cannot be cloned by a single constructor. -/
  no_joint_clone : cs.Impossible (CopyTask S (X ∪ Y) b₀)

/-! ## Section 1: What Constructor Theory Derives (Steelman) -/

/-- Monotonicity of `CopyTask` in the attribute set: `A ⊆ B → CopyTask S A b₀ ⊆ CopyTask S B b₀`. -/
theorem copyTask_mono {S : Type*} {A B : Set S} {b₀ : S} (h : A ⊆ B) :
    CopyTask S A b₀ ⊆ CopyTask S B b₀ := by
  intro p hp
  rcases hp with ⟨x, hx, h1, h2⟩
  exact ⟨x, h hx, h1, h2⟩

/-- **Dynamics-independent No-Cloning Theorem (`superinfo_forbids_universal_cloner`):**
In any `SuperinformationMedium`, universal cloning on `Set.univ` is strictly impossible,
proved purely from counterfactual sub-task monotonicity without assuming Hilbert spaces
or unitary equations of motion (Deutsch & Marletto 2015). -/
theorem superinfo_forbids_universal_cloner {S : Type*} {cs : ConstructorSystem (S × S)}
    (M : SuperinformationMedium S cs) :
    cs.Impossible (CopyTask S Set.univ M.b₀) := by
  intro huniv
  apply M.no_joint_clone
  exact cs.sub_possible (copyTask_mono (Set.subset_univ (M.X ∪ M.Y))) huniv

/-- **Incompatibility of superinformation variables (`superinfo_variables_incomparable`):**
In any `SuperinformationMedium`, neither `X ⊆ Y` nor `Y ⊆ X` can hold: the two cloneable
observables must be genuinely distinct and incomparable. -/
theorem superinfo_variables_incomparable {S : Type*} {cs : ConstructorSystem (S × S)}
    (M : SuperinformationMedium S cs) :
    ¬ (M.X ⊆ M.Y) ∧ ¬ (M.Y ⊆ M.X) := by
  constructor
  · intro hXY
    apply M.no_joint_clone
    have heq : M.X ∪ M.Y = M.Y := Set.union_eq_right.mpr hXY
    rw [heq]
    exact M.clone_Y
  · intro hYX
    apply M.no_joint_clone
    have heq : M.X ∪ M.Y = M.X := Set.union_eq_left.mpr hYX
    rw [heq]
    exact M.clone_X

/-- **Task interoperability:** sequential composition of any two possible tasks is possible. -/
theorem possible_seq_compose {S : Type*} (cs : ConstructorSystem S) {T₁ T₂ : Task S}
    (h₁ : cs.Possible T₁) (h₂ : cs.Possible T₂) :
    cs.Possible (seqTask T₁ T₂) :=
  cs.seq_possible h₁ h₂

/-! ## Section 2: Bridge to Nine-Fourths -/

/-- **Bridge (`bridge_zero_heat_erasure_impossible`):**
Under Clausius's second law (`Landauer.ThermodynamicProcess`), erasing a uniform bit to a
fixed point mass `b₀` with nonpositive heat (`Q ≤ 0`) is strictly impossible. Thus
Nine-Fourths' Landauer floor (`k_B T ln 2 ≤ Q`) instantiates a constructor-theoretic
impossibility principle once thermal bath thermodynamics is supplied. -/
theorem bridge_zero_heat_erasure_impossible (bath : ThermalBath) (b₀ : Bool) :
    ¬ ∃ P : ThermodynamicProcess (Ω := Bool) bath,
        P.initial = ProbDist.uniformBit ∧ P.final = ProbDist.pointMass b₀ ∧ P.heat ≤ 0 := by
  rintro ⟨P, hinit, hfinal, hle⟩
  have hland : bath.kT * Real.log 2 ≤ P.heat := landauer_bit_erasure P b₀ hinit hfinal
  have hpos : 0 < bath.kT * Real.log 2 := mul_pos bath.kT_pos (Real.log_pos one_lt_two)
  linarith

/-! ## Section 3: Separating Theorems -/

/-- **Separating Theorem 1 (Counterfactual composition laws do not pin dynamics, `d = 3`, or `9/4`):**
For every dimension `d : ℕ`, BOTH the maximal ("every task possible") and minimal ("only
sub-tasks of identity possible") systems on `Fin d → ℝ` satisfy all `ConstructorSystem`
laws. Hence counterfactual meta-laws alone do not derive a specific dynamical law, spatial
dimension `d = 3`, or branching exponent `9/4`. -/
theorem constructor_laws_admit_arbitrary_dim_and_trivial_models (d : ℕ) :
    ∃ (csMax csMin : ConstructorSystem (Fin d → ℝ)),
      (∀ T, csMax.Possible T) ∧
      (∀ T, csMin.Possible T ↔ T ⊆ idTask (Fin d → ℝ)) := by
  refine ⟨
    { Possible := fun _ => True
      id_possible := trivial
      seq_possible := fun _ _ => trivial
      sub_possible := fun _ _ => trivial },
    { Possible := fun T => T ⊆ idTask (Fin d → ℝ)
      id_possible := Subset.rfl
      seq_possible := fun h₁ h₂ p hp => by
        rcases hp with ⟨y, h1, h2⟩
        have e1 : p.1 = y := h₁ h1
        have e2 : y = p.2 := h₂ h2
        exact e1.trans e2
      sub_possible := fun hsub h => hsub.trans h },
    fun _ => trivial,
    fun _ => Iff.rfl⟩

/-- **Separating Theorem 2 (Pre-given substrate split vs. cut-relativity and non-separable wholes):**
Constructor theory's `CopyTask` operates on a pre-given product decomposition `S × S` of
distinct substrates. In Nine-Fourths, any pure state on `ℂ^(a*b)` (`a, b ≥ 2`) is
cut-relative across unitary factorisations (`entanglement_is_cut_relative`), and for
`n ≥ 2` no factorised `n²`-cut reproduces matrix multiplication (`Whole.cuts_do_not_fix_whole`). -/
theorem constructor_substrate_split_vs_cut_relativity {a b n : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hn : 2 ≤ n)
    (ψ : Fin (a * b) → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) :
    (∃ (V_prod : Matrix (Fin (a * b)) (Fin (a * b)) ℂ) (_ : IsUnitary V_prod),
      IsProductState (bipartiteCoeff a b V_prod ψ)) ∧
    (∃ (V_max : Matrix (Fin (a * b)) (Fin (a * b)) ℂ) (_ : IsUnitary V_max),
      ¬ IsProductState (bipartiteCoeff a b V_max ψ)) ∧
    (¬ ∃ (P : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] (Fin (n * n) → ℝ))
        (Q : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] (Fin (n * n) → ℝ))
        (R : (Fin (n * n) → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ),
        ∀ A B, A * B = R (Whole.diagLaw (Fin (n * n)) ℝ (P A) (Q B))) := by
  have hrel := entanglement_is_cut_relative ha hb ψ hψ
  rcases hrel with ⟨⟨Vp, hVp, hprod, _, _⟩, ⟨Vm, hVm, _, hnotprod, _⟩⟩
  exact ⟨⟨Vp, hVp, hprod⟩, ⟨Vm, hVm, hnotprod⟩, Whole.cuts_do_not_fix_whole hn⟩

/-- Instantiated ontology profile for Constructor Theory. -/
def profile : OntologyProfile where
  name := "Constructor Theory"
  citation := "Deutsch (2013); Deutsch & Marletto (2015)"
  arena := .counterfactualSubstrates
  upstreamOfSpacetime := false
  dynamics := .counterfactualTasks
  spacetimeOrigin := .presupposedBackgroundSubstrates
  derivesTimeArrowFromRecords := false
  recordMechanism := .counterfactualCopyableMedia
  derivesLandauerRecordCost := false
  pins := [.noCloningSuperinfo]

end

end Unification.Rivals.ConstructorTheory
