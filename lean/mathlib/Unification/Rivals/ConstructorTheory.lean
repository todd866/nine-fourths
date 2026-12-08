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
- **Derived strengths (dynamics-independent consequences of `SuperinformationMedium`):**
  - `superinfo_forbids_universal_cloner`: any `SuperinformationMedium` forbids a universal
    cloner on `Set.univ` purely from `ConstructorSystem.sub_possible` and `no_joint_clone`.
  - `superinfo_variables_incomparable`: the two cloneable variables `X, Y` of a
    `SuperinformationMedium` satisfy `¬ (X ⊆ Y) ∧ ¬ (Y ⊆ X)`.
- **Bridge to Nine-Fourths (`zeroHeatConstructorSystem`, `bridge_zero_heat_erasure_impossible`):**
  - `zeroHeatConstructorSystem bath` constructs a genuine `ConstructorSystem (ProbDist Bool)`
    whose possible tasks are those realizable by nonpositive-heat `ThermodynamicProcess`es
    obeying Clausius's second law.
  - `bridge_zero_heat_erasure_impossible` proves that the uniform-bit erasure task
    `{(ProbDist.uniformBit, ProbDist.pointMass b₀)}` is `Impossible` inside
    `zeroHeatConstructorSystem bath`, via `Landauer.landauer_bit_erasure`.
- **Separating theorem:**
  - `constructor_laws_admit_arbitrary_dim_and_trivial_models`: both the maximal ("all tasks
    possible") and minimal ("only sub-tasks of identity possible") `ConstructorSystem`s exist
    on `Fin d → ℝ` for every `d : ℕ`.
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

/-! ## Section 2: Bridge to Nine-Fourths -/

/-- A `ConstructorSystem` on `ProbDist Bool` generated by Clausius's second law at zero heat:
a task `T` is `Possible` iff every pair `(p, q) ∈ T` is connected by a
`Landauer.ThermodynamicProcess` into `bath` with `heat ≤ 0`. Closure under `idTask`,
`seqTask`, and sub-tasks is proved directly from `ThermodynamicProcess.second_law`. -/
def zeroHeatConstructorSystem (bath : ThermalBath) : ConstructorSystem (ProbDist Bool) where
  Possible T := ∀ pair ∈ T, ∃ P : ThermodynamicProcess (Ω := Bool) bath,
    P.initial = pair.1 ∧ P.final = pair.2 ∧ P.heat ≤ 0
  id_possible := fun pair hpair => by
    have heq : pair.1 = pair.2 := hpair
    refine ⟨{
      initial := pair.1
      final := pair.2
      heat := 0
      second_law := by
        rw [heq]
        simp [Landauer.gibbsEntropy, Landauer.ThermalBath.entropyChange]
    }, rfl, rfl, le_refl 0⟩
  seq_possible := fun h₁ h₂ pair hpair => by
    rcases hpair with ⟨mid, hp1, hp2⟩
    rcases h₁ (pair.1, mid) hp1 with ⟨P₁, h1i, h1f, h1q⟩
    rcases h₂ (mid, pair.2) hp2 with ⟨P₂, h2i, h2f, h2q⟩
    refine ⟨{
      initial := pair.1
      final := pair.2
      heat := P₁.heat + P₂.heat
      second_law := second_law_of_heat_ge_entropy_drop pair.1 pair.2 (by
        have s1 := heat_ge_of_second_law P₁
        have s2 := heat_ge_of_second_law P₂
        rw [h1i, h1f] at s1
        rw [h2i, h2f] at s2
        linarith)
    }, rfl, rfl, by linarith⟩
  sub_possible := fun hsub h pair hp => h pair (hsub hp)

/-- Single-pair bit-erasure task `(uniformBit, pointMass b₀)` on `ProbDist Bool`. -/
def bitErasureTask (b₀ : Bool) : Task (ProbDist Bool) :=
  {(ProbDist.uniformBit, ProbDist.pointMass b₀)}

/-- **Bridge (`bridge_zero_heat_erasure_impossible`):**
Inside `zeroHeatConstructorSystem bath` (the `ConstructorSystem` induced by nonpositive-heat
processes obeying Clausius's second law), `bitErasureTask b₀` is strictly `Impossible`,
proved directly from `Landauer.landauer_bit_erasure`. -/
theorem bridge_zero_heat_erasure_impossible (bath : ThermalBath) (b₀ : Bool) :
    (zeroHeatConstructorSystem bath).Impossible (bitErasureTask b₀) := by
  intro hposs
  rcases hposs (ProbDist.uniformBit, ProbDist.pointMass b₀) rfl with ⟨P, hinit, hfinal, hle⟩
  have hland : bath.kT * Real.log 2 ≤ P.heat := landauer_bit_erasure P b₀ hinit hfinal
  have hpos : 0 < bath.kT * Real.log 2 := mul_pos bath.kT_pos (Real.log_pos one_lt_two)
  linarith

/-! ## Section 3: Separating Theorem -/

/-- **Separating Theorem (Counterfactual composition laws allow trivial models in every dimension `d`):**
For every dimension `d : ℕ`, BOTH the maximal ("every task possible") and minimal ("only
sub-tasks of identity possible") systems on `Fin d → ℝ` satisfy all `ConstructorSystem`
laws. -/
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
