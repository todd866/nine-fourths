import Mathlib.Tactic.Linarith

/-!
# Target 2: Proof Irrelevance — The Gear Train in Lean's Own Kernel

Formal companion to the paper (*Bit from It: Proofs, Ideas, and Machine-Checked
Mathematics*), Sections 1, 3.4, and 6.

## What is illustrated and proved here

1. **Definitional proof irrelevance illustrations (`kernel_proof_irrelevance`,
   `kernel_function_constant_on_proofs`, `prop_subsingleton`,
   `different_traces_same_kernel_certificate`, `vacuous_layer_irrelevant`,
   `transported_certificate_irrelevant`, `classical_case_split_certifies_without_deciding`,
   `classical_case_split_eq_direct`).**
   In Lean 4's kernel, any two proofs `p q : P` of a proposition `P : Prop` are
   definitionally equal (`rfl`). These declarations illustrate kernel proof
   irrelevance directly (all equalities are `rfl`; empirical line-count data such as
   Sernau 112k vs. the AI-assisted Alpöge proof 17.4M are external data, not proved in Lean).
2. **Idle-gear invariance (`GearStep`, `GearTrain`, `padIdle`, `stripIdle`,
   `gearCertified_padIdle_iff`, `gearCertified_stripIdle_iff`, `length_padIdle_gt`,
   `length_stripIdle_lt`, `gear_train_kernel_invariance`,
   `exists_gearCertified_of_length_ge`).**
   Defines the gear-train toy model of Section 3.4 and proves that padding a valid
   train with idle gears strictly lengthens it (to any target length `≥ train.length`)
   and stripping idle gears strictly shortens it whenever idle gears are present,
   while leaving `workingSteps` and `GearCertified` unchanged.
-/

namespace Unification.BitFromIt.ProofIrrelevance

/-! ### 1. Definitional proof irrelevance in Lean's kernel -/

/-- Lean's kernel identifies all proofs of any proposition `P : Prop` definitionally. -/
theorem kernel_proof_irrelevance {P : Prop} (p q : P) : p = q :=
  rfl

/-- Every function out of a proposition `P : Prop` is constant across all proofs of `P`:
the certificate records *THAT* `P` holds, not *WHAT* derivation produced it. -/
theorem kernel_function_constant_on_proofs {P : Prop} {α : Type*}
    (f : P → α) (p q : P) : f p = f q :=
  rfl

/-- Every proposition `P : Prop` is a subsingleton in Lean's type theory. -/
theorem prop_subsingleton (P : Prop) : Subsingleton P :=
  ⟨fun _ _ => rfl⟩

/-- Illustration of kernel proof irrelevance with an explicit trace-to-proposition
anchor: given any soundness map `anchor : ∀ t : Trace, valid t → P`, any two valid
traces `t₁, t₂` yield definitionally equal (`rfl`) kernel witnesses of `P`. -/
theorem different_traces_same_kernel_certificate {Trace : Type*} {P : Prop}
    (valid : Trace → Prop) (anchor : ∀ t : Trace, valid t → P)
    {t₁ t₂ : Trace} (h₁ : valid t₁) (h₂ : valid t₂) :
    anchor t₁ h₁ = anchor t₂ h₂ :=
  rfl

/-- Illustration of kernel proof irrelevance for a vacuous helper layer: a proof
passing through `fun _ => True` is definitionally equal (`rfl`) to a direct proof `direct : P`. -/
theorem vacuous_layer_irrelevant {α : Type*} {P : Prop}
    (viaVacuous : (∀ _x : α, (fun _ : α => True) _x) → P) (direct : P) :
    viaVacuous (fun _ => trivial) = direct :=
  rfl

/-- Illustration of proof irrelevance under equivalence transport: any two proofs of
`Q` obtained via `h : P ↔ Q` are definitionally equal (`rfl`). -/
theorem transported_certificate_irrelevant {P Q : Prop} (h : P ↔ Q) (p₁ p₂ : P) :
    h.mp p₁ = h.mp p₂ :=
  rfl

/-- Illustration of a classical case split in Lean: proving `P` from `Q → P` and
`¬ Q → P` via `Classical.em Q` inhabits `P` without requiring a `Decidable Q`
instance. (The theorem's type is `P` only; it illustrates classical elimination
rather than proving undecidability of `Q`.) -/
theorem classical_case_split_certifies_without_deciding {P Q : Prop}
    (hpos : Q → P) (hneg : ¬ Q → P) : P :=
  (Classical.em Q).elim hpos hneg

/-- Illustration: the classical case-split witness of `P` is definitionally equal
(`rfl`) to any direct proof `direct : P`. -/
theorem classical_case_split_eq_direct {P Q : Prop}
    (hpos : Q → P) (hneg : ¬ Q → P) (direct : P) :
    classical_case_split_certifies_without_deciding hpos hneg = direct :=
  rfl

/-! ### 2. The gear train: working steps and idle gears (Paper Section 3.4) -/

/-- Classification of a step in a proof trace: either load-bearing (`working`) or
scaffolding that meshes locally without driving the conclusion (`idle`). -/
inductive GearKind where
  | working
  | idle
  deriving DecidableEq, Repr

/-- A single gear (step) in a proof trace. -/
structure GearStep (Step : Type*) where
  kind : GearKind
  step : Step
  deriving DecidableEq

/-- A proof trace modelled as a finite train of working and idle gears. -/
abbrev GearTrain (Step : Type*) := List (GearStep Step)

/-- Predicate selecting working gears. -/
def isWorking {Step : Type*} (g : GearStep Step) : Bool :=
  match g.kind with
  | GearKind.working => true
  | GearKind.idle => false

/-- Predicate selecting idle gears. -/
def isIdle {Step : Type*} (g : GearStep Step) : Bool :=
  match g.kind with
  | GearKind.working => false
  | GearKind.idle => true

/-- Extract the underlying working steps from a gear train. -/
def workingSteps {Step : Type*} (train : GearTrain Step) : List Step :=
  (train.filter isWorking).map GearStep.step

/-- Strip all idle gears from a gear train, leaving only the working core. -/
def stripIdle {Step : Type*} (train : GearTrain Step) : GearTrain Step :=
  train.filter isWorking

/-- Pad a gear train with a list of idle gears ("redundant scaffolding"). -/
def padIdle {Step : Type*} (idleSteps : List Step) (train : GearTrain Step) : GearTrain Step :=
  train ++ idleSteps.map (fun s => ⟨GearKind.idle, s⟩)

/-- Number of idle gears carried by a gear train. -/
def idleCount {Step : Type*} (train : GearTrain Step) : ℕ :=
  (train.filter isIdle).length

theorem filter_isWorking_idle_map {Step : Type*} (idleSteps : List Step) :
    (idleSteps.map (fun s => (⟨GearKind.idle, s⟩ : GearStep Step))).filter isWorking = [] := by
  induction idleSteps with
  | nil => rfl
  | cons s rest ih =>
    simp [isWorking, ih]

/-- Padding a gear train with idle gears leaves the working core completely unchanged. -/
theorem workingSteps_padIdle {Step : Type*} (idleSteps : List Step) (train : GearTrain Step) :
    workingSteps (padIdle idleSteps train) = workingSteps train := by
  simp [workingSteps, padIdle, List.filter_append, filter_isWorking_idle_map]

/-- Stripping idle gears leaves the working core completely unchanged. -/
theorem workingSteps_stripIdle {Step : Type*} (train : GearTrain Step) :
    workingSteps (stripIdle train) = workingSteps train := by
  unfold workingSteps stripIdle
  congr 1
  induction train with
  | nil => rfl
  | cons g rest ih =>
    cases hk : g.kind <;> simp [isWorking, hk, ih]

/-- Stripping idle gears is idempotent. -/
theorem stripIdle_idempotent {Step : Type*} (train : GearTrain Step) :
    stripIdle (stripIdle train) = stripIdle train := by
  unfold stripIdle
  induction train with
  | nil => rfl
  | cons g rest ih =>
    cases hk : g.kind <;> simp [isWorking, hk, ih]

/-- A gear train certifies `coreValid` when its working steps satisfy `coreValid`
(idle gears mesh locally without contributing to or obstructing validity). -/
def GearCertified {Step : Type*} (coreValid : List Step → Prop) (train : GearTrain Step) : Prop :=
  coreValid (workingSteps train)

/-- Padding with idle gears preserves certification of the underlying claim. -/
theorem gearCertified_padIdle_iff {Step : Type*} (coreValid : List Step → Prop)
    (idleSteps : List Step) (train : GearTrain Step) :
    GearCertified coreValid (padIdle idleSteps train) ↔ GearCertified coreValid train := by
  simp [GearCertified, workingSteps_padIdle]

/-- Stripping idle gears preserves certification of the underlying claim. -/
theorem gearCertified_stripIdle_iff {Step : Type*} (coreValid : List Step → Prop)
    (train : GearTrain Step) :
    GearCertified coreValid (stripIdle train) ↔ GearCertified coreValid train := by
  simp [GearCertified, workingSteps_stripIdle]

/-- Padding with any nonempty list of idle gears strictly increases trace length. -/
theorem length_padIdle_gt {Step : Type*} {idleSteps : List Step} (hne : idleSteps ≠ [])
    (train : GearTrain Step) :
    train.length < (padIdle idleSteps train).length := by
  have hpos : 0 < idleSteps.length := List.length_pos_iff.mpr hne
  simp only [padIdle, List.length_append, List.length_map]
  omega

/-- Every gear is either working or idle, so total length equals working count plus idle count. -/
theorem length_eq_stripIdle_add_idleCount {Step : Type*} (train : GearTrain Step) :
    train.length = (stripIdle train).length + idleCount train := by
  unfold stripIdle idleCount
  induction train with
  | nil => simp
  | cons g rest ih =>
    cases hk : g.kind <;> simp [isWorking, isIdle, hk] <;> omega

/-- Stripping idle gears strictly shortens any train that carries at least one idle gear. -/
theorem length_stripIdle_lt {Step : Type*} {train : GearTrain Step}
    (hidle : 0 < idleCount train) :
    (stripIdle train).length < train.length := by
  have h := length_eq_stripIdle_add_idleCount train
  omega

/-- **The gear-train theorem in Lean's own terms**: given a sound anchor from valid
working cores to a target proposition `P : Prop`, padding a train with idle gears or
stripping them changes trace length without changing either validity or the kernel
identity of the certified proof of `P`. -/
theorem gear_train_kernel_invariance {Step : Type*} {P : Prop}
    (coreValid : List Step → Prop)
    (anchor : ∀ steps, coreValid steps → P)
    (train : GearTrain Step) (hvalid : GearCertified coreValid train)
    (idleSteps : List Step) :
    let hpad : GearCertified coreValid (padIdle idleSteps train) :=
      (gearCertified_padIdle_iff coreValid idleSteps train).mpr hvalid
    let hstrip : GearCertified coreValid (stripIdle train) :=
      (gearCertified_stripIdle_iff coreValid train).mpr hvalid
    anchor (workingSteps (padIdle idleSteps train)) hpad =
      anchor (workingSteps train) hvalid ∧
    anchor (workingSteps (stripIdle train)) hstrip =
      anchor (workingSteps train) hvalid :=
  ⟨rfl, rfl⟩

/-- Given any validity predicate `coreValid`, any valid gear train `train`, and any
padding symbol `idle : Step`, every target length `m ≥ train.length` is realised by a
valid gear train `train'` with the exact same `workingSteps` core. -/
theorem exists_gearCertified_of_length_ge {Step : Type*}
    (coreValid : List Step → Prop) (idle : Step)
    (train : GearTrain Step) (hvalid : GearCertified coreValid train)
    {m : ℕ} (hm : train.length ≤ m) :
    ∃ train' : GearTrain Step,
      train'.length = m ∧
      workingSteps train' = workingSteps train ∧
      GearCertified coreValid train' := by
  refine ⟨padIdle (List.replicate (m - train.length) idle) train, ?_,
    workingSteps_padIdle _ _, (gearCertified_padIdle_iff coreValid _ train).mpr hvalid⟩
  simp [padIdle]
  omega

end Unification.BitFromIt.ProofIrrelevance

#print axioms Unification.BitFromIt.ProofIrrelevance.kernel_proof_irrelevance
#print axioms Unification.BitFromIt.ProofIrrelevance.kernel_function_constant_on_proofs
#print axioms Unification.BitFromIt.ProofIrrelevance.prop_subsingleton
#print axioms Unification.BitFromIt.ProofIrrelevance.different_traces_same_kernel_certificate
#print axioms Unification.BitFromIt.ProofIrrelevance.vacuous_layer_irrelevant
#print axioms Unification.BitFromIt.ProofIrrelevance.transported_certificate_irrelevant
#print axioms Unification.BitFromIt.ProofIrrelevance.classical_case_split_certifies_without_deciding
#print axioms Unification.BitFromIt.ProofIrrelevance.classical_case_split_eq_direct
#print axioms Unification.BitFromIt.ProofIrrelevance.filter_isWorking_idle_map
#print axioms Unification.BitFromIt.ProofIrrelevance.workingSteps_padIdle
#print axioms Unification.BitFromIt.ProofIrrelevance.workingSteps_stripIdle
#print axioms Unification.BitFromIt.ProofIrrelevance.stripIdle_idempotent
#print axioms Unification.BitFromIt.ProofIrrelevance.gearCertified_padIdle_iff
#print axioms Unification.BitFromIt.ProofIrrelevance.gearCertified_stripIdle_iff
#print axioms Unification.BitFromIt.ProofIrrelevance.length_padIdle_gt
#print axioms Unification.BitFromIt.ProofIrrelevance.length_eq_stripIdle_add_idleCount
#print axioms Unification.BitFromIt.ProofIrrelevance.length_stripIdle_lt
#print axioms Unification.BitFromIt.ProofIrrelevance.gear_train_kernel_invariance
#print axioms Unification.BitFromIt.ProofIrrelevance.exists_gearCertified_of_length_ge
