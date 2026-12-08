import Mathlib.Tactic.Linarith

/-!
# Target 2: Proof Irrelevance — The Gear Train in Lean's Own Kernel

Formal companion to Paper 123 (*Bit from It: Proofs, Ideas, and Machine-Checked
Mathematics*), Sections 1, 3.4, and 6.

## What is proved here

1. **Definitional proof irrelevance (`kernel_proof_irrelevance`,
   `kernel_function_constant_on_proofs`, `prop_subsingleton`).**
   In Lean 4's kernel, any two proofs `p q : P` of a proposition `P : Prop` are
   definitionally equal (`rfl`). Consequently, every function out of `P` is constant:
   a kernel certificate records *THAT* `P` holds, never *WHAT* proof constructed it.
2. **Idle-gear invariance (`padIdle`, `stripIdle`, `gearCertified_padIdle_iff`,
   `gearCertified_stripIdle_iff`, `length_padIdle_gt`, `length_stripIdle_lt`).**
   Formalises the gear-train model of Section 3.4: padding a trace with idle gears
   (unused declarations or redundant scaffolding) strictly lengthens the trace, and
   stripping idle gears strictly shortens it, while leaving local validity, the
   certified proposition, and its kernel proof identity unchanged.
3. **Label and vacuous-layer indifference (`vacuous_layer_irrelevant`,
   `different_traces_same_kernel_certificate`, `trace_length_not_determined_by_prop`).**
   Formalises the Section 1 episode (the vacuous `anyGeometry` predicate and the
   17.4M-line vs. 112k-line Lean proofs of RH): a kernel is indifferent to names,
   vacuous intermediate predicates, and trace length, identifying all closed proof
   terms of the same `Prop` definitionally.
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

/-- Two completely distinct proof traces (e.g. a 17.4M-line archive and a 112k-line rewrite)
that certify the same proposition `P : Prop` yield definitionally equal kernel witnesses. -/
theorem different_traces_same_kernel_certificate {Trace : Type*} {P : Prop}
    {t₁ t₂ : Trace} (_hne : t₁ ≠ t₂)
    (cert₁ : P) (cert₂ : P) : cert₁ = cert₂ :=
  rfl

/-- Vacuous helper layers (such as a predicate `fun _ => True` named for geometry,
Paper Section 1) leave the certified proposition and its kernel witness definitionally
identical to a proof that omits the layer altogether. -/
theorem vacuous_layer_irrelevant {α : Type*} {P : Prop}
    (viaVacuous : (∀ _x : α, (fun _ : α => True) _x) → P) (direct : P) :
    viaVacuous (fun _ => trivial) = direct :=
  rfl

/-- Equivalent statements of the same mathematical fact: given a proof `h : P ↔ Q`,
any two ways of certifying `Q` through `P` are definitionally equal. -/
theorem transported_certificate_irrelevant {P Q : Prop} (h : P ↔ Q) (p₁ p₂ : P) :
    h.mp p₁ = h.mp p₂ :=
  rfl

/-- Excluded-middle case split (matching the November 2026 `ω = 9/4` ports split in
Paper Section 1): proving `P` by splitting on an undecided property `Q` (`Q → P` and
`¬Q → P`) certifies `P` with a witness definitionally equal to any direct proof `p : P`,
while leaving `Q ∨ ¬Q` unresolved computationally (no Boolean decision of `Q` is produced). -/
theorem classical_case_split_certifies_without_deciding {P Q : Prop}
    (hpos : Q → P) (hneg : ¬ Q → P) : P :=
  (Classical.em Q).elim hpos hneg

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

/-- Trace length is not determined by the certified proposition: given any witness `p : P`
and any arbitrary natural length `m`, there is a certified gear train of length `m`
anchoring `P` with a kernel-identical proof. -/
theorem trace_length_not_determined_by_prop {P : Prop} (p : P) (m : ℕ) :
    ∃ train : GearTrain Unit,
      train.length = m ∧
      GearCertified (fun _ => P) train ∧
      (∀ q : P, q = p) := by
  refine ⟨List.replicate m ⟨GearKind.idle, ()⟩, ?_, ?_, fun _ => rfl⟩
  · simp
  · exact p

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
#print axioms Unification.BitFromIt.ProofIrrelevance.trace_length_not_determined_by_prop
