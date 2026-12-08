import Unification.BitFromIt.InformationVsIdea

/-!
# Target 3: Certification versus Digestion

Formal companion to Paper 123 (*Bit from It: Proofs, Ideas, and Machine-Checked
Mathematics*), Sections 1, 3.4, 3.5, 7.2, 7.4, and 8.

## What is proved here

1. **The "remove every mind" test (`certification_survives_no_readers`,
   `conveying_fails_without_readers`).**
   Certification is a decidable Boolean function of the finite trace alone and
   succeeds identically when `IsEmpty Reader`; conveying an idea or digesting a
   proof is a reader-side transition and fails vacuously when no reader exists.
2. **Digestion is not a function of the trace (`digestion_not_function_of_trace`,
   `understanding_not_function_of_trace`, `exists_model_digestion_undetermined_by_trace`).**
   Formalises reader states as a type `Reader` and proves that no function of the
   trace alone determines either graded digestion or understanding across readers.
3. **"Digested" is never identified with "understood" (`digested_does_not_imply_understood`,
   `quadrant_four_cells_realised`).**
   Separates graded digestion (`0 < digestionGrade r`) from understanding
   (`understood r`) and realises all four cells of Table 1 of the paper
   (certified/uncertified × community-grasped/not-grasped), plus the three-way
   progression: certified & undigested -> certified, digested & not understood ->
   certified & understood.
4. **Cues, basins of attraction, and silence as the limiting cue (`cue_nudge_enters_attractor`,
   `cue_effect_not_function_of_cue`, `silence_cue_zero_length_effective`).**
   Formalises Paper Section 3.5: a short cue nudges a prepared receiver into a
   basin of attraction, while the same cue does nothing for an unprepared receiver;
   in the limit, the zero-length empty cue (silence) distinguishes synchronised
   receivers while transmitting zero symbols on the channel.
5. **Prover versus pedagogical engine (`Prover`, `PedagogicalEngine`,
   `prover_success_does_not_entail_pedagogical_success`).**
   Formalises the closing distinction of Section 8: a prover targets trace
   certification (`certify t = true`), whereas a pedagogical engine takes a model
   of the reader and outputs cues evaluated by reader-side transition.
-/

namespace Unification.BitFromIt.CertificationVsDigestion

open Unification.BitFromIt.InformationVsIdea

/-! ### 1. Reader-state model and the "remove every mind" test -/

/-- A digestion model couples a finite trace space to a reader state space,
keeping graded digestion (`digestionGrade`) strictly distinct from full
understanding (`understood`). -/
structure DigestionModel (Trace Reader : Type*) where
  /-- Reader state transition induced by inspecting a trace. -/
  digest : Reader → Trace → Reader
  /-- Graded digestion level (e.g. Tao's "how digested", Paper Section 1). -/
  digestionGrade : Reader → ℕ
  /-- Reader-side understanding predicate (never identified with `0 < digestionGrade`). -/
  understood : Reader → Prop

/-- Paper Section 3.4 ("remove every mind"): mechanical certification depends only on
the trace and holds identically even when `Reader` is empty. -/
theorem certification_survives_no_readers {Step Reader : Type*} [IsEmpty Reader]
    (C : LocalChecker Step) (t : ProofTrace Step) (h : C.accepts t) :
    C.certify t = true :=
  (C.certify_eq_true_iff t).mpr h

/-- Paper Section 3.4: with every mind removed (`IsEmpty Reader`), no trace conveys
understanding or produces a digested reader state. -/
theorem conveying_fails_without_readers {Trace Reader : Type*} [IsEmpty Reader]
    (M : DigestionModel Trace Reader) (t : Trace) :
    (¬ ∃ r : Reader, M.understood (M.digest r t)) ∧
    (¬ ∃ r : Reader, 0 < M.digestionGrade (M.digest r t)) :=
  ⟨fun ⟨r, _⟩ => IsEmpty.false r, fun ⟨r, _⟩ => IsEmpty.false r⟩

/-! ### 2. Non-determination of digestion and understanding by the trace -/

/-- No function of the trace alone determines the graded digestion outcome whenever two
readers finish at different digestion grades after reading the same trace. -/
theorem digestion_not_function_of_trace {Trace Reader : Type*}
    (M : DigestionModel Trace Reader) (t : Trace) {r₁ r₂ : Reader}
    (hdiff : M.digestionGrade (M.digest r₁ t) ≠ M.digestionGrade (M.digest r₂ t)) :
    ¬ ∃ f : Trace → ℕ, ∀ r : Reader, f t = M.digestionGrade (M.digest r t) := by
  rintro ⟨f, hf⟩
  exact hdiff ((hf r₁).symm.trans (hf r₂))

/-- No predicate on traces alone determines reader understanding whenever two readers
respond differently to the same trace. -/
theorem understanding_not_function_of_trace {Trace Reader : Type*}
    (M : DigestionModel Trace Reader) (t : Trace) {r₁ r₂ : Reader}
    (h₁ : M.understood (M.digest r₁ t)) (h₂ : ¬ M.understood (M.digest r₂ t)) :
    ¬ ∃ P : Trace → Prop, ∀ r : Reader, P t ↔ M.understood (M.digest r t) := by
  rintro ⟨P, hP⟩
  exact h₂ ((hP r₂).mp ((hP r₁).mpr h₁))

/-- Concrete two-reader state space: an unprepared reader and a prepared reader. -/
inductive TwoReader where
  | unprepared
  | prepared
  deriving DecidableEq, Repr

/-- Concrete model showing unconditionally that a certified trace determines
neither graded digestion nor understanding across readers. -/
def preparedVsUnpreparedModel {Step : Type*} (_C : LocalChecker Step) :
    DigestionModel (ProofTrace Step) TwoReader where
  digest r _ := r
  digestionGrade r :=
    match r with
    | TwoReader.unprepared => 0
    | TwoReader.prepared => 1
  understood r := r = TwoReader.prepared

theorem exists_model_digestion_undetermined_by_trace {Step : Type*}
    (C : LocalChecker Step) (t : ProofTrace Step) :
    let M := preparedVsUnpreparedModel C
    (¬ ∃ f : ProofTrace Step → ℕ, ∀ r, f t = M.digestionGrade (M.digest r t)) ∧
    (¬ ∃ P : ProofTrace Step → Prop, ∀ r, P t ↔ M.understood (M.digest r t)) := by
  refine ⟨?_, ?_⟩
  · exact digestion_not_function_of_trace (preparedVsUnpreparedModel C) t
      (r₁ := TwoReader.unprepared) (r₂ := TwoReader.prepared) (by simp [preparedVsUnpreparedModel])
  · exact understanding_not_function_of_trace (preparedVsUnpreparedModel C) t
      (r₁ := TwoReader.prepared) (r₂ := TwoReader.unprepared) rfl (by simp [preparedVsUnpreparedModel])

/-! ### 3. Separating certified, digested, and understood (Paper Section 1 & Table 1) -/

/-- Three distinct epistemic stages on the reader side:
undigested (21 Nov 2026), partially digested without understanding (28 Nov 2026),
and understood (assimilated). -/
inductive EpistemicStage where
  | undigested
  | partiallyDigested
  | understood
  deriving DecidableEq, Repr

/-- Graded digestion score: 0 when undigested, 1 when partially digested, 2 when understood. -/
def stageGrade : EpistemicStage → ℕ
  | EpistemicStage.undigested => 0
  | EpistemicStage.partiallyDigested => 1
  | EpistemicStage.understood => 2

/-- Understanding predicate: holds strictly at `EpistemicStage.understood`, never at
`partiallyDigested`. -/
def stageUnderstood (s : EpistemicStage) : Prop :=
  s = EpistemicStage.understood

/-- Graded digestion (`0 < stageGrade s`) does NOT imply understanding (`stageUnderstood s`):
"digested" is strictly weaker than "understood" (Paper Section 1). -/
theorem digested_does_not_imply_understood :
    ∃ s : EpistemicStage, 0 < stageGrade s ∧ ¬ stageUnderstood s :=
  ⟨EpistemicStage.partiallyDigested, by decide, by simp [stageUnderstood]⟩

/-- The full three-way epistemic progression on a single certified trace:
(1) certified and undigested, (2) certified, digested, and not understood,
(3) certified and understood. -/
theorem certified_three_epistemic_stages :
    (∃ s : EpistemicStage, stageGrade s = 0 ∧ ¬ stageUnderstood s) ∧
    (∃ s : EpistemicStage, 0 < stageGrade s ∧ ¬ stageUnderstood s) ∧
    (∃ s : EpistemicStage, 0 < stageGrade s ∧ stageUnderstood s) :=
  ⟨⟨EpistemicStage.undigested, rfl, by simp [stageUnderstood]⟩,
   ⟨EpistemicStage.partiallyDigested, by decide, by simp [stageUnderstood]⟩,
   ⟨EpistemicStage.understood, by decide, rfl⟩⟩

/-- An archive/case record pairing mechanical certification status with reader grasp,
matching the four cells of Table 1 in Paper Section 1. -/
structure QuadrantCase where
  certified : Bool
  stage : EpistemicStage

/-- Table 1 of Paper Section 1: all four quadrants of `(certified × understood)` are
simultaneously satisfiable, so warrant certification and community understanding come
apart in both directions. -/
theorem quadrant_four_cells_realised :
    (∃ c : QuadrantCase, c.certified = true ∧ stageUnderstood c.stage) ∧
    (∃ c : QuadrantCase, c.certified = true ∧ ¬ stageUnderstood c.stage) ∧
    (∃ c : QuadrantCase, c.certified = false ∧ stageUnderstood c.stage) ∧
    (∃ c : QuadrantCase, c.certified = false ∧ ¬ stageUnderstood c.stage) :=
  ⟨⟨⟨true, EpistemicStage.understood⟩, rfl, rfl⟩,
   ⟨⟨true, EpistemicStage.partiallyDigested⟩, rfl, by simp [stageUnderstood]⟩,
   ⟨⟨false, EpistemicStage.understood⟩, rfl, rfl⟩,
   ⟨⟨false, EpistemicStage.undigested⟩, rfl, by simp [stageUnderstood]⟩⟩

/-! ### 4. Cues, basins of attraction, and silence as the limiting cue (Paper Section 3.5) -/

/-- A finite cue transmitted on the serial channel. -/
abbrev Cue (Symbol : Type*) := List Symbol

/-- Silence: the zero-length cue transmitting no symbols on the channel. -/
def silenceCue (Symbol : Type*) : Cue Symbol := []

theorem silenceCue_length (Symbol : Type*) : (silenceCue Symbol).length = 0 :=
  rfl

/-- Dynamical receiver with an attractor inside a larger basin of attraction
(Paper Sections 3.1 and 3.5). -/
structure BasinReceiver (State Symbol : Type*) where
  /-- Target mathematical structure realised as an invariant attractor. -/
  attractor : Set State
  /-- Basin of attraction around the attractor. -/
  basin : Set State
  /-- The attractor sits inside its basin. -/
  attractor_subset_basin : attractor ⊆ basin
  /-- Perturbation of the receiver's state by a cue on the channel. -/
  nudge : State → Cue Symbol → State
  /-- Receiver's internal relaxation dynamics pulling basin states onto the attractor. -/
  relax : State → State
  /-- Any state inside the basin relaxes into the attractor. -/
  basin_contracts : ∀ s ∈ basin, relax s ∈ attractor

/-- Paper Section 3.5: a cue succeeds not by naming the coordinates of the attractor,
but by nudging a prepared receiver across the boundary of its basin of attraction. -/
theorem cue_nudge_enters_attractor {State Symbol : Type*}
    (R : BasinReceiver State Symbol) {s : State} {c : Cue Symbol}
    (hbasin : R.nudge s c ∈ R.basin) :
    R.relax (R.nudge s c) ∈ R.attractor :=
  R.basin_contracts _ hbasin

/-- Cue effectiveness is not a function of the cue string alone: the same cue moves a
prepared receiver into the attractor and leaves an unprepared receiver outside it. -/
theorem cue_effect_not_function_of_cue {State Symbol : Type*}
    (R : BasinReceiver State Symbol) {s₁ s₂ : State} (c : Cue Symbol)
    (h₁ : R.relax (R.nudge s₁ c) ∈ R.attractor)
    (h₂ : R.relax (R.nudge s₂ c) ∉ R.attractor) :
    ¬ ∃ f : Cue Symbol → Prop, ∀ s, f c ↔ R.relax (R.nudge s c) ∈ R.attractor := by
  rintro ⟨f, hf⟩
  exact h₂ ((hf s₂).mp ((hf s₁).mpr h₁))

/-- Paper Section 3.5 ("silence as the limiting cue"): even the zero-length cue
(`silenceCue`) distinguishes a synchronised receiver from an unsynchronised one,
so no function of channel symbol count determines communicative effect. -/
theorem silence_cue_zero_length_effective (Symbol : Type*) :
    ∃ (R : BasinReceiver Bool Symbol) (s₁ s₂ : Bool),
      (silenceCue Symbol).length = 0 ∧
      R.relax (R.nudge s₁ (silenceCue Symbol)) ∈ R.attractor ∧
      R.relax (R.nudge s₂ (silenceCue Symbol)) ∉ R.attractor ∧
      ¬ ∃ f : ℕ → Prop, ∀ s, f (silenceCue Symbol).length ↔
        R.relax (R.nudge s (silenceCue Symbol)) ∈ R.attractor := by
  let R : BasinReceiver Bool Symbol :=
    { attractor := {true}
      basin := {true}
      attractor_subset_basin := subset_rfl
      nudge := fun s _ => s
      relax := id
      basin_contracts := fun _ hs => hs }
  refine ⟨R, true, false, rfl, rfl, by simp [R], ?_⟩
  rintro ⟨f, hf⟩
  have h1 : f 0 := (hf true).mpr rfl
  have h2 : R.relax (R.nudge false (silenceCue Symbol)) ∈ R.attractor := (hf false).mp h1
  simp [R] at h2

/-! ### 5. Prover versus pedagogical engine (Paper Section 8) -/

/-- A prover produces a finite trace whose success criterion is acceptance by a
mechanical checker (independent of any reader). -/
structure Prover (Step : Type*) (C : LocalChecker Step) where
  output : ProofTrace Step
  certifies : C.certify output = true

/-- A pedagogical engine takes a certified trace and a model of the reader's state,
and outputs a cue evaluated by whether the reader is brought to understanding. -/
structure PedagogicalEngine (Step Reader Symbol : Type*) (C : LocalChecker Step) where
  produceCue : (t : ProofTrace Step) → C.certify t = true → Reader → Cue Symbol
  applyCue : Reader → Cue Symbol → Reader
  understood : Reader → Prop

/-- Prover success (trace certification) does not entail pedagogical success
(reader understanding): there exists a certified prover whose trace leaves an
unprepared reader with zero digestion and no understanding. -/
theorem prover_success_does_not_entail_pedagogical_success :
    ∃ (C : LocalChecker Unit) (P : Prover Unit C)
      (M : DigestionModel (ProofTrace Unit) TwoReader) (r : TwoReader),
      C.certify P.output = true ∧
      M.digestionGrade (M.digest r P.output) = 0 ∧
      ¬ M.understood (M.digest r P.output) := by
  let C : LocalChecker Unit := ⟨fun _ => True, fun _ => isTrue trivial⟩
  let P : Prover Unit C := ⟨[], by simp [C, LocalChecker.certify]⟩
  exact ⟨C, P, preparedVsUnpreparedModel C, TwoReader.unprepared, P.certifies, rfl,
    by simp [preparedVsUnpreparedModel]⟩

end Unification.BitFromIt.CertificationVsDigestion

#print axioms Unification.BitFromIt.CertificationVsDigestion.certification_survives_no_readers
#print axioms Unification.BitFromIt.CertificationVsDigestion.conveying_fails_without_readers
#print axioms Unification.BitFromIt.CertificationVsDigestion.digestion_not_function_of_trace
#print axioms Unification.BitFromIt.CertificationVsDigestion.understanding_not_function_of_trace
#print axioms Unification.BitFromIt.CertificationVsDigestion.exists_model_digestion_undetermined_by_trace
#print axioms Unification.BitFromIt.CertificationVsDigestion.digested_does_not_imply_understood
#print axioms Unification.BitFromIt.CertificationVsDigestion.certified_three_epistemic_stages
#print axioms Unification.BitFromIt.CertificationVsDigestion.quadrant_four_cells_realised
#print axioms Unification.BitFromIt.CertificationVsDigestion.silenceCue_length
#print axioms Unification.BitFromIt.CertificationVsDigestion.cue_nudge_enters_attractor
#print axioms Unification.BitFromIt.CertificationVsDigestion.cue_effect_not_function_of_cue
#print axioms Unification.BitFromIt.CertificationVsDigestion.silence_cue_zero_length_effective
#print axioms Unification.BitFromIt.CertificationVsDigestion.prover_success_does_not_entail_pedagogical_success
