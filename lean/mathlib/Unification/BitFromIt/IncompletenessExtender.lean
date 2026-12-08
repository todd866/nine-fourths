import Unification.Premises

/-!
# Target 6: Incompleteness, the Extender, and Record Unpredictability

Formal companion to Paper 123 (*Bit from It: Proofs, Ideas, and Machine-Checked
Mathematics*).

## Relationship to existing Lean 4 formalisations of Gödel's incompleteness

For independent external Lean 4 formalisations of Gödel's incompleteness theorems
(not imported or pinned in this repository), see:
- `FormalizedFormalLogic/Foundation` (and `FormalizedFormalLogic/Incompleteness`),
  formalising first-order arithmetic, Gödel numbering, Gödel–Rosser incompleteness,
  Löb's theorem, and Tarski's undefinability of truth;
- `hmonroe/lean4-logic2`, formalising Peano-arithmetic fragments and Gödel's First
  Incompleteness Theorem.

Because those libraries target separate Mathlib pins and are not vendored into this
self-contained repository (`lean/mathlib`, pinned to Mathlib v4.36.0), we interface
with Gödel's theorem via an explicit named hypothesis (`GodelIncompletenessHypothesis`,
a `Prop`/structure parameter, never a Lean postulate).

## What is proved here

1. **Strict extension order (`FormalSystem`, `StrictExtends`, `strictExtends_irrefl`,
   `strictExtends_trans`, `strictExtends_asymm`, `isStrictChain_lt`).**
2. **No strict upper bound belongs to the chain it extends (`no_member_extends_set_chain`,
   `no_member_extends_nat_chain`, `no_choice_extender_in_chain`,
   `no_chain_member_covers_chain`).**
   For any set or `ℕ`-indexed sequence of theories, any strict upper bound `U` lies
   outside the set / `Set.range c`, and any choice function assigning a strict upper
   bound to each `ℕ`-indexed strict chain evaluates outside `Set.range c`.
3. **Unbounded Gödel extension chain (`GodelIncompletenessHypothesis`,
   `godel_incomplete`, `godel_ascending_chain`).**
   Conditional on `GodelIncompletenessHypothesis`, every consistent effectively
   generated arithmetical theory launches an infinite strictly ascending chain of
   consistent theories, and no strict upper bound of the chain lies in `Set.range c`.
4. **Record unpredictability (`RecordUnpredictability`,
   `recordUnpredictability_of_two_continuations`,
   `thermal_overflow_record_unpredictable`, `no_self_record_from_premises`) and the
   lift-trichotomy named premise (`LiftBranch`, `FreeWillNotBindingPremise`).**
   Record-unpredictability (that no function of a finite record selects every
   admissible continuation) is a structural property proved for the thermal-overflow
   merge-relation model via `Unification.Premises.FW.no_selection_from_record`; it is
   not called free will. Free will appears only as the placeholder named premise
   `FreeWillNotBindingPremise` ("not binding" in the lift trichotomy).
-/

namespace Unification.BitFromIt.IncompletenessExtender

open Unification.Coherence Unification.Landauer Unification.Premises

/-! ### 1. Abstract formal systems and strict extensions -/

/-- Minimal interface of a formal deductive system with theories, sentences,
provability, and sentence negation. -/
structure FormalSystem (Theory Sentence : Type*) where
  proves : Theory → Sentence → Prop
  neg : Sentence → Sentence

namespace FormalSystem

variable {Theory Sentence : Type*} (S : FormalSystem Theory Sentence)

/-- A theory `T` is consistent when no sentence is proved together with its negation. -/
def Consistent (T : Theory) : Prop :=
  ¬ ∃ s : Sentence, S.proves T s ∧ S.proves T (S.neg s)

/-- A theory `T` is complete when every sentence or its negation is proved. -/
def Complete (T : Theory) : Prop :=
  ∀ s : Sentence, S.proves T s ∨ S.proves T (S.neg s)

/-- Weak extension: every theorem of `T₁` is a theorem of `T₂`. -/
def Extends (T₁ T₂ : Theory) : Prop :=
  ∀ s : Sentence, S.proves T₁ s → S.proves T₂ s

/-- Strict extension: `T₂` proves every theorem of `T₁` and at least one new sentence. -/
def StrictExtends (T₁ T₂ : Theory) : Prop :=
  S.Extends T₁ T₂ ∧ ∃ s : Sentence, S.proves T₂ s ∧ ¬ S.proves T₁ s

theorem strictExtends_irrefl (T : Theory) : ¬ S.StrictExtends T T := by
  rintro ⟨_, s, hs, hns⟩
  exact hns hs

theorem strictExtends_trans {T₁ T₂ T₃ : Theory}
    (h₁₂ : S.StrictExtends T₁ T₂) (h₂₃ : S.StrictExtends T₂ T₃) :
    S.StrictExtends T₁ T₃ := by
  refine ⟨fun s hs => h₂₃.1 s (h₁₂.1 s hs), ?_⟩
  rcases h₁₂.2 with ⟨s, hs₂, hns₁⟩
  exact ⟨s, h₂₃.1 s hs₂, hns₁⟩

theorem strictExtends_asymm {T₁ T₂ : Theory}
    (h₁₂ : S.StrictExtends T₁ T₂) : ¬ S.StrictExtends T₂ T₁ :=
  fun h₂₁ => S.strictExtends_irrefl T₁ (S.strictExtends_trans h₁₂ h₂₁)

/-- A strictly ascending `ℕ`-indexed chain of theories. -/
def IsStrictChain (c : ℕ → Theory) : Prop :=
  ∀ n : ℕ, S.StrictExtends (c n) (c (n + 1))

theorem isStrictChain_lt {c : ℕ → Theory} (hc : S.IsStrictChain c)
    {m n : ℕ} (hmn : m < n) : S.StrictExtends (c m) (c n) := by
  induction hmn with
  | refl => exact hc m
  | step _ ih => exact S.strictExtends_trans ih (hc _)

end FormalSystem

/-! ### 2. The extender is not a member of the chain it extends -/

section ExtenderNotInChain

variable {Theory Sentence : Type*} (S : FormalSystem Theory Sentence)

/-- Any theory `U` that strictly extends every member of a set `C` of theories
cannot belong to `C`. -/
theorem no_member_extends_set_chain (C : Set Theory) (U : Theory)
    (hU : ∀ T ∈ C, S.StrictExtends T U) : U ∉ C :=
  fun hmem => S.strictExtends_irrefl U (hU U hmem)

/-- Any theory `U` that strictly extends every stage of an `ℕ`-indexed chain `c`
cannot belong to `Set.range c`. -/
theorem no_member_extends_nat_chain (c : ℕ → Theory) (U : Theory)
    (hU : ∀ n, S.StrictExtends (c n) U) : U ∉ Set.range c := by
  rintro ⟨k, rfl⟩
  exact S.strictExtends_irrefl (c k) (hU k)

/-- **No choice function over strict extension chains evaluates inside the chain it extends.**
If `ext : (ℕ → Theory) → Theory` assigns to every strictly ascending chain `c` a theory
strictly extending every stage `c n`, then `ext c ∉ Set.range c` for every such chain. -/
theorem no_choice_extender_in_chain
    (ext : (ℕ → Theory) → Theory)
    (hext : ∀ c, S.IsStrictChain c → ∀ n, S.StrictExtends (c n) (ext c))
    (c : ℕ → Theory) (hc : S.IsStrictChain c) :
    ext c ∉ Set.range c :=
  no_member_extends_nat_chain S c (ext c) (hext c hc)

/-- In a strictly ascending chain, stage `c k` fails to prove some sentence that the next
stage `c (k + 1)` proves (this restates the strictness field of `IsStrictChain`). -/
theorem no_chain_member_covers_chain {c : ℕ → Theory} (hc : S.IsStrictChain c) (k : ℕ) :
    ∃ s : Sentence, S.proves (c (k + 1)) s ∧ ¬ S.proves (c k) s :=
  (hc k).2

end ExtenderNotInChain

/-! ### 3. Gödel's incompleteness as an explicit named hypothesis -/

/-- Named hypothesis interfacing with Gödel's First Incompleteness Theorem
(for independent external Lean 4 formalisations, not imported or pinned here,
see `FormalizedFormalLogic/Foundation` and `hmonroe/lean4-logic2`): every consistent
theory in the class `ArithmeticalRE` of effectively generated arithmetical theories
admits an undecidable sentence `G` and a consistent strict extension inside
`ArithmeticalRE` proving `G`. -/
structure GodelIncompletenessHypothesis {Theory Sentence : Type*}
    (S : FormalSystem Theory Sentence) where
  /-- Class of effectively generated, arithmetically adequate theories. -/
  ArithmeticalRE : Theory → Prop
  /-- Every consistent theory in `ArithmeticalRE` has an independent sentence `G`
      and a consistent strict extension in `ArithmeticalRE` that proves `G`. -/
  incompleteness :
    ∀ T, ArithmeticalRE T → S.Consistent T →
      ∃ G : Sentence,
        ¬ S.proves T G ∧ ¬ S.proves T (S.neg G) ∧
        ∃ T' : Theory, ArithmeticalRE T' ∧ S.Consistent T' ∧
          S.StrictExtends T T' ∧ S.proves T' G

/-- Immediate consequence: no consistent theory in `ArithmeticalRE` is complete. -/
theorem godel_incomplete {Theory Sentence : Type*} {S : FormalSystem Theory Sentence}
    (H : GodelIncompletenessHypothesis S) {T : Theory}
    (hRE : H.ArithmeticalRE T) (hCons : S.Consistent T) :
    ¬ S.Complete T := by
  obtain ⟨G, hG, hnG, _⟩ := H.incompleteness T hRE hCons
  intro hcomp
  rcases hcomp G with h1 | h2
  · exact hG h1
  · exact hnG h2

/-- Conditional on `GodelIncompletenessHypothesis`, any consistent theory `T₀` in
`ArithmeticalRE` generates an infinite strictly ascending chain of consistent
theories in `ArithmeticalRE`, and no strict upper bound of the chain lies in it. -/
theorem godel_ascending_chain {Theory Sentence : Type*} {S : FormalSystem Theory Sentence}
    (H : GodelIncompletenessHypothesis S) (T₀ : Theory)
    (hRE₀ : H.ArithmeticalRE T₀) (hCons₀ : S.Consistent T₀) :
    ∃ c : ℕ → Theory,
      c 0 = T₀ ∧
      S.IsStrictChain c ∧
      (∀ n, H.ArithmeticalRE (c n) ∧ S.Consistent (c n)) ∧
      (∀ U, (∀ n, S.StrictExtends (c n) U) → U ∉ Set.range c) := by
  let State := { T : Theory // H.ArithmeticalRE T ∧ S.Consistent T }
  have hstep : ∀ st : State, ∃ st' : State, S.StrictExtends st.1 st'.1 := by
    intro ⟨T, hRE, hCons⟩
    obtain ⟨_, _, _, T', hRE', hCons', hExt, _⟩ := H.incompleteness T hRE hCons
    exact ⟨⟨T', hRE', hCons'⟩, hExt⟩
  let next : State → State := fun st => Classical.choose (hstep st)
  have hnext : ∀ st : State, S.StrictExtends st.1 (next st).1 :=
    fun st => Classical.choose_spec (hstep st)
  let seq : ℕ → State := fun n => Nat.rec ⟨T₀, hRE₀, hCons₀⟩ (fun _ st => next st) n
  let c : ℕ → Theory := fun n => (seq n).1
  refine ⟨c, rfl, fun n => hnext (seq n), fun n => (seq n).2,
    fun U hU => no_member_extends_nat_chain S c U hU⟩

/-! ### 4. Record unpredictability (from `Unification.Premises.FW`) and the lift trichotomy -/

/-- **Record Unpredictability:** a continuation relation `admissible : Record → Continuation → Prop`
is not determined by any function of the finite record `Record`. This is a structural
non-determination property (proved below for minimum-heat merge relations at thermal
overflow), not a formalisation of free will. -/
structure RecordUnpredictability (Record Continuation : Type*) where
  /-- Relation specifying which continuations are admissible after finite record `r`. -/
  admissible : Record → Continuation → Prop
  /-- No function of the finite record selects every admissible continuation. -/
  not_function_of_record :
    ¬ ∃ f : Record → Continuation, ∀ r c, admissible r c → c = f r

/-- Sufficient condition: if a single finite record `r` admits two distinct
continuations `c₁ ≠ c₂`, then the relation exhibits `RecordUnpredictability`. -/
def recordUnpredictability_of_two_continuations {Record Continuation : Type*}
    (admissible : Record → Continuation → Prop) (r : Record) {c₁ c₂ : Continuation}
    (h₁ : admissible r c₁) (h₂ : admissible r c₂) (hne : c₁ ≠ c₂) :
    RecordUnpredictability Record Continuation where
  admissible := admissible
  not_function_of_record := by
    rintro ⟨f, hf⟩
    exact hne ((hf r c₁ h₁).trans (hf r c₂ h₂).symm)

/-- **Bridge to `Unification.Premises.FW` (record unpredictability, not free will):**
in the uniform-history thermal model at overflow (`1 < |B| < |K|^T`), the merge
equivalence relation `History K T → History K T → Prop` of minimum-heat encodings
sharing a fixed registered past `past` satisfies `RecordUnpredictability`
(instantiating `Unification.Premises.FW.no_selection_from_record`). -/
theorem thermal_overflow_record_unpredictable
    {Past K B : Type*} [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype B] [Nonempty B] [DecidableEq B] {T : ℕ}
    (past : Past) (bath : ThermalBath)
    (capacity : 1 < Fintype.card B)
    (overflow : Fintype.card B < Fintype.card K ^ T) :
    Nonempty (RecordUnpredictability Past (History K T → History K T → Prop)) := by
  let admissible : Past → (History K T → History K T → Prop) → Prop :=
    fun p rel =>
      ∃ (choice : FW.Choice Past K B T) (run : EncodingProcess bath choice.next),
        choice.past = p ∧ IsMinimum run ∧
        (∀ x y, rel x y ↔ choice.next x = choice.next y)
  refine ⟨⟨admissible, ?_⟩⟩
  rintro ⟨f, hf⟩
  apply FW.no_selection_from_record (K := K) (B := B) (T := T) past bath capacity overflow
  refine ⟨f, fun choice run hmin x y => ?_⟩
  have hadm : admissible choice.past (fun u v => choice.next u = choice.next v) :=
    ⟨choice, run, rfl, hmin, fun _ _ => Iff.rfl⟩
  have hfeq := hf choice.past (fun u v => choice.next u = choice.next v) hadm
  rw [← hfeq]

/-- Re-export of `Unification.Premises.FW.no_self_record`: no finite interior `B` can
injectively hold a complete self-record of both its own state and a nontrivial history. -/
theorem no_self_record_from_premises {K B : Type*} [Fintype K] [Fintype B] [Nonempty B]
    {T : ℕ} (nontrivial : 1 < Fintype.card K ^ T)
    (record : B × History K T → B) :
    ¬ Function.Injective record :=
  FW.no_self_record nontrivial record

/-- The three branches of the lift trichotomy above finite records:
- `binding`: continuations are bound by a unique lift / completion;
- `irremovableSingularity`: an irremovable singularity blocks a uniform lift;
- `noCompletedTop`: there is no completed top stage enclosing all extensions. -/
inductive LiftBranch where
  | binding
  | irremovableSingularity
  | noCompletedTop
  deriving DecidableEq, Repr

/-- **Named Premise (Free Will = Not Binding in the Lift Trichotomy):**
placeholder named premise stating that the lift trichotomy is not in the `binding`
branch (neither a theorem nor a global Lean postulate). Record-unpredictability
(`RecordUnpredictability`) is a separate proved property of overflow relations,
not free will. -/
structure FreeWillNotBindingPremise where
  branch : LiftBranch
  not_binding : branch ≠ LiftBranch.binding

end Unification.BitFromIt.IncompletenessExtender

#print axioms Unification.BitFromIt.IncompletenessExtender.FormalSystem.strictExtends_irrefl
#print axioms Unification.BitFromIt.IncompletenessExtender.FormalSystem.strictExtends_trans
#print axioms Unification.BitFromIt.IncompletenessExtender.FormalSystem.strictExtends_asymm
#print axioms Unification.BitFromIt.IncompletenessExtender.FormalSystem.isStrictChain_lt
#print axioms Unification.BitFromIt.IncompletenessExtender.no_member_extends_set_chain
#print axioms Unification.BitFromIt.IncompletenessExtender.no_member_extends_nat_chain
#print axioms Unification.BitFromIt.IncompletenessExtender.no_choice_extender_in_chain
#print axioms Unification.BitFromIt.IncompletenessExtender.no_chain_member_covers_chain
#print axioms Unification.BitFromIt.IncompletenessExtender.godel_incomplete
#print axioms Unification.BitFromIt.IncompletenessExtender.godel_ascending_chain
#print axioms Unification.BitFromIt.IncompletenessExtender.thermal_overflow_record_unpredictable
#print axioms Unification.BitFromIt.IncompletenessExtender.no_self_record_from_premises
