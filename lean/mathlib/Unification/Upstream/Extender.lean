import Mathlib.Computability.Halting
import Mathlib.Computability.RE
import Unification.Upstream.Ghosts

/-!
# Incompleteness and iterated extensions

Sound systems with recursively enumerable provability that prove every designated
true halting claim at input zero have strict extensions in the same class.

## Incompleteness and strict extension

- `FormalSystem` has recursively enumerable provability and implicational and
  reductio schemas. In `S.adjoin φ`, a sentence `ψ` is provable exactly when
  `S` proves `imp φ ψ`. Adjoining an unrefuted sentence preserves consistency.
  Adjoining an unprovable sentence gives a strict extension.
- `IsSoundArith` requires soundness for the supplied truth predicate and a proof
  of `haltSent c` for each code `c` that halts on input zero. The interface requires
  no general syntax for the arithmetical hierarchy.
- `incompleteness_from_halting` uses `ComputablePred.halting_problem_not_re` to find
  a code for which neither `haltSent c` nor its true negation is provable.
  Adjoining the negation gives a strict extension satisfying `IsSoundArith`
  (`isSoundArith_exists_strict_extension`).
- `GodelRosserHypothesis` assumes consistency, closure under adjoining unrefuted
  sentences and incompleteness for a supplied class. Extensions of arithmetic
  `Q` and recursively inseparable sets provide external motivation only.

## Iteration and upper bounds

An `Extender` sends each class member to a strict extension in the same class.
There are no fixed points. No class member extends every member or every output
of the operator across the class (`extender_no_upper_bound_in_class`).

Starting from a member gives a strictly ascending chain. No stage extends all
stages, and the union of their theorem sets strictly contains each stage's set.
If every class member is consistent, so are the stages and their union
(`chain_union_consistent_and_strictly_above`).

For a choice of one newly provable sentence per step, no stage proves every
sentence chosen along its chain. No class member proves every sentence chosen
across the class. These statements leave open whether a member outside the chain
can extend all its stages or prove every sentence chosen along it.

## Epistemic Boundary

Lean states the logical limits and relations of formal systems and extension operators.
Any further philosophical identification of an extender lies strictly outside this module
and is recorded in `docs/UPSTREAM.md` as `THESIS` (`extenderInterpretationStatus = .thesis`).
-/

namespace Unification.Upstream.Extender

open Computable Nat.Partrec

/-! ## Section 1: Arithmetical Languages and Recursively Enumerable Formal Systems -/

/-- An effective logical language with computable negation, implication, and halting
sentences, paired with a truth predicate `truth` satisfying the laws below. -/
structure ArithLanguage where
  Sent : Type
  [primSent : Primcodable Sent]
  neg : Sent → Sent
  imp : Sent → Sent → Sent
  haltSent : Code → Sent
  neg_computable : Computable neg
  imp_computable : Computable₂ imp
  haltSent_computable : Computable haltSent
  truth : Sent → Prop
  truth_neg : ∀ φ, truth (neg φ) ↔ ¬ truth φ
  truth_imp : ∀ φ ψ, truth (imp φ ψ) ↔ (truth φ → truth ψ)
  truth_halt : ∀ c, truth (haltSent c) ↔ (Code.eval c 0).Dom

attribute [instance] ArithLanguage.primSent

/-- A recursively axiomatised (r.e.-provable) formal system over `L` obeying the Hilbert
implicational and reductio schemas. -/
structure FormalSystem (L : ArithLanguage) where
  Prov : L.Sent → Prop
  isRE : REPred Prov
  modus_ponens : ∀ {φ ψ}, Prov (L.imp φ ψ) → Prov φ → Prov ψ
  hilbertK : ∀ φ ψ, Prov (L.imp φ (L.imp ψ φ))
  hilbertS : ∀ φ ψ χ, Prov (L.imp (L.imp φ (L.imp ψ χ)) (L.imp (L.imp φ ψ) (L.imp φ χ)))
  hilbertReductio : ∀ φ ψ, Prov (L.imp (L.imp φ ψ) (L.imp (L.imp φ (L.neg ψ)) (L.neg φ)))

namespace FormalSystem

variable {L : ArithLanguage}

/-- Consistency: no sentence and its negation are both provable. -/
def Consistent (S : FormalSystem L) : Prop :=
  ∀ φ, ¬ (S.Prov φ ∧ S.Prov (L.neg φ))

/-- Completeness: every sentence or its negation is provable. -/
def Complete (S : FormalSystem L) : Prop :=
  ∀ φ, S.Prov φ ∨ S.Prov (L.neg φ)

/-- Extension preorder: `S₂` extends `S₁` if every theorem of `S₁` is a theorem of `S₂`. -/
def Extends (S₁ S₂ : FormalSystem L) : Prop :=
  ∀ φ, S₁.Prov φ → S₂.Prov φ

/-- Strict extension: `S₂` proves everything `S₁` proves plus at least one new sentence. -/
def StrictlyExtends (S₁ S₂ : FormalSystem L) : Prop :=
  Extends S₁ S₂ ∧ ∃ φ, S₂.Prov φ ∧ ¬ S₁.Prov φ

theorem extends_refl (S : FormalSystem L) : Extends S S :=
  fun _ h => h

theorem extends_trans {S₁ S₂ S₃ : FormalSystem L}
    (h12 : Extends S₁ S₂) (h23 : Extends S₂ S₃) : Extends S₁ S₃ :=
  fun φ h => h23 φ (h12 φ h)

theorem strictlyExtends_irrefl (S : FormalSystem L) : ¬ StrictlyExtends S S := by
  rintro ⟨_, φ, h1, h2⟩
  exact h2 h1

theorem strictlyExtends_ne {S₁ S₂ : FormalSystem L} (h : StrictlyExtends S₁ S₂) : S₁ ≠ S₂ := by
  rintro rfl
  exact strictlyExtends_irrefl S₁ h

theorem strictlyExtends_trans {S₁ S₂ S₃ : FormalSystem L}
    (h12 : StrictlyExtends S₁ S₂) (h23 : StrictlyExtends S₂ S₃) : StrictlyExtends S₁ S₃ := by
  refine ⟨extends_trans h12.1 h23.1, ?_⟩
  rcases h12.2 with ⟨φ, h2, h1⟩
  exact ⟨φ, h23.1 φ h2, h1⟩

theorem strictlyExtends_of_strict_of_extends {S₁ S₂ S₃ : FormalSystem L}
    (h12 : StrictlyExtends S₁ S₂) (h23 : Extends S₂ S₃) : StrictlyExtends S₁ S₃ := by
  refine ⟨extends_trans h12.1 h23, ?_⟩
  rcases h12.2 with ⟨φ, h2, h1⟩
  exact ⟨φ, h23 φ h2, h1⟩

theorem strictlyExtends_of_extends_of_strict {S₁ S₂ S₃ : FormalSystem L}
    (h12 : Extends S₁ S₂) (h23 : StrictlyExtends S₂ S₃) : StrictlyExtends S₁ S₃ := by
  refine ⟨extends_trans h12 h23.1, ?_⟩
  rcases h23.2 with ⟨φ, h3, h2⟩
  exact ⟨φ, h3, fun h1 => h2 (h12 φ h1)⟩

/-- Reflexivity of implication (`S K K`) derived from `hilbertK` and `hilbertS`. -/
theorem imp_refl (S : FormalSystem L) (φ : L.Sent) : S.Prov (L.imp φ φ) :=
  S.modus_ponens
    (S.modus_ponens (S.hilbertS φ (L.imp φ φ) φ) (S.hilbertK φ (L.imp φ φ)))
    (S.hilbertK φ φ)

/-- Weakening: any provable sentence `ψ` implies `imp φ ψ`. -/
theorem imp_weakening (S : FormalSystem L) (φ ψ : L.Sent) (hψ : S.Prov ψ) :
    S.Prov (L.imp φ ψ) :=
  S.modus_ponens (S.hilbertK ψ φ) hψ

/-- Adjoining a new sentence `φ` to `S` via deduction: `ψ` is provable in `S + φ` iff
`imp φ ψ` is provable in `S`. Preserves all Hilbert schemas and recursive enumerability. -/
def adjoin (S : FormalSystem L) (φ : L.Sent) : FormalSystem L where
  Prov ψ := S.Prov (L.imp φ ψ)
  isRE := by
    have hcomp : Computable (fun ψ : L.Sent => L.imp φ ψ) :=
      L.imp_computable.comp (Computable.const φ) Computable.id
    exact Partrec.comp S.isRE hcomp
  modus_ponens h1 h2 := S.modus_ponens (S.modus_ponens (S.hilbertS φ _ _) h1) h2
  hilbertK a b := S.imp_weakening φ _ (S.hilbertK a b)
  hilbertS a b c := S.imp_weakening φ _ (S.hilbertS a b c)
  hilbertReductio a b := S.imp_weakening φ _ (S.hilbertReductio a b)

theorem adjoin_extends (S : FormalSystem L) (φ : L.Sent) : Extends S (S.adjoin φ) :=
  fun ψ hψ => S.imp_weakening φ ψ hψ

theorem adjoin_prov_self (S : FormalSystem L) (φ : L.Sent) : (S.adjoin φ).Prov φ :=
  S.imp_refl φ

/-- Adjoining an unprovable sentence `φ` produces a strictly stronger system. -/
theorem adjoin_strictlyExtends (S : FormalSystem L) {φ : L.Sent} (hunprov : ¬ S.Prov φ) :
    StrictlyExtends S (S.adjoin φ) :=
  ⟨S.adjoin_extends φ, φ, S.adjoin_prov_self φ, hunprov⟩

/-- Adjoining an unrefuted sentence `φ` (`¬ S.Prov (neg φ)`) preserves consistency. -/
theorem adjoin_consistent (S : FormalSystem L) {φ : L.Sent} (hunref : ¬ S.Prov (L.neg φ)) :
    (S.adjoin φ).Consistent := by
  intro ψ ⟨h1, h2⟩
  exact hunref (S.modus_ponens (S.modus_ponens (S.hilbertReductio φ ψ) h1) h2)

end FormalSystem

/-! ## Section 2: Incompleteness from the halting problem -/

/-- The system is sound for `L.truth` and complete for the designated true halting
claims. It proves `L.haltSent c` whenever `c` halts on input zero. -/
def IsSoundArith (L : ArithLanguage) (S : FormalSystem L) : Prop :=
  (∀ c : Code, (Code.eval c 0).Dom → S.Prov (L.haltSent c)) ∧
  (∀ φ : L.Sent, S.Prov φ → L.truth φ)

/-- Every system satisfying `IsSoundArith` is consistent. -/
theorem isSoundArith_consistent {L : ArithLanguage} {S : FormalSystem L}
    (hS : IsSoundArith L S) : S.Consistent := by
  intro φ ⟨h1, h2⟩
  exact (L.truth_neg φ).mp (hS.2 (L.neg φ) h2) (hS.2 φ h1)

/-- For a recursively enumerable system satisfying `IsSoundArith`, some code `c`
does not halt on input zero. Its non-halting sentence is true under `L.truth`, and
the system proves neither `L.haltSent c` nor its negation. -/
theorem incompleteness_from_halting {L : ArithLanguage} {S : FormalSystem L}
    (hS : IsSoundArith L S) :
    ∃ c : Code,
      ¬ (Code.eval c 0).Dom ∧
      L.truth (L.neg (L.haltSent c)) ∧
      ¬ S.Prov (L.neg (L.haltSent c)) ∧
      ¬ S.Prov (L.haltSent c) := by
  by_contra hAll
  push Not at hAll
  have hiff : ∀ c : Code, ¬ (Code.eval c 0).Dom ↔ S.Prov (L.neg (L.haltSent c)) := by
    intro c
    constructor
    · intro hnh
      have htruth : L.truth (L.neg (L.haltSent c)) :=
        (L.truth_neg _).mpr (mt (L.truth_halt c).mp hnh)
      have hnotHalt : ¬ S.Prov (L.haltSent c) :=
        fun hp => hnh ((L.truth_halt c).mp (hS.2 _ hp))
      by_contra hnotNeg
      exact hnotHalt (hAll c hnh htruth hnotNeg)
    · intro hprov
      have ht := (L.truth_neg _).mp (hS.2 _ hprov)
      exact fun hdom => ht ((L.truth_halt c).mpr hdom)
  have hcomp : Computable (fun c : Code => L.neg (L.haltSent c)) :=
    L.neg_computable.comp L.haltSent_computable
  have hre : REPred (fun c : Code => S.Prov (L.neg (L.haltSent c))) :=
    Partrec.comp S.isRE hcomp
  have hreNotHalt : REPred (fun c : Code => ¬ (Code.eval c 0).Dom) :=
    hre.of_eq (fun c => (hiff c).symm)
  exact ComputablePred.halting_problem_not_re 0 hreNotHalt

/-- Every system satisfying `IsSoundArith` is incomplete. -/
theorem isSoundArith_not_complete {L : ArithLanguage} {S : FormalSystem L}
    (hS : IsSoundArith L S) : ¬ S.Complete := by
  intro hComp
  obtain ⟨c, _, _, hnotNeg, hnotPos⟩ := incompleteness_from_halting hS
  rcases hComp (L.haltSent c) with hp | hn
  · exact hnotPos hp
  · exact hnotNeg hn

/-- Adjoining a sentence true under `L.truth` preserves soundness and completeness
for the designated true halting claims at input zero. -/
theorem adjoin_preserves_isSoundArith {L : ArithLanguage} {S : FormalSystem L}
    (hS : IsSoundArith L S) {φ : L.Sent} (hφ : L.truth φ) :
    IsSoundArith L (S.adjoin φ) := by
  refine ⟨fun c hc => S.adjoin_extends φ _ (hS.1 c hc), fun ψ hψ => ?_⟩
  exact ((L.truth_imp φ ψ).mp (hS.2 _ hψ)) hφ

/-- Every sound system complete for the designated true halting claims at input
zero has a strict extension with both properties. -/
theorem isSoundArith_exists_strict_extension {L : ArithLanguage} {S : FormalSystem L}
    (hS : IsSoundArith L S) :
    ∃ S' : FormalSystem L, IsSoundArith L S' ∧ FormalSystem.StrictlyExtends S S' := by
  obtain ⟨c, _, htruth, hnotNeg, _⟩ := incompleteness_from_halting hS
  refine ⟨S.adjoin (L.neg (L.haltSent c)),
    adjoin_preserves_isSoundArith hS htruth,
    S.adjoin_strictlyExtends hnotNeg⟩

/-- Assumptions on an arbitrary class of formal systems. Every member is consistent
and incomplete, and adjoining any unrefuted sentence keeps a member in the class.
The motivating arguments about extensions of arithmetic `Q` and recursively inseparable
sets are external to this interface. -/
structure GodelRosserHypothesis (L : ArithLanguage) (Class : Set (FormalSystem L)) where
  all_consistent : ∀ S ∈ Class, S.Consistent
  closed_adjoin_unrefuted : ∀ S ∈ Class, ∀ φ, ¬ S.Prov (L.neg φ) → S.adjoin φ ∈ Class
  incomplete : ∀ S ∈ Class, ¬ S.Complete

/-- Under `GodelRosserHypothesis`, every system in `Class` has a strictly stronger consistent
extension inside `Class`. -/
theorem GodelRosserHypothesis.exists_strict_extension {L : ArithLanguage}
    {Class : Set (FormalSystem L)} (H : GodelRosserHypothesis L Class)
    {S : FormalSystem L} (hS : S ∈ Class) :
    ∃ S' : FormalSystem L, S' ∈ Class ∧ FormalSystem.StrictlyExtends S S' := by
  have hnotComp := H.incomplete S hS
  unfold FormalSystem.Complete at hnotComp
  push Not at hnotComp
  obtain ⟨φ, hnotPos, hnotNeg⟩ := hnotComp
  exact ⟨S.adjoin φ, H.closed_adjoin_unrefuted S hS φ hnotNeg, S.adjoin_strictlyExtends hnotPos⟩

/-! ## Section 3: Iterating an extender -/

/-- An **extender** on a class `Class` of formal systems over `L`: a total operator mapping
every system `S ∈ Class` to a strictly stronger system `step S hS ∈ Class`. -/
structure Extender (L : ArithLanguage) (Class : Set (FormalSystem L)) where
  step : ∀ S : FormalSystem L, S ∈ Class → FormalSystem L
  step_mem : ∀ S (hS : S ∈ Class), step S hS ∈ Class
  step_strict : ∀ S (hS : S ∈ Class), FormalSystem.StrictlyExtends S (step S hS)

/-- At each step `Classical.choose` selects a strictly stronger system satisfying
`IsSoundArith`. The specification leaves open which new sentences it proves. -/
noncomputable def godelExtender (L : ArithLanguage) :
    Extender L {S : FormalSystem L | IsSoundArith L S} where
  step S hS := Classical.choose (isSoundArith_exists_strict_extension hS)
  step_mem S hS := (Classical.choose_spec (isSoundArith_exists_strict_extension hS)).1
  step_strict S hS := (Classical.choose_spec (isSoundArith_exists_strict_extension hS)).2

/-- Extender induced by any `GodelRosserHypothesis` on a consistent class `Class`. -/
noncomputable def rosserExtender {L : ArithLanguage} {Class : Set (FormalSystem L)}
    (H : GodelRosserHypothesis L Class) : Extender L Class where
  step S hS := Classical.choose (H.exists_strict_extension hS)
  step_mem S hS := (Classical.choose_spec (H.exists_strict_extension hS)).1
  step_strict S hS := (Classical.choose_spec (H.exists_strict_extension hS)).2

namespace Extender

variable {L : ArithLanguage} {Class : Set (FormalSystem L)}

/-- The `ℕ`-indexed iterated extension chain starting at `S₀ ∈ Class`:
`chain 0 = S₀`, `chain (n + 1) = E.step (chain n)`. -/
def chain (E : Extender L Class) (S₀ : FormalSystem L) (h₀ : S₀ ∈ Class) :
    ℕ → {S : FormalSystem L // S ∈ Class}
  | 0 => ⟨S₀, h₀⟩
  | n + 1 =>
    let prev := chain E S₀ h₀ n
    ⟨E.step prev.1 prev.2, E.step_mem prev.1 prev.2⟩

theorem chain_zero (E : Extender L Class) (S₀ : FormalSystem L) (h₀ : S₀ ∈ Class) :
    (E.chain S₀ h₀ 0).1 = S₀ :=
  rfl

theorem chain_succ_strict (E : Extender L Class) (S₀ : FormalSystem L) (h₀ : S₀ ∈ Class) (n : ℕ) :
    FormalSystem.StrictlyExtends (E.chain S₀ h₀ n).1 (E.chain S₀ h₀ (n + 1)).1 :=
  E.step_strict (E.chain S₀ h₀ n).1 (E.chain S₀ h₀ n).2

/-- The iterated chain is strictly ascending under `StrictlyExtends`: `m < n → C_m ⊂ C_n`. -/
theorem chain_strictMono (E : Extender L Class) (S₀ : FormalSystem L) (h₀ : S₀ ∈ Class)
    {m n : ℕ} (hmn : m < n) :
    FormalSystem.StrictlyExtends (E.chain S₀ h₀ m).1 (E.chain S₀ h₀ n).1 := by
  induction n with
  | zero => exact (Nat.not_lt_zero m hmn).elim
  | succ k ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hmn with hlt | rfl
    · exact FormalSystem.strictlyExtends_trans (ih hlt) (E.chain_succ_strict S₀ h₀ k)
    · exact E.chain_succ_strict S₀ h₀ m

/-- The iterated chain is monotone under `Extends`: `m ≤ n → C_m ⊆ C_n`. -/
theorem chain_mono (E : Extender L Class) (S₀ : FormalSystem L) (h₀ : S₀ ∈ Class)
    {m n : ℕ} (hmn : m ≤ n) :
    FormalSystem.Extends (E.chain S₀ h₀ m).1 (E.chain S₀ h₀ n).1 := by
  rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
  · exact FormalSystem.extends_refl _
  · exact (E.chain_strictMono S₀ h₀ hlt).1

/-- Distinct stages of the chain have distinct theorem sets. -/
theorem chain_injective (E : Extender L Class) (S₀ : FormalSystem L) (h₀ : S₀ ∈ Class) :
    Function.Injective (fun n => (E.chain S₀ h₀ n).1.Prov) := by
  intro m n hEq
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · obtain ⟨_, φ, hn, hm⟩ := E.chain_strictMono S₀ h₀ hlt
    exact (hm (by simpa [hEq] using hn)).elim
  · rfl
  · obtain ⟨_, φ, hm, hn⟩ := E.chain_strictMono S₀ h₀ hgt
    exact (hn (by simpa [hEq] using hm)).elim

/-- Union of all provable sentences along the iterated chain `E.chain S₀ h₀`. -/
def chainUnion (E : Extender L Class) (S₀ : FormalSystem L) (h₀ : S₀ ∈ Class) : Set L.Sent :=
  {φ | ∃ n : ℕ, (E.chain S₀ h₀ n).1.Prov φ}

/-! ## Section 4: Fixed points, upper bounds and choice ranges -/

/-- **No Fixed Point:** no system `S ∈ Class` equals its own extension `E.step S hS`,
nor does `S` extend `E.step S hS`. -/
theorem extender_no_fixed_point (E : Extender L Class) (S : FormalSystem L) (hS : S ∈ Class) :
    E.step S hS ≠ S ∧ ¬ FormalSystem.Extends (E.step S hS) S := by
  have hst := E.step_strict S hS
  refine ⟨(FormalSystem.strictlyExtends_ne hst).symm, fun hback => ?_⟩
  rcases hst.2 with ⟨φ, hstep, hnot⟩
  exact hnot (hback φ hstep)

/-- **No Upper Bound in the Class:** no single system `T ∈ Class` extends every system in
`Class`, nor contains the outputs of `E` across `Class`. -/
theorem extender_no_upper_bound_in_class (E : Extender L Class) :
    (¬ ∃ T ∈ Class, ∀ S ∈ Class, FormalSystem.Extends S T) ∧
    (¬ ∃ T ∈ Class, ∀ S (hS : S ∈ Class), FormalSystem.Extends (E.step S hS) T) := by
  constructor
  · rintro ⟨T, hT, hmax⟩
    have hstep := hmax (E.step T hT) (E.step_mem T hT)
    exact (E.extender_no_fixed_point T hT).2 hstep
  · rintro ⟨T, hT, hmax⟩
    exact (E.extender_no_fixed_point T hT).2 (hmax T hT)

/-- **No Upper Bound in the Chain:** along the iterated chain `C = E.chain S₀ h₀`, no stage
`C k` extends all stages of the chain, and every stage `C k` misses sentences in `chainUnion`. -/
theorem chain_no_upper_bound_in_chain (E : Extender L Class)
    (S₀ : FormalSystem L) (h₀ : S₀ ∈ Class) :
    (¬ ∃ k : ℕ, ∀ n : ℕ, FormalSystem.Extends (E.chain S₀ h₀ n).1 (E.chain S₀ h₀ k).1) ∧
    (∀ k : ℕ, ∃ φ ∈ E.chainUnion S₀ h₀, ¬ (E.chain S₀ h₀ k).1.Prov φ) := by
  constructor
  · rintro ⟨k, hmax⟩
    have hback := hmax (k + 1)
    obtain ⟨_, φ, hk1, hk⟩ := E.chain_succ_strict S₀ h₀ k
    exact hk (hback φ hk1)
  · intro k
    obtain ⟨_, φ, hk1, hk⟩ := E.chain_succ_strict S₀ h₀ k
    exact ⟨φ, ⟨k + 1, hk1⟩, hk⟩

/-- **Chain Union Is Consistent and Strictly Above Every Stage:**
whenever every system in `Class` is consistent, the union `chainUnion` of the iterated chain
proves no contradiction (`φ` and `neg φ` never both belong to `chainUnion`) and strictly
contains every stage `C k`. -/
theorem chain_union_consistent_and_strictly_above (E : Extender L Class)
    (hCons : ∀ S ∈ Class, S.Consistent)
    (S₀ : FormalSystem L) (h₀ : S₀ ∈ Class) :
    (∀ φ : L.Sent, ¬ (φ ∈ E.chainUnion S₀ h₀ ∧ L.neg φ ∈ E.chainUnion S₀ h₀)) ∧
    (∀ k : ℕ, (∀ φ, (E.chain S₀ h₀ k).1.Prov φ → φ ∈ E.chainUnion S₀ h₀) ∧
      ∃ φ ∈ E.chainUnion S₀ h₀, ¬ (E.chain S₀ h₀ k).1.Prov φ) := by
  refine ⟨fun φ ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ => ?_, fun k =>
    ⟨fun φ hφ => ⟨k, hφ⟩, (E.chain_no_upper_bound_in_chain S₀ h₀).2 k⟩⟩
  let N := max m n
  have hmN : (E.chain S₀ h₀ N).1.Prov φ := E.chain_mono S₀ h₀ (le_max_left m n) φ hm
  have hnN : (E.chain S₀ h₀ N).1.Prov (L.neg φ) := E.chain_mono S₀ h₀ (le_max_right m n) _ hn
  exact hCons (E.chain S₀ h₀ N).1 (E.chain S₀ h₀ N).2 φ ⟨hmN, hnN⟩

/-- **No stage or class member captures the corresponding choice range**

For each class member `S`, choose a sentence provable in its extension but unprovable
in `S`. No stage proves all the sentences chosen along its chain, and no class member
proves all those chosen across the class. Every subset of the class closed under
`E.step` lacks a greatest element under `Extends`. -/
theorem no_stage_or_member_proves_choice_range (E : Extender L Class)
    (choose : ∀ S : FormalSystem L, S ∈ Class → L.Sent)
    (hchoose : ∀ S (hS : S ∈ Class), (E.step S hS).Prov (choose S hS) ∧ ¬ S.Prov (choose S hS))
    (S₀ : FormalSystem L) (h₀ : S₀ ∈ Class) :
    (¬ ∃ k : ℕ, ∀ n : ℕ,
      (E.chain S₀ h₀ k).1.Prov (choose (E.chain S₀ h₀ n).1 (E.chain S₀ h₀ n).2)) ∧
    (¬ ∃ T ∈ Class, ∀ S (hS : S ∈ Class), T.Prov (choose S hS)) ∧
    (∀ (F : Set (FormalSystem L)) (hsub : F ⊆ Class),
      (∀ S (hS : S ∈ F), E.step S (hsub hS) ∈ F) →
      ¬ ∃ T ∈ F, ∀ S ∈ F, FormalSystem.Extends S T) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨k, hk⟩
    exact (hchoose (E.chain S₀ h₀ k).1 (E.chain S₀ h₀ k).2).2 (hk k)
  · rintro ⟨T, hT, hAll⟩
    exact (hchoose T hT).2 (hAll T hT)
  · intro F hsub hclosed
    rintro ⟨T, hTF, hmax⟩
    have hTC : T ∈ Class := hsub hTF
    have hstepF : E.step T hTC ∈ F := hclosed T hTF
    exact (E.extender_no_fixed_point T hTC).2 (hmax (E.step T hTC) hstepF)

@[deprecated no_stage_or_member_proves_choice_range (since := "2026-12-12")]
alias choice_function_outside_chain := no_stage_or_member_proves_choice_range

/-- From any system satisfying `IsSoundArith`, iteration gives a strictly ascending
chain with consistent union. Every stage misses a sentence in that union. No system
satisfying `IsSoundArith` extends all outputs of `godelExtender` across that class. -/
theorem godelExtender_outside_its_chain (L : ArithLanguage)
    (S₀ : FormalSystem L) (h₀ : IsSoundArith L S₀) :
    let E := godelExtender L
    (∀ m n : ℕ, m < n → FormalSystem.StrictlyExtends (E.chain S₀ h₀ m).1 (E.chain S₀ h₀ n).1) ∧
    (∀ φ : L.Sent, ¬ (φ ∈ E.chainUnion S₀ h₀ ∧ L.neg φ ∈ E.chainUnion S₀ h₀)) ∧
    (∀ k : ℕ, ∃ φ ∈ E.chainUnion S₀ h₀, ¬ (E.chain S₀ h₀ k).1.Prov φ) ∧
    (¬ ∃ T : FormalSystem L, IsSoundArith L T ∧
      ∀ S (hS : IsSoundArith L S), FormalSystem.Extends (E.step S hS) T) := by
  let E := godelExtender L
  have hCons : ∀ S ∈ {S : FormalSystem L | IsSoundArith L S}, S.Consistent :=
    fun _ hS => isSoundArith_consistent hS
  refine ⟨fun m n hmn => E.chain_strictMono S₀ h₀ hmn,
    (E.chain_union_consistent_and_strictly_above hCons S₀ h₀).1,
    (E.chain_no_upper_bound_in_chain S₀ h₀).2,
    ?_⟩
  rintro ⟨T, hT, hAll⟩
  exact (E.extender_no_upper_bound_in_class).2 ⟨T, hT, hAll⟩

end Extender

/-- The class conditions in `GodelRosserHypothesis`, including incompleteness,
are assumptions. The separate argument for `IsSoundArith` uses the halting problem. -/
def godelRosserExternalStatus : EpistemicTag := .assumed

/-- **THESIS:** Any philosophical identification of an open-ended extension operator
with a mind or subject lies outside Lean and is stated in `docs/UPSTREAM.md` as THESIS. -/
def extenderInterpretationStatus : EpistemicTag := .thesis

end Unification.Upstream.Extender

#print axioms Unification.Upstream.Extender.FormalSystem.extends_refl
#print axioms Unification.Upstream.Extender.FormalSystem.extends_trans
#print axioms Unification.Upstream.Extender.FormalSystem.strictlyExtends_irrefl
#print axioms Unification.Upstream.Extender.FormalSystem.strictlyExtends_ne
#print axioms Unification.Upstream.Extender.FormalSystem.strictlyExtends_trans
#print axioms Unification.Upstream.Extender.FormalSystem.strictlyExtends_of_strict_of_extends
#print axioms Unification.Upstream.Extender.FormalSystem.strictlyExtends_of_extends_of_strict
#print axioms Unification.Upstream.Extender.FormalSystem.imp_refl
#print axioms Unification.Upstream.Extender.FormalSystem.imp_weakening
#print axioms Unification.Upstream.Extender.FormalSystem.adjoin_extends
#print axioms Unification.Upstream.Extender.FormalSystem.adjoin_prov_self
#print axioms Unification.Upstream.Extender.FormalSystem.adjoin_strictlyExtends
#print axioms Unification.Upstream.Extender.FormalSystem.adjoin_consistent
#print axioms Unification.Upstream.Extender.isSoundArith_consistent
#print axioms Unification.Upstream.Extender.incompleteness_from_halting
#print axioms Unification.Upstream.Extender.isSoundArith_not_complete
#print axioms Unification.Upstream.Extender.adjoin_preserves_isSoundArith
#print axioms Unification.Upstream.Extender.isSoundArith_exists_strict_extension
#print axioms Unification.Upstream.Extender.GodelRosserHypothesis.exists_strict_extension
#print axioms Unification.Upstream.Extender.Extender.chain_zero
#print axioms Unification.Upstream.Extender.Extender.chain_succ_strict
#print axioms Unification.Upstream.Extender.Extender.chain_strictMono
#print axioms Unification.Upstream.Extender.Extender.chain_mono
#print axioms Unification.Upstream.Extender.Extender.chain_injective
#print axioms Unification.Upstream.Extender.Extender.extender_no_fixed_point
#print axioms Unification.Upstream.Extender.Extender.extender_no_upper_bound_in_class
#print axioms Unification.Upstream.Extender.Extender.chain_no_upper_bound_in_chain
#print axioms Unification.Upstream.Extender.Extender.chain_union_consistent_and_strictly_above
#print axioms Unification.Upstream.Extender.Extender.no_stage_or_member_proves_choice_range
#print axioms Unification.Upstream.Extender.Extender.godelExtender_outside_its_chain
