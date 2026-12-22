import Mathlib.CategoryTheory.Category.Basic
import Unification.Metatime

/-!
# Stateful programs as morphisms between layers

Premise 33 of `docs/ONTOLOGY.md`: the link between realms is a program, not an equation.
This module defines a typed program as an initialized Mealy machine (`Mealy`), its run on
finite histories, sequential and parallel composition (`Mealy.comp`, `Mealy.par`), state
equivalence (`StateEquiv`), the category of alphabets and programs modulo observational
equivalence (`Alphabet`, `CategoryTheory.Category Alphabet`), and reversible programs
(`Mealy.Reversible`).

Metatime is the order of steps along an input history (`List α`); no clock enters any
definition here.

**Proved.**
* `Mealy.run_comp`, `Mealy.run_id`, `Mealy.run_ofFn`: running a composite is running one
  stage after the other; memoryless functions lift to one-state programs.
* `Mealy.compAssocEquiv`, `Mealy.idCompEquiv`, `Mealy.compIdEquiv`: sequential composition
  is associative and unital up to explicit state equivalence (`StateEquiv`), and
  `StateEquiv.run_eq` proves state-equivalent programs have identical runs on all histories.
* `CategoryTheory.Category Alphabet`: alphabets and programs modulo run equivalence form a
  category (`instCategoryAlphabet`), with memoryless functions (`ProgHom.ofFn`) embedding
  faithfully and functorially (`ProgHom.ofFn_id`, `ProgHom.ofFn_comp`, `ProgHom.ofFn_injective`).
* `Mealy.Reversible.par`, `Mealy.Reversible.comp_of_stateReversible`,
  `Mealy.Reversible.comp_of_jointlyReversible`: reversibility is preserved by parallel
  composition and (under state- or joint-injectivity) by sequential composition.
* `Mealy.Reversible.historyLift_hasForwardArrow`: structural embedding — lifting any
  reversible program at a fixed input `a` to prepend outputs onto `List β` yields a
  `Metatime.InjectiveWhole` with `HasIntrinsicForwardArrow` because `List.cons` never hits `[]`.

**INPUT.** None (pure mathematics).

**READING.** The internal state `σ` is the memory carried across steps (hysteresis); the
input order in `List α` is metatime.
-/

namespace Unification.Program

universe u v w z

/-- A typed stateful program (initialized Mealy machine): it holds an internal state in `σ`,
reads an input in `α`, and emits an updated state and an output in `β`. No clock is assumed;
metatime is the order of steps along an input history. -/
structure Mealy (σ : Type u) (α : Type v) (β : Type w) where
  /-- Initial state before any input has been read. -/
  init : σ
  /-- One unclocked step: current state and input produce next state and output. -/
  step : σ → α → σ × β

namespace Mealy

variable {σ σ₁ σ₂ σ₃ α α₁ α₂ β β₁ β₂ γ δ : Type*}

/-- Run a program from an arbitrary state `s` over a finite input history, returning the
final state and the list of emitted outputs. -/
def runFrom (P : Mealy σ α β) : σ → List α → σ × List β
  | s, [] => (s, [])
  | s, a :: as =>
    let p := P.step s a
    let r := P.runFrom p.1 as
    (r.1, p.2 :: r.2)

/-- Output history produced from the initial state. -/
def run (P : Mealy σ α β) (xs : List α) : List β := (P.runFrom P.init xs).2

/-- Internal state reached after reading `xs` from the initial state. -/
def stateAfter (P : Mealy σ α β) (xs : List α) : σ := (P.runFrom P.init xs).1

@[simp] theorem runFrom_nil (P : Mealy σ α β) (s : σ) : P.runFrom s [] = (s, []) := rfl

@[simp] theorem runFrom_cons (P : Mealy σ α β) (s : σ) (a : α) (as : List α) :
    P.runFrom s (a :: as) =
      ((P.runFrom (P.step s a).1 as).1, (P.step s a).2 :: (P.runFrom (P.step s a).1 as).2) := rfl

@[simp] theorem run_nil (P : Mealy σ α β) : P.run [] = [] := rfl

@[simp] theorem stateAfter_nil (P : Mealy σ α β) : P.stateAfter [] = P.init := rfl

theorem runFrom_length (P : Mealy σ α β) (s : σ) (xs : List α) :
    (P.runFrom s xs).2.length = xs.length := by
  induction xs generalizing s with
  | nil => rfl
  | cons a as ih => simp [ih]

@[simp] theorem run_length (P : Mealy σ α β) (xs : List α) : (P.run xs).length = xs.length :=
  P.runFrom_length P.init xs

/-- Running on a concatenated history runs the first part, carries its final state into the
second part, and concatenates the outputs. -/
theorem runFrom_append (P : Mealy σ α β) (s : σ) (xs ys : List α) :
    P.runFrom s (xs ++ ys) =
      ((P.runFrom (P.runFrom s xs).1 ys).1, (P.runFrom s xs).2 ++ (P.runFrom (P.runFrom s xs).1 ys).2) := by
  induction xs generalizing s with
  | nil => simp
  | cons a as ih => simp [ih]

theorem run_append (P : Mealy σ α β) (xs ys : List α) :
    P.run (xs ++ ys) = P.run xs ++ (P.runFrom (P.stateAfter xs) ys).2 := by
  unfold run stateAfter
  rw [runFrom_append]

theorem stateAfter_append (P : Mealy σ α β) (xs ys : List α) :
    P.stateAfter (xs ++ ys) = (P.runFrom (P.stateAfter xs) ys).1 := by
  unfold stateAfter
  rw [runFrom_append]

/-- Dropping the prefix outputs isolates the suffix run starting from the state reached
after the prefix. -/
theorem run_drop_append (P : Mealy σ α β) (xs ys : List α) :
    (P.run (xs ++ ys)).drop xs.length = (P.runFrom (P.stateAfter xs) ys).2 := by
  rw [run_append, ← P.run_length xs, List.drop_left]

/-- Causality (prefix preservation): future inputs never alter earlier outputs. -/
theorem run_take_append (P : Mealy σ α β) (xs ys : List α) :
    (P.run (xs ++ ys)).take xs.length = P.run xs := by
  rw [run_append, ← P.run_length xs, List.take_left]

/-- Prefix outputs of a run equal the run on the corresponding input prefix. -/
theorem run_take (P : Mealy σ α β) (xs : List α) (t : ℕ) :
    P.run (xs.take t) = (P.run xs).take t := by
  by_cases h : t ≤ xs.length
  · have h1 := P.run_take_append (xs.take t) (xs.drop t)
    rw [List.take_append_drop, List.length_take, min_eq_left h] at h1
    exact h1.symm
  · have hle : xs.length ≤ t := Nat.le_of_not_le h
    rw [List.take_of_length_le hle, List.take_of_length_le (by rw [P.run_length]; exact hle)]

/-! ## Combinators: identity, memoryless equations, sequential and parallel composition -/

/-- The identity program on an alphabet `α` (one trivial state). -/
def id (α : Type v) : Mealy PUnit.{u + 1} α α where
  init := PUnit.unit
  step s a := (s, a)

/-- Lift a pure function `f : α → β` (a memoryless equation) into a one-state program. -/
def ofFn (f : α → β) : Mealy PUnit.{u + 1} α β where
  init := PUnit.unit
  step s a := (s, f a)

/-- Sequential composition `P ; Q`: feed `P`'s output at each step into `Q`, carrying both
internal states. -/
def comp (P : Mealy σ₁ α β) (Q : Mealy σ₂ β γ) : Mealy (σ₁ × σ₂) α γ where
  init := (P.init, Q.init)
  step s a :=
    let p := P.step s.1 a
    let q := Q.step s.2 p.2
    ((p.1, q.1), q.2)

/-- Parallel composition `P ⊗ Q`: run `P` and `Q` side by side on paired inputs, carrying
the product state. -/
def par (P : Mealy σ₁ α₁ β₁) (Q : Mealy σ₂ α₂ β₂) : Mealy (σ₁ × σ₂) (α₁ × α₂) (β₁ × β₂) where
  init := (P.init, Q.init)
  step s a :=
    let p := P.step s.1 a.1
    let q := Q.step s.2 a.2
    ((p.1, q.1), (p.2, q.2))

/-- Post-compose outputs with a pure function `g : β → γ` without adding state. -/
def mapOut (P : Mealy σ α β) (g : β → γ) : Mealy σ α γ where
  init := P.init
  step s a :=
    let p := P.step s a
    (p.1, g p.2)

@[simp] theorem ofFn_step (f : α → β) (s : PUnit.{u + 1}) (a : α) :
    (ofFn.{u} f).step s a = (s, f a) := rfl

@[simp] theorem comp_step (P : Mealy σ₁ α β) (Q : Mealy σ₂ β γ) (s : σ₁ × σ₂) (a : α) :
    (P.comp Q).step s a =
      (((P.step s.1 a).1, (Q.step s.2 (P.step s.1 a).2).1), (Q.step s.2 (P.step s.1 a).2).2) := rfl

@[simp] theorem par_step (P : Mealy σ₁ α₁ β₁) (Q : Mealy σ₂ α₂ β₂) (s : σ₁ × σ₂) (a : α₁ × α₂) :
    (P.par Q).step s a =
      (((P.step s.1 a.1).1, (Q.step s.2 a.2).1), ((P.step s.1 a.1).2, (Q.step s.2 a.2).2)) := rfl

@[simp] theorem mapOut_step (P : Mealy σ α β) (g : β → γ) (s : σ) (a : α) :
    (P.mapOut g).step s a = ((P.step s a).1, g (P.step s a).2) := rfl

theorem runFrom_ofFn (f : α → β) (s : PUnit.{u + 1}) (xs : List α) :
    (ofFn.{u} f).runFrom s xs = (s, xs.map f) := by
  induction xs generalizing s with
  | nil => rfl
  | cons a as ih => simp only [runFrom_cons, ofFn_step, ih, List.map_cons]

@[simp] theorem run_ofFn (f : α → β) (xs : List α) : (ofFn.{u} f).run xs = xs.map f :=
  congrArg Prod.snd (runFrom_ofFn f PUnit.unit xs)

@[simp] theorem run_id (xs : List α) : (Mealy.id.{u} α).run xs = xs := by
  have h : Mealy.id.{u} α = ofFn.{u} (fun a => a) := rfl
  rw [h, run_ofFn]
  simp

theorem runFrom_comp (P : Mealy σ₁ α β) (Q : Mealy σ₂ β γ) (s₁ : σ₁) (s₂ : σ₂) (xs : List α) :
    (P.comp Q).runFrom (s₁, s₂) xs =
      (((P.runFrom s₁ xs).1, (Q.runFrom s₂ (P.runFrom s₁ xs).2).1),
        (Q.runFrom s₂ (P.runFrom s₁ xs).2).2) := by
  induction xs generalizing s₁ s₂ with
  | nil => rfl
  | cons a as ih => simp only [runFrom_cons, comp_step, ih]

@[simp] theorem run_comp (P : Mealy σ₁ α β) (Q : Mealy σ₂ β γ) (xs : List α) :
    (P.comp Q).run xs = Q.run (P.run xs) :=
  congrArg Prod.snd (runFrom_comp P Q P.init Q.init xs)

theorem runFrom_mapOut (P : Mealy σ α β) (g : β → γ) (s : σ) (xs : List α) :
    (P.mapOut g).runFrom s xs = ((P.runFrom s xs).1, (P.runFrom s xs).2.map g) := by
  induction xs generalizing s with
  | nil => rfl
  | cons a as ih => simp only [runFrom_cons, mapOut_step, ih, List.map_cons]

@[simp] theorem run_mapOut (P : Mealy σ α β) (g : β → γ) (xs : List α) :
    (P.mapOut g).run xs = (P.run xs).map g :=
  congrArg Prod.snd (runFrom_mapOut P g P.init xs)

theorem runFrom_par (P : Mealy σ₁ α₁ β₁) (Q : Mealy σ₂ α₂ β₂) (s₁ : σ₁) (s₂ : σ₂)
    (xs : List (α₁ × α₂)) :
    (P.par Q).runFrom (s₁, s₂) xs =
      (((P.runFrom s₁ (xs.map Prod.fst)).1, (Q.runFrom s₂ (xs.map Prod.snd)).1),
        List.zip (P.runFrom s₁ (xs.map Prod.fst)).2 (Q.runFrom s₂ (xs.map Prod.snd)).2) := by
  induction xs generalizing s₁ s₂ with
  | nil => rfl
  | cons a as ih => simp only [runFrom_cons, par_step, ih, List.map_cons, List.zip_cons_cons]

@[simp] theorem run_par (P : Mealy σ₁ α₁ β₁) (Q : Mealy σ₂ α₂ β₂) (xs : List (α₁ × α₂)) :
    (P.par Q).run xs = List.zip (P.run (xs.map Prod.fst)) (Q.run (xs.map Prod.snd)) :=
  congrArg Prod.snd (runFrom_par P Q P.init Q.init xs)

@[simp] theorem run_par_fst (P : Mealy σ₁ α₁ β₁) (Q : Mealy σ₂ α₂ β₂) (xs : List (α₁ × α₂)) :
    ((P.par Q).run xs).map Prod.fst = P.run (xs.map Prod.fst) := by
  rw [run_par, List.map_fst_zip]
  simp

@[simp] theorem run_par_snd (P : Mealy σ₁ α₁ β₁) (Q : Mealy σ₂ α₂ β₂) (xs : List (α₁ × α₂)) :
    ((P.par Q).run xs).map Prod.snd = Q.run (xs.map Prod.snd) := by
  rw [run_par, List.map_snd_zip]
  simp

/-! ## State equivalence and category laws -/

/-- An explicit state-space isomorphism between two programs with the same input and output
alphabets, preserving initialization and every transition. -/
structure StateEquiv (P : Mealy σ₁ α β) (Q : Mealy σ₂ α β) where
  equiv : σ₁ ≃ σ₂
  map_init : equiv P.init = Q.init
  map_step : ∀ s a, equiv (P.step s a).1 = (Q.step (equiv s) a).1 ∧ (P.step s a).2 = (Q.step (equiv s) a).2

theorem StateEquiv.runFrom_eq {P : Mealy σ₁ α β} {Q : Mealy σ₂ α β} (e : StateEquiv P Q)
    (s : σ₁) (xs : List α) :
    e.equiv (P.runFrom s xs).1 = (Q.runFrom (e.equiv s) xs).1 ∧
      (P.runFrom s xs).2 = (Q.runFrom (e.equiv s) xs).2 := by
  induction xs generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons a as ih =>
    obtain ⟨hs, hb⟩ := e.map_step s a
    obtain ⟨hs', hbs⟩ := ih (P.step s a).1
    rw [hs] at hs' hbs
    exact ⟨hs', congrArg₂ List.cons hb hbs⟩

/-- State-equivalent programs have identical input-output behavior on every finite history. -/
theorem StateEquiv.run_eq {P : Mealy σ₁ α β} {Q : Mealy σ₂ α β} (e : StateEquiv P Q)
    (xs : List α) : P.run xs = Q.run xs := by
  unfold run
  rw [← e.map_init]
  exact (e.runFrom_eq P.init xs).2

/-- Sequential composition is associative up to state equivalence `Equiv.prodAssoc`. -/
def compAssocEquiv (P : Mealy σ₁ α β) (Q : Mealy σ₂ β γ) (R : Mealy σ₃ γ δ) :
    StateEquiv ((P.comp Q).comp R) (P.comp (Q.comp R)) where
  equiv := Equiv.prodAssoc σ₁ σ₂ σ₃
  map_init := rfl
  map_step _ _ := ⟨rfl, rfl⟩

/-- Left identity up to state equivalence `Equiv.punitProd`. -/
def idCompEquiv (P : Mealy σ α β) : StateEquiv ((Mealy.id.{u} α).comp P) P where
  equiv := Equiv.punitProd σ
  map_init := rfl
  map_step _ _ := ⟨rfl, rfl⟩

/-- Right identity up to state equivalence `Equiv.prodPUnit`. -/
def compIdEquiv (P : Mealy σ α β) : StateEquiv (P.comp (Mealy.id.{u} β)) P where
  equiv := Equiv.prodPUnit σ
  map_init := rfl
  map_step _ _ := ⟨rfl, rfl⟩

theorem run_comp_assoc (P : Mealy σ₁ α β) (Q : Mealy σ₂ β γ) (R : Mealy σ₃ γ δ) (xs : List α) :
    ((P.comp Q).comp R).run xs = (P.comp (Q.comp R)).run xs :=
  (compAssocEquiv P Q R).run_eq xs

theorem run_id_comp (P : Mealy σ α β) (xs : List α) : ((Mealy.id.{u} α).comp P).run xs = P.run xs :=
  (idCompEquiv P).run_eq xs

theorem run_comp_id (P : Mealy σ α β) (xs : List α) : (P.comp (Mealy.id.{u} β)).run xs = P.run xs :=
  (compIdEquiv P).run_eq xs

/-! ## Reversibility and intrinsic metatime arrow -/

/-- **Reversible program**: for every input `a`, the step map `s ↦ step s a` is injective on
`(next state, output)`. Knowing the input, the resulting state, and the emitted output
uniquely determines the previous state. -/
def Reversible (P : Mealy σ α β) : Prop :=
  ∀ a : α, Function.Injective (fun s : σ => P.step s a)

/-- Stronger reversibility: for every input `a`, the state transition alone is injective. -/
def StateReversible (P : Mealy σ α β) : Prop :=
  ∀ a : α, Function.Injective (fun s : σ => (P.step s a).1)

/-- Joint reversibility: `step` is injective on `(state, input)` jointly. -/
def JointlyReversible (P : Mealy σ α β) : Prop :=
  Function.Injective (fun p : σ × α => P.step p.1 p.2)

theorem StateReversible.reversible {P : Mealy σ α β} (h : P.StateReversible) : P.Reversible :=
  fun a _ _ heq => h a (congrArg Prod.fst heq)

theorem JointlyReversible.reversible {P : Mealy σ α β} (h : P.JointlyReversible) : P.Reversible :=
  fun a s₁ s₂ heq => congrArg Prod.fst (h (a₁ := (s₁, a)) (a₂ := (s₂, a)) heq)

theorem stateReversible_id (α : Type v) : (Mealy.id.{u} α).StateReversible :=
  fun _ _ _ h => h

theorem reversible_id (α : Type v) : (Mealy.id.{u} α).Reversible :=
  (stateReversible_id α).reversible

theorem Reversible.par {P : Mealy σ₁ α₁ β₁} {Q : Mealy σ₂ α₂ β₂}
    (hP : P.Reversible) (hQ : Q.Reversible) : (P.par Q).Reversible := by
  intro ⟨a₁, a₂⟩ ⟨s₁, s₂⟩ ⟨t₁, t₂⟩ h
  simp only [Mealy.par, Prod.mk.injEq] at h
  exact Prod.ext
    (hP a₁ (Prod.ext h.1.1 h.2.1))
    (hQ a₂ (Prod.ext h.1.2 h.2.2))

theorem StateReversible.par {P : Mealy σ₁ α₁ β₁} {Q : Mealy σ₂ α₂ β₂}
    (hP : P.StateReversible) (hQ : Q.StateReversible) : (P.par Q).StateReversible := by
  intro ⟨a₁, a₂⟩ ⟨s₁, s₂⟩ ⟨t₁, t₂⟩ h
  simp only [Mealy.par, Prod.mk.injEq] at h
  exact Prod.ext (hP a₁ h.1) (hQ a₂ h.2)

theorem StateReversible.comp {P : Mealy σ₁ α β} {Q : Mealy σ₂ β γ}
    (hP : P.StateReversible) (hQ : Q.StateReversible) : (P.comp Q).StateReversible := by
  intro a ⟨s₁, s₂⟩ ⟨t₁, t₂⟩ h
  simp only [Mealy.comp, Prod.mk.injEq] at h
  have hs₁ : s₁ = t₁ := hP a h.1
  subst hs₁
  exact Prod.ext rfl (hQ (P.step s₁ a).2 h.2)

theorem Reversible.comp_of_stateReversible {P : Mealy σ₁ α β} {Q : Mealy σ₂ β γ}
    (hP : P.StateReversible) (hQ : Q.Reversible) : (P.comp Q).Reversible := by
  intro a ⟨s₁, s₂⟩ ⟨t₁, t₂⟩ h
  simp only [Mealy.comp, Prod.mk.injEq] at h
  have hs₁ : s₁ = t₁ := hP a h.1.1
  subst hs₁
  exact Prod.ext rfl (hQ (P.step s₁ a).2 (Prod.ext h.1.2 h.2))

theorem Reversible.comp_of_jointlyReversible {P : Mealy σ₁ α β} {Q : Mealy σ₂ β γ}
    (hP : P.Reversible) (hQ : Q.JointlyReversible) : (P.comp Q).Reversible := by
  intro a ⟨s₁, s₂⟩ ⟨t₁, t₂⟩ h
  simp only [Mealy.comp, Prod.mk.injEq] at h
  have hq : (s₂, (P.step s₁ a).2) = (t₂, (P.step t₁ a).2) :=
    hQ (a₁ := (s₂, (P.step s₁ a).2)) (a₂ := (t₂, (P.step t₁ a).2)) (Prod.ext h.1.2 h.2)
  have hs₂ : s₂ = t₂ := (Prod.mk.inj hq).1
  have hb : (P.step s₁ a).2 = (P.step t₁ a).2 := (Prod.mk.inj hq).2
  exact Prod.ext (hP a (Prod.ext h.1.1 hb)) hs₂

/-- A state-reversible program driven by a fixed input `a` is an injective whole in the sense
of `Metatime.InjectiveWhole`. -/
def toInjectiveWhole {P : Mealy σ α β} (hP : P.StateReversible) (a : α) :
    Unification.Metatime.InjectiveWhole σ where
  T s := (P.step s a).1
  injective := hP a

/-- Structural embedding: lifting any reversible program `P` (at a fixed input `a`) to
prepend its output onto a history list on `σ × List β` gives an injective whole whose
empty-history state `(P.init, [])` has no predecessor (a structural consequence of
`List.cons` never producing `[]`, independent of `P`'s transition dynamics). -/
def historyLift {P : Mealy σ α β} (hP : P.Reversible) (a : α) :
    Unification.Metatime.InjectiveWhole (σ × List β) where
  T x := let p := P.step x.1 a; (p.1, p.2 :: x.2)
  injective := by
    rintro ⟨s₁, h₁⟩ ⟨s₂, h₂⟩ heq
    simp only [Prod.mk.injEq, List.cons.injEq] at heq
    exact Prod.ext (hP a (Prod.ext heq.1 heq.2.1)) heq.2.2

/-- Structural forward-arrow witness for `historyLift`: `(P.init, [])` has no predecessor
under `List.cons`. -/
theorem Reversible.historyLift_hasForwardArrow {P : Mealy σ α β} (hP : P.Reversible) (a : α) :
    (P.historyLift hP a).HasIntrinsicForwardArrow := by
  intro hsurj
  obtain ⟨⟨s, hist⟩, heq⟩ := hsurj (P.init, [])
  simp [historyLift] at heq

end Mealy

/-! ## The category of alphabets and stateful programs -/

/-- Objects of the program category: input/output alphabets (types at universe `u`). Wrapped
so the `Category` instance does not collide with Mathlib's `Category (Type u)`. -/
structure Alphabet : Type (u + 1) where
  carrier : Type u

/-- Existentially packaged stateful program between two alphabets at universe `u`. -/
structure AnyMealy (α β : Type u) : Type (u + 1) where
  State : Type u
  prog : Mealy State α β

namespace AnyMealy

/-- Observational equivalence of two programs: identical output histories on every finite
input history. -/
def SameRun {α β : Type u} (P Q : AnyMealy α β) : Prop :=
  ∀ xs : List α, P.prog.run xs = Q.prog.run xs

instance setoid (α β : Type u) : Setoid (AnyMealy α β) where
  r := SameRun
  iseqv :=
    { refl := fun _ _ => rfl
      symm := fun h xs => (h xs).symm
      trans := fun h₁ h₂ xs => (h₁ xs).trans (h₂ xs) }

def id (α : Type u) : AnyMealy α α := ⟨PUnit.{u + 1}, Mealy.id α⟩

def ofFn {α β : Type u} (f : α → β) : AnyMealy α β := ⟨PUnit.{u + 1}, Mealy.ofFn f⟩

def comp {α β γ : Type u} (P : AnyMealy α β) (Q : AnyMealy β γ) : AnyMealy α γ :=
  ⟨P.State × Q.State, P.prog.comp Q.prog⟩

end AnyMealy

/-- Morphisms in `Alphabet`: stateful programs modulo observational equivalence on all
finite histories. -/
abbrev ProgHom (A B : Alphabet.{u}) : Type (u + 1) :=
  Quotient (AnyMealy.setoid A.carrier B.carrier)

namespace ProgHom

/-- Present a concrete `Mealy` machine as a morphism in `Alphabet`. -/
def mk {A B : Alphabet.{u}} {σ : Type u} (P : Mealy σ A.carrier B.carrier) : ProgHom A B :=
  Quotient.mk' ⟨σ, P⟩

/-- Embed a pure function (memoryless equation) as a morphism in `Alphabet`. -/
def ofFn {A B : Alphabet.{u}} (f : A.carrier → B.carrier) : ProgHom A B :=
  Quotient.mk' (AnyMealy.ofFn f)

/-- Evaluate a morphism on a finite input history. -/
def run {A B : Alphabet.{u}} (φ : ProgHom A B) (xs : List A.carrier) : List B.carrier :=
  Quotient.liftOn φ (fun P => P.prog.run xs) (fun _ _ h => h xs)

@[simp] theorem run_mk {A B : Alphabet.{u}} {σ : Type u} (P : Mealy σ A.carrier B.carrier)
    (xs : List A.carrier) : (mk P).run xs = P.run xs := rfl

@[simp] theorem run_ofFn {A B : Alphabet.{u}} (f : A.carrier → B.carrier) (xs : List A.carrier) :
    (ofFn f).run xs = xs.map f := Mealy.run_ofFn f xs

/-- Sequential composition on morphisms. -/
def comp {A B C : Alphabet.{u}} (φ : ProgHom A B) (ψ : ProgHom B C) : ProgHom A C :=
  Quotient.liftOn₂ φ ψ (fun P Q => Quotient.mk' (AnyMealy.comp P Q)) fun P₁ Q₁ P₂ Q₂ hP hQ =>
    Quotient.sound fun xs => by
      change (P₁.prog.comp Q₁.prog).run xs = (P₂.prog.comp Q₂.prog).run xs
      rw [Mealy.run_comp, Mealy.run_comp, hP xs, hQ]

@[simp] theorem comp_mk {A B C : Alphabet.{u}} {σ₁ σ₂ : Type u}
    (P : Mealy σ₁ A.carrier B.carrier) (Q : Mealy σ₂ B.carrier C.carrier) :
    comp (mk P) (mk Q) = mk (P.comp Q) := rfl

end ProgHom

/-- **THEOREM (Category of stateful programs).** Alphabets and stateful programs modulo
observational equivalence form a category under sequential composition. -/
instance instCategoryAlphabet : CategoryTheory.Category.{u + 1, u + 1} Alphabet.{u} where
  Hom A B := ProgHom A B
  id A := Quotient.mk' (AnyMealy.id A.carrier)
  comp φ ψ := ProgHom.comp φ ψ
  id_comp φ := Quotient.inductionOn φ fun P => Quotient.sound fun xs => Mealy.run_id_comp P.prog xs
  comp_id φ := Quotient.inductionOn φ fun P => Quotient.sound fun xs => Mealy.run_comp_id P.prog xs
  assoc φ ψ χ := Quotient.inductionOn₃ φ ψ χ fun P Q R =>
    Quotient.sound fun xs => Mealy.run_comp_assoc P.prog Q.prog R.prog xs

open CategoryTheory in
/-- `ProgHom.ofFn` preserves identity morphisms: `ofFn id = 𝟙 A`. -/
theorem ProgHom.ofFn_id (A : Alphabet.{u}) :
    ProgHom.ofFn (A := A) (B := A) (fun a => a) = 𝟙 A :=
  Quotient.sound fun xs => by
    change (Mealy.ofFn (fun a : A.carrier => a)).run xs = (Mealy.id A.carrier).run xs
    simp

open CategoryTheory in
/-- `ProgHom.ofFn` preserves composition: `ofFn (g ∘ f) = ofFn f ≫ ofFn g`. -/
theorem ProgHom.ofFn_comp {A B C : Alphabet.{u}} (f : A.carrier → B.carrier)
    (g : B.carrier → C.carrier) :
    ProgHom.ofFn (A := A) (B := C) (g ∘ f) =
      CategoryTheory.CategoryStruct.comp (X := A) (Y := B) (Z := C)
        (ProgHom.ofFn (A := A) (B := B) f) (ProgHom.ofFn (A := B) (B := C) g) :=
  Quotient.sound fun xs => by
    change (Mealy.ofFn (g ∘ f)).run xs = ((Mealy.ofFn f).comp (Mealy.ofFn g)).run xs
    simp [List.map_map]

/-- Pure functions embed faithfully into the category of programs. -/
theorem ProgHom.ofFn_injective {A B : Alphabet.{u}} :
    Function.Injective (ProgHom.ofFn (A := A) (B := B)) := by
  intro f g h
  funext a
  have hrun : (ofFn f).run [a] = (ofFn g).run [a] := congrArg (fun φ => φ.run [a]) h
  simpa using hrun

/-! ## Inhabitation witness -/

/-- Concrete reversible two-state witness (parity toggle): `step s a = (xor s a, xor s a)`. -/
def toggleExample : Mealy Bool Bool Bool where
  init := false
  step s a := (xor s a, xor s a)

theorem toggleExample_stateReversible : toggleExample.StateReversible := by
  intro a s₁ s₂ h
  cases a <;> cases s₁ <;> cases s₂ <;> simp [toggleExample] at h ⊢

theorem toggleExample_reversible : toggleExample.Reversible :=
  toggleExample_stateReversible.reversible

example : toggleExample.run [true, true] = [true, false] := rfl

example : (toggleExample.historyLift toggleExample_reversible true).HasIntrinsicForwardArrow :=
  toggleExample_reversible.historyLift_hasForwardArrow true

end Unification.Program

#print axioms Unification.Program.Mealy.StateEquiv.run_eq
#print axioms Unification.Program.Mealy.run_comp_assoc
#print axioms Unification.Program.Mealy.Reversible.comp_of_stateReversible
#print axioms Unification.Program.Mealy.Reversible.comp_of_jointlyReversible
#print axioms Unification.Program.Mealy.Reversible.historyLift_hasForwardArrow
#print axioms Unification.Program.instCategoryAlphabet
#print axioms Unification.Program.ProgHom.ofFn_id
#print axioms Unification.Program.ProgHom.ofFn_comp
#print axioms Unification.Program.ProgHom.ofFn_injective
