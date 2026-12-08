import Unification.Rewriting.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Log
import Mathlib.Data.Set.Card
import Mathlib.SetTheory.Cardinal.Continuum

/-!
# Target B: Continuum Many Causal Trees and Divergent Growth Dimensions from One Log

Formalizes the string substitution system `{A → AA, B → BB, A → B, B → A}` starting from
`A` with one split then one flip per round (Codex #10; Wolfram 2020 §4.5 pp. 163–171,
§5.1 pp. 202–204, §5.7–5.8 pp. 229–234, §5.11 pp. 242–245).

What the log records vs discards:
- **Recorded**: at each step `t`, the operation kind (`split` vs `flip`) and the resulting
  string length (`t / 2 + 2`).
- **Discarded**: the token position `pos t` at which the rule is applied. (Retaining exact
  token positions uniquely determines the history and collapses ambiguity to 1 tree.)

Main declarations:
- `SplitFlipHistory.step_valid`: every step of every `SplitFlipHistory` is a genuine
  `Step splitFlipSys` rewrite step.
- `SplitFlipHistory.log_eq`: all `SplitFlipHistory` instances share the exact same
  split/flip-and-length log.
- `card_orderedCausalTrees_eq_continuum`: there are **exactly** `𝔠 = 2^ℵ₀` ordered causal
  trees up to rooted isomorphism preserving split-child order among fair histories with
  this log.
- `card_unorderedCausalTrees_eq_continuum`: there are **exactly** `𝔠 = 2^ℵ₀` causal trees
  even up to **unordered** rooted tree isomorphism (Wolfram's causal graph isomorphism).
- `quadHistory_ballSize_exact` / `quadHistory_ballSize_theta_sq`: explicit fair history
  `quadHistory` whose rooted causal ball has exact volume
  `V_r(0) = (r + 1) * (r + 2) / 2 = Θ(r²)`.
- `expHistory_ballSize_ge_pow`: explicit fair history `expHistory` whose rooted causal
  ball satisfies `V_r(0) ≥ 2^r ≥ 2^(r / 2)` for every `r : ℕ`.
-/

namespace Unification.Rewriting.ContinuumAmbiguity

open Unification.Rewriting
open scoped Cardinal

/-- Two-letter alphabet `{A, B}`. -/
inductive Letter where
  | A
  | B
  deriving DecidableEq, Repr

/-- Flip `A ↔ B`. -/
def flipLetter : Letter → Letter
  | .A => .B
  | .B => .A

/-- The four-rule string substitution system `{A → AA, B → BB, A → B, B → A}`. -/
def splitFlipSys : List (Rule Letter) :=
  [⟨[.A], [.A, .A]⟩, ⟨[.B], [.B, .B]⟩, ⟨[.A], [.B]⟩, ⟨[.B], [.A]⟩]

/-- Operation kind recorded by the log. -/
inductive OpKind where
  | split
  | flip
  deriving DecidableEq, Repr

/-- A live token carrying its symbol, producing event (`none` for initial `A`), and
split-child order slot (`false` = left child of a split or sole child of a flip;
`true` = right child of a split). -/
structure SFTok where
  val : Letter
  producer : Option Nat
  slot : Bool
  deriving DecidableEq, Repr

/-- One step of split-then-flip execution at step `t` and position `p`. -/
def sfStep (t p : Nat) (ts : List SFTok) : List SFTok :=
  match ts[p]? with
  | none => ts
  | some tok =>
    if t % 2 = 0 then
      ts.take p ++ [⟨tok.val, some t, false⟩, ⟨tok.val, some t, true⟩] ++ ts.drop (p + 1)
    else
      ts.take p ++ [⟨flipLetter tok.val, some t, false⟩] ++ ts.drop (p + 1)

/-- Expected token-list length at step `t`: `n + 1` at `t = 2n`, `n + 2` at `t = 2n + 1`. -/
abbrev expectedLen (t : Nat) : Nat := t / 2 + 1 + t % 2

/-- An infinite history from `A` performing one split (even steps) then one flip (odd steps)
per round, specified by its token-position schedule `pos : ℕ → ℕ`. -/
structure SplitFlipHistory where
  pos : Nat → Nat
  pos_lt : ∀ t, pos t < expectedLen t

/-- Helper: element lookup after replacing index `p` by `[x, y]`. -/
private lemma getElem_replace_two {α : Type*} (l : List α) (p : Nat) (hp : p < l.length)
    (x y : α) (i : Nat) (hi : i < (l.take p ++ [x, y] ++ l.drop (p + 1)).length) :
    (l.take p ++ [x, y] ++ l.drop (p + 1))[i]'hi =
      if h1 : i < p then l[i]'(by omega)
      else if i = p then x
      else if i = p + 1 then y
      else l[i - 1]'(by
        simp only [List.length_append, List.length_cons, List.length_nil,
          List.length_take, List.length_drop] at hi
        omega) := by
  have htake : (l.take p).length = p := List.length_take_of_le (Nat.le_of_lt hp)
  have hpref : (l.take p ++ [x, y]).length = p + 2 := by simp [htake]
  by_cases h1 : i < p
  · simp only [h1, ↓reduceDIte]
    rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
    exact List.getElem_take
  · simp only [h1, ↓reduceDIte]
    by_cases h2 : i = p
    · subst h2
      simp only [↓reduceIte]
      rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
      simp [htake]
    · simp only [h2, ↓reduceIte]
      by_cases h3 : i = p + 1
      · subst h3
        simp only [↓reduceIte]
        rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
        simp [htake]
      · simp only [h3, ↓reduceIte]
        rw [List.getElem_append_right (by omega), List.getElem_drop]
        congr 1; omega

/-- Helper: element lookup after replacing index `p` by `[x]`. -/
private lemma getElem_replace_one {α : Type*} (l : List α) (p : Nat) (hp : p < l.length)
    (x : α) (i : Nat) (hi : i < (l.take p ++ [x] ++ l.drop (p + 1)).length) :
    (l.take p ++ [x] ++ l.drop (p + 1))[i]'hi =
      if h1 : i < p then l[i]'(by omega)
      else if i = p then x
      else l[i]'(by
        simp only [List.length_append, List.length_cons, List.length_nil,
          List.length_take, List.length_drop] at hi
        omega) := by
  have htake : (l.take p).length = p := List.length_take_of_le (Nat.le_of_lt hp)
  have hpref : (l.take p ++ [x]).length = p + 1 := by simp [htake]
  by_cases h1 : i < p
  · simp only [h1, ↓reduceDIte]
    rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
    exact List.getElem_take
  · simp only [h1, ↓reduceDIte]
    by_cases h2 : i = p
    · subst h2
      simp only [↓reduceIte]
      rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
      simp [htake]
    · simp only [h2, ↓reduceIte]
      rw [List.getElem_append_right (by omega), List.getElem_drop]
      congr 1; omega

namespace SplitFlipHistory

/-- Token state before step `t`. -/
def state (H : SplitFlipHistory) : Nat → List SFTok
  | 0 => [⟨.A, none, false⟩]
  | t + 1 => sfStep t (H.pos t) (H.state t)

/-- Underlying word before step `t`. -/
def word (H : SplitFlipHistory) (t : Nat) : List Letter :=
  (H.state t).map SFTok.val

lemma state_length (H : SplitFlipHistory) : ∀ t, (H.state t).length = expectedLen t
  | 0 => rfl
  | t + 1 => by
    have ih := H.state_length t
    have hlt : H.pos t < (H.state t).length := ih ▸ H.pos_lt t
    simp only [state, sfStep, List.getElem?_eq_getElem hlt]
    by_cases he : t % 2 = 0
    · simp only [he, ↓reduceIte, List.length_append, List.length_cons, List.length_nil,
        List.length_take, List.length_drop, expectedLen] at ih hlt ⊢
      omega
    · simp only [he, ↓reduceIte, List.length_append, List.length_cons, List.length_nil,
        List.length_take, List.length_drop, expectedLen] at ih hlt ⊢
      omega

lemma word_length (H : SplitFlipHistory) (t : Nat) : (H.word t).length = expectedLen t := by
  simp [word, state_length]

/-- Clean element-lookup lemma after a split step `2 * m` (produces `state (2 * m + 1)`). -/
lemma state_split_getElem (H : SplitFlipHistory) (m i : Nat)
    (hi : i < (H.state (2 * m + 1)).length) :
    let p := H.pos (2 * m)
    let hp : p < (H.state (2 * m)).length := (H.state_length (2 * m)) ▸ H.pos_lt (2 * m)
    let tok := (H.state (2 * m))[p]'hp
    (H.state (2 * m + 1))[i]'hi =
      if h1 : i < p then (H.state (2 * m))[i]'(by omega)
      else if i = p then ⟨tok.val, some (2 * m), false⟩
      else if i = p + 1 then ⟨tok.val, some (2 * m), true⟩
      else (H.state (2 * m))[i - 1]'(by
        have h1' := H.state_length (2 * m)
        have h2' := H.state_length (2 * m + 1)
        simp [expectedLen] at h1' h2'
        omega) := by
  intro p hp tok
  have hmod : (2 * m) % 2 = 0 := by omega
  have hst : H.state (2 * m + 1) =
      (H.state (2 * m)).take p ++
      [⟨tok.val, some (2 * m), false⟩, ⟨tok.val, some (2 * m), true⟩] ++
      (H.state (2 * m)).drop (p + 1) := by
    simp [state, sfStep, List.getElem?_eq_getElem hp, hmod, p, tok]
  have hi' : i < ((H.state (2 * m)).take p ++
      [SFTok.mk tok.val (some (2 * m)) false, SFTok.mk tok.val (some (2 * m)) true] ++
      (H.state (2 * m)).drop (p + 1)).length := hst ▸ hi
  have hrew : (H.state (2 * m + 1))[i]'hi =
      ((H.state (2 * m)).take p ++
      [SFTok.mk tok.val (some (2 * m)) false, SFTok.mk tok.val (some (2 * m)) true] ++
      (H.state (2 * m)).drop (p + 1))[i]'hi' := by
    simp [hst]
  rw [hrew]
  exact getElem_replace_two (H.state (2 * m)) p hp
    (SFTok.mk tok.val (some (2 * m)) false) (SFTok.mk tok.val (some (2 * m)) true) i hi'

/-- Clean element-lookup lemma after a flip step `2 * m + 1` (produces `state (2 * (m + 1))`). -/
lemma state_flip_getElem (H : SplitFlipHistory) (m i : Nat)
    (hi : i < (H.state (2 * (m + 1))).length) :
    let p := H.pos (2 * m + 1)
    let hp : p < (H.state (2 * m + 1)).length := (H.state_length (2 * m + 1)) ▸ H.pos_lt (2 * m + 1)
    let tok := (H.state (2 * m + 1))[p]'hp
    (H.state (2 * (m + 1)))[i]'hi =
      if h1 : i < p then (H.state (2 * m + 1))[i]'(by omega)
      else if i = p then ⟨flipLetter tok.val, some (2 * m + 1), false⟩
      else (H.state (2 * m + 1))[i]'(by
        have h1' := H.state_length (2 * m + 1)
        have h2' := H.state_length (2 * (m + 1))
        simp [expectedLen] at h1' h2'
        omega) := by
  intro p hp tok
  have hmod : ¬ ((2 * m + 1) % 2 = 0) := by omega
  have h2m2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
  have hst : H.state (2 * (m + 1)) =
      (H.state (2 * m + 1)).take p ++
      [⟨flipLetter tok.val, some (2 * m + 1), false⟩] ++
      (H.state (2 * m + 1)).drop (p + 1) := by
    rw [h2m2, state]
    simp [sfStep, List.getElem?_eq_getElem hp, hmod, p, tok]
  have hi' : i < ((H.state (2 * m + 1)).take p ++
      [SFTok.mk (flipLetter tok.val) (some (2 * m + 1)) false] ++
      (H.state (2 * m + 1)).drop (p + 1)).length := hst ▸ hi
  have hrew : (H.state (2 * (m + 1)))[i]'hi =
      ((H.state (2 * m + 1)).take p ++
      [SFTok.mk (flipLetter tok.val) (some (2 * m + 1)) false] ++
      (H.state (2 * m + 1)).drop (p + 1))[i]'hi' := by
    simp [hst]
  rw [hrew]
  exact getElem_replace_one (H.state (2 * m + 1)) p hp
    (SFTok.mk (flipLetter tok.val) (some (2 * m + 1)) false) i hi'

/-- Every step of every `SplitFlipHistory` is a valid `Step splitFlipSys` rewrite. -/
theorem step_valid (H : SplitFlipHistory) (t : Nat) :
    Step splitFlipSys (H.word t) (H.word (t + 1)) := by
  have hlt : H.pos t < (H.state t).length := (H.state_length t) ▸ H.pos_lt t
  set tok := (H.state t)[H.pos t]'hlt
  have hsplit : H.state t = (H.state t).take (H.pos t) ++ [tok] ++ (H.state t).drop (H.pos t + 1) := by
    have h1 := (List.take_append_drop (H.pos t) (H.state t)).symm
    have h2 : (H.state t).drop (H.pos t) = tok :: (H.state t).drop (H.pos t + 1) := by
      rw [List.drop_eq_getElem_cons hlt]
    rw [h2] at h1
    simpa [List.append_assoc] using h1
  have hword_t : H.word t =
      ((H.state t).take (H.pos t)).map SFTok.val ++ [tok.val] ++
      ((H.state t).drop (H.pos t + 1)).map SFTok.val := by
    unfold word
    conv_lhs => rw [hsplit]
    simp [List.map_append]
  have hnext : H.state (t + 1) =
      if t % 2 = 0 then
        (H.state t).take (H.pos t) ++ [⟨tok.val, some t, false⟩, ⟨tok.val, some t, true⟩] ++
          (H.state t).drop (H.pos t + 1)
      else
        (H.state t).take (H.pos t) ++ [⟨flipLetter tok.val, some t, false⟩] ++
          (H.state t).drop (H.pos t + 1) := by
    simp [state, sfStep, List.getElem?_eq_getElem hlt, tok]
  rw [hword_t]
  unfold word
  rw [hnext]
  by_cases he : t % 2 = 0
  · simp only [he, ↓reduceIte, List.map_append, List.map_cons, List.map_nil]
    cases hval : tok.val with
    | A =>
      exact Step.mk (r := ⟨[Letter.A], [Letter.A, Letter.A]⟩) (by simp [splitFlipSys]) _ _
    | B =>
      exact Step.mk (r := ⟨[Letter.B], [Letter.B, Letter.B]⟩) (by simp [splitFlipSys]) _ _
  · simp only [he, ↓reduceIte, List.map_append, List.map_cons, List.map_nil]
    cases hval : tok.val with
    | A =>
      exact Step.mk (r := ⟨[Letter.A], [Letter.B]⟩) (by simp [splitFlipSys]) _ _
    | B =>
      exact Step.mk (r := ⟨[Letter.B], [Letter.A]⟩) (by simp [splitFlipSys]) _ _

/-- The split/flip-and-length log at step `t`: `(opKind, resulting word length)`.
Note: this log discards `H.pos t`. -/
def stepLog (H : SplitFlipHistory) (t : Nat) : OpKind × Nat :=
  (if t % 2 = 0 then .split else .flip, (H.word (t + 1)).length)

/-- All `SplitFlipHistory` instances produce the exact same split/flip-and-length log. -/
theorem log_eq (H₁ H₂ : SplitFlipHistory) : H₁.stepLog = H₂.stepLog := by
  funext t
  simp [stepLog, word_length]

/-- The token consumed by event `t`. -/
def consumed (H : SplitFlipHistory) (t : Nat) : SFTok :=
  (H.state t)[H.pos t]'(by rw [H.state_length]; exact H.pos_lt t)

/-- Direct causal parent of event `t` (`none` for root event `0`, `some p` for `t ≥ 1`). -/
def parent (H : SplitFlipHistory) (t : Nat) : Option Nat :=
  (H.consumed t).producer

/-- Which child slot (`false` = left/sole, `true` = right) of its parent event `t` consumes. -/
def childSlot (H : SplitFlipHistory) (t : Nat) : Bool :=
  (H.consumed t).slot

lemma parent_zero (H : SplitFlipHistory) : H.parent 0 = none := by
  have h0 : H.pos 0 = 0 := by have := H.pos_lt 0; simp [expectedLen] at this; omega
  simp [parent, consumed, state, h0]

lemma state_producer_lt (H : SplitFlipHistory) :
    ∀ t, ∀ tok ∈ H.state t, ∀ p, tok.producer = some p → p < t
  | 0, tok, htok, p, hp => by
    simp only [state, List.mem_singleton] at htok
    subst htok; simp at hp
  | t + 1, tok, htok, p, hp => by
    have ih := H.state_producer_lt t
    have hlt : H.pos t < (H.state t).length := (H.state_length t) ▸ H.pos_lt t
    simp only [state, sfStep, List.getElem?_eq_getElem hlt] at htok
    by_cases he : t % 2 = 0
    · simp only [he, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at htok
      rcases htok with (h1 | (rfl | rfl)) | h2
      · exact Nat.lt_succ_of_lt (ih tok (List.mem_of_mem_take h1) p hp)
      · simp at hp; omega
      · simp at hp; omega
      · exact Nat.lt_succ_of_lt (ih tok (List.mem_of_mem_drop h2) p hp)
    · simp only [he, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at htok
      rcases htok with (h1 | rfl) | h2
      · exact Nat.lt_succ_of_lt (ih tok (List.mem_of_mem_take h1) p hp)
      · simp at hp; omega
      · exact Nat.lt_succ_of_lt (ih tok (List.mem_of_mem_drop h2) p hp)

lemma parent_lt (H : SplitFlipHistory) {t p : Nat} (h : H.parent t = some p) : p < t :=
  H.state_producer_lt t (H.consumed t) (List.getElem_mem _) p h

/-- Fairness: every produced token occurrence is eventually consumed. -/
def IsFair (H : SplitFlipHistory) : Prop :=
  (∀ e, e % 2 = 0 →
    (∃ t, H.parent t = some e ∧ H.childSlot t = false) ∧
    (∃ t, H.parent t = some e ∧ H.childSlot t = true)) ∧
  (∀ e, e % 2 = 1 →
    ∃ t, H.parent t = some e ∧ H.childSlot t = false)

/-- Depth (undirected tree distance from root event `0`) computed by strong recursion. -/
def depth (H : SplitFlipHistory) (t : Nat) : Nat :=
  match h : H.parent t with
  | none => 0
  | some p => H.depth p + 1
termination_by t
decreasing_by exact H.parent_lt h

lemma depth_zero (H : SplitFlipHistory) : H.depth 0 = 0 := by
  rw [depth.eq_def]
  split <;> simp_all [H.parent_zero]

lemma depth_of_parent (H : SplitFlipHistory) {t p : Nat} (h : H.parent t = some p) :
    H.depth t = H.depth p + 1 := by
  rw [depth.eq_def]
  split <;> simp_all

/-- The rooted causal ball of radius `r` centered at the root event `0` (Wolfram §4.5, p. 164). -/
def ball (H : SplitFlipHistory) (r : Nat) : Set Nat :=
  { e : Nat | H.depth e ≤ r }

/-- Volume `V_r(0)` of the rooted causal ball of radius `r`. -/
noncomputable def ballSize (H : SplitFlipHistory) (r : Nat) : Nat :=
  Set.ncard (H.ball r)

end SplitFlipHistory

/-! ### Unordered and ordered rooted causal tree isomorphisms -/

/-- Unordered rooted causal tree isomorphism (Wolfram §5.9 causal graph isomorphism). -/
structure RootedTreeIso (H₁ H₂ : SplitFlipHistory) where
  toEquiv : Nat ≃ Nat
  map_root : toEquiv 0 = 0
  map_parent : ∀ e p, H₁.parent e = some p ↔ H₂.parent (toEquiv e) = some (toEquiv p)

/-- Ordered rooted causal tree isomorphism (additionally preserving split-child order; Codex #10). -/
structure OrderedCausalTreeIso (H₁ H₂ : SplitFlipHistory) extends RootedTreeIso H₁ H₂ where
  map_slot : ∀ e, H₂.childSlot (toEquiv e) = H₁.childSlot e

/-- Fair histories sharing the split/flip-and-length log. -/
abbrev FairHistory := { H : SplitFlipHistory // H.IsFair }

/-- Setoid of unordered rooted causal tree isomorphism on fair histories. -/
def unorderedTreeSetoid : Setoid FairHistory where
  r H₁ H₂ := Nonempty (RootedTreeIso H₁.1 H₂.1)
  iseqv :=
    { refl := fun _ => ⟨⟨Equiv.refl Nat, rfl, fun _ _ => Iff.rfl⟩⟩
      symm := fun ⟨φ⟩ =>
        ⟨{ toEquiv := φ.toEquiv.symm
           map_root := by
             apply φ.toEquiv.injective
             rw [Equiv.apply_symm_apply, φ.map_root]
           map_parent := fun e p => by
             have h := φ.map_parent (φ.toEquiv.symm e) (φ.toEquiv.symm p)
             simpa using h.symm }⟩
      trans := fun ⟨φ⟩ ⟨ψ⟩ =>
        ⟨{ toEquiv := φ.toEquiv.trans ψ.toEquiv
           map_root := by simp [φ.map_root, ψ.map_root]
           map_parent := fun e p => (φ.map_parent e p).trans (ψ.map_parent _ _) }⟩ }

/-- Setoid of ordered rooted causal tree isomorphism on fair histories. -/
def orderedTreeSetoid : Setoid FairHistory where
  r H₁ H₂ := Nonempty (OrderedCausalTreeIso H₁.1 H₂.1)
  iseqv :=
    { refl := fun _ => ⟨⟨⟨Equiv.refl Nat, rfl, fun _ _ => Iff.rfl⟩, fun _ => rfl⟩⟩
      symm := fun ⟨φ⟩ =>
        ⟨{ toEquiv := φ.toEquiv.symm
           map_root := by
             apply φ.toEquiv.injective
             rw [Equiv.apply_symm_apply, φ.map_root]
           map_parent := fun e p => by
             have h := φ.map_parent (φ.toEquiv.symm e) (φ.toEquiv.symm p)
             simpa using h.symm
           map_slot := fun e => by
             have h := φ.map_slot (φ.toEquiv.symm e)
             simpa using h.symm }⟩
      trans := fun ⟨φ⟩ ⟨ψ⟩ =>
        ⟨{ toEquiv := φ.toEquiv.trans ψ.toEquiv
           map_root := by simp [φ.map_root, ψ.map_root]
           map_parent := fun e p => (φ.map_parent e p).trans (ψ.map_parent _ _)
           map_slot := fun e => by simp [ψ.map_slot, φ.map_slot] }⟩ }

/-- Quotient of fair histories by unordered rooted causal tree isomorphism. -/
abbrev UnorderedCausalTreeClass := Quotient unorderedTreeSetoid

/-- Quotient of fair histories by ordered rooted causal tree isomorphism. -/
abbrev OrderedCausalTreeClass := Quotient orderedTreeSetoid

/-! ### Construction 1: The spine-with-rays family `spineHistory b` (`b : ℕ → Bool`) -/

/-- Fair dovetailing ray selector for round `n` under bitstring `b : ℕ → Bool`.
- On odd round `n = 2k + 1`, selects ray `(Nat.unpair k).1 ≤ k < n + 1`.
- On even round `n = 2k` with `b k = false`, selects ray `0`.
- On even round `n = 2k` with `b k = true`, the flip acts on the spine (index `n + 1`). -/
def rayTarget (b : Nat → Bool) (n : Nat) : Nat :=
  if n % 2 = 1 then (Nat.unpair (n / 2)).1
  else if b (n / 2) = true then n + 1
  else 0

lemma rayTarget_lt (b : Nat → Bool) (n : Nat) : rayTarget b n < n + 2 := by
  unfold rayTarget
  by_cases h1 : n % 2 = 1
  · simp only [h1, ↓reduceIte]
    have hle := Nat.unpair_left_le (n / 2)
    omega
  · simp only [h1, ↓reduceIte]
    split_ifs <;> omega

/-- Position schedule for `spineHistory b`. -/
def spinePos (b : Nat → Bool) (t : Nat) : Nat :=
  if t % 2 = 0 then t / 2
  else rayTarget b (t / 2)

/-- The `b`-indexed spine-with-rays history. -/
def spineHistory (b : Nat → Bool) : SplitFlipHistory where
  pos := spinePos b
  pos_lt t := by
    unfold spinePos expectedLen
    by_cases he : t % 2 = 0
    · simp only [he, ↓reduceIte]; omega
    · simp only [he, ↓reduceIte]
      have h1 : t % 2 = 1 := by omega
      have := rayTarget_lt b (t / 2)
      omega

@[simp]
lemma spineHistory_pos_even (b : Nat → Bool) (m : Nat) :
    (spineHistory b).pos (2 * m) = m := by
  simp [spineHistory, spinePos]

@[simp]
lemma spineHistory_pos_odd (b : Nat → Bool) (m : Nat) :
    (spineHistory b).pos (2 * m + 1) = rayTarget b m := by
  have h1 : ¬ ((2 * m + 1) % 2 = 0) := by omega
  have h2 : (2 * m + 1) / 2 = m := by omega
  simp [spineHistory, spinePos, h1, h2]

/-- Whether round `n` flips the spine token in `spineHistory b`. -/
def isSpineFlip (b : Nat → Bool) (n : Nat) : Bool :=
  decide (n % 2 = 0 ∧ b (n / 2) = true)

lemma rayTarget_eq_spine_iff (b : Nat → Bool) (n : Nat) :
    rayTarget b n = n + 1 ↔ isSpineFlip b n = true := by
  unfold rayTarget isSpineFlip
  by_cases h1 : n % 2 = 1
  · simp only [h1, ↓reduceIte, decide_eq_true_eq]
    have hle := Nat.unpair_left_le (n / 2)
    omega
  · simp only [h1, ↓reduceIte, decide_eq_true_eq]
    have h0 : n % 2 = 0 := by omega
    by_cases hb : b (n / 2) = true
    · simp [hb, h0]
    · simp [hb, h0]

lemma rayTarget_le_n_of_not_spineFlip (b : Nat → Bool) {n : Nat}
    (h : isSpineFlip b n = false) : rayTarget b n ≤ n := by
  have hlt := rayTarget_lt b n
  have hne : rayTarget b n ≠ n + 1 := by
    intro heq
    have := (rayTarget_eq_spine_iff b n).mp heq
    rw [h] at this; exact absurd this (by decide)
  omega

/-- Clean lookup of `state (2 * m + 1)` in `spineHistory b`. -/
private lemma spineHistory_state_odd (b : Nat → Bool) (m i : Nat)
    (hi : i < ((spineHistory b).state (2 * m + 1)).length) :
    ((spineHistory b).state (2 * m + 1))[i]'hi =
      if hlt : i < m then ((spineHistory b).state (2 * m))[i]'(by
        have := (spineHistory b).state_length (2 * m); simp [expectedLen] at this; omega)
      else if i = m then
        ⟨(((spineHistory b).state (2 * m))[m]'(by
          have := (spineHistory b).state_length (2 * m); simp [expectedLen] at this; omega)).val,
         some (2 * m), false⟩
      else
        ⟨(((spineHistory b).state (2 * m))[m]'(by
          have := (spineHistory b).state_length (2 * m); simp [expectedLen] at this; omega)).val,
         some (2 * m), true⟩ := by
  have hlen1 : ((spineHistory b).state (2 * m + 1)).length = m + 2 := by
    rw [SplitFlipHistory.state_length]; simp [expectedLen]; omega
  have hsp := (spineHistory b).state_split_getElem m i hi
  simp only [spineHistory_pos_even] at hsp
  rw [hsp]
  by_cases h1 : i < m
  · simp [h1]
  · by_cases h2 : i = m
    · simp [h1, h2]
    · have h3 : i = m + 1 := by omega
      simp [h1, h2, h3]

/-- State characterization of `spineHistory b` at even steps `2 * n`. -/
private lemma spineHistory_state_at (b : Nat → Bool) :
    ∀ n : Nat,
      (∀ (hi : n < ((spineHistory b).state (2 * n)).length),
        let tok := ((spineHistory b).state (2 * n))[n]'hi
        (tok.producer, tok.slot) =
          match n with
          | 0 => (none, false)
          | m + 1 =>
            if isSpineFlip b m = true then (some (2 * m + 1), false)
            else (some (2 * m), true)) ∧
      (∀ (j : Nat) (hj : j < n) (hi : j < ((spineHistory b).state (2 * n)).length),
        let tok := ((spineHistory b).state (2 * n))[j]'hi
        tok.slot = false ∧
        (tok.producer = some (2 * j) ∨
          ∃ m, j ≤ m ∧ m < n ∧ rayTarget b m = j ∧ tok.producer = some (2 * m + 1))) := by
  intro n
  induction n with
  | zero =>
    constructor
    · intro hi; rfl
    · intro j hj; omega
  | succ m ih =>
    rcases ih with ⟨_, ih_ray⟩
    have hlen1 : ((spineHistory b).state (2 * m + 1)).length = m + 2 := by
      rw [SplitFlipHistory.state_length]; simp [expectedLen]; omega
    constructor
    · intro hi
      have hfl := (spineHistory b).state_flip_getElem m (m + 1) hi
      simp only [spineHistory_pos_odd] at hfl
      dsimp only
      rw [hfl]
      have hnotlt : ¬ (m + 1 < rayTarget b m) := by have := rayTarget_lt b m; omega
      simp only [hnotlt, ↓reduceDIte]
      by_cases hsf : isSpineFlip b m = true
      · have hrt_eq : rayTarget b m = m + 1 := (rayTarget_eq_spine_iff b m).mpr hsf
        simp [hsf, hrt_eq]
      · have hsf_f : isSpineFlip b m = false := Bool.eq_false_iff.mpr hsf
        have hrt_le : rayTarget b m ≤ m := rayTarget_le_n_of_not_spineFlip b hsf_f
        have hne : m + 1 ≠ rayTarget b m := by omega
        simp only [hne, hsf, ↓reduceIte]
        rw [spineHistory_state_odd b m (m + 1) (by omega)]
        simp
    · intro j hj hi
      have hfl := (spineHistory b).state_flip_getElem m j hi
      simp only [spineHistory_pos_odd] at hfl
      dsimp only
      rw [hfl]
      by_cases hjrt : j = rayTarget b m
      · have hnotlt : ¬ (j < rayTarget b m) := by omega
        rw [dif_neg hnotlt, if_pos hjrt]
        exact ⟨rfl, Or.inr ⟨m, by omega, by omega, hjrt.symm, rfl⟩⟩
      · have htok_eq :
            (if h1 : j < rayTarget b m then ((spineHistory b).state (2 * m + 1))[j]'(by omega)
             else if j = rayTarget b m then
               ⟨flipLetter ((((spineHistory b).state (2 * m + 1))[rayTarget b m]'(by
                 have := rayTarget_lt b m; omega)).val), some (2 * m + 1), false⟩
             else ((spineHistory b).state (2 * m + 1))[j]'(by omega)) =
            ((spineHistory b).state (2 * m + 1))[j]'(by omega) := by
          by_cases h1 : j < rayTarget b m <;> simp [h1, hjrt]
        rw [htok_eq, spineHistory_state_odd b m j (by omega)]
        by_cases hjm : j < m
        · simp only [hjm, ↓reduceDIte]
          rcases ih_ray j hjm (by rw [SplitFlipHistory.state_length]; simp [expectedLen]; omega) with
            ⟨hslot, hprod⟩
          refine ⟨hslot, ?_⟩
          rcases hprod with h0 | ⟨m', hm1, hm2, hrt, hp⟩
          · exact Or.inl h0
          · exact Or.inr ⟨m', hm1, by omega, hrt, hp⟩
        · have hj_eq : j = m := by omega
          subst hj_eq
          simp

/-- Exact parent and slot of every split event `2 * (m + 1)` in `spineHistory b`. -/
lemma spineHistory_parent_split (b : Nat → Bool) (m : Nat) :
    ((spineHistory b).parent (2 * (m + 1)), (spineHistory b).childSlot (2 * (m + 1))) =
      if isSpineFlip b m = true then (some (2 * m + 1), false)
      else (some (2 * m), true) := by
  have h := (spineHistory_state_at b (m + 1)).1
    (by rw [SplitFlipHistory.state_length]; simp [expectedLen])
  simpa [SplitFlipHistory.parent, SplitFlipHistory.childSlot, SplitFlipHistory.consumed] using h

/-- Parent & slot of a spine flip event `2 * m + 1` (when `isSpineFlip b m = true`). -/
lemma spineHistory_parent_spineFlip (b : Nat → Bool) {m : Nat} (hsf : isSpineFlip b m = true) :
    (spineHistory b).parent (2 * m + 1) = some (2 * m) ∧
    (spineHistory b).childSlot (2 * m + 1) = true := by
  have hrt : rayTarget b m = m + 1 := (rayTarget_eq_spine_iff b m).mpr hsf
  have h := spineHistory_state_odd b m (m + 1)
    (by rw [SplitFlipHistory.state_length]; simp [expectedLen]; omega)
  simp only [SplitFlipHistory.parent, SplitFlipHistory.childSlot, SplitFlipHistory.consumed,
    spineHistory_pos_odd, hrt]
  rw [h]
  simp

/-- Parent & slot of a ray flip event `2 * m + 1` (when `isSpineFlip b m = false`). -/
lemma spineHistory_parent_rayFlip (b : Nat → Bool) {m : Nat} (hsf : isSpineFlip b m = false) :
    (spineHistory b).childSlot (2 * m + 1) = false ∧
    ((spineHistory b).parent (2 * m + 1) = some (2 * rayTarget b m) ∨
      ∃ k, rayTarget b m ≤ k ∧ k < m ∧ rayTarget b k = rayTarget b m ∧
        (spineHistory b).parent (2 * m + 1) = some (2 * k + 1)) := by
  have hle : rayTarget b m ≤ m := rayTarget_le_n_of_not_spineFlip b hsf
  have h := spineHistory_state_odd b m (rayTarget b m)
    (by rw [SplitFlipHistory.state_length]; simp [expectedLen]; omega)
  simp only [SplitFlipHistory.parent, SplitFlipHistory.childSlot, SplitFlipHistory.consumed,
    spineHistory_pos_odd]
  rw [h]
  by_cases hlt : rayTarget b m < m
  · simp only [hlt, ↓reduceDIte]
    exact (spineHistory_state_at b m).2 (rayTarget b m) hlt
      (by rw [SplitFlipHistory.state_length]; simp [expectedLen]; omega)
  · have heq : rayTarget b m = m := by omega
    rw [dif_neg hlt, if_pos heq]
    exact ⟨rfl, Or.inl (by dsimp only; rw [heq])⟩

/-- Every ray `j` is visited by `rayTarget b` at strictly larger rounds `m > M` for any `M`. -/
lemma exists_rayTarget_gt (b : Nat → Bool) (j M : Nat) :
    ∃ m, M < m ∧ rayTarget b m = j := by
  let k := Nat.pair j (M + 1)
  have hk_ge : M + 1 ≤ k := Nat.right_le_pair j (M + 1)
  have hmod : (2 * k + 1) % 2 = 1 := by omega
  have hdiv : (2 * k + 1) / 2 = k := by omega
  refine ⟨2 * k + 1, by omega, ?_⟩
  simp [rayTarget, hmod, hdiv, k]

/-- If ray `j` has token `(some p, false)` at step `2 * start + 1` (`j ≤ start`), then
the least `m ≥ start` with `rayTarget b m = j` consumes `(some p, false)` at step `2 * m + 1`. -/
private lemma spineHistory_ray_eventually_consumed (b : Nat → Bool) (j : Nat) :
    ∀ (start : Nat) (p : Nat),
      j ≤ start →
      (∀ (hi : j < ((spineHistory b).state (2 * start + 1)).length),
        (((spineHistory b).state (2 * start + 1))[j]'hi).producer = some p ∧
        (((spineHistory b).state (2 * start + 1))[j]'hi).slot = false) →
      ∃ m, start ≤ m ∧
        (spineHistory b).parent (2 * m + 1) = some p ∧
        (spineHistory b).childSlot (2 * m + 1) = false := by
  intro start p hjstart htok
  have hex : ∃ m, start ≤ m ∧ rayTarget b m = j := by
    obtain ⟨m, hm, hrt⟩ := exists_rayTarget_gt b j start
    exact ⟨m, by omega, hrt⟩
  classical
  let m₀ := Nat.find hex
  have hm₀_spec : start ≤ m₀ ∧ rayTarget b m₀ = j := Nat.find_spec hex
  have hm₀_min : ∀ k, start ≤ k → k < m₀ → rayTarget b k ≠ j := by
    intro k hk1 hk2 hrt
    exact Nat.find_min hex hk2 ⟨hk1, hrt⟩
  have hstay : ∀ k, start ≤ k → k ≤ m₀ →
      ∀ (hi : j < ((spineHistory b).state (2 * k + 1)).length),
        (((spineHistory b).state (2 * k + 1))[j]'hi).producer = some p ∧
        (((spineHistory b).state (2 * k + 1))[j]'hi).slot = false := by
    intro k
    induction k with
    | zero =>
      intro h1 _ hi
      have : start = 0 := by omega
      subst this; exact htok hi
    | succ k' ih =>
      intro h1 h2 hi
      by_cases hst : k' + 1 = start
      · subst hst; exact htok hi
      · have hge : start ≤ k' := by omega
        have hlt_m₀ : k' < m₀ := by omega
        have hne_j : rayTarget b k' ≠ j := hm₀_min k' hge hlt_m₀
        have ih' := ih hge (by omega)
          (by rw [SplitFlipHistory.state_length]; simp [expectedLen]; omega)
        have hodd := spineHistory_state_odd b (k' + 1) j hi
        have hjlt : j < k' + 1 := by omega
        rw [hodd]
        simp only [hjlt, ↓reduceDIte]
        have hfl := (spineHistory b).state_flip_getElem k' j
          (by rw [SplitFlipHistory.state_length]; simp [expectedLen]; omega)
        simp only [spineHistory_pos_odd] at hfl
        rw [hfl]
        by_cases hltj : j < rayTarget b k'
        · simp only [hltj, ↓reduceDIte]; exact ih'
        · simp only [hltj, ↓reduceDIte, hne_j.symm, ↓reduceIte]; exact ih'
  have hfinal := hstay m₀ hm₀_spec.1 le_rfl
    (by rw [SplitFlipHistory.state_length]; simp [expectedLen]; omega)
  refine ⟨m₀, hm₀_spec.1, ?_, ?_⟩
  · simpa [SplitFlipHistory.parent, SplitFlipHistory.consumed, hm₀_spec.2] using hfinal.1
  · simpa [SplitFlipHistory.childSlot, SplitFlipHistory.consumed, hm₀_spec.2] using hfinal.2

/-- Every `spineHistory b` is fair: every produced token occurrence is eventually consumed. -/
theorem spineHistory_isFair (b : Nat → Bool) : (spineHistory b).IsFair := by
  constructor
  · intro e he
    have he2 : e = 2 * (e / 2) := by omega
    rw [he2]
    set m := e / 2
    constructor
    · obtain ⟨k, _, hp, hs⟩ := spineHistory_ray_eventually_consumed b m m (2 * m) le_rfl (fun hi => by
        rw [spineHistory_state_odd b m m hi]
        simp)
      exact ⟨2 * k + 1, hp, hs⟩
    · by_cases hsf : isSpineFlip b m = true
      · exact ⟨2 * m + 1, spineHistory_parent_spineFlip b hsf⟩
      · have hsp := spineHistory_parent_split b m
        rw [if_neg hsf, Prod.mk.injEq] at hsp
        exact ⟨2 * (m + 1), hsp⟩
  · intro e he
    have he2 : e = 2 * (e / 2) + 1 := by omega
    rw [he2]
    set m := e / 2
    by_cases hsf : isSpineFlip b m = true
    · have hsp := spineHistory_parent_split b m
      rw [if_pos hsf, Prod.mk.injEq] at hsp
      exact ⟨2 * (m + 1), hsp⟩
    · have hsf_f : isSpineFlip b m = false := Bool.eq_false_iff.mpr hsf
      set j := rayTarget b m
      have hjle : j ≤ m := rayTarget_le_n_of_not_spineFlip b hsf_f
      obtain ⟨k, _, hp, hs⟩ := spineHistory_ray_eventually_consumed b j (m + 1) (2 * m + 1)
        (by omega) (fun hi => by
          rw [spineHistory_state_odd b (m + 1) j hi]
          have hjlt : j < m + 1 := by omega
          simp only [hjlt, ↓reduceDIte]
          have hfl := (spineHistory b).state_flip_getElem m j
            (by rw [SplitFlipHistory.state_length]; simp [expectedLen]; omega)
          simp only [spineHistory_pos_odd] at hfl
          rw [hfl]
          have hnotlt : ¬ (j < rayTarget b m) := by omega
          simp [hnotlt, j])
      exact ⟨2 * k + 1, hp, hs⟩

/-! ### Unordered tree rigidity of `spineHistory b` (injectivity from Cantor space `ℕ → Bool`) -/

/-- A vertex `v` is branching if it has two distinct children in the causal tree. -/
def IsBranching (H : SplitFlipHistory) (v : Nat) : Prop :=
  ∃ c₁ c₂, c₁ ≠ c₂ ∧ H.parent c₁ = some v ∧ H.parent c₂ = some v

/-- Direct edge from `u` to a branching child `v`. -/
def IsStep1Branch (H : SplitFlipHistory) (u v : Nat) : Prop :=
  H.parent v = some u ∧ IsBranching H v

/-- Length-2 path from `u` through a non-branching vertex `w` to a branching vertex `v`. -/
def IsStep2Branch (H : SplitFlipHistory) (u v : Nat) : Prop :=
  ∃ w, H.parent w = some u ∧ ¬ IsBranching H w ∧ H.parent v = some w ∧ IsBranching H v

/-- Any flip event `2 * m + 1` in `spineHistory b` has at most one child (not branching). -/
lemma spineHistory_not_branching_odd (b : Nat → Bool) (m : Nat) :
    ¬ IsBranching (spineHistory b) (2 * m + 1) := by
  rintro ⟨c₁, c₂, hne, hp₁, hp₂⟩
  by_cases hsf : isSpineFlip b m = true
  · have huniq : ∀ c, (spineHistory b).parent c = some (2 * m + 1) → c = 2 * (m + 1) := by
      intro c hc
      rcases Nat.even_or_odd c with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · cases k with
        | zero => simp [(spineHistory b).parent_zero] at hc
        | succ k' =>
          have hsp := congrArg Prod.fst (spineHistory_parent_split b k')
          dsimp only at hsp
          have hc' : (spineHistory b).parent (2 * (k' + 1)) = some (2 * m + 1) := by
            simpa [two_mul] using hc
          rw [hsp] at hc'
          split_ifs at hc' <;> simp at hc' <;> omega
      · by_cases hsfk : isSpineFlip b k = true
        · have h1 := (spineHistory_parent_spineFlip b hsfk).1
          rw [hc] at h1; simp at h1; omega
        · have hsfk_f : isSpineFlip b k = false := Bool.eq_false_iff.mpr hsfk
          rcases (spineHistory_parent_rayFlip b hsfk_f).2 with h1 | ⟨j, hrtj_le, _, hrtj, h1⟩
          · rw [hc] at h1; simp at h1; omega
          · rw [hc] at h1; simp at h1
            have hjm : j = m := by omega
            have hrt_m : rayTarget b m = m + 1 := (rayTarget_eq_spine_iff b m).mpr hsf
            rw [hjm, hrt_m] at hrtj
            rw [← hrtj] at hrtj_le
            omega
    exact hne ((huniq c₁ hp₁).trans (huniq c₂ hp₂).symm)
  · have hsf_f : isSpineFlip b m = false := Bool.eq_false_iff.mpr hsf
    set j := rayTarget b m
    have hjle : j ≤ m := rayTarget_le_n_of_not_spineFlip b hsf_f
    have hchild_form : ∀ c, (spineHistory b).parent c = some (2 * m + 1) →
        ∃ k, m < k ∧ c = 2 * k + 1 ∧ rayTarget b k = j ∧
          ∀ r, m < r → r < k → rayTarget b r ≠ j := by
      intro c hc
      rcases Nat.even_or_odd c with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · cases k with
        | zero => simp [(spineHistory b).parent_zero] at hc
        | succ k' =>
          have hsp := congrArg Prod.fst (spineHistory_parent_split b k')
          dsimp only at hsp
          have hc' : (spineHistory b).parent (2 * (k' + 1)) = some (2 * m + 1) := by
            simpa [two_mul] using hc
          rw [hsp] at hc'
          split_ifs at hc' with hsfk
          · simp at hc'
            have hk'm : k' = m := by omega
            rw [hk'm, hsf_f] at hsfk; exact absurd hsfk (by decide)
          · simp at hc'; omega
      · by_cases hsfk : isSpineFlip b k = true
        · have h1 := (spineHistory_parent_spineFlip b hsfk).1
          rw [hc] at h1; simp at h1; omega
        · have hsfk_f : isSpineFlip b k = false := Bool.eq_false_iff.mpr hsfk
          have hlt_mk : 2 * m + 1 < 2 * k + 1 := (spineHistory b).parent_lt hc
          have hmk : m < k := by omega
          rcases (spineHistory_parent_rayFlip b hsfk_f).2 with h1 | ⟨m', _, _, hrtm', h1⟩
          · rw [hc] at h1; simp at h1; omega
          · rw [hc] at h1; simp at h1
            have hm' : m' = m := by omega
            have hrtk : rayTarget b k = j := by rw [← hrtm', hm']
            refine ⟨k, hmk, rfl, hrtk, ?_⟩
            intro r hr1 hr2 hrtr
            have hge_prod : ∀ t, r + 1 ≤ t →
                ∀ (hi : j < ((spineHistory b).state (2 * t)).length),
                  ∀ q, (((spineHistory b).state (2 * t))[j]'hi).producer = some q →
                    2 * r + 1 ≤ q := by
              intro t
              induction t with
              | zero => intro h; omega
              | succ t' iht =>
                intro ht hi q hq
                have hfl := (spineHistory b).state_flip_getElem t' j hi
                simp only [spineHistory_pos_odd] at hfl
                rw [hfl] at hq
                by_cases hjrt' : j = rayTarget b t'
                · have hnotlt : ¬ (j < rayTarget b t') := by omega
                  simp only [hnotlt, ↓reduceDIte, hjrt', ↓reduceIte] at hq
                  simp at hq; omega
                · have ht'_ge : r + 1 ≤ t' := by
                    by_contra hlt
                    have : t' = r := by omega
                    subst this; exact hjrt' hrtr.symm
                  have htok_eq :
                      (if h1 : j < rayTarget b t' then ((spineHistory b).state (2 * t' + 1))[j]'(by
                         rw [SplitFlipHistory.state_length]; simp [expectedLen]; omega)
                       else if j = rayTarget b t' then
                         ⟨flipLetter ((((spineHistory b).state (2 * t' + 1))[rayTarget b t']'(by
                           rw [SplitFlipHistory.state_length]; simp [expectedLen]
                           have := rayTarget_lt b t'; omega)).val), some (2 * t' + 1), false⟩
                       else ((spineHistory b).state (2 * t' + 1))[j]'(by
                         rw [SplitFlipHistory.state_length]; simp [expectedLen]; omega)) =
                      ((spineHistory b).state (2 * t' + 1))[j]'(by
                        rw [SplitFlipHistory.state_length]; simp [expectedLen]; omega) := by
                    by_cases h1 : j < rayTarget b t' <;> simp [h1, hjrt']
                  rw [htok_eq, spineHistory_state_odd b t' j
                    (by rw [SplitFlipHistory.state_length]; simp [expectedLen]; omega)] at hq
                  have hjlt' : j < t' := by omega
                  simp only [hjlt', ↓reduceDIte] at hq
                  exact iht ht'_ge (by rw [SplitFlipHistory.state_length]; simp [expectedLen]; omega) q hq
            have hodd := spineHistory_state_odd b k j
              (by rw [SplitFlipHistory.state_length]; simp [expectedLen]; omega)
            have hjltk : j < k := by omega
            have hc_prod : (((spineHistory b).state (2 * k))[j]'(by
                rw [SplitFlipHistory.state_length]; simp [expectedLen]; omega)).producer =
                some (2 * m + 1) := by
              simp only [SplitFlipHistory.parent, SplitFlipHistory.consumed,
                spineHistory_pos_odd, hrtk] at hc
              rw [hodd] at hc
              simpa [hjltk] using hc
            have hge := hge_prod k (by omega)
              (by rw [SplitFlipHistory.state_length]; simp [expectedLen]; omega) (2 * m + 1) hc_prod
            omega
    obtain ⟨k₁, hk₁m, rfl, hrt₁, hmin₁⟩ := hchild_form c₁ hp₁
    obtain ⟨k₂, hk₂m, rfl, hrt₂, hmin₂⟩ := hchild_form c₂ hp₂
    by_cases hlt : k₁ < k₂
    · exact hmin₂ k₁ hk₁m hlt hrt₁
    · by_cases hgt : k₂ < k₁
      · exact hmin₁ k₂ hk₂m hgt hrt₂
      · exact hne (by omega)

/-- Every split event `2 * m` in `spineHistory b` IS branching. -/
lemma spineHistory_branching_even (b : Nat → Bool) (m : Nat) :
    IsBranching (spineHistory b) (2 * m) := by
  have ⟨⟨c₁, hp₁, hs₁⟩, ⟨c₂, hp₂, hs₂⟩⟩ := (spineHistory_isFair b).1 (2 * m) (by omega)
  refine ⟨c₁, c₂, ?_, hp₁, hp₂⟩
  intro heq; subst heq; rw [hs₁] at hs₂; exact absurd hs₂ (by decide)

/-- Exact characterization of branching vertices in `spineHistory b`: even events! -/
lemma spineHistory_branching_iff (b : Nat → Bool) (v : Nat) :
    IsBranching (spineHistory b) v ↔ v % 2 = 0 := by
  constructor
  · intro hv
    by_contra hne
    have hv' : v = 2 * (v / 2) + 1 := by omega
    rw [hv'] at hv
    exact spineHistory_not_branching_odd b (v / 2) hv
  · intro hv
    have hv' : v = 2 * (v / 2) := by omega
    rw [hv']
    exact spineHistory_branching_even b (v / 2)

/-- Unique next branching vertex after `2 * m` in `spineHistory b` is `2 * (m + 1)`. -/
lemma spineHistory_next_branch_unique (b : Nat → Bool) (m v : Nat)
    (h : IsStep1Branch (spineHistory b) (2 * m) v ∨ IsStep2Branch (spineHistory b) (2 * m) v) :
    v = 2 * (m + 1) := by
  rcases h with ⟨hp, hbv⟩ | ⟨w, hpw, hnbw, hpv, hbv⟩
  · have hv_even : v % 2 = 0 := (spineHistory_branching_iff b v).mp hbv
    rcases Nat.eq_zero_or_pos (v / 2) with h0 | hpos
    · have : v = 0 := by omega
      subst this; simp [(spineHistory b).parent_zero] at hp
    · set k := v / 2 - 1
      have hvk : v = 2 * (k + 1) := by omega
      rw [hvk] at hp ⊢
      have hsp := congrArg Prod.fst (spineHistory_parent_split b k)
      dsimp only at hsp
      rw [hsp] at hp
      split_ifs at hp <;> simp at hp <;> omega
  · have hv_even : v % 2 = 0 := (spineHistory_branching_iff b v).mp hbv
    rcases Nat.eq_zero_or_pos (v / 2) with h0 | hpos
    · have : v = 0 := by omega
      subst this; simp [(spineHistory b).parent_zero] at hpv
    · set k := v / 2 - 1
      have hvk : v = 2 * (k + 1) := by omega
      rw [hvk] at hpv ⊢
      have hsp := congrArg Prod.fst (spineHistory_parent_split b k)
      dsimp only at hsp
      rw [hsp] at hpv
      split_ifs at hpv with hsfk
      · simp at hpv
        subst hpv
        have h1 := (spineHistory_parent_spineFlip b hsfk).1
        rw [h1] at hpw; simp at hpw; omega
      · simp at hpv
        subst hpv
        exact absurd (spineHistory_branching_even b k) hnbw

/-- Exact step-2 criterion at even round `m = 2 * k`: `b k = true ↔ IsStep2Branch (4k) (4k+2)`. -/
lemma spineHistory_step2_iff (b : Nat → Bool) (k : Nat) :
    IsStep2Branch (spineHistory b) (2 * (2 * k)) (2 * (2 * k + 1)) ↔ b k = true := by
  have hsf_iff : isSpineFlip b (2 * k) = true ↔ b k = true := by
    simp [isSpineFlip]
  constructor
  · rintro ⟨w, _, hnbw, hpv, _⟩
    have hsp := congrArg Prod.fst (spineHistory_parent_split b (2 * k))
    dsimp only at hsp
    rw [hsp] at hpv
    split_ifs at hpv with hsf
    · exact hsf_iff.mp hsf
    · simp at hpv; subst hpv
      exact absurd (spineHistory_branching_even b (2 * k)) hnbw
  · intro hb
    have hsf : isSpineFlip b (2 * k) = true := hsf_iff.mpr hb
    refine ⟨2 * (2 * k) + 1, (spineHistory_parent_spineFlip b hsf).1,
      spineHistory_not_branching_odd b (2 * k), ?_, spineHistory_branching_even b (2 * k + 1)⟩
    have hsp := congrArg Prod.fst (spineHistory_parent_split b (2 * k))
    simpa [hsf] using hsp

lemma spineHistory_step1_or_step2 (b : Nat → Bool) (m : Nat) :
    IsStep1Branch (spineHistory b) (2 * m) (2 * (m + 1)) ∨
    IsStep2Branch (spineHistory b) (2 * m) (2 * (m + 1)) := by
  by_cases hsf : isSpineFlip b m = true
  · right
    refine ⟨2 * m + 1, (spineHistory_parent_spineFlip b hsf).1,
      spineHistory_not_branching_odd b m, ?_, spineHistory_branching_even b (m + 1)⟩
    have hsp := congrArg Prod.fst (spineHistory_parent_split b m)
    simpa [hsf] using hsp
  · left
    refine ⟨?_, spineHistory_branching_even b (m + 1)⟩
    have hsp := congrArg Prod.fst (spineHistory_parent_split b m)
    simpa [hsf] using hsp

lemma RootedTreeIso.map_branching {H₁ H₂ : SplitFlipHistory} (φ : RootedTreeIso H₁ H₂) (v : Nat) :
    IsBranching H₁ v ↔ IsBranching H₂ (φ.toEquiv v) := by
  constructor
  · rintro ⟨c₁, c₂, hne, hp₁, hp₂⟩
    exact ⟨φ.toEquiv c₁, φ.toEquiv c₂, fun h => hne (φ.toEquiv.injective h),
      (φ.map_parent c₁ v).mp hp₁, (φ.map_parent c₂ v).mp hp₂⟩
  · rintro ⟨c₁, c₂, hne, hp₁, hp₂⟩
    refine ⟨φ.toEquiv.symm c₁, φ.toEquiv.symm c₂, fun h => hne (φ.toEquiv.symm.injective h), ?_, ?_⟩
    · exact (φ.map_parent _ v).mpr (by simpa using hp₁)
    · exact (φ.map_parent _ v).mpr (by simpa using hp₂)

lemma RootedTreeIso.map_step1 {H₁ H₂ : SplitFlipHistory} (φ : RootedTreeIso H₁ H₂) (u v : Nat) :
    IsStep1Branch H₁ u v ↔ IsStep1Branch H₂ (φ.toEquiv u) (φ.toEquiv v) := by
  simp only [IsStep1Branch, φ.map_parent, φ.map_branching]

lemma RootedTreeIso.map_step2 {H₁ H₂ : SplitFlipHistory} (φ : RootedTreeIso H₁ H₂) (u v : Nat) :
    IsStep2Branch H₁ u v ↔ IsStep2Branch H₂ (φ.toEquiv u) (φ.toEquiv v) := by
  constructor
  · rintro ⟨w, h1, h2, h3, h4⟩
    exact ⟨φ.toEquiv w, (φ.map_parent w u).mp h1, mt (φ.map_branching w).mpr h2,
      (φ.map_parent v w).mp h3, (φ.map_branching v).mp h4⟩
  · rintro ⟨w, h1, h2, h3, h4⟩
    refine ⟨φ.toEquiv.symm w, (φ.map_parent _ u).mpr (by simpa using h1),
      fun h => h2 (by simpa using (φ.map_branching (φ.toEquiv.symm w)).mp h),
      (φ.map_parent v _).mpr (by simpa using h3), (φ.map_branching v).mpr h4⟩

/-- Injection from Cantor space `ℕ → Bool`: distinct bitstrings yield non-isomorphic
causal trees even under UNORDERED rooted tree isomorphism! -/
theorem spineHistory_iso_imp_eq {b₁ b₂ : Nat → Bool}
    (φ : RootedTreeIso (spineHistory b₁) (spineHistory b₂)) : b₁ = b₂ := by
  have hfix : ∀ n : Nat, φ.toEquiv (2 * n) = 2 * n := by
    intro n
    induction n with
    | zero => simpa using φ.map_root
    | succ m ih =>
      have h12 := spineHistory_step1_or_step2 b₁ m
      have h12' : IsStep1Branch (spineHistory b₂) (2 * m) (φ.toEquiv (2 * (m + 1))) ∨
          IsStep2Branch (spineHistory b₂) (2 * m) (φ.toEquiv (2 * (m + 1))) := by
        rcases h12 with h1 | h2
        · left; rw [← ih]; exact (φ.map_step1 _ _).mp h1
        · right; rw [← ih]; exact (φ.map_step2 _ _).mp h2
      exact spineHistory_next_branch_unique b₂ m _ h12'
  funext k
  have hiff : b₁ k = true ↔ b₂ k = true := by
    rw [← spineHistory_step2_iff b₁ k, ← spineHistory_step2_iff b₂ k]
    have hstep := φ.map_step2 (2 * (2 * k)) (2 * (2 * k + 1))
    rwa [hfix (2 * k), hfix (2 * k + 1)] at hstep
  cases h1 : b₁ k <;> cases h2 : b₂ k
  · rfl
  · exact absurd (hiff.mpr h2) (by simp [h1])
  · exact absurd (hiff.mp h1) (by simp [h2])
  · rfl

/-! ### Exact Continuum Cardinality (`= 𝔠 = 2^ℵ₀`) for both Ordered and Unordered Causal Trees -/

lemma mk_nat_arrow_bool : Cardinal.mk (Nat → Bool) = 𝔠 := by
  simp [Cardinal.mk_arrow, Cardinal.two_power_aleph0]

lemma mk_fairHistory_le_continuum : Cardinal.mk FairHistory ≤ 𝔠 := by
  have hinj : Function.Injective (fun H : FairHistory => H.1.pos) := by
    intro ⟨H₁, _⟩ ⟨H₂, _⟩ h
    cases H₁; cases H₂; simp at h; subst h; rfl
  calc Cardinal.mk FairHistory
      ≤ Cardinal.mk (Nat → Nat) := Cardinal.mk_le_of_injective hinj
    _ = 𝔠 := by simp [Cardinal.mk_arrow, Cardinal.aleph0_power_aleph0]

/-- Target B (cardinality, ordered): among fair histories with the fixed split/flip-and-length
log, there are **exactly `2^ℵ₀ = 𝔠`** ordered causal trees up to rooted isomorphism preserving
split-child order. -/
theorem card_orderedCausalTrees_eq_continuum :
    Cardinal.mk OrderedCausalTreeClass = 𝔠 := by
  apply le_antisymm
  · exact le_trans (Cardinal.mk_quotient_le) mk_fairHistory_le_continuum
  · rw [← mk_nat_arrow_bool]
    refine Cardinal.mk_le_of_injective
      (f := fun b : Nat → Bool => Quotient.mk orderedTreeSetoid ⟨spineHistory b, spineHistory_isFair b⟩) ?_
    intro b₁ b₂ h
    have ⟨φ⟩ := Quotient.exact h
    exact spineHistory_iso_imp_eq φ.toRootedTreeIso

/-- Target B (cardinality, unordered): the same exact `2^ℵ₀ = 𝔠` holds even up to
unordered rooted causal tree isomorphism (Wolfram's causal graph isomorphism). -/
theorem card_unorderedCausalTrees_eq_continuum :
    Cardinal.mk UnorderedCausalTreeClass = 𝔠 := by
  apply le_antisymm
  · exact le_trans (Cardinal.mk_quotient_le) mk_fairHistory_le_continuum
  · rw [← mk_nat_arrow_bool]
    refine Cardinal.mk_le_of_injective
      (f := fun b : Nat → Bool => Quotient.mk unorderedTreeSetoid ⟨spineHistory b, spineHistory_isFair b⟩) ?_
    intro b₁ b₂ h
    have ⟨φ⟩ := Quotient.exact h
    exact spineHistory_iso_imp_eq φ

/-! ### Construction 2: Quadratic Ball Growth (`V_r(0) = (r + 1)(r + 2) / 2 = Θ(r²)`) -/

/-- The quadratic-growth fair history: `spineHistory (fun _ => false)`. -/
def quadHistory : SplitFlipHistory := spineHistory (fun _ => false)

theorem quadHistory_isFair : quadHistory.IsFair := spineHistory_isFair (fun _ => false)

/-- Number of earlier rounds `m < n` that flipped ray `j` in `quadHistory`. -/
def quadFlipRank (j n : Nat) : Nat :=
  (List.range n).countP (fun m => decide (rayTarget (fun _ => false) m = j))

lemma quadFlipRank_succ (j n : Nat) :
    quadFlipRank j (n + 1) =
      quadFlipRank j n + if rayTarget (fun _ => false) n = j then 1 else 0 := by
  simp [quadFlipRank, List.range_succ, List.countP_append]

lemma quadHistory_isSpineFlip_false (n : Nat) : isSpineFlip (fun _ => false) n = false := by
  simp [isSpineFlip]

lemma quadHistory_depth_split (n : Nat) : quadHistory.depth (2 * n) = n := by
  induction n with
  | zero => exact quadHistory.depth_zero
  | succ m ih =>
    have hsp := congrArg Prod.fst (spineHistory_parent_split (fun _ => false) m)
    simp only [quadHistory_isSpineFlip_false, Bool.false_eq_true, ↓reduceIte] at hsp
    rw [SplitFlipHistory.depth_of_parent quadHistory hsp, ih]

/-- Depth invariant for `quadHistory`: at step `2n`, every live ray token `j < n` has
producer depth `j + quadFlipRank j n`. -/
private lemma quadHistory_ray_depth (n : Nat) :
    ∀ (j : Nat) (hj : j < n) (hi : j < (quadHistory.state (2 * n)).length),
      ∃ p, ((quadHistory.state (2 * n))[j]'hi).producer = some p ∧
        quadHistory.depth p = j + quadFlipRank j n := by
  induction n with
  | zero => intro j hj; omega
  | succ m ih =>
    intro j hj hi
    have hsf_f := quadHistory_isSpineFlip_false m
    set r := rayTarget (fun _ => false) m
    have hrle : r ≤ m := rayTarget_le_n_of_not_spineFlip _ hsf_f
    have hfl := quadHistory.state_flip_getElem m j hi
    have hpos_m : quadHistory.pos (2 * m + 1) = r := spineHistory_pos_odd (fun _ => false) m
    simp only [hpos_m] at hfl
    rw [hfl, quadFlipRank_succ]
    by_cases hjr : j = r
    · have hnotlt : ¬ (j < r) := by omega
      rw [dif_neg hnotlt, if_pos hjr, if_pos hjr.symm]
      refine ⟨2 * m + 1, rfl, ?_⟩
      have hodd : (quadHistory.state (2 * m + 1))[r]'(by
          rw [SplitFlipHistory.state_length]; simp [expectedLen]; omega) =
          if hlt : r < m then (quadHistory.state (2 * m))[r]'(by
            have := quadHistory.state_length (2 * m); simp [expectedLen] at this; omega)
          else if r = m then
            ⟨((quadHistory.state (2 * m))[m]'(by
              have := quadHistory.state_length (2 * m); simp [expectedLen] at this; omega)).val,
             some (2 * m), false⟩
          else
            ⟨((quadHistory.state (2 * m))[m]'(by
              have := quadHistory.state_length (2 * m); simp [expectedLen] at this; omega)).val,
             some (2 * m), true⟩ :=
        spineHistory_state_odd (fun _ => false) m r _
      by_cases hjm : r < m
      · obtain ⟨p, hp, hdp⟩ := ih r hjm
          (by rw [SplitFlipHistory.state_length]; simp [expectedLen]; omega)
        have hpar : quadHistory.parent (2 * m + 1) = some p := by
          simp only [SplitFlipHistory.parent, SplitFlipHistory.consumed, hpos_m]
          rw [hodd]; simpa [hjm] using hp
        rw [SplitFlipHistory.depth_of_parent quadHistory hpar, hdp, hjr]
        omega
      · have hjeq : r = m := by omega
        have hpar : quadHistory.parent (2 * m + 1) = some (2 * m) := by
          simp only [SplitFlipHistory.parent, SplitFlipHistory.consumed, hpos_m]
          rw [hodd, dif_neg hjm, if_pos hjeq]
        have hrank0 : quadFlipRank r m = 0 := by
          simp only [quadFlipRank, List.countP_eq_zero]
          intro k hk
          rw [List.mem_range] at hk
          have hk_le : rayTarget (fun _ => false) k ≤ k :=
            rayTarget_le_n_of_not_spineFlip _ (quadHistory_isSpineFlip_false k)
          simp only [decide_eq_true_eq]
          omega
        rw [SplitFlipHistory.depth_of_parent quadHistory hpar, quadHistory_depth_split, hjr, hrank0, hjeq]
    · have hne : rayTarget (fun _ => false) m ≠ j := fun h => hjr h.symm
      have hq_eq : quadFlipRank j m + (if rayTarget (fun _ => false) m = j then 1 else 0) =
          quadFlipRank j m := by simp [hne]
      simp only [hq_eq]
      have htok_eq :
          (if h1 : j < r then (quadHistory.state (2 * m + 1))[j]'(by
             rw [SplitFlipHistory.state_length]; simp [expectedLen]; omega)
           else if j = r then
             ⟨flipLetter (((quadHistory.state (2 * m + 1))[r]'(by
               rw [SplitFlipHistory.state_length]; simp [expectedLen]; omega)).val),
              some (2 * m + 1), false⟩
           else (quadHistory.state (2 * m + 1))[j]'(by
             rw [SplitFlipHistory.state_length]; simp [expectedLen]; omega)) =
          (quadHistory.state (2 * m + 1))[j]'(by
            rw [SplitFlipHistory.state_length]; simp [expectedLen]; omega) := by
        by_cases h1 : j < r <;> simp [h1, hjr]
      rw [htok_eq]
      change ∃ p, (((spineHistory (fun _ => false)).state (2 * m + 1))[j]'(by
        rw [SplitFlipHistory.state_length]; simp [expectedLen]; omega)).producer = some p ∧
        quadHistory.depth p = j + quadFlipRank j m
      rw [spineHistory_state_odd (fun _ => false) m j
        (by rw [SplitFlipHistory.state_length]; simp [expectedLen]; omega)]
      by_cases hjm : j < m
      · simp only [hjm, ↓reduceDIte]
        exact ih j hjm (by rw [SplitFlipHistory.state_length]; simp [expectedLen]; omega)
      · have hjeq : j = m := by omega
        subst hjeq
        simp only [lt_irrefl, ↓reduceDIte, ↓reduceIte]
        have hrank0 : quadFlipRank j j = 0 := by
          simp only [quadFlipRank, List.countP_eq_zero]
          intro k hk
          rw [List.mem_range] at hk
          have hk_le : rayTarget (fun _ => false) k ≤ k :=
            rayTarget_le_n_of_not_spineFlip _ (quadHistory_isSpineFlip_false k)
          simp only [decide_eq_true_eq]
          omega
        refine ⟨2 * j, rfl, ?_⟩
        rw [quadHistory_depth_split, hrank0, add_zero]

lemma quadHistory_depth_flip (n : Nat) :
    quadHistory.depth (2 * n + 1) =
      rayTarget (fun _ => false) n + quadFlipRank (rayTarget (fun _ => false) n) n + 1 := by
  set j := rayTarget (fun _ => false) n
  have hjle : j ≤ n := rayTarget_le_n_of_not_spineFlip _ (quadHistory_isSpineFlip_false n)
  have hpos : quadHistory.pos (2 * n + 1) = j := spineHistory_pos_odd (fun _ => false) n
  have hodd : (quadHistory.state (2 * n + 1))[j]'(by
      rw [SplitFlipHistory.state_length]; simp [expectedLen]; omega) =
      if hlt : j < n then (quadHistory.state (2 * n))[j]'(by
        have := quadHistory.state_length (2 * n); simp [expectedLen] at this; omega)
      else if j = n then
        ⟨((quadHistory.state (2 * n))[n]'(by
          have := quadHistory.state_length (2 * n); simp [expectedLen] at this; omega)).val,
         some (2 * n), false⟩
      else
        ⟨((quadHistory.state (2 * n))[n]'(by
          have := quadHistory.state_length (2 * n); simp [expectedLen] at this; omega)).val,
         some (2 * n), true⟩ :=
    spineHistory_state_odd (fun _ => false) n j _
  by_cases hjn : j < n
  · obtain ⟨p, hp, hdp⟩ := quadHistory_ray_depth n j hjn
      (by rw [SplitFlipHistory.state_length]; simp [expectedLen]; omega)
    have hpar : quadHistory.parent (2 * n + 1) = some p := by
      simp only [SplitFlipHistory.parent, SplitFlipHistory.consumed, hpos]
      rw [hodd]; simpa [hjn] using hp
    rw [SplitFlipHistory.depth_of_parent quadHistory hpar, hdp]
  · have hjeq : j = n := by omega
    have hpar : quadHistory.parent (2 * n + 1) = some (2 * n) := by
      simp only [SplitFlipHistory.parent, SplitFlipHistory.consumed, hpos]
      rw [hodd]; simp [hjeq]
    have hrank0 : quadFlipRank n n = 0 := by
      simp only [quadFlipRank, List.countP_eq_zero]
      intro k hk
      rw [List.mem_range] at hk
      have hk_le : rayTarget (fun _ => false) k ≤ k :=
        rayTarget_le_n_of_not_spineFlip _ (quadHistory_isSpineFlip_false k)
      simp only [decide_eq_true_eq]
      omega
    rw [SplitFlipHistory.depth_of_parent quadHistory hpar, quadHistory_depth_split, hjeq, hrank0]

/-- Explicit bijection `quadCoord : ℕ → ℕ × ℕ` with `quadHistory.depth e = (quadCoord e).1 + (quadCoord e).2`. -/
def quadCoord (e : Nat) : Nat × Nat :=
  if e % 2 = 0 then (e / 2, 0)
  else
    let n := e / 2
    let j := rayTarget (fun _ => false) n
    (j, quadFlipRank j n + 1)

lemma quadHistory_depth_eq_coord_sum (e : Nat) :
    quadHistory.depth e = (quadCoord e).1 + (quadCoord e).2 := by
  unfold quadCoord
  by_cases he : e % 2 = 0
  · simp only [he, ↓reduceIte, add_zero]
    have h2 : e = 2 * (e / 2) := by omega
    conv_lhs => rw [h2]
    exact quadHistory_depth_split (e / 2)
  · simp only [he, ↓reduceIte]
    have h2 : e = 2 * (e / 2) + 1 := by omega
    conv_lhs => rw [h2]
    rw [quadHistory_depth_flip (e / 2)]
    omega

lemma quadFlipRank_strictMono {j n₁ n₂ : Nat} (hlt : n₁ < n₂)
    (h₁ : rayTarget (fun _ => false) n₁ = j) :
    quadFlipRank j n₁ < quadFlipRank j n₂ := by
  induction n₂ with
  | zero => omega
  | succ m ih =>
    rw [quadFlipRank_succ]
    by_cases heq : n₁ = m
    · subst heq; simp [h₁]
    · have := ih (by omega); omega

lemma quadCoord_bijective : Function.Bijective quadCoord := by
  constructor
  · intro e₁ e₂ h
    unfold quadCoord at h
    by_cases h1 : e₁ % 2 = 0 <;> by_cases h2 : e₂ % 2 = 0
    · simp only [h1, h2, ↓reduceIte, Prod.mk.injEq] at h; omega
    · simp only [h1, h2, ↓reduceIte, Prod.mk.injEq] at h; omega
    · simp only [h1, h2, ↓reduceIte, Prod.mk.injEq] at h; omega
    · simp only [h1, h2, ↓reduceIte, Prod.mk.injEq] at h
      rcases h with ⟨hj, hr⟩
      have hr' : quadFlipRank (rayTarget (fun _ => false) (e₁ / 2)) (e₁ / 2) =
          quadFlipRank (rayTarget (fun _ => false) (e₁ / 2)) (e₂ / 2) := by
        rw [← hj] at hr; omega
      by_cases hlt : e₁ / 2 < e₂ / 2
      · exact absurd hr' (ne_of_lt (quadFlipRank_strictMono hlt rfl))
      · by_cases hgt : e₂ / 2 < e₁ / 2
        · exact absurd hr'.symm (ne_of_lt (quadFlipRank_strictMono hgt hj.symm))
        · omega
  · rintro ⟨j, k⟩
    cases k with
    | zero =>
      refine ⟨2 * j, ?_⟩
      simp [quadCoord]
    | succ m =>
      have hex : ∀ m : Nat, ∃ n, rayTarget (fun _ => false) n = j ∧ quadFlipRank j n = m := by
        intro m
        induction m with
        | zero =>
          classical
          have hne : ∃ n, rayTarget (fun _ => false) n = j := by
            obtain ⟨n, _, hrt⟩ := exists_rayTarget_gt (fun _ => false) j 0
            exact ⟨n, hrt⟩
          let n₀ := Nat.find hne
          refine ⟨n₀, Nat.find_spec hne, ?_⟩
          simp only [quadFlipRank, List.countP_eq_zero]
          intro r hr
          rw [List.mem_range] at hr
          simp only [decide_eq_true_eq]
          exact Nat.find_min hne hr
        | succ m' ih =>
          rcases ih with ⟨n₁, hrt₁, hrk₁⟩
          classical
          have hne : ∃ n, n₁ < n ∧ rayTarget (fun _ => false) n = j :=
            exists_rayTarget_gt (fun _ => false) j n₁
          let n₂ := Nat.find hne
          have ⟨hn₂_gt, hn₂_rt⟩ := Nat.find_spec hne
          have hbetween : ∀ r, n₁ < r → r < n₂ → rayTarget (fun _ => false) r ≠ j := by
            intro r hr1 hr2 hrt
            exact Nat.find_min hne hr2 ⟨hr1, hrt⟩
          have hstep : ∀ t, n₁ + 1 ≤ t → t ≤ n₂ → quadFlipRank j t = m' + 1 := by
            intro t
            induction t with
            | zero => intro h; omega
            | succ t' iht =>
              intro h1 h2
              rw [quadFlipRank_succ]
              by_cases heq : t' = n₁
              · subst heq; simp [hrt₁, hrk₁]
              · have hne_t : rayTarget (fun _ => false) t' ≠ j := hbetween t' (by omega) (by omega)
                simp [hne_t, iht (by omega) (by omega)]
          exact ⟨n₂, hn₂_rt, hstep n₂ (by omega) le_rfl⟩
      obtain ⟨n, hrt, hrk⟩ := hex m
      have hmod : ¬ ((2 * n + 1) % 2 = 0) := by omega
      have hdiv : (2 * n + 1) / 2 = n := by omega
      refine ⟨2 * n + 1, ?_⟩
      simp [quadCoord, hmod, hdiv, hrt, hrk]

/-- Cardinality of the integer simplex `{(a, b) : ℕ × ℕ | a + b ≤ r}` is `(r + 1)(r + 2) / 2`. -/
private lemma ncard_nat_pair_sum_le (r : Nat) :
    Set.ncard { p : Nat × Nat | p.1 + p.2 ≤ r } = (r + 1) * (r + 2) / 2 := by
  have hfin : { p : Nat × Nat | p.1 + p.2 ≤ r } =
      (((Finset.range (r + 1)).sigma fun s => Finset.range (s + 1)).image
        (fun x : Σ _ : Nat, Nat => (x.2, x.1 - x.2)) : Set (Nat × Nat)) := by
    ext ⟨a, b⟩
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image, Finset.mem_sigma,
      Finset.mem_range, Sigma.exists]
    constructor
    · intro hab
      refine ⟨a + b, a, ⟨by omega, by omega⟩, ?_⟩
      ext <;> dsimp <;> omega
    · rintro ⟨s, x, ⟨hs, hx⟩, hEq⟩
      rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      omega
  rw [hfin, Set.ncard_coe_finset]
  have hinj : Set.InjOn (fun x : Σ _ : Nat, Nat => (x.2, x.1 - x.2))
      (((Finset.range (r + 1)).sigma fun s => Finset.range (s + 1)) : Set (Σ _ : Nat, Nat)) := by
    rintro ⟨s₁, x₁⟩ h₁ ⟨s₂, x₂⟩ h₂ hEq
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at h₁ h₂
    rcases Prod.mk.inj hEq with ⟨hx, hsub⟩
    dsimp at hx hsub
    subst hx
    have hs : s₁ = s₂ := by omega
    subst hs; rfl
  rw [Finset.card_image_of_injOn hinj, Finset.card_sigma]
  simp only [Finset.card_range]
  clear hfin hinj
  induction r with
  | zero => rfl
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have hmul : 2 * ((k + 1) * (k + 2) / 2) = (k + 1) * (k + 2) :=
      Nat.mul_div_cancel' (Nat.even_mul_succ_self (k + 1)).two_dvd
    have hmul2 : 2 * ((k + 2) * (k + 3) / 2) = (k + 2) * (k + 3) :=
      Nat.mul_div_cancel' (Nat.even_mul_succ_self (k + 2)).two_dvd
    have hEq2 : 2 * ((k + 1) * (k + 2) / 2 + (k + 1 + 1)) = 2 * ((k + 1 + 1) * (k + 1 + 2) / 2) := by
      have h1 : k + 1 + 1 = k + 2 := by omega
      have h2 : k + 1 + 2 = k + 3 := by omega
      rw [mul_add, hmul, h1, h2, hmul2]
      ring
    omega

/-- Target B (quadratic ball growth, exact formula):
`quadHistory` has exact rooted causal ball volume `V_r(0) = (r + 1)(r + 2) / 2`. -/
theorem quadHistory_ballSize_exact (r : Nat) :
    quadHistory.ballSize r = (r + 1) * (r + 2) / 2 := by
  unfold SplitFlipHistory.ballSize SplitFlipHistory.ball
  let e : Nat ≃ Nat × Nat := Equiv.ofBijective quadCoord quadCoord_bijective
  have himg : { x : Nat | quadHistory.depth x ≤ r } =
      e.symm '' { p : Nat × Nat | p.1 + p.2 ≤ r } := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · intro hx
      refine ⟨e x, ?_, e.symm_apply_apply x⟩
      change (quadCoord x).1 + (quadCoord x).2 ≤ r
      rwa [← quadHistory_depth_eq_coord_sum]
    · rintro ⟨p, hp, rfl⟩
      rw [quadHistory_depth_eq_coord_sum]
      change (e (e.symm p)).1 + (e (e.symm p)).2 ≤ r
      simpa using hp
  rw [himg, Set.ncard_image_of_injective _ e.symm.injective]
  exact ncard_nat_pair_sum_le r

/-- Target B (quadratic ball growth, `Θ(r²)` bracket): for all `r : ℕ`,
`(r + 1)² / 2 ≤ V_r(0) ≤ (r + 1)²`. -/
theorem quadHistory_ballSize_theta_sq (r : Nat) :
    (r + 1) ^ 2 / 2 ≤ quadHistory.ballSize r ∧ quadHistory.ballSize r ≤ (r + 1) ^ 2 := by
  rw [quadHistory_ballSize_exact]
  have h1 : (r + 1) ^ 2 ≤ (r + 1) * (r + 2) := by nlinarith
  have h2 : (r + 1) * (r + 2) ≤ 2 * (r + 1) ^ 2 := by nlinarith
  constructor
  · exact Nat.div_le_div_right h1
  · omega

/-! ### Construction 3: Exponential Ball Growth (`V_r(0) ≥ 2^r ≥ 2^(r / 2)`) -/

/-- BFS binary-heap split position for round `n`. -/
def expPos (t : Nat) : Nat :=
  if t % 2 = 0 then
    let n := t / 2
    if n = 0 then 0
    else 2 * (n - 2 ^ Nat.log 2 n) + 1
  else 0

lemma expPos_lt (t : Nat) : expPos t < expectedLen t := by
  unfold expPos expectedLen
  by_cases he : t % 2 = 0
  · simp only [he, ↓reduceIte]
    by_cases hn : t / 2 = 0
    · simp only [hn, ↓reduceIte]; omega
    · simp only [hn, ↓reduceIte]
      have hpow_le : 2 ^ Nat.log 2 (t / 2) ≤ t / 2 := Nat.pow_log_le_self 2 hn
      have hlt_pow : t / 2 < 2 ^ (Nat.log 2 (t / 2) + 1) := Nat.lt_pow_succ_log_self (by decide) _
      rw [Nat.pow_succ] at hlt_pow
      omega
  · simp only [he, ↓reduceIte]; omega

/-- The BFS-split + flip-spine exponential-growth history. -/
def expHistory : SplitFlipHistory where
  pos := expPos
  pos_lt := expPos_lt

@[simp]
lemma expHistory_pos_odd (m : Nat) : expHistory.pos (2 * m + 1) = 0 := by
  have hmod : ¬ ((2 * m + 1) % 2 = 0) := by omega
  simp [expHistory, expPos, hmod]

lemma expHistory_pos_even_pos {n : Nat} (hn : n ≠ 0) :
    expHistory.pos (2 * n) = 2 * (n - 2 ^ Nat.log 2 n) + 1 := by
  simp [expHistory, expPos, hn]

/-- Exact closed-form producer & slot invariant for `expHistory.state (2 * n)` (`n ≥ 1`). -/
private lemma expHistory_state_at :
    ∀ n : Nat, 1 ≤ n →
      (∀ (h0 : 0 < (expHistory.state (2 * n)).length),
        ((expHistory.state (2 * n))[0]'h0).producer = some (2 * (n - 1) + 1) ∧
        ((expHistory.state (2 * n))[0]'h0).slot = false) ∧
      (∀ (idx : Nat) (hidx : idx < n) (hi : idx + 1 < (expHistory.state (2 * n)).length),
        let d := Nat.log 2 n
        let k := n - 2 ^ d
        let tok := (expHistory.state (2 * n))[idx + 1]'hi
        if idx < 2 * k then
          tok.producer = some (2 * (2 ^ d + idx / 2)) ∧ tok.slot = decide (idx % 2 = 1)
        else
          let m := 2 ^ d + (idx - k)
          tok.producer = some (2 * (m / 2)) ∧ tok.slot = decide (m % 2 = 1)) := by
  intro n hn
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      constructor
      · intro h0
        have hfl := expHistory.state_flip_getElem 0 0 h0
        simp only [expHistory_pos_odd, Nat.not_lt_zero, ↓reduceDIte, ↓reduceIte] at hfl
        simp [hfl]
      · intro idx hidx hi
        have : idx = 0 := by omega
        subst this
        have hfl := expHistory.state_flip_getElem 0 1 hi
        have hsp := expHistory.state_split_getElem 0 1
          (by rw [SplitFlipHistory.state_length]; simp [expectedLen])
        have hp0 : expHistory.pos 0 = 0 := rfl
        simp only [expHistory_pos_odd, Nat.not_lt_zero, ↓reduceDIte, one_ne_zero, ↓reduceIte] at hfl
        simp only [hp0, Nat.not_lt_zero, ↓reduceDIte, one_ne_zero, ↓reduceIte, zero_add] at hsp
        dsimp only
        rw [hfl, hsp]
        simp [Nat.log_one_right]
    | succ m' =>
      set n := m' + 1
      have hn1 : 1 ≤ n := by omega
      rcases ih hn1 with ⟨_, ih_rest⟩
      set d := Nat.log 2 n
      set k := n - 2 ^ d
      have hpow_le : 2 ^ d ≤ n := Nat.pow_log_le_self 2 (by omega)
      have hpow_lt : n < 2 ^ (d + 1) := Nat.lt_pow_succ_log_self (by decide) n
      have hpow_succ : 2 ^ (d + 1) = 2 ^ d * 2 := Nat.pow_succ 2 d
      have hk_lt : k < 2 ^ d := by omega
      have hpos_split : expHistory.pos (2 * n) = 2 * k + 1 := expHistory_pos_even_pos (by omega)
      constructor
      · intro h0
        have hfl := expHistory.state_flip_getElem n 0 h0
        simp [hfl]
      · intro idx hidx hi
        have hfl := expHistory.state_flip_getElem n (idx + 1) hi
        simp only [expHistory_pos_odd, Nat.not_lt_zero, ↓reduceDIte, Nat.add_eq_zero_iff,
          one_ne_zero, and_false, ↓reduceIte] at hfl
        have hsp := expHistory.state_split_getElem n (idx + 1)
          (by rw [SplitFlipHistory.state_length]; simp [expectedLen]; omega)
        simp only [hpos_split] at hsp
        have htok : (expHistory.state (2 * (n + 1)))[idx + 1]'hi =
            if h1 : idx < 2 * k then (expHistory.state (2 * n))[idx + 1]'(by
              rw [SplitFlipHistory.state_length]; simp [expectedLen]; omega)
            else if idx = 2 * k then
              ⟨((expHistory.state (2 * n))[2 * k + 1]'(by
                rw [SplitFlipHistory.state_length]; simp [expectedLen]; omega)).val,
               some (2 * n), false⟩
            else if idx = 2 * k + 1 then
              ⟨((expHistory.state (2 * n))[2 * k + 1]'(by
                rw [SplitFlipHistory.state_length]; simp [expectedLen]; omega)).val,
               some (2 * n), true⟩
            else (expHistory.state (2 * n))[idx]'(by
              rw [SplitFlipHistory.state_length]; simp [expectedLen]; omega) := by
          rw [hfl, hsp]
          by_cases h1 : idx < 2 * k
          · have h1' : idx + 1 < 2 * k + 1 := by omega
            simp [h1, h1']
          · have h1' : ¬ (idx + 1 < 2 * k + 1) := by omega
            by_cases h2 : idx = 2 * k
            · have h2' : idx + 1 = 2 * k + 1 := by omega
              simp [h1, h1', h2, h2']
            · have h2' : idx + 1 ≠ 2 * k + 1 := by omega
              by_cases h3 : idx = 2 * k + 1
              · have h3' : idx + 1 = 2 * k + 1 + 1 := by omega
                simp [h1, h1', h2, h2', h3, h3']
              · have h3' : idx + 1 ≠ 2 * k + 1 + 1 := by omega
                simp [h1, h1', h2, h2', h3, h3']
        dsimp only
        rw [htok]
        by_cases hroll : k + 1 < 2 ^ d
        · have hlog_eq : Nat.log 2 (n + 1) = d := by
            apply le_antisymm
            · have : n + 1 < 2 ^ (d + 1) := by omega
              exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) this)
            · exact Nat.le_log_of_pow_le (by decide) (by omega)
          rw [hlog_eq]
          have hk_eq : (n + 1) - 2 ^ d = k + 1 := by omega
          rw [hk_eq]
          by_cases h1 : idx < 2 * k
          · have h1' : idx < 2 * (k + 1) := by omega
            simp only [h1, h1', ↓reduceDIte, ↓reduceIte]
            have hprev := ih_rest idx (by omega)
              (by rw [SplitFlipHistory.state_length]; simp [expectedLen]; omega)
            simpa [d, k, h1] using hprev
          · by_cases h2 : idx = 2 * k
            · have h2' : idx < 2 * (k + 1) := by omega
              rw [if_pos h2', dif_neg h1, if_pos h2]
              constructor
              · change some (2 * n) = some (2 * (2 ^ d + idx / 2))
                congr 1; omega
              · simp [h2]
            · by_cases h3 : idx = 2 * k + 1
              · have h3' : idx < 2 * (k + 1) := by omega
                rw [if_pos h3', dif_neg h1, if_neg h2, if_pos h3]
                constructor
                · change some (2 * n) = some (2 * (2 ^ d + idx / 2))
                  congr 1; omega
                · simp [h3]
              · have h4 : ¬ (idx < 2 * (k + 1)) := by omega
                rw [if_neg h4, dif_neg h1, if_neg h2, if_neg h3]
                have hidx1 : idx - 1 < n := by omega
                have hprev := ih_rest (idx - 1) hidx1
                  (by rw [SplitFlipHistory.state_length]; simp [expectedLen]; omega)
                have hnotlt : ¬ (idx - 1 < 2 * k) := by omega
                have heq_sub : idx - 1 + 1 = idx := by omega
                have hprev' :
                    ((expHistory.state (2 * n))[idx]'(by
                      rw [SplitFlipHistory.state_length]; simp [expectedLen]; omega)).producer =
                      some (2 * ((2 ^ d + (idx - 1 - k)) / 2)) ∧
                    ((expHistory.state (2 * n))[idx]'(by
                      rw [SplitFlipHistory.state_length]; simp [expectedLen]; omega)).slot =
                      decide ((2 ^ d + (idx - 1 - k)) % 2 = 1) := by
                  simpa [d, k, hnotlt, heq_sub] using hprev
                have hsub_eq : idx - 1 - k = idx - (k + 1) := by omega
                simpa [hsub_eq] using hprev'
        · have hn_pow : n + 1 = 2 ^ (d + 1) := by omega
          have hlog_eq : Nat.log 2 (n + 1) = d + 1 := by
            rw [hn_pow, Nat.log_pow (by decide)]
          rw [hlog_eq]
          have hk_eq : (n + 1) - 2 ^ (d + 1) = 0 := by omega
          rw [hk_eq]
          simp only [mul_zero, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
          have hdiv_eq : (2 ^ (d + 1) + idx) / 2 = 2 ^ d + idx / 2 := by
            rw [hpow_succ]; omega
          have hmod_eq : (2 ^ (d + 1) + idx) % 2 = idx % 2 := by
            rw [hpow_succ]; omega
          simp only [hdiv_eq, hmod_eq]
          by_cases h1 : idx < 2 * k
          · simp only [h1, ↓reduceDIte]
            have hprev := ih_rest idx (by omega)
              (by rw [SplitFlipHistory.state_length]; simp [expectedLen]; omega)
            simpa [d, k, h1] using hprev
          · by_cases h2 : idx = 2 * k
            · rw [dif_neg h1, if_pos h2]
              constructor
              · change some (2 * n) = some (2 * (2 ^ d + idx / 2))
                congr 1; omega
              · simp [h2]
            · have h3 : idx = 2 * k + 1 := by omega
              rw [dif_neg h1, if_neg h2, if_pos h3]
              constructor
              · change some (2 * n) = some (2 * (2 ^ d + idx / 2))
                congr 1; omega
              · simp [h3]

/-- Binary-heap parent formula for `expHistory`: for every `n ≥ 1`, split `2 * n` has
parent `2 * (n / 2)` and slot `decide (n % 2 = 1)`. -/
lemma expHistory_parent_split (n : Nat) (hn : 1 ≤ n) :
    expHistory.parent (2 * n) = some (2 * (n / 2)) ∧
    expHistory.childSlot (2 * n) = decide (n % 2 = 1) := by
  set d := Nat.log 2 n
  set k := n - 2 ^ d
  have hpow_le : 2 ^ d ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hpow_lt : n < 2 ^ (d + 1) := Nat.lt_pow_succ_log_self (by decide) n
  have hpow_succ : 2 ^ (d + 1) = 2 ^ d * 2 := Nat.pow_succ 2 d
  have h2k_lt : 2 * k < n := by omega
  have hpos : expHistory.pos (2 * n) = 2 * k + 1 := expHistory_pos_even_pos (by omega)
  have h := (expHistory_state_at n hn).2 (2 * k) h2k_lt
    (by rw [SplitFlipHistory.state_length]; simp [expectedLen]; omega)
  have hm_eq : 2 ^ d + (2 * k - k) = n := by omega
  simpa [SplitFlipHistory.parent, SplitFlipHistory.childSlot, SplitFlipHistory.consumed,
    hpos, d, k, hm_eq] using h

/-- Flip-spine parent formula for `expHistory`. -/
lemma expHistory_parent_flip (n : Nat) :
    expHistory.parent (2 * n + 1) = some (if n = 0 then 0 else 2 * (n - 1) + 1) ∧
    expHistory.childSlot (2 * n + 1) = false := by
  cases n with
  | zero =>
    decide
  | succ m =>
    set n := m + 1
    have hpos_sp : expHistory.pos (2 * n) = 2 * (n - 2 ^ Nat.log 2 n) + 1 :=
      expHistory_pos_even_pos (by omega)
    have hgt0 : 0 < expHistory.pos (2 * n) := by rw [hpos_sp]; omega
    have hsp := expHistory.state_split_getElem n 0
      (by rw [SplitFlipHistory.state_length]; simp [expectedLen])
    simp only [hgt0, ↓reduceDIte] at hsp
    have h0 := (expHistory_state_at n (by omega)).1
      (by rw [SplitFlipHistory.state_length]; simp [expectedLen])
    simp only [SplitFlipHistory.parent, SplitFlipHistory.childSlot, SplitFlipHistory.consumed,
      expHistory_pos_odd]
    rw [hsp]
    simpa [n] using h0

/-- `expHistory` is fair: every split token and every flip token is consumed in finite time. -/
theorem expHistory_isFair : expHistory.IsFair := by
  constructor
  · intro e he
    have he2 : e = 2 * (e / 2) := by omega
    rw [he2]
    cases hm : e / 2 with
    | zero =>
      constructor
      · refine ⟨1, ?_⟩; simpa using expHistory_parent_flip 0
      · refine ⟨2, ?_⟩; simpa using expHistory_parent_split 1 le_rfl
    | succ m' =>
      set m := m' + 1
      constructor
      · refine ⟨2 * (2 * m), ?_⟩
        have h := expHistory_parent_split (2 * m) (by omega)
        simpa [Nat.mul_div_right m (by decide : 0 < 2)] using h
      · refine ⟨2 * (2 * m + 1), ?_⟩
        have h := expHistory_parent_split (2 * m + 1) (by omega)
        have hdiv : (2 * m + 1) / 2 = m := by omega
        have hmod : (2 * m + 1) % 2 = 1 := by omega
        simpa [hdiv, hmod] using h
  · intro e he
    have he2 : e = 2 * (e / 2) + 1 := by omega
    rw [he2]
    refine ⟨2 * (e / 2 + 1) + 1, ?_⟩
    simpa using expHistory_parent_flip (e / 2 + 1)

/-- Depth bound for split events in `expHistory`: every `n < 2^r` has `depth (2 * n) ≤ r`. -/
lemma expHistory_depth_split_le (r : Nat) :
    ∀ n < 2 ^ r, expHistory.depth (2 * n) ≤ r := by
  induction r with
  | zero =>
    intro n hn
    have : n = 0 := by omega
    subst this
    simp [expHistory.depth_zero]
  | succ k ih =>
    intro n hn
    cases n with
    | zero => simp [expHistory.depth_zero]
    | succ m =>
      have hpar := (expHistory_parent_split (m + 1) (by omega)).1
      rw [SplitFlipHistory.depth_of_parent expHistory hpar]
      have hdiv_lt : (m + 1) / 2 < 2 ^ k := by
        rw [Nat.pow_succ] at hn; omega
      have := ih ((m + 1) / 2) hdiv_lt
      omega

/-- Every rooted causal ball of `expHistory` is finite. -/
lemma expHistory_ball_finite (r : Nat) : (expHistory.ball r).Finite := by
  have hdepth_flip : ∀ n, expHistory.depth (2 * n + 1) = n + 1 := by
    intro n
    induction n with
    | zero =>
      have h := (expHistory_parent_flip 0).1
      simp only [↓reduceIte] at h
      rw [SplitFlipHistory.depth_of_parent expHistory h, expHistory.depth_zero]
    | succ m ih =>
      have h := (expHistory_parent_flip (m + 1)).1
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel] at h
      rw [SplitFlipHistory.depth_of_parent expHistory h, ih]
  have hdepth_split_ge : ∀ r n, expHistory.depth (2 * n) ≤ r → n < 2 ^ r := by
    intro r
    induction r with
    | zero =>
      intro n h
      cases n with
      | zero => decide
      | succ m =>
        have hpar := (expHistory_parent_split (m + 1) (by omega)).1
        rw [SplitFlipHistory.depth_of_parent expHistory hpar] at h
        omega
    | succ k ih =>
      intro n h
      cases n with
      | zero => exact Nat.pow_pos (by decide)
      | succ m =>
        have hpar := (expHistory_parent_split (m + 1) (by omega)).1
        rw [SplitFlipHistory.depth_of_parent expHistory hpar] at h
        have hsub := ih ((m + 1) / 2) (by omega)
        rw [Nat.pow_succ]
        omega
  apply Set.Finite.subset (Set.finite_lt_nat (2 * (2 ^ r + r + 1)))
  intro e he
  simp only [SplitFlipHistory.ball, Set.mem_ofPred_eq] at he
  simp only [Set.mem_ofPred_eq]
  have hpow_pos : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  rcases Nat.even_or_odd e with ⟨n, rfl⟩ | ⟨n, rfl⟩
  · have h2 : n + n = 2 * n := by omega
    rw [h2] at he ⊢
    have hlt := hdepth_split_ge r n he
    omega
  · rw [hdepth_flip] at he
    omega

/-- Target B (exponential ball growth): for every `r : ℕ`,
`V_r(0) ≥ 2^r` (and therefore `V_r(0) ≥ 2^(r / 2)`). -/
theorem expHistory_ballSize_ge_pow (r : Nat) :
    2 ^ r ≤ expHistory.ballSize r ∧ 2 ^ (r / 2) ≤ expHistory.ballSize r := by
  have hsub : (fun n => 2 * n) '' { n : Nat | n < 2 ^ r } ⊆ expHistory.ball r := by
    rintro e ⟨n, hn, rfl⟩
    exact expHistory_depth_split_le r n hn
  have hinj : Function.Injective (fun n : Nat => 2 * n) := fun a b h => by dsimp at h; omega
  have hcard_img : Set.ncard ((fun n => 2 * n) '' { n : Nat | n < 2 ^ r }) = 2 ^ r := by
    rw [Set.ncard_image_of_injective _ hinj]
    have : { n : Nat | n < 2 ^ r } = ((Finset.range (2 ^ r)) : Set Nat) := by
      ext n; simp
    rw [this, Set.ncard_coe_finset, Finset.card_range]
  have hge : 2 ^ r ≤ expHistory.ballSize r := by
    unfold SplitFlipHistory.ballSize
    calc 2 ^ r = Set.ncard ((fun n => 2 * n) '' { n : Nat | n < 2 ^ r }) := hcard_img.symm
      _ ≤ Set.ncard (expHistory.ball r) := Set.ncard_le_ncard hsub (expHistory_ball_finite r)
  refine ⟨hge, le_trans ?_ hge⟩
  exact Nat.pow_le_pow_right (by decide) (Nat.div_le_self r 2)

end Unification.Rewriting.ContinuumAmbiguity
