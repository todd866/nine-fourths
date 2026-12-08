import Unification.Rewriting.Basic

/-!
# Target C: Census of One-Rule Binary Semi-Thue Systems (Length ≤ 3) on Strings ≤ 8

Certifies the complete census of all 210 one-rule binary semi-Thue systems `u → v`
with `1 ≤ |u| ≤ 3` and `0 ≤ |v| ≤ 3` (196 non-erasing + 14 erasing; 12 unary-`0` +
12 unary-`1` + 186 mixed) on strings of length `≤ 8` (Grok #5 ii; Wolfram 2020
§5.1 pp. 202–204, §5.5 pp. 220–225, §5.7–5.8 pp. 229–234).

Three exact layers are proved:
1. **Unrestricted dependency posets (literal Grok #5 ii)**: **210 / 210** systems possess
   a dependency poset on strings of length `≤ 8` with at least two distinct linear
   extensions, proved universally via `u ++ u → v ++ u → v ++ v` (`every_box_rule_two_linearExtensions`).
2. **Complete (normal-form) reduction dependency posets on strings of length `≤ 8`**:
   **exact dichotomy (`complete_twoLinExt_iff_not_infix`)** — a rule admits a complete
   reduction on strings of length `≤ 8` with `≥ 2` linear extensions **if and only if**
   `¬ (u <:+: v)` (`u` is not a contiguous substring of `v`):
   - **162 / 210 YES**, certified by Rust-generated traces verified by kernel `decide`,
   - **48 / 210 NO**, proved universally (`no_complete_twoLinExt_of_infix`).
3. **Connected non-chain dependency posets on strings of length `≤ 8`**:
   **72 / 210** systems (all non-erasing) possess a 3-event causally connected non-chain
   (V-fork or Λ-join) with `≥ 2` linear extensions, certified by Rust-generated traces
   verified by kernel `decide`.
-/

namespace Unification.Rewriting.SemiThueCensus

open Unification.Rewriting

/-- All binary words of length `n`. -/
def wordsOfLen : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 =>
    (wordsOfLen n).map (false :: ·) ++ (wordsOfLen n).map (true :: ·)

/-- All binary LHS words of length `1 ≤ |u| ≤ 3` (14 words). -/
def lhsBox : List (List Bool) :=
  wordsOfLen 1 ++ wordsOfLen 2 ++ wordsOfLen 3

/-- All binary RHS words of length `0 ≤ |v| ≤ 3` (15 words). -/
def rhsBox : List (List Bool) :=
  wordsOfLen 0 ++ wordsOfLen 1 ++ wordsOfLen 2 ++ wordsOfLen 3

/-- All 210 one-rule binary semi-Thue systems `u → v` with `1 ≤ |u| ≤ 3, 0 ≤ |v| ≤ 3`. -/
def allBoxRules : List (Rule Bool) :=
  lhsBox.flatMap fun u => rhsBox.map fun v => Rule.mk u v

lemma mem_wordsOfLen_iff : ∀ (n : Nat) (w : List Bool), w ∈ wordsOfLen n ↔ w.length = n
  | 0, w => by
    simp only [wordsOfLen, List.mem_singleton, List.length_eq_zero_iff]
  | n + 1, w => by
    simp only [wordsOfLen, List.mem_append, List.mem_map]
    cases w with
    | nil => simp
    | cons b t =>
      cases b
      · simp [mem_wordsOfLen_iff n t]
      · simp [mem_wordsOfLen_iff n t]

theorem mem_allBoxRules_iff (r : Rule Bool) :
    r ∈ allBoxRules ↔ 1 ≤ r.lhs.length ∧ r.lhs.length ≤ 3 ∧ r.rhs.length ≤ 3 := by
  simp only [allBoxRules, lhsBox, rhsBox, List.mem_flatMap, List.mem_map, List.mem_append,
    mem_wordsOfLen_iff]
  constructor
  · rintro ⟨u, hu, v, hv, rfl⟩
    dsimp
    omega
  · rintro ⟨h1, h2, h3⟩
    refine ⟨r.lhs, by omega, r.rhs, by omega, ?_⟩
    cases r; rfl

set_option maxRecDepth 4096 in
theorem census_total_count : allBoxRules.length = 210 := by decide

set_option maxRecDepth 4096 in
theorem census_nonErasing_count :
    (allBoxRules.filter fun r => decide (1 ≤ r.rhs.length)).length = 196 := by decide

set_option maxRecDepth 4096 in
theorem census_complete_yes_count :
    allBoxRules.countP (fun r => !(r.lhs <:+: r.rhs)) = 162 := by decide

set_option maxRecDepth 4096 in
theorem census_complete_no_count :
    allBoxRules.countP (fun r => decide (r.lhs <:+: r.rhs)) = 48 := by decide

/-! ### Layer 1: Unrestricted dependency posets on strings of length ≤ 8 (210/210) -/

/-- A one-rule system `r` admits a valid trace on strings of length `≤ 8` whose causal
event poset has at least two distinct linear extensions. -/
def HasTwoLinExtLe8 (r : Rule Bool) : Prop :=
  ∃ (w₀ : List Bool) (steps : List StepSpec) (hvalid : traceValid [r] w₀ steps = true),
    (∀ w ∈ traceWords [r] w₀ steps, w.length ≤ 8) ∧
    ∃ π₁ π₂ : CausalDAG.LinearExtension (traceCausalDAG [r] w₀ steps hvalid),
      π₁.perm ≠ π₂.perm

/-- Helper: executing the two disjoint redexes `u ++ u → v ++ u → v ++ v` at positions
`0` and `|v|` produces two valid steps with `parents = [[], []]` and word log
`[u ++ u, v ++ u, v ++ v]`. -/
private lemma two_disjoint_redexes_run (r : Rule Bool) :
    let w₀ := r.lhs ++ r.lhs
    let steps := [StepSpec.mk 0 0, StepSpec.mk 0 r.rhs.length]
    traceValid [r] w₀ steps = true ∧
    traceWords [r] w₀ steps = [r.lhs ++ r.lhs, r.rhs ++ r.lhs, r.rhs ++ r.rhs] ∧
    traceParents [r] w₀ steps = [[], []] := by
  intro w₀ steps
  have hm0 : matchesAt r 0 (initTokens (r.lhs ++ r.lhs)) = true := by
    simp [matchesAt, initTokens, tokensWord, Function.comp_def]
  have happ0 : applyAt r 0 0 (initTokens (r.lhs ++ r.lhs)) =
      (r.rhs.map (fun a => Token.mk a (some 0)) ++ initTokens r.lhs, []) := by
    simp only [applyAt, List.drop_zero, List.take_zero, List.nil_append, initTokens,
      List.map_append, List.take_left', List.length_map]
    have hfm : (List.map (fun a => Token.mk a none) r.lhs).filterMap Token.producer = [] := by
      induction r.lhs with
      | nil => rfl
      | cons a t ih => simp [ih]
    simp [hfm]
  set ts1 : List (Token Bool) := r.rhs.map (fun a => Token.mk a (some 0)) ++ initTokens r.lhs
  have hm1 : matchesAt r r.rhs.length ts1 = true := by
    simp [matchesAt, ts1, initTokens, tokensWord, List.drop_left', Function.comp_def]
  have happ1 : applyAt r r.rhs.length 1 ts1 =
      (r.rhs.map (fun a => Token.mk a (some 0)) ++ r.rhs.map (fun a => Token.mk a (some 1)), []) := by
    simp only [applyAt, ts1, List.drop_left', List.length_map, List.take_left', initTokens]
    have hdrop : (List.map (fun a => Token.mk a (some 0)) r.rhs ++
        List.map (fun a => Token.mk a none) r.lhs).drop (r.rhs.length + r.lhs.length) = [] := by
      apply List.drop_eq_nil_of_le
      simp
    simp only [hdrop, List.append_nil, List.take_of_length_le (by simp : (List.map (fun a => Token.mk a none) r.lhs).length ≤ r.lhs.length)]
    have hfm : (List.map (fun a => Token.mk a none) r.lhs).filterMap Token.producer = [] := by
      induction r.lhs with
      | nil => rfl
      | cons a t ih => simp [ih]
    simp [hfm]
  have hw1 : tokensWord ts1 = r.rhs ++ r.lhs := by
    simp [ts1, tokensWord, initTokens, Function.comp_def]
  have hw2 : tokensWord (r.rhs.map (fun a => Token.mk a (some 0)) ++
      r.rhs.map (fun a => Token.mk a (some 1))) = r.rhs ++ r.rhs := by
    simp [tokensWord, Function.comp_def]
  simp [traceValid, traceWords, traceParents, runTrace, w₀, steps, runStepsAux,
    hm0, happ0, hm1, happ1, hw1, hw2]

/-- Target C (unrestricted, literal Grok #5 ii): **every** one-rule binary semi-Thue system
with `1 ≤ |u| ≤ 3` and `0 ≤ |v| ≤ 3` (all 210 rules) admits a dependency poset on strings
of length `≤ 8` with at least two distinct linear extensions. -/
theorem every_box_rule_two_linearExtensions (r : Rule Bool) (hr : r ∈ allBoxRules) :
    HasTwoLinExtLe8 r := by
  have ⟨_, hlhs, hrhs⟩ := (mem_allBoxRules_iff r).mp hr
  have ⟨hv, hwords, hpar⟩ := two_disjoint_redexes_run r
  refine ⟨r.lhs ++ r.lhs, [⟨0, 0⟩, ⟨0, r.rhs.length⟩], hv, ?_, ?_⟩
  · intro w hw
    rw [hwords] at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> simp <;> omega
  · apply CausalDAG.two_linearExtensions_of_no_edge_01 _ (by simp)
    simp [traceCausalDAG, hpar]

/-! ### Layer 2: Complete (normal-form) reduction dichotomy on strings ≤ 8 (162 YES / 48 NO) -/

/-- A one-rule system `r` admits a **complete** (normal-form) reduction on strings of
length `≤ 8` whose causal event poset has at least two distinct linear extensions. -/
def HasCompleteTwoLinExtLe8 (r : Rule Bool) : Prop :=
  ∃ (w₀ : List Bool) (steps : List StepSpec) (hvalid : traceValid [r] w₀ steps = true),
    traceComplete [r] w₀ steps = true ∧
    (∀ w ∈ traceWords [r] w₀ steps, w.length ≤ 8) ∧
    ∃ π₁ π₂ : CausalDAG.LinearExtension (traceCausalDAG [r] w₀ steps hvalid),
      π₁.perm ≠ π₂.perm

/-- Helper: after a non-empty valid trace of `[r]`, the final word contains `r.rhs` as an infix. -/
private lemma rhs_infix_finalWord_of_nonempty (r : Rule Bool) :
    ∀ (e : Nat) (ts : List (Token Bool)) (steps : List StepSpec),
      steps ≠ [] →
      (runStepsAux [r] e ts steps).2.1 = true →
      r.rhs <:+: tokensWord (runStepsAux [r] e ts steps).1
  | _, _, [], hne, _ => absurd rfl hne
  | e, ts, [sp], _, hok => by
    simp only [runStepsAux] at hok ⊢
    cases hg : ([r] : List (Rule Bool))[sp.ruleIdx]? with
    | none => simp [hg] at hok
    | some r' =>
      have hr' : r' = r := by
        have hmem := List.mem_of_getElem? hg
        simpa using hmem
      simp only [hg, hr'] at hok ⊢
      cases hm : matchesAt r sp.pos ts with
      | false => simp [hm] at hok
      | true =>
        simp only [hm, ↓reduceIte, applyAt, tokensWord, List.map_append, List.map_map,
          Function.comp_def, List.map_id']
        exact ⟨(ts.take sp.pos).map Token.val, (ts.drop (sp.pos + r.lhs.length)).map Token.val, rfl⟩
  | e, ts, sp :: sp' :: rest, _, hok => by
    simp only [runStepsAux] at hok ⊢
    cases hg : ([r] : List (Rule Bool))[sp.ruleIdx]? with
    | none => simp [hg] at hok
    | some r' =>
      simp only [hg] at hok ⊢
      cases hm : matchesAt r' sp.pos ts with
      | false => simp [hm] at hok
      | true =>
        simp only [hm, ↓reduceIte] at hok ⊢
        exact rhs_infix_finalWord_of_nonempty r (e + 1) (applyAt r' sp.pos e ts).1 (sp' :: rest)
          (by simp) hok

/-- Universal negative half (all 48 NO rules): if `u <:+: v`, then NO complete reduction
can ever take `≥ 1` step, so every complete causal poset is empty (`Fin 0`) and has only 1
linear extension. -/
theorem no_complete_twoLinExt_of_infix (r : Rule Bool) (hinf : r.lhs <:+: r.rhs) :
    ¬ HasCompleteTwoLinExtLe8 r := by
  rintro ⟨w₀, steps, hv, hcomp, _, π₁, π₂, hne⟩
  cases steps with
  | nil =>
    apply hne
    ext x
    exact Fin.elim0 x
  | cons sp rest =>
    have hnf_bool : isNormalFormBool [r] (tokensWord (traceFinalTokens [r] w₀ (sp :: rest))) = true := by
      simp only [traceComplete, Bool.and_eq_true] at hcomp
      exact hcomp.2
    have hnf : IsNormalForm [r] (tokensWord (traceFinalTokens [r] w₀ (sp :: rest))) :=
      (isNormalFormBool_eq_true_iff _ _).mp hnf_bool
    have hrhs_in : r.rhs <:+: tokensWord (traceFinalTokens [r] w₀ (sp :: rest)) :=
      rhs_infix_finalWord_of_nonempty r 0 (initTokens w₀) (sp :: rest) (by simp) hv
    have hlhs_in : r.lhs <:+: tokensWord (traceFinalTokens [r] w₀ (sp :: rest)) :=
      hinf.trans hrhs_in
    exact (isNormalForm_iff_not_infix [r] _).mp hnf r (by simp) hlhs_in

/-- Computable verifier for a complete-reduction certificate `(u, v, positions)` starting
from `u ++ u`: checks validity, normal-form termination, all intermediate lengths `≤ 8`,
length `≥ 2`, and `0 ∉ parents 1`. -/
def checkCompleteCert (cert : List Bool × List Bool × List Nat) : Bool :=
  let r : Rule Bool := ⟨cert.1, cert.2.1⟩
  let w₀ := cert.1 ++ cert.1
  let steps := cert.2.2.map (StepSpec.mk 0)
  decide (2 ≤ steps.length) &&
  traceComplete [r] w₀ steps &&
  (traceWords [r] w₀ steps).all (fun w => decide (w.length ≤ 8)) &&
  !(0 ∈ (traceParents [r] w₀ steps).getD 1 [])

theorem hasCompleteTwoLinExtLe8_of_checkCompleteCert (cert : List Bool × List Bool × List Nat)
    (hok : checkCompleteCert cert = true) :
    HasCompleteTwoLinExtLe8 ⟨cert.1, cert.2.1⟩ := by
  unfold checkCompleteCert at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not] at hok
  rcases hok with ⟨⟨⟨hlen2, hcomp⟩, hwords8⟩, hnot01⟩
  have hv : traceValid [⟨cert.1, cert.2.1⟩] (cert.1 ++ cert.1) (cert.2.2.map (StepSpec.mk 0)) = true := by
    simp only [traceComplete, Bool.and_eq_true] at hcomp
    exact hcomp.1
  refine ⟨cert.1 ++ cert.1, cert.2.2.map (StepSpec.mk 0), hv, hcomp, hwords8, ?_⟩
  apply CausalDAG.two_linearExtensions_of_no_edge_01 _ hlen2
  intro hmem
  simp only [traceCausalDAG, List.mem_pmap] at hmem
  rcases hmem with ⟨q, hq, hEq⟩
  have hq0 : q = 0 := congrArg Fin.val hEq
  exact hnot01 (hq0 ▸ hq)

-- Complete-reduction certificates (162 rules where ¬IsInfix u v)
def completeCerts : List (List Bool × List Bool × List Nat) := [
  ([false], [], [0, 0]),
  ([false], [true], [0, 1]),
  ([false], [true, true], [0, 2]),
  ([false], [true, true, true], [0, 3]),
  ([true], [], [0, 0]),
  ([true], [false], [0, 1]),
  ([true], [false, false], [0, 2]),
  ([true], [false, false, false], [0, 3]),
  ([false, false], [], [0, 0]),
  ([false, false], [false], [0, 1, 0]),
  ([false, false], [true], [0, 1]),
  ([false, false], [false, true], [0, 2]),
  ([false, false], [true, false], [0, 2]),
  ([false, false], [true, true], [0, 2]),
  ([false, false], [false, true, false], [0, 3, 2]),
  ([false, false], [false, true, true], [0, 3]),
  ([false, false], [true, false, true], [0, 3]),
  ([false, false], [true, true, false], [0, 3]),
  ([false, false], [true, true, true], [0, 3]),
  ([false, true], [], [0, 0]),
  ([false, true], [false], [0, 1]),
  ([false, true], [true], [0, 1]),
  ([false, true], [false, false], [0, 2]),
  ([false, true], [true, false], [0, 2, 1]),
  ([false, true], [true, true], [0, 2]),
  ([false, true], [false, false, false], [0, 3]),
  ([false, true], [true, false, false], [0, 3, 2, 1]),
  ([false, true], [true, true, false], [0, 3, 2, 4]),
  ([false, true], [true, true, true], [0, 3]),
  ([true, false], [], [0, 0]),
  ([true, false], [false], [0, 1]),
  ([true, false], [true], [0, 1]),
  ([true, false], [false, false], [0, 2]),
  ([true, false], [false, true], [0, 2, 1]),
  ([true, false], [true, true], [0, 2]),
  ([true, false], [false, false, false], [0, 3]),
  ([true, false], [false, false, true], [0, 3, 2, 4]),
  ([true, false], [false, true, true], [0, 3, 2, 1]),
  ([true, false], [true, true, true], [0, 3]),
  ([true, true], [], [0, 0]),
  ([true, true], [false], [0, 1]),
  ([true, true], [true], [0, 1, 0]),
  ([true, true], [false, false], [0, 2]),
  ([true, true], [false, true], [0, 2]),
  ([true, true], [true, false], [0, 2]),
  ([true, true], [false, false, false], [0, 3]),
  ([true, true], [false, false, true], [0, 3]),
  ([true, true], [false, true, false], [0, 3]),
  ([true, true], [true, false, false], [0, 3]),
  ([true, true], [true, false, true], [0, 3, 2]),
  ([false, false, false], [], [0, 0]),
  ([false, false, false], [false], [0, 1]),
  ([false, false, false], [true], [0, 1]),
  ([false, false, false], [false, false], [0, 2, 0, 0]),
  ([false, false, false], [false, true], [0, 2]),
  ([false, false, false], [true, false], [0, 2]),
  ([false, false, false], [true, true], [0, 2]),
  ([false, false, false], [false, false, true], [0, 3]),
  ([false, false, false], [false, true, false], [0, 3]),
  ([false, false, false], [false, true, true], [0, 3]),
  ([false, false, false], [true, false, false], [0, 3]),
  ([false, false, false], [true, false, true], [0, 3]),
  ([false, false, false], [true, true, false], [0, 3]),
  ([false, false, false], [true, true, true], [0, 3]),
  ([false, false, true], [], [0, 0]),
  ([false, false, true], [false], [0, 1]),
  ([false, false, true], [true], [0, 1]),
  ([false, false, true], [false, false], [0, 2]),
  ([false, false, true], [false, true], [0, 2]),
  ([false, false, true], [true, false], [0, 2]),
  ([false, false, true], [true, true], [0, 2]),
  ([false, false, true], [false, false, false], [0, 3]),
  ([false, false, true], [false, true, false], [0, 3, 2]),
  ([false, false, true], [false, true, true], [0, 3]),
  ([false, false, true], [true, false, false], [0, 3, 1]),
  ([false, false, true], [true, false, true], [0, 3]),
  ([false, false, true], [true, true, false], [0, 3]),
  ([false, false, true], [true, true, true], [0, 3]),
  ([false, true, false], [], [0, 0]),
  ([false, true, false], [false], [0, 1]),
  ([false, true, false], [true], [0, 1]),
  ([false, true, false], [false, false], [0, 2]),
  ([false, true, false], [false, true], [0, 2, 0]),
  ([false, true, false], [true, false], [0, 2, 1]),
  ([false, true, false], [true, true], [0, 2]),
  ([false, true, false], [false, false, false], [0, 3]),
  ([false, true, false], [false, false, true], [0, 3, 1, 2]),
  ([false, true, false], [false, true, true], [0, 3]),
  ([false, true, false], [true, false, false], [0, 3, 2, 1]),
  ([false, true, false], [true, false, true], [0, 3]),
  ([false, true, false], [true, true, false], [0, 3]),
  ([false, true, false], [true, true, true], [0, 3]),
  ([false, true, true], [], [0, 0]),
  ([false, true, true], [false], [0, 1]),
  ([false, true, true], [true], [0, 1]),
  ([false, true, true], [false, false], [0, 2]),
  ([false, true, true], [false, true], [0, 2]),
  ([false, true, true], [true, false], [0, 2]),
  ([false, true, true], [true, true], [0, 2]),
  ([false, true, true], [false, false, false], [0, 3]),
  ([false, true, true], [false, false, true], [0, 3]),
  ([false, true, true], [false, true, false], [0, 3]),
  ([false, true, true], [true, false, false], [0, 3]),
  ([false, true, true], [true, false, true], [0, 3, 1]),
  ([false, true, true], [true, true, false], [0, 3, 2]),
  ([false, true, true], [true, true, true], [0, 3]),
  ([true, false, false], [], [0, 0]),
  ([true, false, false], [false], [0, 1]),
  ([true, false, false], [true], [0, 1]),
  ([true, false, false], [false, false], [0, 2]),
  ([true, false, false], [false, true], [0, 2]),
  ([true, false, false], [true, false], [0, 2]),
  ([true, false, false], [true, true], [0, 2]),
  ([true, false, false], [false, false, false], [0, 3]),
  ([true, false, false], [false, false, true], [0, 3, 2]),
  ([true, false, false], [false, true, false], [0, 3, 1]),
  ([true, false, false], [false, true, true], [0, 3]),
  ([true, false, false], [true, false, true], [0, 3]),
  ([true, false, false], [true, true, false], [0, 3]),
  ([true, false, false], [true, true, true], [0, 3]),
  ([true, false, true], [], [0, 0]),
  ([true, false, true], [false], [0, 1]),
  ([true, false, true], [true], [0, 1]),
  ([true, false, true], [false, false], [0, 2]),
  ([true, false, true], [false, true], [0, 2, 1]),
  ([true, false, true], [true, false], [0, 2, 0]),
  ([true, false, true], [true, true], [0, 2]),
  ([true, false, true], [false, false, false], [0, 3]),
  ([true, false, true], [false, false, true], [0, 3]),
  ([true, false, true], [false, true, false], [0, 3]),
  ([true, false, true], [false, true, true], [0, 3, 2, 1]),
  ([true, false, true], [true, false, false], [0, 3]),
  ([true, false, true], [true, true, false], [0, 3, 1, 2]),
  ([true, false, true], [true, true, true], [0, 3]),
  ([true, true, false], [], [0, 0]),
  ([true, true, false], [false], [0, 1]),
  ([true, true, false], [true], [0, 1]),
  ([true, true, false], [false, false], [0, 2]),
  ([true, true, false], [false, true], [0, 2]),
  ([true, true, false], [true, false], [0, 2]),
  ([true, true, false], [true, true], [0, 2]),
  ([true, true, false], [false, false, false], [0, 3]),
  ([true, true, false], [false, false, true], [0, 3]),
  ([true, true, false], [false, true, false], [0, 3]),
  ([true, true, false], [false, true, true], [0, 3, 1]),
  ([true, true, false], [true, false, false], [0, 3]),
  ([true, true, false], [true, false, true], [0, 3, 2]),
  ([true, true, false], [true, true, true], [0, 3]),
  ([true, true, true], [], [0, 0]),
  ([true, true, true], [false], [0, 1]),
  ([true, true, true], [true], [0, 1]),
  ([true, true, true], [false, false], [0, 2]),
  ([true, true, true], [false, true], [0, 2]),
  ([true, true, true], [true, false], [0, 2]),
  ([true, true, true], [true, true], [0, 2, 0, 0]),
  ([true, true, true], [false, false, false], [0, 3]),
  ([true, true, true], [false, false, true], [0, 3]),
  ([true, true, true], [false, true, false], [0, 3]),
  ([true, true, true], [false, true, true], [0, 3]),
  ([true, true, true], [true, false, false], [0, 3]),
  ([true, true, true], [true, false, true], [0, 3]),
  ([true, true, true], [true, true, false], [0, 3]),
]

-- Connected non-chain certificates (72 rules)
def connectedCerts : List (List Bool × List Bool × List Bool × List Nat) := [
  ([false], [false, false], [false], [0, 0, 2]),
  ([false], [false, false, false], [false], [0, 0, 3]),
  ([false], [false, false, true], [false], [0, 0, 3]),
  ([false], [false, true, false], [false], [0, 0, 4]),
  ([false], [true, false, false], [false], [0, 1, 4]),
  ([true], [true, true], [true], [0, 0, 2]),
  ([true], [false, true, true], [true], [0, 1, 4]),
  ([true], [true, false, true], [true], [0, 0, 4]),
  ([true], [true, true, false], [true], [0, 0, 3]),
  ([true], [true, true, true], [true], [0, 0, 3]),
  ([false, false], [false], [false, false, false, false], [0, 1, 0]),
  ([false, false], [false, false], [false, false, false, false], [0, 2, 1]),
  ([false, false], [false, false, false], [false, false, false], [0, 0, 3]),
  ([false, false], [false, true, false], [false, false, false, false], [0, 3, 2]),
  ([false, true], [true, false], [false, false, true, true], [1, 0, 2]),
  ([false, true], [false, true, false], [false, true, true], [0, 0, 3]),
  ([false, true], [true, false, false], [false, false, true, true], [1, 0, 4]),
  ([false, true], [true, false, true], [false, false, true], [1, 0, 3]),
  ([false, true], [true, true, false], [false, false, true, true], [1, 0, 4]),
  ([true, false], [false, true], [true, false, true, false], [0, 2, 1]),
  ([true, false], [false, false, true], [true, false, true, false], [0, 3, 2]),
  ([true, false], [false, true, false], [true, true, false], [1, 0, 3]),
  ([true, false], [false, true, true], [true, false, true, false], [0, 3, 2]),
  ([true, false], [true, false, true], [true, false, false], [0, 0, 3]),
  ([true, true], [true], [true, true, true, true], [0, 1, 0]),
  ([true, true], [true, true], [true, true, true, true], [0, 2, 1]),
  ([true, true], [true, false, true], [true, true, true, true], [0, 3, 2]),
  ([true, true], [true, true, true], [true, true, true], [0, 0, 3]),
  ([false, false, false], [false], [false, false, false, false, false, false, false], [0, 1, 0]),
  ([false, false, false], [false, false], [false, false, false, false, false, false], [0, 2, 0]),
  ([false, false, false], [false, false, false], [false, false, false, false, false, false], [0, 3, 1]),
  ([false, false, false], [false, true, false], [false, false, false, false, false, false, false], [0, 4, 2]),
  ([false, false, true], [false], [false, false, true, false, false, true, true], [0, 1, 0]),
  ([false, false, true], [true, false], [false, false, false, false, true, false, true], [2, 0, 2]),
  ([false, false, true], [false, true, false], [false, false, false, true, false, true], [1, 0, 3]),
  ([false, false, true], [true, false, false], [false, false, false, false, true, true], [2, 0, 3]),
  ([false, false, true], [true, true, false], [false, false, false, false, true, false, true], [2, 0, 4]),
  ([false, true, false], [false], [false, true, false, true, false, true, false], [0, 2, 0]),
  ([false, true, false], [false, false], [false, true, false, true, false, true, false], [0, 3, 1]),
  ([false, true, false], [false, true], [false, true, false, false, true, false], [0, 2, 0]),
  ([false, true, false], [true, false], [false, true, false, false, true, false], [0, 2, 1]),
  ([false, true, false], [false, false, false], [false, true, false, true, false, true, false], [0, 4, 2]),
  ([false, true, false], [false, false, true], [false, true, false, false, true, false], [0, 3, 1]),
  ([false, true, false], [false, true, false], [false, true, false, true, false, true, false], [0, 4, 2]),
  ([false, true, false], [true, false, false], [false, false, true, false, true, false], [1, 0, 3]),
  ([false, true, true], [true], [false, false, true, true, false, true, true], [1, 2, 0]),
  ([false, true, true], [true, false], [false, true, false, true, true, true, true], [2, 0, 2]),
  ([false, true, true], [true, false, false], [false, true, false, true, true, true, true], [2, 0, 4]),
  ([false, true, true], [true, false, true], [false, true, false, true, true, true], [2, 0, 3]),
  ([false, true, true], [true, true, false], [false, false, true, true, true, true], [1, 0, 3]),
  ([true, false, false], [false], [true, true, false, false, true, false, false], [1, 2, 0]),
  ([true, false, false], [false, true], [true, false, false, false, true, false, false], [0, 3, 1]),
  ([true, false, false], [false, false, true], [true, false, false, true, false, false], [0, 3, 2]),
  ([true, false, false], [false, true, false], [true, false, false, true, false, false], [0, 3, 1]),
  ([true, false, false], [false, true, true], [true, false, false, false, true, false, false], [0, 4, 2]),
  ([true, false, true], [true], [true, false, true, false, true, false, true], [0, 2, 0]),
  ([true, false, true], [false, true], [true, false, true, true, false, true], [0, 2, 1]),
  ([true, false, true], [true, false], [true, false, true, true, false, true], [0, 2, 0]),
  ([true, false, true], [true, true], [true, false, true, false, true, false, true], [0, 3, 1]),
  ([true, false, true], [false, true, true], [true, false, true, true, false, true], [0, 3, 2]),
  ([true, false, true], [true, false, true], [true, false, true, false, true, false, true], [0, 4, 2]),
  ([true, false, true], [true, true, false], [true, false, true, false, true, true], [2, 0, 3]),
  ([true, false, true], [true, true, true], [true, false, true, false, true, false, true], [0, 4, 2]),
  ([true, true, false], [true], [true, true, false, true, true, false, false], [0, 1, 0]),
  ([true, true, false], [false, true], [true, true, false, true, true, true, false], [0, 3, 1]),
  ([true, true, false], [false, false, true], [true, true, false, true, true, true, false], [0, 4, 2]),
  ([true, true, false], [false, true, true], [true, true, false, true, true, false], [0, 3, 1]),
  ([true, true, false], [true, false, true], [true, true, false, true, true, false], [0, 3, 2]),
  ([true, true, true], [true], [true, true, true, true, true, true, true], [0, 1, 0]),
  ([true, true, true], [true, true], [true, true, true, true, true, true], [0, 2, 0]),
  ([true, true, true], [true, false, true], [true, true, true, true, true, true, true], [0, 4, 2]),
  ([true, true, true], [true, true, true], [true, true, true, true, true, true], [0, 3, 1]),
]


/-- All 162 Rust-generated complete-reduction certificates pass kernel verification. -/
theorem completeCerts_valid : completeCerts.all checkCompleteCert = true := by decide

/-- The 162 rules in `completeCerts` equal `allBoxRules.filter (fun r => !(r.lhs <:+: r.rhs))`. -/
theorem completeCerts_cover :
    completeCerts.map (fun c => Rule.mk c.1 c.2.1) =
    allBoxRules.filter (fun r => !(r.lhs <:+: r.rhs)) := by
  decide

/-- Target C (exact complete-reduction dichotomy on all 210 rules):
a one-rule binary semi-Thue system with `1 ≤ |u| ≤ 3, 0 ≤ |v| ≤ 3` admits a complete
reduction on strings of length `≤ 8` with `≥ 2` linear extensions **if and only if**
`u` is not a contiguous substring of `v` (162 YES, 48 NO). -/
theorem complete_twoLinExt_iff_not_infix (r : Rule Bool) (hr : r ∈ allBoxRules) :
    HasCompleteTwoLinExtLe8 r ↔ ¬ (r.lhs <:+: r.rhs) := by
  constructor
  · intro h hinf
    exact no_complete_twoLinExt_of_infix r hinf h
  · intro hnotinf
    have hmem_filt : r ∈ allBoxRules.filter (fun r => !(r.lhs <:+: r.rhs)) := by
      rw [List.mem_filter]
      exact ⟨hr, by simp [hnotinf]⟩
    rw [← completeCerts_cover, List.mem_map] at hmem_filt
    obtain ⟨c, hc_mem, hc_eq⟩ := hmem_filt
    have hok := (List.all_eq_true.mp completeCerts_valid) c hc_mem
    have hres := hasCompleteTwoLinExtLe8_of_checkCompleteCert c hok
    rwa [hc_eq] at hres

/-! ### Layer 3: Connected non-chain dependency posets on strings ≤ 8 (72 certified rules) -/

/-- A 3-event causal DAG is a connected non-chain if it is either:
- a V-fork (`0 → 1`, `0 → 2`, with `1 ∉ parents 2`), or
- a Λ-join (`0 → 2`, `1 → 2`, with `0 ∉ parents 1`). -/
def IsConnected3NonChain (G : CausalDAG 3) : Prop :=
  ((⟨0, by omega⟩ : Fin 3) ∈ G.parents ⟨1, by omega⟩ ∧
   (⟨0, by omega⟩ : Fin 3) ∈ G.parents ⟨2, by omega⟩ ∧
   (⟨1, by omega⟩ : Fin 3) ∉ G.parents ⟨2, by omega⟩) ∨
  ((⟨0, by omega⟩ : Fin 3) ∈ G.parents ⟨2, by omega⟩ ∧
   (⟨1, by omega⟩ : Fin 3) ∈ G.parents ⟨2, by omega⟩ ∧
   (⟨0, by omega⟩ : Fin 3) ∉ G.parents ⟨1, by omega⟩)

/-- Every V-fork or Λ-join on 3 events admits two distinct linear extensions (`id` and a swap). -/
theorem two_linearExtensions_of_isConnected3NonChain (G : CausalDAG 3)
    (h : IsConnected3NonChain G) :
    ∃ π₁ π₂ : CausalDAG.LinearExtension G, π₁.perm ≠ π₂.perm := by
  rcases h with ⟨_, _, h12⟩ | ⟨_, _, h01⟩
  · -- V-fork: `id` and `swap 1 2` are distinct linear extensions
    let o : Fin 3 := ⟨1, by omega⟩
    let t : Fin 3 := ⟨2, by omega⟩
    have ho : o.val = 1 := rfl
    have ht : t.val = 2 := rfl
    let π₂ : CausalDAG.LinearExtension G :=
      { perm := Equiv.swap o t
        monotone := fun a b hle => by
          have hnot12 : ¬ G.le o t := by
            intro hlt
            rcases Relation.ReflTransGen.cases_tail hlt with hEq | ⟨p, hop, hpt⟩
            · have := congrArg Fin.val hEq; omega
            · have hp1 : o.val ≤ p.val := G.le_val_le hop
              have hp2 : p.val < t.val := G.acyclic t p hpt
              have hp_eq : p = o := Fin.ext (by omega)
              subst hp_eq
              exact h12 hpt
          have hval : a.val ≤ b.val := G.le_val_le hle
          fin_cases a <;> fin_cases b
          · exact le_rfl
          · decide
          · decide
          · simp at hval
          · exact le_rfl
          · exact absurd hle hnot12
          · simp at hval
          · simp at hval
          · exact le_rfl }
    refine ⟨G.idLinearExtension, π₂, ?_⟩
    intro hEq
    have h1 := congrArg (fun e => (e o).val) hEq
    simp [CausalDAG.idLinearExtension, π₂, Equiv.swap_apply_left, o, t] at h1
  · exact CausalDAG.two_linearExtensions_of_no_edge_01 G (by omega) h01

/-- A one-rule system `r` admits a connected 3-event non-chain dependency poset on strings
of length `≤ 8` (hence `≥ 2` linear extensions within a single connected component). -/
def HasConnected3NonChainLe8 (r : Rule Bool) : Prop :=
  ∃ (w₀ : List Bool) (sp₀ sp₁ sp₂ : StepSpec)
    (hvalid : traceValid [r] w₀ [sp₀, sp₁, sp₂] = true),
    (∀ w ∈ traceWords [r] w₀ [sp₀, sp₁, sp₂], w.length ≤ 8) ∧
    IsConnected3NonChain (traceCausalDAG [r] w₀ [sp₀, sp₁, sp₂] hvalid) ∧
    ∃ π₁ π₂ : CausalDAG.LinearExtension (traceCausalDAG [r] w₀ [sp₀, sp₁, sp₂] hvalid),
      π₁.perm ≠ π₂.perm

/-- Computable verifier for a 3-event connected non-chain certificate `(u, v, w₀, positions)`. -/
def checkConnectedCert (cert : List Bool × List Bool × List Bool × List Nat) : Bool :=
  let r : Rule Bool := ⟨cert.1, cert.2.1⟩
  let w₀ := cert.2.2.1
  let steps := cert.2.2.2.map (StepSpec.mk 0)
  let ps := traceParents [r] w₀ steps
  decide (steps.length = 3) &&
  traceValid [r] w₀ steps &&
  (traceWords [r] w₀ steps).all (fun w => decide (w.length ≤ 8)) &&
  (((0 ∈ ps.getD 1 []) && (0 ∈ ps.getD 2 []) && !(1 ∈ ps.getD 2 [])) ||
   ((0 ∈ ps.getD 2 []) && (1 ∈ ps.getD 2 []) && !(0 ∈ ps.getD 1 [])))

theorem hasConnected3NonChainLe8_of_checkConnectedCert
    (cert : List Bool × List Bool × List Bool × List Nat)
    (hok : checkConnectedCert cert = true) :
    HasConnected3NonChainLe8 ⟨cert.1, cert.2.1⟩ := by
  unfold checkConnectedCert at hok
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not] at hok
  rcases hok with ⟨⟨⟨hlen3, hv⟩, hwords8⟩, hconn⟩
  rcases cert with ⟨u, v, w₀, pos⟩
  simp only [List.length_map] at hlen3
  rcases pos with _ | ⟨p₀, _ | ⟨p₁, _ | ⟨p₂, _ | _⟩⟩⟩ <;> simp at hlen3
  set r : Rule Bool := ⟨u, v⟩
  set steps : List StepSpec := [⟨0, p₀⟩, ⟨0, p₁⟩, ⟨0, p₂⟩]
  have hmem_iff : ∀ (e p : Fin 3),
      p ∈ (traceCausalDAG [r] w₀ steps hv).parents e ↔
      p.val ∈ (traceParents [r] w₀ steps).getD e.val [] := by
    intro e p
    simp only [traceCausalDAG, List.mem_pmap]
    constructor
    · rintro ⟨q, hq, hEq⟩
      have : q = p.val := congrArg Fin.val hEq
      exact this ▸ hq
    · intro hp
      exact ⟨p.val, hp, Fin.ext rfl⟩
  have hdag_conn : IsConnected3NonChain (traceCausalDAG [r] w₀ steps hv) := by
    rcases hconn with ⟨⟨h01, h02⟩, hnot12⟩ | ⟨⟨h02, h12⟩, hnot01⟩
    · left
      exact ⟨(hmem_iff ⟨1, by omega⟩ ⟨0, by omega⟩).mpr h01,
             (hmem_iff ⟨2, by omega⟩ ⟨0, by omega⟩).mpr h02,
             fun h => hnot12 ((hmem_iff ⟨2, by omega⟩ ⟨1, by omega⟩).mp h)⟩
    · right
      exact ⟨(hmem_iff ⟨2, by omega⟩ ⟨0, by omega⟩).mpr h02,
             (hmem_iff ⟨2, by omega⟩ ⟨1, by omega⟩).mpr h12,
             fun h => hnot01 ((hmem_iff ⟨1, by omega⟩ ⟨0, by omega⟩).mp h)⟩
  exact ⟨w₀, ⟨0, p₀⟩, ⟨0, p₁⟩, ⟨0, p₂⟩, hv, hwords8, hdag_conn,
    two_linearExtensions_of_isConnected3NonChain _ hdag_conn⟩

/-- All 72 Rust-generated connected non-chain certificates are distinct box rules and pass kernel verification. -/
theorem connectedCerts_length : connectedCerts.length = 72 := by decide
theorem connectedCerts_valid : connectedCerts.all checkConnectedCert = true := by decide
theorem connectedCerts_nodup_rules : (connectedCerts.map fun c => (c.1, c.2.1)).Nodup := by decide
theorem connectedCerts_in_box :
    connectedCerts.all (fun c => decide (Rule.mk c.1 c.2.1 ∈ allBoxRules)) = true := by decide

/-- Every rule in `connectedCerts` (72 distinct box rules) satisfies `HasConnected3NonChainLe8`. -/
theorem connected_nonchain_certified_rules (c : List Bool × List Bool × List Bool × List Nat)
    (hc : c ∈ connectedCerts) :
    HasConnected3NonChainLe8 ⟨c.1, c.2.1⟩ :=
  hasConnected3NonChainLe8_of_checkConnectedCert c (List.all_eq_true.mp connectedCerts_valid c hc)

end Unification.Rewriting.SemiThueCensus
