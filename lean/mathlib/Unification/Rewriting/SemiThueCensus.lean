import Unification.Rewriting.Basic

/-!
# Target C: Census of One-Rule Binary Semi-Thue Systems (Length ≤ 3) on Strings ≤ 8

Certifies the census of all 210 one-rule binary semi-Thue systems `u → v` with
`1 ≤ |u| ≤ 3` and `0 ≤ |v| ≤ 3` (196 non-erasing + 14 erasing; 12 unary-`0` +
12 unary-`1` + 186 mixed; 120 self-overlap-free LHS) on strings of length `≤ 8`
(Wolfram 2020 §5.1 pp. 202–204, §5.5 pp. 220–225, §5.7–5.8 pp. 229–234).

Three exact Lean dichotomies/results and one combinatorial count are proved:
1. **Unrestricted dependency posets (`HasTwoLinExtLe8`)**: **210 / 210** systems possess
   a dependency poset on strings of length `≤ 8` with at least two distinct linear
   extensions, proved universally via `u ++ u → v ++ u → v ++ v`
   (`every_box_rule_two_linearExtensions`).
2. **Complete (normal-form) reduction dependency posets on strings of length `≤ 8`
   (`HasCompleteTwoLinExtLe8`)**: **exact dichotomy (`complete_twoLinExt_iff_not_infix`)** —
   a rule admits a complete reduction on strings of length `≤ 8` with `≥ 2` linear
   extensions **if and only if** `¬ (u <:+: v)` (`u` is not a contiguous substring of `v`):
   - **162 / 210 YES**, certified by Rust-generated traces verified by kernel `decide`,
   - **48 / 210 NO**, proved universally (`no_complete_twoLinExt_of_infix`).
3. **3-event causally connected non-chain dependency posets (`HasConnected3NonChainLe8`
   and unbounded `HasConnected3NonChain`)**: **exact dichotomy
   (`connected3Le8_iff_vfork_or_lambdajoin`, `connected3_iff_vfork_or_lambdajoin`)** —
   a rule in the box admits a 3-event V-fork or Λ-join (on strings `≤ 8`, or on strings of
   any length) **if and only if** `canVForkBool u v = true ∨ canLambdaJoinBool u v = true`:
   - **72 / 210 YES** (all non-erasing), certified by kernel-verified 3-event traces on
     strings `≤ 8`,
   - **138 / 210 NO**, proved algebraically for all string lengths (`vfork_or_lambdajoin_of_hasConnected3NonChain`).
   (Note: absence of `≥ 4`-event connected non-chains among those 138 rules is **not**
   proved here; `rust/src/bin/rewriting_census.rs` checks up to 5 events on strings `≤ 8`
   as a bounded computational illustration.)
4. **Combinatorial counts**: **120 / 210** rules have self-overlap-free LHS (`census_noSelfOverlap_count`),
   and active-alphabet counts are `12 + 12 + 186 = 210`. Causal-graph invariance of
   self-overlap-free rules is not formalized here.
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

/-- Combinatorial self-overlap check on a word `u`: there exists `1 ≤ k < |u|` such that
the suffix `u.drop k` equals the prefix `u.take (|u| - k)`. Purely a word-combinatorics
predicate (Wolfram 2020 §5.5 p. 221 notes non-overlapping LHSs eliminate branch-pair
overlaps; causal-graph invariance is not formalized here). -/
def hasSelfOverlapBool (u : List Bool) : Bool :=
  (List.range u.length).any fun k =>
    decide (1 ≤ k) && decide (u.drop k = u.take (u.length - k))

/-- Active-alphabet classifiers for a binary rule `u → v`. -/
def isUnaryFalseRule (r : Rule Bool) : Bool :=
  (r.lhs ++ r.rhs).all (fun b => !b)

def isUnaryTrueRule (r : Rule Bool) : Bool :=
  (r.lhs ++ r.rhs).all (fun b => b)

def isMixedRule (r : Rule Bool) : Bool :=
  !isUnaryFalseRule r && !isUnaryTrueRule r

private lemma countP_allBoxRules (p : Rule Bool → Bool) :
    allBoxRules.countP p = (lhsBox.map fun u => rhsBox.countP (fun v => p ⟨u, v⟩)).sum := by
  simp only [allBoxRules, List.countP_flatMap]
  rfl

theorem census_total_count : allBoxRules.length = 210 := by
  simp only [allBoxRules, List.length_flatMap, List.length_map]
  decide

theorem census_nonErasing_count :
    (allBoxRules.filter fun r => decide (1 ≤ r.rhs.length)).length = 196 := by
  rw [← List.countP_eq_length_filter, countP_allBoxRules]
  decide

theorem census_complete_yes_count :
    allBoxRules.countP (fun r => !(r.lhs <:+: r.rhs)) = 162 := by
  rw [countP_allBoxRules]
  decide

theorem census_complete_no_count :
    allBoxRules.countP (fun r => decide (r.lhs <:+: r.rhs)) = 48 := by
  rw [countP_allBoxRules]
  decide

theorem census_noSelfOverlap_count :
    allBoxRules.countP (fun r => !hasSelfOverlapBool r.lhs) = 120 := by
  rw [countP_allBoxRules]
  decide

theorem census_alphabet_split :
    allBoxRules.countP isUnaryFalseRule = 12 ∧
    allBoxRules.countP isUnaryTrueRule = 12 ∧
    allBoxRules.countP isMixedRule = 186 := by
  rw [countP_allBoxRules, countP_allBoxRules, countP_allBoxRules]
  decide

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

/-- Target C (unrestricted): **every** one-rule binary semi-Thue system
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
        simp only [↓reduceIte, applyAt, tokensWord, List.map_append, List.map_map,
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

/-! ### Exact 3-event connected non-chain dichotomy (72 YES / 138 NO, unbounded string length) -/

/-- Unbounded 3-event connected non-chain (no string-length cap): `r` admits a valid
3-event trace whose causal DAG is a V-fork or Λ-join. -/
def HasConnected3NonChain (r : Rule Bool) : Prop :=
  ∃ (w₀ : List Bool) (sp₀ sp₁ sp₂ : StepSpec)
    (hvalid : traceValid [r] w₀ [sp₀, sp₁, sp₂] = true),
    IsConnected3NonChain (traceCausalDAG [r] w₀ [sp₀, sp₁, sp₂] hvalid)

/-- Computable necessary (and on the 210-rule box, exact) condition for a 3-event V-fork
(`0 → 1`, `0 → 2`, `1 ∉ parents 2`): `v` splits as `v₁ ++ v₂` (`v₁, v₂ ≠ []`) such that
`u` either occurs inside `v₁` or has `v₁` as a suffix, AND `u` either occurs inside `v₂`
or has a non-empty suffix of `v₂` as a prefix. -/
def canVForkBool (u v : List Bool) : Bool :=
  (List.range v.length).any fun cut =>
    decide (1 ≤ cut) &&
    let v1 := v.take cut
    let v2 := v.drop cut
    (decide (u <:+: v1) || decide (v1 <:+ u)) &&
    (decide (u <:+: v2) ||
      (List.range v2.length).any fun k => decide ((v2.drop k) <+: u))

/-- Computable necessary (and on the 210-rule box, exact) condition for a 3-event Λ-join
(`0 → 2`, `1 → 2`, `0 ∉ parents 1`): `v ≠ []` and `u` contains two disjoint non-empty
intervals matching a suffix `s` of `v` (all of `v` if preceded by tokens in `u`) and a
prefix `p` of `v` (all of `v` if followed by tokens in `u`). -/
def canLambdaJoinBool (u v : List Bool) : Bool :=
  decide (1 ≤ v.length) &&
  (List.range u.length).any fun ia =>
    (List.range (u.length + 1)).any fun jb =>
      decide (ia < jb) &&
      (List.range (v.length + 1)).any fun ls =>
        decide (1 ≤ ls) &&
        (decide (ia = 0) || decide (ls = v.length)) &&
        (List.range (v.length + 1)).any fun lp =>
          decide (1 ≤ lp) &&
          (decide (jb = u.length) || decide (lp = v.length)) &&
          decide (ia + ls + lp ≤ jb) &&
          decide ((u.drop ia).take ls = v.drop (v.length - ls)) &&
          decide ((u.drop (jb - lp)).take lp = v.take lp)

private lemma mem_slice_of_idx {α : Type*} (xs : List α) (s m idx : Nat)
    (hs : s ≤ idx) (he : idx < s + m) (hlt : idx < xs.length) :
    xs[idx] ∈ (xs.drop s).take m := by
  have h1 : idx - s < ((xs.drop s).take m).length := by simp; omega
  have hmem : ((xs.drop s).take m)[idx - s] ∈ (xs.drop s).take m := List.getElem_mem h1
  simpa [List.getElem_take, List.getElem_drop, Nat.add_sub_cancel' hs] using hmem

private lemma slice_disjoint_block (A B D : List (Token Bool)) (k s m : Nat)
    (hB : ∀ t ∈ B, t.producer = some k)
    (hBne : 1 ≤ B.length)
    (hm : 1 ≤ m)
    (_hle : s + m ≤ (A ++ B ++ D).length)
    (hno : ∀ t ∈ ((A ++ B ++ D).drop s).take m, t.producer ≠ some k) :
    s + m ≤ A.length ∨ A.length + B.length ≤ s := by
  by_contra h
  push Not at h
  obtain ⟨h1, h2⟩ := h
  let idx := max s A.length
  have hs : s ≤ idx := Nat.le_max_left _ _
  have hA : A.length ≤ idx := Nat.le_max_right _ _
  have hlt_sm : idx < s + m := by omega
  have hlt_AB : idx < A.length + B.length := by omega
  have hlt_all : idx < (A ++ B ++ D).length := by simp; omega
  have hin_slice : (A ++ B ++ D)[idx] ∈ ((A ++ B ++ D).drop s).take m :=
    mem_slice_of_idx (A ++ B ++ D) s m idx hs hlt_sm hlt_all
  have heq_B : (A ++ B ++ D)[idx] = B[idx - A.length]'(by omega) := by
    have h1 : (A ++ B ++ D)[idx] = (A ++ B)[idx]'(by simp; omega) :=
      List.getElem_append_left (by simp; omega)
    rw [h1, List.getElem_append_right hA]
  have hin_B : (A ++ B ++ D)[idx] ∈ B := by
    rw [heq_B]
    exact List.getElem_mem (by omega)
  exact hno _ hin_slice (hB _ hin_B)

private lemma slice_hits_block (L B R : List (Token Bool)) (k s m : Nat)
    (hL : ∀ t ∈ L, t.producer ≠ some k)
    (hR : ∀ t ∈ R, t.producer ≠ some k)
    (hhit : ∃ t ∈ ((L ++ B ++ R).drop s).take m, t.producer = some k) :
    s < L.length + B.length ∧ L.length < s + m := by
  obtain ⟨t, ht_mem, ht_prod⟩ := hhit
  rw [List.mem_iff_getElem] at ht_mem
  obtain ⟨j, hj, rfl⟩ := ht_mem
  have hj_m : j < m := by
    have := List.length_take_le m ((L ++ B ++ R).drop s)
    omega
  have hsj_lt : s + j < (L ++ B ++ R).length := by
    simp only [List.length_take, List.length_drop, lt_min_iff] at hj
    omega
  have heq : (((L ++ B ++ R).drop s).take m)[j] = (L ++ B ++ R)[s + j] := by
    simp [List.getElem_take, List.getElem_drop]
  rw [heq] at ht_prod
  constructor
  · by_contra hge
    push Not at hge
    have hge' : (L ++ B).length ≤ s + j := by simp; omega
    have hRmem : (L ++ B ++ R)[s + j] ∈ R := by
      rw [List.getElem_append_right hge']
      exact List.getElem_mem (by simp at hsj_lt ⊢; omega)
    exact hR _ hRmem ht_prod
  · by_contra hle
    push Not at hle
    have hltL : s + j < L.length := by omega
    have hLmem : (L ++ B ++ R)[s + j] ∈ L := by
      have h1 : (L ++ B ++ R)[s + j] = (L ++ B)[s + j]'(by simp; omega) :=
        List.getElem_append_left (by simp; omega)
      rw [h1, List.getElem_append_left hltL]
      exact List.getElem_mem hltL
    exact hL _ hLmem ht_prod

private lemma subslice_word_eq (ts : List (Token Bool)) (u : List Bool) (s m a b : Nat)
    (hu : tokensWord ((ts.drop s).take m) = u)
    (ha : s ≤ a) (hab : a + b ≤ s + m) :
    (u.drop (a - s)).take b = tokensWord ((ts.drop a).take b) := by
  rw [← hu, tokensWord, tokensWord, ← List.map_drop, ← List.map_take, List.drop_take,
    List.drop_drop, List.take_take, Nat.add_sub_cancel' ha, Nat.min_eq_left (by omega)]

private lemma block_subslice_word_eq (L B R : List (Token Bool)) (v : List Bool) (a b : Nat)
    (hv : tokensWord B = v)
    (ha : L.length ≤ a) (hab : a + b ≤ L.length + B.length) :
    tokensWord (((L ++ B ++ R).drop a).take b) = (v.drop (a - L.length)).take b := by
  have hdrop1 : (L ++ B ++ R).drop a = B.drop (a - L.length) ++ R := by
    rw [List.append_assoc, List.drop_append, List.drop_eq_nil_of_le ha, List.nil_append,
      List.drop_append, show a - L.length - B.length = 0 by omega, List.drop_zero]
  rw [hdrop1, List.take_append_of_le_length (by simp; omega)]
  simp only [← hv, tokensWord, List.map_take, List.map_drop]

private lemma word_eq_take_drop_infix {α : Type*} (w : List α) (i k : Nat) :
    (w.drop i).take k <:+: w :=
  ⟨w.take i, w.drop (i + k), by
    conv_rhs => rw [← List.take_append_drop i w]
    rw [List.append_assoc]
    congr 1
    rw [← List.drop_drop, List.take_append_drop]⟩

private lemma word_eq_drop_suffix {α : Type*} (w : List α) (i : Nat) :
    w.drop i <:+ w :=
  ⟨w.take i, List.take_append_drop i w⟩

private lemma word_eq_take_prefix {α : Type*} (w : List α) (k : Nat) :
    w.take k <+: w :=
  ⟨w.drop k, List.take_append_drop k w⟩

private lemma slice_of_disjoint_hit_vfork (L B R : List (Token Bool)) (u v : List Bool)
    (sX sY : Nat)
    (hv : tokensWord B = v)
    (hL : ∀ t ∈ L, t.producer ≠ some 0)
    (hR : ∀ t ∈ R, t.producer ≠ some 0)
    (_hXlen : sX + u.length ≤ (L ++ B ++ R).length)
    (_hYlen : sY + u.length ≤ (L ++ B ++ R).length)
    (hXword : tokensWord (((L ++ B ++ R).drop sX).take u.length) = u)
    (hYword : tokensWord (((L ++ B ++ R).drop sY).take u.length) = u)
    (hXhit : ∃ t ∈ ((L ++ B ++ R).drop sX).take u.length, t.producer = some 0)
    (hYhit : ∃ t ∈ ((L ++ B ++ R).drop sY).take u.length, t.producer = some 0)
    (hdisj : sX + u.length ≤ sY) :
    canVForkBool u v = true := by
  have hBlen : B.length = v.length := by rw [← hv]; simp [tokensWord]
  have ⟨_, hX2⟩ := slice_hits_block L B R 0 sX u.length hL hR hXhit
  have ⟨hY1, _⟩ := slice_hits_block L B R 0 sY u.length hL hR hYhit
  let cut := sX + u.length - L.length
  have hcut1 : 1 ≤ cut := by omega
  have hcut_lt : cut < v.length := by omega
  unfold canVForkBool
  rw [List.any_eq_true]
  refine ⟨cut, List.mem_range.mpr hcut_lt, ?_⟩
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true]
  refine ⟨hcut1, ?_, ?_⟩
  · -- Left half: `u <:+: v.take cut` or `v.take cut <:+ u`
    by_cases hsX : L.length ≤ sX
    · left
      have h1 := block_subslice_word_eq L B R v sX u.length hv hsX (by omega)
      rw [hXword] at h1
      have hsub : (v.drop (sX - L.length)).take u.length =
          ((v.take cut).drop (sX - L.length)).take u.length := by
        rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
      rw [h1, hsub]
      exact word_eq_take_drop_infix (v.take cut) (sX - L.length) u.length
    · right
      push Not at hsX
      have h1 := subslice_word_eq (L ++ B ++ R) u sX u.length L.length cut hXword (by omega) (by omega)
      have h2 := block_subslice_word_eq L B R v L.length cut hv le_rfl (by omega)
      rw [h2, Nat.sub_self, List.drop_zero] at h1
      have hlen_u : u.length - (L.length - sX) = cut := by omega
      have hdrop : (u.drop (L.length - sX)).take cut = u.drop (L.length - sX) :=
        List.take_of_length_le (by simp; omega)
      rw [hdrop] at h1
      rw [← h1]
      exact word_eq_drop_suffix u (L.length - sX)
  · -- Right half: `u <:+: v.drop cut` or `∃ k < (v.drop cut).length, (v.drop cut).drop k <+: u`
    by_cases heY : sY + u.length ≤ L.length + B.length
    · left
      have h1 := block_subslice_word_eq L B R v sY u.length hv (by omega) heY
      rw [hYword] at h1
      have hsub : (v.drop (sY - L.length)).take u.length =
          ((v.drop cut).drop (sY - (L.length + cut))).take u.length := by
        rw [List.drop_drop, show cut + (sY - (L.length + cut)) = sY - L.length by omega]
      rw [h1, hsub]
      exact word_eq_take_drop_infix (v.drop cut) (sY - (L.length + cut)) u.length
    · right
      push Not at heY
      let k := sY - (L.length + cut)
      have hk_lt : k < (v.drop cut).length := by simp; omega
      refine ⟨k, List.mem_range.mpr hk_lt, ?_⟩
      let rem := L.length + B.length - sY
      have h1 := subslice_word_eq (L ++ B ++ R) u sY u.length sY rem hYword le_rfl (by omega)
      have h2 := block_subslice_word_eq L B R v sY rem hv (by omega) (by omega)
      rw [h2, Nat.sub_self, List.drop_zero] at h1
      have hrem_eq : (v.drop (sY - L.length)).take rem = (v.drop cut).drop k := by
        rw [List.drop_drop, show cut + k = sY - L.length by omega]
        exact List.take_of_length_le (by simp; omega)
      rw [hrem_eq] at h1
      rw [← h1]
      exact word_eq_take_prefix u rem

private lemma slice_of_two_blocks_lambdajoin
    (P X₁ M X₂ Q : List (Token Bool)) (u v : List Bool) (a₁ a₂ s₂ : Nat)
    (hX₁v : tokensWord X₁ = v) (hX₂v : tokensWord X₂ = v)
    (hP : ∀ t ∈ P, t.producer ≠ some a₁ ∧ t.producer ≠ some a₂)
    (hM : ∀ t ∈ M, t.producer ≠ some a₁ ∧ t.producer ≠ some a₂)
    (hQ : ∀ t ∈ Q, t.producer ≠ some a₁ ∧ t.producer ≠ some a₂)
    (hX₁p : ∀ t ∈ X₁, t.producer = some a₁)
    (hX₂p : ∀ t ∈ X₂, t.producer = some a₂)
    (hne : a₁ ≠ a₂)
    (_hlen : s₂ + u.length ≤ (P ++ X₁ ++ M ++ X₂ ++ Q).length)
    (hword : tokensWord (((P ++ X₁ ++ M ++ X₂ ++ Q).drop s₂).take u.length) = u)
    (hhit₁ : ∃ t ∈ ((P ++ X₁ ++ M ++ X₂ ++ Q).drop s₂).take u.length, t.producer = some a₁)
    (hhit₂ : ∃ t ∈ ((P ++ X₁ ++ M ++ X₂ ++ Q).drop s₂).take u.length, t.producer = some a₂) :
    canLambdaJoinBool u v = true := by
  have hX₁len : X₁.length = v.length := by rw [← hX₁v]; simp [tokensWord]
  have hX₂len : X₂.length = v.length := by rw [← hX₂v]; simp [tokensWord]
  have hts_eq1 : P ++ X₁ ++ M ++ X₂ ++ Q = P ++ X₁ ++ (M ++ X₂ ++ Q) := by
    simp [List.append_assoc]
  have hts_eq2 : P ++ X₁ ++ M ++ X₂ ++ Q = (P ++ X₁ ++ M) ++ X₂ ++ Q := by
    simp [List.append_assoc]
  have hhit1' : s₂ < P.length + X₁.length ∧ P.length < s₂ + u.length := by
    rw [hts_eq1] at hhit₁
    apply slice_hits_block P X₁ (M ++ X₂ ++ Q) a₁ s₂ u.length
    · intro t ht; exact (hP t ht).1
    · intro t ht
      simp only [List.mem_append] at ht
      rcases ht with (ht | ht) | ht
      · exact (hM t ht).1
      · rw [hX₂p t ht]; intro h; exact hne (Option.some.inj h).symm
      · exact (hQ t ht).1
    · exact hhit₁
  have hhit2' : s₂ < (P ++ X₁ ++ M).length + X₂.length ∧ (P ++ X₁ ++ M).length < s₂ + u.length := by
    rw [hts_eq2] at hhit₂
    apply slice_hits_block (P ++ X₁ ++ M) X₂ Q a₂ s₂ u.length
    · intro t ht
      simp only [List.mem_append] at ht
      rcases ht with (ht | ht) | ht
      · exact (hP t ht).2
      · rw [hX₁p t ht]; intro h; exact hne (Option.some.inj h)
      · exact (hM t ht).2
    · intro t ht; exact (hQ t ht).2
    · exact hhit₂
  have hvpos : 1 ≤ v.length := by
    by_contra h0
    have hv0 : v.length = 0 := by omega
    rw [hv0] at hX₁len
    have hX₁nil : X₁ = [] := List.length_eq_zero_iff.mp hX₁len
    obtain ⟨t', ht', htp⟩ := hhit₁
    have hmem : t' ∈ P ++ X₁ ++ M ++ X₂ ++ Q :=
      List.mem_of_mem_drop (List.mem_of_mem_take ht')
    rw [hX₁nil] at hmem
    simp only [List.mem_append, List.not_mem_nil, or_false] at hmem
    rcases hmem with ((ht | ht) | ht) | ht
    · exact (hP t' ht).1 htp
    · exact (hM t' ht).1 htp
    · exact hne (Option.some.inj ((hX₂p t' ht).symm.trans htp)).symm
    · exact (hQ t' ht).1 htp
  simp only [List.length_append] at hhit2'
  let x1s := P.length
  let x1e := P.length + v.length
  let x2s := P.length + v.length + M.length
  let x2e := P.length + v.length + M.length + v.length
  let ia := x1s - s₂
  let ls := x1e - max s₂ x1s
  let jb := min (s₂ + u.length) x2e - s₂
  let lp := min (s₂ + u.length) x2e - x2s
  have hia_lt : ia < u.length := by omega
  have hjb_le : jb ≤ u.length := by omega
  have hia_jb : ia < jb := by omega
  have hls1 : 1 ≤ ls := by omega
  have hls_le : ls ≤ v.length := by omega
  have hlp1 : 1 ≤ lp := by omega
  have hlp_le : lp ≤ v.length := by omega
  have hsum : ia + ls + lp ≤ jb := by omega
  have hia_or_ls : ia = 0 ∨ ls = v.length := by omega
  have hjb_or_lp : jb = u.length ∨ lp = v.length := by omega
  -- Check left slice equality: `(u.drop ia).take ls = v.drop (v.length - ls)`
  have hleft_eq : (u.drop ia).take ls = v.drop (v.length - ls) := by
    have h1 := subslice_word_eq (P ++ X₁ ++ M ++ X₂ ++ Q) u s₂ u.length (max s₂ x1s) ls hword
      (Nat.le_max_left _ _) (by omega)
    have hia_eq : max s₂ x1s - s₂ = ia := by omega
    rw [hia_eq] at h1
    rw [h1, hts_eq1]
    have h2 := block_subslice_word_eq P X₁ (M ++ X₂ ++ Q) v (max s₂ x1s) ls hX₁v
      (Nat.le_max_right _ _) (by omega)
    rw [h2, show max s₂ x1s - P.length = v.length - ls by omega]
    exact List.take_of_length_le (by simp; omega)
  -- Check right slice equality: `(u.drop (jb - lp)).take lp = v.take lp`
  have hright_eq : (u.drop (jb - lp)).take lp = v.take lp := by
    have h1 := subslice_word_eq (P ++ X₁ ++ M ++ X₂ ++ Q) u s₂ u.length x2s lp hword
      (by omega) (by omega)
    have hjblp_eq : x2s - s₂ = jb - lp := by omega
    rw [hjblp_eq] at h1
    rw [h1, hts_eq2]
    have h2 := block_subslice_word_eq (P ++ X₁ ++ M) X₂ Q v x2s lp hX₂v
      (by simp; omega) (by simp; omega)
    rw [h2, show x2s - (P ++ X₁ ++ M).length = 0 by simp [x2s, hX₁len]; omega, List.drop_zero]
  unfold canLambdaJoinBool
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range, Bool.or_eq_true,
    and_assoc]
  refine ⟨hvpos, ia, hia_lt, jb, by omega, hia_jb, ls, by omega, hls1, hia_or_ls,
    lp, by omega, hlp1, hjb_or_lp, hsum, hleft_eq, hright_eq⟩

/-- Universal algebraic obstruction for 3-event connected non-chains (no string-length cap):
any rule `r` admitting a 3-event V-fork or Λ-join on strings of any length satisfies
`canVForkBool r.lhs r.rhs = true ∨ canLambdaJoinBool r.lhs r.rhs = true`. -/
theorem vfork_or_lambdajoin_of_hasConnected3NonChain (r : Rule Bool)
    (h : HasConnected3NonChain r) :
    canVForkBool r.lhs r.rhs = true ∨ canLambdaJoinBool r.lhs r.rhs = true := by
  obtain ⟨w₀, sp₀, sp₁, sp₂, hvalid, hconn⟩ := h
  -- Unpack the 3-step execution of `[r]`
  have hrun := hvalid
  simp only [traceValid, runTrace, runStepsAux] at hrun
  cases hg0 : ([r] : List (Rule Bool))[sp₀.ruleIdx]? with
  | none => simp [hg0] at hrun
  | some r0 =>
    have hr0 : r0 = r := by simpa using List.mem_of_getElem? hg0
    rcases hr0 with rfl
    simp only [hg0] at hrun
    cases hm0 : matchesAt r0 sp₀.pos (initTokens w₀) with
    | false => simp [hm0] at hrun
    | true =>
      simp only [hm0, ↓reduceIte] at hrun
      set ts1 := (applyAt r0 sp₀.pos 0 (initTokens w₀)).1
      cases hg1 : ([r0] : List (Rule Bool))[sp₁.ruleIdx]? with
      | none => simp [hg1] at hrun
      | some r1 =>
        have hr1 : r1 = r0 := by simpa using List.mem_of_getElem? hg1
        rcases hr1 with rfl
        simp only [hg1] at hrun
        cases hm1 : matchesAt r1 sp₁.pos ts1 with
        | false => simp [hm1] at hrun
        | true =>
          simp only [hm1, ↓reduceIte] at hrun
          set ts2 := (applyAt r1 sp₁.pos 1 ts1).1
          cases hg2 : ([r1] : List (Rule Bool))[sp₂.ruleIdx]? with
          | none => simp [hg2] at hrun
          | some r2 =>
            have hr2 : r2 = r1 := by simpa using List.mem_of_getElem? hg2
            rcases hr2 with rfl
            simp only [hg2] at hrun
            cases hm2 : matchesAt r2 sp₂.pos ts2 with
            | false => simp [hm2] at hrun
            | true =>
              -- Extract the exact parent lists for steps 1 and 2
              have hparents_eq :
                  traceParents [r2] w₀ [sp₀, sp₁, sp₂] =
                  [(applyAt r2 sp₀.pos 0 (initTokens w₀)).2,
                   (applyAt r2 sp₁.pos 1 ts1).2,
                   (applyAt r2 sp₂.pos 2 ts2).2] := by
                simp [traceParents, runTrace, runStepsAux, hg0, hm0, hg1, hm1, hg2, hm2, ts1, ts2]
              have hmem_p : ∀ (e p : Fin 3),
                  p ∈ (traceCausalDAG [r2] w₀ [sp₀, sp₁, sp₂] hvalid).parents e ↔
                  p.val ∈ (traceParents [r2] w₀ [sp₀, sp₁, sp₂]).getD e.val [] := by
                intro e p
                simp only [traceCausalDAG, List.mem_pmap]
                constructor
                · rintro ⟨q, hq, hEq⟩; exact (congrArg Fin.val hEq) ▸ hq
                · intro hp; exact ⟨p.val, hp, Fin.ext rfl⟩
              -- Decompose `ts1 = L0 ++ B0 ++ R0`
              set L0 := (initTokens w₀).take sp₀.pos
              set B0 := r2.rhs.map fun a => Token.mk a (some 0)
              set R0 := (initTokens w₀).drop (sp₀.pos + r2.lhs.length)
              have hts1_def : ts1 = L0 ++ B0 ++ R0 := rfl
              have hL0_none : ∀ t ∈ L0, t.producer = none := by
                intro t ht
                have := List.mem_of_mem_take ht
                simp only [initTokens, List.mem_map] at this
                rcases this with ⟨_, _, rfl⟩; rfl
              have hR0_none : ∀ t ∈ R0, t.producer = none := by
                intro t ht
                have := List.mem_of_mem_drop ht
                simp only [initTokens, List.mem_map] at this
                rcases this with ⟨_, _, rfl⟩; rfl
              have hB0_prod : ∀ t ∈ B0, t.producer = some 0 := by
                intro t ht; simp only [B0, List.mem_map] at ht; rcases ht with ⟨_, _, rfl⟩; rfl
              have hB0_word : tokensWord B0 = r2.rhs := by
                simp [B0, tokensWord, Function.comp_def]
              have hm1_props : sp₁.pos + r2.lhs.length ≤ ts1.length ∧
                  tokensWord ((ts1.drop sp₁.pos).take r2.lhs.length) = r2.lhs := by
                simpa [matchesAt] using hm1
              have hm2_props : sp₂.pos + r2.lhs.length ≤ ts2.length ∧
                  tokensWord ((ts2.drop sp₂.pos).take r2.lhs.length) = r2.lhs := by
                simpa [matchesAt] using hm2
              -- Helper to convert parent membership to token membership in consumed slice
              have hpar1_iff : ∀ k, k ∈ (applyAt r2 sp₁.pos 1 ts1).2 ↔
                  ∃ t ∈ (ts1.drop sp₁.pos).take r2.lhs.length, t.producer = some k := by
                intro k; simp [applyAt]
              have hpar2_iff : ∀ k, k ∈ (applyAt r2 sp₂.pos 2 ts2).2 ↔
                  ∃ t ∈ (ts2.drop sp₂.pos).take r2.lhs.length, t.producer = some k := by
                intro k; simp [applyAt]
              -- Case split: V-fork vs Λ-join
              rcases hconn with ⟨h01, h02, hnot12⟩ | ⟨h02, h12, hnot01⟩
              · -- CASE 1: V-fork (`0 ∈ parents 1`, `0 ∈ parents 2`, `1 ∉ parents 2`)
                left
                have h01' : ∃ t ∈ (ts1.drop sp₁.pos).take r2.lhs.length, t.producer = some 0 := by
                  rw [← hpar1_iff]
                  have := (hmem_p ⟨1, by omega⟩ ⟨0, by omega⟩).mp h01
                  simpa [hparents_eq] using this
                have h02' : ∃ t ∈ (ts2.drop sp₂.pos).take r2.lhs.length, t.producer = some 0 := by
                  rw [← hpar2_iff]
                  have := (hmem_p ⟨2, by omega⟩ ⟨0, by omega⟩).mp h02
                  simpa [hparents_eq] using this
                have hno12 : ∀ t ∈ (ts2.drop sp₂.pos).take r2.lhs.length, t.producer ≠ some 1 := by
                  intro t ht hp
                  apply hnot12
                  rw [hmem_p ⟨2, by omega⟩ ⟨1, by omega⟩]
                  simp only [hparents_eq, List.getD_cons_succ, List.getD_cons_zero]
                  exact (hpar2_iff 1).mpr ⟨t, ht, hp⟩
                -- `ts2 = A1 ++ B1 ++ D1` where `B1` has length `|v| ≥ 1`
                set A1 := ts1.take sp₁.pos
                set B1 := r2.rhs.map fun a => Token.mk a (some 1)
                set D1 := ts1.drop (sp₁.pos + r2.lhs.length)
                have hts2_def : ts2 = A1 ++ B1 ++ D1 := rfl
                have hB1_prod : ∀ t ∈ B1, t.producer = some 1 := by
                  intro t ht; simp only [B1, List.mem_map] at ht; rcases ht with ⟨_, _, rfl⟩; rfl
                have hB1_ne : 1 ≤ B1.length := by
                  by_contra h0
                  have hrhs0 : r2.rhs = [] := by simpa [B1] using h0
                  obtain ⟨t, ht, hp⟩ := h01'
                  have ht_ts1 : t ∈ L0 ++ B0 ++ R0 :=
                    hts1_def ▸ List.mem_of_mem_drop (List.mem_of_mem_take ht)
                  simp only [B0, hrhs0, List.map_nil, List.append_nil, List.mem_append] at ht_ts1
                  rcases ht_ts1 with htL | htR
                  · exact absurd (hL0_none t htL ▸ hp) (by simp)
                  · exact absurd (hR0_none t htR ▸ hp) (by simp)
                have hlhs_ne : 1 ≤ r2.lhs.length := by
                  obtain ⟨t, ht, _⟩ := h01'
                  by_contra h0
                  have : r2.lhs.length = 0 := by omega
                  rw [this] at ht; simp at ht
                have hdisj2 := slice_disjoint_block A1 B1 D1 1 sp₂.pos r2.lhs.length
                  hB1_prod hB1_ne hlhs_ne (hts2_def ▸ hm2_props.1) (hts2_def ▸ hno12)
                have hA1len : A1.length = sp₁.pos := by
                  simp [A1]; omega
                rcases hdisj2 with hleft2 | hright2
                · -- Step 2 is strictly to the left of step 1 in `ts1`
                  have hslice_eq : (ts2.drop sp₂.pos).take r2.lhs.length =
                      (ts1.drop sp₂.pos).take r2.lhs.length := by
                    rw [hts2_def, List.append_assoc,
                      List.drop_append_of_le_length (by omega),
                      List.take_append_of_le_length (by simp [A1]; omega),
                      List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
                  exact slice_of_disjoint_hit_vfork L0 B0 R0 r2.lhs r2.rhs sp₂.pos sp₁.pos
                    hB0_word
                    (fun t ht => by rw [hL0_none t ht]; simp)
                    (fun t ht => by rw [hR0_none t ht]; simp)
                    (hts1_def ▸ by omega)
                    (hts1_def ▸ hm1_props.1)
                    (hts1_def ▸ (hslice_eq ▸ hm2_props.2))
                    (hts1_def ▸ hm1_props.2)
                    (hts1_def ▸ (hslice_eq ▸ h02'))
                    (hts1_def ▸ h01')
                    (by omega)
                · -- Step 2 is strictly to the right of step 1 in `ts1`
                  let s2' := sp₂.pos - (A1.length + B1.length) + (sp₁.pos + r2.lhs.length)
                  have hB1len : B1.length = r2.rhs.length := by simp [B1]
                  have hts2_len : ts2.length = A1.length + B1.length + D1.length := by
                    simp [hts2_def, List.length_append]; omega
                  have hD1_len : D1.length = ts1.length - (sp₁.pos + r2.lhs.length) := by simp [D1]
                  have hslice_eq : (ts2.drop sp₂.pos).take r2.lhs.length =
                      (ts1.drop s2').take r2.lhs.length := by
                    rw [hts2_def, List.drop_append, List.drop_eq_nil_of_le (by simp; omega),
                      List.nil_append]
                    simp only [D1, List.drop_drop, List.length_append]
                    congr 2; omega
                  exact slice_of_disjoint_hit_vfork L0 B0 R0 r2.lhs r2.rhs sp₁.pos s2'
                    hB0_word
                    (fun t ht => by rw [hL0_none t ht]; simp)
                    (fun t ht => by rw [hR0_none t ht]; simp)
                    (hts1_def ▸ hm1_props.1)
                    (hts1_def ▸ by omega)
                    (hts1_def ▸ hm1_props.2)
                    (hts1_def ▸ (hslice_eq ▸ hm2_props.2))
                    (hts1_def ▸ h01')
                    (hts1_def ▸ (hslice_eq ▸ h02'))
                    (by omega)
              · -- CASE 2: Λ-join (`0 ∈ parents 2`, `1 ∈ parents 2`, `0 ∉ parents 1`)
                right
                have h02' : ∃ t ∈ (ts2.drop sp₂.pos).take r2.lhs.length, t.producer = some 0 := by
                  rw [← hpar2_iff]
                  have := (hmem_p ⟨2, by omega⟩ ⟨0, by omega⟩).mp h02
                  simpa [hparents_eq] using this
                have h12' : ∃ t ∈ (ts2.drop sp₂.pos).take r2.lhs.length, t.producer = some 1 := by
                  rw [← hpar2_iff]
                  have := (hmem_p ⟨2, by omega⟩ ⟨1, by omega⟩).mp h12
                  simpa [hparents_eq] using this
                have hno01 : ∀ t ∈ (ts1.drop sp₁.pos).take r2.lhs.length, t.producer ≠ some 0 := by
                  intro t ht hp
                  apply hnot01
                  rw [hmem_p ⟨1, by omega⟩ ⟨0, by omega⟩]
                  simp only [hparents_eq, List.getD_cons_succ, List.getD_cons_zero]
                  exact (hpar1_iff 0).mpr ⟨t, ht, hp⟩
                have hB0_ne : 1 ≤ B0.length := by
                  by_contra h0
                  have hrhs0 : r2.rhs = [] := by simpa [B0] using h0
                  obtain ⟨t, ht, hp⟩ := h12'
                  have ht_ts2 : t ∈ ts2 := List.mem_of_mem_drop (List.mem_of_mem_take ht)
                  simp only [ts2, applyAt, hrhs0, List.map_nil, List.append_nil, List.mem_append] at ht_ts2
                  have ht_ts1 : t ∈ L0 ++ B0 ++ R0 := by
                    rw [← hts1_def]
                    rcases ht_ts2 with ht1 | ht1
                    · exact List.mem_of_mem_take ht1
                    · exact List.mem_of_mem_drop ht1
                  simp only [B0, hrhs0, List.map_nil, List.append_nil, List.mem_append] at ht_ts1
                  rcases ht_ts1 with htL | htR
                  · exact absurd (hL0_none t htL ▸ hp) (by simp)
                  · exact absurd (hR0_none t htR ▸ hp) (by simp)
                have hlhs_ne : 1 ≤ r2.lhs.length := by
                  obtain ⟨t, ht, _⟩ := h02'
                  by_contra h0
                  have : r2.lhs.length = 0 := by omega
                  rw [this] at ht; simp at ht
                have hdisj1 := slice_disjoint_block L0 B0 R0 0 sp₁.pos r2.lhs.length
                  hB0_prod hB0_ne hlhs_ne (hts1_def ▸ hm1_props.1) (hts1_def ▸ hno01)
                set B1 := r2.rhs.map fun a => Token.mk a (some 1)
                have hB1_prod : ∀ t ∈ B1, t.producer = some 1 := by
                  intro t ht; simp only [B1, List.mem_map] at ht; rcases ht with ⟨_, _, rfl⟩; rfl
                have hB1_word : tokensWord B1 = r2.rhs := by
                  simp [B1, tokensWord, Function.comp_def]
                rcases hdisj1 with hleft1 | hright1
                · -- Step 1 fires inside `L0`: `ts2 = P ++ B1 ++ M ++ B0 ++ R0`
                  set P := L0.take sp₁.pos
                  set M := L0.drop (sp₁.pos + r2.lhs.length)
                  have hts2_split : ts2 = P ++ B1 ++ M ++ B0 ++ R0 := by
                    simp only [ts2, applyAt, hts1_def, P, B1, M]
                    rw [List.append_assoc L0 B0 R0,
                      List.take_append_of_le_length (by omega),
                      List.drop_append_of_le_length (by omega)]
                    simp [List.append_assoc]
                  exact slice_of_two_blocks_lambdajoin P B1 M B0 R0 r2.lhs r2.rhs 1 0 sp₂.pos
                    hB1_word hB0_word
                    (fun t ht => by rw [hL0_none t (List.mem_of_mem_take ht)]; simp)
                    (fun t ht => by rw [hL0_none t (List.mem_of_mem_drop ht)]; simp)
                    (fun t ht => by rw [hR0_none t ht]; simp)
                    hB1_prod hB0_prod (by decide)
                    (hts2_split ▸ hm2_props.1)
                    (hts2_split ▸ hm2_props.2)
                    (hts2_split ▸ h12')
                    (hts2_split ▸ h02')
                · -- Step 1 fires inside `R0`: `ts2 = L0 ++ B0 ++ M ++ B1 ++ Q`
                  set d := sp₁.pos - (L0.length + B0.length)
                  set M := R0.take d
                  set Q := R0.drop (d + r2.lhs.length)
                  have hts2_split : ts2 = L0 ++ B0 ++ M ++ B1 ++ Q := by
                    simp only [ts2, applyAt, hts1_def, M, B1, Q, d]
                    rw [List.take_append, List.drop_append,
                      List.drop_eq_nil_of_le (by simp; omega), List.nil_append]
                    have htake1 : (L0 ++ B0).take sp₁.pos = L0 ++ B0 :=
                      List.take_of_length_le (by simp; omega)
                    rw [htake1]
                    have hd_eq : sp₁.pos + r2.lhs.length - (L0.length + B0.length) =
                        sp₁.pos - (L0.length + B0.length) + r2.lhs.length := by omega
                    simp only [List.length_append, List.append_assoc, hd_eq]
                  exact slice_of_two_blocks_lambdajoin L0 B0 M B1 Q r2.lhs r2.rhs 0 1 sp₂.pos
                    hB0_word hB1_word
                    (fun t ht => by rw [hL0_none t ht]; simp)
                    (fun t ht => by rw [hR0_none t (List.mem_of_mem_take ht)]; simp)
                    (fun t ht => by rw [hR0_none t (List.mem_of_mem_drop ht)]; simp)
                    hB0_prod hB1_prod (by decide)
                    (hts2_split ▸ hm2_props.1)
                    (hts2_split ▸ hm2_props.2)
                    (hts2_split ▸ h02')
                    (hts2_split ▸ h12')

/-- The 72 rules in `connectedCerts` are *exact*: they equal all box rules satisfying
`canVForkBool r.lhs r.rhs || canLambdaJoinBool r.lhs r.rhs`. -/
theorem connectedCerts_cover :
    connectedCerts.map (fun c => Rule.mk c.1 c.2.1) =
    allBoxRules.filter (fun r => canVForkBool r.lhs r.rhs || canLambdaJoinBool r.lhs r.rhs) := by
  decide

theorem census_connected3_yes_count :
    allBoxRules.countP (fun r => canVForkBool r.lhs r.rhs || canLambdaJoinBool r.lhs r.rhs) = 72 := by
  rw [countP_allBoxRules]
  decide

theorem census_connected3_no_count :
    allBoxRules.countP (fun r => !(canVForkBool r.lhs r.rhs || canLambdaJoinBool r.lhs r.rhs)) = 138 := by
  rw [countP_allBoxRules]
  decide

/-- Target C (exact 3-event connected non-chain dichotomy on strings `≤ 8` across all 210 rules):
a one-rule binary semi-Thue system with `1 ≤ |u| ≤ 3, 0 ≤ |v| ≤ 3` admits a 3-event connected
non-chain on strings of length `≤ 8` **if and only if** `canVForkBool u v || canLambdaJoinBool u v`
(72 YES, 138 NO). -/
theorem connected3Le8_iff_vfork_or_lambdajoin (r : Rule Bool) (hr : r ∈ allBoxRules) :
    HasConnected3NonChainLe8 r ↔
    (canVForkBool r.lhs r.rhs = true ∨ canLambdaJoinBool r.lhs r.rhs = true) := by
  constructor
  · rintro ⟨w₀, sp₀, sp₁, sp₂, hv, _, hconn, _⟩
    exact vfork_or_lambdajoin_of_hasConnected3NonChain r ⟨w₀, sp₀, sp₁, sp₂, hv, hconn⟩
  · intro hcond
    have hbool : (canVForkBool r.lhs r.rhs || canLambdaJoinBool r.lhs r.rhs) = true := by
      simp [hcond]
    have hmem_filt : r ∈ allBoxRules.filter
        (fun r => canVForkBool r.lhs r.rhs || canLambdaJoinBool r.lhs r.rhs) := by
      rw [List.mem_filter]
      exact ⟨hr, hbool⟩
    rw [← connectedCerts_cover, List.mem_map] at hmem_filt
    obtain ⟨c, hc_mem, hc_eq⟩ := hmem_filt
    have hres := connected_nonchain_certified_rules c hc_mem
    rwa [hc_eq] at hres

/-- Target C (unbounded 3-event connected non-chain dichotomy across all 210 rules):
even removing the string-length `≤ 8` cap does not add any 3-event connected non-chain
among the 210 box rules (still exactly 72 YES, 138 NO). -/
theorem connected3_iff_vfork_or_lambdajoin (r : Rule Bool) (hr : r ∈ allBoxRules) :
    HasConnected3NonChain r ↔
    (canVForkBool r.lhs r.rhs = true ∨ canLambdaJoinBool r.lhs r.rhs = true) := by
  constructor
  · exact vfork_or_lambdajoin_of_hasConnected3NonChain r
  · intro hcond
    obtain ⟨w₀, sp₀, sp₁, sp₂, hv, _, hconn, _⟩ :=
      (connected3Le8_iff_vfork_or_lambdajoin r hr).mpr hcond
    exact ⟨w₀, sp₀, sp₁, sp₂, hv, hconn⟩

/-- Kernel-checked breakdown of all 210 box rules by `(|u|, |v|)` and by active alphabet
(`(total, complete_yes, u_in_v, connected3_yes)`). -/
theorem census_table_by_len_and_alphabet :
    let stats (p : Rule Bool → Bool) :=
      (allBoxRules.countP p,
       allBoxRules.countP (fun r => p r && !(r.lhs <:+: r.rhs)),
       allBoxRules.countP (fun r => p r && decide (r.lhs <:+: r.rhs)),
       allBoxRules.countP (fun r => p r && (canVForkBool r.lhs r.rhs || canLambdaJoinBool r.lhs r.rhs)))
    (List.range 3).flatMap (fun i =>
      (List.range 4).map (fun lv =>
        let lu := i + 1
        (lu, lv, stats (fun r => decide (r.lhs.length = lu) && decide (r.rhs.length = lv))))) =
    [(1, 0, (2, 2, 0, 0)),
     (1, 1, (4, 2, 2, 0)),
     (1, 2, (8, 2, 6, 2)),
     (1, 3, (16, 2, 14, 8)),
     (2, 0, (4, 4, 0, 0)),
     (2, 1, (8, 8, 0, 2)),
     (2, 2, (16, 12, 4, 4)),
     (2, 3, (32, 18, 14, 12)),
     (3, 0, (8, 8, 0, 0)),
     (3, 1, (16, 16, 0, 8)),
     (3, 2, (32, 32, 0, 12)),
     (3, 3, (64, 56, 8, 24))] ∧
    (stats isUnaryFalseRule, stats isUnaryTrueRule, stats isMixedRule) =
    ((12, 6, 6, 8), (12, 6, 6, 8), (186, 150, 36, 56)) := by
  dsimp only
  simp only [countP_allBoxRules]
  exact ⟨rfl, rfl⟩

end Unification.Rewriting.SemiThueCensus
