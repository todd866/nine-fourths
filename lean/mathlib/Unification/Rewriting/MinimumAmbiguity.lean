import Unification.Rewriting.Basic
import Mathlib.Order.Bounds.Defs

/-!
# Target A: Minimum Initial Word Length for Confluent Causal Ambiguity

Proves that over all globally confluent binary string substitution systems with exactly
two distinct rules of the form `ab → c` (`a, b, c ∈ {0, 1}`), the minimum initial word
length admitting two complete reductions that:
- use both rules,
- have identical chronological word sequences,
- have identical rule sequences,
- have identical per-height event counts (and even identical per-(rule, height) counts),
yet have **non-isomorphic causal event posets** is **5**.

Witness: `w₀ = 00001` under `{00 → 0, 01 → 0}` (Wolfram §5.1, §5.2, §5.5, §5.7–5.9).

Main declarations:
- `confluent_of_criticalOverlaps_twoToOne`: critical-overlap + length-descent confluence.
- `witnessSys_confluent`: global confluence of `{00 → 0, 01 → 0}`.
- `witness_length_five`: the length-5 witness `00001` has two complete reductions using both
  rules with identical word logs, rule logs, and per-(rule, height) counts, yet empty
  `OrderIso` type between their event posets.
- `no_ambiguity_below_five`: structural exhaustion showing every `2 → 1` rewriting system on
  any initial word of length `< 5` has isomorphic event posets whenever per-height event
  counts match.
- `minimum_ambiguous_length_is_five`: `IsLeast AmbiguousConfluentLength 5`.
-/

namespace Unification.Rewriting.MinimumAmbiguity

open Unification.Rewriting

/-- A binary rule of the form `ab → c` (`|lhs| = 2`, `|rhs| = 1`). -/
def IsTwoToOneRule (r : Rule Bool) : Prop :=
  r.lhs.length = 2 ∧ r.rhs.length = 1

/-- A binary string substitution system with exactly two distinct `ab → c` rules. -/
def IsTwoRuleBinarySystem (sys : List (Rule Bool)) : Prop :=
  sys.length = 2 ∧ sys.Nodup ∧ ∀ r ∈ sys, IsTwoToOneRule r

/-- Critical-overlap joinability for `2 → 1` binary rules:
1. Same-LHS overlaps (`ab → c₁`, `ab → c₂`).
2. Length-3 overlaps (`ab → c₁`, `bd → c₂` on `abd`). -/
def CriticalOverlapsJoinable (sys : List (Rule Bool)) : Prop :=
  (∀ r₁ ∈ sys, ∀ r₂ ∈ sys, r₁.lhs = r₂.lhs →
      ∃ z, Steps sys r₁.rhs z ∧ Steps sys r₂.rhs z) ∧
  (∀ r₁ ∈ sys, ∀ r₂ ∈ sys, ∀ a b d : Bool,
      r₁.lhs = [a, b] → r₂.lhs = [b, d] →
      ∃ z, Steps sys (r₁.rhs ++ [d]) z ∧ Steps sys ([a] ++ r₂.rhs) z)

/-- Helper: decomposing `p₁ ++ u₁ ++ s₁ = p₂ ++ u₂ ++ s₂` when `p₁.length + u₁.length ≤ p₂.length`. -/
private lemma disjoint_split {α : Type*} {p₁ u₁ s₁ p₂ u₂ s₂ : List α}
    (h : p₁ ++ u₁ ++ s₁ = p₂ ++ u₂ ++ s₂) (hle : p₁.length + u₁.length ≤ p₂.length) :
    ∃ mid, p₂ = p₁ ++ u₁ ++ mid ∧ s₁ = mid ++ u₂ ++ s₂ := by
  have h1 : (p₁ ++ u₁) ++ s₁ = p₂ ++ (u₂ ++ s₂) := by simpa [List.append_assoc] using h
  have hlen : (p₁ ++ u₁).length ≤ p₂.length := by simpa using hle
  obtain ⟨mid, hmid⟩ : ∃ mid, p₂ = (p₁ ++ u₁) ++ mid := by
    refine ⟨p₂.drop (p₁ ++ u₁).length, ?_⟩
    have htake : p₂.take (p₁ ++ u₁).length = p₁ ++ u₁ := by
      have := congrArg (List.take (p₁ ++ u₁).length) h1
      simp only [List.take_append_of_le_length (le_rfl), List.take_length,
        List.take_append_of_le_length hlen] at this
      exact this.symm
    conv_lhs => rw [← List.take_append_drop (p₁ ++ u₁).length p₂, htake]
  refine ⟨mid, hmid, ?_⟩
  rw [hmid] at h1
  have h2 : (p₁ ++ u₁) ++ s₁ = (p₁ ++ u₁) ++ (mid ++ u₂ ++ s₂) := by
    simpa [List.append_assoc] using h1
  exact List.append_cancel_left h2

/-- Helper: decomposing `p₁ ++ [a, b] ++ s₁ = p₂ ++ [c, d] ++ s₂` when `p₂.length = p₁.length + 1`. -/
private lemma overlap_len3_split {α : Type*} {p₁ s₁ p₂ s₂ : List α} {a b c d : α}
    (h : p₁ ++ [a, b] ++ s₁ = p₂ ++ [c, d] ++ s₂) (hlen : p₂.length = p₁.length + 1) :
    p₂ = p₁ ++ [a] ∧ b = c ∧ s₁ = [d] ++ s₂ := by
  have h1 : p₁ ++ ([a] ++ [b] ++ s₁) = p₂ ++ ([c, d] ++ s₂) := by
    simpa [List.append_assoc] using h
  have hle : p₁.length ≤ p₂.length := by omega
  have htake : p₂.take p₁.length = p₁ := by
    have := congrArg (List.take p₁.length) h1
    simp only [List.take_left, List.take_append_of_le_length hle] at this
    exact this.symm
  have hdrop_len : (p₂.drop p₁.length).length = 1 := by simp; omega
  rcases List.length_eq_one_iff.mp hdrop_len with ⟨x, hx⟩
  have hp2 : p₂ = p₁ ++ [x] := by
    conv_lhs => rw [← List.take_append_drop p₁.length p₂, htake, hx]
  rw [hp2] at h
  have htail : [a, b] ++ s₁ = [x] ++ [c, d] ++ s₂ := by
    have : p₁ ++ ([a, b] ++ s₁) = p₁ ++ ([x] ++ [c, d] ++ s₂) := by
      simpa [List.append_assoc] using h
    exact List.append_cancel_left this
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at htail
  rcases htail with ⟨rfl, rfl, rfl⟩
  exact ⟨hp2, rfl, rfl⟩

/-- Local confluence from critical overlaps for `2 → 1` binary rules. -/
theorem locallyConfluent_of_criticalOverlaps_twoToOne {sys : List (Rule Bool)}
    (h21 : ∀ r ∈ sys, IsTwoToOneRule r) (hcrit : CriticalOverlapsJoinable sys) :
    LocallyConfluent sys := by
  intro w w₁ w₂ h₁ h₂
  rcases h₁ with ⟨hr₁, p₁, s₁⟩
  rename_i r₁
  generalize hwEq : p₁ ++ r₁.lhs ++ s₁ = w' at h₂
  rcases h₂ with ⟨hr₂, p₂, s₂⟩
  rename_i r₂
  have hEq : p₁ ++ r₁.lhs ++ s₁ = p₂ ++ r₂.lhs ++ s₂ := hwEq
  have hl₁ : r₁.lhs.length = 2 := (h21 r₁ hr₁).1
  have hl₂ : r₂.lhs.length = 2 := (h21 r₂ hr₂).1
  by_cases hdisj1 : p₁.length + 2 ≤ p₂.length
  · obtain ⟨mid, rfl, rfl⟩ := disjoint_split hEq (by omega)
    refine ⟨p₁ ++ r₁.rhs ++ mid ++ r₂.rhs ++ s₂, ?_, ?_⟩
    · refine Relation.ReflTransGen.single ?_
      simpa [List.append_assoc] using Step.mk hr₂ (p₁ ++ r₁.rhs ++ mid) s₂
    · refine Relation.ReflTransGen.single ?_
      simpa [List.append_assoc] using Step.mk hr₁ p₁ (mid ++ r₂.rhs ++ s₂)
  · by_cases hdisj2 : p₂.length + 2 ≤ p₁.length
    · obtain ⟨mid, rfl, rfl⟩ := disjoint_split hEq.symm (by omega)
      refine ⟨p₂ ++ r₂.rhs ++ mid ++ r₁.rhs ++ s₁, ?_, ?_⟩
      · refine Relation.ReflTransGen.single ?_
        simpa [List.append_assoc] using Step.mk hr₂ p₂ (mid ++ r₁.rhs ++ s₁)
      · refine Relation.ReflTransGen.single ?_
        simpa [List.append_assoc] using Step.mk hr₁ (p₂ ++ r₂.rhs ++ mid) s₁
    · by_cases heqlen : p₁.length = p₂.length
      · have hp : p₁ = p₂ := by
          have h1' : p₁ ++ (r₁.lhs ++ s₁) = p₂ ++ (r₂.lhs ++ s₂) := by
            simpa [List.append_assoc] using hEq
          have := congrArg (List.take p₁.length) h1'
          simpa [heqlen, List.take_left] using this
        subst hp
        have htail : r₁.lhs ++ s₁ = r₂.lhs ++ s₂ := by
          have h1' : p₁ ++ (r₁.lhs ++ s₁) = p₁ ++ (r₂.lhs ++ s₂) := by
            simpa [List.append_assoc] using hEq
          exact List.append_cancel_left h1'
        have hlhs : r₁.lhs = r₂.lhs := by
          have := congrArg (List.take 2) htail
          simpa [hl₁, hl₂] using this
        have hs : s₁ = s₂ := by
          rw [hlhs] at htail
          exact List.append_cancel_left htail
        subst hs
        obtain ⟨z, hz₁, hz₂⟩ := hcrit.1 r₁ hr₁ r₂ hr₂ hlhs
        exact ⟨p₁ ++ z ++ s₁, hz₁.context p₁ s₁, hz₂.context p₁ s₁⟩
      · rcases List.length_eq_two.mp hl₁ with ⟨a₁, b₁, hr₁_lhs⟩
        rcases List.length_eq_two.mp hl₂ with ⟨a₂, b₂, hr₂_lhs⟩
        by_cases hlt : p₂.length = p₁.length + 1
        · rw [hr₁_lhs, hr₂_lhs] at hEq
          obtain ⟨rfl, rfl, rfl⟩ := overlap_len3_split hEq hlt
          obtain ⟨z, hz₁, hz₂⟩ := hcrit.2 r₁ hr₁ r₂ hr₂ a₁ b₁ b₂ hr₁_lhs hr₂_lhs
          refine ⟨p₁ ++ z ++ s₂, ?_, ?_⟩
          · simpa [List.append_assoc] using hz₁.context p₁ s₂
          · simpa [List.append_assoc] using hz₂.context p₁ s₂
        · have hlt2 : p₁.length = p₂.length + 1 := by omega
          rw [hr₁_lhs, hr₂_lhs] at hEq
          obtain ⟨rfl, rfl, rfl⟩ := overlap_len3_split hEq.symm hlt2
          obtain ⟨z, hz₂, hz₁⟩ := hcrit.2 r₂ hr₂ r₁ hr₁ a₂ b₂ b₁ hr₂_lhs hr₁_lhs
          refine ⟨p₂ ++ z ++ s₁, ?_, ?_⟩
          · simpa [List.append_assoc] using hz₁.context p₂ s₁
          · simpa [List.append_assoc] using hz₂.context p₂ s₁

/-- Critical-overlap + length-descent global confluence for binary `2 → 1` systems. -/
theorem confluent_of_criticalOverlaps_twoToOne {sys : List (Rule Bool)}
    (h21 : ∀ r ∈ sys, IsTwoToOneRule r) (hcrit : CriticalOverlapsJoinable sys) :
    Confluent sys := by
  apply confluent_of_locallyConfluent_of_lengthDecreasing
  · intro r hr
    have ⟨hl, hrl⟩ := h21 r hr
    omega
  · exact locallyConfluent_of_criticalOverlaps_twoToOne h21 hcrit

/-! ### The length-5 witness: `00001` under `{00 → 0, 01 → 0}` -/

/-- Rule 0: `00 → 0`. -/
def rule00 : Rule Bool := ⟨[false, false], [false]⟩

/-- Rule 1: `01 → 0`. -/
def rule01 : Rule Bool := ⟨[false, true], [false]⟩

/-- The witness system `{00 → 0, 01 → 0}`. -/
def witnessSys : List (Rule Bool) := [rule00, rule01]

theorem witnessSys_isTwoRuleBinary : IsTwoRuleBinarySystem witnessSys := by
  refine ⟨rfl, by decide, ?_⟩
  intro r hr
  simp only [witnessSys, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> exact ⟨rfl, rfl⟩

theorem witnessSys_criticalOverlapsJoinable : CriticalOverlapsJoinable witnessSys := by
  constructor
  · intro r₁ hr₁ r₂ hr₂ hlhs
    simp only [witnessSys, List.mem_cons, List.not_mem_nil, or_false] at hr₁ hr₂
    rcases hr₁ with rfl | rfl <;> rcases hr₂ with rfl | rfl
    · exact ⟨[false], Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
    · simp [rule00, rule01] at hlhs
    · simp [rule00, rule01] at hlhs
    · exact ⟨[false], Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
  · intro r₁ hr₁ r₂ hr₂ a b d h₁ h₂
    simp only [witnessSys, List.mem_cons, List.not_mem_nil, or_false] at hr₁ hr₂
    rcases hr₁ with rfl | rfl <;> rcases hr₂ with rfl | rfl
    · simp only [rule00, List.cons.injEq, and_true] at h₁ h₂
      rcases h₁ with ⟨rfl, rfl⟩; rcases h₂ with ⟨_, rfl⟩
      exact ⟨[false, false], Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
    · simp only [rule00, rule01, List.cons.injEq, and_true] at h₁ h₂
      rcases h₁ with ⟨rfl, rfl⟩; rcases h₂ with ⟨_, rfl⟩
      refine ⟨[false], ?_, ?_⟩
      · exact Relation.ReflTransGen.single
          (by simpa [rule00, rule01] using Step.mk (by simp [witnessSys] : rule01 ∈ witnessSys) [] [])
      · exact Relation.ReflTransGen.single
          (by simpa [rule00, rule01] using Step.mk (by simp [witnessSys] : rule00 ∈ witnessSys) [] [])
    · simp only [rule01, rule00, List.cons.injEq, and_true] at h₁ h₂
      rcases h₁ with ⟨rfl, rfl⟩; rcases h₂ with ⟨habs, _⟩
      exact absurd habs (by decide)
    · simp only [rule01, List.cons.injEq, and_true] at h₁ h₂
      rcases h₁ with ⟨rfl, rfl⟩; rcases h₂ with ⟨habs, _⟩
      exact absurd habs (by decide)

/-- Global confluence of `{00 → 0, 01 → 0}` proved by critical-overlap + length descent. -/
theorem witnessSys_confluent : Confluent witnessSys :=
  confluent_of_criticalOverlaps_twoToOne witnessSys_isTwoRuleBinary.2.2 witnessSys_criticalOverlapsJoinable

/-- Witness initial word `00001` of length 5. -/
def witnessWord : List Bool := [false, false, false, false, true]

/-- First complete reduction of `00001`:
`00001 →(00,pos 0) e₀001 →(01,pos 2) e₀0e₁ →(00,pos 0) e₂e₁ →(00,pos 0) e₃`.
Event poset: `e₀ < e₂ < e₃` and `e₁ < e₃`. -/
def witnessSteps₁ : List StepSpec :=
  [⟨0, 0⟩, ⟨1, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩]

/-- Second complete reduction of `00001`:
`00001 →(00,pos 1) 0e₀01 →(01,pos 2) 0e₀e₁ →(00,pos 1) 0e₂ →(00,pos 0) e₃`.
Event poset: `e₀ < e₂ < e₃` and `e₁ < e₂ < e₃`. -/
def witnessSteps₂ : List StepSpec :=
  [⟨0, 1⟩, ⟨1, 2⟩, ⟨0, 1⟩, ⟨0, 0⟩]

lemma witnessSteps₁_valid : traceValid witnessSys witnessWord witnessSteps₁ = true := by decide
lemma witnessSteps₂_valid : traceValid witnessSys witnessWord witnessSteps₂ = true := by decide

/-- Causal DAG of the first reduction. -/
def witnessDAG₁ : CausalDAG 4 :=
  traceCausalDAG witnessSys witnessWord witnessSteps₁ witnessSteps₁_valid

/-- Causal DAG of the second reduction. -/
def witnessDAG₂ : CausalDAG 4 :=
  traceCausalDAG witnessSys witnessWord witnessSteps₂ witnessSteps₂_valid

/-- In `witnessDAG₂`, there is a non-maximal element (`2`) with two distinct strict
predecessors (`0` and `1`), witnessed by `(0, 1, 2, 3)`. In `witnessDAG₁`, no such
quadruple exists, so their event posets are non-isomorphic. -/
theorem witness_posets_nonisomorphic :
    IsEmpty (CausalDAG.EventPoset witnessDAG₁ ≃o CausalDAG.EventPoset witnessDAG₂) := by
  constructor
  intro e
  have h2_exists :
      ∃ a b x y : CausalDAG.EventPoset witnessDAG₂,
        a ≠ b ∧ a ≤ x ∧ a ≠ x ∧ b ≤ x ∧ b ≠ x ∧ x ≤ y ∧ x ≠ y := by
    refine ⟨⟨⟨0, by omega⟩⟩, ⟨⟨1, by omega⟩⟩, ⟨⟨2, by omega⟩⟩, ⟨⟨3, by omega⟩⟩, ?_⟩
    decide
  rcases h2_exists with ⟨a, b, x, y, hab, hax, haxne, hbx, hbxne, hxy, hxyne⟩
  have h1_none :
      ∀ a b x y : Fin 4,
        ¬ (a ≠ b ∧ witnessDAG₁.le a x ∧ a ≠ x ∧ witnessDAG₁.le b x ∧ b ≠ x ∧
           witnessDAG₁.le x y ∧ x ≠ y) := by
    decide
  let a' := e.symm a
  let b' := e.symm b
  let x' := e.symm x
  let y' := e.symm y
  have h1 := h1_none a'.idx b'.idx x'.idx y'.idx
  apply h1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; apply hab; exact e.symm.injective (by cases a'; cases b'; exact congrArg CausalDAG.EventPoset.mk h)
  · exact e.symm.map_rel_iff.mpr hax
  · intro h; apply haxne; exact e.symm.injective (by cases a'; cases x'; exact congrArg CausalDAG.EventPoset.mk h)
  · exact e.symm.map_rel_iff.mpr hbx
  · intro h; apply hbxne; exact e.symm.injective (by cases b'; cases x'; exact congrArg CausalDAG.EventPoset.mk h)
  · exact e.symm.map_rel_iff.mpr hxy
  · intro h; apply hxyne; exact e.symm.injective (by cases x'; cases y'; exact congrArg CausalDAG.EventPoset.mk h)

/-- Per-(rule, height) event count for a valid trace. -/
def ruleHeightCount {α : Type*} [DecidableEq α] (sys : List (Rule α)) (w₀ : List α)
    (steps : List StepSpec) (hvalid : traceValid sys w₀ steps = true) (rIdx h : Nat) : Nat :=
  let G := traceCausalDAG sys w₀ steps hvalid
  (List.finRange steps.length).countP fun e =>
    decide ((traceRuleSeq sys w₀ steps).getD e.val 0 = rIdx ∧ G.height e = h)

/-- Full statement of the length-5 witness: both complete reductions use both rules,
share identical word sequences, identical rule sequences, identical per-height event
counts, and identical per-(rule, height) event counts, yet have non-isomorphic event posets. -/
theorem witness_length_five :
    witnessWord.length = 5 ∧
    IsTwoRuleBinarySystem witnessSys ∧
    Confluent witnessSys ∧
    traceComplete witnessSys witnessWord witnessSteps₁ = true ∧
    traceComplete witnessSys witnessWord witnessSteps₂ = true ∧
    (0 ∈ traceRuleSeq witnessSys witnessWord witnessSteps₁ ∧
     1 ∈ traceRuleSeq witnessSys witnessWord witnessSteps₁) ∧
    (0 ∈ traceRuleSeq witnessSys witnessWord witnessSteps₂ ∧
     1 ∈ traceRuleSeq witnessSys witnessWord witnessSteps₂) ∧
    traceWords witnessSys witnessWord witnessSteps₁ =
      traceWords witnessSys witnessWord witnessSteps₂ ∧
    traceRuleSeq witnessSys witnessWord witnessSteps₁ =
      traceRuleSeq witnessSys witnessWord witnessSteps₂ ∧
    (∀ h, witnessDAG₁.heightCount h = witnessDAG₂.heightCount h) ∧
    (∀ rIdx h,
      ruleHeightCount witnessSys witnessWord witnessSteps₁ witnessSteps₁_valid rIdx h =
      ruleHeightCount witnessSys witnessWord witnessSteps₂ witnessSteps₂_valid rIdx h) ∧
    IsEmpty (CausalDAG.EventPoset witnessDAG₁ ≃o CausalDAG.EventPoset witnessDAG₂) := by
  refine ⟨rfl, witnessSys_isTwoRuleBinary, witnessSys_confluent,
    by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_,
    witness_posets_nonisomorphic⟩
  · intro h
    have hh : ∀ e : Fin 4, witnessDAG₁.height e = witnessDAG₂.height e := by decide
    simp only [CausalDAG.heightCount]
    congr 1; funext e; rw [hh e]
  · intro rIdx h
    have hh : ∀ e : Fin 4, witnessDAG₁.height e = witnessDAG₂.height e := by decide
    have hr : traceRuleSeq witnessSys witnessWord witnessSteps₁ =
        traceRuleSeq witnessSys witnessWord witnessSteps₂ := by decide
    change (List.finRange 4).countP (fun e => decide ((traceRuleSeq witnessSys witnessWord witnessSteps₁).getD e.val 0 = rIdx ∧ witnessDAG₁.height e = h)) =
      (List.finRange 4).countP (fun e => decide ((traceRuleSeq witnessSys witnessWord witnessSteps₂).getD e.val 0 = rIdx ∧ witnessDAG₂.height e = h))
    rw [hr]
    congr 1; funext e; rw [hh e]

/-! ### Structural exhaustion below length 5 (`w₀.length < 5`) -/

/-- Structural invariants satisfied by every valid trace of a `2 → 1` system:
1. Length conservation: `finalTs.length + steps.length = w₀.length`.
2. Producer uniqueness: every event `p < steps.length` appears at most once across
   `finalTs` and all `parents` lists — in particular:
   - Out-degree ≤ 1: no event `p` is a parent of two distinct events `e₁ ≠ e₂`.
   - Root-token accounting: every event `p` that is not a parent of any later event
     remains live in `finalTs` as a token with `producer = some p`, and distinct live
     producers occupy distinct positions in `finalTs`. -/
private lemma runStepsAux_twoToOne_invariants {sys : List (Rule Bool)}
    (h21 : ∀ r ∈ sys, IsTwoToOneRule r) :
    ∀ (e : Nat) (ts : List (Token Bool)) (steps : List StepSpec),
      (∀ t ∈ ts, ∀ p, t.producer = some p → p < e) →
      (ts.filterMap Token.producer).Nodup →
      (runStepsAux sys e ts steps).2.1 = true →
      (runStepsAux sys e ts steps).1.length + steps.length = ts.length ∧
      ((runStepsAux sys e ts steps).1.filterMap Token.producer).Nodup ∧
      (∀ p, p ∈ ts.filterMap Token.producer ∨ (e ≤ p ∧ p < e + steps.length) →
        p ∈ (runStepsAux sys e ts steps).1.filterMap Token.producer ∨
        ∃ i < steps.length, p ∈ ((runStepsAux sys e ts steps).2.2.2.2.getD i [])) ∧
      (∀ i j, i < steps.length → j < steps.length → ∀ p,
        p ∈ ((runStepsAux sys e ts steps).2.2.2.2.getD i []) →
        p ∈ ((runStepsAux sys e ts steps).2.2.2.2.getD j []) → i = j) := by
  intro e ts steps
  induction steps generalizing e ts with
  | nil =>
    intro _ hnodup _
    refine ⟨by simp [runStepsAux], by simpa [runStepsAux] using hnodup, ?_, ?_⟩
    · intro p hp
      rcases hp with hp | ⟨h1, h2⟩
      · left; simpa [runStepsAux] using hp
      · simp at h2; omega
    · intro i _ hi; simp at hi
  | cons sp rest ih =>
    intro hlt hnodup hok
    simp only [runStepsAux] at hok ⊢
    cases hget : sys[sp.ruleIdx]? with
    | none => simp [hget] at hok
    | some r =>
      simp only [hget] at hok ⊢
      cases hm : matchesAt r sp.pos ts with
      | false => simp [hm] at hok
      | true =>
        simp only [hm, ↓reduceIte] at hok ⊢
        have hr_mem : r ∈ sys := List.mem_of_getElem? hget
        have ⟨hlhs, hrhs⟩ := h21 r hr_mem
        have hm_prop : sp.pos + r.lhs.length ≤ ts.length ∧
            tokensWord ((ts.drop sp.pos).take r.lhs.length) = r.lhs := by
          simpa [matchesAt] using hm
        set consumed := (ts.drop sp.pos).take r.lhs.length
        set produced := r.rhs.map fun a => (⟨a, some e⟩ : Token Bool)
        set ts' := ts.take sp.pos ++ produced ++ ts.drop (sp.pos + r.lhs.length)
        have hdecomp : ts = ts.take sp.pos ++ consumed ++ ts.drop (sp.pos + r.lhs.length) := by
          have h2 : ts.drop sp.pos = consumed ++ ts.drop (sp.pos + r.lhs.length) := by
            rw [← List.drop_drop, List.take_append_drop]
          calc ts = ts.take sp.pos ++ ts.drop sp.pos := (List.take_append_drop sp.pos ts).symm
            _ = ts.take sp.pos ++ (consumed ++ ts.drop (sp.pos + r.lhs.length)) := by rw [h2]
            _ = ts.take sp.pos ++ consumed ++ ts.drop (sp.pos + r.lhs.length) := by
                rw [List.append_assoc]
        have hlen_ts' : ts'.length + 1 = ts.length := by
          have htake : (ts.take sp.pos).length = sp.pos :=
            List.length_take_of_le (by omega)
          have hdrop : (ts.drop (sp.pos + r.lhs.length)).length = ts.length - (sp.pos + r.lhs.length) :=
            List.length_drop
          have hprod : produced.length = 1 := by simp [produced, hrhs]
          simp only [ts', List.length_append, htake, hdrop, hprod]
          omega
        have hfm_ts : ts.filterMap Token.producer =
            (ts.take sp.pos).filterMap Token.producer ++
            consumed.filterMap Token.producer ++
            (ts.drop (sp.pos + r.lhs.length)).filterMap Token.producer := by
          conv_lhs => rw [hdecomp]
          simp [List.filterMap_append, List.append_assoc]
        have hfm_prod : produced.filterMap Token.producer = [e] := by
          rcases List.length_eq_one_iff.mp hrhs with ⟨c, hc⟩
          simp [produced, hc]
        have hfm_ts' : ts'.filterMap Token.producer =
            (ts.take sp.pos).filterMap Token.producer ++
            [e] ++
            (ts.drop (sp.pos + r.lhs.length)).filterMap Token.producer := by
          simp [ts', List.filterMap_append, hfm_prod, List.append_assoc]
        have hnodup_parts : ((ts.take sp.pos).filterMap Token.producer ++
            (ts.drop (sp.pos + r.lhs.length)).filterMap Token.producer).Nodup := by
          rw [hfm_ts] at hnodup
          have h1 := List.nodup_append.mp hnodup
          have h2 := List.nodup_append.mp h1.1
          rw [List.nodup_append]
          refine ⟨h2.1, h1.2.1, fun a ha b hb => h1.2.2 a (List.mem_append_left _ ha) b hb⟩
        have he_not_in_ts : e ∉ ts.filterMap Token.producer := by
          intro hmem
          rw [List.mem_filterMap] at hmem
          obtain ⟨t, ht, htp⟩ := hmem
          have := hlt t ht e htp
          omega
        have he_not_left : e ∉ (ts.take sp.pos).filterMap Token.producer := fun h =>
          he_not_in_ts (by rw [hfm_ts]; simp [h])
        have he_not_right : e ∉ (ts.drop (sp.pos + r.lhs.length)).filterMap Token.producer := fun h =>
          he_not_in_ts (by rw [hfm_ts]; simp [h])
        have hnodup' : (ts'.filterMap Token.producer).Nodup := by
          rw [hfm_ts']
          rw [List.nodup_append] at hnodup_parts
          rcases hnodup_parts with ⟨hnL, hnR, hdisj⟩
          rw [List.nodup_append]
          refine ⟨?_, hnR, ?_⟩
          · rw [List.nodup_append]
            exact ⟨hnL, List.nodup_singleton e, fun a ha b hb => by
              simp only [List.mem_singleton] at hb; subst hb; exact fun h => he_not_left (h ▸ ha)⟩
          · intro a ha b hb hab
            subst hab
            simp only [List.mem_append, List.mem_singleton] at ha
            rcases ha with ha | rfl
            · exact hdisj a ha a hb rfl
            · exact he_not_right hb
        have hlt' : ∀ t ∈ ts', ∀ p, t.producer = some p → p < e + 1 := by
          intro t ht p hp
          simp only [ts', List.mem_append, produced, List.mem_map] at ht
          rcases ht with (ht | ⟨a, _, rfl⟩) | ht
          · exact Nat.lt_succ_of_lt (hlt t (List.mem_of_mem_take ht) p hp)
          · simp at hp; omega
          · exact Nat.lt_succ_of_lt (hlt t (List.mem_of_mem_drop ht) p hp)
        have hdisj_consumed : ∀ p, p ∈ consumed.filterMap Token.producer →
            p ∉ ts'.filterMap Token.producer := by
          intro p hp hp'
          rw [hfm_ts] at hnodup
          have h1 := List.nodup_append.mp hnodup
          have h2 := List.nodup_append.mp h1.1
          rw [hfm_ts'] at hp'
          simp only [List.mem_append, List.mem_singleton] at hp'
          rcases hp' with (hpL | rfl) | hpR
          · exact h2.2.2 p hpL p hp rfl
          · exact he_not_in_ts (by rw [hfm_ts]; simp [hp])
          · exact h1.2.2 p (List.mem_append_right _ hp) p hpR rfl
        have hrec := ih (e + 1) ts' hlt' hnodup' hok
        rcases hrec with ⟨hlen_rec, hnodup_rec, hcov_rec, hout_rec⟩
        -- Note: applyAt produces (ts', (consumed.filterMap Token.producer).dedup)
        have happ : applyAt r sp.pos e ts = (ts', (consumed.filterMap Token.producer).dedup) := rfl
        rw [happ]
        refine ⟨by simp [List.length_cons]; omega, hnodup_rec, ?_, ?_⟩
        · intro p hp
          rcases hp with hp_ts | ⟨hge, hlt_end⟩
          · rw [hfm_ts] at hp_ts
            simp only [List.mem_append] at hp_ts
            rcases hp_ts with (hpL | hpC) | hpR
            · have hp_ts' : p ∈ ts'.filterMap Token.producer := by rw [hfm_ts']; simp [hpL]
              rcases hcov_rec p (Or.inl hp_ts') with hfin | ⟨i, hi, hpi⟩
              · exact Or.inl hfin
              · exact Or.inr ⟨i + 1, by simp; omega, by simpa using hpi⟩
            · exact Or.inr ⟨0, by simp, by simp [hpC]⟩
            · have hp_ts' : p ∈ ts'.filterMap Token.producer := by rw [hfm_ts']; simp [hpR]
              rcases hcov_rec p (Or.inl hp_ts') with hfin | ⟨i, hi, hpi⟩
              · exact Or.inl hfin
              · exact Or.inr ⟨i + 1, by simp; omega, by simpa using hpi⟩
          · by_cases hpe : p = e
            · subst hpe
              have hp_ts' : p ∈ ts'.filterMap Token.producer := by rw [hfm_ts']; simp
              rcases hcov_rec p (Or.inl hp_ts') with hfin | ⟨i, hi, hpi⟩
              · exact Or.inl hfin
              · exact Or.inr ⟨i + 1, by simp; omega, by simpa using hpi⟩
            · rcases hcov_rec p (Or.inr ⟨by omega, by simp at hlt_end; omega⟩) with hfin | ⟨i, hi, hpi⟩
              · exact Or.inl hfin
              · exact Or.inr ⟨i + 1, by simp; omega, by simpa using hpi⟩
        · intro i j hi hj p hpi hpj
          cases i with
          | zero =>
            cases j with
            | zero => rfl
            | succ j' =>
              simp only [List.getD_cons_zero, List.mem_dedup] at hpi
              simp only [List.getD_cons_succ] at hpj
              -- Any p ∈ consumed is NOT in ts', and p < e, so p can NEVER appear in rest!
              have hp_not_ts' : p ∉ ts'.filterMap Token.producer := hdisj_consumed p hpi
              have hp_lt_e : p < e := by
                rw [List.mem_filterMap] at hpi
                obtain ⟨t, ht, htp⟩ := hpi
                exact hlt t (List.mem_of_mem_drop (List.mem_of_mem_take ht)) p htp
              -- Prove by contradiction: every parent appearing in rest is either in ts' or ≥ e+1
              exfalso
              have hmem_rest : ∀ (e₀ : Nat) (s₀ : List (Token Bool)) (st : List StepSpec),
                  (runStepsAux sys e₀ s₀ st).2.1 = true →
                  ∀ k q, q ∈ ((runStepsAux sys e₀ s₀ st).2.2.2.2.getD k []) →
                    q ∈ s₀.filterMap Token.producer ∨ e₀ ≤ q := by
                intro e₀ s₀ st
                induction st generalizing e₀ s₀ with
                | nil => intro _ k q hq; simp [runStepsAux] at hq
                | cons sp₀ st₀ ih₀ =>
                  intro hok₀ k q hq
                  simp only [runStepsAux] at hok₀ hq
                  cases hg₀ : sys[sp₀.ruleIdx]? with
                  | none => simp [hg₀] at hok₀
                  | some r₀ =>
                    simp only [hg₀] at hok₀ hq
                    cases hm₀ : matchesAt r₀ sp₀.pos s₀ with
                    | false => simp [hm₀] at hok₀
                    | true =>
                      simp only [hm₀, ↓reduceIte] at hok₀ hq
                      cases k with
                      | zero =>
                        simp only [List.getD_cons_zero, applyAt, List.mem_dedup,
                          List.mem_filterMap] at hq
                        obtain ⟨t, ht, htp⟩ := hq
                        left
                        exact List.mem_filterMap.mpr
                          ⟨t, List.mem_of_mem_drop (List.mem_of_mem_take ht), htp⟩
                      | succ k' =>
                        simp only [List.getD_cons_succ] at hq
                        rcases ih₀ (e₀ + 1) (applyAt r₀ sp₀.pos e₀ s₀).1 hok₀ k' q hq with hq' | hge'
                        · rw [List.mem_filterMap] at hq'
                          obtain ⟨t, ht, htp⟩ := hq'
                          simp only [applyAt, List.mem_append, List.mem_map] at ht
                          rcases ht with (ht | ⟨a, _, rfl⟩) | ht
                          · left; exact List.mem_filterMap.mpr ⟨t, List.mem_of_mem_take ht, htp⟩
                          · simp at htp; right; omega
                          · left; exact List.mem_filterMap.mpr ⟨t, List.mem_of_mem_drop ht, htp⟩
                        · right; omega
              rcases hmem_rest (e + 1) ts' rest hok j' p hpj with h1 | h2
              · exact hp_not_ts' h1
              · omega
          | succ i' =>
            cases j with
            | zero =>
              simp only [List.getD_cons_zero, List.mem_dedup] at hpj
              simp only [List.getD_cons_succ] at hpi
              have hp_not_ts' : p ∉ ts'.filterMap Token.producer := hdisj_consumed p hpj
              have hp_lt_e : p < e := by
                rw [List.mem_filterMap] at hpj
                obtain ⟨t, ht, htp⟩ := hpj
                exact hlt t (List.mem_of_mem_drop (List.mem_of_mem_take ht)) p htp
              exfalso
              have hmem_rest : ∀ (e₀ : Nat) (s₀ : List (Token Bool)) (st : List StepSpec),
                  (runStepsAux sys e₀ s₀ st).2.1 = true →
                  ∀ k q, q ∈ ((runStepsAux sys e₀ s₀ st).2.2.2.2.getD k []) →
                    q ∈ s₀.filterMap Token.producer ∨ e₀ ≤ q := by
                intro e₀ s₀ st
                induction st generalizing e₀ s₀ with
                | nil => intro _ k q hq; simp [runStepsAux] at hq
                | cons sp₀ st₀ ih₀ =>
                  intro hok₀ k q hq
                  simp only [runStepsAux] at hok₀ hq
                  cases hg₀ : sys[sp₀.ruleIdx]? with
                  | none => simp [hg₀] at hok₀
                  | some r₀ =>
                    simp only [hg₀] at hok₀ hq
                    cases hm₀ : matchesAt r₀ sp₀.pos s₀ with
                    | false => simp [hm₀] at hok₀
                    | true =>
                      simp only [hm₀, ↓reduceIte] at hok₀ hq
                      cases k with
                      | zero =>
                        simp only [List.getD_cons_zero, applyAt, List.mem_dedup,
                          List.mem_filterMap] at hq
                        obtain ⟨t, ht, htp⟩ := hq
                        left
                        exact List.mem_filterMap.mpr
                          ⟨t, List.mem_of_mem_drop (List.mem_of_mem_take ht), htp⟩
                      | succ k' =>
                        simp only [List.getD_cons_succ] at hq
                        rcases ih₀ (e₀ + 1) (applyAt r₀ sp₀.pos e₀ s₀).1 hok₀ k' q hq with hq' | hge'
                        · rw [List.mem_filterMap] at hq'
                          obtain ⟨t, ht, htp⟩ := hq'
                          simp only [applyAt, List.mem_append, List.mem_map] at ht
                          rcases ht with (ht | ⟨a, _, rfl⟩) | ht
                          · left; exact List.mem_filterMap.mpr ⟨t, List.mem_of_mem_take ht, htp⟩
                          · simp at htp; right; omega
                          · left; exact List.mem_filterMap.mpr ⟨t, List.mem_of_mem_drop ht, htp⟩
                        · right; omega
              rcases hmem_rest (e + 1) ts' rest hok i' p hpi with h1 | h2
              · exact hp_not_ts' h1
              · omega
            | succ j' =>
              simp only [List.getD_cons_succ] at hpi hpj
              congr 1
              exact hout_rec i' j' (by simp at hi; omega) (by simp at hj; omega) p hpi hpj

/-- Consequences for the causal DAG of any valid trace of a `2 → 1` system on `w₀`:
- `steps.length ≤ 3` whenever `w₀.length ≤ 4` (since at least 1 token remains after ≥ 1 step),
- every event has out-degree ≤ 1,
- if `steps.length = 3` and `w₀.length ≤ 4`, then `finalTs.length ≤ 1`, so at most 1 event
  can be a root (have no child), forcing both events `0` and `1` to have a child. -/
private lemma twoToOne_dag_properties {sys : List (Rule Bool)}
    (h21 : ∀ r ∈ sys, IsTwoToOneRule r) {w₀ : List Bool} {steps : List StepSpec}
    (hvalid : traceValid sys w₀ steps = true) :
    let G := traceCausalDAG sys w₀ steps hvalid
    (steps.length ≠ 0 → steps.length + 1 ≤ w₀.length) ∧
    (∀ e₁ e₂ p : Fin steps.length, p ∈ G.parents e₁ → p ∈ G.parents e₂ → e₁ = e₂) ∧
    (steps.length = 3 → w₀.length ≤ 4 →
      ∀ p : Fin steps.length, p.val < 2 → ∃ e : Fin steps.length, p ∈ G.parents e) := by
  have hinit_lt : ∀ t ∈ initTokens w₀, ∀ p, t.producer = some p → p < 0 := by
    intro t ht p hp
    rw [initTokens, List.mem_map] at ht
    rcases ht with ⟨_, _, rfl⟩
    simp at hp
  have hinit_nodup : ((initTokens w₀).filterMap Token.producer).Nodup := by
    have : (initTokens w₀).filterMap Token.producer = [] := by
      induction w₀ with
      | nil => rfl
      | cons a t ih => simp [initTokens]
    simp [this]
  have ⟨hlen, hnodup, hcov, hout⟩ :=
    runStepsAux_twoToOne_invariants h21 0 (initTokens w₀) steps hinit_lt hinit_nodup hvalid
  have hfinal_len : (traceFinalTokens sys w₀ steps).length + steps.length = w₀.length := by
    simpa [traceFinalTokens, runTrace] using hlen
  have hmem_parents_iff : ∀ (e p : Fin steps.length),
      p ∈ (traceCausalDAG sys w₀ steps hvalid).parents e ↔
      p.val ∈ (traceParents sys w₀ steps).getD e.val [] := by
    intro e p
    simp only [traceCausalDAG, List.mem_pmap]
    constructor
    · rintro ⟨q, hq, hEq⟩
      have : q = p.val := congrArg Fin.val hEq
      exact this ▸ hq
    · intro hp
      exact ⟨p.val, hp, Fin.ext rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · intro hne
    -- When steps is nonempty, event `steps.length - 1` cannot be a parent of any event (since all
    -- events have index < steps.length and parents < child), so it MUST remain in finalTokens!
    have hlast_pos : 0 < steps.length := Nat.pos_of_ne_zero hne
    have hcov_last := hcov (steps.length - 1) (Or.inr ⟨Nat.zero_le _, by omega⟩)
    rcases hcov_last with hfin | ⟨i, hi, hpi⟩
    · rw [List.mem_filterMap] at hfin
      obtain ⟨t, ht, _⟩ := hfin
      have hpos : 0 < (traceFinalTokens sys w₀ steps).length :=
        List.length_pos_of_mem ht
      omega
    · have hlt := runStepsAux_producer_lt sys 0 (initTokens w₀) steps hinit_lt hvalid i
        (steps.length - 1) hpi
      omega
  · intro e₁ e₂ p hp₁ hp₂
    rw [hmem_parents_iff] at hp₁ hp₂
    exact Fin.ext (hout e₁.val e₂.val e₁.isLt e₂.isLt p.val hp₁ hp₂)
  · intro hlen3 hw4 p hp2
    have hfl1 : (traceFinalTokens sys w₀ steps).length ≤ 1 := by omega
    -- Event 2 has no child, so 2 ∈ finalTokens.filterMap Token.producer!
    have h2_in : 2 ∈ (traceFinalTokens sys w₀ steps).filterMap Token.producer := by
      rcases hcov 2 (Or.inr ⟨Nat.zero_le _, by omega⟩) with hfin | ⟨i, hi, hpi⟩
      · exact hfin
      · have hlt := runStepsAux_producer_lt sys 0 (initTokens w₀) steps hinit_lt hvalid i 2 hpi
        omega
    -- If p were also in finalTokens, we'd have two distinct elements p ≠ 2 in finalTokens.filterMap,
    -- contradicting length ≤ 1!
    rcases hcov p.val (Or.inr ⟨Nat.zero_le _, by omega⟩) with hp_fin | ⟨i, hi, hpi⟩
    · exfalso
      have hsub_len : ((traceFinalTokens sys w₀ steps).filterMap Token.producer).length ≤ 1 :=
        le_trans (List.length_filterMap_le _ _) hfl1
      rcases List.mem_filterMap.mp h2_in with ⟨t₂, ht₂, htp₂⟩
      rcases List.mem_filterMap.mp hp_fin with ⟨tp, htp_mem, htp_eq⟩
      have hlen_eq : (traceFinalTokens sys w₀ steps).length = 1 := by
        have := List.length_pos_of_mem ht₂; omega
      rcases List.length_eq_one_iff.mp hlen_eq with ⟨x, hx⟩
      have htp_mem' : tp ∈ traceFinalTokens sys w₀ steps := htp_mem
      rw [hx] at ht₂ htp_mem'
      simp only [List.mem_singleton] at ht₂ htp_mem'
      subst ht₂; subst htp_mem'
      rw [htp₂] at htp_eq
      simp at htp_eq
      omega
    · exact ⟨⟨i, hi⟩, (hmem_parents_iff ⟨i, hi⟩ p).mpr hpi⟩

/-- Helper: two `CausalDAG n` with identical `le` relations have order-isomorphic `EventPoset`s. -/
private def orderIsoOfLeEq {n : Nat} {G₁ G₂ : CausalDAG n}
    (hle : ∀ a b, G₁.le a b ↔ G₂.le a b) :
    CausalDAG.EventPoset G₁ ≃o CausalDAG.EventPoset G₂ where
  toFun x := ⟨x.idx⟩
  invFun x := ⟨x.idx⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by
    intro a b
    exact (hle a.idx b.idx).symm

/-- For `n = 2`, a `CausalDAG 2` is uniquely determined up to equality of `le` by
whether `0 ∈ parents 1`, which is uniquely determined by `heightCount 2`. -/
private lemma dag2_le_iff_heightCount2 (G : CausalDAG 2) :
    (∀ a b : Fin 2, G.le a b ↔ (a = b ∨ (a.val = 0 ∧ b.val = 1 ∧ G.heightCount 2 = 1))) := by
  let z : Fin 2 := ⟨0, by omega⟩
  let o : Fin 2 := ⟨1, by omega⟩
  have hz : z.val = 0 := rfl
  have ho : o.val = 1 := rfl
  have hp0 : G.parents z = [] := by
    cases h : G.parents z with
    | nil => rfl
    | cons p ps => have := G.acyclic z p (by simp [h]); omega
  have hh0 : G.height z = 1 := by rw [CausalDAG.height_eq, hp0]; rfl
  have hp1_sub : ∀ p ∈ G.parents o, p = z := fun p hp => by
    have := G.acyclic o p hp; exact Fin.ext (by omega)
  have hfr2 : List.finRange 2 = [z, o] := rfl
  by_cases h01 : z ∈ G.parents o
  · have hh1 : G.height o = 2 := by
      rw [CausalDAG.height_eq]
      have hmap : ∀ x ∈ (G.parents o).map G.height, x = 1 := by
        intro x hx
        rw [List.mem_map] at hx
        obtain ⟨p, hp, rfl⟩ := hx
        rw [hp1_sub p hp, hh0]
      have hne : (G.parents o).map G.height ≠ [] := by
        intro h; exact List.not_mem_nil (h ▸ List.mem_map_of_mem h01)
      have hfold : ∀ l : List Nat, l ≠ [] → (∀ x ∈ l, x = 1) → l.foldr max 0 = 1 := by
        intro l
        induction l with
        | nil => intro h; exact absurd rfl h
        | cons x xs ih =>
          intro _ hall
          have hx : x = 1 := hall x (by simp)
          cases xs with
          | nil => simp [hx]
          | cons y ys =>
            have hys := ih (by simp) (fun z hz => hall z (by simp [hz]))
            simp [hx, hys]
      rw [hfold _ hne hmap]
    have hc2 : G.heightCount 2 = 1 := by
      simp [CausalDAG.heightCount, hfr2, hh0, hh1]
    intro a b
    fin_cases a <;> fin_cases b
    · exact ⟨fun _ => Or.inl rfl, fun _ => Relation.ReflTransGen.refl⟩
    · simp only [hc2, and_self, or_true, iff_true]
      exact Relation.ReflTransGen.single h01
    · constructor
      · intro h; have := G.le_val_le h; simp at this
      · intro h; rcases h with h | ⟨h, _⟩ <;> simp at h
    · exact ⟨fun _ => Or.inl rfl, fun _ => Relation.ReflTransGen.refl⟩
  · have hp1 : G.parents o = [] := by
      cases h : G.parents o with
      | nil => rfl
      | cons p ps =>
        have hpz : p = z := hp1_sub p (by simp [h])
        exact absurd (hpz ▸ (by simp [h] : p ∈ G.parents o)) h01
    have hh1 : G.height o = 1 := by rw [CausalDAG.height_eq, hp1]; rfl
    have hc2 : G.heightCount 2 = 0 := by
      simp [CausalDAG.heightCount, hfr2, hh0, hh1]
    intro a b
    fin_cases a <;> fin_cases b
    · exact ⟨fun _ => Or.inl rfl, fun _ => Relation.ReflTransGen.refl⟩
    · simp only [hc2, zero_ne_one, and_false, or_false]
      constructor
      · intro h
        rcases Relation.ReflTransGen.cases_tail h with hEq | ⟨p, _, hpo⟩
        · exact absurd hEq (by decide)
        · exact absurd hpo (by change p ∉ G.parents o; rw [hp1]; simp)
      · intro h; exact absurd h (by decide)
    · constructor
      · intro h; have := G.le_val_le h; simp at this
      · intro h; rcases h with h | ⟨h, _⟩ <;> simp at h
    · exact ⟨fun _ => Or.inl rfl, fun _ => Relation.ReflTransGen.refl⟩

/-- For `n = 3`, any `CausalDAG 3` with out-degree ≤ 1 where both `0` and `1` have a child
is either the 3-chain `0 < 1 < 2` (with `heightCount 3 = 1`) or the cherry `0 < 2, 1 < 2`
(with `heightCount 3 = 0`). -/
private lemma dag3_le_iff_heightCount3 (G : CausalDAG 3)
    (hout : ∀ e₁ e₂ p : Fin 3, p ∈ G.parents e₁ → p ∈ G.parents e₂ → e₁ = e₂)
    (hchild : ∀ p : Fin 3, p.val < 2 → ∃ e : Fin 3, p ∈ G.parents e) :
    ∀ a b : Fin 3, G.le a b ↔
      (a = b ∨ b.val = 2 ∨ (a.val = 0 ∧ b.val = 1 ∧ G.heightCount 3 = 1)) := by
  let e0 : Fin 3 := ⟨0, by omega⟩
  let e1 : Fin 3 := ⟨1, by omega⟩
  let e2 : Fin 3 := ⟨2, by omega⟩
  have he0 : e0.val = 0 := rfl
  have he1 : e1.val = 1 := rfl
  have he2 : e2.val = 2 := rfl
  have hfr3 : List.finRange 3 = [e0, e1, e2] := rfl
  have hp0 : G.parents e0 = [] := by
    cases h : G.parents e0 with
    | nil => rfl
    | cons p ps => have := G.acyclic e0 p (by simp [h]); omega
  have hh0 : G.height e0 = 1 := by rw [CausalDAG.height_eq, hp0]; rfl
  -- Event 1 must have a child, which can only be event 2
  have h12 : e1 ∈ G.parents e2 := by
    obtain ⟨e, he⟩ := hchild e1 (by decide)
    have hlt := G.acyclic e e1 he
    have : e = e2 := Fin.ext (by omega)
    exact this ▸ he
  -- Event 0 must have a child, which is either event 1 or event 2 (and not both by hout)
  obtain ⟨c0, hc0⟩ := hchild e0 (by decide)
  have hc0_gt : 0 < c0.val := by have := G.acyclic c0 e0 hc0; omega
  have hfold_const : ∀ (k : Nat) (l : List Nat), l ≠ [] → (∀ x ∈ l, x = k) →
      l.foldr max 0 = k := by
    intro k l
    induction l with
    | nil => intro h; exact absurd rfl h
    | cons x xs ih =>
      intro _ hall
      have hx : x = k := hall x (by simp)
      cases xs with
      | nil => simp [hx]
      | cons y ys =>
        have hys := ih (by simp) (fun z hz => hall z (by simp [hz]))
        simp [hx, hys]
  by_cases hc01 : c0 = e1
  · -- Case 1: 3-chain `0 → 1 → 2`
    subst hc01
    have h0_not_2 : e0 ∉ G.parents e2 := fun h => by
      have := hout e1 e2 e0 hc0 h
      exact absurd (congrArg Fin.val this) (by decide)
    have hh1 : G.height e1 = 2 := by
      rw [CausalDAG.height_eq]
      have hmap : ∀ x ∈ (G.parents e1).map G.height, x = 1 := by
        intro x hx; rw [List.mem_map] at hx; obtain ⟨p, hp, rfl⟩ := hx
        have hlt := G.acyclic e1 p hp
        have : p = e0 := Fin.ext (by omega)
        rw [this, hh0]
      have hne : (G.parents e1).map G.height ≠ [] := fun h =>
        List.not_mem_nil (h ▸ List.mem_map_of_mem hc0)
      rw [hfold_const 1 _ hne hmap]
    have hh2 : G.height e2 = 3 := by
      rw [CausalDAG.height_eq]
      have hmap : ∀ x ∈ (G.parents e2).map G.height, x = 2 := by
        intro x hx; rw [List.mem_map] at hx; obtain ⟨p, hp, rfl⟩ := hx
        have hlt := G.acyclic e2 p hp
        have hp_ne0 : p ≠ e0 := fun heq => h0_not_2 (heq ▸ hp)
        have : p = e1 := Fin.ext (by
          have : p.val ≠ 0 := fun hv => hp_ne0 (Fin.ext (by omega))
          omega)
        rw [this, hh1]
      have hne : (G.parents e2).map G.height ≠ [] := fun h =>
        List.not_mem_nil (h ▸ List.mem_map_of_mem h12)
      rw [hfold_const 2 _ hne hmap]
    have hc3 : G.heightCount 3 = 1 := by
      simp [CausalDAG.heightCount, hfr3, hh0, hh1, hh2]
    intro a b
    fin_cases a <;> fin_cases b
    · exact ⟨fun _ => Or.inl rfl, fun _ => Relation.ReflTransGen.refl⟩
    · simp only [hc3, and_self, or_true, iff_true]
      exact Relation.ReflTransGen.single hc0
    · simp only [true_or, or_true, iff_true]
      exact Relation.ReflTransGen.tail (Relation.ReflTransGen.single hc0) h12
    · constructor
      · intro h; have := G.le_val_le h; simp at this
      · intro h; rcases h with h | h | ⟨h, _⟩ <;> simp at h
    · exact ⟨fun _ => Or.inl rfl, fun _ => Relation.ReflTransGen.refl⟩
    · simp only [true_or, or_true, iff_true]
      exact Relation.ReflTransGen.single h12
    · constructor
      · intro h; have := G.le_val_le h; simp at this
      · intro h; rcases h with h | h | ⟨h, _⟩ <;> simp at h
    · constructor
      · intro h; have := G.le_val_le h; simp at this
      · intro h; rcases h with h | h | ⟨h, _⟩ <;> simp at h
    · exact ⟨fun _ => Or.inl rfl, fun _ => Relation.ReflTransGen.refl⟩
  · -- Case 2: cherry `0 → 2`, `1 → 2`
    have hc02 : c0 = e2 := Fin.ext (by
      have : c0.val ≠ 1 := fun hv => hc01 (Fin.ext (by omega))
      omega)
    subst hc02
    have h0_not_1 : e0 ∉ G.parents e1 := fun h => by
      have := hout e1 e2 e0 h hc0
      exact absurd (congrArg Fin.val this) (by decide)
    have hp1 : G.parents e1 = [] := by
      cases h : G.parents e1 with
      | nil => rfl
      | cons p ps =>
        have hlt := G.acyclic e1 p (by simp [h])
        have : p = e0 := Fin.ext (by omega)
        exact absurd (this ▸ (by simp [h] : p ∈ G.parents e1)) h0_not_1
    have hh1 : G.height e1 = 1 := by rw [CausalDAG.height_eq, hp1]; rfl
    have hh2 : G.height e2 = 2 := by
      rw [CausalDAG.height_eq]
      have hmap : ∀ x ∈ (G.parents e2).map G.height, x = 1 := by
        intro x hx; rw [List.mem_map] at hx; obtain ⟨p, hp, rfl⟩ := hx
        have hlt := G.acyclic e2 p hp
        have hp_cases : p = e0 ∨ p = e1 := by
          by_cases hv : p.val = 0
          · left; exact Fin.ext (by omega)
          · right; exact Fin.ext (by omega)
        rcases hp_cases with rfl | rfl
        · exact hh0
        · exact hh1
      have hne : (G.parents e2).map G.height ≠ [] := fun h =>
        List.not_mem_nil (h ▸ List.mem_map_of_mem h12)
      rw [hfold_const 1 _ hne hmap]
    have hc3 : G.heightCount 3 = 0 := by
      simp [CausalDAG.heightCount, hfr3, hh0, hh1, hh2]
    intro a b
    fin_cases a <;> fin_cases b
    · exact ⟨fun _ => Or.inl rfl, fun _ => Relation.ReflTransGen.refl⟩
    · simp only [hc3, zero_ne_one, and_false, or_false]
      constructor
      · intro h
        rcases Relation.ReflTransGen.cases_tail h with hEq | ⟨p, _, hpo⟩
        · exact absurd hEq (by decide)
        · exact absurd hpo (by change p ∉ G.parents e1; rw [hp1]; simp)
      · intro h; rcases h with h | h <;> simp at h
    · simp only [true_or, or_true, iff_true]
      exact Relation.ReflTransGen.single hc0
    · constructor
      · intro h; have := G.le_val_le h; simp at this
      · intro h; rcases h with h | h | ⟨h, _⟩ <;> simp at h
    · exact ⟨fun _ => Or.inl rfl, fun _ => Relation.ReflTransGen.refl⟩
    · simp only [true_or, or_true, iff_true]
      exact Relation.ReflTransGen.single h12
    · constructor
      · intro h; have := G.le_val_le h; simp at this
      · intro h; rcases h with h | h | ⟨h, _⟩ <;> simp at h
    · constructor
      · intro h; have := G.le_val_le h; simp at this
      · intro h; rcases h with h | h | ⟨h, _⟩ <;> simp at h
    · exact ⟨fun _ => Or.inl rfl, fun _ => Relation.ReflTransGen.refl⟩

/-- Helper lemma on abstract `CausalDAG k` for `k ≤ 3` with out-degree ≤ 1 and root-bound. -/
private lemma dag_iso_of_le_three :
    ∀ {k : Nat} (G₁ G₂ : CausalDAG k),
      k ≤ 3 →
      (∀ e₁ e₂ p : Fin k, p ∈ G₁.parents e₁ → p ∈ G₁.parents e₂ → e₁ = e₂) →
      (∀ e₁ e₂ p : Fin k, p ∈ G₂.parents e₁ → p ∈ G₂.parents e₂ → e₁ = e₂) →
      (k = 3 → ∀ p : Fin k, p.val < 2 → ∃ e : Fin k, p ∈ G₁.parents e) →
      (k = 3 → ∀ p : Fin k, p.val < 2 → ∃ e : Fin k, p ∈ G₂.parents e) →
      (∀ h, G₁.heightCount h = G₂.heightCount h) →
      Nonempty (CausalDAG.EventPoset G₁ ≃o CausalDAG.EventPoset G₂)
  | 0, _, _, _, _, _, _, _, _ => ⟨orderIsoOfLeEq fun a => Fin.elim0 a⟩
  | 1, _, _, _, _, _, _, _, _ =>
    ⟨orderIsoOfLeEq fun a b => by
      fin_cases a; fin_cases b
      exact ⟨fun _ => Relation.ReflTransGen.refl, fun _ => Relation.ReflTransGen.refl⟩⟩
  | 2, G₁, G₂, _, _, _, _, _, hheights =>
    ⟨orderIsoOfLeEq fun a b => by
      rw [dag2_le_iff_heightCount2 G₁, dag2_le_iff_heightCount2 G₂, hheights 2]⟩
  | 3, G₁, G₂, _, hout₁, hout₂, hchild₁, hchild₂, hheights =>
    ⟨orderIsoOfLeEq fun a b => by
      rw [dag3_le_iff_heightCount3 G₁ hout₁ (hchild₁ rfl),
          dag3_le_iff_heightCount3 G₂ hout₂ (hchild₂ rfl),
          hheights 3]⟩
  | k + 4, _, _, hk, _, _, _, _, _ => by omega

/-- Helper lemma on abstract `CausalDAG k₁` and `CausalDAG k₂` with `k₁ = k₂ ≤ 3`. -/
private lemma dag_iso_of_le_three_eq {k₁ k₂ : Nat} (hkEq : k₁ = k₂)
    (G₁ : CausalDAG k₁) (G₂ : CausalDAG k₂)
    (hk : k₁ ≤ 3)
    (hout₁ : ∀ e₁ e₂ p : Fin k₁, p ∈ G₁.parents e₁ → p ∈ G₁.parents e₂ → e₁ = e₂)
    (hout₂ : ∀ e₁ e₂ p : Fin k₂, p ∈ G₂.parents e₁ → p ∈ G₂.parents e₂ → e₁ = e₂)
    (hchild₁ : k₁ = 3 → ∀ p : Fin k₁, p.val < 2 → ∃ e : Fin k₁, p ∈ G₁.parents e)
    (hchild₂ : k₂ = 3 → ∀ p : Fin k₂, p.val < 2 → ∃ e : Fin k₂, p ∈ G₂.parents e)
    (hheights : ∀ h, G₁.heightCount h = G₂.heightCount h) :
    Nonempty (CausalDAG.EventPoset G₁ ≃o CausalDAG.EventPoset G₂) := by
  subst hkEq
  exact dag_iso_of_le_three G₁ G₂ hk hout₁ hout₂ hchild₁ hchild₂ hheights

/-- Structural exhaustion below length 5: for ANY binary `2 → 1` rewriting system and ANY
initial word `w₀` of length `< 5`, any two valid traces of equal length with identical
per-height event counts have order-isomorphic causal event posets. -/
theorem no_ambiguity_below_five {sys : List (Rule Bool)}
    (h21 : ∀ r ∈ sys, IsTwoToOneRule r) {w₀ : List Bool} (hw : w₀.length < 5)
    {s₁ s₂ : List StepSpec} (hv₁ : traceValid sys w₀ s₁ = true) (hv₂ : traceValid sys w₀ s₂ = true)
    (hlen : s₁.length = s₂.length)
    (hheights : ∀ h,
      (traceCausalDAG sys w₀ s₁ hv₁).heightCount h =
      (traceCausalDAG sys w₀ s₂ hv₂).heightCount h) :
    Nonempty (CausalDAG.EventPoset (traceCausalDAG sys w₀ s₁ hv₁) ≃o
              CausalDAG.EventPoset (traceCausalDAG sys w₀ s₂ hv₂)) := by
  have ⟨hbound₁, hout₁, hchild₁⟩ := twoToOne_dag_properties h21 hv₁
  have ⟨_, hout₂, hchild₂⟩ := twoToOne_dag_properties h21 hv₂
  have hk_le3 : s₁.length ≤ 3 := by
    by_cases h0 : s₁.length = 0
    · omega
    · have := hbound₁ h0; omega
  exact dag_iso_of_le_three_eq hlen
    (traceCausalDAG sys w₀ s₁ hv₁) (traceCausalDAG sys w₀ s₂ hv₂)
    hk_le3 hout₁ hout₂ (fun h3 => hchild₁ h3 (by omega)) (fun h3 => hchild₂ h3 (by omega)) hheights

/-- Predicate capturing Target A (Codex #8): initial word length `n` admits a globally
confluent binary 2-rule `ab → c` system and two complete reductions using both rules,
with identical word logs, rule logs, and per-height event counts, yet non-isomorphic
causal event posets. -/
def AmbiguousConfluentLength (n : Nat) : Prop :=
  ∃ (sys : List (Rule Bool)) (w₀ : List Bool) (s₁ s₂ : List StepSpec)
    (hv₁ : traceValid sys w₀ s₁ = true) (hv₂ : traceValid sys w₀ s₂ = true),
    w₀.length = n ∧
    IsTwoRuleBinarySystem sys ∧
    Confluent sys ∧
    traceComplete sys w₀ s₁ = true ∧
    traceComplete sys w₀ s₂ = true ∧
    (0 ∈ traceRuleSeq sys w₀ s₁ ∧ 1 ∈ traceRuleSeq sys w₀ s₁) ∧
    (0 ∈ traceRuleSeq sys w₀ s₂ ∧ 1 ∈ traceRuleSeq sys w₀ s₂) ∧
    traceWords sys w₀ s₁ = traceWords sys w₀ s₂ ∧
    traceRuleSeq sys w₀ s₁ = traceRuleSeq sys w₀ s₂ ∧
    (∀ h, (traceCausalDAG sys w₀ s₁ hv₁).heightCount h =
          (traceCausalDAG sys w₀ s₂ hv₂).heightCount h) ∧
    IsEmpty (CausalDAG.EventPoset (traceCausalDAG sys w₀ s₁ hv₁) ≃o
             CausalDAG.EventPoset (traceCausalDAG sys w₀ s₂ hv₂))

lemma runStepsAux_ruleSeq_length {α : Type*} [DecidableEq α] (sys : List (Rule α)) :
    ∀ (e : Nat) (ts : List (Token α)) (steps : List StepSpec),
      (runStepsAux sys e ts steps).2.1 = true →
      (runStepsAux sys e ts steps).2.2.2.1.length = steps.length
  | _, _, [], _ => rfl
  | e, ts, sp :: rest, hok => by
    simp only [runStepsAux] at hok ⊢
    cases hget : sys[sp.ruleIdx]? with
    | none => simp [hget] at hok
    | some r =>
      simp only [hget] at hok ⊢
      cases hm : matchesAt r sp.pos ts with
      | false => simp [hm] at hok
      | true =>
        simp only [hm, ↓reduceIte] at hok ⊢
        have ih := runStepsAux_ruleSeq_length sys (e + 1) (applyAt r sp.pos e ts).1 rest hok
        simp [ih]

/-- Target A (Codex #8): the exact minimum initial word length is 5. -/
theorem minimum_ambiguous_length_is_five : IsLeast { n : Nat | AmbiguousConfluentLength n } 5 := by
  constructor
  · rcases witness_length_five with ⟨hw, hsys, hconf, hc₁, hc₂, hb₁, hb₂, hws, hrs, hht, _, hne⟩
    exact ⟨witnessSys, witnessWord, witnessSteps₁, witnessSteps₂,
      witnessSteps₁_valid, witnessSteps₂_valid,
      hw, hsys, hconf, hc₁, hc₂, hb₁, hb₂, hws, hrs, hht, hne⟩
  · intro n hn
    by_contra hlt
    have hlt5 : n < 5 := by omega
    rcases hn with ⟨sys, w₀, s₁, s₂, hv₁, hv₂, hwn, hsys, _, _, _, _, _, _, hrs, hht, hempty⟩
    have hlen : s₁.length = s₂.length := by
      have h1 := runStepsAux_ruleSeq_length sys 0 (initTokens w₀) s₁ hv₁
      have h2 := runStepsAux_ruleSeq_length sys 0 (initTokens w₀) s₂ hv₂
      have h3 : (traceRuleSeq sys w₀ s₁).length = (traceRuleSeq sys w₀ s₂).length :=
        congrArg List.length hrs
      simpa [traceRuleSeq, runTrace, h1, h2] using h3
    obtain ⟨iso⟩ := no_ambiguity_below_five hsys.2.2 (hwn ▸ hlt5) hv₁ hv₂ hlen hht
    exact hempty.false iso

end Unification.Rewriting.MinimumAmbiguity
