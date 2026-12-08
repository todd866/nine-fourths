import Mathlib.Data.List.Basic
import Mathlib.Data.List.Infix
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Logic.Relation
import Mathlib.Order.Hom.Basic
import Mathlib.Tactic

/-!
# String Substitution Systems and Causal Event Posets

Formalizes Wolfram's string substitution systems, updating events, direct causal
dependencies (`producer → consumer`), event posets, causal heights, linear extensions
(totalizations of the event poset), and Newman's length-descent string confluence lemma
(Wolfram 2020, *A Class of Models with the Potential to Represent Fundamental Physics*,
§5.1 pp. 202–204, §5.2 pp. 206–208, §5.5 pp. 220–225, §5.7–5.10 pp. 229–241).

This standalone module provides the common definitions shared by:
- `Unification.Rewriting.MinimumAmbiguity` (minimum word length 5 for string-confluent causal ambiguity),
- `Unification.Rewriting.ContinuumAmbiguity` (`2^ℵ₀` causal trees and `Θ(r²)` vs `≥ 2^(r/2)` rooted ball volumes),
- `Unification.Rewriting.SemiThueCensus` (census of 210 one-rule binary semi-Thue systems).
-/

namespace Unification.Rewriting

/-- A string substitution rule `lhs → rhs` over alphabet `α` (Wolfram 2020 §5.1, p. 202). -/
structure Rule (α : Type*) where
  lhs : List α
  rhs : List α
  deriving DecidableEq, Repr

/-- A single unlabelled string-substitution step `w → w'` using a rule in `sys`. -/
inductive Step {α : Type*} (sys : List (Rule α)) : List α → List α → Prop
  | mk {r : Rule α} (hr : r ∈ sys) (pre suf : List α) :
      Step sys (pre ++ r.lhs ++ suf) (pre ++ r.rhs ++ suf)

/-- Reflexive-transitive closure of `Step sys`. -/
abbrev Steps {α : Type*} (sys : List (Rule α)) : List α → List α → Prop :=
  Relation.ReflTransGen (Step sys)

/-- A word is in normal form if no rule in `sys` applies to it. -/
def IsNormalForm {α : Type*} (sys : List (Rule α)) (w : List α) : Prop :=
  ∀ w', ¬ Step sys w w'

/-- Local confluence (every one-step divergence is joinable). -/
def LocallyConfluent {α : Type*} (sys : List (Rule α)) : Prop :=
  ∀ w w₁ w₂, Step sys w w₁ → Step sys w w₂ → ∃ w₃, Steps sys w₁ w₃ ∧ Steps sys w₂ w₃

/-- Global string confluence (Church–Rosser / path independence on reachable strings;
distinct from Wolfram's §5.9 causal-graph invariance, which requires isomorphic causal graphs). -/
def Confluent {α : Type*} (sys : List (Rule α)) : Prop :=
  ∀ w w₁ w₂, Steps sys w w₁ → Steps sys w w₂ → ∃ w₃, Steps sys w₁ w₃ ∧ Steps sys w₂ w₃

/-- Every rule in `sys` strictly decreases word length. -/
def LengthDecreasing {α : Type*} (sys : List (Rule α)) : Prop :=
  ∀ r ∈ sys, r.rhs.length < r.lhs.length

lemma Step.length_lt {α : Type*} {sys : List (Rule α)} (hdec : LengthDecreasing sys)
    {w w' : List α} (h : Step sys w w') : w'.length < w.length := by
  cases h with
  | mk hr pre suf =>
    have hlt := hdec _ hr
    simp only [List.length_append]
    omega

lemma Steps.append_left {α : Type*} {sys : List (Rule α)} (pre : List α)
    {w₁ w₂ : List α} (h : Steps sys w₁ w₂) : Steps sys (pre ++ w₁) (pre ++ w₂) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    cases hstep with
    | mk hr p s =>
      refine Relation.ReflTransGen.tail ih ?_
      simpa [List.append_assoc] using Step.mk hr (pre ++ p) s

lemma Steps.append_right {α : Type*} {sys : List (Rule α)} (suf : List α)
    {w₁ w₂ : List α} (h : Steps sys w₁ w₂) : Steps sys (w₁ ++ suf) (w₂ ++ suf) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    cases hstep with
    | mk hr p s =>
      refine Relation.ReflTransGen.tail ih ?_
      simpa [List.append_assoc] using Step.mk hr p (s ++ suf)

lemma Steps.context {α : Type*} {sys : List (Rule α)} (pre suf : List α)
    {w₁ w₂ : List α} (h : Steps sys w₁ w₂) :
    Steps sys (pre ++ w₁ ++ suf) (pre ++ w₂ ++ suf) :=
  (h.append_left pre).append_right suf

/-- Newman's lemma for length-decreasing string substitution systems:
local confluence implies global confluence by well-founded induction on word length. -/
theorem confluent_of_locallyConfluent_of_lengthDecreasing {α : Type*} {sys : List (Rule α)}
    (hdec : LengthDecreasing sys) (hloc : LocallyConfluent sys) : Confluent sys := by
  intro w
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    intro w₁ w₂ h₁ h₂
    rcases Relation.ReflTransGen.cases_head h₁ with rfl | ⟨u₁, hu₁, hu₁w₁⟩
    · exact ⟨w₂, h₂, Relation.ReflTransGen.refl⟩
    · rcases Relation.ReflTransGen.cases_head h₂ with rfl | ⟨u₂, hu₂, hu₂w₂⟩
      · exact ⟨w₁, Relation.ReflTransGen.refl, Relation.ReflTransGen.head hu₁ hu₁w₁⟩
      · obtain ⟨v, huv₁, huv₂⟩ := hloc w u₁ u₂ hu₁ hu₂
        have hlt₁ : u₁.length < n := hn ▸ hu₁.length_lt hdec
        have hlt₂ : u₂.length < n := hn ▸ hu₂.length_lt hdec
        obtain ⟨z₁, hw₁z₁, hvz₁⟩ := ih u₁.length hlt₁ u₁ rfl w₁ v hu₁w₁ huv₁
        obtain ⟨z₂, hvz₂, hw₂z₂⟩ := ih u₂.length hlt₂ u₂ rfl z₁ w₂
          (Relation.ReflTransGen.trans huv₂ hvz₁) hu₂w₂
        exact ⟨z₂, Relation.ReflTransGen.trans hw₁z₁ hvz₂, hw₂z₂⟩

/-! ### Token-tracked execution and Wolfram causal dependency graphs -/

/-- A token in a string carrying its symbol and the event index that produced it
(`none` for tokens present in the initial word; Wolfram 2020 §5.7, pp. 229–231). -/
structure Token (α : Type*) where
  val : α
  producer : Option Nat
  deriving DecidableEq, Repr

/-- Initial token list for a starting word `w`. -/
def initTokens {α : Type*} (w : List α) : List (Token α) :=
  w.map fun a => ⟨a, none⟩

/-- Extract the underlying word from a token list. -/
def tokensWord {α : Type*} (ts : List (Token α)) : List α :=
  ts.map Token.val

@[simp]
lemma tokensWord_initTokens {α : Type*} (w : List α) : tokensWord (initTokens w) = w := by
  induction w with
  | nil => rfl
  | cons a t ih => simp [tokensWord, initTokens] at ih ⊢; exact ih

@[simp]
lemma length_initTokens {α : Type*} (w : List α) : (initTokens w).length = w.length := by
  simp [initTokens]

@[simp]
lemma length_tokensWord {α : Type*} (ts : List (Token α)) : (tokensWord ts).length = ts.length := by
  simp [tokensWord]

/-- Check whether `r.lhs` matches `ts` starting at position `pos`. -/
def matchesAt {α : Type*} [DecidableEq α] (r : Rule α) (pos : Nat) (ts : List (Token α)) : Bool :=
  decide (pos + r.lhs.length ≤ ts.length ∧
    tokensWord ((ts.drop pos).take r.lhs.length) = r.lhs)

/-- Apply rule `r` at position `pos` as event `e`, returning `(newTokens, directParents)`. -/
def applyAt {α : Type*} (r : Rule α) (pos e : Nat) (ts : List (Token α)) :
    List (Token α) × List Nat :=
  let consumed := (ts.drop pos).take r.lhs.length
  let parents := (consumed.filterMap Token.producer).dedup
  let produced := r.rhs.map fun a => ⟨a, some e⟩
  (ts.take pos ++ produced ++ ts.drop (pos + r.lhs.length), parents)

/-- A step specification: rule index in `sys` and starting token position. -/
structure StepSpec where
  ruleIdx : Nat
  pos : Nat
  deriving DecidableEq, Repr

/-- Execute a list of step specifications from a token state, accumulating:
`(finalState, valid, wordLog, ruleLog, parentLists)`. -/
def runStepsAux {α : Type*} [DecidableEq α] (sys : List (Rule α)) :
    Nat → List (Token α) → List StepSpec →
    List (Token α) × Bool × List (List α) × List Nat × List (List Nat)
  | _, ts, [] => (ts, true, [tokensWord ts], [], [])
  | e, ts, sp :: rest =>
    match sys[sp.ruleIdx]? with
    | none => (ts, false, [tokensWord ts], [], [])
    | some r =>
      if matchesAt r sp.pos ts then
        let (ts', ps) := applyAt r sp.pos e ts
        let (finalTs, ok, wlog, rlog, plog) := runStepsAux sys (e + 1) ts' rest
        (finalTs, ok, tokensWord ts :: wlog, sp.ruleIdx :: rlog, ps :: plog)
      else
        (ts, false, [tokensWord ts], [], [])

/-- Execute a list of step specifications from initial word `w₀`. -/
def runTrace {α : Type*} [DecidableEq α] (sys : List (Rule α)) (w₀ : List α)
    (steps : List StepSpec) :=
  runStepsAux sys 0 (initTokens w₀) steps

/-- Final token state of a trace. -/
def traceFinalTokens {α : Type*} [DecidableEq α] (sys : List (Rule α)) (w₀ : List α)
    (steps : List StepSpec) : List (Token α) :=
  (runTrace sys w₀ steps).1

/-- Whether every step in `steps` matches a valid rule and position. -/
def traceValid {α : Type*} [DecidableEq α] (sys : List (Rule α)) (w₀ : List α)
    (steps : List StepSpec) : Bool :=
  (runTrace sys w₀ steps).2.1

/-- Full chronological word sequence `[w₀, w₁, ..., wₖ]`. -/
def traceWords {α : Type*} [DecidableEq α] (sys : List (Rule α)) (w₀ : List α)
    (steps : List StepSpec) : List (List α) :=
  (runTrace sys w₀ steps).2.2.1

/-- Sequence of rule indices `[r₀, ..., rₖ₋₁]`. -/
def traceRuleSeq {α : Type*} [DecidableEq α] (sys : List (Rule α)) (w₀ : List α)
    (steps : List StepSpec) : List Nat :=
  (runTrace sys w₀ steps).2.2.2.1

/-- Direct causal parents of each event `e = 0, ..., k - 1`. -/
def traceParents {α : Type*} [DecidableEq α] (sys : List (Rule α)) (w₀ : List α)
    (steps : List StepSpec) : List (List Nat) :=
  (runTrace sys w₀ steps).2.2.2.2

/-- Decidable check that `w` is a normal form for `sys`. -/
def isNormalFormBool {α : Type*} [DecidableEq α] (sys : List (Rule α)) (w : List α) : Bool :=
  sys.all fun r => !(r.lhs <:+: w)

lemma isNormalForm_iff_not_infix {α : Type*} [DecidableEq α] (sys : List (Rule α)) (w : List α) :
    IsNormalForm sys w ↔ ∀ r ∈ sys, ¬ (r.lhs <:+: w) := by
  constructor
  · intro hnf r hr ⟨pre, suf, hEq⟩
    exact hnf (pre ++ r.rhs ++ suf) (hEq ▸ Step.mk hr pre suf)
  · intro h w' hstep
    cases hstep with
    | mk hr pre suf =>
      exact h _ hr ⟨pre, suf, rfl⟩

lemma isNormalFormBool_eq_true_iff {α : Type*} [DecidableEq α] (sys : List (Rule α)) (w : List α) :
    isNormalFormBool sys w = true ↔ IsNormalForm sys w := by
  rw [isNormalForm_iff_not_infix, isNormalFormBool, List.all_eq_true]
  simp

/-- A valid finite trace whose final word is in normal form. -/
def traceComplete {α : Type*} [DecidableEq α] (sys : List (Rule α)) (w₀ : List α)
    (steps : List StepSpec) : Bool :=
  traceValid sys w₀ steps && isNormalFormBool sys (tokensWord (traceFinalTokens sys w₀ steps))

/-! ### Producer bound invariant and Event Posets -/

lemma runStepsAux_parents_length {α : Type*} [DecidableEq α] (sys : List (Rule α)) :
    ∀ (e : Nat) (ts : List (Token α)) (steps : List StepSpec),
      (runStepsAux sys e ts steps).2.1 = true →
      (runStepsAux sys e ts steps).2.2.2.2.length = steps.length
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
        have ih := runStepsAux_parents_length sys (e + 1) (applyAt r sp.pos e ts).1 rest hok
        simp [ih]

lemma runStepsAux_producer_lt {α : Type*} [DecidableEq α] (sys : List (Rule α)) :
    ∀ (e : Nat) (ts : List (Token α)) (steps : List StepSpec),
      (∀ t ∈ ts, ∀ p, t.producer = some p → p < e) →
      (runStepsAux sys e ts steps).2.1 = true →
      ∀ (i : Nat) (p : Nat),
        p ∈ ((runStepsAux sys e ts steps).2.2.2.2.getD i []) → p < e + i
  | _, _, [], _, _, i, p, hp => by simp [runStepsAux] at hp
  | e, ts, sp :: rest, hts, hok, i, p, hp => by
    simp only [runStepsAux] at hok hp
    cases hget : sys[sp.ruleIdx]? with
    | none => simp [hget] at hok
    | some r =>
      simp only [hget] at hok hp
      cases hm : matchesAt r sp.pos ts with
      | false => simp [hm] at hok
      | true =>
        simp only [hm, ↓reduceIte] at hok hp
        cases i with
        | zero =>
          simp only [List.getD_cons_zero, applyAt, List.mem_dedup, List.mem_filterMap] at hp
          obtain ⟨t, ht, htp⟩ := hp
          have ht_in : t ∈ ts :=
            List.mem_of_mem_drop (List.mem_of_mem_take ht)
          simpa using hts t ht_in p htp
        | succ i' =>
          simp only [List.getD_cons_succ] at hp
          have hts' : ∀ t ∈ (applyAt r sp.pos e ts).1, ∀ q, t.producer = some q → q < e + 1 := by
            intro t ht q hq
            simp only [applyAt, List.mem_append, List.mem_map] at ht
            rcases ht with (ht | ⟨a, _, rfl⟩) | ht
            · exact Nat.lt_succ_of_lt (hts t (List.mem_of_mem_take ht) q hq)
            · simp at hq; omega
            · exact Nat.lt_succ_of_lt (hts t (List.mem_of_mem_drop ht) q hq)
          have hih := runStepsAux_producer_lt sys (e + 1) (applyAt r sp.pos e ts).1 rest hts' hok i' p hp
          omega

/-- A causal DAG on `n` events numbered in topological order (`p → e` implies `p < e`). -/
structure CausalDAG (n : Nat) where
  parents : Fin n → List (Fin n)
  acyclic : ∀ (e : Fin n) (p : Fin n), p ∈ parents e → p.val < e.val

namespace CausalDAG

/-- Direct causal edge `p → e` (`p` is a direct parent of `e`). -/
def DirectEdge {n : Nat} (G : CausalDAG n) (p e : Fin n) : Prop :=
  p ∈ G.parents e

/-- Reflexive-transitive closure of direct causal edges (the event poset order). -/
def le {n : Nat} (G : CausalDAG n) : Fin n → Fin n → Prop :=
  Relation.ReflTransGen G.DirectEdge

lemma le_val_le {n : Nat} (G : CausalDAG n) {a b : Fin n} (h : G.le a b) : a.val ≤ b.val := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih => exact le_trans ih (Nat.le_of_lt (G.acyclic _ _ hstep))

lemma le_antisymm {n : Nat} (G : CausalDAG n) {a b : Fin n}
    (hab : G.le a b) (hba : G.le b a) : a = b :=
  Fin.ext (_root_.le_antisymm (G.le_val_le hab) (G.le_val_le hba))

/-- Wrapper type carrying `G`'s causal partial order as its `PartialOrder` instance. -/
structure EventPoset {n : Nat} (G : CausalDAG n) where
  idx : Fin n
  deriving DecidableEq

instance {n : Nat} (G : CausalDAG n) : PartialOrder (EventPoset G) where
  le x y := G.le x.idx y.idx
  le_refl _ := Relation.ReflTransGen.refl
  le_trans _ _ _ := Relation.ReflTransGen.trans
  le_antisymm x y hxy hyx := by
    cases x; cases y; congr 1; exact G.le_antisymm hxy hyx

/-- Computable reachability check in a topologically ordered `CausalDAG n`:
`reachBool G a b = true ↔ G.le a b`. -/
def reachAux {n : Nat} (G : CausalDAG n) (a : Fin n) : Nat → Fin n → Bool
  | 0, b => decide (a = b)
  | fuel + 1, b =>
    decide (a = b) || (G.parents b).any (fun p => reachAux G a fuel p)

lemma reachAux_iff {n : Nat} (G : CausalDAG n) (a : Fin n) :
    ∀ (fuel : Nat) (b : Fin n), b.val ≤ fuel →
      (G.reachAux a fuel b = true ↔ G.le a b)
  | 0, b, hb => by
    simp only [reachAux, decide_eq_true_eq]
    constructor
    · rintro rfl; exact Relation.ReflTransGen.refl
    · intro h
      have hle := G.le_val_le h
      have : a.val = 0 := by omega
      have : b.val = 0 := by omega
      exact Fin.ext (by omega)
  | fuel + 1, b, hb => by
    simp only [reachAux, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true]
    constructor
    · rintro (rfl | ⟨p, hp, hrec⟩)
      · exact Relation.ReflTransGen.refl
      · have hp_lt : p.val < b.val := G.acyclic b p hp
        have hle_p : G.le a p := (reachAux_iff G a fuel p (by omega)).mp hrec
        exact Relation.ReflTransGen.tail hle_p hp
    · intro h
      rcases Relation.ReflTransGen.cases_tail h with rfl | ⟨p, hap, hpb⟩
      · left; rfl
      · right
        have hp_lt : p.val < b.val := G.acyclic b p hpb
        exact ⟨p, hpb, (reachAux_iff G a fuel p (by omega)).mpr hap⟩

instance {n : Nat} (G : CausalDAG n) : DecidableRel G.le := fun a b =>
  decidable_of_iff (G.reachAux a n b = true) (G.reachAux_iff a n b (Nat.le_of_lt b.isLt))

instance {n : Nat} (G : CausalDAG n) : DecidableRel (α := EventPoset G) (· ≤ ·) := fun x y =>
  inferInstanceAs (Decidable (G.le x.idx y.idx))

/-- Causal height of an event: `1 + max parent height`, with roots at height `1`
(Codex #8 / Wolfram generational depth). -/
def heightAux {n : Nat} (G : CausalDAG n) : Nat → Fin n → Nat
  | 0, _ => 1
  | fuel + 1, e =>
    1 + ((G.parents e).map (heightAux G fuel)).foldr max 0

def height {n : Nat} (G : CausalDAG n) (e : Fin n) : Nat :=
  G.heightAux n e

lemma heightAux_eq {n : Nat} (G : CausalDAG n) :
    ∀ (f₁ f₂ : Nat) (e : Fin n), e.val ≤ f₁ → e.val ≤ f₂ →
      G.heightAux f₁ e = G.heightAux f₂ e
  | 0, f₂, e, h₁, _ => by
    cases f₂ with
    | zero => rfl
    | succ f₂' =>
      simp only [heightAux]
      have hnil : G.parents e = [] := by
        cases hp : G.parents e with
        | nil => rfl
        | cons p ps =>
          have hlt := G.acyclic e p (by simp [hp])
          omega
      simp [hnil]
  | f₁ + 1, 0, e, _, h₂ => by
    simp only [heightAux]
    have hnil : G.parents e = [] := by
      cases hp : G.parents e with
      | nil => rfl
      | cons p ps =>
        have hlt := G.acyclic e p (by simp [hp])
        omega
    simp [hnil]
  | f₁ + 1, f₂ + 1, e, h₁, h₂ => by
    simp only [heightAux]
    congr 1
    have hmap : (G.parents e).map (G.heightAux f₁) = (G.parents e).map (G.heightAux f₂) := by
      apply List.map_congr_left
      intro p hp
      have hlt := G.acyclic e p hp
      exact heightAux_eq G f₁ f₂ p (by omega) (by omega)
    rw [hmap]

/-- Height recurrence: `height e = 1 + max_{p ∈ parents e} height p`. -/
theorem height_eq {n : Nat} (G : CausalDAG n) (e : Fin n) :
    G.height e = 1 + ((G.parents e).map G.height).foldr max 0 := by
  unfold height
  have hstep : G.heightAux n e = G.heightAux (n + 1) e :=
    G.heightAux_eq n (n + 1) e (Nat.le_of_lt e.isLt) (by omega)
  rw [hstep]
  simp only [heightAux]

/-- Count of events at height `h`. -/
def heightCount {n : Nat} (G : CausalDAG n) (h : Nat) : Nat :=
  (List.finRange n).countP fun e => decide (G.height e = h)

/-- A linear extension of `G`'s event poset is a permutation `π : Fin n ≃ Fin n`
that is order-preserving (`G.le a b → π a ≤ π b`). -/
structure LinearExtension {n : Nat} (G : CausalDAG n) where
  perm : Fin n ≃ Fin n
  monotone : ∀ a b, G.le a b → perm a ≤ perm b

/-- The canonical topological execution order `id : Fin n ≃ Fin n` is always a linear extension. -/
def idLinearExtension {n : Nat} (G : CausalDAG n) : LinearExtension G where
  perm := Equiv.refl (Fin n)
  monotone _ _ h := G.le_val_le h

/-- If `n ≥ 2` and event `1` has no parent `0` (i.e. `0 ∉ G.parents 1`), then swapping
events `0` and `1` gives a second, distinct linear extension of `G`. -/
def swap01LinearExtension {n : Nat} (G : CausalDAG n) (hn : 2 ≤ n)
    (h01 : (⟨0, by omega⟩ : Fin n) ∉ G.parents ⟨1, by omega⟩) :
    LinearExtension G where
  perm := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
  monotone a b h := by
    let z : Fin n := ⟨0, by omega⟩
    let o : Fin n := ⟨1, by omega⟩
    have hz : z.val = 0 := rfl
    have ho : o.val = 1 := rfl
    have hnot : ¬ G.le z o := by
      intro hle
      rcases Relation.ReflTransGen.cases_tail hle with hEq | ⟨p, _, hpo⟩
      · have := congrArg Fin.val hEq
        omega
      · have hp_lt : p.val < o.val := G.acyclic o p hpo
        have hp_zero : p = z := Fin.ext (by omega)
        subst hp_zero
        exact h01 hpo
    have hval : a.val ≤ b.val := G.le_val_le h
    by_cases ha0 : a = z
    · subst ha0
      by_cases hb0 : b = z
      · subst hb0; exact le_rfl
      · by_cases hb1 : b = o
        · subst hb1; exact absurd h hnot
        · have hb2 : 2 ≤ b.val := by
            have h0 : b.val ≠ 0 := fun hv => hb0 (Fin.ext (by omega))
            have h1 : b.val ≠ 1 := fun hv => hb1 (Fin.ext (by omega))
            omega
          change (Equiv.swap z o z).val ≤ (Equiv.swap z o b).val
          rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hb0 hb1]
          omega
    · by_cases ha1 : a = o
      · subst ha1
        by_cases hb1 : b = o
        · subst hb1; exact le_rfl
        · have hb0 : b ≠ z := fun hb => by subst hb; omega
          have hb2 : 2 ≤ b.val := by
            have h1 : b.val ≠ 1 := fun hv => hb1 (Fin.ext (by omega))
            omega
          change (Equiv.swap z o o).val ≤ (Equiv.swap z o b).val
          rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hb0 hb1]
          omega
      · have ha2 : 2 ≤ a.val := by
          have h0 : a.val ≠ 0 := fun hv => ha0 (Fin.ext (by omega))
          have h1 : a.val ≠ 1 := fun hv => ha1 (Fin.ext (by omega))
          omega
        have hb0 : b ≠ z := fun hb => by subst hb; omega
        have hb1 : b ≠ o := fun hb => by subst hb; omega
        change (Equiv.swap z o a).val ≤ (Equiv.swap z o b).val
        rw [Equiv.swap_apply_of_ne_of_ne ha0 ha1, Equiv.swap_apply_of_ne_of_ne hb0 hb1]
        exact hval

theorem two_linearExtensions_of_no_edge_01 {n : Nat} (G : CausalDAG n) (hn : 2 ≤ n)
    (h01 : (⟨0, by omega⟩ : Fin n) ∉ G.parents ⟨1, by omega⟩) :
    ∃ π₁ π₂ : LinearExtension G, π₁.perm ≠ π₂.perm := by
  refine ⟨G.idLinearExtension, G.swap01LinearExtension hn h01, ?_⟩
  intro hEq
  have h0 := congrArg (fun e => (e ⟨0, by omega⟩).val) hEq
  simp [idLinearExtension, swap01LinearExtension, Equiv.swap_apply_left] at h0

end CausalDAG

/-- Build the `CausalDAG` of a valid trace. -/
def traceCausalDAG {α : Type*} [DecidableEq α] (sys : List (Rule α)) (w₀ : List α)
    (steps : List StepSpec) (hvalid : traceValid sys w₀ steps = true) :
    CausalDAG steps.length where
  parents e :=
    ((traceParents sys w₀ steps).getD e.val []).pmap
      (fun p hp => ⟨p, hp⟩)
      (by
        intro p hp
        have hlt := runStepsAux_producer_lt sys 0 (initTokens w₀) steps
          (by intro t ht q hq; simp [initTokens] at ht; rcases ht with ⟨_, _, rfl⟩; simp at hq)
          hvalid e.val p hp
        omega)
  acyclic e p hp := by
    rw [List.mem_pmap] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    have hlt := runStepsAux_producer_lt sys 0 (initTokens w₀) steps
      (by intro t ht q' hq'; simp [initTokens] at ht; rcases ht with ⟨_, _, rfl⟩; simp at hq')
      hvalid e.val q hq
    simpa using hlt

end Unification.Rewriting
