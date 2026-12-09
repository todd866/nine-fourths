/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Kinetic-Cycle Closure and Wegscheider–Haldane Condition for Stator Cycles

**Tier A** — standard nonequilibrium chemical physics (Kolmogorov–Wegscheider–Haldane cycle
closure and Schnakenberg entropy production for finite reversible Markov jump networks),
upstreamable, no programme ontology.

This module formalises a stator mechanochemical cycle as a finite reversible kinetic state
diagram `MotorStateDiagram State` and proves:

1. **Wegscheider / Haldane cycle condition (`wegscheider_of_detailedBalanced`):**
   If a motor state diagram admits a detailed-balanced stationary distribution `π`, then for
   every closed walk `w` on its support graph, the forward and backward rate products are equal
   (`forwardProd w = backwardProd w`), hence the dimensionless cycle affinity vanishes
   (`cycleAffinity w = 0`).
2. **Kolmogorov cycle closure (`exists_detailedBalanced_of_cycleClosed`):**
   Conversely, on any connected finite reversible state diagram whose closed walks all satisfy
   `forwardProd w = backwardProd w`, there exists a strictly positive detailed-balanced
   distribution `π`.
3. **Schnakenberg entropy production & no perpetual motor (`entropyProduction_nonneg`,
   `entropyProduction_eq_zero_iff`, `zero_net_flux_of_cycleClosed`):**
   For any positive steady-state distribution `π`, the Schnakenberg entropy production rate
   `σ(π) = (1/2) ∑_{i,j} (π_i k_{ij} - π_j k_{ji}) log ((π_i k_{ij}) / (π_j k_{ji}))`
   is nonnegative and vanishes if and only if `π` is detailed balanced (`edgeFlux π i j = 0`
   for every edge). When the diagram is cycle-closed (zero driving force on every cycle), every
   positive steady state has `σ(π) = 0`, hence **zero net edge flux** and **zero net rotation**
   (no perpetual motor).
4. **Unicyclic `m`-state stator ring (`UnicyclicStator`):**
   Explicit specialisation to an `m`-state stator ring (`m ≥ 3`) with forward rates `k⁺_i > 0`
   and reverse rates `k⁻_i > 0`, computing the exact cycle affinity
   `A = ∑_i log (k⁺_i / k⁻_i)` and proving that `A = 0` iff every positive steady state has
   zero net rotational current (and `A > 0` forces strictly positive net rotation in the
   forward direction).
-/

namespace Unification.CellBio.Motors.KineticCycle

open Finset
open scoped BigOperators

noncomputable section

/-- A finite reversible kinetic state diagram for a mechanochemical motor cycle with
transition rates `rate i j` from state `i` to state `j`. -/
structure MotorStateDiagram (State : Type*) [Fintype State] [DecidableEq State] where
  /-- Transition rate `k_{i → j}` from state `i` to state `j`. -/
  rate : State → State → ℝ
  /-- All transition rates are nonnegative. -/
  rate_nonneg : ∀ i j, 0 ≤ rate i j
  /-- No self-transitions (`k_{ii} = 0`). -/
  rate_diag : ∀ i, rate i i = 0
  /-- Microreversibility: every positive forward transition has a positive reverse transition. -/
  reversible : ∀ i j, 0 < rate i j ↔ 0 < rate j i

namespace MotorStateDiagram

variable {State : Type*} [Fintype State] [DecidableEq State]

/-- Undirected support graph: `i ~ j` iff `0 < rate i j`. -/
def supportGraph (d : MotorStateDiagram State) : SimpleGraph State where
  Adj i j := 0 < d.rate i j
  symm := ⟨fun i j h => (d.reversible i j).mp h⟩
  loopless := ⟨fun i h => by rw [d.rate_diag] at h; exact lt_irrefl 0 h⟩

/-- Product of forward transition rates along a walk in `d.supportGraph`. -/
def forwardProd (d : MotorStateDiagram State) :
    ∀ {u v : State}, d.supportGraph.Walk u v → ℝ
  | _, _, .nil => 1
  | u, _, @SimpleGraph.Walk.cons _ _ _ w _ _ p => d.rate u w * d.forwardProd p

/-- Product of reverse transition rates along a walk in `d.supportGraph`. -/
def backwardProd (d : MotorStateDiagram State) :
    ∀ {u v : State}, d.supportGraph.Walk u v → ℝ
  | _, _, .nil => 1
  | u, _, @SimpleGraph.Walk.cons _ _ _ w _ _ p => d.rate w u * d.backwardProd p

/-- Dimensionless cycle affinity `A(w) = log(forwardProd w / backwardProd w)` in units of `k_B T`
(Schnakenberg 1976). -/
def cycleAffinity (d : MotorStateDiagram State) {u : State}
    (w : d.supportGraph.Walk u u) : ℝ :=
  Real.log (d.forwardProd w / d.backwardProd w)

lemma forwardProd_pos (d : MotorStateDiagram State) :
    ∀ {u v : State} (p : d.supportGraph.Walk u v), 0 < d.forwardProd p
  | _, _, .nil => one_pos
  | _, _, .cons h p => mul_pos h (d.forwardProd_pos p)

lemma backwardProd_pos (d : MotorStateDiagram State) :
    ∀ {u v : State} (p : d.supportGraph.Walk u v), 0 < d.backwardProd p
  | _, _, .nil => one_pos
  | _, _, .cons h p => mul_pos ((d.reversible _ _).mp h) (d.backwardProd_pos p)

lemma forwardProd_append (d : MotorStateDiagram State) :
    ∀ {u v w : State} (p : d.supportGraph.Walk u v) (q : d.supportGraph.Walk v w),
      d.forwardProd (p.append q) = d.forwardProd p * d.forwardProd q
  | _, _, _, .nil, q => by simp [forwardProd]
  | _, _, _, .cons _ p, q => by
      simp only [SimpleGraph.Walk.cons_append, forwardProd, d.forwardProd_append p q, mul_assoc]

lemma backwardProd_append (d : MotorStateDiagram State) :
    ∀ {u v w : State} (p : d.supportGraph.Walk u v) (q : d.supportGraph.Walk v w),
      d.backwardProd (p.append q) = d.backwardProd p * d.backwardProd q
  | _, _, _, .nil, q => by simp [backwardProd]
  | _, _, _, .cons _ p, q => by
      simp only [SimpleGraph.Walk.cons_append, backwardProd, d.backwardProd_append p q, mul_assoc]

lemma forwardProd_reverse (d : MotorStateDiagram State) :
    ∀ {u v : State} (p : d.supportGraph.Walk u v),
      d.forwardProd p.reverse = d.backwardProd p
  | _, _, .nil => rfl
  | u, _, .cons h p => by
      rw [SimpleGraph.Walk.reverse_cons, d.forwardProd_append, d.forwardProd_reverse p]
      simp [forwardProd, backwardProd, mul_comm]

lemma backwardProd_reverse (d : MotorStateDiagram State) :
    ∀ {u v : State} (p : d.supportGraph.Walk u v),
      d.backwardProd p.reverse = d.forwardProd p
  | _, _, .nil => rfl
  | u, _, .cons h p => by
      rw [SimpleGraph.Walk.reverse_cons, d.backwardProd_append, d.backwardProd_reverse p]
      simp [forwardProd, backwardProd, mul_comm]

/-- Net probability current from state `i` to state `j`: `J_{ij} = π_i k_{ij} - π_j k_{ji}`. -/
def edgeFlux (d : MotorStateDiagram State) (π : State → ℝ) (i j : State) : ℝ :=
  π i * d.rate i j - π j * d.rate j i

theorem edgeFlux_antisymm (d : MotorStateDiagram State) (π : State → ℝ) (i j : State) :
    d.edgeFlux π j i = -d.edgeFlux π i j := by
  unfold edgeFlux
  ring

/-- A strictly positive probability distribution `π` satisfies detailed balance on `d`. -/
def IsDetailedBalanced (d : MotorStateDiagram State) (π : State → ℝ) : Prop :=
  (∀ i, 0 < π i) ∧ (∑ i : State, π i = 1) ∧ ∀ i j, d.edgeFlux π i j = 0

/-- A strictly positive probability distribution `π` is a steady state of the master equation:
for every state `i`, the net outgoing probability current sums to `0`. -/
def IsSteadyState (d : MotorStateDiagram State) (π : State → ℝ) : Prop :=
  (∀ i, 0 < π i) ∧ (∑ i : State, π i = 1) ∧ ∀ i, ∑ j : State, d.edgeFlux π i j = 0

/-- Cycle closure (Wegscheider / Haldane condition): every closed walk has equal forward and
backward rate products (equivalently zero cycle affinity). -/
def IsCycleClosed (d : MotorStateDiagram State) : Prop :=
  ∀ (u : State) (w : d.supportGraph.Walk u u), d.forwardProd w = d.backwardProd w

theorem cycleAffinity_eq_zero_iff (d : MotorStateDiagram State) {u : State}
    (w : d.supportGraph.Walk u u) :
    d.cycleAffinity w = 0 ↔ d.forwardProd w = d.backwardProd w := by
  unfold cycleAffinity
  have hf := d.forwardProd_pos w
  have hb := d.backwardProd_pos w
  rw [Real.log_eq_zero]
  constructor
  · intro h
    rcases h with h0 | h1 | hm1
    · exact absurd h0 (div_pos hf hb).ne'
    · exact (div_eq_one_iff_eq hb.ne').mp h1
    · linarith [div_pos hf hb]
  · intro h
    right; left
    exact (div_eq_one_iff_eq hb.ne').mpr h

/-! ### Section 1: Wegscheider / Haldane Necessity and Kolmogorov Sufficiency -/

private lemma detailedBalance_walk_ratio (d : MotorStateDiagram State) {π : State → ℝ}
    (hdb : ∀ i j, d.edgeFlux π i j = 0) :
    ∀ {u v : State} (p : d.supportGraph.Walk u v),
      π u * d.forwardProd p = π v * d.backwardProd p
  | _, _, .nil => by simp [forwardProd, backwardProd]
  | u, v, @SimpleGraph.Walk.cons _ _ _ w _ _ p => by
      have hstep : π u * d.rate u w = π w * d.rate w u := sub_eq_zero.mp (hdb u w)
      have htail := d.detailedBalance_walk_ratio hdb p
      simp only [forwardProd, backwardProd]
      calc
        π u * (d.rate u w * d.forwardProd p)
            = (π u * d.rate u w) * d.forwardProd p := by ring
        _ = (π w * d.rate w u) * d.forwardProd p := by rw [hstep]
        _ = d.rate w u * (π w * d.forwardProd p) := by ring
        _ = d.rate w u * (π v * d.backwardProd p) := by rw [htail]
        _ = π v * (d.rate w u * d.backwardProd p) := by ring

/-- **Wegscheider / Haldane necessary condition (`PROVED`):**
if `d` admits a detailed-balanced distribution, then every closed walk has equal forward and
backward rate products and zero cycle affinity. -/
theorem wegscheider_of_detailedBalanced (d : MotorStateDiagram State) {π : State → ℝ}
    (hπ : d.IsDetailedBalanced π) :
    d.IsCycleClosed ∧ ∀ (u : State) (w : d.supportGraph.Walk u u), d.cycleAffinity w = 0 := by
  have hclosed : d.IsCycleClosed := by
    intro u w
    have h := d.detailedBalance_walk_ratio hπ.2.2 w
    exact mul_left_cancel₀ (hπ.1 u).ne' h
  exact ⟨hclosed, fun u w => (d.cycleAffinity_eq_zero_iff w).mpr (hclosed u w)⟩

/-- **Kolmogorov cycle-closure sufficiency (`PROVED`):**
on a connected finite reversible state diagram, if every closed walk has equal forward and
backward rate products (`IsCycleClosed`), then there exists a strictly positive
detailed-balanced stationary distribution `π`. -/
theorem exists_detailedBalanced_of_cycleClosed (d : MotorStateDiagram State)
    (hconn : d.supportGraph.Connected) (hclosed : d.IsCycleClosed) :
    ∃ π : State → ℝ, d.IsDetailedBalanced π := by
  classical
  haveI : Nonempty State := hconn.nonempty
  obtain ⟨u₀⟩ := hconn.nonempty
  have hreach : ∀ v : State, Nonempty (d.supportGraph.Walk u₀ v) := fun v => hconn u₀ v
  let path : ∀ v : State, d.supportGraph.Walk u₀ v := fun v => Classical.choice (hreach v)
  let W : State → ℝ := fun v => d.forwardProd (path v) / d.backwardProd (path v)
  have hW_pos : ∀ v, 0 < W v := fun v =>
    div_pos (d.forwardProd_pos (path v)) (d.backwardProd_pos (path v))
  have hW_indep : ∀ {v : State} (p : d.supportGraph.Walk u₀ v),
      d.forwardProd p / d.backwardProd p = W v := by
    intro v p
    let loop : d.supportGraph.Walk u₀ u₀ := p.append (path v).reverse
    have hl := hclosed u₀ loop
    rw [d.forwardProd_append, d.forwardProd_reverse,
      d.backwardProd_append, d.backwardProd_reverse] at hl
    have hbp := (d.backwardProd_pos p).ne'
    have hbq := (d.backwardProd_pos (path v)).ne'
    dsimp [W]
    rw [div_eq_div_iff hbp hbq]
    linarith
  have hW_db : ∀ i j, W i * d.rate i j = W j * d.rate j i := by
    intro i j
    by_cases hij : 0 < d.rate i j
    · have hji : 0 < d.rate j i := (d.reversible i j).mp hij
      let p : d.supportGraph.Walk u₀ j := (path i).append (SimpleGraph.Walk.cons hij .nil)
      have hind := hW_indep p
      rw [d.forwardProd_append, d.backwardProd_append] at hind
      simp only [forwardProd, backwardProd, mul_one] at hind
      dsimp [W] at hind ⊢
      have hbi := (d.backwardProd_pos (path i)).ne'
      field_simp [hbi, hji.ne'] at hind ⊢
      linarith
    · have hij0 : d.rate i j = 0 := le_antisymm (not_lt.mp hij) (d.rate_nonneg i j)
      have hji0 : d.rate j i = 0 := by
        have hnot : ¬ 0 < d.rate j i := fun h => hij ((d.reversible i j).mpr h)
        exact le_antisymm (not_lt.mp hnot) (d.rate_nonneg j i)
      simp [hij0, hji0]
  set Z : ℝ := ∑ v : State, W v
  have hZ_pos : 0 < Z := Finset.sum_pos (fun v _ => hW_pos v) Finset.univ_nonempty
  refine ⟨fun v => W v / Z, ?_, ?_, ?_⟩
  · intro v; exact div_pos (hW_pos v) hZ_pos
  · rw [← Finset.sum_div, div_self hZ_pos.ne']
  · intro i j
    unfold edgeFlux
    have h := hW_db i j
    field_simp [hZ_pos.ne']
    linarith

/-! ### Section 2: Schnakenberg Entropy Production & No Perpetual Motor -/

/-- Elementary logarithmic-mean inequality: `(x - y) * log (x / y) ≥ 0` for `x, y > 0`,
with equality iff `x = y`. -/
lemma sub_mul_log_div_nonneg {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 ≤ (x - y) * Real.log (x / y) := by
  rcases le_total y x with h | h
  · exact mul_nonneg (sub_nonneg.mpr h) (Real.log_nonneg ((one_le_div hy).mpr h))
  · have hlog : Real.log (x / y) ≤ 0 := Real.log_nonpos (div_pos hx hy).le ((div_le_one hy).mpr h)
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) hlog

lemma sub_mul_log_div_eq_zero_iff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (x - y) * Real.log (x / y) = 0 ↔ x = y := by
  constructor
  · intro h
    rcases mul_eq_zero.mp h with hsub | hlog
    · exact sub_eq_zero.mp hsub
    · rcases Real.log_eq_zero.mp hlog with h0 | h1 | hm1
      · exact absurd h0 (div_pos hx hy).ne'
      · exact (div_eq_one_iff_eq hy.ne').mp h1
      · linarith [div_pos hx hy]
  · rintro rfl
    simp

/-- Edgewise entropy-production term for pair `(i, j)`. Returns `0` when `rate i j = 0`. -/
def edgeEntropyTerm (d : MotorStateDiagram State) (π : State → ℝ) (i j : State) : ℝ :=
  if 0 < d.rate i j then
    d.edgeFlux π i j * Real.log ((π i * d.rate i j) / (π j * d.rate j i))
  else 0

/-- Schnakenberg total steady-state entropy production rate:
`σ(d, π) = (1/2) ∑_{i, j} J_{ij} log ((π_i k_{ij}) / (π_j k_{ji}))`. -/
def entropyProduction (d : MotorStateDiagram State) (π : State → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : State, ∑ j : State, d.edgeEntropyTerm π i j

/-- **Nonnegativity of Schnakenberg entropy production (`PROVED`):**
for any strictly positive distribution `π`, `0 ≤ σ(d, π)`. -/
theorem entropyProduction_nonneg (d : MotorStateDiagram State) {π : State → ℝ}
    (hπ : ∀ i, 0 < π i) : 0 ≤ d.entropyProduction π := by
  unfold entropyProduction
  apply mul_nonneg (by norm_num)
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  unfold edgeEntropyTerm
  split_ifs with h
  · have hji : 0 < d.rate j i := (d.reversible i j).mp h
    exact sub_mul_log_div_nonneg (mul_pos (hπ i) h) (mul_pos (hπ j) hji)
  · exact le_rfl

/-- **Zero entropy production characterizes detailed balance (`PROVED`):**
for any strictly positive distribution `π`, `σ(d, π) = 0 ↔ ∀ i j, edgeFlux d π i j = 0`. -/
theorem entropyProduction_eq_zero_iff (d : MotorStateDiagram State) {π : State → ℝ}
    (hπ : ∀ i, 0 < π i) :
    d.entropyProduction π = 0 ↔ ∀ i j, d.edgeFlux π i j = 0 := by
  have hterm_nn : ∀ i j, 0 ≤ d.edgeEntropyTerm π i j := fun i j => by
    unfold edgeEntropyTerm
    split_ifs with h
    · exact sub_mul_log_div_nonneg (mul_pos (hπ i) h) (mul_pos (hπ j) ((d.reversible i j).mp h))
    · exact le_rfl
  constructor
  · intro hzero i j
    unfold entropyProduction at hzero
    have hsum0 : ∑ a : State, ∑ b : State, d.edgeEntropyTerm π a b = 0 := by linarith
    have hi0 : ∑ b : State, d.edgeEntropyTerm π i b = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
        Finset.sum_nonneg fun b _ => hterm_nn a b).mp hsum0 i (Finset.mem_univ i)
    have hij0 : d.edgeEntropyTerm π i j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun b _ => hterm_nn i b).mp hi0 j (Finset.mem_univ j)
    unfold edgeEntropyTerm at hij0
    split_ifs at hij0 with h
    · have hji : 0 < d.rate j i := (d.reversible i j).mp h
      have heq := (sub_mul_log_div_eq_zero_iff (mul_pos (hπ i) h) (mul_pos (hπ j) hji)).mp hij0
      unfold edgeFlux
      linarith
    · have h0 : d.rate i j = 0 := le_antisymm (not_lt.mp h) (d.rate_nonneg i j)
      have h0' : d.rate j i = 0 := by
        have hnot : ¬ 0 < d.rate j i := fun hr => h ((d.reversible i j).mpr hr)
        exact le_antisymm (not_lt.mp hnot) (d.rate_nonneg j i)
      simp [edgeFlux, h0, h0']
  · intro hdb
    unfold entropyProduction
    have hsum : ∑ i : State, ∑ j : State, d.edgeEntropyTerm π i j = 0 := by
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      unfold edgeEntropyTerm
      split_ifs with h
      · simp [hdb i j]
      · rfl
    rw [hsum, mul_zero]

/-- **No Perpetual Motor Theorem (`PROVED`):**
if a connected reversible motor state diagram is cycle-closed (zero driving force / zero cycle
affinity on every closed walk), then **every** positive steady state `π` has zero entropy
production and **zero net flux on every transition** (`edgeFlux d π i j = 0` for all `i, j`),
so no sustained net rotation is possible. -/
theorem zero_net_flux_of_cycleClosed (d : MotorStateDiagram State)
    (hconn : d.supportGraph.Connected) (hclosed : d.IsCycleClosed)
    {π : State → ℝ} (hss : d.IsSteadyState π) :
    d.entropyProduction π = 0 ∧ ∀ i j, d.edgeFlux π i j = 0 := by
  obtain ⟨μ, hμ_pos, _, hμ_db⟩ := d.exists_detailedBalanced_of_cycleClosed hconn hclosed
  have hlog_rewrite : ∀ i j, d.edgeEntropyTerm π i j =
      d.edgeFlux π i j * (Real.log (π i / μ i) - Real.log (π j / μ j)) := by
    intro i j
    unfold edgeEntropyTerm
    split_ifs with h
    · have hji : 0 < d.rate j i := (d.reversible i j).mp h
      have hdb : μ i * d.rate i j = μ j * d.rate j i := sub_eq_zero.mp (hμ_db i j)
      have hratio : (π i * d.rate i j) / (π j * d.rate j i) = (π i / μ i) / (π j / μ j) := by
        field_simp [(hss.1 j).ne', (hμ_pos i).ne', (hμ_pos j).ne', hji.ne']
        linear_combination π i * hdb
      rw [hratio, Real.log_div (div_pos (hss.1 i) (hμ_pos i)).ne'
        (div_pos (hss.1 j) (hμ_pos j)).ne']
    · have h0 : d.rate i j = 0 := le_antisymm (not_lt.mp h) (d.rate_nonneg i j)
      have h0' : d.rate j i = 0 := by
        have hnot : ¬ 0 < d.rate j i := fun hr => h ((d.reversible i j).mpr hr)
        exact le_antisymm (not_lt.mp hnot) (d.rate_nonneg j i)
      simp [edgeFlux, h0, h0']
  have hσ0 : d.entropyProduction π = 0 := by
    unfold entropyProduction
    have hsum_eq :
        ∑ i : State, ∑ j : State, d.edgeEntropyTerm π i j =
          (∑ i : State, Real.log (π i / μ i) * ∑ j : State, d.edgeFlux π i j) -
            (∑ j : State, Real.log (π j / μ j) * ∑ i : State, d.edgeFlux π i j) := by
      simp_rw [hlog_rewrite, mul_sub, Finset.sum_sub_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
    have h1 : ∀ i, ∑ j : State, d.edgeFlux π i j = 0 := hss.2.2
    have h2 : ∀ j, ∑ i : State, d.edgeFlux π i j = 0 := by
      intro j
      have : ∑ i : State, d.edgeFlux π i j = -(∑ i : State, d.edgeFlux π j i) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => d.edgeFlux_antisymm π j i
      rw [this, h1 j, neg_zero]
    rw [hsum_eq]
    simp [h1, h2]
  exact ⟨hσ0, (d.entropyProduction_eq_zero_iff hss.1).mp hσ0⟩

end MotorStateDiagram

/-! ### Section 3: Explicit `m`-State Unicyclic Stator Ring (`m ≥ 3`) -/

/-- An `m`-state unicyclic stator mechanochemical ring (`m ≥ 3`) indexed by `ZMod m`, with
strictly positive forward rates `kFwd i` (`i → i + 1`) and reverse rates `kRev i` (`i + 1 → i`). -/
structure UnicyclicStator (m : ℕ) where
  hm : 3 ≤ m
  kFwd : ZMod m → ℝ
  kRev : ZMod m → ℝ
  hkFwd : ∀ i, 0 < kFwd i
  hkRev : ∀ i, 0 < kRev i

namespace UnicyclicStator

variable {m : ℕ} (U : UnicyclicStator m)

/-- Total dimensionless cycle affinity around the unicyclic stator ring:
`A = ∑_{i : ZMod m} log (k⁺_i / k⁻_i)`. -/
def affinity : ℝ :=
  letI : NeZero m := ⟨by have := U.hm; omega⟩
  ∑ i : ZMod m, Real.log (U.kFwd i / U.kRev i)

/-- Forward product `∏_i k⁺_i` around the stator ring. -/
def fwdProd : ℝ :=
  letI : NeZero m := ⟨by have := U.hm; omega⟩
  ∏ i : ZMod m, U.kFwd i

/-- Reverse product `∏_i k⁻_i` around the stator ring. -/
def revProd : ℝ :=
  letI : NeZero m := ⟨by have := U.hm; omega⟩
  ∏ i : ZMod m, U.kRev i

/-- The cycle affinity equals `log (∏ k⁺_i / ∏ k⁻_i)`. -/
theorem affinity_eq_log_ratio :
    U.affinity = Real.log (U.fwdProd / U.revProd) := by
  have : NeZero m := ⟨by have := U.hm; omega⟩
  unfold affinity fwdProd revProd
  have hdiv : (∏ i : ZMod m, U.kFwd i) / (∏ i : ZMod m, U.kRev i) =
      ∏ i : ZMod m, (U.kFwd i / U.kRev i) := by
    rw [Finset.prod_div_distrib]
  rw [hdiv, Real.log_prod]
  intro i _
  exact (div_pos (U.hkFwd i) (U.hkRev i)).ne'

/-- Constant steady-state rotational current `J` around a unicyclic stator ring:
every transition `i → i + 1` carries the same net current `J = π_i k⁺_i - π_{i+1} k⁻_i`. -/
def HasRingCurrent (π : ZMod m → ℝ) (J : ℝ) : Prop :=
  (∀ i, 0 < π i) ∧ ∀ i, π i * U.kFwd i - π (i + 1) * U.kRev i = J

/-- **Exact sign law for a unicyclic stator motor (`PROVED`):**
at any positive steady state with constant ring current `J`,
- `A = 0 → J = 0` (zero driving force yields zero net rotation),
- `A > 0 → J > 0` (positive driving affinity yields strictly positive forward rotation),
- `A < 0 → J < 0` (negative affinity drives backward rotation). -/
theorem ringCurrent_sign {π : ZMod m → ℝ} {J : ℝ} (hJ : U.HasRingCurrent π J) :
    (U.affinity = 0 → J = 0) ∧ (0 < U.affinity → 0 < J) ∧ (U.affinity < 0 → J < 0) := by
  have : NeZero m := ⟨by have := U.hm; omega⟩
  have hpi_prod_pos : 0 < ∏ i : ZMod m, π i :=
    Finset.prod_pos fun i _ => hJ.1 i
  have hshift : ∏ i : ZMod m, π (i + 1) = ∏ i : ZMod m, π i := by
    let e : ZMod m ≃ ZMod m := Equiv.addRight (1 : ZMod m)
    exact Equiv.prod_comp e π
  have hratio_eq :
      (∏ i : ZMod m, (π i * U.kFwd i)) / (∏ i : ZMod m, (π (i + 1) * U.kRev i)) =
        U.fwdProd / U.revProd := by
    unfold fwdProd revProd
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hshift]
    have hrev_pos : 0 < ∏ i : ZMod m, U.kRev i := Finset.prod_pos fun i _ => U.hkRev i
    field_simp [hpi_prod_pos.ne', hrev_pos.ne']
  have hprod_fwd_pos : 0 < ∏ i : ZMod m, (π i * U.kFwd i) :=
    Finset.prod_pos fun i _ => mul_pos (hJ.1 i) (U.hkFwd i)
  have hprod_rev_pos : 0 < ∏ i : ZMod m, (π (i + 1) * U.kRev i) :=
    Finset.prod_pos fun i _ => mul_pos (hJ.1 (i + 1)) (U.hkRev i)
  have hcompare : ∀ i : ZMod m,
      (J = 0 → π i * U.kFwd i = π (i + 1) * U.kRev i) ∧
      (0 < J → π (i + 1) * U.kRev i < π i * U.kFwd i) ∧
      (J < 0 → π i * U.kFwd i < π (i + 1) * U.kRev i) := by
    intro i
    have hi := hJ.2 i
    exact ⟨fun h => by linarith, fun h => by linarith, fun h => by linarith⟩
  have hA_eq := U.affinity_eq_log_ratio
  have hA_of_J0 : J = 0 → U.affinity = 0 := by
    intro h0
    rw [hA_eq, ← hratio_eq]
    have heq : ∏ i : ZMod m, (π i * U.kFwd i) = ∏ i : ZMod m, (π (i + 1) * U.kRev i) :=
      Finset.prod_congr rfl fun i _ => (hcompare i).1 h0
    rw [heq, div_self hprod_rev_pos.ne', Real.log_one]
  have hA_of_Jpos : 0 < J → 0 < U.affinity := by
    intro hp
    rw [hA_eq, ← hratio_eq, ← Finset.prod_div_distrib, Real.log_prod]
    · exact Finset.sum_pos
        (fun i _ => Real.log_pos ((one_lt_div (mul_pos (hJ.1 (i + 1)) (U.hkRev i))).mpr
          ((hcompare i).2.1 hp)))
        Finset.univ_nonempty
    · intro i _
      exact (div_pos (mul_pos (hJ.1 i) (U.hkFwd i)) (mul_pos (hJ.1 (i + 1)) (U.hkRev i))).ne'
  have hA_of_Jneg : J < 0 → U.affinity < 0 := by
    intro hn
    rw [hA_eq, ← hratio_eq, ← Finset.prod_div_distrib, Real.log_prod]
    · have hneg : ∀ i ∈ (Finset.univ : Finset (ZMod m)),
          Real.log ((π i * U.kFwd i) / (π (i + 1) * U.kRev i)) < 0 := fun i _ =>
        Real.log_neg
          (div_pos (mul_pos (hJ.1 i) (U.hkFwd i)) (mul_pos (hJ.1 (i + 1)) (U.hkRev i)))
          ((div_lt_one (mul_pos (hJ.1 (i + 1)) (U.hkRev i))).mpr ((hcompare i).2.2 hn))
      have hpos_neg : 0 < ∑ i : ZMod m,
          (-Real.log ((π i * U.kFwd i) / (π (i + 1) * U.kRev i))) :=
        Finset.sum_pos (fun i hi => neg_pos.mpr (hneg i hi)) Finset.univ_nonempty
      rw [Finset.sum_neg_distrib] at hpos_neg
      linarith
    · intro i _
      exact (div_pos (mul_pos (hJ.1 i) (U.hkFwd i)) (mul_pos (hJ.1 (i + 1)) (U.hkRev i))).ne'
  refine ⟨?_, ?_, ?_⟩
  · intro hA0
    rcases lt_trichotomy J 0 with hn | h0 | hp
    · linarith [hA_of_Jneg hn]
    · exact h0
    · linarith [hA_of_Jpos hp]
  · intro hAp
    rcases lt_trichotomy J 0 with hn | h0 | hp
    · linarith [hA_of_Jneg hn]
    · linarith [hA_of_J0 h0]
    · exact hp
  · intro hAn
    rcases lt_trichotomy J 0 with hn | h0 | hp
    · exact hn
    · linarith [hA_of_J0 h0]
    · linarith [hA_of_Jpos hp]

end UnicyclicStator

/-- Non-vacuous 3-state balanced stator witness (`A = 0`, zero net rotation). -/
def balancedThreeStateWitness : UnicyclicStator 3 where
  hm := le_rfl
  kFwd := fun _ => 2
  kRev := fun _ => 2
  hkFwd := fun _ => by norm_num
  hkRev := fun _ => by norm_num

end

end Unification.CellBio.Motors.KineticCycle

#print axioms Unification.CellBio.Motors.KineticCycle.MotorStateDiagram.wegscheider_of_detailedBalanced
#print axioms Unification.CellBio.Motors.KineticCycle.MotorStateDiagram.exists_detailedBalanced_of_cycleClosed
#print axioms Unification.CellBio.Motors.KineticCycle.MotorStateDiagram.entropyProduction_nonneg
#print axioms Unification.CellBio.Motors.KineticCycle.MotorStateDiagram.entropyProduction_eq_zero_iff
#print axioms Unification.CellBio.Motors.KineticCycle.MotorStateDiagram.zero_net_flux_of_cycleClosed
#print axioms Unification.CellBio.Motors.KineticCycle.UnicyclicStator.affinity_eq_log_ratio
#print axioms Unification.CellBio.Motors.KineticCycle.UnicyclicStator.ringCurrent_sign
