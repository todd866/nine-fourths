/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Games.Core
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.MonotoneConvergence
import Unification.DissipationLyapunov
import Unification.FeedbackBound
import Unification.Synchrony

/-!
# Replicator Dynamics, Evolutionarily Stable Strategies, Potential Games, and the Stability Bridge

This module develops evolutionary stability and potential-game dynamics and builds an explicit,
shared Lyapunov-descent bridge to `Unification.DissipationLyapunov` and `Unification.Synchrony`.

## What is defined and proved
1. **Replicator dynamics on the simplex** (`replicatorRHS`, `ReplicatorTrajectory`,
   `replicatorRHS_sum_zero`):
   `ẋ_i = x_i ((Ax)_i - xᵀ A x)` preserves total mass (`∑ i, ẋ_i = 0`).
2. **Evolutionarily Stable Strategies (ESS)** (Maynard Smith & Price 1973, *Nature* **246**, 15–18):
   - `IsESS`: Nash condition `xᵀ A x* ≤ (x*)ᵀ A x*` together with the invasion-stability condition
     `x ≠ x* → xᵀ A x* = (x*)ᵀ A x* → xᵀ A x < (x*)ᵀ A x`.
   - `ess_invasion_barrier`: every ESS (interior or boundary) strictly outperforms any distinct
     mutant `y ≠ x*` in post-entry populations `(1 - ε) x* + ε y` for sufficiently small `ε > 0`.
   - `interior_ess_strict_global`: every interior ESS satisfies `xᵀ A x < (x*)ᵀ A x` for all
     `x ≠ x*` on the simplex (Hofbauer, Schuster & Sigmund 1979).
3. **Relative entropy (KL divergence) as a strict Lyapunov function** (Taylor & Jonker 1978,
   *Math. Biosci.* **40**, 145–156; Hofbauer, Schuster & Sigmund 1979, *J. Theor. Biol.* **81**,
   609–612):
   - Reuses `Unification.FeedbackBound.klDiv`.
   - `klDiv_hasDerivAt_replicator`: along any interior replicator trajectory `x(t)`,
     `d/dt D_KL(x* ‖ x(t)) = -((x*)ᵀ A x(t) - x(t)ᵀ A x(t))`.
   - `interior_ess_klDiv_deriv_neg` and `interior_ess_klDiv_antitone`: at every non-ESS interior
     point `x(t) ≠ x*`, `d/dt D_KL(x* ‖ x(t)) < 0`, so `D_KL(x* ‖ x(t))` decreases monotonically
     and strictly whenever `x(t) ≠ x*`.
4. **Discrete-time replicator dynamics** (Maynard Smith 1982; Kingman 1961; Baum & Eagon 1967):
   - `discreteReplicatorStep`: `x'_i = x_i (Ax)_i / (xᵀ A x)` for positive payoff matrices.
   - `discrete_replicator_symmetric_fitness_increase`: for any symmetric positive payoff matrix
     `A = Aᵀ`, `(x')ᵀ A x' ≥ (xᵀ A x) · exp(2 D_KL(x' ‖ x))`, hence mean fitness strictly increases
     at every non-fixed point (`discrete_replicator_strict_increase_of_ne`).
5. **Potential games** (Monderer & Shapley 1996, *Games Econ. Behav.* **14**, 124–143):
   - `ExactPotentialGame`: finite normal-form game with exact potential `Φ`.
   - `ExactPotentialGame.exists_pure_nash`: every finite nonempty exact potential game has a
     pure-strategy Nash equilibrium (the global maximizer of `Φ`).
   - `symmetric_potential_hasDerivAt_replicator`: for a symmetric payoff matrix `A = Aᵀ`, the
     potential `Φ(x) = (1/2) xᵀ A x` has replicator time derivative equal to the payoff variance
     `∑ i, x_i ((Ax)_i - xᵀ A x)² ≥ 0` (strictly positive away from replicator rest points).
6. **Stability bridge to `Unification.DissipationLyapunov` and `Unification.Synchrony`**:
   - `FiniteLyapunovDescent`: shared abstract discrete Lyapunov structure on a finite state space,
     proving `reaches_stable_at_bound` (`step^[|image V| - 1] x ∈ S`) and
     `periodicPts_subset_stable`.
   - Instantiated by BOTH `Unification.DissipationLyapunov.DissipationShedding`
     (`dissipationShedding_to_finiteLyapunovDescent`) AND finite potential-game best-response
     dynamics (`potentialBestResponse_to_finiteLyapunovDescent`).
   - `ContinuousLyapunovDescent`: shared abstract continuous-time Lyapunov structure, instantiated
     by BOTH interior-ESS replicator dynamics (`interior_ess_to_continuousLyapunovDescent`) AND
     `Unification.Synchrony.CoupledPair` (`coupledPair_to_continuousLyapunovDescent`).

## References
* J. Maynard Smith & G. R. Price, *The logic of animal conflict*, Nature **246** (1973), 15–18,
  DOI: `10.1038/246015a0`.
* P. D. Taylor & L. B. Jonker, *Evolutionary stable strategies and game dynamics*, Math. Biosci.
  **40** (1978), 145–156, DOI: `10.1016/0025-5564(78)90077-9`.
* J. Hofbauer, P. Schuster & K. Sigmund, *A note on evolutionary stable strategies and game
  dynamics*, J. Theor. Biol. **81** (1979), 609–612, DOI: `10.1016/0022-5193(79)90058-4`.
* D. Monderer & L. S. Shapley, *Potential games*, Games Econ. Behav. **14** (1996), 124–143,
  DOI: `10.1006/game.1996.0044`.
* J. F. C. Kingman, *A mathematical problem in population genetics*, Math. Proc. Cambridge Philos.
  Soc. **57** (1961), 574–582, DOI: `10.1017/S0305004100035635`.
* L. E. Baum & J. A. Eagon, *An inequality with applications to statistical estimation for
  probabilistic functions of Markov processes and to a model for ecology*, Bull. Amer. Math. Soc.
  **73** (1967), 360–363, DOI: `10.1090/S0002-9904-1967-11751-8`.
-/

namespace Games.Replicator

open Finset Function Games.Core Unification.FeedbackBound Unification.Landauer
open scoped BigOperators

noncomputable section

/-! ### Section 1: Continuous-time replicator dynamics -/

section ContinuousReplicator

variable {A : Type*} [Fintype A]

/-- The replicator vector field `F_i(x) = x_i ((Ax)_i - xᵀ A x)` for a symmetric game `G`. -/
def replicatorRHS (G : SymmetricGame A) (x : MixedStrategy A) (i : A) : ℝ :=
  x.prob i * (rowPayoff G.payoff i x - G.expectedPayoff x x)

/-- The replicator vector field sums to zero on the simplex, preserving total probability mass. -/
theorem replicatorRHS_sum_zero (G : SymmetricGame A) (x : MixedStrategy A) :
    ∑ i : A, replicatorRHS G x i = 0 := by
  unfold replicatorRHS
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [← bilinearPayoff_eq_sum_rowPayoff, ← Finset.sum_mul, x.sum_eq_one, one_mul]
  exact sub_self _

/-- A smooth interior replicator trajectory on the probability simplex of a symmetric game `G`. -/
structure ReplicatorTrajectory (G : SymmetricGame A) where
  /-- Mixed strategy population state at time `t`. -/
  x : ℝ → MixedStrategy A
  /-- The trajectory remains in the interior of the simplex (`x_i(t) > 0`). -/
  interior : ∀ t i, 0 < (x t).prob i
  /-- Each coordinate obeys the replicator ODE `ẋ_i(t) = x_i(t) ((A x(t))_i - x(t)ᵀ A x(t))`. -/
  ode : ∀ t i, HasDerivAt (fun s => (x s).prob i) (replicatorRHS G (x t) i) t

/-- Relative entropy (KL divergence) `D_KL(x* ‖ x(t))` is differentiable along every interior
replicator trajectory, with exact time derivative `-((x*)ᵀ A x(t) - x(t)ᵀ A x(t))`
(Taylor & Jonker 1978; Hofbauer, Schuster & Sigmund 1979). -/
theorem klDiv_hasDerivAt_replicator {G : SymmetricGame A} (traj : ReplicatorTrajectory G)
    (xStar : MixedStrategy A) (t : ℝ) :
    HasDerivAt (fun s => klDiv xStar (traj.x s))
      (-(G.expectedPayoff xStar (traj.x t) - G.expectedPayoff (traj.x t) (traj.x t))) t := by
  have hterm : ∀ i : A,
      HasDerivAt (fun s => xStar.prob i * Real.log (xStar.prob i / (traj.x s).prob i))
        (-xStar.prob i * (rowPayoff G.payoff i (traj.x t) - G.expectedPayoff (traj.x t) (traj.x t)))
        t := by
    intro i
    by_cases h0 : xStar.prob i = 0
    · have hconst : (fun s => xStar.prob i * Real.log (xStar.prob i / (traj.x s).prob i)) =
          fun _ => 0 := by
        funext s; simp [h0]
      rw [hconst, h0]
      simpa using hasDerivAt_const t (0 : ℝ)
    · have hposStar : 0 < xStar.prob i := lt_of_le_of_ne (xStar.nonneg i) (Ne.symm h0)
      have hrew : (fun s => xStar.prob i * Real.log (xStar.prob i / (traj.x s).prob i)) =
          fun s => xStar.prob i * Real.log (xStar.prob i) -
            xStar.prob i * Real.log ((traj.x s).prob i) := by
        funext s
        rw [Real.log_div hposStar.ne' (traj.interior s i).ne']
        ring
      rw [hrew]
      have hlog : HasDerivAt (fun s => Real.log ((traj.x s).prob i))
          (replicatorRHS G (traj.x t) i / (traj.x t).prob i) t :=
        (traj.ode t i).log (traj.interior t i).ne'
      have hmul := (hasDerivAt_const t (xStar.prob i * Real.log (xStar.prob i))).sub
        (hlog.const_mul (xStar.prob i))
      convert hmul using 1
      unfold replicatorRHS
      have hne : (traj.x t).prob i ≠ 0 := (traj.interior t i).ne'
      field_simp [hne]
      ring
  have hsum : HasDerivAt (fun s => klDiv xStar (traj.x s))
      (∑ i : A, -xStar.prob i *
        (rowPayoff G.payoff i (traj.x t) - G.expectedPayoff (traj.x t) (traj.x t))) t :=
    HasDerivAt.fun_sum fun i _ => hterm i
  convert hsum using 1
  simp_rw [neg_mul, mul_sub, Finset.sum_neg_distrib, Finset.sum_sub_distrib]
  rw [← bilinearPayoff_eq_sum_rowPayoff, ← Finset.sum_mul, xStar.sum_eq_one, one_mul]
  rfl

end ContinuousReplicator

/-! ### Section 2: Evolutionarily Stable Strategies (Maynard Smith & Price 1973) -/

section ESS

variable {A : Type*} [Fintype A]

/-- An Evolutionarily Stable Strategy (Maynard Smith & Price 1973, *Nature* 246, 15):
1. `nash`: `x*` is a symmetric Nash equilibrium (`xᵀ A x* ≤ (x*)ᵀ A x*` for all `x`).
2. `stability`: any distinct best reply `x ≠ x*` earns strictly less against itself than `x*`
   earns against `x` (`xᵀ A x < (x*)ᵀ A x`). -/
structure IsESS (G : SymmetricGame A) (xStar : MixedStrategy A) : Prop where
  nash : G.IsSymmetricNash xStar
  stability : ∀ x : MixedStrategy A, x ≠ xStar →
    G.expectedPayoff x xStar = G.expectedPayoff xStar xStar →
    G.expectedPayoff x x < G.expectedPayoff xStar x

/-- Convex combination `(1 - ε) x* + ε y` representing a post-entry population with mutant share
`ε ∈ [0, 1]`. -/
def convexMix (xStar y : MixedStrategy A) (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    MixedStrategy A where
  prob i := (1 - ε) * xStar.prob i + ε * y.prob i
  nonneg i := add_nonneg (mul_nonneg (by linarith) (xStar.nonneg i)) (mul_nonneg h0 (y.nonneg i))
  sum_eq_one := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      xStar.sum_eq_one, y.sum_eq_one]
    ring

/-- **Uniform invasion barrier (Maynard Smith & Price 1973):**
For any ESS `x*` (interior or boundary) and any distinct mutant `y ≠ x*`, there exists an invasion
barrier `ε₀ > 0` such that for every mutant frequency `ε ∈ (0, ε₀)` (with `ε ≤ 1`), the resident
`x*` strictly outperforms `y` in the post-entry population `(1 - ε) x* + ε y`. -/
theorem ess_invasion_barrier {G : SymmetricGame A} {xStar : MixedStrategy A}
    (hess : IsESS G xStar) {y : MixedStrategy A} (hne : y ≠ xStar) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, (hε : 0 < ε) → ε < ε₀ → (h1 : ε ≤ 1) →
      G.expectedPayoff y (convexMix xStar y ε hε.le h1) <
        G.expectedPayoff xStar (convexMix xStar y ε hε.le h1) := by
  have hlin : ∀ (z : MixedStrategy A) (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1),
      G.expectedPayoff z (convexMix xStar y ε h0 h1) =
        (1 - ε) * G.expectedPayoff z xStar + ε * G.expectedPayoff z y := by
    intro z ε h0 h1
    unfold SymmetricGame.expectedPayoff bilinearPayoff convexMix
    simp only [mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
  set d₁ := G.expectedPayoff xStar xStar - G.expectedPayoff y xStar
  set d₂ := G.expectedPayoff xStar y - G.expectedPayoff y y
  have hd₁ : 0 ≤ d₁ := sub_nonneg.mpr (hess.nash y)
  rcases eq_or_lt_of_le hd₁ with hEq | hPos
  · -- Best-reply mutant: `d₁ = 0`, so `d₂ > 0` by the ESS stability clause.
    have hd₂ : 0 < d₂ := sub_pos.mpr (hess.stability y hne (by linarith))
    refine ⟨1, one_pos, fun ε hε _ h1 => ?_⟩
    rw [hlin y ε hε.le h1, hlin xStar ε hε.le h1]
    have hdiff : ((1 - ε) * G.expectedPayoff xStar xStar + ε * G.expectedPayoff xStar y) -
        ((1 - ε) * G.expectedPayoff y xStar + ε * G.expectedPayoff y y) =
        (1 - ε) * d₁ + ε * d₂ := by dsimp [d₁, d₂]; ring
    rw [← hEq, mul_zero, zero_add] at hdiff
    have : 0 < ε * d₂ := mul_pos hε hd₂
    linarith
  · -- Strictly inferior mutant against `x*`: `d₁ > 0`.
    by_cases hd₂ : 0 ≤ d₂
    · refine ⟨1, one_pos, fun ε hε hlt h1 => ?_⟩
      rw [hlin y ε hε.le h1, hlin xStar ε hε.le h1]
      have hdiff : ((1 - ε) * G.expectedPayoff xStar xStar + ε * G.expectedPayoff xStar y) -
          ((1 - ε) * G.expectedPayoff y xStar + ε * G.expectedPayoff y y) =
          (1 - ε) * d₁ + ε * d₂ := by dsimp [d₁, d₂]; ring
      have h1pos : 0 < (1 - ε) * d₁ := mul_pos (by linarith) hPos
      have h2nonneg : 0 ≤ ε * d₂ := mul_nonneg hε.le hd₂
      linarith
    · push Not at hd₂
      set ε₀ := d₁ / (d₁ - d₂)
      have hε₀ : 0 < ε₀ := div_pos hPos (by linarith)
      refine ⟨ε₀, hε₀, fun ε hε hlt h1 => ?_⟩
      rw [hlin y ε hε.le h1, hlin xStar ε hε.le h1]
      have hdiff : ((1 - ε) * G.expectedPayoff xStar xStar + ε * G.expectedPayoff xStar y) -
          ((1 - ε) * G.expectedPayoff y xStar + ε * G.expectedPayoff y y) =
          d₁ - ε * (d₁ - d₂) := by dsimp [d₁, d₂]; ring
      have hmul : ε * (d₁ - d₂) < d₁ := (lt_div_iff₀ (by linarith)).mp hlt
      linarith

/-- **Global strict dominance of an interior ESS (Hofbauer, Schuster & Sigmund 1979):**
If `x*` is an interior ESS (`∀ i, 0 < x*_i`), then every strategy `x` is indifferent against `x*`
(`xᵀ A x* = (x*)ᵀ A x*`), and therefore `xᵀ A x < (x*)ᵀ A x` for ALL `x ≠ x*` on the simplex. -/
theorem interior_ess_strict_global {G : SymmetricGame A} {xStar : MixedStrategy A}
    (hint : xStar.IsInterior) (hess : IsESS G xStar) {x : MixedStrategy A} (hne : x ≠ xStar) :
    G.expectedPayoff x x < G.expectedPayoff xStar x := by
  classical
  have hsup := (G.isSymmetricNash_iff_support xStar).mp hess.nash
  have hind : G.expectedPayoff x xStar = G.expectedPayoff xStar xStar := by
    change bilinearPayoff G.payoff x xStar = G.expectedPayoff xStar xStar
    rw [bilinearPayoff_eq_sum_rowPayoff]
    have hrow : ∀ i : A, rowPayoff G.payoff i xStar = G.expectedPayoff xStar xStar :=
      fun i => hsup.2 i (hint i)
    simp_rw [hrow]
    rw [← Finset.sum_mul, x.sum_eq_one, one_mul]
  exact hess.stability x hne hind

/-- **Strict Lyapunov inequality for interior ESS (Taylor & Jonker 1978; Hofbauer, Schuster &
Sigmund 1979):**
Along any interior replicator trajectory `x(t)`, the time derivative of `D_KL(x* ‖ x(t))` is
strictly negative at every `t` with `x(t) ≠ x*`, and zero at `x(t) = x*`. -/
theorem interior_ess_klDiv_deriv_neg {G : SymmetricGame A} (traj : ReplicatorTrajectory G)
    {xStar : MixedStrategy A} (hint : xStar.IsInterior) (hess : IsESS G xStar) (t : ℝ) :
    HasDerivAt (fun s => klDiv xStar (traj.x s))
      (-(G.expectedPayoff xStar (traj.x t) - G.expectedPayoff (traj.x t) (traj.x t))) t ∧
    (-(G.expectedPayoff xStar (traj.x t) - G.expectedPayoff (traj.x t) (traj.x t)) ≤ 0) ∧
    (traj.x t ≠ xStar →
      -(G.expectedPayoff xStar (traj.x t) - G.expectedPayoff (traj.x t) (traj.x t)) < 0) := by
  refine ⟨klDiv_hasDerivAt_replicator traj xStar t, ?_, fun hne => ?_⟩
  · by_cases hEq : traj.x t = xStar
    · rw [hEq]; simp
    · exact (neg_lt_zero.mpr (sub_pos.mpr (interior_ess_strict_global hint hess hEq))).le
  · exact neg_lt_zero.mpr (sub_pos.mpr (interior_ess_strict_global hint hess hne))

/-- Relative entropy `D_KL(x* ‖ x(t))` is antitone along any interior replicator trajectory
for an interior ESS `x*`. -/
theorem interior_ess_klDiv_antitone {G : SymmetricGame A} (traj : ReplicatorTrajectory G)
    {xStar : MixedStrategy A} (hint : xStar.IsInterior) (hess : IsESS G xStar) :
    Antitone (fun t => klDiv xStar (traj.x t)) :=
  antitone_of_hasDerivAt_nonpos
    (fun t => klDiv_hasDerivAt_replicator traj xStar t)
    (fun t => (interior_ess_klDiv_deriv_neg traj hint hess t).2.1)

end ESS

/-! ### Section 3: Discrete-time replicator dynamics (Kingman 1961; Baum & Eagon 1967) -/

section DiscreteReplicator

variable {A : Type*} [Fintype A]

/-- For a strictly positive payoff matrix `M i j > 0`, every pure action earns strictly positive
payoff against every mixed strategy `x`. -/
theorem rowPayoff_pos_of_pos {M : A → A → ℝ} (hpos : ∀ i j, 0 < M i j)
    (x : MixedStrategy A) (i : A) : 0 < rowPayoff M i x := by
  unfold rowPayoff
  have hne : ∃ j : A, 0 < x.prob j := by
    by_contra hall
    push Not at hall
    have hzero : ∑ j : A, x.prob j = 0 :=
      Finset.sum_eq_zero fun j _ => le_antisymm (hall j) (x.nonneg j)
    linarith [x.sum_eq_one]
  obtain ⟨j₀, hj₀⟩ := hne
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hpos i j).le (x.nonneg j))
    ⟨j₀, Finset.mem_univ j₀, mul_pos (hpos i j₀) hj₀⟩

/-- For a strictly positive payoff matrix `M i j > 0`, the mean fitness `xᵀ M x` is strictly
positive for every mixed strategy `x`. -/
theorem expectedPayoff_pos_of_pos {G : SymmetricGame A} (hpos : ∀ i j, 0 < G.payoff i j)
    (x : MixedStrategy A) : 0 < G.expectedPayoff x x := by
  unfold SymmetricGame.expectedPayoff
  rw [bilinearPayoff_eq_sum_rowPayoff]
  have hne : ∃ i : A, 0 < x.prob i := by
    by_contra hall
    push Not at hall
    have hzero : ∑ i : A, x.prob i = 0 :=
      Finset.sum_eq_zero fun i _ => le_antisymm (hall i) (x.nonneg i)
    linarith [x.sum_eq_one]
  obtain ⟨i₀, hi₀⟩ := hne
  exact Finset.sum_pos'
    (fun i _ => mul_nonneg (x.nonneg i) (rowPayoff_pos_of_pos hpos x i).le)
    ⟨i₀, Finset.mem_univ i₀, mul_pos hi₀ (rowPayoff_pos_of_pos hpos x i₀)⟩

/-- Discrete-time Maynard Smith replicator update `x'_i = x_i * (Ax)_i / (xᵀ A x)` for a
symmetric game with strictly positive payoffs. -/
def discreteReplicatorStep (G : SymmetricGame A) (hpos : ∀ i j, 0 < G.payoff i j)
    (x : MixedStrategy A) : MixedStrategy A where
  prob i := x.prob i * rowPayoff G.payoff i x / G.expectedPayoff x x
  nonneg i :=
    div_nonneg (mul_nonneg (x.nonneg i) (rowPayoff_pos_of_pos hpos x i).le)
      (expectedPayoff_pos_of_pos hpos x).le
  sum_eq_one := by
    rw [← Finset.sum_div, ← bilinearPayoff_eq_sum_rowPayoff]
    exact div_self (expectedPayoff_pos_of_pos hpos x).ne'

/-- Absolute continuity of the discrete replicator step: `x_i = 0 → x'_i = 0`. -/
theorem discreteReplicatorStep_absCont (G : SymmetricGame A) (hpos : ∀ i j, 0 < G.payoff i j)
    (x : MixedStrategy A) (i : A) (h0 : x.prob i = 0) :
    (discreteReplicatorStep G hpos x).prob i = 0 := by
  simp [discreteReplicatorStep, h0]

/-- **Discrete-time Fundamental Theorem / Baum–Eagon KL inequality (Kingman 1961; Baum & Eagon
1967):**
For any doubly symmetric game (`G.payoff i j = G.payoff j i`) with strictly positive payoffs,
one discrete replicator step `x' = discreteReplicatorStep G hpos x` satisfies
`(xᵀ A x) · exp(2 D_KL(x' ‖ x)) ≤ (x')ᵀ A x'`.
In particular, mean fitness is nondecreasing and strictly increases whenever `x' ≠ x`. -/
theorem discrete_replicator_symmetric_fitness_increase (G : SymmetricGame A)
    (hpos : ∀ i j, 0 < G.payoff i j) (hsym : ∀ i j, G.payoff i j = G.payoff j i)
    (x : MixedStrategy A) :
    let x' := discreteReplicatorStep G hpos x
    G.expectedPayoff x x * Real.exp (2 * klDiv x' x) ≤ G.expectedPayoff x' x' := by
  dsimp only
  set x' := discreteReplicatorStep G hpos x
  set w : A → ℝ := fun i => rowPayoff G.payoff i x
  set wbar : ℝ := G.expectedPayoff x x
  have hw_pos : ∀ i : A, 0 < w i := fun i => rowPayoff_pos_of_pos hpos x i
  have hwbar_pos : 0 < wbar := expectedPayoff_pos_of_pos hpos x
  -- Define the joint edge distribution `p(i, j) = A_{ij} x_i x_j / wbar` on `A × A`.
  let p : A × A → ℝ := fun ij => x.prob ij.1 * G.payoff ij.1 ij.2 * x.prob ij.2 / wbar
  have hp_nonneg : ∀ ij : A × A, 0 ≤ p ij := fun ij =>
    div_nonneg (mul_nonneg (mul_nonneg (x.nonneg ij.1) (hpos ij.1 ij.2).le) (x.nonneg ij.2))
      hwbar_pos.le
  have hp_sum : ∑ ij : A × A, p ij = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [p]
    simp_rw [← Finset.sum_div]
    exact div_self hwbar_pos.ne'
  -- Marginals of `p` both equal `x'` by symmetry of `G.payoff`.
  have hp_fst : ∀ i : A, ∑ j : A, p (i, j) = x'.prob i := by
    intro i
    simp only [p, x', discreteReplicatorStep, wbar]
    rw [← Finset.sum_div]
    congr 1
    unfold rowPayoff
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hp_snd : ∀ j : A, ∑ i : A, p (i, j) = x'.prob j := by
    intro j
    simp only [p, x', discreteReplicatorStep, wbar]
    rw [← Finset.sum_div]
    congr 1
    unfold rowPayoff
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [hsym i j]; ring
  -- Apply Jensen's inequality for `Real.exp` on `A × A` with weights `p` and values `log (w i * w j)`.
  have hjensen := convexOn_exp.map_sum_le
    (t := (Finset.univ : Finset (A × A)))
    (w := p)
    (p := fun ij : A × A => Real.log (w ij.1 * w ij.2))
    (fun ij _ => hp_nonneg ij) hp_sum (fun _ _ => Set.mem_univ _)
  -- Evaluate the RHS of Jensen: `∑ p(i,j) * (w i * w j) = wbar * (x')ᵀ A x'`.
  have hrhs : (∑ ij : A × A, p ij • Real.exp (Real.log (w ij.1 * w ij.2))) =
      wbar * G.expectedPayoff x' x' := by
    have hexp_eq : ∀ ij : A × A, Real.exp (Real.log (w ij.1 * w ij.2)) = w ij.1 * w ij.2 :=
      fun ij => Real.exp_log (mul_pos (hw_pos ij.1) (hw_pos ij.2))
    simp_rw [smul_eq_mul, hexp_eq]
    rw [Fintype.sum_prod_type]
    unfold SymmetricGame.expectedPayoff bilinearPayoff
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [p, x', discreteReplicatorStep, w, wbar]
    field_simp [hwbar_pos.ne']
  -- Evaluate the exponent on the LHS of Jensen: `2 * klDiv x' x + 2 * log wbar`.
  have hkl_id : ∑ i : A, x'.prob i * Real.log (w i) = klDiv x' x + Real.log wbar := by
    have hsplit : ∀ i : A,
        x'.prob i * Real.log (w i) =
          x'.prob i * Real.log (x'.prob i / x.prob i) + x'.prob i * Real.log wbar := by
      intro i
      by_cases hxi : x.prob i = 0
      · have hx'0 : x'.prob i = 0 := discreteReplicatorStep_absCont G hpos x i hxi
        simp [hx'0]
      · have hratio : x'.prob i / x.prob i = w i / wbar := by
          simp only [x', discreteReplicatorStep, w, wbar]
          field_simp [hxi, hwbar_pos.ne']
        rw [hratio, Real.log_div (hw_pos i).ne' hwbar_pos.ne']
        ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, x'.sum_eq_one, one_mul]
    rfl
  have hlhs_exp : (∑ ij : A × A, p ij • Real.log (w ij.1 * w ij.2)) =
      2 * klDiv x' x + 2 * Real.log wbar := by
    simp_rw [smul_eq_mul]
    have hlog_mul : ∀ ij : A × A,
        p ij * Real.log (w ij.1 * w ij.2) =
          p ij * Real.log (w ij.1) + p ij * Real.log (w ij.2) := fun ij => by
      rw [Real.log_mul (hw_pos ij.1).ne' (hw_pos ij.2).ne']
      ring
    simp_rw [hlog_mul, Finset.sum_add_distrib]
    have h1 : (∑ ij : A × A, p ij * Real.log (w ij.1)) = ∑ i : A, x'.prob i * Real.log (w i) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only
      rw [← Finset.sum_mul, hp_fst i]
    have h2 : (∑ ij : A × A, p ij * Real.log (w ij.2)) = ∑ j : A, x'.prob j * Real.log (w j) := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only
      rw [← Finset.sum_mul, hp_snd j]
    rw [h1, h2, hkl_id]
    ring
  rw [hlhs_exp, hrhs, Real.exp_add, show 2 * Real.log wbar = Real.log (wbar ^ 2) by
    rw [Real.log_pow]; ring, Real.exp_log (pow_pos hwbar_pos 2)] at hjensen
  -- `Real.exp (2 * klDiv x' x) * wbar ^ 2 ≤ wbar * G.expectedPayoff x' x'`.
  have hcancel : wbar * (wbar * Real.exp (2 * klDiv x' x)) ≤ wbar * G.expectedPayoff x' x' := by
    linarith
  exact le_of_mul_le_mul_left hcancel hwbar_pos

/-- Corollary: for a doubly symmetric positive payoff game, the discrete replicator step strictly
increases mean fitness at every non-fixed strategy `x' ≠ x`. -/
theorem discrete_replicator_strict_increase_of_ne (G : SymmetricGame A)
    (hpos : ∀ i j, 0 < G.payoff i j) (hsym : ∀ i j, G.payoff i j = G.payoff j i)
    {x : MixedStrategy A} (hne : discreteReplicatorStep G hpos x ≠ x) :
    G.expectedPayoff x x <
      G.expectedPayoff (discreteReplicatorStep G hpos x) (discreteReplicatorStep G hpos x) := by
  set x' := discreteReplicatorStep G hpos x
  have habs : ∀ i : A, x.prob i = 0 → x'.prob i = 0 := discreteReplicatorStep_absCont G hpos x
  have hkl_pos : 0 < klDiv x' x := by
    have hge := klDiv_nonneg habs
    have hne0 : klDiv x' x ≠ 0 := fun h0 => hne ((klDiv_eq_zero_iff habs).mp h0)
    exact lt_of_le_of_ne hge (Ne.symm hne0)
  have hexp_gt : 1 < Real.exp (2 * klDiv x' x) := Real.one_lt_exp_iff.mpr (by linarith)
  have hfit_pos := expectedPayoff_pos_of_pos hpos x
  have hlt : G.expectedPayoff x x < G.expectedPayoff x x * Real.exp (2 * klDiv x' x) := by
    nlinarith
  exact hlt.trans_le (discrete_replicator_symmetric_fitness_increase G hpos hsym x)

end DiscreteReplicator

/-! ### Section 4: Potential games (Monderer & Shapley 1996) -/

section PotentialGames

/-- A finite exact potential game (Monderer & Shapley 1996, *Games Econ. Behav.* **14**, 124–143):
every individual player's unilateral payoff change equals the change in a single global potential
function `Φ`. -/
structure ExactPotentialGame (ι : Type*) [Fintype ι] [DecidableEq ι]
    (A : ι → Type*) [∀ i, Fintype (A i)] where
  /-- Underlying normal-form game among individual players `ι`. -/
  game : NormalFormGame ι A
  /-- Global exact potential function on pure strategy profiles. -/
  Φ : (∀ i, A i) → ℝ
  /-- Exact potential identity: unilateral payoff differences equal potential differences. -/
  exact_potential : ∀ (i : ι) (a : ∀ j, A j) (a' : A i),
    game.payoff i (Function.update a i a') - game.payoff i a =
      Φ (Function.update a i a') - Φ a

namespace ExactPotentialGame

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A : ι → Type*} [∀ i, Fintype (A i)]

/-- A unilateral deviation strictly increases individual `i`'s payoff iff it strictly increases
the global potential `Φ`. -/
theorem unilateral_gain_iff (P : ExactPotentialGame ι A) (i : ι) (a : ∀ j, A j) (a' : A i) :
    P.game.payoff i a < P.game.payoff i (Function.update a i a') ↔
      P.Φ a < P.Φ (Function.update a i a') := by
  have h := P.exact_potential i a a'
  constructor <;> intro hlt <;> linarith

/-- Every global maximizer of `Φ` is a pure-strategy Nash equilibrium. -/
theorem isPureNash_of_isMax (P : ExactPotentialGame ι A) {a : ∀ j, A j}
    (hmax : ∀ b : ∀ j, A j, P.Φ b ≤ P.Φ a) : P.game.IsPureNash a := by
  intro i a'
  have h := P.exact_potential i a a'
  have hle := hmax (Function.update a i a')
  linarith

/-- **Monderer & Shapley (1996, Cor. 2.2):** Every finite nonempty exact potential game admits
at least one pure-strategy Nash equilibrium. -/
theorem exists_pure_nash [∀ i, Nonempty (A i)] (P : ExactPotentialGame ι A) :
    ∃ a : ∀ j, A j, P.game.IsPureNash a := by
  have hne : (Finset.univ : Finset (∀ j, A j)).Nonempty := Finset.univ_nonempty
  obtain ⟨a, _, hmax⟩ := Finset.exists_max_image Finset.univ P.Φ hne
  exact ⟨a, P.isPureNash_of_isMax fun b => hmax b (Finset.mem_univ b)⟩

/-- A strict best-response / better-response update rule on an exact potential game:
each non-Nash profile moves to a profile with strictly higher potential, while pure Nash profiles
remain fixed (or stay inside the pure Nash set without lowering potential). -/
structure PotentialImprovingStep (P : ExactPotentialGame ι A)
    (step : (∀ j, A j) → (∀ j, A j)) : Prop where
  nondecreasing : ∀ a, P.Φ a ≤ P.Φ (step a)
  strict_increase : ∀ a, ¬ P.game.IsPureNash a → P.Φ a < P.Φ (step a)
  nash_invariant : Set.MapsTo step {a | P.game.IsPureNash a} {a | P.game.IsPureNash a}

/-- Existence of a deterministic strict better-response step on any finite exact potential game:
at any non-Nash profile, pick a unilaterally improving deviation; at a pure Nash profile, stay put. -/
theorem exists_improvingStep (P : ExactPotentialGame ι A) :
    ∃ step : (∀ j, A j) → (∀ j, A j), P.PotentialImprovingStep step := by
  classical
  let step : (∀ j, A j) → (∀ j, A j) := fun a =>
    if h : ∃ (i : ι) (a' : A i), P.game.payoff i a < P.game.payoff i (Function.update a i a')
    then
      let i := Classical.choose h
      let a' := Classical.choose (Classical.choose_spec h)
      Function.update a i a'
    else a
  have hnonNash : ∀ a, ¬ P.game.IsPureNash a →
      ∃ (i : ι) (a' : A i), P.game.payoff i a < P.game.payoff i (Function.update a i a') := by
    intro a hnp
    by_contra hall
    push Not at hall
    exact hnp hall
  refine ⟨step, ?_, ?_, ?_⟩
  · intro a
    dsimp [step]
    split_ifs with h
    · have hlt := Classical.choose_spec (Classical.choose_spec h)
      exact ((P.unilateral_gain_iff _ a _).mp hlt).le
    · exact le_rfl
  · intro a hnp
    have h := hnonNash a hnp
    dsimp [step]
    rw [dite_eq_left h]
    exact (P.unilateral_gain_iff _ a _).mp (Classical.choose_spec (Classical.choose_spec h))
  · intro a hnash
    have hnot : ¬ ∃ (i : ι) (a' : A i),
        P.game.payoff i a < P.game.payoff i (Function.update a i a') := by
      rintro ⟨i, a', hlt⟩
      exact hlt.not_ge (hnash i a')
    dsimp [step]
    rw [dite_eq_right hnot]
    exact hnash

end ExactPotentialGame

/-- **Potential increases along continuous-time replicator dynamics:**
For a symmetric game with symmetric payoff matrix `A i j = A j i`, the mean potential
`Φ(x) = (1/2) xᵀ A x` has time derivative equal to the payoff variance
`∑ i, x_i ((Ax)_i - xᵀ A x)² ≥ 0` along any interior replicator trajectory. -/
theorem symmetric_potential_hasDerivAt_replicator {A : Type*} [Fintype A]
    {G : SymmetricGame A} (hsym : ∀ i j, G.payoff i j = G.payoff j i)
    (traj : ReplicatorTrajectory G) (t : ℝ) :
    HasDerivAt (fun s => (1 / 2 : ℝ) * G.expectedPayoff (traj.x s) (traj.x s))
      (∑ i : A, (traj.x t).prob i *
        (rowPayoff G.payoff i (traj.x t) - G.expectedPayoff (traj.x t) (traj.x t)) ^ 2) t ∧
    0 ≤ ∑ i : A, (traj.x t).prob i *
      (rowPayoff G.payoff i (traj.x t) - G.expectedPayoff (traj.x t) (traj.x t)) ^ 2 := by
  have hpair : ∀ i j : A,
      HasDerivAt (fun s => (traj.x s).prob i * G.payoff i j * (traj.x s).prob j)
        (replicatorRHS G (traj.x t) i * G.payoff i j * (traj.x t).prob j +
          (traj.x t).prob i * G.payoff i j * replicatorRHS G (traj.x t) j) t := by
    intro i j
    have h1 := ((traj.ode t i).mul_const (G.payoff i j)).mul (traj.ode t j)
    convert h1 using 1
  have hbilin : HasDerivAt (fun s => G.expectedPayoff (traj.x s) (traj.x s))
      (∑ i : A, ∑ j : A,
        (replicatorRHS G (traj.x t) i * G.payoff i j * (traj.x t).prob j +
          (traj.x t).prob i * G.payoff i j * replicatorRHS G (traj.x t) j)) t :=
    HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => hpair i j
  have hhalf := hbilin.const_mul (1 / 2 : ℝ)
  have hderiv_eq : (1 / 2 : ℝ) * (∑ i : A, ∑ j : A,
      (replicatorRHS G (traj.x t) i * G.payoff i j * (traj.x t).prob j +
        (traj.x t).prob i * G.payoff i j * replicatorRHS G (traj.x t) j)) =
      ∑ i : A, (traj.x t).prob i *
        (rowPayoff G.payoff i (traj.x t) - G.expectedPayoff (traj.x t) (traj.x t)) ^ 2 := by
    have hsum1 : (∑ i : A, ∑ j : A,
        replicatorRHS G (traj.x t) i * G.payoff i j * (traj.x t).prob j) =
        ∑ i : A, replicatorRHS G (traj.x t) i * rowPayoff G.payoff i (traj.x t) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold rowPayoff
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hsum2 : (∑ i : A, ∑ j : A,
        (traj.x t).prob i * G.payoff i j * replicatorRHS G (traj.x t) j) =
        ∑ j : A, replicatorRHS G (traj.x t) j * rowPayoff G.payoff j (traj.x t) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold rowPayoff
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [hsym i j]; ring
    have hadd : (∑ i : A, ∑ j : A,
        (replicatorRHS G (traj.x t) i * G.payoff i j * (traj.x t).prob j +
          (traj.x t).prob i * G.payoff i j * replicatorRHS G (traj.x t) j)) =
        2 * ∑ i : A, replicatorRHS G (traj.x t) i * rowPayoff G.payoff i (traj.x t) := by
      simp_rw [Finset.sum_add_distrib]
      rw [hsum1, hsum2]
      ring
    rw [hadd]
    have hvar : ∑ i : A, replicatorRHS G (traj.x t) i * rowPayoff G.payoff i (traj.x t) =
        ∑ i : A, (traj.x t).prob i *
          (rowPayoff G.payoff i (traj.x t) - G.expectedPayoff (traj.x t) (traj.x t)) ^ 2 := by
      have hsub0 : (∑ i : A, replicatorRHS G (traj.x t) i * G.expectedPayoff (traj.x t) (traj.x t)) = 0 := by
        rw [← Finset.sum_mul, replicatorRHS_sum_zero, zero_mul]
      have hdiff : ∑ i : A, replicatorRHS G (traj.x t) i * rowPayoff G.payoff i (traj.x t) -
          ∑ i : A, replicatorRHS G (traj.x t) i * G.expectedPayoff (traj.x t) (traj.x t) =
          ∑ i : A, (traj.x t).prob i *
            (rowPayoff G.payoff i (traj.x t) - G.expectedPayoff (traj.x t) (traj.x t)) ^ 2 := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        unfold replicatorRHS
        ring
      linarith
    linarith
  refine ⟨?_, ?_⟩
  · simpa only [hderiv_eq] using hhalf
  · exact Finset.sum_nonneg fun i _ => mul_nonneg ((traj.interior t i).le) (sq_nonneg _)

/-- The symmetric-game potential `Φ(x) = (1/2) xᵀ A x` is monotone increasing along every
interior replicator trajectory. -/
theorem symmetric_potential_monotone_replicator {A : Type*} [Fintype A]
    {G : SymmetricGame A} (hsym : ∀ i j, G.payoff i j = G.payoff j i)
    (traj : ReplicatorTrajectory G) :
    Monotone (fun t => (1 / 2 : ℝ) * G.expectedPayoff (traj.x t) (traj.x t)) :=
  monotone_of_hasDerivAt_nonneg
    (fun t => (symmetric_potential_hasDerivAt_replicator hsym traj t).1)
    (fun t => (symmetric_potential_hasDerivAt_replicator hsym traj t).2)

end PotentialGames

/-! ### Section 5: Shared Stability Bridge to `Unification.DissipationLyapunov` & `Unification.Synchrony`

Both `Unification.DissipationLyapunov` (cuts shedding dissipation to the injective set `λ = 1`)
and finite potential-game best-response dynamics (profiles ascending potential to pure Nash
equilibria) satisfy the exact same abstract finite-state Lyapunov descent structure
`FiniteLyapunovDescent`. Similarly, both interior-ESS replicator dynamics (descending `D_KL`)
and `Unification.Synchrony.CoupledPair` (descending `‖err‖²`) satisfy `ContinuousLyapunovDescent`. -/

section StabilityBridge

/-- Abstract finite-state discrete Lyapunov descent to a forward-invariant stable set `S`.

Both `Unification.DissipationLyapunov.DissipationShedding` (with `V = dissipation S_star`,
`S = {f | Injective f}`) and finite exact potential-game best-response dynamics (with `V = -Φ`,
`S = {a | IsPureNash a}`) instantiate this structure. -/
structure FiniteLyapunovDescent {α : Type*} [Fintype α]
    (V : α → ℝ) (S : Set α) (step : α → α) : Prop where
  /-- The Lyapunov function never increases along `step`. -/
  nonincreasing : ∀ x, V (step x) ≤ V x
  /-- Outside the stable set `S`, the Lyapunov function drops strictly in one step. -/
  strict_decrease : ∀ x, x ∉ S → V (step x) < V x
  /-- Once inside the stable set `S`, the orbit remains in `S`. -/
  stable_invariant : Set.MapsTo step S S

namespace FiniteLyapunovDescent

variable {α : Type*} [Fintype α] {V : α → ℝ} {S : Set α} {step : α → α}

/-- The finite set of distinct Lyapunov values on `α`. -/
def values (V : α → ℝ) : Finset ℝ := by
  classical
  exact Finset.univ.image V

/-- `V` is antitone along every orbit. -/
theorem antitone_orbit (h : FiniteLyapunovDescent V S step) (x : α) :
    Antitone (fun n : ℕ => V (step^[n] x)) :=
  antitone_nat_of_succ_le fun n => by
    rw [iterate_succ_apply']
    exact h.nonincreasing (step^[n] x)

/-- Every fixed point of `step` lies in the stable set `S`. -/
theorem fixed_mem_stable (h : FiniteLyapunovDescent V S step) {x : α} (hx : step x = x) :
    x ∈ S := by
  by_contra hnot
  have hlt := h.strict_decrease x hnot
  rw [hx] at hlt
  exact lt_irrefl _ hlt

/-- Forward invariance of `S` persists across all future steps `m ≤ n`. -/
theorem stays_in_stable_after (h : FiniteLyapunovDescent V S step) {x : α} {m n : ℕ}
    (hm : step^[m] x ∈ S) (hmn : m ≤ n) : step^[n] x ∈ S := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction k with
  | zero => simpa using hm
  | succ k ih =>
    rw [← Nat.add_assoc, iterate_succ_apply']
    exact h.stable_invariant (ih (Nat.le_add_right m k))

/-- **Shared uniform finite-time entrance theorem:**
Every orbit enters the stable set `S` within at most `|image V| - 1` steps. -/
theorem reaches_stable_at_bound (h : FiniteLyapunovDescent V S step) (x : α) :
    step^[(values V).card - 1] x ∈ S := by
  classical
  let N := (values V).card - 1
  let val (n : ℕ) := V (step^[n] x)
  have hanti : Antitone val := h.antitone_orbit x
  change step^[N] x ∈ S
  by_contra hN
  have hdrop : ∀ i : ℕ, i ≤ N → val (i + 1) < val i := by
    intro i hi
    have hnot : step^[i] x ∉ S := fun hin => hN (h.stays_in_stable_after hin hi)
    simpa only [val, iterate_succ_apply'] using h.strict_decrease _ hnot
  let vals : Fin (N + 2) → values V := fun i =>
    ⟨val i, Finset.mem_image.mpr ⟨step^[i.val] x, Finset.mem_univ _, rfl⟩⟩
  have hstrict : StrictAnti (fun i : Fin (N + 2) => val i) := by
    intro i j hij
    have hij' : i.val < j.val := hij
    have hj := j.isLt
    exact (hanti (show i.val + 1 ≤ j.val by omega)).trans_lt (hdrop i (by omega))
  have hcard := Fintype.card_le_of_injective vals
    (fun _ _ heq => hstrict.injective (congrArg Subtype.val heq))
  simp only [Fintype.card_fin, Fintype.card_coe] at hcard
  dsimp [N] at hcard
  omega

/-- Every orbit stays in `S` for all times at or after `|image V| - 1`. -/
theorem stays_in_stable_from_bound (h : FiniteLyapunovDescent V S step) (x : α)
    {n : ℕ} (hn : (values V).card - 1 ≤ n) : step^[n] x ∈ S :=
  h.stays_in_stable_after (h.reaches_stable_at_bound x) hn

/-- Every periodic point of `step` lies in the stable set `S`. -/
theorem periodicPts_subset_stable (h : FiniteLyapunovDescent V S step) :
    periodicPts step ⊆ S := by
  intro x hx
  have hN := h.reaches_stable_at_bound
  have himage := (Unification.DissipationLyapunov.periodicPts_unique_invariantAttractor step).1.1
  have hiter : step^[(values V).card - 1] '' periodicPts step = periodicPts step :=
    (show IsFixedPt (Set.image step) (periodicPts step) from himage).image_iterate _
  rw [← hiter] at hx
  obtain ⟨y, _, rfl⟩ := hx
  exact hN y

end FiniteLyapunovDescent

/-- **Bridge instantiation 1 (`Unification.DissipationLyapunov`):**
Every `DissipationShedding` dynamics on cuts of a weighted star (`1 ≤ k`) instantiates
`FiniteLyapunovDescent` with `V = dissipation S` and `S = {f | Injective f}`. -/
theorem dissipationShedding_to_finiteLyapunovDescent {k : ℕ} {B : Type*}
    [Fintype B] [DecidableEq B] {S : Unification.WholeHyperbolic.WeightedStar k}
    {step : (Fin k → B) → (Fin k → B)} (hk : 1 ≤ k)
    (h : Unification.DissipationLyapunov.DissipationShedding S step) :
    FiniteLyapunovDescent (Unification.DissipationLyapunov.dissipation S)
      {f | Injective f} step where
  nonincreasing := h.nonincreasing
  strict_decrease := h.strict_decrease
  stable_invariant :=
    Unification.DissipationLyapunov.injective_cuts_forward_invariant hk h.nonincreasing

/-- **Bridge instantiation 2 (Potential games, Monderer & Shapley 1996):**
Every `PotentialImprovingStep` on a finite exact potential game instantiates
`FiniteLyapunovDescent` with `V = fun a => -P.Φ a` and `S = {a | P.game.IsPureNash a}`. -/
theorem potentialImproving_to_finiteLyapunovDescent {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] {P : ExactPotentialGame ι A}
    {step : (∀ j, A j) → (∀ j, A j)} (h : P.PotentialImprovingStep step) :
    FiniteLyapunovDescent (fun a => -P.Φ a) {a | P.game.IsPureNash a} step where
  nonincreasing a := neg_le_neg (h.nondecreasing a)
  strict_decrease a ha := neg_lt_neg (h.strict_increase a ha)
  stable_invariant := h.nash_invariant

/-- Corollary via the shared bridge: every potential-improving best-response dynamics on a finite
exact potential game reaches a pure Nash equilibrium in at most `|image (-Φ)| - 1` steps. -/
theorem potentialImproving_reaches_nash_at_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] {P : ExactPotentialGame ι A}
    {step : (∀ j, A j) → (∀ j, A j)} (h : P.PotentialImprovingStep step) (a : ∀ j, A j) :
    P.game.IsPureNash (step^[(FiniteLyapunovDescent.values (fun b => -P.Φ b)).card - 1] a) :=
  (potentialImproving_to_finiteLyapunovDescent h).reaches_stable_at_bound a

/-- Abstract continuous-time Lyapunov descent: a nonnegative differentiable scalar `V : ℝ → ℝ`
whose derivative `V'` is nonpositive everywhere and strictly negative wherever `V t > 0`. -/
structure ContinuousLyapunovDescent (V V' : ℝ → ℝ) : Prop where
  nonneg : ∀ t, 0 ≤ V t
  hasDeriv : ∀ t, HasDerivAt V (V' t) t
  deriv_nonpos : ∀ t, V' t ≤ 0
  strict_neg_of_pos : ∀ t, 0 < V t → V' t < 0

namespace ContinuousLyapunovDescent

theorem antitone {V V' : ℝ → ℝ} (h : ContinuousLyapunovDescent V V') : Antitone V :=
  antitone_of_hasDerivAt_nonpos h.hasDeriv h.deriv_nonpos

/-- Once `V` reaches `0` at time `t₀`, it stays at `0` for all `t ≥ t₀`. -/
theorem zero_after {V V' : ℝ → ℝ} (h : ContinuousLyapunovDescent V V') {t₀ t : ℝ}
    (h0 : V t₀ = 0) (hle : t₀ ≤ t) : V t = 0 :=
  le_antisymm ((h.antitone hle).trans_eq h0) (h.nonneg t)

end ContinuousLyapunovDescent

/-- **Continuous bridge instantiation 1 (Replicator ESS):**
Along any interior replicator trajectory `traj` for an interior ESS `x*`, the relative entropy
`V(t) = D_KL(x* ‖ x(t))` satisfies `ContinuousLyapunovDescent`. -/
theorem interior_ess_to_continuousLyapunovDescent {A : Type*} [Fintype A]
    {G : SymmetricGame A} (traj : ReplicatorTrajectory G)
    {xStar : MixedStrategy A} (hint : xStar.IsInterior) (hess : IsESS G xStar) :
    ContinuousLyapunovDescent
      (fun t => klDiv xStar (traj.x t))
      (fun t => -(G.expectedPayoff xStar (traj.x t) - G.expectedPayoff (traj.x t) (traj.x t))) where
  nonneg t := klDiv_nonneg fun i h0 => absurd h0 (traj.interior t i).ne'
  hasDeriv t := klDiv_hasDerivAt_replicator traj xStar t
  deriv_nonpos t := (interior_ess_klDiv_deriv_neg traj hint hess t).2.1
  strict_neg_of_pos t hpos := by
    have hne : traj.x t ≠ xStar := by
      intro hEq
      have h0 : klDiv xStar (traj.x t) = 0 :=
        (klDiv_eq_zero_iff fun i h0 => absurd h0 (traj.interior t i).ne').mpr hEq.symm
      linarith
    exact (interior_ess_klDiv_deriv_neg traj hint hess t).2.2 hne

/-- **Continuous bridge instantiation 2 (`Unification.Synchrony.CoupledPair`):**
For two diffusively coupled conservative systems `S : CoupledPair E`, the squared synchrony error
`V(t) = ‖S.err t‖²` satisfies `ContinuousLyapunovDescent`. -/
theorem coupledPair_to_continuousLyapunovDescent {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (S : Unification.Synchrony.CoupledPair E) :
    ContinuousLyapunovDescent
      (fun t => ‖S.err t‖ ^ 2)
      (fun t => -(4 * S.κ) * ‖S.err t‖ ^ 2) where
  nonneg _ := sq_nonneg _
  hasDeriv t := S.errSq_hasDerivAt t
  deriv_nonpos t := by nlinarith [S.hκ, sq_nonneg ‖S.err t‖]
  strict_neg_of_pos t hpos := by nlinarith [S.hκ]

end StabilityBridge

/-! ### Section 7: One-Dimensional Replicator-Type Flows and Discrete Maps -/

section OneDimReplicator

open Filter Topology

/-- Logistic vector field `r · x · (1 - x)`. -/
def logisticRate (r x : ℝ) : ℝ := r * x * (1 - x)

/-- For `r ≠ 0`, the logistic vector field vanishes if and only if `x = 0` or `x = 1`. -/
theorem logisticRate_eq_zero_iff {r : ℝ} (hr : r ≠ 0) (x : ℝ) :
    logisticRate r x = 0 ↔ x = 0 ∨ x = 1 := by
  unfold logisticRate
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h1 | h1
    · exact Or.inl ((mul_eq_zero.mp h1).resolve_left hr)
    · exact Or.inr (by linarith)
  · rintro (rfl | rfl) <;> ring

/-- Linearization of the logistic vector field at its rest points: derivative `r` at `0`
and `-r` at `1`. -/
theorem logisticRate_linearization (r : ℝ) :
    HasDerivAt (logisticRate r) r 0 ∧ HasDerivAt (logisticRate r) (-r) 1 := by
  have h : ∀ x, HasDerivAt (logisticRate r) (r * (1 - x) + r * x * (-1)) x := by
    intro x
    have := ((hasDerivAt_id' x).const_mul r).mul ((hasDerivAt_id' x).const_sub 1)
    unfold logisticRate
    convert this using 1
    ring
  exact ⟨by simpa using h 0, by simpa using h 1⟩

/-- Uniqueness of exponential decay: every differentiable solution of `f'(t) = -δ · f(t)`
satisfies `f(t) = f(0) · exp (-δ · t)`. -/
theorem exp_decay_unique {δ : ℝ} {f : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (-δ * f t) t) (t : ℝ) :
    f t = f 0 * Real.exp (-δ * t) := by
  let F : ℝ → ℝ := fun s => f s * Real.exp (δ * s)
  have hF : ∀ s, HasDerivAt F 0 s := by
    intro s
    have he : HasDerivAt (fun u => Real.exp (δ * u)) (Real.exp (δ * s) * δ) s := by
      simpa using ((hasDerivAt_id s).const_mul δ).exp
    convert (hf s).mul he using 1
    ring
  have hc := is_const_of_deriv_eq_zero (fun s => (hF s).differentiableAt)
    (fun s => (hF s).deriv) t 0
  simp only [F, mul_zero, Real.exp_zero, mul_one] at hc
  rw [← hc, mul_assoc, ← Real.exp_add]
  simp

/-- Cubic one-dimensional majority / replicator-type map `x ↦ x + D · x · (1 - x) · (2x - 1)`. -/
def cubicStep (D x : ℝ) : ℝ := x + D * x * (1 - x) * (2 * x - 1)

/-- For `D ≠ 0`, the fixed points of `cubicStep D` are exactly `0`, `1/2`, and `1`. -/
theorem cubicStep_fixed_iff {D : ℝ} (hD : D ≠ 0) (x : ℝ) :
    cubicStep D x = x ↔ x = 0 ∨ x = 1 / 2 ∨ x = 1 := by
  unfold cubicStep
  constructor
  · intro h
    have h' : D * (x * ((1 - x) * (2 * x - 1))) = 0 := by linarith
    rcases mul_eq_zero.mp h' with h0 | h0
    · exact absurd h0 hD
    rcases mul_eq_zero.mp h0 with h1 | h1
    · exact Or.inl h1
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact Or.inr (Or.inr (by linarith))
    · exact Or.inr (Or.inl (by linarith))
  · rintro (rfl | rfl | rfl) <;> ring

/-- Derivative of `cubicStep D`: `1 + D * (-6 x² + 6 x - 1)`. -/
theorem cubicStep_hasDerivAt (D x : ℝ) :
    HasDerivAt (cubicStep D) (1 + D * (-6 * x ^ 2 + 6 * x - 1)) x := by
  have e : cubicStep D = fun u => u + D * (-2 * u ^ 3 + 3 * u ^ 2 - u) := by
    funext u; unfold cubicStep; ring
  rw [e]
  have h := ((((hasDerivAt_pow 3 x).const_mul (-2)).add ((hasDerivAt_pow 2 x).const_mul 3)).sub
    (hasDerivAt_id x)).const_mul D
  convert (hasDerivAt_id x).add h using 1
  · funext u; simp
  · simp; ring_nf; simp

/-- Reflection symmetry `cubicStep D (1 - x) = 1 - cubicStep D x`. -/
theorem cubicStep_symm (D x : ℝ) : cubicStep D (1 - x) = 1 - cubicStep D x := by
  unfold cubicStep; ring

private lemma cubicStep_iterate_symm (D x₀ : ℝ) (k : ℕ) :
    (cubicStep D)^[k] (1 - x₀) = 1 - (cubicStep D)^[k] x₀ := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, cubicStep_symm]

private lemma cubicStep_upper {D x : ℝ} (hD0 : 0 < D) (hD1 : D ≤ 1)
    (hx : 1 / 2 < x) (hx1 : x ≤ 1) :
    x ≤ cubicStep D x ∧ cubicStep D x ≤ 1 := by
  unfold cubicStep
  have h1 : 0 ≤ 1 - x := by linarith
  have h2 : 0 < 2 * x - 1 := by linarith
  constructor
  · have : 0 ≤ D * x * (1 - x) * (2 * x - 1) := by positivity
    linarith
  · have h3 : D * (x * (2 * x - 1)) ≤ 1 := by
      have : x * (2 * x - 1) ≤ 1 := by nlinarith
      calc D * (x * (2 * x - 1)) ≤ 1 * 1 :=
            mul_le_mul hD1 this (by positivity) zero_le_one
        _ = 1 := by ring
    nlinarith [mul_nonneg h1 (sub_nonneg.mpr h3)]

/-- For `0 < D ≤ 1`, every orbit of `cubicStep D` starting in `(1/2, 1]` is monotone and
converges to `1`. -/
theorem cubicStep_tendsto_one {D x₀ : ℝ} (hD0 : 0 < D) (hD1 : D ≤ 1)
    (hx : 1 / 2 < x₀) (hx1 : x₀ ≤ 1) :
    Monotone (fun k => (cubicStep D)^[k] x₀) ∧
      Tendsto (fun k => (cubicStep D)^[k] x₀) atTop (𝓝 1) := by
  have hmem : ∀ k, 1 / 2 < (cubicStep D)^[k] x₀ ∧ (cubicStep D)^[k] x₀ ≤ 1 := by
    intro k
    induction k with
    | zero => exact ⟨hx, hx1⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have := cubicStep_upper hD0 hD1 ih.1 ih.2
      exact ⟨lt_of_lt_of_le ih.1 this.1, this.2⟩
  have hmono : Monotone (fun k => (cubicStep D)^[k] x₀) :=
    monotone_nat_of_le_succ fun k => by
      rw [Function.iterate_succ_apply']
      exact (cubicStep_upper hD0 hD1 (hmem k).1 (hmem k).2).1
  have hbdd : BddAbove (Set.range fun k => (cubicStep D)^[k] x₀) :=
    ⟨1, by rintro _ ⟨k, rfl⟩; exact (hmem k).2⟩
  have hlim := tendsto_atTop_ciSup hmono hbdd
  set L := ⨆ k, (cubicStep D)^[k] x₀
  have hL1 : L ≤ 1 := ciSup_le fun k => (hmem k).2
  have hL0 : x₀ ≤ L := le_ciSup hbdd 0
  have hcont : Continuous (cubicStep D) := by unfold cubicStep; fun_prop
  have h1 : Tendsto (fun k => (cubicStep D)^[k + 1] x₀) atTop (𝓝 L) :=
    hlim.comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun k => (cubicStep D)^[k + 1] x₀) atTop (𝓝 (cubicStep D L)) := by
    have hcomp := (hcont.tendsto L).comp hlim
    exact hcomp.congr fun k => (Function.iterate_succ_apply' (cubicStep D) k x₀).symm
  have hfix : cubicStep D L = L := tendsto_nhds_unique h2 h1
  refine ⟨hmono, ?_⟩
  rcases (cubicStep_fixed_iff hD0.ne' L).mp hfix with h | h | h
  · linarith
  · linarith
  · rw [← h]; exact hlim

/-- For `0 < D ≤ 1`, every orbit of `cubicStep D` starting in `[0, 1/2)` converges to `0`. -/
theorem cubicStep_tendsto_zero {D x₀ : ℝ} (hD0 : 0 < D) (hD1 : D ≤ 1)
    (hx0 : 0 ≤ x₀) (hx : x₀ < 1 / 2) :
    Tendsto (fun k => (cubicStep D)^[k] x₀) atTop (𝓝 0) := by
  have h := (cubicStep_tendsto_one hD0 hD1 (x₀ := 1 - x₀) (by linarith) (by linarith)).2
  have e : (fun k => (cubicStep D)^[k] x₀) = fun k => 1 - (cubicStep D)^[k] (1 - x₀) := by
    funext k; rw [cubicStep_iterate_symm]; ring
  rw [e]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h

/-- For `D > 0`, `1/2` is strictly repelling on `(0, 1)`: one step moves any `x ∈ (0, 1) \ {1/2}`
strictly farther from `1/2`. -/
theorem cubicStep_repels_half {D x : ℝ} (hD0 : 0 < D) (hx0 : 0 < x) (hx1 : x < 1)
    (hx : x ≠ 1 / 2) : |x - 1 / 2| < |cubicStep D x - 1 / 2| := by
  have e : cubicStep D x - 1 / 2 = (x - 1 / 2) * (1 + 2 * D * x * (1 - x)) := by
    unfold cubicStep; ring
  have hk : 1 < 1 + 2 * D * x * (1 - x) := by
    have : 0 < 1 - x := by linarith
    have : 0 < 2 * D * x * (1 - x) := by positivity
    linarith
  have hd : 0 < |x - 1 / 2| := abs_pos.mpr (sub_ne_zero.mpr hx)
  rw [e, abs_mul, abs_of_pos (show 0 < 1 + 2 * D * x * (1 - x) by linarith)]
  nlinarith

end OneDimReplicator

end

end Games.Replicator

#print axioms Games.Replicator.replicatorRHS_sum_zero
#print axioms Games.Replicator.klDiv_hasDerivAt_replicator
#print axioms Games.Replicator.ess_invasion_barrier
#print axioms Games.Replicator.interior_ess_strict_global
#print axioms Games.Replicator.interior_ess_klDiv_deriv_neg
#print axioms Games.Replicator.interior_ess_klDiv_antitone
#print axioms Games.Replicator.rowPayoff_pos_of_pos
#print axioms Games.Replicator.expectedPayoff_pos_of_pos
#print axioms Games.Replicator.discreteReplicatorStep_absCont
#print axioms Games.Replicator.discrete_replicator_symmetric_fitness_increase
#print axioms Games.Replicator.discrete_replicator_strict_increase_of_ne
#print axioms Games.Replicator.ExactPotentialGame.unilateral_gain_iff
#print axioms Games.Replicator.ExactPotentialGame.isPureNash_of_isMax
#print axioms Games.Replicator.ExactPotentialGame.exists_pure_nash
#print axioms Games.Replicator.ExactPotentialGame.exists_improvingStep
#print axioms Games.Replicator.symmetric_potential_hasDerivAt_replicator
#print axioms Games.Replicator.symmetric_potential_monotone_replicator
#print axioms Games.Replicator.FiniteLyapunovDescent.antitone_orbit
#print axioms Games.Replicator.FiniteLyapunovDescent.fixed_mem_stable
#print axioms Games.Replicator.FiniteLyapunovDescent.stays_in_stable_after
#print axioms Games.Replicator.FiniteLyapunovDescent.reaches_stable_at_bound
#print axioms Games.Replicator.FiniteLyapunovDescent.stays_in_stable_from_bound
#print axioms Games.Replicator.FiniteLyapunovDescent.periodicPts_subset_stable
#print axioms Games.Replicator.dissipationShedding_to_finiteLyapunovDescent
#print axioms Games.Replicator.potentialImproving_to_finiteLyapunovDescent
#print axioms Games.Replicator.potentialImproving_reaches_nash_at_bound
#print axioms Games.Replicator.ContinuousLyapunovDescent.antitone
#print axioms Games.Replicator.ContinuousLyapunovDescent.zero_after
#print axioms Games.Replicator.interior_ess_to_continuousLyapunovDescent
#print axioms Games.Replicator.coupledPair_to_continuousLyapunovDescent
#print axioms Games.Replicator.logisticRate_eq_zero_iff
#print axioms Games.Replicator.logisticRate_linearization
#print axioms Games.Replicator.exp_decay_unique
#print axioms Games.Replicator.cubicStep_fixed_iff
#print axioms Games.Replicator.cubicStep_hasDerivAt
#print axioms Games.Replicator.cubicStep_symm
#print axioms Games.Replicator.cubicStep_tendsto_one
#print axioms Games.Replicator.cubicStep_tendsto_zero
#print axioms Games.Replicator.cubicStep_repels_half
