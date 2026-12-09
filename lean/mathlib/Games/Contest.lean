/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Unification.Anthro.Price

/-!
# Contest Success Functions and Symmetric Tullock Contests

General mathematical properties of power-law contest success functions and symmetric `n`-player
Tullock lottery contests (Tullock 1980).

## Main results

1. **Weighted power-law contest share** (`contestShare`, `contestShare_total`,
   `contest_cov_nonneg`):
   the quantity `R · x g ^ a / ∑ h, Q h · x h ^ a` has `Q`-weighted mean exactly `R`
   (`wMean G Q (contestShare G Q R a x) = R`) and covaries nonnegatively with `x` whenever
   `R ≥ 0`, `a ≥ 0`, and `x ≥ 0` (by weighted Chebyshev). The shares themselves sum to `R` only
   for unit weights `Q = 1` (see `tullock_prize_exhausted`).
2. **Symmetric Tullock lottery contest** (`tullockPayoff`, `tullockNashEffort`, `tullock_nash`,
   `tullock_nash_unique`, `tullock_nash_payoff`):
   for `n ≥ 2` players and prize `V > 0`, `e* = (n - 1) V / n²` is the unique symmetric Nash
   equilibrium effort, yielding equilibrium payoff `V / n²` and total expenditure
   `n · e* = ((n - 1) / n) V` (strictly increasing in `n` and tending to `V`).
3. **Reduction of Tullock payoff to contest share** (`tullockPayoff_eq_contestShare`,
   `tullock_prize_exhausted`):
   the Tullock lottery payoff is the exponent-`1`, unit-weight `contestShare` minus own effort,
   and total gross winnings equal the prize `V`.
-/

namespace Games.Contest

open Finset Filter Topology Unification.Anthro.Price

noncomputable section

section ContestShare

variable {γ : Type*}

/-- Power-law contest share `R · x g ^ a / ∑ h, Q h · x h ^ a`. Only its `Q`-weighted mean is
fixed (`contestShare_total`); with `Q = 1` the shares sum to `R`. -/
def contestShare (G : Finset γ) (Q : γ → ℝ) (R a : ℝ) (x : γ → ℝ) (g : γ) : ℝ :=
  R * x g ^ a / ∑ h ∈ G, Q h * x h ^ a

/-- The `Q`-weighted mean of the contest shares is `R`. -/
theorem contestShare_total (G : Finset γ) (Q : γ → ℝ) (R a : ℝ) (x : γ → ℝ)
    (hS : ∑ h ∈ G, Q h * x h ^ a ≠ 0) :
    wMean G Q (contestShare G Q R a x) = R := by
  unfold wMean contestShare
  simp_rw [mul_div_assoc', ← sum_div]
  rw [div_eq_iff hS, mul_sum]
  exact sum_congr rfl fun g _ => by ring

/-- Nonnegative covariance of a power-law contest share with effort `x`: when `R ≥ 0`, `a ≥ 0`,
`x ≥ 0` on `G`, and the denominator is positive, `Cov(contestShare, x) ≥ 0`. -/
theorem contest_cov_nonneg {G : Finset γ} {Q : γ → ℝ}
    (hQ : ∑ g ∈ G, Q g = 1) (hQ0 : ∀ g ∈ G, 0 ≤ Q g) {R a : ℝ}
    (hR : 0 ≤ R) (ha : 0 ≤ a) (x : γ → ℝ) (hx : ∀ g ∈ G, 0 ≤ x g)
    (hS : 0 < ∑ h ∈ G, Q h * x h ^ a) :
    0 ≤ wCov G Q (contestShare G Q R a x) x := by
  have hmono : MonotoneOn (fun t : ℝ => R * t ^ a / ∑ h ∈ G, Q h * x h ^ a) (Set.Ici 0) := by
    intro u hu v _ huv
    apply div_le_div_of_nonneg_right _ hS.le
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hu huv ha) hR
  exact wCov_comp_monotoneOn_nonneg hQ hQ0 hmono x hx

end ContestShare

section Tullock

/-- Payoff in a lottery contest from effort `x` against aggregate rival effort `S` for prize `V`:
`V · x / (x + S) - x`. -/
def tullockPayoff (V x S : ℝ) : ℝ :=
  V * x / (x + S) - x

/-- Symmetric equilibrium effort in an `n`-player Tullock lottery contest: `(n - 1) V / n²`. -/
def tullockNashEffort (V : ℝ) (n : ℕ) : ℝ :=
  (n - 1) * V / n ^ 2

/-- Symmetric Nash equilibrium: for `n ≥ 2` and `V > 0`, no unilateral effort `x ≥ 0` improves
on `tullockNashEffort V n` when the other `n - 1` players each choose `tullockNashEffort V n`. -/
theorem tullock_nash {V : ℝ} (hV : 0 < V) {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    tullockPayoff V x ((n - 1 : ℝ) * tullockNashEffort V n) ≤
      tullockPayoff V (tullockNashEffort V n) ((n - 1 : ℝ) * tullockNashEffort V n) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : (0 : ℝ) < n - 1 := by linarith
  have hS : 0 < (n - 1 : ℝ) * tullockNashEffort V n := by unfold tullockNashEffort; positivity
  have hy : 0 < x + (n - 1 : ℝ) * tullockNashEffort V n := by linarith
  have hstar : 0 < tullockNashEffort V n + (n - 1 : ℝ) * tullockNashEffort V n := by
    unfold tullockNashEffort; positivity
  have key : tullockPayoff V (tullockNashEffort V n) ((n - 1 : ℝ) * tullockNashEffort V n) -
      tullockPayoff V x ((n - 1 : ℝ) * tullockNashEffort V n) =
      (x + (n - 1 : ℝ) * tullockNashEffort V n - (n - 1) * V / n) ^ 2 /
        (x + (n - 1 : ℝ) * tullockNashEffort V n) := by
    unfold tullockPayoff
    unfold tullockNashEffort at hy hstar ⊢
    have h1 := hy.ne'
    have h2 := hstar.ne'
    field_simp
    ring
  have hnn : 0 ≤ (x + (n - 1 : ℝ) * tullockNashEffort V n - (n - 1) * V / n) ^ 2 /
      (x + (n - 1 : ℝ) * tullockNashEffort V n) := div_nonneg (sq_nonneg _) hy.le
  linarith

/-- Uniqueness of the symmetric Nash equilibrium in the `n`-player Tullock lottery contest. -/
theorem tullock_nash_unique {V : ℝ} (hV : 0 < V) {n : ℕ} (hn : 2 ≤ n) {e : ℝ} (he : 0 ≤ e)
    (hnash : ∀ x, 0 ≤ x →
      tullockPayoff V x ((n - 1 : ℝ) * e) ≤ tullockPayoff V e ((n - 1 : ℝ) * e)) :
    e = tullockNashEffort V n := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rcases eq_or_lt_of_le he with h0 | hpos
  · subst h0
    have h := hnash (V / 2) (by positivity)
    unfold tullockPayoff at h
    simp only [mul_zero, add_zero, zero_div, sub_zero] at h
    rw [mul_div_assoc, div_self (by positivity : V / 2 ≠ 0)] at h
    linarith
  · set S := (n - 1 : ℝ) * e with hS
    have hSpos : 0 < S := mul_pos (by linarith) hpos
    have hne : e + S ≠ 0 := by linarith
    have hf : HasDerivAt (fun x => tullockPayoff V x S) (V * S / (e + S) ^ 2 - 1) e := by
      have h1 := ((hasDerivAt_id' e).const_mul V).div ((hasDerivAt_id' e).add_const S) hne
      have h2 := h1.sub (hasDerivAt_id' e)
      exact h2.congr_deriv (by field_simp; ring)
    have hloc : IsLocalMax (fun x => tullockPayoff V x S) e := by
      filter_upwards [Ioi_mem_nhds hpos] with x hx
      exact hnash x (le_of_lt hx)
    have hfoc := hloc.hasDerivAt_eq_zero hf
    have hkey : V * S = (e + S) ^ 2 := by
      have : V * S / (e + S) ^ 2 = 1 := by linarith
      rw [div_eq_one_iff_eq (pow_ne_zero 2 hne)] at this
      exact this
    have hsum : e + S = n * e := by rw [hS]; ring
    rw [hsum, hS] at hkey
    unfold tullockNashEffort
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    rw [eq_div_iff (pow_ne_zero 2 hn0)]
    have : e * (n ^ 2 * e) = e * ((n - 1) * V) := by linear_combination -hkey
    have := mul_left_cancel₀ hpos.ne' this
    linarith

/-- Equilibrium net payoff per player at the symmetric Tullock Nash equilibrium is `V / n²`. -/
theorem tullock_nash_payoff (V : ℝ) {n : ℕ} (hn : 2 ≤ n) (hV : 0 < V) :
    tullockPayoff V (tullockNashEffort V n) ((n - 1 : ℝ) * tullockNashEffort V n) = V / n ^ 2 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hstar : 0 < tullockNashEffort V n + (n - 1 : ℝ) * tullockNashEffort V n := by
    unfold tullockNashEffort
    have : (0 : ℝ) < n - 1 := by linarith
    positivity
  unfold tullockPayoff
  unfold tullockNashEffort at hstar ⊢
  have : (n : ℝ) ≠ 0 := by positivity
  have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hden : (n - 1 : ℝ) * V / n ^ 2 + (n - 1) * ((n - 1) * V / n ^ 2) = (n - 1) * V / n := by
    field_simp; ring
  rw [hden]
  have hV' : V ≠ 0 := hV.ne'
  field_simp
  ring

/-- Aggregate equilibrium effort across `n ≥ 1` players: `n · e* = ((n - 1) / n) V`. -/
theorem tullock_total_effort (V : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    n * tullockNashEffort V n = (n - 1) / n * V := by
  have : (0 : ℝ) < n := by exact_mod_cast hn
  unfold tullockNashEffort
  field_simp

/-- Aggregate equilibrium effort increases strictly with `n ≥ 1` for `V > 0`. -/
theorem tullock_total_effort_strictMono {V : ℝ} (hV : 0 < V) {n m : ℕ}
    (hn : 1 ≤ n) (hnm : n < m) :
    ((n : ℝ) - 1) / n * V < ((m : ℝ) - 1) / m * V := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnm' : (n : ℝ) < m := by exact_mod_cast hnm
  have hm0 : (0 : ℝ) < m := by linarith
  apply mul_lt_mul_of_pos_right _ hV
  rw [div_lt_div_iff₀ (by linarith) hm0]
  nlinarith

/-- Aggregate equilibrium effort `(n - 1) V / n` tends to the prize value `V` as `n → ∞`. -/
theorem tullock_total_effort_tendsto (V : ℝ) :
    Tendsto (fun n : ℕ => ((n : ℝ) - 1) / n * V) atTop (𝓝 V) := by
  have h : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
  have h' : Tendsto (fun n : ℕ => ((((n + 1 : ℕ) : ℝ) - 1) / ((n + 1 : ℕ) : ℝ)) * V) atTop
      (𝓝 V) := by
    have : ∀ n : ℕ, (((n + 1 : ℕ) : ℝ) - 1) / ((n + 1 : ℕ) : ℝ) = 1 - 1 / ((n : ℝ) + 1) := by
      intro n; push_cast; field_simp
    simp_rw [this]
    simpa using h.mul_const V
  exact (tendsto_add_atTop_iff_nat 1).1 h'

/-- The Tullock lottery payoff equals the unit-weight, exponent-`1` `contestShare` minus
own effort. -/
theorem tullockPayoff_eq_contestShare {γ : Type*} [DecidableEq γ]
    (G : Finset γ) (V : ℝ) (x : γ → ℝ) {g : γ} (hg : g ∈ G) :
    tullockPayoff V (x g) (∑ h ∈ G.erase g, x h) =
      contestShare G (fun _ => 1) V 1 x g - x g := by
  unfold tullockPayoff contestShare
  simp only [Real.rpow_one, one_mul]
  rw [add_sum_erase G x hg]

/-- Gross winnings in a Tullock lottery contest with nonzero total effort sum to the prize `V`. -/
theorem tullock_prize_exhausted {γ : Type*} [DecidableEq γ]
    (G : Finset γ) (V : ℝ) (x : γ → ℝ) (hS : ∑ h ∈ G, x h ≠ 0) :
    ∑ g ∈ G, (tullockPayoff V (x g) (∑ h ∈ G.erase g, x h) + x g) = V := by
  have htot := contestShare_total G (fun _ => 1) V 1 x
    (by simpa only [Real.rpow_one, one_mul] using hS)
  have hsum : ∑ g ∈ G, (tullockPayoff V (x g) (∑ h ∈ G.erase g, x h) + x g) =
      ∑ g ∈ G, (fun _ => (1 : ℝ)) g * contestShare G (fun _ => 1) V 1 x g := by
    refine sum_congr rfl fun g hg => ?_
    rw [tullockPayoff_eq_contestShare G V x hg]
    ring
  rw [hsum]
  exact htot

end Tullock

end

end Games.Contest

#print axioms Games.Contest.contestShare_total
#print axioms Games.Contest.contest_cov_nonneg
#print axioms Games.Contest.tullock_nash
#print axioms Games.Contest.tullock_nash_unique
#print axioms Games.Contest.tullock_nash_payoff
#print axioms Games.Contest.tullock_total_effort
#print axioms Games.Contest.tullock_total_effort_strictMono
#print axioms Games.Contest.tullock_total_effort_tendsto
#print axioms Games.Contest.tullockPayoff_eq_contestShare
#print axioms Games.Contest.tullock_prize_exhausted
