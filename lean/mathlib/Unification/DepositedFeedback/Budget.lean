import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Discrete squared-amplitude accounting for a passive mode model. A supplied
budget is expressed in the same units as the state energy. Connecting these units
to physical work and elapsed time is a separate constitutive assumption. -/
namespace Unification.DepositedBudget

open scoped BigOperators

/-- Squared norm in a resolved orthonormal mode basis. -/
noncomputable def modeEnergy {N : ℕ} (a : Fin N → ℝ) : ℝ := ∑ i, (a i)^2

theorem energy_of_resolved_modes {N : ℕ} (a : Fin N → ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) (h : ∀ i, ε ≤ |a i|) : (N : ℝ) * ε^2 ≤ modeEnergy a := by
  have hi (i : Fin N) : ε^2 ≤ (a i)^2 := by
    simpa using pow_le_pow_left₀ hε (h i) 2
  simpa [modeEnergy] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)

/-- In each time interval the retained energy is at most the stated fraction of
the old energy, plus all the supplied work. This also permits additional loss. -/
theorem finite_passive_balance (T : ℕ) (energy supplied : ℕ → ℝ) (retained : ℝ)
    (hstep : ∀ t, energy (t+1) ≤ retained * energy t + supplied t) :
    (1-retained) * (∑ t ∈ Finset.range T, energy t) + energy T ≤
      energy 0 + ∑ t ∈ Finset.range T, supplied t := by
  induction T with
  | zero => simp
  | succ T ih =>
    simp only [Finset.sum_range_succ]
    nlinarith [hstep T]

/-- A finite store and a fixed work budget bound how many above-threshold modes
can be sustained for how many intervals. The same external budget can be used
for both arms of an intervention, irrespective of how they route it. -/
theorem resolved_mode_time_budget {N T : ℕ} (modes : ℕ → Fin N → ℝ)
    (supplied : ℕ → ℝ) {retained ε budget : ℝ} (hr : retained ≤ 1) (hε : 0 ≤ ε)
    (hstep : ∀ t, modeEnergy (modes (t+1)) ≤ retained * modeEnergy (modes t) + supplied t)
    (hbudget : ∑ t ∈ Finset.range T, supplied t ≤ budget)
    (hvisible : ∀ t < T, ∀ i, ε ≤ |modes t i|) :
    (1-retained) * (T : ℝ) * (N : ℝ) * ε^2 + modeEnergy (modes T) ≤
      modeEnergy (modes 0) + budget := by
  have hs : (T : ℝ) * ((N : ℝ) * ε^2) ≤ ∑ t ∈ Finset.range T, modeEnergy (modes t) := by
    simpa using Finset.sum_le_sum (s := Finset.range T) (fun t ht =>
      energy_of_resolved_modes (modes t) hε (hvisible t (Finset.mem_range.mp ht)))
  have hl := mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hr)
  have hb := finite_passive_balance T (fun t => modeEnergy (modes t)) supplied retained hstep
  nlinarith

end Unification.DepositedBudget
