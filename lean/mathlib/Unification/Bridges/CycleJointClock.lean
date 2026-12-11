import Unification.CycleClock
import Unification.PrimePeriodClocks

/-!
# Tick counts for a joint residue clock

Advancing every residue by one returns to the starting phase once per least common
multiple of the selected periods. Counting the initial visit gives one extra tick.

The displacement after each iterate is `PrimePeriodClocks.diagonalClock`. Its first
joint return identifies the period in `CycleClock.ticks_linear`, even when some
periods share factors or the selection is empty.
-/

namespace Unification.Bridges.CycleJointClock

open Function PrimePeriodClocks

variable {ι : Type*} (s : Finset ι) (p : ι → ℕ)

/-- Advance each selected residue by one. -/
def step (x : PhaseTorus s p) : PhaseTorus s p := fun i => x i + 1

private theorem iterate_step (x : PhaseTorus s p) (t : ℕ) :
    (step s p)^[t] x = x + diagonalClock s p t := by
  induction t with
  | zero =>
    funext i
    simp [diagonalClock]
  | succ t ih =>
    rw [iterate_succ_apply', ih]
    funext i
    simp [step, diagonalClock, add_assoc]

/-- For positive selected periods and any initial phase `x` (zero by default), the cycle
period is their least common multiple. Through time `t` the orbit visits `x` exactly
`t / s.lcm p + 1` times, counting time zero. -/
theorem period_and_ticks (hpos : ∀ i ∈ s, 0 < p i) (x : PhaseTorus s p := 0) :
    let _ : ∀ i : s, NeZero (p i.val) := fun i => ⟨(hpos i.val i.property).ne'⟩
    CycleClock.period (step s p) x = s.lcm p ∧
      ∀ t, CycleClock.ticks (step s p) x t = t / s.lcm p + 1 := by
  classical
  intro inst
  have returns (t : ℕ) : IsPeriodicPt (step s p) t x ↔ diagonalClock s p t = 0 := by
    change (step s p)^[t] x = x ↔ _
    rw [iterate_step]
    simp
  obtain ⟨hposL, hzero, hearly⟩ := first_joint_return s p hpos
  have hreturn := (returns _).2 (funext hzero)
  have hentry : CycleClock.entry (step s p) x = 0 := by
    unfold CycleClock.entry
    exact (Nat.find_eq_zero _).2 (mk_mem_periodicPts hposL hreturn)
  have hperiod : CycleClock.period (step s p) x = s.lcm p := by
    simp only [CycleClock.period, CycleClock.basePoint, hentry, iterate_zero_apply]
    refine le_antisymm (hreturn.minimalPeriod_le hposL) (le_of_not_gt fun hlt => ?_)
    obtain ⟨i, hi⟩ := hearly _ (hreturn.minimalPeriod_pos hposL) hlt
    exact hi (congrFun ((returns _).1 (isPeriodicPt_minimalPeriod _ _)) i)
  refine ⟨hperiod, fun t => ?_⟩
  rw [CycleClock.ticks_linear _ _ (by simp [hentry]), hentry, Nat.sub_zero, hperiod]

#print axioms period_and_ticks

end Unification.Bridges.CycleJointClock
