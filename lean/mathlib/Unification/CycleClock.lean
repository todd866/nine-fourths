import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# Cycle clock

An orbit of a finite self-map eventually reaches a periodic point, possibly a
fixed point. The tick count counts visits to the first point on that cycle.
Mathlib's `Function.isPeriodicPt_iff_minimalPeriod_dvd` gives the return
offsets and `Function.minimalPeriod_prodMap` gives the corresponding product
period. This module counts visits after entry, gives the simultaneous visits
after a shared tick, and derives the limiting ratio of the two counts.
-/

namespace CycleClock

open Filter Function
open scoped Topology

variable {C : Type*} [Finite C] (h : C → C) (c : C)

/-- Every orbit of a finite code reaches a periodic point. -/
theorem eventually_periodic : ∃ n₀ : ℕ, h^[n₀] c ∈ periodicPts h := by
  obtain ⟨i, j, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => h^[n] c)
  obtain ⟨m, n, hlt, hmn⟩ : ∃ m n : ℕ, m < n ∧ h^[m] c = h^[n] c := by
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact ⟨i, j, hij, heq⟩
    · exact ⟨j, i, hji, heq.symm⟩
  refine ⟨m, mk_mem_periodicPts (n := n - m) (Nat.sub_pos_of_lt hlt) ?_⟩
  change h^[n - m] (h^[m] c) = h^[m] c
  rwa [← iterate_add_apply, Nat.sub_add_cancel hlt.le, eq_comm]

/-- The first step at which the orbit lies on its cycle. -/
noncomputable def entry : ℕ := by
  classical
  exact Nat.find (eventually_periodic h c)

/-- The first point of the orbit on its cycle. -/
noncomputable def basePoint : C :=
  h^[entry h c] c

/-- The least positive return time of the cycle's base point. -/
noncomputable def period : ℕ :=
  minimalPeriod h (basePoint h c)

theorem period_pos : 0 < period h c := by
  classical
  exact minimalPeriod_pos_of_mem_periodicPts (Nat.find_spec (eventually_periodic h c))

/-- Count visits to the cycle's base point through step `n`, including the visit at entry. -/
noncomputable def ticks (n : ℕ) : ℕ := by
  classical
  exact ((Finset.range (n + 1)).filter fun i => h^[i] c = basePoint h c).card

theorem ticks_monotone : Monotone (ticks h c) := by
  classical
  intro m n hmn
  apply Finset.card_le_card
  exact Finset.filter_subset_filter _ (Finset.range_mono (Nat.succ_le_succ hmn))

/-- The orbit visits its base point exactly at multiples of the period after entry. -/
theorem returns_iff {n : ℕ} :
    h^[n] c = basePoint h c ↔ entry h c ≤ n ∧ period h c ∣ n - entry h c := by
  classical
  have afterEntry (hn : entry h c ≤ n) :
      h^[n] c = basePoint h c ↔ period h c ∣ n - entry h c := by
    calc
      _ ↔ IsPeriodicPt h (n - entry h c) (basePoint h c) := by
        change _ ↔ h^[n - entry h c] (h^[entry h c] c) = basePoint h c
        rw [← iterate_add_apply, Nat.sub_add_cancel hn]
      _ ↔ _ := isPeriodicPt_iff_minimalPeriod_dvd
  refine ⟨?_, fun ⟨hn, hd⟩ => (afterEntry hn).2 hd⟩
  intro hr
  have hperiodic : h^[n] c ∈ periodicPts h := by
    rw [hr]
    exact Nat.find_spec (eventually_periodic h c)
  have hn : entry h c ≤ n := Nat.find_min' (eventually_periodic h c) hperiodic
  exact ⟨hn, (afterEntry hn).1 hr⟩

/-- After entry, the tick count is one plus the integer quotient of elapsed steps by the period. -/
theorem ticks_linear {n : ℕ} (hn : entry h c ≤ n) :
    ticks h c n = (n - entry h c) / period h c + 1 := by
  classical
  rw [ticks, ← Finset.card_range ((n - entry h c) / period h c + 1)]
  symm
  refine Finset.card_nbij (fun k => entry h c + k * period h c) ?_ ?_ ?_
  · intro k hk
    have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hle := (Nat.le_div_iff_mul_le (period_pos h c)).1 hk'
    have hstep : entry h c + k * period h c ≤ n := by omega
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hstep),
      (returns_iff h c).2 ⟨Nat.le_add_right _ _, ?_⟩⟩
    exact ⟨k, by rw [Nat.add_sub_cancel_left, Nat.mul_comm]⟩
  · intro k _ l _ heq
    exact Nat.mul_right_cancel (period_pos h c) (Nat.add_left_cancel heq)
  · intro i hi
    obtain ⟨hi, hr⟩ := Finset.mem_filter.mp hi
    have hin := Finset.mem_range.mp hi
    obtain ⟨hi₀, k, hk⟩ := (returns_iff h c).1 hr
    have hki : entry h c + k * period h c = i := by
      rw [Nat.mul_comm k, ← hk, Nat.add_sub_of_le hi₀]
    have hle : k * period h c ≤ n - entry h c := by omega
    exact ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le
      ((Nat.le_div_iff_mul_le (period_pos h c)).2 hle)), hki⟩

/-- Every tick threshold is reached. -/
theorem ticks_unbounded (m : ℕ) : ∃ n, m ≤ ticks h c n := by
  refine ⟨entry h c + m * period h c, ?_⟩
  rw [ticks_linear h c (by omega), Nat.add_sub_cancel_left, Nat.mul_div_cancel _ (period_pos h c)]
  exact Nat.le_succ _

variable {D : Type*} [Finite D] (g : D → D) (d : D)

/-- Starting from a simultaneous base-point visit, the two clocks realign exactly at offsets
that are multiples of the least common multiple of their periods. -/
theorem two_clocks_beat {n₀ n : ℕ} (hc : h^[n₀] c = basePoint h c)
    (hd : g^[n₀] d = basePoint g d) (hn : n₀ ≤ n) :
    (h^[n] c = basePoint h c ∧ g^[n] d = basePoint g d) ↔
      ∃ k : ℕ, n = n₀ + k * Nat.lcm (period h c) (period g d) := by
  have hc' : h^[n] c = h^[n - n₀] (basePoint h c) := by
    rw [← hc, ← iterate_add_apply, Nat.sub_add_cancel hn]
  have hd' : g^[n] d = g^[n - n₀] (basePoint g d) := by
    rw [← hd, ← iterate_add_apply, Nat.sub_add_cancel hn]
  rw [hc', hd']
  change (IsPeriodicPt h (n - n₀) (basePoint h c) ∧
    IsPeriodicPt g (n - n₀) (basePoint g d)) ↔ _
  rw [isPeriodicPt_iff_minimalPeriod_dvd, isPeriodicPt_iff_minimalPeriod_dvd, ← Nat.lcm_dvd_iff]
  change Nat.lcm (period h c) (period g d) ∣ n - n₀ ↔ _
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [Nat.mul_comm k, ← hk, Nat.add_sub_of_le hn]⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [hk, Nat.add_sub_cancel_left, Nat.mul_comm k]⟩

private theorem ticks_rate :
    Tendsto (fun n : ℕ => (ticks h c n : ℝ) / n) atTop (𝓝 (1 / (period h c : ℝ))) := by
  have hp : (period h c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (period_pos h c).ne'
  have lower : Tendsto (fun n : ℕ => 1 - (entry h c : ℝ) / n) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub
      (tendsto_const_div_atTop_nhds_zero_nat (entry h c : ℝ))
  have upper : Tendsto (fun n : ℕ => 1 + (period h c : ℝ) / n) atTop (𝓝 1) := by
    simpa only [add_zero] using tendsto_const_nhds.add
      (tendsto_const_div_atTop_nhds_zero_nat (period h c : ℝ))
  have weighted :
      Tendsto (fun n : ℕ => (period h c : ℝ) * ticks h c n / n) atTop (𝓝 1) := by
    refine lower.squeeze' upper ?_ ?_
    · filter_upwards [eventually_ge_atTop (entry h c), eventually_gt_atTop (0 : ℕ)] with n he hn
      have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      rw [← div_self hn'.ne', ← sub_div, div_le_div_iff_of_pos_right hn', ← Nat.cast_sub he]
      have hbound : n - entry h c ≤ period h c * ticks h c n := by
        rw [ticks_linear h c he]
        exact (Nat.lt_mul_div_succ _ (period_pos h c)).le
      exact_mod_cast hbound
    · filter_upwards [eventually_ge_atTop (entry h c), eventually_gt_atTop (0 : ℕ)] with n he hn
      have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      rw [← div_self hn'.ne', ← add_div, div_le_div_iff_of_pos_right hn', ← Nat.cast_add]
      have hbound : period h c * ticks h c n ≤ n + period h c := by
        rw [ticks_linear h c he, Nat.mul_add, Nat.mul_one]
        exact Nat.add_le_add_right ((Nat.mul_div_le _ _).trans (Nat.sub_le _ _)) _
      exact_mod_cast hbound
  refine (weighted.div_const (period h c : ℝ)).congr fun n => ?_
  rw [div_right_comm, mul_div_cancel_left₀ _ hp]

/-- The ratio of the first clock's ticks to the second's tends to the second period divided
by the first, even when their entries occur at different steps. -/
theorem ticks_ratio_tendsto :
    Tendsto (fun n : ℕ => (ticks h c n : ℝ) / ticks g d n) atTop
      (𝓝 ((period g d : ℝ) / period h c)) := by
  have hq : (period g d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (period_pos g d).ne'
  have limit := (ticks_rate h c).div (ticks_rate g d) (one_div_ne_zero hq)
  rw [div_div_eq_mul_div, div_one, one_div, inv_mul_eq_div] at limit
  refine limit.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  exact div_div_div_cancel_right₀ hn'.ne' _ _

#print axioms eventually_periodic
#print axioms period_pos
#print axioms ticks_monotone
#print axioms returns_iff
#print axioms ticks_linear
#print axioms ticks_unbounded
#print axioms two_clocks_beat
#print axioms ticks_ratio_tendsto

end CycleClock
