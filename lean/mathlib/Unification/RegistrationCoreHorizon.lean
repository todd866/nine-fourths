import Unification.RegistrationCore

/-!
# A horizon as a pair of counts

A clock falls through a horizon. Its history is labelled by its own proper time `τ`, and it
crosses at `τ = τh`. It ticks once per `τ₀` throughout. Two counts are kept of the same ticks:

* the **inside count** (`insideCount`): the clock's own, `τ / τ₀`;
* the **outside record** (`outsideRecord`): the ticks a distant system ever registers.

**PREMISE** (the horizon, entered as the definition of `outsideRecord`): a distant system
registers exactly the ticks emitted before the crossing. Nothing here derives that from a metric;
for Schwarzschild it is the statement that outgoing null rays from `r ≤ r_s` stay at `r ≤ r_s`.

**THEOREMS.**
* `insideCount_unending`: the infalling clock's count is unending. Time does not stop at the
  horizon.
* `outsideRecord_ends`: the distant record ends, at `τh / τ₀` ticks.
* `outsideRecord_before`, `outsideRecord_after`: before the crossing the two counts agree tick
  for tick; after it the record does not advance.
* `horizon_no_shared_clock`: the two counts share no clock.
* `horizon_two_clocks`: the three together, with the dilation statement. This is the same
  conclusion as `RegistrationCore.fluid_two_clocks` for a fluid at a blowup: an unending inside
  count, an outside count that ends, no shared clock.
-/

namespace Unification.RegistrationCore.Horizon

/-- The infalling clock's own count: one tick per `τ₀` of its proper time. -/
noncomputable def insideCount (τ₀ : ℝ) (hτ₀ : 0 < τ₀) : TickCount ℝ := thermalCount τ₀ hτ₀

/-- The distant record: the ticks emitted before the crossing at `τh`. -/
noncomputable def outsideRecord (τ₀ : ℝ) (hτ₀ : 0 < τ₀) (τh : ℝ) : TickCount ℝ :=
  ⟨fun τ => min τ τh / τ₀, fun _ _ h =>
    div_le_div_of_nonneg_right (min_le_min_right τh h) hτ₀.le⟩

variable {τ₀ : ℝ} (hτ₀ : 0 < τ₀) (τh : ℝ)

/-- **THEOREM**. The infalling clock's count is unending. -/
theorem insideCount_unending : (insideCount τ₀ hτ₀).Unending := by
  intro K
  refine ⟨(K + 1) * τ₀, ?_⟩
  change K < (K + 1) * τ₀ / τ₀
  rw [mul_div_cancel_right₀ _ hτ₀.ne']
  linarith

/-- **THEOREM**. The distant record ends: it never exceeds `τh / τ₀` ticks. -/
theorem outsideRecord_ends : (outsideRecord τ₀ hτ₀ τh).Ends := by
  refine ⟨τh / τ₀, ?_⟩
  rintro _ ⟨τ, rfl⟩
  exact div_le_div_of_nonneg_right (min_le_right τ τh) hτ₀.le

/-- **THEOREM**. Before the crossing the record and the clock's own count agree tick for tick. -/
theorem outsideRecord_before {p q : ℝ} (hpq : p ≤ q) (hq : q ≤ τh) :
    (outsideRecord τ₀ hτ₀ τh).elapsed p q = (insideCount τ₀ hτ₀).elapsed p q := by
  simp [TickCount.elapsed, outsideRecord, insideCount, thermalCount, min_eq_left hq,
    min_eq_left (hpq.trans hq)]

/-- **THEOREM**. After the crossing the record does not advance. -/
theorem outsideRecord_after {p q : ℝ} (hp : τh ≤ p) (hpq : p ≤ q) :
    (outsideRecord τ₀ hτ₀ τh).elapsed p q = 0 := by
  simp [TickCount.elapsed, outsideRecord, min_eq_right hp, min_eq_right (hp.trans hpq)]

/-- **THEOREM**. The infalling clock and the distant record of it share no clock. -/
theorem horizon_no_shared_clock :
    ¬ (insideCount τ₀ hτ₀).SharedClock (outsideRecord τ₀ hτ₀ τh) :=
  no_shared_clock (insideCount_unending hτ₀) (outsideRecord_ends hτ₀ τh)

/-- **THEOREM** (a horizon is a pair of clocks). The inside count is unending, the outside record
ends, they share no clock, and from any moment the inside count advances by any amount while the
record advances by at most a fixed amount. -/
theorem horizon_two_clocks (p₀ : ℝ) :
    (insideCount τ₀ hτ₀).Unending ∧ (outsideRecord τ₀ hτ₀ τh).Ends ∧
      ¬ (insideCount τ₀ hτ₀).SharedClock (outsideRecord τ₀ hτ₀ τh) ∧
      ∃ M : ℝ, ∀ K : ℝ, ∃ p, p₀ ≤ p ∧ K ≤ (insideCount τ₀ hτ₀).elapsed p₀ p ∧
        (outsideRecord τ₀ hτ₀ τh).elapsed p₀ p ≤ M :=
  ⟨insideCount_unending hτ₀, outsideRecord_ends hτ₀ τh, horizon_no_shared_clock hτ₀ τh,
    dilation_unbounded (insideCount_unending hτ₀) (outsideRecord_ends hτ₀ τh) p₀⟩

end Unification.RegistrationCore.Horizon

#print axioms Unification.RegistrationCore.Horizon.outsideRecord_before
#print axioms Unification.RegistrationCore.Horizon.outsideRecord_after
#print axioms Unification.RegistrationCore.Horizon.horizon_two_clocks
