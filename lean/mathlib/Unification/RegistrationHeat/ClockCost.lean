import Unification.RegistrationHeat.Collapse

/-!
# A clock costs, and the whole does not pay for one

Premise 13 of `docs/ONTOLOGY.md`, as a theorem about counts. Take a family of finite cuts
`C i` of one whole, all with memory `M`, and let them run for `t` steps.

* **Unclocked** (`unclockedBits`): each cut registers only what its update merges. The bits
  registered are the sum of the cuts' own counts, `Σᵢ cutCount (C i)`. By `cut_step_heat_ge` this
  is what Landauer's floor charges.
* **Clocked** (`clockedBits`, **MODEL**): a computer with one global clock writes every part's full
  register at every tick. Each write into a full register of `|M|` states erases up to
  `log₂ |M|` bits (`Landauer.landauer_uniform_pow_two_erasure` gives the heat for a uniform
  register), so `t` ticks on `n` parts register `n · t · log₂ |M|` bits.

**THEOREMS.**
* `unclocked_le_clocked`: the registrations the cuts actually make never exceed those of the clocked
  computer. So `bitHeat · unclocked ≤ bitHeat · clocked`, with `bitHeat = k_B T ln 2`.
* `clock_saving_ge`: if one cut of the family is reversible (its update injective in memory), the
  clocked computer registers at least `t · log₂ |M|` bits more than the cuts do.
* `clock_saving_unbounded`: with `|M| ≥ 2` that excess grows without bound.
* `clock_costs`: for a family containing a persistently merging cut and a reversible cut, no count
  shares a clock with every cut (`cuts_no_global_clock`), and the clocked implementation's
  Landauer floor exceeds the family's own by an unbounded amount.

**READING.** The cost of a clocked simulation is not the cost of what it simulates. The excess is
the price of registering every part at every tick, including the parts that change without
registering anything.
-/

namespace Unification.RegistrationCore

open TimeFromReversibleWhole Finset

variable {Omega O M ι : Type*} [Fintype M] [Nonempty M] [Fintype ι]

/-- Bits registered by the family itself up to step `t`: the sum of the cuts' own counts. -/
noncomputable def unclockedBits (W : ForwardWhole Omega) (C : ι → FiniteCut Omega O M)
    (m₀ : ι → M) (t : ℕ) : ℝ :=
  ∑ i, (cutCount W (C i) (m₀ i)).count t

/-- **MODEL.** Bits registered by a computer with one global clock that writes every part's full
register at every tick: `log₂ |M|` per part per tick. -/
noncomputable def clockedBits (ι M : Type*) [Fintype ι] [Fintype M] (t : ℕ) : ℝ :=
  ∑ _i : ι, (t : ℝ) * Real.logb 2 (Fintype.card M : ℝ)

omit [Nonempty M] in
theorem clockedBits_eq (t : ℕ) :
    clockedBits ι M t = (Fintype.card ι : ℝ) * t * Real.logb 2 (Fintype.card M : ℝ) := by
  simp [clockedBits, mul_assoc]

theorem cutCount_le_capacity (W : ForwardWhole Omega) (C : FiniteCut Omega O M) (m₀ : M)
    (t : ℕ) : (cutCount W C m₀).count t ≤ (t : ℝ) * Real.logb 2 (Fintype.card M : ℝ) := by
  have h := updateCutTime_sub_le_step_rate W C m₀ (Nat.zero_le t)
  rw [updateCutTime_zero, sub_zero, Nat.cast_zero, sub_zero, mul_comm] at h
  exact h

/-- **THEOREM**. The cuts never register more than the clocked computer does. -/
theorem unclocked_le_clocked (W : ForwardWhole Omega) (C : ι → FiniteCut Omega O M)
    (m₀ : ι → M) (t : ℕ) : unclockedBits W C m₀ t ≤ clockedBits ι M t :=
  Finset.sum_le_sum fun i _ => cutCount_le_capacity W (C i) (m₀ i) t

/-- **THEOREM** (the saving). If cut `j` is reversible, the clocked computer registers at least
`t · log₂ |M|` bits more than the family. -/
theorem clock_saving_ge (W : ForwardWhole Omega) (C : ι → FiniteCut Omega O M) (m₀ : ι → M)
    {j : ι} (hj : ∀ o : O, Function.Injective (fun m => (C j).u m o)) (t : ℕ) :
    (t : ℝ) * Real.logb 2 (Fintype.card M : ℝ) ≤
      clockedBits ι M t - unclockedBits W C m₀ t := by
  have hsub : clockedBits ι M t - unclockedBits W C m₀ t =
      ∑ i, ((t : ℝ) * Real.logb 2 (Fintype.card M : ℝ) - (cutCount W (C i) (m₀ i)).count t) := by
    simp [clockedBits, unclockedBits, Finset.sum_sub_distrib]
  rw [hsub]
  have hzero : (cutCount W (C j) (m₀ j)).count t = 0 :=
    sliceInjective_updateCutTime_eq_zero W (C j) hj (m₀ j) t
  have := Finset.single_le_sum (f := fun i =>
      (t : ℝ) * Real.logb 2 (Fintype.card M : ℝ) - (cutCount W (C i) (m₀ i)).count t)
    (fun i _ => sub_nonneg.2 (cutCount_le_capacity W (C i) (m₀ i) t)) (mem_univ j)
  simpa [hzero] using this

/-- **THEOREM**. With at least two memory states and one reversible cut, the clocked computer's
excess registrations grow without bound. -/
theorem clock_saving_unbounded (hM : 2 ≤ Fintype.card M) (W : ForwardWhole Omega)
    (C : ι → FiniteCut Omega O M) (m₀ : ι → M) {j : ι}
    (hj : ∀ o : O, Function.Injective (fun m => (C j).u m o)) :
    ∀ K : ℝ, ∃ t : ℕ, K < clockedBits ι M t - unclockedBits W C m₀ t := by
  intro K
  have hL : 0 < Real.logb 2 (Fintype.card M : ℝ) :=
    Real.logb_pos one_lt_two (by exact_mod_cast hM)
  obtain ⟨t, ht⟩ := exists_nat_gt (K / Real.logb 2 (Fintype.card M : ℝ))
  refine ⟨t, lt_of_lt_of_le ?_ (clock_saving_ge W C m₀ hj t)⟩
  rwa [div_lt_iff₀ hL] at ht

/-- **THEOREM** (a clock costs). Let the family contain a cut that keeps merging and a reversible
cut. Then no count shares a clock with every cut, the family's Landauer floor never exceeds that
of the clocked computer, and the clocked computer's floor exceeds the family's by more than any
bound. -/
theorem clock_costs (hM : 2 ≤ Fintype.card M) (bitHeat : ℝ) (hb : 0 < bitHeat)
    (W : ForwardWhole Omega) (C : ι → FiniteCut Omega O M) (m₀ : ι → M) {i j : ι}
    (hPers : PersistentMemoryMerges W (C i) (m₀ i))
    (hj : ∀ o : O, Function.Injective (fun m => (C j).u m o)) :
    (¬ ∃ G : TickCount ℕ, ∀ k, G.SharedClock (cutCount W (C k) (m₀ k))) ∧
      (∀ t, bitHeat * unclockedBits W C m₀ t ≤ bitHeat * clockedBits ι M t) ∧
      ∀ K : ℝ, ∃ t : ℕ, K < bitHeat * clockedBits ι M t - bitHeat * unclockedBits W C m₀ t := by
  refine ⟨cuts_no_global_clock W C m₀ hPers hj,
    fun t => mul_le_mul_of_nonneg_left (unclocked_le_clocked W C m₀ t) hb.le, fun K => ?_⟩
  obtain ⟨t, ht⟩ := clock_saving_unbounded hM W C m₀ hj (K / bitHeat)
  refine ⟨t, ?_⟩
  rw [← mul_sub]
  rwa [div_lt_iff₀ hb, mul_comm] at ht

end Unification.RegistrationCore

#print axioms Unification.RegistrationCore.unclocked_le_clocked
#print axioms Unification.RegistrationCore.clock_saving_ge
#print axioms Unification.RegistrationCore.clock_saving_unbounded
#print axioms Unification.RegistrationCore.clock_costs
