import DimensionalUnification.Hangs.OwnTemperature
import DimensionalUnification.Hangs.Record

/-!
# What a horizon holds is out of reach

`Record`: with energy `E` one can touch only the primes up to `e^E`, and what is held above them cannot be undone.
`OwnTemperature`: a horizon is at the whole's own temperature. This file puts the two together.

* `within`: the share of a thermal state of the whole in which nothing above the reach of `E` is excited.
* `within_pos`: away from its own temperature that share is never zero, for any `E`.
* `horizon_out_of_reach`: as the whole comes to its own temperature the share goes to zero, for **every** `E`. So at a horizon some mode
  out of reach is excited, whatever energy one has. This comes from the infinite whole: each finite part holds a bounded weight and
  the whole does not.
* `anySize_out_of_reach`: the same for a horizon as `OwnTemperature` has it, one that takes in any amount at one temperature.

**What is taken** is what those two files take. **Not shown.** That a given record is held in those modes. This is about what is excited
there, and what writes a record is open.
-/

namespace DimensionalUnification.HorizonReach

open Filter Topology DimensionalUnification.OwnTemperature DimensionalUnification.Record

noncomputable section

/-- The primes in the reach of `E`, as whole numbers. -/
def primesTo (E : ℝ) : Finset ℕ := (reach E).map ⟨Subtype.val, Subtype.val_injective⟩

/-- The share of the thermal state at `β` that is within the reach of `E`: levels made of primes in reach only. -/
def within (E β : ℝ) : ℝ := (∑' n : Nat.factoredNumbers (primesTo E), weight β n) / partition β

variable {β : ℝ}

theorem within_nonneg (E β : ℝ) : 0 ≤ within E β :=
  div_nonneg (tsum_nonneg fun _ => weight_nonneg β _) (tsum_nonneg (weight_nonneg β))

/-- Away from its own temperature, a part of the state is within reach. -/
theorem within_pos (E : ℝ) (h : 1 < β) : 0 < within E β := by
  refine div_pos ?_ (one_pos.trans_le (one_le_partition h))
  have h1 : (1 : ℕ) ∈ Nat.factoredNumbers (primesTo E) := ⟨one_ne_zero, by simp⟩
  have := (finite_part_any_heat (primesTo E) (one_pos.trans h)).le_tsum ⟨1, h1⟩ fun n _ => weight_nonneg β n
  exact one_pos.trans_le ((weight_one β).symm.le.trans this)

/-- **THEOREM** (at its own temperature the whole is beyond every reach). -/
theorem horizon_out_of_reach (E : ℝ) : Tendsto (within E) (𝓝[>] 1) (𝓝 0) := by
  have bound := (tendsto_const_nhds (x := ∑' n : Nat.factoredNumbers (primesTo E), weight 1 n)).div_atTop partition_unbounded
  refine squeeze_zero' (.of_forall (within_nonneg E)) ?_ bound
  filter_upwards [self_mem_nhdsWithin] with β (h : 1 < β)
  refine div_le_div_of_nonneg_right ?_ (tsum_nonneg (weight_nonneg β))
  refine (finite_part_any_heat _ (one_pos.trans h)).tsum_le_tsum (fun n => ?_) (finite_part_any_heat _ one_pos)
  have hn : (1 : ℝ) ≤ (n : ℕ) := by
    exact_mod_cast Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_factoredNumbers n.2)
  exact Real.rpow_le_rpow_of_exponent_le hn (by linarith)

/-- **THEOREM** (a horizon). Let a view take in any amount as its temperature comes to `kT`. Then the share of it that is within the reach
of any energy goes to zero. -/
theorem anySize_out_of_reach {c kT : ℝ} (h : AnySize c kT) : ∃ T : ℕ → ℝ, Tendsto T atTop (𝓝 kT) ∧
    ∀ E, Tendsto (fun j => within E (c / T j)) atTop (𝓝 0) := by
  obtain ⟨T, hT, h1, hU⟩ := h
  exact ⟨T, hT, fun E => (horizon_out_of_reach E).comp
    (tendsto_nhdsWithin_iff.2 ⟨own_temperature (.of_forall h1) hU, .of_forall h1⟩)⟩

end

end DimensionalUnification.HorizonReach

#print axioms DimensionalUnification.HorizonReach.within_pos
#print axioms DimensionalUnification.HorizonReach.horizon_out_of_reach
#print axioms DimensionalUnification.HorizonReach.anySize_out_of_reach
