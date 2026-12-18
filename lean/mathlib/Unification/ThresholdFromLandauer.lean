import Unification.SharedEvent
import Unification.EventCount
import Unification.RecordPrice

/-!
# Energy budgets for shared threshold records

A legal finite run returns to its initial occupancy. Every firing writes
one bit, each reset erases a uniform bit without side information, and
the port alone supplies the cycle's heat in the same energy units.
The resulting floor applies to mean delivered energy. Choosing a switch
setting at least that high is a separate design condition. No lifetime
or error probability for a stored bit follows from the heat inequality.

THESIS

Oscillatory dynamics produce correlations. When enough oscillators align,
their combined influence crosses a threshold whose floor is the price of
keeping a reusable record. Sequences of records are local clocks. Relative
rates are ratios of counts between shared events.
-/

noncomputable section
namespace Unification.ThresholdFromLandauer

open Landauer RecordPrice SharedEvent EventCount ThresholdRecord
open SteadyRegistrar (writes)

variable {bath : ThermalBath} {Cell : Type*} [DecidableEq Cell] [Fintype Cell] {N : ℕ}

def bitCost (bath : ThermalBath) : ℝ := bath.kT * Real.log 2

theorem bitCost_pos (bath : ThermalBath) : 0 < bitCost bath :=
  mul_pos bath.kT_pos (Real.log_pos one_lt_two)

/-- Copying into a blank has a zero lower bound. Uniform erasure
accounts for the positive lower bound on a full bit cycle. -/
theorem bit_cycle_cost (C : BitRegistrationCycle bath) :
    0 ≤ C.write.heat ∧ bitCost bath ≤ C.reset.heat ∧ bitCost bath ≤ C.totalHeat := by
  refine ⟨C.write_heat_nonneg, ?_, BitRegistrationCycle.totalHeat_ge_landauer C⟩
  simpa [bitCost, shannonEntropy_uniformBit] using C.reset_heat_ge

/-- The reset-only ledger embeds with zero write heat. On returning to
the starting occupancy it pays for exactly as many resets as writes. -/
theorem steady_cost (S : SteadyRegistrar.SteadyRegistrar Cell) (cycle : S.final = S.start) :
    (FiniteRegistrarRun.ofSteadyRegistrar S).writeHeat = 0 ∧
    (writes S.ops : ℝ) * bitCost S.bath ≤ S.heat := by
  obtain ⟨heat, uniform⟩ := ofSteadyRegistrar_spec S
  have bound := (FiniteRegistrarRun.ofSteadyRegistrar S).totalHeat_ge_resets_mul_landauer uniform
  rw [(FiniteRegistrarRun.ofSteadyRegistrar S).resets_eq_writes_of_steadyCycle cycle, heat] at bound
  exact ⟨by simp [FiniteRegistrarRun.writeHeat, FiniteRegistrarRun.ofSteadyRegistrar, idealBitCopy],
    bound⟩

/-- The finite set indexes the firings. The only supply hypothesis is
that their summed deliveries cover all write and reset heat. Energy may
be pooled, so the bound concerns the average over a nonempty run. -/
theorem mean_firing_cost (R : FiniteRegistrarRun Cell bath)
    (cycle : R.IsSteadyCycle) (uniform : R.UniformCellReset)
    (S : Finset ℕ) (present : S.Nonempty) (one : writes R.ops = S.card)
    (E : ℕ → ℝ) (supply : R.totalHeat ≤ ∑ k ∈ S, E k) :
    0 ≤ R.writeHeat ∧ (S.card : ℝ) * bitCost bath ≤ R.resetHeat ∧
    (S.card : ℝ) * bitCost bath ≤ R.totalHeat ∧
    bitCost bath ≤ (∑ k ∈ S, E k) / S.card := by
  obtain ⟨_, entropy, _, paid, _⟩ := steady_registrar_heat R one rfl cycle uniform
  have pos : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr present
  refine ⟨R.writeHeat_nonneg, ?_, paid, (le_div_iff₀ pos).mpr ?_⟩
  · have reset := R.resetHeat_ge_erasedEntropy
    rw [entropy] at reset
    unfold bitCost
    linarith
  · rw [mul_comm]
    exact paid.trans supply

/-- With the same energy budget E for each firing, E must cover the
bit cost. Taking E equal to the switch setting requires the extra
assumption that the cycle can be funded at that setting alone. -/
theorem fixed_budget (R : FiniteRegistrarRun Cell bath)
    (cycle : R.IsSteadyCycle) (uniform : R.UniformCellReset)
    (active : 0 < writes R.ops) {E : ℝ}
    (supply : R.totalHeat ≤ (writes R.ops : ℝ) * E) :
    bitCost bath ≤ E := by
  have paid := R.totalHeat_ge_resets_mul_landauer uniform
  rw [R.resets_eq_writes_of_steadyCycle cycle] at paid
  exact (mul_le_mul_iff_right₀ (by exact_mod_cast active : (0 : ℝ) < writes R.ops)).mp
    (paid.trans supply)

/-- Even with all channels active, a port with inputs bounded by one
delivers at most the population in port units. -/
theorem port_cap (hN : 0 < N) (z : Fin N → ℂ) (unit : ∀ i, ‖z i‖ ≤ 1) : portN z ≤ N := by
  have pos : (0 : ℝ) < N := by exact_mod_cast hN
  simpa [pow_two, mul_div_cancel_right₀ _ pos.ne'] using
    supported_bound z Finset.univ (fun i _ => unit i) (by simp)

/-- A threshold in the order window can be chosen at or above the
cycle cost precisely when the aligned energy reaches that cost. -/
theorem threshold_iff (hN : 0 < N) :
    (∃ θ : ℝ, bitCost bath ≤ θ ∧ OrderRegistration N θ) ↔
      bitCost bath ≤ N := by
  constructor
  · rintro ⟨θ, floor, registered⟩
    exact floor.trans ((order_registration_iff hN).mp registered).2
  · exact fun h => ⟨N, h, order_registration hN (window_nonempty hN) le_rfl⟩

theorem least_population (bath : ThermalBath) :
    IsLeast {N : ℕ | 0 < N ∧ ∃ θ : ℝ, bitCost bath ≤ θ ∧ OrderRegistration N θ}
      ⌈bitCost bath⌉₊ := by
  have pos := Nat.ceil_pos.mpr (bitCost_pos bath)
  exact ⟨⟨pos, (threshold_iff pos).mpr (Nat.le_ceil _)⟩,
    fun _ h => Nat.ceil_le.mpr ((threshold_iff h.1).mp h.2)⟩

/-- Requiring the *entire* open-left window to clear the cost is stronger.
The larger quadratic root gives the exact real population cutoff. -/
def wholeWindowCutoff (bath : ThermalBath) : ℝ :=
  let q := bitCost bath
  (q + 2 + Real.sqrt (q ^ 2 + 4 * q)) / 2

theorem whole_window_iff (hN : 0 < N) :
    (∀ θ : ℝ, subsetCeiling N < θ → θ ≤ N → bitCost bath ≤ θ) ↔
      wholeWindowCutoff bath ≤ N := by
  have one : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have pos : (0 : ℝ) < N := by exact_mod_cast hN
  have mid : (∀ θ : ℝ, subsetCeiling N < θ → θ ≤ N → bitCost bath ≤ θ) ↔
      bitCost bath ≤ subsetCeiling N := by
    refine ⟨fun all => ?_, fun h _ lo _ => h.trans lo.le⟩
    by_contra! small
    obtain ⟨θ, lo, hi⟩ := exists_between (lt_min small (window_nonempty hN))
    exact (not_le.mpr (lt_min_iff.mp hi).1) (all θ lo (lt_min_iff.mp hi).2.le)
  rw [mid, subsetCeiling, le_div_iff₀ pos]
  let q := bitCost bath
  change q * N ≤ ((N : ℝ) - 1) ^ 2 ↔ (q + 2 + Real.sqrt (q ^ 2 + 4 * q)) / 2 ≤ N
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2), add_comm (q + 2), ← le_sub_iff_add_le,
    Real.sqrt_le_iff]
  constructor
  · intro h
    have qle : q ≤ N - 1 := (mul_le_mul_iff_left₀ pos).mp (by nlinarith)
    exact ⟨by linarith, by nlinarith⟩
  · rintro ⟨_, h⟩
    nlinarith

theorem least_whole_window (bath : ThermalBath) :
    IsLeast {N : ℕ | 0 < N ∧ ∀ θ : ℝ, subsetCeiling N < θ → θ ≤ N → bitCost bath ≤ θ}
      ⌈wholeWindowCutoff bath⌉₊ := by
  have pos : 0 < ⌈wholeWindowCutoff bath⌉₊ := by
    apply Nat.ceil_pos.mpr
    have := bitCost_pos bath
    unfold wholeWindowCutoff
    positivity
  exact ⟨⟨pos, (whole_window_iff pos).mpr (Nat.le_ceil _)⟩,
    fun _ h => Nat.ceil_le.mpr ((whole_window_iff h.1).mp h.2)⟩

/-- The first clock ticks at each sampled step at or above threshold. -/
def firings {Ω : Type*} (z : Ω → Fin N → ℂ) (θ : ℝ) : Set Ω :=
  {y | threshold θ (portN (z y)) = true}

/-- The same firing indices determine the first clock's ticks, the write
count and the energy budget. A second event set supplies the comparison
clock. Shared endpoints, steady occupancy, uniform resets and the supply
inequality are hypotheses. No lower bound on the switch setting follows
from a lower bound on mean energy. -/
theorem registration_from_substrate {Ω ι : Type*} [LinearOrder ι]
    (hN : 0 < N) {θ : ℝ} (lo : subsetCeiling N < θ) (hi : θ ≤ N)
    (T : Equiv.Perm Ω) (x : Ω) (z : Ω → Fin N → ℂ) (unit : ∀ y i, ‖z y i‖ ≤ 1)
    (B : Set Ω) {a b : ℕ} (events : Consecutive T x (firings z θ ∩ B) a b)
    (R : FiniteRegistrarRun Cell bath) (cycle : R.IsSteadyCycle) (uniform : R.UniformCellReset)
    (one : writes R.ops = ticks T x (firings z θ) a b)
    (supply : R.totalHeat ≤ ∑ k ∈ eventSteps T x (firings z θ) a b, portN (z (T^[k] x))) :
    let S := eventSteps T x (firings z θ) a b
    OrderRegistration N θ ∧
    (type_of% (relative_rate (ι := ι) T x (firings z θ) B events)) ∧
    0 ≤ R.writeHeat ∧ (S.card : ℝ) * bitCost bath ≤ R.resetHeat ∧
    (S.card : ℝ) * bitCost bath ≤ R.totalHeat ∧
    bitCost bath ≤ (∑ k ∈ S, portN (z (T^[k] x))) / S.card ∧ bitCost bath ≤ N := by
  intro S
  have clocks := relative_rate (ι := ι) T x (firings z θ) B events
  have pos : 0 < S.card := clocks.2.1
  obtain ⟨write, reset, total, mean⟩ := mean_firing_cost R cycle uniform S
    (Finset.card_pos.mp pos) one (fun k => portN (z (T^[k] x))) supply
  refine ⟨order_registration hN lo hi, clocks, write, reset, total, mean, mean.trans ?_⟩
  rw [div_le_iff₀ (by exact_mod_cast pos : (0 : ℝ) < S.card), mul_comm]
  simpa using (Finset.sum_le_sum (s := S) fun k _ => port_cap hN (z (T^[k] x)) (unit _))

end Unification.ThresholdFromLandauer
end
