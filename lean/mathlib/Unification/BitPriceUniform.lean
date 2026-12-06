import Unification.K41FromLedger
import Unification.RecordRequiresErasure
import Unification.TimeFromReversibleWhole
import Unification.Landauer

/-!
# Uniform Per-Bit Energy Price from Landauer Erasure at a Single Bath

In `Unification.K41FromLedger`, `CascadeLedger` still took a shell-independent
positive energy per transmitted record bit (`eBit : ℝ`) as an input field. Here we derive
`eBit` — and its shell-independence — from Landauer erasure at a single thermal bath, classify
all inefficient cascades with excess dissipation, restate the cut-clock interlock with **no K41
input and no `eBit` input**, and give an explicit two-bath countermodel.

## Explicit Residual Hypothesis

Where `K41FromLedger` left `eBit` constant by fiat, this module replaces it with an explicit
thermodynamic decomposition at each shell `n`:

  `eBit n = k_B T ln 2 + T · σ_n = excessFactor n · (k_B T ln 2)`

where `σ_n ≥ 0` is the total Clausius entropy production (`ΔS_sys + Q / T ≥ 0`) of shell `n`'s
write-and-reset erasure cycle coupled to the cut's single thermal bath `bath` (temperature `T`).
Thus:
- The **Landauer floor** `eBit n ≥ k_B T ln 2` is unconditional from the Second Law + no native
  blanks (`RecordRequiresErasure`, `Landauer`, `TimeFromReversibleWhole.landauer_per_merge`).
- **Residual hypothesis (named explicitly):** exact equality `eBit n = k_B T ln 2` across all
  shells holds **if and only if** the cascade is **efficient** (`IsEfficientCascade`: balanced,
  reversible-except-for-erasure, i.e. zero excess entropy production `σ_n = 0` at every shell).
  More generally, the `-1/3` amplitude law (and `3/4` cutoff law) survives **if and only if**
  the excess factor `excessFactor n = eBit n / (k_B T ln 2) ≥ 1` is shell-independent
  (`IsUniformExcess`).

## Main Results

1. **Part 1 — Single-bath Landauer floor, efficient cascade, and derived `CascadeLedger`:**
   - `entropyProduction_nonneg`, `heat_eq_landauer_add_excess` (Gouy–Stodola decomposition
     `Q = k_B T (S_init - S_final) + T · σ`).
   - `BitRegistrationCycle.totalHeat_eq_landauer_add_excess`,
     `BitRegistrationCycle.totalHeat_eq_landauer_iff_efficient`: a binary write-and-reset cycle
     dissipates `k_B T ln 2 + T · σ ≥ k_B T ln 2`, saturating iff `IsEfficientCycle`.
   - `FiniteRegistrarRun.heat_per_erasedBit_ge_landauer` and
     `FiniteRegistrarRun.heat_per_erasedBit_eq_landauer_of_efficient`: same result for a full-start
     steady `RecordPrice.FiniteRegistrarRun` with no native blanks
     (`RecordRequiresErasure.no_native_blank_registrar`).
   - `cutBridge_heat_per_mergedBit_ge_landauer`: per-merged-bit Landauer floor via
     `TimeFromReversibleWhole.landauer_per_merge` and `CutThermodynamicBridge`.
   - `SingleBathCascade.eBit_ge_landauer`, `SingleBathCascade.eBit_eq_landauer_of_efficient`,
     `SingleBathCascade.eBit_eq_landauer_iff_efficient`, `SingleBathCascade.eBit_const_of_efficient`,
     and `SingleBathCascade.toCascadeLedger`: derives `K41FromLedger.CascadeLedger` with
     `eBit = bath.kT * Real.log 2`, yielding `u_n = (ε_L / k_n)^(1/3)`,
     `τ_n = ε_L^(-1/3) k_n^(-2/3)`, and `k_d L = Re^(3/4)`.
2. **Part 2 — Inefficient cascades, excess dissipation, `1/3` survival `↔`, and exact `k_n^β` law:**
   - `SingleBathCascade.one_third_law_iff_uniform_excess`: the `1/3` amplitude law
     (`∃ C, ∀ n, u n = C * (k n)^(-(1/3))`) survives **if and only if** `excessFactor` is
     shell-independent (`IsUniformExcess`). Under `IsUniformExcess`,
     `SingleBathCascade.toCascadeLedger_of_uniformExcess` still derives `CascadeLedger` and the
     `3/4` cutoff law.
   - `power_law_excess_scaling`: when `excessFactor n = c₀ * (k_n / k₀)^β`, the exact laws are
     `u_n = u_0 * (k_n / k₀)^(-(1 - β) / 3)` and `τ_n = τ_0 * (k_n / k₀)^(-(2 + β) / 3)`.
   - `power_law_excess_cutoff_iff`: for `β < 4`, the viscous reset balance `ν k_d² = 1 / τ(k_d)`
     holds iff `k_d L = Re^(3 / (4 - β))`, recovering `3 / 4` iff `β = 0`.
   - `power_law_excess_landauer_admissible`: on an infinite dyadic cascade, `excessFactor n =
     c₀ * (k_n / k₀)^β` satisfies Landauer's bound at every shell iff `1 ≤ c₀ ∧ 0 ≤ β`.
   - `countermodel_power_law_excess`: explicit constructive `SingleBathCascade` obeying the Second
     Law for any `c₀ ≥ 1` and `β > 0`, exhibiting the shifted exponents `-(1 - β)/3 ≠ -1/3` and
     `3 / (4 - β) ≠ 3/4`.
3. **Part 3 — Discharged interlock (`cut_clock_interlock_from_landauer`):**
   - `SingleBathCutoffCascade.toCascadeCutoffLedger`: constructs `CascadeCutoffLedger` with
     `eBit = bath.kT * Real.log 2` derived from the bath and `IsEfficientCutoffCascade`.
   - `cut_clock_interlock_from_landauer`: restates `K41FromLedger.cut_clock_interlock_from_ledger`
     with **no K41 input and no `eBit` input** — only the bath, the shell ledger cut, efficiency,
     quadratic coupling, and viscosity (plus `cut_clock_interlock_from_landauer_uniform_excess`
     for shell-independent excess, and `cut_clock_omega_nine_fourths_iff_from_landauer`).
4. **Part 4 — Two-bath countermodel (`two_bath_breaks_constancy_and_one_third_law`,
   `countermodel_two_baths_explicit`):**
   - Even when every shell is completely efficient (`σ_n = 0`), coupling different shells to two
     thermal baths at different temperatures (`bath₁.kT ≠ bath₂.kT`, in particular `T₁ ≠ T₂` at
     common `k_B`) strictly breaks constancy of `eBit` and breaks the `1/3` law.

All statements concern finite cuts, their shell ledgers, their thermal baths, and their records.
-/

namespace Unification.BitPriceUniform

open Filter Topology Finset
open scoped BigOperators
open Unification.Landauer
open Unification.RecordPrice
open Unification.RecordRequiresErasure
open Unification.TimeFromReversibleWhole
open Unification.K41FromLedger
open Unification.Interlock
open Unification.RecordMaintenanceCost
open Unification.LedgerOrbit
open Unification.MeasuredSpacetime
open Unification.PhysicalMatMulFloor
open Unification.BlackHole

noncomputable section

/-! ## Section 1: Single-Bath Landauer Floor, Gouy–Stodola Excess, and Efficient Cascade -/

/-- The Landauer per-bit energy floor `k_B T ln 2` of a thermal bath `bath`. -/
def landauerBitPrice (bath : ThermalBath) : ℝ :=
  bath.kT * Real.log 2

/-- Positivity of the Landauer per-bit energy price (`0 < k_B T ln 2`). -/
theorem landauerBitPrice_pos (bath : ThermalBath) : 0 < landauerBitPrice bath :=
  mul_pos bath.kT_pos (Real.log_pos one_lt_two)

/-- Total Clausius entropy production `σ = ΔS_sys + Q / T` of a thermodynamic process coupled to
`bath`. By `ThermodynamicProcess.second_law`, `0 ≤ σ`, and `σ = 0` is the exact condition for
thermodynamic reversibility (zero excess dissipation). -/
def entropyProduction {Ω : Type*} [Fintype Ω] {bath : ThermalBath}
    (proc : ThermodynamicProcess (Ω := Ω) bath) : ℝ :=
  gibbsEntropy bath.k proc.final - gibbsEntropy bath.k proc.initial + bath.entropyChange proc.heat

/-- Nonnegativity of total entropy production, directly from the Second Law. -/
theorem entropyProduction_nonneg {Ω : Type*} [Fintype Ω] {bath : ThermalBath}
    (proc : ThermodynamicProcess (Ω := Ω) bath) :
    0 ≤ entropyProduction proc :=
  proc.second_law

/-- **Gouy–Stodola exact heat decomposition:**
every thermodynamic transition satisfies
`Q = k_B T (S(initial) - S(final)) + T · σ`, where `σ = entropyProduction proc ≥ 0`. -/
theorem heat_eq_landauer_add_excess {Ω : Type*} [Fintype Ω] {bath : ThermalBath}
    (proc : ThermodynamicProcess (Ω := Ω) bath) :
    proc.heat =
      bath.kT * (shannonEntropy proc.initial - shannonEntropy proc.final) +
        bath.T * entropyProduction proc := by
  unfold entropyProduction gibbsEntropy ThermalBath.entropyChange ThermalBath.kT
  have hT : bath.T ≠ 0 := bath.hT.ne'
  field_simp [hT]
  ring

/-- A thermodynamic transition saturates its Clausius/Landauer floor iff its total entropy
production vanishes (`σ = 0`). -/
theorem heat_eq_landauer_iff_zero_entropyProduction {Ω : Type*} [Fintype Ω] {bath : ThermalBath}
    (proc : ThermodynamicProcess (Ω := Ω) bath) :
    proc.heat = bath.kT * (shannonEntropy proc.initial - shannonEntropy proc.final) ↔
      entropyProduction proc = 0 := by
  rw [heat_eq_landauer_add_excess proc]
  constructor
  · intro h
    have hmul : bath.T * entropyProduction proc = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left bath.hT.ne'
  · intro h
    rw [h, mul_zero, add_zero]

/-- Total excess entropy production `σ_write + σ_reset` across one complete binary write-and-reset
registration cycle. -/
def cycleExcessEntropy {bath : ThermalBath} (cycle : BitRegistrationCycle bath) : ℝ :=
  entropyProduction cycle.write + entropyProduction cycle.reset

/-- Total excess heat `T · (σ_write + σ_reset)` dissipated above the Landauer floor across one
complete binary write-and-reset cycle. -/
def cycleExcessHeat {bath : ThermalBath} (cycle : BitRegistrationCycle bath) : ℝ :=
  bath.T * cycleExcessEntropy cycle

/-- Excess entropy production of any `BitRegistrationCycle` is nonnegative. -/
theorem cycleExcessEntropy_nonneg {bath : ThermalBath} (cycle : BitRegistrationCycle bath) :
    0 ≤ cycleExcessEntropy cycle :=
  add_nonneg (entropyProduction_nonneg cycle.write) (entropyProduction_nonneg cycle.reset)

/-- Excess heat of any `BitRegistrationCycle` is nonnegative. -/
theorem cycleExcessHeat_nonneg {bath : ThermalBath} (cycle : BitRegistrationCycle bath) :
    0 ≤ cycleExcessHeat cycle :=
  mul_nonneg bath.hT.le (cycleExcessEntropy_nonneg cycle)

/-- **Exact heat decomposition for a binary write-and-reset cycle:**
`cycle.totalHeat = k_B T ln 2 + cycleExcessHeat cycle`, with `cycleExcessHeat cycle ≥ 0`. -/
theorem bitCycle_totalHeat_eq_landauer_add_excess {bath : ThermalBath}
    (cycle : BitRegistrationCycle bath) :
    cycle.totalHeat = landauerBitPrice bath + cycleExcessHeat cycle := by
  unfold RegistrationCycle.totalHeat landauerBitPrice cycleExcessHeat cycleExcessEntropy
  have hw := heat_eq_landauer_add_excess cycle.write
  rw [cycle.write_init, cycle.write_final, shannonEntropy_prod_pointMass,
    shannonEntropy_copyDist, sub_self, mul_zero, zero_add] at hw
  have hr := heat_eq_landauer_add_excess cycle.reset
  rw [cycle.reset_init, cycle.reset_final, shannonEntropy_uniformBit,
    shannonEntropy_pointMass, sub_zero] at hr
  linarith

/-- **Efficient (balanced, reversible-except-for-erasure) bit cycle:**
both the write (copy) stage and the reset (erasure) stage have zero excess entropy production
(`σ_write = 0` and `σ_reset = 0`). The only heat paid is the irreducible Landauer erasure cost. -/
def IsEfficientCycle {bath : ThermalBath} (cycle : BitRegistrationCycle bath) : Prop :=
  entropyProduction cycle.write = 0 ∧ entropyProduction cycle.reset = 0

/-- A binary write-and-reset cycle dissipates exactly `k_B T ln 2` **if and only if** it is
efficient (`IsEfficientCycle`). -/
theorem bitCycle_totalHeat_eq_landauer_iff_efficient {bath : ThermalBath}
    (cycle : BitRegistrationCycle bath) :
    cycle.totalHeat = landauerBitPrice bath ↔ IsEfficientCycle cycle := by
  rw [bitCycle_totalHeat_eq_landauer_add_excess cycle]
  unfold cycleExcessHeat cycleExcessEntropy IsEfficientCycle
  have hT : bath.T ≠ 0 := bath.hT.ne'
  have hw0 := entropyProduction_nonneg cycle.write
  have hr0 := entropyProduction_nonneg cycle.reset
  constructor
  · intro h
    have hmul : bath.T * (entropyProduction cycle.write + entropyProduction cycle.reset) = 0 := by
      linarith
    have hsum : entropyProduction cycle.write + entropyProduction cycle.reset = 0 :=
      (mul_eq_zero.mp hmul).resolve_left hT
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hw, hr⟩
    rw [hw, hr, add_zero, mul_zero, add_zero]

/-- Constructive binary reset process with specified nonnegative excess heat `q ≥ 0` above the
Landauer floor `k_B T ln 2`. Setting `q = 0` yields an efficient (saturated) reset. -/
def excessBitReset (bath : ThermalBath) (blank : Bool) (q : ℝ) (hq : 0 ≤ q) :
    ThermodynamicProcess (Ω := Bool) bath where
  initial := ProbDist.uniformBit
  final := ProbDist.pointMass blank
  heat := landauerBitPrice bath + q
  second_law := by
    unfold gibbsEntropy ThermalBath.entropyChange landauerBitPrice ThermalBath.kT
    rw [shannonEntropy_pointMass, shannonEntropy_uniformBit]
    have hTpos : 0 < bath.T := bath.hT
    have hT : bath.T ≠ 0 := hTpos.ne'
    have hsimp : bath.k * 0 - bath.k * Real.log 2 +
        (bath.k * bath.T * Real.log 2 + q) / bath.T = q / bath.T := by
      field_simp [hT]
      ring
    rw [hsimp]
    exact div_nonneg hq hTpos.le

/-- Constructive binary write-and-reset cycle with zero write heat and specified excess heat
`q ≥ 0` above the Landauer floor `k_B T ln 2`. -/
def excessBitCycle (bath : ThermalBath) (q : ℝ) (hq : 0 ≤ q) :
    BitRegistrationCycle bath where
  blank := false
  write := idealBitCopy bath ProbDist.uniformBit false
  write_init := rfl
  write_final := rfl
  reset := excessBitReset bath false q hq
  reset_init := rfl
  reset_final := rfl

theorem excessBitCycle_totalHeat (bath : ThermalBath) (q : ℝ) (hq : 0 ≤ q) :
    (excessBitCycle bath q hq).totalHeat = landauerBitPrice bath + q := by
  simp [excessBitCycle, RegistrationCycle.totalHeat, idealBitCopy, excessBitReset]

/-- **Non-vacuity of `IsEfficientCycle`:** for every thermal bath `bath`, there exists an
efficient binary write-and-reset cycle dissipating exactly `k_B T ln 2`. -/
theorem exists_efficient_bitCycle (bath : ThermalBath) :
    ∃ cycle : BitRegistrationCycle bath,
      IsEfficientCycle cycle ∧ cycle.totalHeat = landauerBitPrice bath := by
  refine ⟨excessBitCycle bath 0 le_rfl, ?_, ?_⟩
  · exact (bitCycle_totalHeat_eq_landauer_iff_efficient _).mp (by
      simpa using excessBitCycle_totalHeat bath 0 le_rfl)
  · simpa using excessBitCycle_totalHeat bath 0 le_rfl

/-! ### Link to `RecordRequiresErasure`, `RecordPrice`, and `TimeFromReversibleWhole` -/

/-- A `RecordPrice.FiniteRegistrarRun` is **efficient (balanced, reversible-except-for-erasure)**
if every write (copy) stage and every reset (erasure) stage has zero excess entropy production. -/
def IsEfficientRun {Cell : Type*} [DecidableEq Cell] [Fintype Cell] {bath : ThermalBath}
    (R : FiniteRegistrarRun Cell bath) : Prop :=
  (∀ j, entropyProduction (R.writeProc j) = 0) ∧
  (∀ i, entropyProduction (R.resetProc i) = 0)

/-- **Full-memory registrar (no native blanks) heat per erased bit:**
on any finite shell register `Cell` starting full (`R.start = Finset.univ`, no native blanks via
`RecordRequiresErasure.no_native_blank_registrar`) and running a steady cycle (`R.final = Finset.univ`)
with `0 < writes` and `UniformCellReset`:
1. `writes = resets` (every received bit is erased, zero net storage),
2. energy dissipated per erased bit is bounded below by `k_B T ln 2`, and
3. under `IsEfficientRun R`, energy dissipated per erased bit equals `k_B T ln 2` identically. -/
theorem registrar_heat_per_erasedBit {Cell : Type*} [DecidableEq Cell] [Fintype Cell]
    {bath : ThermalBath} (R : FiniteRegistrarRun Cell bath)
    (hFull : R.start = Finset.univ) (hFinal : R.final = Finset.univ)
    (hUnif : R.UniformCellReset) (hWritesPos : 0 < SteadyRegistrar.writes R.ops) :
    SteadyRegistrar.writes R.ops = SteadyRegistrar.resets R.ops ∧
    landauerBitPrice bath ≤ R.totalHeat / (SteadyRegistrar.writes R.ops : ℝ) ∧
    (IsEfficientRun R →
      R.totalHeat / (SteadyRegistrar.writes R.ops : ℝ) = landauerBitPrice bath) := by
  have hNoStore := no_native_blanks_forces_zero_net_storage R hFull
  have hEqWR : SteadyRegistrar.writes R.ops = SteadyRegistrar.resets R.ops := hNoStore.2.1 hFinal
  have hHeatGe : (SteadyRegistrar.writes R.ops : ℝ) * landauerBitPrice bath ≤ R.totalHeat :=
    hNoStore.2.2 hUnif
  have hWposR : (0 : ℝ) < (SteadyRegistrar.writes R.ops : ℝ) := Nat.cast_pos.mpr hWritesPos
  have hFloor : landauerBitPrice bath ≤ R.totalHeat / (SteadyRegistrar.writes R.ops : ℝ) := by
    rw [le_div_iff₀ hWposR]
    linarith
  refine ⟨hEqWR, hFloor, fun hEff => ?_⟩
  have hWriteZero : R.writeHeat = 0 := by
    unfold FiniteRegistrarRun.writeHeat
    refine Finset.sum_eq_zero fun j _ => ?_
    have hj := (heat_eq_landauer_iff_zero_entropyProduction (R.writeProc j)).mpr (hEff.1 j)
    rw [R.write_init j, R.write_final j, shannonEntropy_prod_pointMass,
      shannonEntropy_copyDist, sub_self, mul_zero] at hj
    exact hj
  have hResetEq : R.resetHeat = (SteadyRegistrar.resets R.ops : ℝ) * landauerBitPrice bath := by
    unfold FiniteRegistrarRun.resetHeat
    calc
      ∑ i : Fin (SteadyRegistrar.resets R.ops), (R.resetProc i).heat
          = ∑ _i : Fin (SteadyRegistrar.resets R.ops), landauerBitPrice bath := by
              refine Finset.sum_congr rfl fun i _ => ?_
              have hi := (heat_eq_landauer_iff_zero_entropyProduction (R.resetProc i)).mpr (hEff.2 i)
              rw [hUnif i, R.reset_final i, shannonEntropy_uniformBit,
                shannonEntropy_pointMass, sub_zero] at hi
              exact hi
      _ = (SteadyRegistrar.resets R.ops : ℝ) * landauerBitPrice bath := by simp
  have hTot : R.totalHeat = (SteadyRegistrar.writes R.ops : ℝ) * landauerBitPrice bath := by
    unfold FiniteRegistrarRun.totalHeat
    rw [hWriteZero, zero_add, hResetEq, hEqWR]
  rw [hTot, mul_div_cancel_left₀ _ hWposR.ne']

/-- **Per-merged-bit Landauer floor via `TimeFromReversibleWhole.landauer_per_merge`:**
for any cut `(W, C)` coupled to `bath` through `CutThermodynamicBridge`, at any step `t` with
positive cut-clock advance `0 < cutTime W C t`, the total heat per merged bit is at least
`k_B T ln 2`, and equals `k_B T ln 2` when the bridge is tight (`erasedBits = cutTime`) and the
registrar run is efficient (`IsEfficientRun`). -/
theorem cutBridge_heat_per_mergedBit {Omega O M Cell : Type*}
    [Fintype M] [DecidableEq Cell] [Fintype Cell] {bath : ThermalBath}
    (W : ReversibleWhole Omega) (C : FiniteCut Omega O M)
    (bridge : CutThermodynamicBridge W C Cell bath) {t : ℕ}
    (hTimePos : 0 < cutTime W C t) :
    landauerBitPrice bath ≤ (bridge.run t).totalHeat / cutTime W C t ∧
    (IsEfficientRun (bridge.run t) →
      (bridge.run t).erasedBits = cutTime W C t →
      (bridge.run t).totalHeat / cutTime W C t = landauerBitPrice bath) := by
  have hL := (landauer_per_merge W C bridge t).2.1
  have hFloor : landauerBitPrice bath ≤ (bridge.run t).totalHeat / cutTime W C t := by
    rw [le_div_iff₀ hTimePos]
    exact hL
  refine ⟨hFloor, fun hEff hTight => ?_⟩
  have hWriteZero : (bridge.run t).writeHeat = 0 := by
    unfold FiniteRegistrarRun.writeHeat
    refine Finset.sum_eq_zero fun j _ => ?_
    have hj := (heat_eq_landauer_iff_zero_entropyProduction ((bridge.run t).writeProc j)).mpr (hEff.1 j)
    rw [(bridge.run t).write_init j, (bridge.run t).write_final j, shannonEntropy_prod_pointMass,
      shannonEntropy_copyDist, sub_self, mul_zero] at hj
    exact hj
  have hResetEq : (bridge.run t).resetHeat = bath.kT * (bridge.run t).erasedEntropy := by
    unfold FiniteRegistrarRun.resetHeat FiniteRegistrarRun.erasedEntropy
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (heat_eq_landauer_iff_zero_entropyProduction ((bridge.run t).resetProc i)).mpr (hEff.2 i)
  have hLogNe : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hTot : (bridge.run t).totalHeat = landauerBitPrice bath * cutTime W C t := by
    unfold FiniteRegistrarRun.totalHeat landauerBitPrice
    rw [hWriteZero, zero_add, hResetEq, ← hTight]
    unfold FiniteRegistrarRun.erasedBits
    field_simp [hLogNe]
  rw [hTot, mul_div_cancel_right₀ _ hTimePos.ne']

/-! ### Single-Bath Shell Cascade (No `eBit` Input, No K41 Input) -/

/-- **Single-bath shell cascade (`SingleBathCascade`):**
replaces `K41FromLedger.CascadeLedger`'s constant `eBit` input field with a single common thermal
bath `bath` and a per-shell binary write-and-reset erasure cycle `shellCycle n : BitRegistrationCycle bath`.
No shell-independence of energy-per-bit and no K41 scaling exponent is assumed anywhere in this
structure. -/
structure SingleBathCascade (bath : ThermalBath) where
  /-- Dyadic shell cascade `k_n = 2^n k₀`. -/
  cascade : ShellCascade
  /-- Zero-storage shell record ledger (no native blanks). -/
  ledger : ShellLedgerCut
  /-- Per-shell erasure cycle exchanging heat with the single common bath `bath`. -/
  shellCycle : ℕ → BitRegistrationCycle bath
  /-- Velocity amplitude `u_n > 0` at shell `n`. -/
  u : ℕ → ℝ
  hu : ∀ n, 0 < u n
  /-- Transfer time `τ_n > 0` at shell `n`. -/
  tau : ℕ → ℝ
  htau : ∀ n, 0 < tau n
  /-- Quadratic coupling timescale (`QuadraticMinimal`): `τ_n = 1 / (k_n u_n)`. -/
  quadratic_tau : ∀ n, tau n = 1 / (cascade.k n * u n)
  /-- Shell energy flux equals `(energy dissipated per erased bit at shell n) × (record flux)`. -/
  flux_eq : ∀ n, u n ^ 2 / tau n = (shellCycle n).totalHeat * ledger.fluxOut n
  /-- Kinematic viscosity `ν > 0` setting the per-mode reset rate `ν k²`. -/
  nu : ℝ
  hnu : 0 < nu

namespace SingleBathCascade

variable {bath : ThermalBath}

/-- Derived energy dissipated per erased bit at shell `n`: `(shellCycle n).totalHeat`. -/
def eBit (S : SingleBathCascade bath) (n : ℕ) : ℝ :=
  (S.shellCycle n).totalHeat

/-- Excess heat above the Landauer floor per erased bit at shell `n`. -/
def excessHeat (S : SingleBathCascade bath) (n : ℕ) : ℝ :=
  cycleExcessHeat (S.shellCycle n)

/-- Dimensionless excess dissipation factor `η_n := eBit n / (k_B T ln 2) ≥ 1` at shell `n`. -/
def excessFactor (S : SingleBathCascade bath) (n : ℕ) : ℝ :=
  S.eBit n / landauerBitPrice bath

/-- Landauer baseline energy flux `ε_L := (k_B T ln 2) · Π` transmitted through the cascade. -/
def landauerEps (S : SingleBathCascade bath) : ℝ :=
  landauerBitPrice bath * S.ledger.recordFlux

theorem landauerEps_pos (S : SingleBathCascade bath) : 0 < S.landauerEps :=
  mul_pos (landauerBitPrice_pos bath) S.ledger.recordFlux_pos

/-- Shell `n`'s actual energy flux `ε_n := eBit n · Π`. -/
def shellEps (S : SingleBathCascade bath) (n : ℕ) : ℝ :=
  S.eBit n * S.ledger.recordFlux

/-- Integral length scale `L := 1 / k₀`. -/
def integralLength (S : SingleBathCascade bath) : ℝ :=
  1 / S.cascade.k₀

theorem integralLength_pos (S : SingleBathCascade bath) : 0 < S.integralLength :=
  div_pos one_pos S.cascade.hk₀

/-- Integral velocity amplitude `U := u 0`. -/
def integralVelocity (S : SingleBathCascade bath) : ℝ :=
  S.u 0

theorem integralVelocity_pos (S : SingleBathCascade bath) : 0 < S.integralVelocity :=
  S.hu 0

/-- Reynolds number `Re := U L / ν`. -/
def reynolds (S : SingleBathCascade bath) : ℝ :=
  S.integralVelocity * S.integralLength / S.nu

theorem reynolds_pos (S : SingleBathCascade bath) : 0 < S.reynolds :=
  div_pos (mul_pos S.integralVelocity_pos S.integralLength_pos) S.hnu

/-- **Exact decomposition of `eBit n`:** `eBit n = k_B T ln 2 + excessHeat n` with `excessHeat n ≥ 0`. -/
theorem eBit_eq_landauer_add_excess (S : SingleBathCascade bath) (n : ℕ) :
    S.eBit n = landauerBitPrice bath + S.excessHeat n :=
  bitCycle_totalHeat_eq_landauer_add_excess (S.shellCycle n)

theorem excessHeat_nonneg (S : SingleBathCascade bath) (n : ℕ) : 0 ≤ S.excessHeat n :=
  cycleExcessHeat_nonneg (S.shellCycle n)

/-- **Unconditional Landauer lower bound at every shell `n`:**
`k_B T ln 2 ≤ eBit n`, purely from the Second Law at the single common bath. -/
theorem eBit_ge_landauer (S : SingleBathCascade bath) (n : ℕ) :
    landauerBitPrice bath ≤ S.eBit n :=
  (S.shellCycle n).totalHeat_ge_landauer

theorem eBit_pos (S : SingleBathCascade bath) (n : ℕ) : 0 < S.eBit n :=
  lt_of_lt_of_le (landauerBitPrice_pos bath) (S.eBit_ge_landauer n)

theorem excessFactor_ge_one (S : SingleBathCascade bath) (n : ℕ) : 1 ≤ S.excessFactor n := by
  unfold excessFactor
  rw [one_le_div (landauerBitPrice_pos bath)]
  exact S.eBit_ge_landauer n

theorem excessFactor_pos (S : SingleBathCascade bath) (n : ℕ) : 0 < S.excessFactor n :=
  lt_of_lt_of_le zero_lt_one (S.excessFactor_ge_one n)

theorem eBit_eq_excessFactor_mul_landauer (S : SingleBathCascade bath) (n : ℕ) :
    S.eBit n = S.excessFactor n * landauerBitPrice bath := by
  unfold excessFactor
  rw [div_mul_cancel₀ _ (landauerBitPrice_pos bath).ne']

theorem shellEps_pos (S : SingleBathCascade bath) (n : ℕ) : 0 < S.shellEps n :=
  mul_pos (S.eBit_pos n) S.ledger.recordFlux_pos

theorem shellEps_eq_excessFactor_mul_landauerEps (S : SingleBathCascade bath) (n : ℕ) :
    S.shellEps n = S.excessFactor n * S.landauerEps := by
  unfold shellEps landauerEps
  rw [S.eBit_eq_excessFactor_mul_landauer n]
  ring

/-- Every shell satisfies `u_n² / τ_n = shellEps n`, using `ShellLedgerCut.constant_record_flux`. -/
theorem shell_flux_eq_shellEps (S : SingleBathCascade bath) (n : ℕ) :
    S.u n ^ 2 / S.tau n = S.shellEps n := by
  rw [S.flux_eq n, (S.ledger.constant_record_flux n).1]
  rfl

/-- General per-shell amplitude formula (no efficiency assumed):
`u_n = (excessFactor n · ε_L / k_n)^(1/3)`. -/
theorem shell_amplitude_general (S : SingleBathCascade bath) (n : ℕ) :
    S.u n = (S.excessFactor n * S.landauerEps / S.cascade.k n) ^ ((1 : ℝ) / 3) := by
  rw [← S.shellEps_eq_excessFactor_mul_landauerEps n]
  exact amplitude_of_quadratic_flux (S.cascade.k_pos n) (S.hu n) (S.shellEps_pos n)
    (S.quadratic_tau n) (S.shell_flux_eq_shellEps n)

/-- General per-shell transfer-time formula (no efficiency assumed):
`τ_n = (excessFactor n · ε_L)^(-1/3) k_n^(-2/3)`. -/
theorem shell_tau_general (S : SingleBathCascade bath) (n : ℕ) :
    S.tau n =
      (S.excessFactor n * S.landauerEps) ^ (-((1 : ℝ) / 3)) *
        (S.cascade.k n) ^ (-((2 : ℝ) / 3)) := by
  rw [← S.shellEps_eq_excessFactor_mul_landauerEps n]
  exact tau_of_quadratic_flux (S.cascade.k_pos n) (S.hu n) (S.shellEps_pos n)
    (S.quadratic_tau n) (S.shell_flux_eq_shellEps n)

/-- **Named residual hypothesis (`IsEfficientCascade`):**
the cascade is balanced and reversible-except-for-erasure: every shell's write-and-reset cycle
has zero excess entropy production (`σ_write = 0` and `σ_reset = 0`). -/
def IsEfficientCascade (S : SingleBathCascade bath) : Prop :=
  ∀ n : ℕ, IsEfficientCycle (S.shellCycle n)

/-- **Part (1a) — Efficient cascade forces `eBit n = k_B T ln 2` for every shell `n` (iff):** -/
theorem eBit_eq_landauer_iff_efficient (S : SingleBathCascade bath) :
    (∀ n : ℕ, S.eBit n = landauerBitPrice bath) ↔ S.IsEfficientCascade := by
  constructor
  · intro h n
    exact (bitCycle_totalHeat_eq_landauer_iff_efficient (S.shellCycle n)).mp (h n)
  · intro h n
    exact (bitCycle_totalHeat_eq_landauer_iff_efficient (S.shellCycle n)).mpr (h n)

theorem eBit_eq_landauer_of_efficient (S : SingleBathCascade bath)
    (hEff : S.IsEfficientCascade) (n : ℕ) :
    S.eBit n = bath.kT * Real.log 2 :=
  (S.eBit_eq_landauer_iff_efficient).mpr hEff n

/-- **Part (1b) — Constancy of `eBit` across shells derived from a single bath + efficiency:** -/
theorem eBit_const_of_efficient (S : SingleBathCascade bath)
    (hEff : S.IsEfficientCascade) (m n : ℕ) :
    S.eBit m = S.eBit n := by
  rw [S.eBit_eq_landauer_of_efficient hEff m, S.eBit_eq_landauer_of_efficient hEff n]

/-- **Part (1c) — Deriving `K41FromLedger.CascadeLedger` (with `eBit := k_B T ln 2` derived):** -/
def toCascadeLedger (S : SingleBathCascade bath) (hEff : S.IsEfficientCascade) :
    CascadeLedger where
  cascade := S.cascade
  ledger := S.ledger
  eBit := landauerBitPrice bath
  heBit := landauerBitPrice_pos bath
  u := S.u
  hu := S.hu
  tau := S.tau
  htau := S.htau
  quadratic_tau := S.quadratic_tau
  flux_eq := fun n => by
    rw [S.flux_eq n]
    change S.eBit n * S.ledger.fluxOut n = landauerBitPrice bath * S.ledger.fluxOut n
    rw [S.eBit_eq_landauer_of_efficient hEff n]
    rfl
  nu := S.nu
  hnu := S.hnu

/-- The derived `CascadeLedger` has `eBit = k_B T ln 2`, `eps = (k_B T ln 2) · Π`, and the exact
`1/3` amplitude, `2/3` transfer-time, and `3/4` Reynolds cutoff laws. -/
theorem efficient_cascade_derives_k41 (S : SingleBathCascade bath)
    (hEff : S.IsEfficientCascade) :
    let CL := S.toCascadeLedger hEff
    CL.eBit = bath.kT * Real.log 2 ∧
    CL.eps = (bath.kT * Real.log 2) * S.ledger.recordFlux ∧
    (∀ n : ℕ, S.u n = (S.landauerEps / S.cascade.k n) ^ ((1 : ℝ) / 3)) ∧
    (∀ n : ℕ, S.tau n = S.landauerEps ^ (-((1 : ℝ) / 3)) * (S.cascade.k n) ^ (-((2 : ℝ) / 3))) ∧
    (∀ k_d : ℝ, 0 < k_d →
      (resetRate S.nu k_d = 1 / derivedTau S.landauerEps k_d ↔
        k_d * S.integralLength = S.reynolds ^ ((3 : ℝ) / 4))) := by
  dsimp only
  refine ⟨rfl, rfl, fun n => (S.toCascadeLedger hEff).shell_amplitude_eq n,
    fun n => (S.toCascadeLedger hEff).shell_tau_eq n, fun k_d hk_d => ?_⟩
  exact ((S.toCascadeLedger hEff).cutoff_balance_iff_reynolds hk_d).2

/-! ## Section 2: Inefficient Cascades, `1/3` Survival `↔` Shell-Independence, and `k_n^β` Law -/

/-- **Shell-independent excess dissipation (`IsUniformExcess`):**
every shell carries the same excess dissipation factor `η_n = c` (with `c ≥ 1` forced by
Landauer's bound). Efficient cascades are the special case `c = 1`. -/
def IsUniformExcess (S : SingleBathCascade bath) : Prop :=
  ∃ c : ℝ, ∀ n : ℕ, S.excessFactor n = c

/-- Every efficient cascade has uniform excess factor `1`. -/
theorem isUniformExcess_of_efficient (S : SingleBathCascade bath)
    (hEff : S.IsEfficientCascade) :
    S.IsUniformExcess := by
  refine ⟨1, fun n => ?_⟩
  unfold excessFactor
  rw [S.eBit_eq_landauer_of_efficient hEff n]
  exact div_self (landauerBitPrice_pos bath).ne'

/-- Under `IsUniformExcess`, `SingleBathCascade` still yields a `CascadeLedger` with constant
`eBit = S.eBit 0 = excessFactor 0 * (k_B T ln 2)`. -/
def toCascadeLedger_of_uniformExcess (S : SingleBathCascade bath)
    (hUnif : S.IsUniformExcess) :
    CascadeLedger where
  cascade := S.cascade
  ledger := S.ledger
  eBit := S.eBit 0
  heBit := S.eBit_pos 0
  u := S.u
  hu := S.hu
  tau := S.tau
  htau := S.htau
  quadratic_tau := S.quadratic_tau
  flux_eq := fun n => by
    obtain ⟨c, hc⟩ := hUnif
    rw [S.flux_eq n]
    change S.eBit n * S.ledger.fluxOut n = S.eBit 0 * S.ledger.fluxOut n
    rw [S.eBit_eq_excessFactor_mul_landauer n, S.eBit_eq_excessFactor_mul_landauer 0, hc n, hc 0]
  nu := S.nu
  hnu := S.hnu

/-- **Part (2a) — Exact equivalence (`one_third_law_iff_uniform_excess`):**
for any single-bath cascade `S` (efficient or inefficient), the following are equivalent:
1. the `1/3` velocity scaling law holds (`∃ C, ∀ n, u n = C * (k n)^(-(1/3))`),
2. there exists a constant effective energy flux `ε_eff > 0` with `u_n = (ε_eff / k_n)^(1/3)`,
3. the excess dissipation factor `excessFactor n = eBit n / (k_B T ln 2)` is shell-independent
   (`S.IsUniformExcess`). -/
theorem one_third_law_iff_uniform_excess (S : SingleBathCascade bath) :
    (∃ C : ℝ, ∀ n : ℕ, S.u n = C * (S.cascade.k n) ^ (-((1 : ℝ) / 3))) ↔
      S.IsUniformExcess := by
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C ^ (3 : ℕ) / S.landauerEps, fun n => ?_⟩
    have hkn := S.cascade.k_pos n
    have hkn_ne := hkn.ne'
    have hflux := S.shell_flux_eq_shellEps n
    rw [S.quadratic_tau n, S.shellEps_eq_excessFactor_mul_landauerEps n] at hflux
    have hku3 : S.cascade.k n * (S.u n) ^ (3 : ℕ) = S.excessFactor n * S.landauerEps := by
      have h1 : S.u n ^ 2 / (1 / (S.cascade.k n * S.u n)) = S.cascade.k n * (S.u n) ^ (3 : ℕ) := by
        field_simp [(mul_pos hkn (S.hu n)).ne']
      linarith
    have hu3 : (S.u n) ^ (3 : ℕ) = C ^ (3 : ℕ) * (S.cascade.k n)⁻¹ := by
      rw [hC n, mul_pow]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul hkn.le]
      have hexp : -((1 : ℝ) / 3) * (3 : ℕ) = (-1 : ℝ) := by norm_num
      rw [hexp, Real.rpow_neg_one]
    have hC3 : S.excessFactor n * S.landauerEps = C ^ (3 : ℕ) := by
      rw [hu3] at hku3
      have hcancel : S.cascade.k n * (C ^ (3 : ℕ) * (S.cascade.k n)⁻¹) = C ^ (3 : ℕ) := by
        field_simp [hkn_ne]
      linarith
    exact (eq_div_iff S.landauerEps_pos.ne').mpr hC3
  · intro hUnif
    let CL := S.toCascadeLedger_of_uniformExcess hUnif
    refine ⟨CL.eps ^ ((1 : ℝ) / 3), fun n => ?_⟩
    have hamp := CL.shell_amplitude_eq n
    change S.u n = (CL.eps / S.cascade.k n) ^ ((1 : ℝ) / 3) at hamp
    rw [hamp, Real.div_rpow CL.eps_pos.le (S.cascade.k_pos n).le, div_eq_mul_inv,
      ← Real.rpow_neg (S.cascade.k_pos n).le]

/-- Companion form of `one_third_law_iff_uniform_excess` stated in terms of an effective constant
energy flux `ε_eff > 0` (`u_n = (ε_eff / k_n)^(1/3)`), plus the `3/4` cutoff survival. -/
theorem one_third_flux_law_iff_uniform_excess (S : SingleBathCascade bath) :
    (∃ ε_eff : ℝ, 0 < ε_eff ∧ ∀ n : ℕ, S.u n = (ε_eff / S.cascade.k n) ^ ((1 : ℝ) / 3)) ↔
      S.IsUniformExcess := by
  constructor
  · rintro ⟨ε_eff, hε, hlaw⟩
    refine (S.one_third_law_iff_uniform_excess).mp ⟨ε_eff ^ ((1 : ℝ) / 3), fun n => ?_⟩
    rw [hlaw n, Real.div_rpow hε.le (S.cascade.k_pos n).le, div_eq_mul_inv,
      ← Real.rpow_neg (S.cascade.k_pos n).le]
  · intro hUnif
    let CL := S.toCascadeLedger_of_uniformExcess hUnif
    exact ⟨CL.eps, CL.eps_pos, fun n => CL.shell_amplitude_eq n⟩

/-- Under `IsUniformExcess`, the `3/4` Reynolds cutoff law still holds identically (the constant
excess factor `c ≥ 1` is absorbed into `U = u₀` and `ε = c · ε_L = U³ / L`). -/
theorem cutoff_law_survives_of_uniformExcess (S : SingleBathCascade bath)
    (hUnif : S.IsUniformExcess) {k_d : ℝ} (hk_d : 0 < k_d) :
    resetRate S.nu k_d = 1 / derivedTau (S.excessFactor 0 * S.landauerEps) k_d ↔
      k_d * S.integralLength = S.reynolds ^ ((3 : ℝ) / 4) := by
  have hCL := ((S.toCascadeLedger_of_uniformExcess hUnif).cutoff_balance_iff_reynolds hk_d).2
  have heps : (S.toCascadeLedger_of_uniformExcess hUnif).eps =
      S.excessFactor 0 * S.landauerEps := by
    change S.eBit 0 * S.ledger.recordFlux = S.excessFactor 0 * (landauerBitPrice bath * S.ledger.recordFlux)
    rw [S.eBit_eq_excessFactor_mul_landauer 0]
    ring
  rw [heps] at hCL
  exact hCL

/-- **Part (2b) — Exact corrected scaling when excess dissipation scales as `k_n^β`:**
if `excessFactor n = c₀ * (k_n / k₀)^β` with `0 < c₀`, then:
- `u_n = u_0 * (k_n / k₀)^(-(1 - β) / 3)` (exact exponent `-(1 - β) / 3`),
- `τ_n = τ_0 * (k_n / k₀)^(-(2 + β) / 3)` (exact exponent `-(2 + β) / 3`),
- the velocity exponent equals `-1 / 3` **if and only if** `β = 0`. -/
theorem power_law_excess_scaling (S : SingleBathCascade bath) {c₀ β : ℝ} (hc₀ : 0 < c₀)
    (hPow : ∀ n : ℕ, S.excessFactor n = c₀ * (S.cascade.k n / S.cascade.k₀) ^ β) :
    (∀ n : ℕ, S.u n = S.u 0 * (S.cascade.k n / S.cascade.k₀) ^ (-((1 - β) / 3))) ∧
    (∀ n : ℕ, S.tau n = S.tau 0 * (S.cascade.k n / S.cascade.k₀) ^ (-((2 + β) / 3))) ∧
    (-((1 - β) / 3) = -((1 : ℝ) / 3) ↔ β = 0) := by
  have hk₀ := S.cascade.hk₀
  have hεL := S.landauerEps_pos
  have hc0ε : 0 < c₀ * S.landauerEps := mul_pos hc₀ hεL
  have h0ratio : S.cascade.k 0 / S.cascade.k₀ = 1 := by
    rw [S.cascade.k_zero, div_self hk₀.ne']
  have hex0 : S.excessFactor 0 = c₀ := by
    rw [hPow 0, h0ratio, Real.one_rpow, mul_one]
  have hu0 : S.u 0 = (c₀ * S.landauerEps / S.cascade.k₀) ^ ((1 : ℝ) / 3) := by
    have h := S.shell_amplitude_general 0
    rwa [hex0, S.cascade.k_zero] at h
  have htau0 : S.tau 0 = (c₀ * S.landauerEps) ^ (-((1 : ℝ) / 3)) * S.cascade.k₀ ^ (-((2 : ℝ) / 3)) := by
    have h := S.shell_tau_general 0
    rwa [hex0, S.cascade.k_zero] at h
  refine ⟨fun n => ?_, fun n => ?_, ⟨fun h => by linarith, fun h => by rw [h]; norm_num⟩⟩
  · have hkn := S.cascade.k_pos n
    have hrPos : 0 < S.cascade.k n / S.cascade.k₀ := div_pos hkn hk₀
    have hamp := S.shell_amplitude_general n
    rw [hPow n] at hamp
    have hsplit :
        c₀ * (S.cascade.k n / S.cascade.k₀) ^ β * S.landauerEps / S.cascade.k n =
          (c₀ * S.landauerEps / S.cascade.k₀) * (S.cascade.k n / S.cascade.k₀) ^ (β - 1) := by
      rw [Real.rpow_sub hrPos, Real.rpow_one]
      field_simp [hk₀.ne', hkn.ne']
    rw [hamp, hsplit, Real.mul_rpow (div_pos hc0ε hk₀).le (Real.rpow_pos_of_pos hrPos _).le,
      ← hu0, ← Real.rpow_mul hrPos.le]
    congr 2
    ring
  · have hkn := S.cascade.k_pos n
    have hrPos : 0 < S.cascade.k n / S.cascade.k₀ := div_pos hkn hk₀
    have htau := S.shell_tau_general n
    rw [hPow n] at htau
    have hkn_eq : S.cascade.k n = S.cascade.k₀ * (S.cascade.k n / S.cascade.k₀) := by
      field_simp [hk₀.ne']
    rw [htau]
    have hprod1 :
        (c₀ * (S.cascade.k n / S.cascade.k₀) ^ β * S.landauerEps) ^ (-((1 : ℝ) / 3)) =
          (c₀ * S.landauerEps) ^ (-((1 : ℝ) / 3)) *
            (S.cascade.k n / S.cascade.k₀) ^ (-(β / 3)) := by
      have hcomm : c₀ * (S.cascade.k n / S.cascade.k₀) ^ β * S.landauerEps =
          (c₀ * S.landauerEps) * (S.cascade.k n / S.cascade.k₀) ^ β := by ring
      rw [hcomm, Real.mul_rpow hc0ε.le (Real.rpow_pos_of_pos hrPos _).le,
        ← Real.rpow_mul hrPos.le]
      congr 2
      ring
    have hprod2 :
        (S.cascade.k n) ^ (-((2 : ℝ) / 3)) =
          S.cascade.k₀ ^ (-((2 : ℝ) / 3)) *
            (S.cascade.k n / S.cascade.k₀) ^ (-((2 : ℝ) / 3)) := by
      conv_lhs => rw [hkn_eq]
      rw [Real.mul_rpow hk₀.le hrPos.le]
    rw [hprod1, hprod2, htau0]
    have hcomb :
        (S.cascade.k n / S.cascade.k₀) ^ (-(β / 3)) *
            (S.cascade.k n / S.cascade.k₀) ^ (-((2 : ℝ) / 3)) =
          (S.cascade.k n / S.cascade.k₀) ^ (-((2 + β) / 3)) := by
      rw [← Real.rpow_add hrPos]
      congr 1
      ring
    calc
      (c₀ * S.landauerEps) ^ (-((1 : ℝ) / 3)) *
            (S.cascade.k n / S.cascade.k₀) ^ (-(β / 3)) *
          (S.cascade.k₀ ^ (-((2 : ℝ) / 3)) *
            (S.cascade.k n / S.cascade.k₀) ^ (-((2 : ℝ) / 3)))
          = (c₀ * S.landauerEps) ^ (-((1 : ℝ) / 3)) * S.cascade.k₀ ^ (-((2 : ℝ) / 3)) *
              ((S.cascade.k n / S.cascade.k₀) ^ (-(β / 3)) *
                (S.cascade.k n / S.cascade.k₀) ^ (-((2 : ℝ) / 3))) := by ring
      _ = (c₀ * S.landauerEps) ^ (-((1 : ℝ) / 3)) * S.cascade.k₀ ^ (-((2 : ℝ) / 3)) *
            (S.cascade.k n / S.cascade.k₀) ^ (-((2 + β) / 3)) := by rw [hcomb]

/-- **Part (2c) — Exact corrected cutoff Reynolds exponent under `k_n^β` excess:**
with transfer time `τ_β(k) = (L / U) · (k L)^(-(2 + β) / 3)` (derived from `excessFactor ~ k^β`
above) and `β < 4`, the viscous reset balance `ν k_d² = 1 / τ_β(k_d)` holds **if and only if**
`k_d L = Re^(3 / (4 - β))`. The cutoff exponent equals `3 / 4` **if and only if** `β = 0`. -/
theorem power_law_excess_cutoff_iff {U L nu k_d β : ℝ}
    (hU : 0 < U) (hL : 0 < L) (hnu : 0 < nu) (hk : 0 < k_d) (hβ : β < 4) :
    let τ_β : ℝ → ℝ := fun k => (L / U) * (k * L) ^ (-((2 + β) / 3))
    let Re := U * L / nu
    (resetRate nu k_d = 1 / τ_β k_d ↔ k_d * L = Re ^ (3 / (4 - β))) ∧
    (3 / (4 - β) = (3 : ℝ) / 4 ↔ β = 0) := by
  dsimp only [resetRate]
  have h4mβ : 0 < 4 - β := by linarith
  have hkL : 0 < k_d * L := mul_pos hk hL
  have hRe : 0 < U * L / nu := div_pos (mul_pos hU hL) hnu
  have hinv : 1 / ((L / U) * (k_d * L) ^ (-((2 + β) / 3))) =
      (U / L) * (k_d * L) ^ ((2 + β) / 3) := by
    rw [one_div, mul_inv, inv_div, ← Real.rpow_neg hkL.le, neg_neg]
  have hnorm : nu * k_d ^ 2 = (U / L) * (k_d * L) ^ ((2 + β) / 3) ↔
      (k_d * L) ^ (2 : ℝ) = (U * L / nu) * (k_d * L) ^ ((2 + β) / 3) := by
    rw [Real.rpow_two]
    have hscale : 0 < L ^ 2 / nu := div_pos (pow_pos hL 2) hnu
    have hlhs : (nu * k_d ^ 2) * (L ^ 2 / nu) = (k_d * L) ^ 2 := by
      field_simp [hnu.ne']
    have hrhs : ((U / L) * (k_d * L) ^ ((2 + β) / 3)) * (L ^ 2 / nu) =
        (U * L / nu) * (k_d * L) ^ ((2 + β) / 3) := by
      field_simp [hL.ne', hnu.ne']
    rw [← hlhs, ← hrhs]
    exact ⟨fun h => by rw [h], fun h => mul_right_cancel₀ hscale.ne' h⟩
  have hpow_pos : 0 < (k_d * L) ^ ((2 + β) / 3) := Real.rpow_pos_of_pos hkL _
  have hsplit : (k_d * L) ^ (2 : ℝ) =
      (k_d * L) ^ ((4 - β) / 3) * (k_d * L) ^ ((2 + β) / 3) := by
    rw [← Real.rpow_add hkL]
    congr 1
    ring
  have hexp_inv1 : ((4 - β) / 3) * (3 / (4 - β)) = 1 := by
    field_simp [h4mβ.ne']
  have hexp_inv2 : (3 / (4 - β)) * ((4 - β) / 3) = 1 := by
    field_simp [h4mβ.ne']
  constructor
  · rw [hinv, hnorm]
    constructor
    · intro h
      rw [hsplit] at h
      have h1 : (k_d * L) ^ ((4 - β) / 3) = U * L / nu :=
        mul_right_cancel₀ hpow_pos.ne' h
      calc
        k_d * L = (k_d * L) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ = (k_d * L) ^ (((4 - β) / 3) * (3 / (4 - β))) := by rw [hexp_inv1]
        _ = ((k_d * L) ^ ((4 - β) / 3)) ^ (3 / (4 - β)) := Real.rpow_mul hkL.le _ _
        _ = (U * L / nu) ^ (3 / (4 - β)) := by rw [h1]
    · intro h
      have h1 : (k_d * L) ^ ((4 - β) / 3) = U * L / nu := by
        rw [h, ← Real.rpow_mul hRe.le, hexp_inv2, Real.rpow_one]
      rw [hsplit, h1]
  · constructor
    · intro h
      have hcross := (div_eq_div_iff h4mβ.ne' (by norm_num : (4 : ℝ) ≠ 0)).mp h
      linarith
    · intro h0
      rw [h0]
      norm_num

/-- Auxiliary Bernoulli inequality used for Landauer admissibility of infinite power-law excess. -/
theorem one_add_mul_le_pow_aux {x : ℝ} (hx : 0 ≤ x) :
    ∀ n : ℕ, 1 + (n : ℝ) * x ≤ (1 + x) ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := one_add_mul_le_pow_aux hx n
    have h1x : 0 ≤ 1 + x := by linarith
    have hmul : (1 + (n : ℝ) * x) * (1 + x) ≤ (1 + x) ^ n * (1 + x) :=
      mul_le_mul_of_nonneg_right ih h1x
    have hnx2 : 0 ≤ (n : ℝ) * x ^ 2 := mul_nonneg (Nat.cast_nonneg n) (sq_nonneg x)
    push_cast
    rw [pow_succ]
    linarith

/-- **Part (2d) — Landauer admissibility of power-law excess on an infinite cascade:**
if a `SingleBathCascade` has `excessFactor n = c₀ * (k_n / k₀)^β` for every shell `n : ℕ`, then
the Landauer bound `1 ≤ excessFactor n` forces `1 ≤ c₀` and `0 ≤ β`. (In particular, excess
dissipation per bit cannot decay as a negative power of `k_n` without eventually violating
Landauer's Second Law floor.) -/
theorem power_law_excess_landauer_admissible (S : SingleBathCascade bath) {c₀ β : ℝ}
    (hPow : ∀ n : ℕ, S.excessFactor n = c₀ * (S.cascade.k n / S.cascade.k₀) ^ β) :
    1 ≤ c₀ ∧ 0 ≤ β := by
  have hk₀ := S.cascade.hk₀
  have hc0 : 1 ≤ c₀ := by
    have h0 := S.excessFactor_ge_one 0
    rw [hPow 0, S.cascade.k_zero, div_self hk₀.ne', Real.one_rpow, mul_one] at h0
    exact h0
  refine ⟨hc0, ?_⟩
  by_contra hneg
  push Not at hneg
  have hposβ : 0 < -β := by linarith
  have hbase : 1 < (2 : ℝ) ^ (-β) := Real.one_lt_rpow one_lt_two hposβ
  set δ := (2 : ℝ) ^ (-β) - 1
  have hδ : 0 < δ := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (c₀ / δ)
  have hc0_lt : c₀ < ((2 : ℝ) ^ (-β)) ^ n := by
    have hbern := one_add_mul_le_pow_aux hδ.le n
    have h1δ : 1 + δ = (2 : ℝ) ^ (-β) := by ring
    rw [h1δ] at hbern
    have hmul : c₀ < (n : ℝ) * δ := (div_lt_iff₀ hδ).mp hn
    linarith
  have hkratio : S.cascade.k n / S.cascade.k₀ = (2 : ℝ) ^ n := by
    unfold ShellCascade.k
    field_simp [hk₀.ne']
  have hpow_eq : ((2 : ℝ) ^ n) ^ β = (((2 : ℝ) ^ (-β)) ^ n)⁻¹ := by
    have h2pos : (0 : ℝ) < 2 := two_pos
    have h1 : ((2 : ℝ) ^ n) ^ β = (2 : ℝ) ^ ((n : ℝ) * β) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h2pos.le]
    have h2 : ((2 : ℝ) ^ (-β)) ^ n = (2 : ℝ) ^ ((n : ℝ) * (-β)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h2pos.le]
      congr 1
      ring
    rw [h1, h2, ← Real.rpow_neg h2pos.le]
    congr 1
    ring
  have hge := S.excessFactor_ge_one n
  rw [hPow n, hkratio, hpow_eq] at hge
  have hpowPos : 0 < ((2 : ℝ) ^ (-β)) ^ n := pow_pos (by linarith) n
  have hle : ((2 : ℝ) ^ (-β)) ^ n ≤ c₀ := by
    have := mul_le_mul_of_nonneg_right hge hpowPos.le
    rw [one_mul, mul_assoc, inv_mul_cancel₀ hpowPos.ne', mul_one] at this
    exact this
  linarith

/-- **Part (2e) — Explicit constructive countermodel for shell-dependent excess `k_n^β`:**
for any thermal bath `bath`, dyadic cascade `C`, positive flux `Π₀ > 0`, viscosity `ν > 0`,
baseline excess `c₀ ≥ 1`, and exponent `β > 0`, there exists a valid `SingleBathCascade bath`
(every shell obeying `ThermodynamicProcess.second_law`) with `excessFactor n = c₀ * (k_n / k₀)^β`,
which strictly breaks the `1/3` law into the exact `-(1 - β) / 3` amplitude law and `-(2 + β) / 3`
transfer-time law, and for `β < 4` shifts the Reynolds cutoff exponent strictly from `3 / 4` to
`3 / (4 - β)`. -/
theorem countermodel_power_law_excess (bath : ThermalBath) (C : ShellCascade)
    {Pi₀ nu c₀ β : ℝ} (hPi₀ : 0 < Pi₀) (hnu : 0 < nu) (hc₀ : 1 ≤ c₀) (hβ : 0 < β) :
    ∃ S : SingleBathCascade bath,
      S.cascade = C ∧
      S.ledger.recordFlux = Pi₀ ∧
      S.nu = nu ∧
      (∀ n : ℕ, S.excessFactor n = c₀ * (C.k n / C.k₀) ^ β) ∧
      (∀ n : ℕ, S.u n = S.u 0 * (C.k n / C.k₀) ^ (-((1 - β) / 3))) ∧
      (∀ n : ℕ, S.tau n = S.tau 0 * (C.k n / C.k₀) ^ (-((2 + β) / 3))) ∧
      -((1 - β) / 3) ≠ -((1 : ℝ) / 3) ∧
      ¬ ∃ A : ℝ, ∀ n : ℕ, S.u n = A * (C.k n) ^ (-((1 : ℝ) / 3)) := by
  have hk₀ := C.hk₀
  have h2pos : (0 : ℝ) < 2 := two_pos
  have hLpos : 0 < landauerBitPrice bath := landauerBitPrice_pos bath
  have hη_ge_one : ∀ n : ℕ, 1 ≤ c₀ * (C.k n / C.k₀) ^ β := by
    intro n
    have hkratio : C.k n / C.k₀ = (2 : ℝ) ^ n := by
      unfold ShellCascade.k
      field_simp [hk₀.ne']
    rw [hkratio]
    have hpow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    have hrpow_ge : (1 : ℝ) ≤ ((2 : ℝ) ^ n) ^ β := Real.one_le_rpow hpow_ge hβ.le
    nlinarith
  have hq_nonneg : ∀ n : ℕ, 0 ≤ (c₀ * (C.k n / C.k₀) ^ β - 1) * landauerBitPrice bath := fun n =>
    mul_nonneg (sub_nonneg.mpr (hη_ge_one n)) hLpos.le
  let ledger : ShellLedgerCut :=
    { fluxIn := fun _ => Pi₀
      fluxOut := fun _ => Pi₀
      storedRate := fun _ => 0
      hfluxIn0 := hPi₀
      chain_link := fun _ => rfl
      balance := fun _ => by ring
      no_storage := fun _ => rfl }
  let shellCycle : ℕ → BitRegistrationCycle bath := fun n =>
    excessBitCycle bath ((c₀ * (C.k n / C.k₀) ^ β - 1) * landauerBitPrice bath) (hq_nonneg n)
  have hcycleHeat : ∀ n : ℕ,
      (shellCycle n).totalHeat = c₀ * (C.k n / C.k₀) ^ β * landauerBitPrice bath := fun n => by
    dsimp only [shellCycle]
    rw [excessBitCycle_totalHeat]
    ring
  have hcyclePos : ∀ n : ℕ, 0 < (shellCycle n).totalHeat := fun n =>
    lt_of_lt_of_le hLpos (shellCycle n).totalHeat_ge_landauer
  let u : ℕ → ℝ := fun n => ((shellCycle n).totalHeat * Pi₀ / C.k n) ^ ((1 : ℝ) / 3)
  let tau : ℕ → ℝ := fun n => 1 / (C.k n * u n)
  have hu_pos : ∀ n : ℕ, 0 < u n := fun n =>
    Real.rpow_pos_of_pos (div_pos (mul_pos (hcyclePos n) hPi₀) (C.k_pos n)) _
  have htau_pos : ∀ n : ℕ, 0 < tau n := fun n =>
    div_pos one_pos (mul_pos (C.k_pos n) (hu_pos n))
  have hflux : ∀ n : ℕ, u n ^ 2 / tau n = (shellCycle n).totalHeat * ledger.fluxOut n := fun n => by
    have hkn := C.k_pos n
    have hbase : 0 < (shellCycle n).totalHeat * Pi₀ / C.k n :=
      div_pos (mul_pos (hcyclePos n) hPi₀) hkn
    have hrec : u n ^ 2 / tau n = C.k n * (u n) ^ (3 : ℕ) := by
      dsimp only [tau]
      field_simp [(mul_pos hkn (hu_pos n)).ne']
    have hcube : (u n) ^ (3 : ℕ) = (shellCycle n).totalHeat * Pi₀ / C.k n := by
      dsimp only [u]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hbase.le]
      norm_num
    rw [hrec, hcube]
    change C.k n * ((shellCycle n).totalHeat * Pi₀ / C.k n) = (shellCycle n).totalHeat * Pi₀
    field_simp [hkn.ne']
  let S : SingleBathCascade bath :=
    { cascade := C
      ledger := ledger
      shellCycle := shellCycle
      u := u
      hu := hu_pos
      tau := tau
      htau := htau_pos
      quadratic_tau := fun _ => rfl
      flux_eq := hflux
      nu := nu
      hnu := hnu }
  have hPow : ∀ n : ℕ, S.excessFactor n = c₀ * (C.k n / C.k₀) ^ β := fun n => by
    unfold SingleBathCascade.excessFactor SingleBathCascade.eBit
    change (shellCycle n).totalHeat / landauerBitPrice bath = c₀ * (C.k n / C.k₀) ^ β
    rw [hcycleHeat n, mul_div_cancel_right₀ _ hLpos.ne']
  have hScaling := S.power_law_excess_scaling (by linarith : 0 < c₀) hPow
  have hNotUnif : ¬ S.IsUniformExcess := by
    rintro ⟨c, hc⟩
    have h0 := hc 0
    have h1 := hc 1
    rw [hPow 0, C.k_zero, div_self hk₀.ne', Real.one_rpow, mul_one] at h0
    rw [hPow 1, C.k_succ 0, C.k_zero] at h1
    have h2 : 2 * C.k₀ / C.k₀ = 2 := by field_simp [hk₀.ne']
    rw [h2] at h1
    have h2β : (1 : ℝ) < (2 : ℝ) ^ β := Real.one_lt_rpow one_lt_two hβ
    nlinarith
  refine ⟨S, rfl, rfl, rfl, hPow, hScaling.1, hScaling.2.1,
    mt hScaling.2.2.mp hβ.ne', fun hLaw => hNotUnif ((S.one_third_law_iff_uniform_excess).mp hLaw)⟩

end SingleBathCascade

/-! ## Section 3: Discharging `eBit` in the Cut-Clock Interlock (`cut_clock_interlock_from_landauer`) -/

/-- **Complete single-bath cascade-plus-cutoff ledger (`SingleBathCutoffCascade`):**
contains **zero K41 power-law hypotheses** and **zero energy-per-bit (`eBit`) input**.
Its only cascade ingredients are the single thermal bath `bath`, the zero-storage shell ledger cut
(`ShellLedgerCut`), per-shell and cutoff binary erasure cycles coupled to `bath`, quadratic
coupling (`τ = 1 / (k u)`), and viscosity (`ν k_d² = 1 / τ_d`). -/
structure SingleBathCutoffCascade (bath : ThermalBath) extends SingleBathCascade bath where
  /-- Resolving cutoff wavenumber `k_d > 0`. -/
  k_d : ℝ
  hk_d : 0 < k_d
  /-- Velocity amplitude at the resolving cutoff `u_d > 0`. -/
  u_d : ℝ
  hu_d : 0 < u_d
  /-- Transfer time at the resolving cutoff `τ_d > 0`. -/
  tau_d : ℝ
  htau_d : 0 < tau_d
  /-- Binary write-and-reset erasure cycle at the resolving cutoff, coupled to the same `bath`. -/
  cutoffCycle : BitRegistrationCycle bath
  /-- Quadratic coupling timescale at the resolving cutoff (`QuadraticMinimal`). -/
  cutoff_quadratic_tau : tau_d = 1 / (k_d * u_d)
  /-- Cutoff energy flux equals `(cutoff erasure heat per bit) × (constant record flux)`. -/
  cutoff_flux_eq : u_d ^ 2 / tau_d = cutoffCycle.totalHeat * ledger.recordFlux
  /-- Resolving cutoff balance: per-mode viscous reset rate equals transfer rate. -/
  cutoff_reset_balance : resetRate nu k_d = 1 / tau_d

namespace SingleBathCutoffCascade

variable {bath : ThermalBath}

/-- Dimensionless cutoff ratio `K := k_d L = k_d / k₀`. -/
def cutoffRatio (SC : SingleBathCutoffCascade bath) : ℝ :=
  SC.k_d * SC.integralLength

theorem cutoffRatio_pos (SC : SingleBathCutoffCascade bath) : 0 < SC.cutoffRatio :=
  mul_pos SC.hk_d SC.integralLength_pos

/-- **Named residual hypothesis (`IsEfficientCutoffCascade`):**
every shell cycle and the resolving-cutoff cycle are balanced and reversible-except-for-erasure
(zero excess entropy production at the single common bath). -/
def IsEfficientCutoffCascade (SC : SingleBathCutoffCascade bath) : Prop :=
  SC.toSingleBathCascade.IsEfficientCascade ∧ IsEfficientCycle SC.cutoffCycle

/-- **Uniform-excess generalization (`IsUniformExcessCutoff`):**
all shells and the resolving cutoff share the same excess dissipation factor `c ≥ 1` above
`k_B T ln 2`. -/
def IsUniformExcessCutoff (SC : SingleBathCutoffCascade bath) : Prop :=
  ∃ c : ℝ,
    (∀ n : ℕ, SC.excessFactor n = c) ∧
    SC.cutoffCycle.totalHeat / landauerBitPrice bath = c

/-- Every efficient cutoff cascade has uniform excess factor `1` across all shells and at the
resolving cutoff. -/
theorem isUniformExcessCutoff_of_efficient (SC : SingleBathCutoffCascade bath)
    (hEff : SC.IsEfficientCutoffCascade) :
    SC.IsUniformExcessCutoff := by
  refine ⟨1, fun n => ?_, ?_⟩
  · unfold SingleBathCascade.excessFactor SingleBathCascade.eBit
    rw [(bitCycle_totalHeat_eq_landauer_iff_efficient (SC.shellCycle n)).mpr (hEff.1 n)]
    exact div_self (landauerBitPrice_pos bath).ne'
  · rw [(bitCycle_totalHeat_eq_landauer_iff_efficient SC.cutoffCycle).mpr hEff.2]
    exact div_self (landauerBitPrice_pos bath).ne'

/-- Construct `K41FromLedger.CascadeCutoffLedger` from `SingleBathCutoffCascade` and
`IsEfficientCutoffCascade`, deriving `eBit := bath.kT * Real.log 2`. -/
def toCascadeCutoffLedger (SC : SingleBathCutoffCascade bath)
    (hEff : SC.IsEfficientCutoffCascade) :
    CascadeCutoffLedger where
  toCascadeLedger := SC.toSingleBathCascade.toCascadeLedger hEff.1
  k_d := SC.k_d
  hk_d := SC.hk_d
  u_d := SC.u_d
  hu_d := SC.hu_d
  tau_d := SC.tau_d
  htau_d := SC.htau_d
  cutoff_quadratic_tau := SC.cutoff_quadratic_tau
  cutoff_flux_eq := by
    rw [SC.cutoff_flux_eq,
      (bitCycle_totalHeat_eq_landauer_iff_efficient SC.cutoffCycle).mpr hEff.2]
    rfl
  cutoff_reset_balance := SC.cutoff_reset_balance

/-- Construct `K41FromLedger.CascadeCutoffLedger` from `SingleBathCutoffCascade` and
`IsUniformExcessCutoff`. -/
def toCascadeCutoffLedger_of_uniformExcess (SC : SingleBathCutoffCascade bath)
    (hUnif : SC.IsUniformExcessCutoff) :
    CascadeCutoffLedger where
  toCascadeLedger :=
    SC.toSingleBathCascade.toCascadeLedger_of_uniformExcess ⟨hUnif.choose, hUnif.choose_spec.1⟩
  k_d := SC.k_d
  hk_d := SC.hk_d
  u_d := SC.u_d
  hu_d := SC.hu_d
  tau_d := SC.tau_d
  htau_d := SC.htau_d
  cutoff_quadratic_tau := SC.cutoff_quadratic_tau
  cutoff_flux_eq := by
    have hspec := hUnif.choose_spec
    have hLne := (landauerBitPrice_pos bath).ne'
    have hcutEq : SC.cutoffCycle.totalHeat = SC.eBit 0 := by
      have h1 : SC.cutoffCycle.totalHeat = hUnif.choose * landauerBitPrice bath := by
        rw [← hspec.2, div_mul_cancel₀ _ hLne]
      have h2 : SC.eBit 0 = hUnif.choose * landauerBitPrice bath := by
        rw [SC.eBit_eq_excessFactor_mul_landauer 0, hspec.1 0]
      exact h1.trans h2.symm
    change SC.u_d ^ 2 / SC.tau_d = SC.eBit 0 * SC.ledger.recordFlux
    rw [SC.cutoff_flux_eq, hcutEq]
  cutoff_reset_balance := SC.cutoff_reset_balance

/-- Derived `K = Re^(3/4)` directly from `SingleBathCutoffCascade` + `IsEfficientCutoffCascade`,
with zero K41 input and zero `eBit` input. -/
theorem cutoffRatio_eq_of_efficient (SC : SingleBathCutoffCascade bath)
    (hEff : SC.IsEfficientCutoffCascade) :
    SC.cutoffRatio = SC.reynolds ^ ((3 : ℝ) / 4) :=
  (SC.toCascadeCutoffLedger hEff).cutoffRatio_eq

/-- Derived `K = Re^(3/4)` under any shell-independent excess factor (`IsUniformExcessCutoff`). -/
theorem cutoffRatio_eq_of_uniformExcess (SC : SingleBathCutoffCascade bath)
    (hUnif : SC.IsUniformExcessCutoff) :
    SC.cutoffRatio = SC.reynolds ^ ((3 : ℝ) / 4) :=
  (SC.toCascadeCutoffLedger_of_uniformExcess hUnif).cutoffRatio_eq

end SingleBathCutoffCascade

/-- **Part (3a) — Headline Theorem (`cut_clock_interlock_from_landauer`):**
Restates `K41FromLedger.cut_clock_interlock_from_ledger` with BOTH the K41 hypotheses
(`hK41_rate`, `hK41_visc`) AND the constant energy-per-bit input (`CascadeLedger.eBit`) completely
discharged! The cascade hypotheses contain **no K41 input and no `eBit` input** — only:
- the single thermal bath `cascadeBath`,
- the zero-storage shell ledger cut, quadratic coupling, and viscosity (`SingleBathCutoffCascade`),
- the named residual efficiency hypothesis `hEff : SC.IsEfficientCutoffCascade`.

Conclusion (one ordered heat chain):
```
  M_bh c² / 2
    < (1 / 128) · (k_B T_H ln 2) · SC.reynolds^(9/4)
    ≤ (k_B T_H ln 2) · (cutTime W C (t + 1) - cutTime W C t)
    ≤ min simCut.totalHeat (bridge.run (t + 1)).totalHeat
```
-/
theorem cut_clock_interlock_from_landauer
    {Omega Mem Src M X CellG : Type*}
    [DecidableEq Mem] [Fintype Mem] [Fintype Src] [Fintype M] [Nonempty M]
    {d m t : ℕ} (hd : 1 ≤ d)
    -- Region constants and Hawking thermal bath (`BlackHole`)
    (pc : PhysicalConstants) {M_bh : ℝ} (hM_bh : 0 < M_bh)
    -- Clean-overwrite hypothesis and disturbance returns (`RecordMaintenanceCost`)
    (hOv : CleanOverwriteHypothesis (hawkingBath pc M_bh hM_bh))
    {L mass c₁ c₂ δ₀ Δv ε dt : ℝ}
    (hL : 0 < L) (hmass : 0 < mass) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hδ₀ : 0 < δ₀) (hΔv : 0 < Δv) (hε : 0 < ε) (hdt : 0 < dt)
    {p : ℕ → ℝ} (hp_nonneg : ∀ n, 0 ≤ p n)
    (hp : ∀ᶠ n : ℕ in atTop,
      c₁ * (n : ℝ) ^ (-((d : ℝ) / 2)) ≤ p n ∧ p n ≤ c₂ * (n : ℝ) ^ (-((d : ℝ) / 2)))
    -- Balanced measurer ledger and weak-field bridge (`MeasuredSpacetime`, `LedgerOrbit`)
    (s : Geometry.Region X (d + 1)) (ms : MeasurerField s)
    (regG : X → Registration.Registrar CellG)
    (hkT : ∀ x, (regG x).kT = (ms.measurer x).temperature)
    (hbal : ∀ x, registrationLedger (ms.measurer x) (regG x))
    (wf : WeakFieldLimit d s ms)
    (hMaint : ∃ r₀ : ℝ, 0 < r₀ ∧ deriv (effectivePotential L wf.potential) r₀ = 0 ∧
      BddAbove (Set.range (maintenanceHeat (hawkingBath pc M_bh hM_bh) p hOv.bitsPerRewrite r₀
        (deriv (deriv (effectivePotential L wf.potential)) r₀) mass δ₀ Δv ε dt)))
    -- Single thermal bath, shell ledger cut, quadratic coupling, viscosity, and efficiency
    -- (ZERO K41 input and ZERO `eBit` input!)
    (cascadeBath : ThermalBath)
    (SC : SingleBathCutoffCascade cascadeBath)
    (hEff : SC.IsEfficientCutoffCascade)
    (hRe_gt : horizonInterlockThreshold pc M_bh < SC.reynolds)
    (flowRec : DimFlowRecorder d ⌊SC.cutoffRatio⌋₊ m)
    -- Single-tick simultaneous cut with no native blanks (`PhysicalMatMulFloor`, `RecordRequiresErasure`)
    (simCut : SimultaneousCutRun Mem Src (hawkingBath pc M_bh hM_bh) m)
    -- Reversible whole, finite cut at cap, fresh observations, and thermodynamic bridge (`TimeFromReversibleWhole`)
    (W : ReversibleWhole Omega)
    (C : FiniteCut Omega ({c : Mem // c ∈ tickCells simCut} → Bool) M)
    (hCap : Fintype.card M ≤ histCount W C t)
    (hFresh : ∀ h ∈ realizedHistories W C t,
      ∀ o : ({c : Mem // c ∈ tickCells simCut} → Bool),
        ∃ w : Omega, history W C t w = h ∧ C.obs (W.T^[t] w) = o)
    (bridge : CutThermodynamicBridge W C Mem (hawkingBath pc M_bh hM_bh)) :
    let bath := hawkingBath pc M_bh hM_bh
    OrderedHeatChain
      (massEnergy pc M_bh / 2)
      ((1 / 128 : ℝ) * (bath.kT * Real.log 2) * SC.reynolds ^ ((9 : ℝ) / 4))
      ((bath.kT * Real.log 2) * (cutTime W C (t + 1) - cutTime W C t))
      (min simCut.totalHeat (bridge.run (t + 1)).totalHeat) :=
  cut_clock_interlock_from_ledger hd pc hM_bh hOv hL hmass hc₁ hc₂ hδ₀ hΔv hε hdt hp_nonneg hp
    s ms regG hkT hbal wf hMaint (SC.toCascadeCutoffLedger hEff) hRe_gt flowRec simCut W C
    hCap hFresh bridge

/-- **Part (3b) — Uniform-excess generalization of `cut_clock_interlock_from_landauer`:**
the exact same ordered heat chain holds even for an inefficient cascade, provided its excess
dissipation factor above `k_B T ln 2` is shell-independent (`IsUniformExcessCutoff`). -/
theorem cut_clock_interlock_from_landauer_uniform_excess
    {Omega Mem Src M X CellG : Type*}
    [DecidableEq Mem] [Fintype Mem] [Fintype Src] [Fintype M] [Nonempty M]
    {d m t : ℕ} (hd : 1 ≤ d)
    (pc : PhysicalConstants) {M_bh : ℝ} (hM_bh : 0 < M_bh)
    (hOv : CleanOverwriteHypothesis (hawkingBath pc M_bh hM_bh))
    {L mass c₁ c₂ δ₀ Δv ε dt : ℝ}
    (hL : 0 < L) (hmass : 0 < mass) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hδ₀ : 0 < δ₀) (hΔv : 0 < Δv) (hε : 0 < ε) (hdt : 0 < dt)
    {p : ℕ → ℝ} (hp_nonneg : ∀ n, 0 ≤ p n)
    (hp : ∀ᶠ n : ℕ in atTop,
      c₁ * (n : ℝ) ^ (-((d : ℝ) / 2)) ≤ p n ∧ p n ≤ c₂ * (n : ℝ) ^ (-((d : ℝ) / 2)))
    (s : Geometry.Region X (d + 1)) (ms : MeasurerField s)
    (regG : X → Registration.Registrar CellG)
    (hkT : ∀ x, (regG x).kT = (ms.measurer x).temperature)
    (hbal : ∀ x, registrationLedger (ms.measurer x) (regG x))
    (wf : WeakFieldLimit d s ms)
    (hMaint : ∃ r₀ : ℝ, 0 < r₀ ∧ deriv (effectivePotential L wf.potential) r₀ = 0 ∧
      BddAbove (Set.range (maintenanceHeat (hawkingBath pc M_bh hM_bh) p hOv.bitsPerRewrite r₀
        (deriv (deriv (effectivePotential L wf.potential)) r₀) mass δ₀ Δv ε dt)))
    (cascadeBath : ThermalBath)
    (SC : SingleBathCutoffCascade cascadeBath)
    (hUnif : SC.IsUniformExcessCutoff)
    (hRe_gt : horizonInterlockThreshold pc M_bh < SC.reynolds)
    (flowRec : DimFlowRecorder d ⌊SC.cutoffRatio⌋₊ m)
    (simCut : SimultaneousCutRun Mem Src (hawkingBath pc M_bh hM_bh) m)
    (W : ReversibleWhole Omega)
    (C : FiniteCut Omega ({c : Mem // c ∈ tickCells simCut} → Bool) M)
    (hCap : Fintype.card M ≤ histCount W C t)
    (hFresh : ∀ h ∈ realizedHistories W C t,
      ∀ o : ({c : Mem // c ∈ tickCells simCut} → Bool),
        ∃ w : Omega, history W C t w = h ∧ C.obs (W.T^[t] w) = o)
    (bridge : CutThermodynamicBridge W C Mem (hawkingBath pc M_bh hM_bh)) :
    let bath := hawkingBath pc M_bh hM_bh
    OrderedHeatChain
      (massEnergy pc M_bh / 2)
      ((1 / 128 : ℝ) * (bath.kT * Real.log 2) * SC.reynolds ^ ((9 : ℝ) / 4))
      ((bath.kT * Real.log 2) * (cutTime W C (t + 1) - cutTime W C t))
      (min simCut.totalHeat (bridge.run (t + 1)).totalHeat) :=
  cut_clock_interlock_from_ledger hd pc hM_bh hOv hL hmass hc₁ hc₂ hδ₀ hΔv hε hdt hp_nonneg hp
    s ms regG hkT hbal wf hMaint (SC.toCascadeCutoffLedger_of_uniformExcess hUnif) hRe_gt flowRec
    simCut W C hCap hFresh bridge

/-- **Part (3c) — `ω = 9 / 4` interlock corollary with K41 and `eBit` both discharged:** -/
theorem cut_clock_omega_nine_fourths_iff_from_landauer {X CellG : Type*} {d : ℕ} (hd : 1 ≤ d)
    (bath : ThermalBath) (hOv : CleanOverwriteHypothesis bath)
    {L mass c₁ c₂ δ₀ Δv ε dt : ℝ}
    (hL : 0 < L) (hmass : 0 < mass) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hδ₀ : 0 < δ₀) (hΔv : 0 < Δv) (hε : 0 < ε) (hdt : 0 < dt)
    {p : ℕ → ℝ} (hp_nonneg : ∀ n, 0 ≤ p n)
    (hp : ∀ᶠ n : ℕ in atTop,
      c₁ * (n : ℝ) ^ (-((d : ℝ) / 2)) ≤ p n ∧ p n ≤ c₂ * (n : ℝ) ^ (-((d : ℝ) / 2)))
    (s : Geometry.Region X (d + 1)) (ms : MeasurerField s)
    (regG : X → Registration.Registrar CellG)
    (hkT : ∀ x, (regG x).kT = (ms.measurer x).temperature)
    (hbal_ledger : ∀ x, registrationLedger (ms.measurer x) (regG x))
    (wf : WeakFieldLimit d s ms)
    (hMaint : ∃ r₀ : ℝ, 0 < r₀ ∧ deriv (effectivePotential L wf.potential) r₀ = 0 ∧
      BddAbove (Set.range (maintenanceHeat bath p hOv.bitsPerRewrite r₀
        (deriv (deriv (effectivePotential L wf.potential)) r₀) mass δ₀ Δv ε dt)))
    (cascadeBath : ℝ → ThermalBath)
    (SC : ∀ R : ℝ, SingleBathCutoffCascade (cascadeBath R))
    (hEff : ∀ R : ℝ, (SC R).IsEfficientCutoffCascade)
    (ω : ℝ)
    (hRe : ∀ᶠ R in atTop, (SC R).reynolds = R)
    (exponent : Tendsto (fun n : ℕ => Real.log (Whole.recordMatrixRank n) / Real.log n)
      atTop (𝓝 ω)) :
    (Tendsto (fun R => Real.log (Whole.maximalRecordSide ⌊(SC R).cutoffRatio⌋₊) / Real.log R)
        atTop (𝓝 1) ↔ ω = (d : ℝ) * ((3 : ℝ) / 4)) ∧
    (Tendsto (fun R => Real.log (Whole.maximalRecordSide ⌊(SC R).cutoffRatio⌋₊) / Real.log R)
        atTop (𝓝 1) ↔ ω = (9 : ℝ) / 4) :=
  cut_clock_omega_nine_fourths_iff_from_ledger hd bath hOv hL hmass hc₁ hc₂ hδ₀ hΔv hε hdt
    hp_nonneg hp s ms regG hkT hbal_ledger wf hMaint
    (fun R => (SC R).toCascadeCutoffLedger (hEff R)) ω hRe exponent

/-! ## Section 4: Countermodel — Two Baths at Different Temperatures Break Constancy and `1/3` Law -/

/-- A multi-bath shell cascade where each shell `n` exchanges heat with a shell-dependent thermal
bath `shellBath n` (chosen from two baths `bath₁`, `bath₂` via `useSecond : ℕ → Bool`). -/
structure TwoBathCascade (bath₁ bath₂ : ThermalBath) where
  /-- Dyadic shell cascade `k_n = 2^n k₀`. -/
  cascade : ShellCascade
  /-- Zero-storage shell record ledger (no native blanks). -/
  ledger : ShellLedgerCut
  /-- Selector choosing which bath shell `n` couples to (`false ↦ bath₁`, `true ↦ bath₂`). -/
  useSecond : ℕ → Bool
  /-- Per-shell binary erasure cycle coupled to shell `n`'s assigned thermal bath. -/
  shellCycle : ∀ n : ℕ, BitRegistrationCycle (if useSecond n then bath₂ else bath₁)
  /-- Velocity amplitude `u_n > 0` at shell `n`. -/
  u : ℕ → ℝ
  hu : ∀ n, 0 < u n
  /-- Transfer time `τ_n > 0` at shell `n`. -/
  tau : ℕ → ℝ
  htau : ∀ n, 0 < tau n
  /-- Quadratic coupling timescale `τ_n = 1 / (k_n u_n)`. -/
  quadratic_tau : ∀ n, tau n = 1 / (cascade.k n * u n)
  /-- Shell energy flux equals `(erasure heat per bit at shell n) × (record flux)`. -/
  flux_eq : ∀ n, u n ^ 2 / tau n = (shellCycle n).totalHeat * ledger.fluxOut n
  /-- Kinematic viscosity `ν > 0`. -/
  nu : ℝ
  hnu : 0 < nu

namespace TwoBathCascade

variable {bath₁ bath₂ : ThermalBath}

/-- Bath assigned to shell `n`. -/
def shellBath (TB : TwoBathCascade bath₁ bath₂) (n : ℕ) : ThermalBath :=
  if TB.useSecond n then bath₂ else bath₁

/-- Energy dissipated per erased bit at shell `n`. -/
def eBit (TB : TwoBathCascade bath₁ bath₂) (n : ℕ) : ℝ :=
  (TB.shellCycle n).totalHeat

/-- Every shell in the two-bath cascade is completely efficient (zero excess entropy production
relative to its own assigned thermal bath). -/
def IsLocallyEfficient (TB : TwoBathCascade bath₁ bath₂) : Prop :=
  ∀ n : ℕ, IsEfficientCycle (TB.shellCycle n)

/-- **Part (4a) — General two-bath impossibility theorem:**
even when EVERY shell is locally efficient (`IsLocallyEfficient`), if two baths have different
thermal scales (`bath₁.kT ≠ bath₂.kT`, in particular `bath₁.T ≠ bath₂.T` at common `k_B`) and
shells `n₁, n₂` couple to `bath₁` and `bath₂` respectively, then:
1. `eBit n₁ = bath₁.kT * Real.log 2` and `eBit n₂ = bath₂.kT * Real.log 2`, so `eBit n₁ ≠ eBit n₂`
   (constancy fails);
2. the `1/3` amplitude law fails: `¬ ∃ C : ℝ, ∀ n, u n = C * (k n)^(-(1/3))`;
3. specifically, `u n₁ * (k n₁)^(1/3) ≠ u n₂ * (k n₂)^(1/3)` with exact ratio
   `(u n₂ * (k n₂)^(1/3)) / (u n₁ * (k n₁)^(1/3)) = (bath₂.kT / bath₁.kT)^(1/3) ≠ 1`. -/
theorem two_bath_breaks_constancy_and_one_third_law (TB : TwoBathCascade bath₁ bath₂)
    (hEff : TB.IsLocallyEfficient) (hNe : bath₁.kT ≠ bath₂.kT)
    {n₁ n₂ : ℕ} (h1 : TB.useSecond n₁ = false) (h2 : TB.useSecond n₂ = true) :
    TB.eBit n₁ = bath₁.kT * Real.log 2 ∧
    TB.eBit n₂ = bath₂.kT * Real.log 2 ∧
    TB.eBit n₁ ≠ TB.eBit n₂ ∧
    (¬ ∃ C : ℝ, ∀ n : ℕ, TB.u n = C * (TB.cascade.k n) ^ (-((1 : ℝ) / 3))) ∧
    (TB.u n₂ * (TB.cascade.k n₂) ^ ((1 : ℝ) / 3)) /
        (TB.u n₁ * (TB.cascade.k n₁) ^ ((1 : ℝ) / 3)) =
      (bath₂.kT / bath₁.kT) ^ ((1 : ℝ) / 3) ∧
    (bath₂.kT / bath₁.kT) ^ ((1 : ℝ) / 3) ≠ 1 := by
  have hLogPos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hLogNe : Real.log 2 ≠ 0 := hLogPos.ne'
  have he1 : TB.eBit n₁ = bath₁.kT * Real.log 2 := by
    have h := (bitCycle_totalHeat_eq_landauer_iff_efficient (TB.shellCycle n₁)).mpr (hEff n₁)
    simpa [eBit, landauerBitPrice, h1] using h
  have he2 : TB.eBit n₂ = bath₂.kT * Real.log 2 := by
    have h := (bitCycle_totalHeat_eq_landauer_iff_efficient (TB.shellCycle n₂)).mpr (hEff n₂)
    simpa [eBit, landauerBitPrice, h2] using h
  have heNe : TB.eBit n₁ ≠ TB.eBit n₂ := by
    rw [he1, he2]
    intro hEq
    exact hNe (mul_right_cancel₀ hLogNe hEq)
  have hPiPos := TB.ledger.recordFlux_pos
  have hε1Pos : 0 < TB.eBit n₁ * TB.ledger.recordFlux := by
    rw [he1]; exact mul_pos (mul_pos bath₁.kT_pos hLogPos) hPiPos
  have hε2Pos : 0 < TB.eBit n₂ * TB.ledger.recordFlux := by
    rw [he2]; exact mul_pos (mul_pos bath₂.kT_pos hLogPos) hPiPos
  have hflux1 : TB.u n₁ ^ 2 / TB.tau n₁ = TB.eBit n₁ * TB.ledger.recordFlux := by
    rw [TB.flux_eq n₁, (TB.ledger.constant_record_flux n₁).1]
    rfl
  have hflux2 : TB.u n₂ ^ 2 / TB.tau n₂ = TB.eBit n₂ * TB.ledger.recordFlux := by
    rw [TB.flux_eq n₂, (TB.ledger.constant_record_flux n₂).1]
    rfl
  have hu1 : TB.u n₁ = (TB.eBit n₁ * TB.ledger.recordFlux / TB.cascade.k n₁) ^ ((1 : ℝ) / 3) :=
    amplitude_of_quadratic_flux (TB.cascade.k_pos n₁) (TB.hu n₁) hε1Pos
      (TB.quadratic_tau n₁) hflux1
  have hu2 : TB.u n₂ = (TB.eBit n₂ * TB.ledger.recordFlux / TB.cascade.k n₂) ^ ((1 : ℝ) / 3) :=
    amplitude_of_quadratic_flux (TB.cascade.k_pos n₂) (TB.hu n₂) hε2Pos
      (TB.quadratic_tau n₂) hflux2
  have hprod1 : TB.u n₁ * (TB.cascade.k n₁) ^ ((1 : ℝ) / 3) =
      (bath₁.kT * Real.log 2 * TB.ledger.recordFlux) ^ ((1 : ℝ) / 3) := by
    rw [hu1, he1, Real.div_rpow (mul_pos (mul_pos bath₁.kT_pos hLogPos) hPiPos).le
      (TB.cascade.k_pos n₁).le,
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos (TB.cascade.k_pos n₁) _).ne']
  have hprod2 : TB.u n₂ * (TB.cascade.k n₂) ^ ((1 : ℝ) / 3) =
      (bath₂.kT * Real.log 2 * TB.ledger.recordFlux) ^ ((1 : ℝ) / 3) := by
    rw [hu2, he2, Real.div_rpow (mul_pos (mul_pos bath₂.kT_pos hLogPos) hPiPos).le
      (TB.cascade.k_pos n₂).le,
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos (TB.cascade.k_pos n₂) _).ne']
  have hratio :
      (TB.u n₂ * (TB.cascade.k n₂) ^ ((1 : ℝ) / 3)) /
          (TB.u n₁ * (TB.cascade.k n₁) ^ ((1 : ℝ) / 3)) =
        (bath₂.kT / bath₁.kT) ^ ((1 : ℝ) / 3) := by
    rw [hprod1, hprod2,
      ← Real.div_rpow (mul_pos (mul_pos bath₂.kT_pos hLogPos) hPiPos).le
        (mul_pos (mul_pos bath₁.kT_pos hLogPos) hPiPos).le]
    congr 1
    field_simp [bath₁.kT_pos.ne', hLogNe, hPiPos.ne']
  have hratioNe : (bath₂.kT / bath₁.kT) ^ ((1 : ℝ) / 3) ≠ 1 := by
    intro h1eq
    have hbase : 0 < bath₂.kT / bath₁.kT := div_pos bath₂.kT_pos bath₁.kT_pos
    have hcube : ((bath₂.kT / bath₁.kT) ^ ((1 : ℝ) / 3)) ^ (3 : ℝ) = bath₂.kT / bath₁.kT := by
      rw [← Real.rpow_mul hbase.le]
      norm_num
    rw [h1eq, Real.one_rpow] at hcube
    exact hNe ((div_eq_one_iff_eq bath₁.kT_pos.ne').mp hcube.symm).symm
  have hNoOneThird : ¬ ∃ C : ℝ, ∀ n : ℕ, TB.u n = C * (TB.cascade.k n) ^ (-((1 : ℝ) / 3)) := by
    rintro ⟨C, hC⟩
    have hc1 : TB.u n₁ * (TB.cascade.k n₁) ^ ((1 : ℝ) / 3) = C := by
      rw [hC n₁, mul_assoc, ← Real.rpow_add (TB.cascade.k_pos n₁)]
      norm_num
    have hc2 : TB.u n₂ * (TB.cascade.k n₂) ^ ((1 : ℝ) / 3) = C := by
      rw [hC n₂, mul_assoc, ← Real.rpow_add (TB.cascade.k_pos n₂)]
      norm_num
    have hCpos : 0 < C := by
      rw [← hc1]
      exact mul_pos (TB.hu n₁) (Real.rpow_pos_of_pos (TB.cascade.k_pos n₁) _)
    rw [hc1, hc2, div_self hCpos.ne'] at hratio
    exact hratioNe hratio.symm
  exact ⟨he1, he2, heNe, hNoOneThird, hratio, hratioNe⟩

end TwoBathCascade

/-- **Part (4b) — Explicit constructive two-bath countermodel (`countermodel_two_baths_explicit`):**
given ANY dyadic shell cascade `C`, positive flux `Π₀ > 0`, viscosity `ν > 0`, and ANY two
thermal baths `bath₁, bath₂` at different temperatures (`bath₁.k = bath₂.k` and `bath₁.T ≠ bath₂.T`),
we explicitly construct a locally efficient `TwoBathCascade bath₁ bath₂` (shell `0` coupled to
`bath₁`, shells `n ≥ 1` coupled to `bath₂`, every shell obeying `second_law` with zero excess
entropy production) and prove:
1. every shell is locally efficient (`IsLocallyEfficient`),
2. `eBit 0 = bath₁.kT * Real.log 2 ≠ bath₂.kT * Real.log 2 = eBit 1`,
3. no constant `A : ℝ` satisfies `∀ n, u n = A * (C.k n)^(-(1/3))`,
4. the shell-0-to-shell-1 velocity ratio is `(bath₂.T / bath₁.T)^(1/3) * 2^(-1/3) ≠ 2^(-1/3)`. -/
theorem countermodel_two_baths_explicit (C : ShellCascade) {Pi₀ nu : ℝ}
    (hPi₀ : 0 < Pi₀) (hnu : 0 < nu)
    (bath₁ bath₂ : ThermalBath) (hkEq : bath₁.k = bath₂.k) (hTne : bath₁.T ≠ bath₂.T) :
    ∃ TB : TwoBathCascade bath₁ bath₂,
      TB.cascade = C ∧
      TB.ledger.recordFlux = Pi₀ ∧
      TB.IsLocallyEfficient ∧
      TB.eBit 0 = bath₁.kT * Real.log 2 ∧
      TB.eBit 1 = bath₂.kT * Real.log 2 ∧
      TB.eBit 0 ≠ TB.eBit 1 ∧
      (¬ ∃ A : ℝ, ∀ n : ℕ, TB.u n = A * (C.k n) ^ (-((1 : ℝ) / 3))) ∧
      TB.u 1 / TB.u 0 = (bath₂.T / bath₁.T) ^ ((1 : ℝ) / 3) * (2 : ℝ) ^ (-((1 : ℝ) / 3)) ∧
      TB.u 1 / TB.u 0 ≠ (2 : ℝ) ^ (-((1 : ℝ) / 3)) := by
  have hkTne : bath₁.kT ≠ bath₂.kT := by
    unfold ThermalBath.kT
    rw [hkEq]
    intro hEq
    exact hTne (mul_left_cancel₀ bath₂.hk.ne' hEq)
  let ledger : ShellLedgerCut :=
    { fluxIn := fun _ => Pi₀
      fluxOut := fun _ => Pi₀
      storedRate := fun _ => 0
      hfluxIn0 := hPi₀
      chain_link := fun _ => rfl
      balance := fun _ => by ring
      no_storage := fun _ => rfl }
  let useSecond : ℕ → Bool := fun n => decide (0 < n)
  let shellCycle : ∀ n : ℕ, BitRegistrationCycle (if useSecond n then bath₂ else bath₁) :=
    fun n => excessBitCycle (if useSecond n then bath₂ else bath₁) 0 le_rfl
  have hEff : ∀ n : ℕ, IsEfficientCycle (shellCycle n) := fun n =>
    (bitCycle_totalHeat_eq_landauer_iff_efficient (shellCycle n)).mp (by
      simpa [shellCycle] using
        excessBitCycle_totalHeat (if useSecond n then bath₂ else bath₁) 0 le_rfl)
  have hHeatPos : ∀ n : ℕ, 0 < (shellCycle n).totalHeat := fun n =>
    lt_of_lt_of_le (landauerBitPrice_pos _) (shellCycle n).totalHeat_ge_landauer
  let u : ℕ → ℝ := fun n => ((shellCycle n).totalHeat * Pi₀ / C.k n) ^ ((1 : ℝ) / 3)
  let tau : ℕ → ℝ := fun n => 1 / (C.k n * u n)
  have hu_pos : ∀ n : ℕ, 0 < u n := fun n =>
    Real.rpow_pos_of_pos (div_pos (mul_pos (hHeatPos n) hPi₀) (C.k_pos n)) _
  have htau_pos : ∀ n : ℕ, 0 < tau n := fun n =>
    div_pos one_pos (mul_pos (C.k_pos n) (hu_pos n))
  have hflux : ∀ n : ℕ, u n ^ 2 / tau n = (shellCycle n).totalHeat * ledger.fluxOut n := fun n => by
    have hkn := C.k_pos n
    have hbase : 0 < (shellCycle n).totalHeat * Pi₀ / C.k n :=
      div_pos (mul_pos (hHeatPos n) hPi₀) hkn
    have hrec : u n ^ 2 / tau n = C.k n * (u n) ^ (3 : ℕ) := by
      dsimp only [tau]
      field_simp [(mul_pos hkn (hu_pos n)).ne']
    have hcube : (u n) ^ (3 : ℕ) = (shellCycle n).totalHeat * Pi₀ / C.k n := by
      dsimp only [u]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hbase.le]
      norm_num
    rw [hrec, hcube]
    change C.k n * ((shellCycle n).totalHeat * Pi₀ / C.k n) = (shellCycle n).totalHeat * Pi₀
    field_simp [hkn.ne']
  let TB : TwoBathCascade bath₁ bath₂ :=
    { cascade := C
      ledger := ledger
      useSecond := useSecond
      shellCycle := shellCycle
      u := u
      hu := hu_pos
      tau := tau
      htau := htau_pos
      quadratic_tau := fun _ => rfl
      flux_eq := hflux
      nu := nu
      hnu := hnu }
  have h0 : TB.useSecond 0 = false := rfl
  have h1 : TB.useSecond 1 = true := rfl
  have hGen := TB.two_bath_breaks_constancy_and_one_third_law hEff hkTne h0 h1
  have hkT_ratio : bath₂.kT / bath₁.kT = bath₂.T / bath₁.T := by
    unfold ThermalBath.kT
    rw [hkEq]
    field_simp [bath₂.hk.ne', bath₁.hT.ne']
  have hStepRatio :
      TB.u 1 / TB.u 0 =
        (bath₂.T / bath₁.T) ^ ((1 : ℝ) / 3) * (2 : ℝ) ^ (-((1 : ℝ) / 3)) := by
    have h2pos : (0 : ℝ) < 2 := two_pos
    have hk0 := C.k_pos 0
    have hk1_eq : C.k 1 = 2 * C.k 0 := C.k_succ 0
    have hgenRatio := hGen.2.2.2.2.1
    change (TB.u 1 * (C.k 1) ^ ((1 : ℝ) / 3)) / (TB.u 0 * (C.k 0) ^ ((1 : ℝ) / 3)) =
        (bath₂.kT / bath₁.kT) ^ ((1 : ℝ) / 3) at hgenRatio
    rw [hkT_ratio, hk1_eq, Real.mul_rpow h2pos.le hk0.le] at hgenRatio
    have hcancel :
        (TB.u 1 * ((2 : ℝ) ^ ((1 : ℝ) / 3) * (C.k 0) ^ ((1 : ℝ) / 3))) /
            (TB.u 0 * (C.k 0) ^ ((1 : ℝ) / 3)) =
          (TB.u 1 / TB.u 0) * (2 : ℝ) ^ ((1 : ℝ) / 3) := by
      field_simp [(TB.hu 0).ne', (Real.rpow_pos_of_pos hk0 _).ne']
    rw [hcancel] at hgenRatio
    have h2p : (2 : ℝ) ^ ((1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos h2pos _).ne'
    have hinv : ((2 : ℝ) ^ ((1 : ℝ) / 3))⁻¹ = (2 : ℝ) ^ (-((1 : ℝ) / 3)) :=
      (Real.rpow_neg h2pos.le _).symm
    calc
      TB.u 1 / TB.u 0
          = ((TB.u 1 / TB.u 0) * (2 : ℝ) ^ ((1 : ℝ) / 3)) * ((2 : ℝ) ^ ((1 : ℝ) / 3))⁻¹ := by
              field_simp [h2p]
      _ = (bath₂.T / bath₁.T) ^ ((1 : ℝ) / 3) * (2 : ℝ) ^ (-((1 : ℝ) / 3)) := by
              rw [hgenRatio, hinv]
  have hStepNe : TB.u 1 / TB.u 0 ≠ (2 : ℝ) ^ (-((1 : ℝ) / 3)) := by
    rw [hStepRatio]
    intro hEq
    have h2negNe : (2 : ℝ) ^ (-((1 : ℝ) / 3)) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
    have h1eq : (bath₂.T / bath₁.T) ^ ((1 : ℝ) / 3) = 1 :=
      mul_right_cancel₀ h2negNe (by simpa [one_mul] using hEq)
    rw [← hkT_ratio] at h1eq
    exact hGen.2.2.2.2.2 h1eq
  exact ⟨TB, rfl, rfl, hEff, hGen.1, hGen.2.1, hGen.2.2.1, hGen.2.2.2.1, hStepRatio, hStepNe⟩

end

end Unification.BitPriceUniform

-- Print foundations for every theorem in Unification.BitPriceUniform
#print axioms Unification.BitPriceUniform.landauerBitPrice_pos
#print axioms Unification.BitPriceUniform.entropyProduction_nonneg
#print axioms Unification.BitPriceUniform.heat_eq_landauer_add_excess
#print axioms Unification.BitPriceUniform.heat_eq_landauer_iff_zero_entropyProduction
#print axioms Unification.BitPriceUniform.cycleExcessEntropy_nonneg
#print axioms Unification.BitPriceUniform.cycleExcessHeat_nonneg
#print axioms Unification.BitPriceUniform.bitCycle_totalHeat_eq_landauer_add_excess
#print axioms Unification.BitPriceUniform.bitCycle_totalHeat_eq_landauer_iff_efficient
#print axioms Unification.BitPriceUniform.excessBitCycle_totalHeat
#print axioms Unification.BitPriceUniform.exists_efficient_bitCycle
#print axioms Unification.BitPriceUniform.registrar_heat_per_erasedBit
#print axioms Unification.BitPriceUniform.cutBridge_heat_per_mergedBit
#print axioms Unification.BitPriceUniform.SingleBathCascade.landauerEps_pos
#print axioms Unification.BitPriceUniform.SingleBathCascade.integralLength_pos
#print axioms Unification.BitPriceUniform.SingleBathCascade.integralVelocity_pos
#print axioms Unification.BitPriceUniform.SingleBathCascade.reynolds_pos
#print axioms Unification.BitPriceUniform.SingleBathCascade.eBit_eq_landauer_add_excess
#print axioms Unification.BitPriceUniform.SingleBathCascade.excessHeat_nonneg
#print axioms Unification.BitPriceUniform.SingleBathCascade.eBit_ge_landauer
#print axioms Unification.BitPriceUniform.SingleBathCascade.eBit_pos
#print axioms Unification.BitPriceUniform.SingleBathCascade.excessFactor_ge_one
#print axioms Unification.BitPriceUniform.SingleBathCascade.excessFactor_pos
#print axioms Unification.BitPriceUniform.SingleBathCascade.eBit_eq_excessFactor_mul_landauer
#print axioms Unification.BitPriceUniform.SingleBathCascade.shellEps_pos
#print axioms Unification.BitPriceUniform.SingleBathCascade.shellEps_eq_excessFactor_mul_landauerEps
#print axioms Unification.BitPriceUniform.SingleBathCascade.shell_flux_eq_shellEps
#print axioms Unification.BitPriceUniform.SingleBathCascade.shell_amplitude_general
#print axioms Unification.BitPriceUniform.SingleBathCascade.shell_tau_general
#print axioms Unification.BitPriceUniform.SingleBathCascade.eBit_eq_landauer_iff_efficient
#print axioms Unification.BitPriceUniform.SingleBathCascade.eBit_eq_landauer_of_efficient
#print axioms Unification.BitPriceUniform.SingleBathCascade.eBit_const_of_efficient
#print axioms Unification.BitPriceUniform.SingleBathCascade.efficient_cascade_derives_k41
#print axioms Unification.BitPriceUniform.SingleBathCascade.isUniformExcess_of_efficient
#print axioms Unification.BitPriceUniform.SingleBathCascade.one_third_law_iff_uniform_excess
#print axioms Unification.BitPriceUniform.SingleBathCascade.one_third_flux_law_iff_uniform_excess
#print axioms Unification.BitPriceUniform.SingleBathCascade.cutoff_law_survives_of_uniformExcess
#print axioms Unification.BitPriceUniform.SingleBathCascade.power_law_excess_scaling
#print axioms Unification.BitPriceUniform.SingleBathCascade.power_law_excess_cutoff_iff
#print axioms Unification.BitPriceUniform.SingleBathCascade.one_add_mul_le_pow_aux
#print axioms Unification.BitPriceUniform.SingleBathCascade.power_law_excess_landauer_admissible
#print axioms Unification.BitPriceUniform.SingleBathCascade.countermodel_power_law_excess
#print axioms Unification.BitPriceUniform.SingleBathCutoffCascade.cutoffRatio_pos
#print axioms Unification.BitPriceUniform.SingleBathCutoffCascade.isUniformExcessCutoff_of_efficient
#print axioms Unification.BitPriceUniform.SingleBathCutoffCascade.cutoffRatio_eq_of_efficient
#print axioms Unification.BitPriceUniform.SingleBathCutoffCascade.cutoffRatio_eq_of_uniformExcess
#print axioms Unification.BitPriceUniform.cut_clock_interlock_from_landauer
#print axioms Unification.BitPriceUniform.cut_clock_interlock_from_landauer_uniform_excess
#print axioms Unification.BitPriceUniform.cut_clock_omega_nine_fourths_iff_from_landauer
#print axioms Unification.BitPriceUniform.TwoBathCascade.two_bath_breaks_constancy_and_one_third_law
#print axioms Unification.BitPriceUniform.countermodel_two_baths_explicit
