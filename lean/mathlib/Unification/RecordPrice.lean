import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Unification.Landauer
import Unification.SteadyRegistrar
import Unification.Registration
import Unification.Hinge
import Unification.Premises

/-!
# Deriving Premise P (Records Cost Heat) from the Second Law and Finite Memory

This module turns Premise P ("records cost heat") from an independent hypothesis into a
proved theorem of the Second Law of Thermodynamics (`Landauer.ThermodynamicProcess.second_law`)
plus finite reusable memory (`SteadyRegistrar`).

## Summary of results
1. **`steady_registrar_heat` & `bounded_registrar_heat`**:
   A `FiniteRegistrarRun` executes legal `write`/`reset` operations (`SteadyRegistrar.run`) on a
   finite memory `Cell` of capacity `C = Fintype.card Cell` coupled to a `ThermalBath` (`T > 0`),
   where every write stage reversibly copies an incoming bit into a prepared blank cell and every
   reset stage returns an occupied cell to a deterministic blank state under `second_law`.
   - Purely from `second_law`, writes satisfy `0 ≤ writeHeat` and resets satisfy
     `erasedBits * (k_B T ln 2) ≤ totalHeat` (`totalHeat_ge_erasedBits`).
   - Under the explicit physical identification `UniformCellReset` ("each reset acts on a
     uniformly distributed binary cell, erasing 1 bit of Shannon entropy"), `erasedBits` equals
     the combinatorial reset count `SteadyRegistrar.resets ops`.
   - Any valid finite-memory run of `w` fresh writes satisfies `w - C ≤ resets`, hence
     `((w : ℝ) - C) * (k_B T ln 2) ≤ totalHeat` (`bounded_registrar_heat`).
   - Any steady-cycle run (`IsSteadyCycle : final = start`, returning to its initial memory
     state) satisfies `resets = w`, `erasedBits = w`, `(w : ℝ) * (k_B T ln 2) ≤ totalHeat`, and
     a fortiori `((w : ℝ) - C) * (k_B T ln 2) ≤ totalHeat` (`steady_registrar_heat`).
2. **`record_rate_heat`**:
   Writing fresh records at rate `r` over duration `t > 0` on a fixed memory of capacity `C`
   under `UniformCellReset` dissipates `≥ (r t - C) k_B T ln 2`, with per-time floor
   `(r t - C) k_B T ln 2 / t → r k_B T ln 2` as `t → +∞` so the long-run heat rate satisfies
   `r k_B T ln 2 - ε < totalHeat / t` eventually for every `ε > 0`.
3. **`P_of_finite_registrar`**:
   Defining a physical record (`PhysicalRecord`, `PhysicalRecordSet`) as a distinct fresh write
   of a steady finite-memory registrar derives:
   - the `Registration.Registrar` Landauer interface (`k_B T ln 2 ≤ cellHeat`),
   - the `Hinge.H1` turbulent record heat floor `k_B T ln 2 · Re^(9/4) ≤ totalHeat` on a single
     fixed finite memory `Mem`, and
   - the `Premises.P'` capacity-overflow forced reset, window heat floor, and asymptotic
     `Premises.P'.heatRate` bound.
4. **`reversible_copy_free`**:
   Bennett's (1982) scope result: dropping either `IsSteadyCycle` (one-shot copy within capacity
   `1 ≤ w ≤ C`) or fixed finite capacity (unbounded/growing cell supply, or reversible swap
   returning a local head cell to blank into fresh auxiliary memory) allows `totalHeat = 0`
   under `second_law`, proving that both conditions are necessary.

## Explicit physical identification remaining
- `UniformCellReset`: a cell reset erases an unpredictable binary state (`ProbDist.uniformBit`) to
  a deterministic blank (`ProbDist.pointMass b`) without correlated side information, so one reset
  erases `1` bit (`ln 2` nats) of Shannon entropy.
-/

namespace Unification.RecordPrice

open Finset Filter
open scoped BigOperators Topology

/-! ### Section 1: Finite-Memory Thermodynamic Registrar and Reset–Entropy Link -/

/-- A thermodynamic execution of a finite-memory registrar on `Cell` coupled to `bath`:
    - `ops` is a legal sequence of fresh writes onto blank cells and resets of occupied cells
      (`SteadyRegistrar.run start ops = some final`);
    - each write stage `writeProc j` copies a source bit `writeDist j` onto a prepared blank
      cell `writeBlank j` under `ThermodynamicProcess.second_law`;
    - each reset stage `resetProc i` returns an occupied cell to a deterministic blank state
      `resetBlank i` under `ThermodynamicProcess.second_law`. -/
structure FiniteRegistrarRun (Cell : Type*) [DecidableEq Cell] [Fintype Cell]
    (bath : Landauer.ThermalBath) where
  /-- Sequence of `write` and `reset` operations on the finite memory `Cell`. -/
  ops : List (SteadyRegistrar.Op Cell)
  /-- Initial set of occupied memory cells. -/
  start : Finset Cell
  /-- Final set of occupied memory cells. -/
  final : Finset Cell
  /-- Legality of the operation trace (fresh writes only onto blank cells; resets only of occupied cells). -/
  valid : SteadyRegistrar.run start ops = some final
  /-- Incoming source-bit distribution for each fresh write. -/
  writeDist : Fin (SteadyRegistrar.writes ops) → Landauer.ProbDist Bool
  /-- Reference blank state of the target cell prior to each fresh write. -/
  writeBlank : Fin (SteadyRegistrar.writes ops) → Bool
  /-- Thermodynamic copy process for each fresh write, obeying `second_law`. -/
  writeProc : Fin (SteadyRegistrar.writes ops) → Landauer.ThermodynamicProcess (Ω := Bool × Bool) bath
  /-- Initial joint `(Source × Cell)` state before each write is `writeDist × δ_blank`. -/
  write_init : ∀ j,
    (writeProc j).initial = (writeDist j).prod (Landauer.ProbDist.pointMass (writeBlank j))
  /-- Final joint `(Source × Cell)` state after each write is `copyDist writeDist`. -/
  write_final : ∀ j, (writeProc j).final = Landauer.ProbDist.copyDist (writeDist j)
  /-- Deterministic blank state to which each reset returns its memory cell. -/
  resetBlank : Fin (SteadyRegistrar.resets ops) → Bool
  /-- Thermodynamic reset/erasure process for each cell reset, obeying `second_law`. -/
  resetProc : Fin (SteadyRegistrar.resets ops) → Landauer.ThermodynamicProcess (Ω := Bool) bath
  /-- After each reset, the memory cell is in the point-mass blank distribution. -/
  reset_final : ∀ i, (resetProc i).final = Landauer.ProbDist.pointMass (resetBlank i)

namespace FiniteRegistrarRun

variable {Cell : Type*} [DecidableEq Cell] [Fintype Cell] {bath : Landauer.ThermalBath}

/-- Memory capacity `C = Fintype.card Cell` (number of physical cells). -/
def capacity (_R : FiniteRegistrarRun Cell bath) : ℕ :=
  Fintype.card Cell

/-- Total heat delivered to `bath` across all write (copy) stages. -/
def writeHeat (R : FiniteRegistrarRun Cell bath) : ℝ :=
  ∑ j, (R.writeProc j).heat

/-- Total heat delivered to `bath` across all cell-reset (erasure) stages. -/
def resetHeat (R : FiniteRegistrarRun Cell bath) : ℝ :=
  ∑ i, (R.resetProc i).heat

/-- Total heat delivered to `bath` across the entire registrar run. -/
def totalHeat (R : FiniteRegistrarRun Cell bath) : ℝ :=
  R.writeHeat + R.resetHeat

/-- Total Shannon entropy (in nats) erased across all reset stages of the run. -/
noncomputable def erasedEntropy (R : FiniteRegistrarRun Cell bath) : ℝ :=
  ∑ i, (Landauer.shannonEntropy (R.resetProc i).initial -
    Landauer.shannonEntropy (R.resetProc i).final)

/-- Total Shannon information (in bits) erased across all reset stages of the run. -/
noncomputable def erasedBits (R : FiniteRegistrarRun Cell bath) : ℝ :=
  R.erasedEntropy / Real.log 2

/-- Steady-cycle condition: the registrar returns its occupied memory set to its initial state. -/
def IsSteadyCycle (R : FiniteRegistrarRun Cell bath) : Prop :=
  R.final = R.start

/-- Physical identification linking combinatorial cell resets to Shannon bit erasure
    (Landauer 1961): each reset acts on a uniformly distributed binary cell (`ProbDist.uniformBit`,
    with no correlated side information), so resetting it to a deterministic blank state erases
    `1` bit (`Real.log 2` nats) of Shannon entropy. -/
def UniformCellReset (R : FiniteRegistrarRun Cell bath) : Prop :=
  ∀ i : Fin (SteadyRegistrar.resets R.ops),
    (R.resetProc i).initial = Landauer.ProbDist.uniformBit

/-- Every reversible-copy write stage has nonnegative heat by the Second Law alone
    (Bennett 1982): copying into a blank cell preserves joint `(Source × Cell)` Shannon entropy. -/
theorem writeProc_heat_nonneg (R : FiniteRegistrarRun Cell bath)
    (j : Fin (SteadyRegistrar.writes R.ops)) :
    0 ≤ (R.writeProc j).heat := by
  have h := Landauer.heat_ge_of_second_law (R.writeProc j)
  rw [R.write_init j, R.write_final j, Landauer.shannonEntropy_prod_pointMass,
    Landauer.shannonEntropy_copyDist, sub_self, mul_zero] at h
  exact h

/-- Total heat across all write stages is nonnegative (`0 ≤ writeHeat`). -/
theorem writeHeat_nonneg (R : FiniteRegistrarRun Cell bath) :
    0 ≤ R.writeHeat :=
  Finset.sum_nonneg fun j _ => R.writeProc_heat_nonneg j

/-- Because every reset ends at a zero-entropy point mass, total erased Shannon entropy equals
    the sum of pre-reset cell entropies. -/
theorem erasedEntropy_eq_sum_initial (R : FiniteRegistrarRun Cell bath) :
    R.erasedEntropy = ∑ i, Landauer.shannonEntropy (R.resetProc i).initial := by
  unfold erasedEntropy
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [R.reset_final i, Landauer.shannonEntropy_pointMass, sub_zero]

/-- General Clausius/Landauer bound on reset stages: reset heat is at least `k_B T` times
    the total erased Shannon entropy (in nats). -/
theorem resetHeat_ge_erasedEntropy (R : FiniteRegistrarRun Cell bath) :
    bath.kT * R.erasedEntropy ≤ R.resetHeat := by
  unfold resetHeat erasedEntropy
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => Landauer.heat_ge_of_second_law (R.resetProc i)

/-- General Clausius/Landauer bound on the full run: total heat is at least
    `erasedBits * (k_B T ln 2)` (with no statistical assumption on reset distributions). -/
theorem totalHeat_ge_erasedBits (R : FiniteRegistrarRun Cell bath) :
    R.erasedBits * (bath.kT * Real.log 2) ≤ R.totalHeat := by
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have heq : R.erasedBits * (bath.kT * Real.log 2) = bath.kT * R.erasedEntropy := by
    unfold erasedBits
    field_simp [hlog]
  unfold totalHeat
  linarith [R.writeHeat_nonneg, R.resetHeat_ge_erasedEntropy]

/-- Reset–entropy bridge: under `UniformCellReset`, each combinatorial reset erases `Real.log 2`
    nats (`1` bit) of Shannon entropy, equating `erasedBits` with `SteadyRegistrar.resets R.ops`. -/
theorem erasedBits_eq_resets_of_uniform (R : FiniteRegistrarRun Cell bath)
    (hUniform : R.UniformCellReset) :
    R.erasedEntropy = (SteadyRegistrar.resets R.ops : ℝ) * Real.log 2 ∧
    R.erasedBits = (SteadyRegistrar.resets R.ops : ℝ) := by
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hent : R.erasedEntropy = (SteadyRegistrar.resets R.ops : ℝ) * Real.log 2 := by
    rw [R.erasedEntropy_eq_sum_initial]
    calc
      (∑ i : Fin (SteadyRegistrar.resets R.ops), Landauer.shannonEntropy (R.resetProc i).initial)
        = ∑ _i : Fin (SteadyRegistrar.resets R.ops), Real.log 2 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hUniform i, Landauer.shannonEntropy_uniformBit]
      _ = (SteadyRegistrar.resets R.ops : ℝ) * Real.log 2 := by simp
  refine ⟨hent, ?_⟩
  unfold erasedBits
  rw [hent]
  field_simp [hlog]

/-- Under `UniformCellReset`, total heat is at least `(resets R.ops) * (k_B T ln 2)`. -/
theorem totalHeat_ge_resets_mul_landauer (R : FiniteRegistrarRun Cell bath)
    (hUniform : R.UniformCellReset) :
    (SteadyRegistrar.resets R.ops : ℝ) * (bath.kT * Real.log 2) ≤ R.totalHeat := by
  rw [← (R.erasedBits_eq_resets_of_uniform hUniform).2]
  exact R.totalHeat_ge_erasedBits

/-- On a steady cycle (`final = start`), occupancy balance (`SteadyRegistrar.run_balance`)
    forces exact equality between resets and fresh writes (`resets ops = writes ops`). -/
theorem resets_eq_writes_of_steadyCycle (R : FiniteRegistrarRun Cell bath)
    (hCycle : R.IsSteadyCycle) :
    SteadyRegistrar.resets R.ops = SteadyRegistrar.writes R.ops := by
  have hb := SteadyRegistrar.run_balance R.ops R.start R.final R.valid
  rw [hCycle] at hb
  omega

end FiniteRegistrarRun

/-- Reversible zero-heat copy of a source bit distributed as `p` into a prepared `blank` cell
    (Bennett 1982), obeying `ThermodynamicProcess.second_law` with `heat = 0`. -/
def idealBitCopy (bath : Landauer.ThermalBath) (p : Landauer.ProbDist Bool) (blank : Bool) :
    Landauer.ThermodynamicProcess (Ω := Bool × Bool) bath where
  initial := p.prod (Landauer.ProbDist.pointMass blank)
  final := Landauer.ProbDist.copyDist p
  heat := 0
  second_law := by
    unfold Landauer.gibbsEntropy Landauer.ThermalBath.entropyChange
    rw [Landauer.shannonEntropy_copyDist, Landauer.shannonEntropy_prod_pointMass]
    simp

/-- Canonical embedding of `SteadyRegistrar.SteadyRegistrar` into `FiniteRegistrarRun`, pairing
    its erasure processes with zero-heat reversible copies (`idealBitCopy`). -/
noncomputable def FiniteRegistrarRun.ofSteadyRegistrar {Cell : Type*} [DecidableEq Cell]
    [Fintype Cell] (SR : SteadyRegistrar.SteadyRegistrar Cell) :
    FiniteRegistrarRun Cell SR.bath where
  ops := SR.ops
  start := SR.start
  final := SR.final
  valid := SR.valid
  writeDist := fun _ => Landauer.ProbDist.uniformBit
  writeBlank := fun _ => false
  writeProc := fun _ => idealBitCopy SR.bath Landauer.ProbDist.uniformBit false
  write_init := fun _ => rfl
  write_final := fun _ => rfl
  resetBlank := fun i => Classical.choose (SR.erased_blank i)
  resetProc := SR.erasure
  reset_final := fun i => Classical.choose_spec (SR.erased_blank i)

/-- The canonical embedding of `SteadyRegistrar.SteadyRegistrar` preserves heat and satisfies
    `UniformCellReset`. -/
theorem ofSteadyRegistrar_spec {Cell : Type*} [DecidableEq Cell] [Fintype Cell]
    (SR : SteadyRegistrar.SteadyRegistrar Cell) :
    (FiniteRegistrarRun.ofSteadyRegistrar SR).totalHeat = SR.heat ∧
    (FiniteRegistrarRun.ofSteadyRegistrar SR).UniformCellReset := by
  refine ⟨?_, fun i => SR.erased_uniform i⟩
  unfold FiniteRegistrarRun.ofSteadyRegistrar FiniteRegistrarRun.totalHeat
    FiniteRegistrarRun.writeHeat FiniteRegistrarRun.resetHeat
    SteadyRegistrar.SteadyRegistrar.heat
  simp [idealBitCopy]

/-- **Bounded-memory window heat bound (arbitrary final occupancy):**
    Any valid `FiniteRegistrarRun` writing `w` fresh records into a memory of capacity `C`
    under `UniformCellReset` resets at least `w - C` cells, erases at least `w - C` bits of
    Shannon entropy, and dissipates at least `((w : ℝ) - C) * (k_B T ln 2)` of heat. -/
theorem bounded_registrar_heat {Cell : Type*} [DecidableEq Cell] [Fintype Cell]
    {bath : Landauer.ThermalBath} (R : FiniteRegistrarRun Cell bath)
    {w C : ℕ} (hw : SteadyRegistrar.writes R.ops = w) (hC : Fintype.card Cell = C)
    (hUniform : R.UniformCellReset) :
    w - C ≤ SteadyRegistrar.resets R.ops ∧
    (w : ℝ) - (C : ℝ) ≤ R.erasedBits ∧
    ((w : ℝ) - (C : ℝ)) * (bath.kT * Real.log 2) ≤ R.totalHeat := by
  have hpig := SteadyRegistrar.writes_le_resets_add_card R.ops R.start R.final R.valid
  rw [hw, hC] at hpig
  have hres : w - C ≤ SteadyRegistrar.resets R.ops := by omega
  have hcast : (w : ℝ) - (C : ℝ) ≤ (SteadyRegistrar.resets R.ops : ℝ) := by
    have hpigR : (w : ℝ) ≤ (SteadyRegistrar.resets R.ops : ℝ) + (C : ℝ) := by exact_mod_cast hpig
    linarith
  have hbits := (R.erasedBits_eq_resets_of_uniform hUniform).2
  have hlandauerPos : 0 ≤ bath.kT * Real.log 2 :=
    (mul_pos bath.kT_pos (Real.log_pos one_lt_two)).le
  refine ⟨hres, hbits ▸ hcast, ?_⟩
  exact (mul_le_mul_of_nonneg_right (hbits ▸ hcast) hlandauerPos).trans R.totalHeat_ge_erasedBits

/-- **(Goal 1) `steady_registrar_heat`:**
    For a finite-memory registrar of capacity `C = Fintype.card Cell` that runs a steady cycle
    (`IsSteadyCycle : final = start`, returning to its initial memory state) and writes `w`
    fresh records coupled to `bath` (`T > 0`) under the Second Law and `UniformCellReset`:
    1. combinatorial resets equal fresh writes (`resets = w`),
    2. erased Shannon entropy equals `w * ln 2` nats (`w` bits),
    3. total heat satisfies the exact steady-cycle Landauer bound `w * (k_B T ln 2) ≤ totalHeat`,
    4. and a fortiori satisfies the capacity-offset bound `(w - C) * (k_B T ln 2) ≤ totalHeat`. -/
theorem steady_registrar_heat {Cell : Type*} [DecidableEq Cell] [Fintype Cell]
    {bath : Landauer.ThermalBath} (R : FiniteRegistrarRun Cell bath)
    {w C : ℕ} (hw : SteadyRegistrar.writes R.ops = w) (hC : Fintype.card Cell = C)
    (hCycle : R.IsSteadyCycle) (hUniform : R.UniformCellReset) :
    SteadyRegistrar.resets R.ops = w ∧
    R.erasedEntropy = (w : ℝ) * Real.log 2 ∧
    R.erasedBits = (w : ℝ) ∧
    (w : ℝ) * (bath.kT * Real.log 2) ≤ R.totalHeat ∧
    ((w : ℝ) - (C : ℝ)) * (bath.kT * Real.log 2) ≤ R.totalHeat := by
  have hres : SteadyRegistrar.resets R.ops = w := by
    rw [R.resets_eq_writes_of_steadyCycle hCycle, hw]
  obtain ⟨hent, hbits⟩ := R.erasedBits_eq_resets_of_uniform hUniform
  rw [hres] at hent hbits
  have hexact : (w : ℝ) * (bath.kT * Real.log 2) ≤ R.totalHeat := by
    rw [← hbits]
    exact R.totalHeat_ge_erasedBits
  have hbounded := (bounded_registrar_heat R hw hC hUniform).2.2
  exact ⟨hres, hent, hbits, hexact, hbounded⟩

/-! ### Section 2: Per-Time Record Rate Heat Bound (`record_rate_heat`) -/

/-- Asymptotic convergence of the finite-capacity per-time heat floor:
    `(r * t - C) * q / t → r * q` as `t → +∞`. -/
theorem rate_heat_floor_tendsto (r : ℝ) (C : ℕ) (q : ℝ) :
    Tendsto (fun t : ℝ => (r * t - (C : ℝ)) * q / t) atTop (𝓝 (r * q)) := by
  have h0 : Tendsto (fun t : ℝ => ((C : ℝ) * q) * t⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul ((C : ℝ) * q)
  have hlim : Tendsto (fun t : ℝ => r * q - ((C : ℝ) * q) * t⁻¹) atTop (𝓝 (r * q - 0)) :=
    tendsto_const_nhds.sub h0
  rw [sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have htne : t ≠ 0 := ht.ne'
  field_simp [htne]

/-- **(Goal 2) `record_rate_heat`:**
    Writing fresh records at rate `r` over time `t > 0` (`r * t ≤ writes (runs t).ops`) on a
    fixed finite memory of capacity `C = Fintype.card Cell` under the Second Law and
    `UniformCellReset`:
    1. at every `t > 0`, dissipated heat is at least `(r * t - C) * (k_B T ln 2)` and the
       realized heat rate is at least `(r * t - C) * (k_B T ln 2) / t`,
    2. the finite-window heat-rate floor `(r * t - C) * (k_B T ln 2) / t` tends to
       `r * (k_B T ln 2)` as `t → +∞`,
    3. for every `ε > 0`, the realized heat rate `(runs t).totalHeat / t` eventually exceeds
       `r * (k_B T ln 2) - ε` as `t → +∞` (long-run heat rate `≥ r k_B T ln 2`). -/
theorem record_rate_heat {Cell : Type*} [DecidableEq Cell] [Fintype Cell]
    {bath : Landauer.ThermalBath} {C : ℕ} (hC : Fintype.card Cell = C)
    (r : ℝ) (runs : ℝ → FiniteRegistrarRun Cell bath)
    (hRate : ∀ t : ℝ, 0 < t → r * t ≤ (SteadyRegistrar.writes (runs t).ops : ℝ))
    (hUniform : ∀ t : ℝ, 0 < t → (runs t).UniformCellReset) :
    (∀ t : ℝ, 0 < t →
      (r * t - (C : ℝ)) * (bath.kT * Real.log 2) ≤ (runs t).totalHeat ∧
      (r * t - (C : ℝ)) * (bath.kT * Real.log 2) / t ≤ (runs t).totalHeat / t) ∧
    Tendsto (fun t : ℝ => (r * t - (C : ℝ)) * (bath.kT * Real.log 2) / t)
      atTop (𝓝 (r * (bath.kT * Real.log 2))) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in atTop,
      r * (bath.kT * Real.log 2) - ε < (runs t).totalHeat / t) := by
  have hlandauerPos : 0 ≤ bath.kT * Real.log 2 :=
    (mul_pos bath.kT_pos (Real.log_pos one_lt_two)).le
  have hWindow : ∀ t : ℝ, 0 < t →
      (r * t - (C : ℝ)) * (bath.kT * Real.log 2) ≤ (runs t).totalHeat ∧
      (r * t - (C : ℝ)) * (bath.kT * Real.log 2) / t ≤ (runs t).totalHeat / t := by
    intro t ht
    have hbound := (bounded_registrar_heat (runs t) rfl hC (hUniform t ht)).2.2
    have hsub : r * t - (C : ℝ) ≤ (SteadyRegistrar.writes (runs t).ops : ℝ) - (C : ℝ) :=
      sub_le_sub_right (hRate t ht) (C : ℝ)
    have hheat : (r * t - (C : ℝ)) * (bath.kT * Real.log 2) ≤ (runs t).totalHeat :=
      (mul_le_mul_of_nonneg_right hsub hlandauerPos).trans hbound
    exact ⟨hheat, div_le_div_of_nonneg_right hheat ht.le⟩
  have hFloor := rate_heat_floor_tendsto r C (bath.kT * Real.log 2)
  refine ⟨hWindow, hFloor, fun ε hε => ?_⟩
  have hev := hFloor.eventually (lt_mem_nhds (sub_lt_self (r * (bath.kT * Real.log 2)) hε))
  filter_upwards [hev, eventually_gt_atTop (0 : ℝ)] with t hlt ht
  exact hlt.trans_le (hWindow t ht).2

/-! ### Section 3: Deriving Premise P (`P_of_finite_registrar`) -/

/-- **Definition (physical record):** a physical record is a fresh write of a steady
    finite-memory registrar (`IsSteadyCycle : final = start`, `1 ≤ writes ops`). -/
structure PhysicalRecord (Mem : Type*) [DecidableEq Mem] [Fintype Mem]
    (bath : Landauer.ThermalBath) where
  /-- Underlying finite-memory thermodynamic registrar run. -/
  run : FiniteRegistrarRun Mem bath
  /-- Steady-cycle condition: the registrar returns to its initial memory state. -/
  steady : run.IsSteadyCycle
  /-- A physical record performs at least one fresh write. -/
  fresh_write : 1 ≤ SteadyRegistrar.writes run.ops

/-- Collective realization of an abstract finite record `R : Registration.Record Event` on a
    single finite memory `Mem`: each recorded event in `R` is assigned injectively to a
    distinct fresh write of a steady finite-memory registrar run. -/
structure PhysicalRecordSet (Mem : Type*) [DecidableEq Mem] [Fintype Mem]
    (bath : Landauer.ThermalBath) {Event : Type*} (R : Registration.Record Event) where
  /-- Underlying finite-memory thermodynamic registrar run. -/
  run : FiniteRegistrarRun Mem bath
  /-- Steady-cycle condition: the registrar returns to its initial memory state. -/
  steady : run.IsSteadyCycle
  /-- Injection assigning each recorded event in `R` to a distinct fresh write of `run`. -/
  writeOf : {e // e ∈ R} → Fin (SteadyRegistrar.writes run.ops)
  /-- Distinct recorded events correspond to distinct fresh writes. -/
  writeOf_injective : Function.Injective writeOf

/-- Every `PhysicalRecord` under `UniformCellReset` dissipates at least `k_B T ln 2` of heat. -/
theorem PhysicalRecord.heat_ge_landauer {Mem : Type*} [DecidableEq Mem] [Fintype Mem]
    {bath : Landauer.ThermalBath} (rec : PhysicalRecord Mem bath)
    (hUniform : rec.run.UniformCellReset) :
    bath.kT * Real.log 2 ≤ rec.run.totalHeat := by
  have h := (steady_registrar_heat rec.run rfl rfl rec.steady hUniform).2.2.2.1
  have hw : (1 : ℝ) ≤ (SteadyRegistrar.writes rec.run.ops : ℝ) := by
    exact_mod_cast rec.fresh_write
  have hpos : 0 ≤ bath.kT * Real.log 2 :=
    (mul_pos bath.kT_pos (Real.log_pos one_lt_two)).le
  calc
    bath.kT * Real.log 2 = 1 * (bath.kT * Real.log 2) := (one_mul _).symm
    _ ≤ (SteadyRegistrar.writes rec.run.ops : ℝ) * (bath.kT * Real.log 2) :=
        mul_le_mul_of_nonneg_right hw hpos
    _ ≤ rec.run.totalHeat := h

/-- Construction of `Registration.Registrar Event` from per-event `PhysicalRecord`s:
    `Registrar.landauer` is now a proved theorem of `steady_registrar_heat`, not a premise. -/
noncomputable def PhysicalRecord.toRegistrar {Mem Event : Type*} [DecidableEq Mem] [Fintype Mem]
    {bath : Landauer.ThermalBath} (phys : Event → PhysicalRecord Mem bath)
    (hUniform : ∀ e, (phys e).run.UniformCellReset) :
    Registration.Registrar Event where
  kT := bath.kT
  hkT := bath.kT_pos
  cellHeat e := (phys e).run.totalHeat
  landauer e := (phys e).heat_ge_landauer (hUniform e)

/-- Realizing a finite record `R : Registration.Record Event` on a single finite memory `Mem`
    of arbitrary capacity via `PhysicalRecordSet` forces `R.card ≤ writes` and dissipates at
    least `|R| * (k_B T ln 2)` of heat. -/
theorem PhysicalRecordSet.heat_ge_card_mul_landauer {Mem Event : Type*} [DecidableEq Mem]
    [Fintype Mem] {bath : Landauer.ThermalBath} {R : Registration.Record Event}
    (rec : PhysicalRecordSet Mem bath R) (hUniform : rec.run.UniformCellReset) :
    R.card ≤ SteadyRegistrar.writes rec.run.ops ∧
    (R.card : ℝ) * (bath.kT * Real.log 2) ≤ rec.run.totalHeat := by
  have hcard : R.card ≤ SteadyRegistrar.writes rec.run.ops := by
    have hle := Fintype.card_le_of_injective rec.writeOf rec.writeOf_injective
    simpa using hle
  have hsteady := (steady_registrar_heat rec.run rfl rfl rec.steady hUniform).2.2.2.1
  have hpos : 0 ≤ bath.kT * Real.log 2 :=
    (mul_pos bath.kT_pos (Real.log_pos one_lt_two)).le
  refine ⟨hcard, ?_⟩
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hpos).trans hsteady

/-- Calibration identity linking `Premises.P'.heatRate` on a `2^r`-state alphabet to the
    per-step Landauer rate `r * (k_B T ln 2)` of `record_rate_heat`. -/
theorem heatRate_pow_two_eq (bath : Landauer.ThermalBath) (r : ℕ) :
    Premises.P'.heatRate bath (2 ^ r) = (r : ℝ) * (bath.kT * Real.log 2) := by
  unfold Premises.P'.heatRate
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
  ring

/-- **(Goal 3) `P_of_finite_registrar`:**
    Together with the single definition that a physical record is a fresh write of a steady
    finite-memory registrar (`PhysicalRecord`, `PhysicalRecordSet`), `steady_registrar_heat`
    and `record_rate_heat` derive Premise P across both `Hinge`/`Registration` and `Premises`:
    1. (`Registration` / `Chain` / `Spine` interface) Any family `phys : Event → PhysicalRecord Mem bath`
       satisfying `UniformCellReset` canonically inhabits `Registration.Registrar Event` with
       `|R| * (k_B T ln 2) ≤ reg.recordHeat R` for every finite record `R`;
    2. (`Hinge.H1` turbulent record price on one fixed finite memory `Mem`) For any flow satisfying
       `Hinge.H1 flow` whose `flow.record` is realized as a `PhysicalRecordSet Mem bath flow.record`
       under `UniformCellReset`, `k_B T ln 2 * Re^(9/4) ≤ rec.run.totalHeat`;
    3. (`Premises.P'` capacity-forced reset, window heat floor, and asymptotic `heatRate`)
       For any discrete-time family `runs : ℕ → FiniteRegistrarRun Mem bath` on capacity `C`
       writing at least `T * r` fresh records in `T` steps under `UniformCellReset`, overflow
       `C < T * r` forces at least one reset (`1 ≤ resets`), positive heat floor
       `0 < (T * r - C) * (k_B T ln 2) ≤ totalHeat`, and long-run heat rate eventually above
       `Premises.P'.heatRate bath (2 ^ r) - ε` for every `ε > 0`. -/
theorem P_of_finite_registrar {Mem Event : Type*} [DecidableEq Mem] [Fintype Mem]
    (bath : Landauer.ThermalBath) {C : ℕ} (hC : Fintype.card Mem = C) :
    (∀ (phys : Event → PhysicalRecord Mem bath),
      (∀ e, (phys e).run.UniformCellReset) →
      ∃ reg : Registration.Registrar Event,
        reg.kT = bath.kT ∧
        (∀ e, reg.cellHeat e = (phys e).run.totalHeat) ∧
        (∀ R : Registration.Record Event,
          (R.card : ℝ) * (bath.kT * Real.log 2) ≤ reg.recordHeat R)) ∧
    (∀ (flow : Hinge.Flow Event), Hinge.H1 flow →
      ∀ (rec : PhysicalRecordSet Mem bath flow.record),
        rec.run.UniformCellReset →
        (flow.record.card : ℝ) * (bath.kT * Real.log 2) ≤ rec.run.totalHeat ∧
        bath.kT * Real.log 2 * flow.scaling.Re ^ ((9 : ℝ) / 4) ≤ rec.run.totalHeat) ∧
    (∀ (r : ℕ) (runs : ℕ → FiniteRegistrarRun Mem bath),
      (∀ T : ℕ, T * r ≤ SteadyRegistrar.writes (runs T).ops) →
      (∀ T : ℕ, (runs T).UniformCellReset) →
      (∀ T : ℕ, C < T * r →
        1 ≤ SteadyRegistrar.resets (runs T).ops ∧
        0 < ((T : ℝ) * (r : ℝ) - (C : ℝ)) * (bath.kT * Real.log 2) ∧
        ((T : ℝ) * (r : ℝ) - (C : ℝ)) * (bath.kT * Real.log 2) ≤ (runs T).totalHeat) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℕ in atTop,
        Premises.P'.heatRate bath (2 ^ r) - ε < (runs T).totalHeat / (T : ℝ))) := by
  have hbitPos : 0 < bath.kT * Real.log 2 :=
    mul_pos bath.kT_pos (Real.log_pos one_lt_two)
  refine ⟨fun phys hU => ?_, fun flow h1 rec hU => ?_, fun r runs hWrite hU => ?_⟩
  · refine ⟨PhysicalRecord.toRegistrar phys hU, rfl, fun _ => rfl, fun R => ?_⟩
    exact (PhysicalRecord.toRegistrar phys hU).recordHeat_ge_card_mul_landauer R
  · have hrec := (rec.heat_ge_card_mul_landauer hU).2
    have hk41 : flow.scaling.Re ^ ((9 : ℝ) / 4) ≤ (flow.record.card : ℝ) :=
      Hinge.record_card_ge_re_nine_fourths _ _ h1.record_resolves_kolmogorov
    refine ⟨hrec, ?_⟩
    calc
      bath.kT * Real.log 2 * flow.scaling.Re ^ ((9 : ℝ) / 4)
        ≤ bath.kT * Real.log 2 * (flow.record.card : ℝ) :=
          mul_le_mul_of_nonneg_left hk41 hbitPos.le
      _ = (flow.record.card : ℝ) * (bath.kT * Real.log 2) := mul_comm _ _
      _ ≤ rec.run.totalHeat := hrec
  · refine ⟨fun T hover => ?_, fun ε hε => ?_⟩
    · have hb := bounded_registrar_heat (runs T) rfl hC (hU T)
      have hwT : T * r ≤ SteadyRegistrar.writes (runs T).ops := hWrite T
      have hres1 : 1 ≤ SteadyRegistrar.resets (runs T).ops := by
        have := hb.1
        omega
      have hoverR : (C : ℝ) < (T : ℝ) * (r : ℝ) := by exact_mod_cast hover
      have hposFloor : 0 < ((T : ℝ) * (r : ℝ) - (C : ℝ)) * (bath.kT * Real.log 2) :=
        mul_pos (sub_pos.mpr hoverR) hbitPos
      have hsub : (T : ℝ) * (r : ℝ) - (C : ℝ) ≤
          (SteadyRegistrar.writes (runs T).ops : ℝ) - (C : ℝ) := by
        have hwTR : (T : ℝ) * (r : ℝ) ≤ (SteadyRegistrar.writes (runs T).ops : ℝ) := by
          exact_mod_cast hwT
        linarith
      exact ⟨hres1, hposFloor, (mul_le_mul_of_nonneg_right hsub hbitPos.le).trans hb.2.2⟩
    · have hFloorNat :
          Tendsto (fun T : ℕ => ((r : ℝ) * (T : ℝ) - (C : ℝ)) * (bath.kT * Real.log 2) / (T : ℝ))
            atTop (𝓝 ((r : ℝ) * (bath.kT * Real.log 2))) :=
        (rate_heat_floor_tendsto (r : ℝ) C (bath.kT * Real.log 2)).comp tendsto_natCast_atTop_atTop
      rw [← heatRate_pow_two_eq bath r] at hFloorNat
      have hev := hFloorNat.eventually
        (lt_mem_nhds (sub_lt_self (Premises.P'.heatRate bath (2 ^ r)) hε))
      filter_upwards [hev, eventually_gt_atTop (0 : ℕ)] with T hlt hT
      have hTR : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
      have hb := (bounded_registrar_heat (runs T) rfl hC (hU T)).2.2
      have hwTR : (r : ℝ) * (T : ℝ) ≤ (SteadyRegistrar.writes (runs T).ops : ℝ) := by
        have : T * r ≤ SteadyRegistrar.writes (runs T).ops := hWrite T
        have hcast : (T : ℝ) * (r : ℝ) ≤ (SteadyRegistrar.writes (runs T).ops : ℝ) := by
          exact_mod_cast this
        linarith
      have hheat : ((r : ℝ) * (T : ℝ) - (C : ℝ)) * (bath.kT * Real.log 2) ≤ (runs T).totalHeat :=
        (mul_le_mul_of_nonneg_right (sub_le_sub_right hwTR (C : ℝ)) hbitPos.le).trans hb
      exact hlt.trans_le (div_le_div_of_nonneg_right hheat hTR.le)

/-! ### Section 4: Bennett's Point — Necessity of Steady Cycle and Finite Capacity (`reversible_copy_free`) -/

/-- One-shot zero-heat `FiniteRegistrarRun` writing `w ≤ Fintype.card Cell` fresh records into
    initially blank cells without resetting (`resets = 0`, `totalHeat = 0`). -/
noncomputable def zeroHeatFiniteRun {Cell : Type*} [DecidableEq Cell] [Fintype Cell]
    (bath : Landauer.ThermalBath) {w : ℕ} (_hw : w ≤ Fintype.card Cell) :
    FiniteRegistrarRun Cell bath :=
  let l : List Cell := ((Finset.univ : Finset Cell).toList).take w
  have hnd : l.Nodup := (Finset.nodup_toList _).sublist (List.take_sublist _ _)
  have hvalid : SteadyRegistrar.run ∅ (l.map SteadyRegistrar.Op.write) = some (∅ ∪ l.toFinset) :=
    SteadyRegistrar.run_writes_fresh l ∅ hnd (by simp)
  have hrs : SteadyRegistrar.resets (l.map SteadyRegistrar.Op.write) = 0 :=
    SteadyRegistrar.resets_map_write l
  have h0 : ∀ i : Fin (SteadyRegistrar.resets (l.map SteadyRegistrar.Op.write)), False :=
    fun i => by have := i.isLt; omega
  { ops := l.map SteadyRegistrar.Op.write
    start := ∅
    final := ∅ ∪ l.toFinset
    valid := hvalid
    writeDist := fun _ => Landauer.ProbDist.uniformBit
    writeBlank := fun _ => false
    writeProc := fun _ => idealBitCopy bath Landauer.ProbDist.uniformBit false
    write_init := fun _ => rfl
    write_final := fun _ => rfl
    resetBlank := fun i => (h0 i).elim
    resetProc := fun i => (h0 i).elim
    reset_final := fun i => (h0 i).elim }

/-- Properties of `zeroHeatFiniteRun`: writes `w` fresh records with `0` resets, `0` total heat,
    and `UniformCellReset` (vacuously, since no reset occurs). -/
theorem zeroHeatFiniteRun_spec {Cell : Type*} [DecidableEq Cell] [Fintype Cell]
    (bath : Landauer.ThermalBath) {w : ℕ} (hw : w ≤ Fintype.card Cell) :
    SteadyRegistrar.writes (zeroHeatFiniteRun bath hw).ops = w ∧
    SteadyRegistrar.resets (zeroHeatFiniteRun bath hw).ops = 0 ∧
    (zeroHeatFiniteRun bath hw).UniformCellReset ∧
    (zeroHeatFiniteRun bath hw).totalHeat = 0 := by
  have hlen : (((Finset.univ : Finset Cell).toList).take w).length = w := by simp [hw]
  have hrs : SteadyRegistrar.resets (zeroHeatFiniteRun bath hw).ops = 0 :=
    SteadyRegistrar.resets_map_write _
  refine ⟨?_, hrs, fun i => False.elim (by have := i.isLt; omega), ?_⟩
  · change SteadyRegistrar.writes
        ((((Finset.univ : Finset Cell).toList).take w).map SteadyRegistrar.Op.write) = w
    rw [SteadyRegistrar.writes_map_write, hlen]
  · unfold FiniteRegistrarRun.totalHeat FiniteRegistrarRun.writeHeat FiniteRegistrarRun.resetHeat
    have hw0 : (∑ j, ((zeroHeatFiniteRun bath hw).writeProc j).heat) = 0 := by
      simp [zeroHeatFiniteRun, idealBitCopy]
    have hr0 : (∑ i, ((zeroHeatFiniteRun bath hw).resetProc i).heat) = 0 := by
      refine Finset.sum_eq_zero fun i _ => False.elim ?_
      have := i.isLt
      omega
    linarith

/-- Reversible swap of a uniform bit from a working cell into a prepared blank auxiliary cell:
    the working cell returns to `ProbDist.pointMass false`, yet because total memory was expanded
    rather than erased, joint Shannon entropy is unchanged and `heat = 0` obeys `second_law`. -/
noncomputable def reversibleSwapProcess (bath : Landauer.ThermalBath) :
    Landauer.ThermodynamicProcess (Ω := Bool × Bool) bath where
  initial := Landauer.ProbDist.uniformBit.prod (Landauer.ProbDist.pointMass false)
  final := (Landauer.ProbDist.pointMass false).prod Landauer.ProbDist.uniformBit
  heat := 0
  second_law := by
    unfold Landauer.gibbsEntropy Landauer.ThermalBath.entropyChange
    simp [Landauer.shannonEntropy_prod, Landauer.shannonEntropy_pointMass]

/-- **(Goal 4) `reversible_copy_free` (Bennett 1982 — necessity of both conditions):**
    Zero heat is achievable under `ThermodynamicProcess.second_law` whenever either
    `IsSteadyCycle` or fixed finite capacity is dropped, whereas keeping them forces positive heat:
    1. **Reversible copy (`Bool × Bool`):** copying `ProbDist.uniformBit` into a blank cell
       costs `heat = 0` under `second_law`.
    2. **Dropping `IsSteadyCycle` on finite capacity `C` (`1 ≤ w ≤ C`):** a `FiniteRegistrarRun`
       on `Fin C` writes `w` fresh records under `UniformCellReset` with `¬ IsSteadyCycle`,
       `resets = 0`, and `totalHeat = 0`; by contrast, any `IsSteadyCycle` run on `Fin C` writing
       `w ≥ 1` fresh records under `UniformCellReset` satisfies `0 < totalHeat`.
    3. **Dropping fixed finite capacity:** for every `w : ℕ`, an unbounded cell supply (`ℕ`)
       writes `w` fresh records with `0` resets, a growing memory (`Fin w`) writes `w` fresh
       records at `totalHeat = 0`, and a working binary cell can even return to blank
       (`pointMass false`) at `heat = 0` by reversibly swapping into a fresh auxiliary cell
       (`reversibleSwapProcess`); by contrast, fixing capacity at `C < w` forces `0 < totalHeat`
       even without `IsSteadyCycle`. -/
theorem reversible_copy_free (bath : Landauer.ThermalBath) :
    (∃ proc : Landauer.ThermodynamicProcess (Ω := Bool × Bool) bath,
      proc.initial = Landauer.ProbDist.uniformBit.prod (Landauer.ProbDist.pointMass false) ∧
      proc.final = Landauer.ProbDist.copyDist Landauer.ProbDist.uniformBit ∧
      proc.heat = 0) ∧
    (∀ {w C : ℕ}, 1 ≤ w → w ≤ C →
      (∃ R : FiniteRegistrarRun (Fin C) bath,
        Fintype.card (Fin C) = C ∧
        SteadyRegistrar.writes R.ops = w ∧
        R.UniformCellReset ∧
        ¬ R.IsSteadyCycle ∧
        SteadyRegistrar.resets R.ops = 0 ∧
        R.totalHeat = 0) ∧
      (∀ R : FiniteRegistrarRun (Fin C) bath,
        SteadyRegistrar.writes R.ops = w →
        R.IsSteadyCycle →
        R.UniformCellReset →
        0 < R.totalHeat)) ∧
    (∀ w : ℕ,
      (∃ ops : List (SteadyRegistrar.Op ℕ), ∃ final : Finset ℕ,
        SteadyRegistrar.run ∅ ops = some final ∧
        SteadyRegistrar.writes ops = w ∧
        SteadyRegistrar.resets ops = 0) ∧
      (∃ R : FiniteRegistrarRun (Fin w) bath,
        SteadyRegistrar.writes R.ops = w ∧
        R.UniformCellReset ∧
        SteadyRegistrar.resets R.ops = 0 ∧
        R.totalHeat = 0)) ∧
    (∃ swapProc : Landauer.ThermodynamicProcess (Ω := Bool × Bool) bath,
      swapProc.initial = Landauer.ProbDist.uniformBit.prod (Landauer.ProbDist.pointMass false) ∧
      swapProc.final = (Landauer.ProbDist.pointMass false).prod Landauer.ProbDist.uniformBit ∧
      swapProc.heat = 0) ∧
    (∀ {w C : ℕ}, C < w → ∀ R : FiniteRegistrarRun (Fin C) bath,
      SteadyRegistrar.writes R.ops = w →
      R.UniformCellReset →
      0 < R.totalHeat) := by
  have hbitPos : 0 < bath.kT * Real.log 2 :=
    mul_pos bath.kT_pos (Real.log_pos one_lt_two)
  refine ⟨⟨idealBitCopy bath Landauer.ProbDist.uniformBit false, rfl, rfl, rfl⟩,
    fun {w C} hw1 hwC => ⟨?_, ?_⟩,
    fun w => ⟨SteadyRegistrar.unbounded_writes w, ?_⟩,
    ⟨reversibleSwapProcess bath, rfl, rfl, rfl⟩,
    fun {w C} hCw R hw hU => ?_⟩
  · have hwCard : w ≤ Fintype.card (Fin C) := by simpa using hwC
    obtain ⟨hwr, hrs, hU, hheat⟩ := zeroHeatFiniteRun_spec (Cell := Fin C) bath hwCard
    refine ⟨zeroHeatFiniteRun bath hwCard, Fintype.card_fin C, hwr, hU, ?_, hrs, hheat⟩
    intro hCycle
    have hEq := (zeroHeatFiniteRun bath hwCard).resets_eq_writes_of_steadyCycle hCycle
    omega
  · intro R hw hCycle hU
    have hst := (steady_registrar_heat R hw (Fintype.card_fin C) hCycle hU).2.2.2.1
    have hwPos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw1
    exact (mul_pos hwPos hbitPos).trans_le hst
  · have hwCard : w ≤ Fintype.card (Fin w) := by simp
    obtain ⟨hwr, hrs, hU, hheat⟩ := zeroHeatFiniteRun_spec (Cell := Fin w) bath hwCard
    exact ⟨zeroHeatFiniteRun bath hwCard, hwr, hU, hrs, hheat⟩
  · have hb := (bounded_registrar_heat R hw (Fintype.card_fin C) hU).2.2
    have hdiff : 0 < (w : ℝ) - (C : ℝ) := sub_pos.mpr (by exact_mod_cast hCw)
    exact (mul_pos hdiff hbitPos).trans_le hb

end Unification.RecordPrice

-- Audit coverage for every theorem proved in Unification.RecordPrice
#print axioms Unification.RecordPrice.FiniteRegistrarRun.writeProc_heat_nonneg
#print axioms Unification.RecordPrice.FiniteRegistrarRun.writeHeat_nonneg
#print axioms Unification.RecordPrice.FiniteRegistrarRun.erasedEntropy_eq_sum_initial
#print axioms Unification.RecordPrice.FiniteRegistrarRun.resetHeat_ge_erasedEntropy
#print axioms Unification.RecordPrice.FiniteRegistrarRun.totalHeat_ge_erasedBits
#print axioms Unification.RecordPrice.FiniteRegistrarRun.erasedBits_eq_resets_of_uniform
#print axioms Unification.RecordPrice.FiniteRegistrarRun.totalHeat_ge_resets_mul_landauer
#print axioms Unification.RecordPrice.FiniteRegistrarRun.resets_eq_writes_of_steadyCycle
#print axioms Unification.RecordPrice.ofSteadyRegistrar_spec
#print axioms Unification.RecordPrice.bounded_registrar_heat
#print axioms Unification.RecordPrice.steady_registrar_heat
#print axioms Unification.RecordPrice.rate_heat_floor_tendsto
#print axioms Unification.RecordPrice.record_rate_heat
#print axioms Unification.RecordPrice.PhysicalRecord.heat_ge_landauer
#print axioms Unification.RecordPrice.PhysicalRecordSet.heat_ge_card_mul_landauer
#print axioms Unification.RecordPrice.heatRate_pow_two_eq
#print axioms Unification.RecordPrice.P_of_finite_registrar
#print axioms Unification.RecordPrice.zeroHeatFiniteRun_spec
#print axioms Unification.RecordPrice.reversible_copy_free
