/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic
import Unification.GibbsClausius
import Unification.Landauer

/-!
# Energetics of Rotary Molecular Motors (Bacterial Flagellar Motor & Archaellum)

**Tier A** — standard equilibrium and nonequilibrium biophysics, upstreamable, no programme
ontology.

This module derives the Second Law efficiency bound, stall-torque equality condition, and
implied stoichiometry lower bound for steady-state rotary molecular motors directly from
`Unification.Landauer.ThermodynamicProcess` (Clausius inequality) and `Unification.GibbsClausius`
(Gibbs relaxation and KL entropy production):

1. **General rotary motor revolution (`RotaryMotorCycle`)**:
   A finite-state rotary motor coupled to a thermal bath `bath : ThermalBath` executes one
   complete `2π` revolution returning to the same conformational distribution
   (`proc.initial = proc.final`), consuming chemical/electrochemical input energy `energyInput`
   and performing mechanical work `torque * (2 * Real.pi)` against an external load. First-law
   energy balance fixes the heat delivered to the bath as `Q = energyInput - torque * (2 * π)`.
   Applying `Unification.Landauer.heat_ge_of_second_law` proves:
   - `torque_mul_two_pi_le`: `τ * (2 * π) ≤ E_in` (`PROVED`),
   - `efficiency_le_one`: `η = (τ * 2π) / E_in ≤ 1` (`PROVED`),
   - `stallTorque_iff_zero_heat`: `τ = E_in / (2 * π) ↔ Q = 0` (`PROVED`).
2. **Ion-driven bacterial flagellar motor (`IonMotorCycle`)**:
   Specializing to `E_in = n * q * Δp` (ion stoichiometry `n`, elementary charge `q > 0`,
   ion-motive force `Δp > 0`) proves:
   - `IonMotorCycle.efficiency_bound`: `τ * (2 * π) ≤ n * q * Δp` (`PROVED`),
   - `IonMotorCycle.stallTorque_eq_iff`: equality iff reversible (`Q = 0`) (`PROVED`),
   - `minIonsPerRev τ Δp q = τ * (2 * π) / (q * Δp)` and `IonMotorCycle.minIonsPerRev_le`:
     the computable stoichiometry lower bound `minIonsPerRev τ Δp q ≤ n` audited against
     published measurements in `rust/motor-check` (`PROVED`).
3. **ATP-driven archaellum (`AtpMotorCycle`)**:
   Specializing to `E_in = n_ATP * ΔG_ATP` (ATP molecules per revolution `n_ATP`, hydrolysis
   free energy `ΔG_ATP > 0`) proves the analogous efficiency bound, stall-torque equality, and
   computable lower bound `minAtpPerRev τ ΔG_ATP ≤ n_ATP` (`PROVED`).
4. **Non-vacuous Gibbs-state witnesses (`mkPeriodicGibbsCycle`, `ionMotorWitness`, `atpMotorWitness`)**:
   Explicitly construct valid motor cycles via `Unification.Landauer.second_law_of_heat_ge_entropy_drop`
   and `Unification.GibbsClausius.relaxationProcess` (F2 non-vacuity check).
-/

namespace Unification.CellBio.Motors.Energetics

open Unification.Landauer Unification.GibbsClausius Unification.WriteFluctuation

noncomputable section

/-- A single full (`2π`-radian) steady-state revolution of a finite-state rotary molecular motor
coupled to a thermal bath `bath`, consuming input free energy `energyInput` and delivering
mechanical work `torque * (2 * π)` against an external load. -/
structure RotaryMotorCycle (Ω : Type*) [Fintype Ω] (bath : ThermalBath) where
  /-- Underlying thermodynamic transition over one complete revolution. -/
  proc : ThermodynamicProcess (Ω := Ω) bath
  /-- Periodic steady state: the motor conformational distribution returns to its starting law. -/
  periodic : proc.final = proc.initial
  /-- Chemical or electrochemical free energy supplied to the motor per revolution. -/
  energyInput : ℝ
  /-- Mechanical torque `τ` developed by the motor during the revolution. -/
  torque : ℝ
  /-- First-law energy balance over one periodic revolution: heat delivered to the bath equals
  input free energy minus mechanical work `τ · 2π`. -/
  first_law : proc.heat = energyInput - torque * (2 * Real.pi)

namespace RotaryMotorCycle

variable {Ω : Type*} [Fintype Ω] {bath : ThermalBath}

/-- Mechanical work done by the motor in one full revolution: `W = τ · 2π`. -/
def workPerRev (M : RotaryMotorCycle Ω bath) : ℝ :=
  M.torque * (2 * Real.pi)

/-- Thermodynamic stall torque `τ_stall = E_in / (2π)`. -/
def stallTorque (M : RotaryMotorCycle Ω bath) : ℝ :=
  M.energyInput / (2 * Real.pi)

/-- Mechanical energy conversion efficiency `η = (τ · 2π) / E_in`. -/
def efficiency (M : RotaryMotorCycle Ω bath) : ℝ :=
  M.workPerRev / M.energyInput

/-- Over a periodic revolution, the Second Law (`heat_ge_of_second_law`) forces nonnegative heat
dissipation `0 ≤ Q`. -/
theorem heat_nonneg (M : RotaryMotorCycle Ω bath) : 0 ≤ M.proc.heat := by
  have h := heat_ge_of_second_law M.proc
  rw [M.periodic, sub_self, mul_zero] at h
  exact h

/-- **Second Law work bound for a rotary motor:** `τ · 2π ≤ E_in`. -/
theorem torque_mul_two_pi_le (M : RotaryMotorCycle Ω bath) :
    M.torque * (2 * Real.pi) ≤ M.energyInput := by
  have h := M.heat_nonneg
  rw [M.first_law] at h
  linarith

/-- Torque cannot exceed the thermodynamic stall torque `E_in / (2π)`. -/
theorem torque_le_stallTorque (M : RotaryMotorCycle Ω bath) :
    M.torque ≤ M.stallTorque := by
  unfold stallTorque
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  exact (le_div_iff₀ h2pi).mpr M.torque_mul_two_pi_le

/-- **Stall torque is the exact reversible (zero-dissipation) equality case:**
`τ = E_in / (2π) ↔ Q = 0`. -/
theorem stallTorque_iff_zero_heat (M : RotaryMotorCycle Ω bath) :
    M.torque = M.stallTorque ↔ M.proc.heat = 0 := by
  unfold stallTorque
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [M.first_law]
  constructor
  · intro h
    rw [h, div_mul_cancel₀ _ h2pi, sub_self]
  · intro h
    have hmul : M.torque * (2 * Real.pi) = M.energyInput := by linarith
    exact (eq_div_iff h2pi).mpr hmul

/-- Mechanical conversion efficiency is bounded above by `1` whenever `E_in > 0`. -/
theorem efficiency_le_one (M : RotaryMotorCycle Ω bath) (hE : 0 < M.energyInput) :
    M.efficiency ≤ 1 := by
  unfold efficiency workPerRev
  exact (div_le_one hE).mpr M.torque_mul_two_pi_le

/-- Efficiency attains `1` if and only if the motor operates at stall torque (`Q = 0`). -/
theorem efficiency_eq_one_iff (M : RotaryMotorCycle Ω bath) (hE : 0 < M.energyInput) :
    M.efficiency = 1 ↔ M.torque = M.stallTorque := by
  rw [M.stallTorque_iff_zero_heat, M.first_law]
  unfold efficiency workPerRev
  rw [div_eq_one_iff_eq hE.ne']
  constructor <;> intro h <;> linarith

end RotaryMotorCycle

/-! ### Section 1: Bacterial Flagellar Motor (Ion-Motive Force) -/

/-- A steady-state revolution of an ion-driven bacterial flagellar motor (e.g. H⁺-driven
*E. coli* or Na⁺-driven *Vibrio* / chimeric motor) with stoichiometry `n` ions per revolution,
ion charge `q > 0`, and transmembrane ion-motive force `Δp > 0`. -/
structure IonMotorCycle (Ω : Type*) [Fintype Ω] (bath : ThermalBath) where
  /-- Underlying periodic rotary motor cycle. -/
  cycle : RotaryMotorCycle Ω bath
  /-- Number of coupling ions translocated per complete revolution. -/
  nIons : ℝ
  /-- Ion charge magnitude `q > 0`. -/
  charge : ℝ
  /-- Transmembrane ion-motive force `Δp > 0`. -/
  imf : ℝ
  hq : 0 < charge
  himf : 0 < imf
  /-- Input free energy per revolution is `n · q · Δp`. -/
  energy_eq : cycle.energyInput = nIons * charge * imf

/-- Implied thermodynamic lower bound on ion stoichiometry per revolution from a measured
torque `τ`, ion-motive force `Δp`, and ion charge `q`:
`n_min(τ, Δp, q) = τ · 2π / (q · Δp)`. -/
def minIonsPerRev (torque imf charge : ℝ) : ℝ :=
  torque * (2 * Real.pi) / (charge * imf)

/-- Ion-driven thermodynamic stall torque `τ_stall(n, q, Δp) = n · q · Δp / (2π)`. -/
def ionStallTorque (nIons charge imf : ℝ) : ℝ :=
  nIons * charge * imf / (2 * Real.pi)

namespace IonMotorCycle

variable {Ω : Type*} [Fintype Ω] {bath : ThermalBath}

/-- **Bacterial flagellar motor efficiency bound (Second Law):** `τ · 2π ≤ n · q · Δp`. -/
theorem efficiency_bound (M : IonMotorCycle Ω bath) :
    M.cycle.torque * (2 * Real.pi) ≤ M.nIons * M.charge * M.imf := by
  rw [← M.energy_eq]
  exact M.cycle.torque_mul_two_pi_le

/-- **Stall torque equality case:** `τ = n · q · Δp / (2π)` iff zero heat is dissipated
(`Q = 0`). -/
theorem stallTorque_eq_iff (M : IonMotorCycle Ω bath) :
    M.cycle.torque = ionStallTorque M.nIons M.charge M.imf ↔ M.cycle.proc.heat = 0 := by
  unfold ionStallTorque
  rw [← M.energy_eq]
  exact M.cycle.stallTorque_iff_zero_heat

/-- **Implied lower bound on ion stoichiometry:** any motor operating at torque `τ` under
ion-motive force `Δp` and charge `q` must translocate at least `minIonsPerRev τ Δp q` ions
per revolution. -/
theorem minIonsPerRev_le (M : IonMotorCycle Ω bath) :
    minIonsPerRev M.cycle.torque M.imf M.charge ≤ M.nIons := by
  unfold minIonsPerRev
  have hqimf : 0 < M.charge * M.imf := mul_pos M.hq M.himf
  rw [div_le_iff₀ hqimf]
  have h := M.efficiency_bound
  linarith

end IonMotorCycle

/-- `minIonsPerRev` is strictly increasing in torque `τ` for fixed `q > 0, Δp > 0`. -/
theorem minIonsPerRev_strictMono_torque {imf charge τ₁ τ₂ : ℝ}
    (hq : 0 < charge) (himf : 0 < imf) (hτ : τ₁ < τ₂) :
    minIonsPerRev τ₁ imf charge < minIonsPerRev τ₂ imf charge := by
  unfold minIonsPerRev
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hden : 0 < charge * imf := mul_pos hq himf
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hτ h2pi) hden

/-- `minIonsPerRev` is strictly decreasing in ion-motive force `Δp` for fixed `τ > 0, q > 0`. -/
theorem minIonsPerRev_strictAnti_imf {torque charge imf₁ imf₂ : ℝ}
    (hτ : 0 < torque) (hq : 0 < charge) (h1 : 0 < imf₁) (h12 : imf₁ < imf₂) :
    minIonsPerRev torque imf₂ charge < minIonsPerRev torque imf₁ charge := by
  unfold minIonsPerRev
  have hnum : 0 < torque * (2 * Real.pi) := by positivity
  have hd1 : 0 < charge * imf₁ := mul_pos hq h1
  exact div_lt_div_of_pos_left hnum hd1 (mul_lt_mul_of_pos_left h12 hq)

/-! ### Section 2: Archaellum Contrast (ATP-Driven Rotary Motor) -/

/-- A steady-state revolution of an ATP-driven rotary motor (specifically the archaeal
archaellum, homologous to bacterial type IV pili), consuming `nAtp` molecules of ATP per
revolution at hydrolysis free energy `deltaGAtp > 0` per ATP. -/
structure AtpMotorCycle (Ω : Type*) [Fintype Ω] (bath : ThermalBath) where
  /-- Underlying periodic rotary motor cycle. -/
  cycle : RotaryMotorCycle Ω bath
  /-- Number of ATP molecules hydrolysed per complete revolution. -/
  nAtp : ℝ
  /-- Free energy released per ATP hydrolysis event (`ΔG_ATP > 0`). -/
  deltaGAtp : ℝ
  hdG : 0 < deltaGAtp
  /-- Input free energy per revolution is `n_ATP · ΔG_ATP`. -/
  energy_eq : cycle.energyInput = nAtp * deltaGAtp

/-- Implied thermodynamic lower bound on ATP stoichiometry per revolution from a measured
torque `τ` and hydrolysis free energy `ΔG_ATP`: `n_ATP,min = τ · 2π / ΔG_ATP`. -/
def minAtpPerRev (torque deltaGAtp : ℝ) : ℝ :=
  torque * (2 * Real.pi) / deltaGAtp

/-- ATP-driven thermodynamic stall torque `τ_stall = n_ATP · ΔG_ATP / (2π)`. -/
def atpStallTorque (nAtp deltaGAtp : ℝ) : ℝ :=
  nAtp * deltaGAtp / (2 * Real.pi)

namespace AtpMotorCycle

variable {Ω : Type*} [Fintype Ω] {bath : ThermalBath}

/-- **Archaellum ATP efficiency bound (Second Law):** `τ · 2π ≤ n_ATP · ΔG_ATP`. -/
theorem efficiency_bound (M : AtpMotorCycle Ω bath) :
    M.cycle.torque * (2 * Real.pi) ≤ M.nAtp * M.deltaGAtp := by
  rw [← M.energy_eq]
  exact M.cycle.torque_mul_two_pi_le

/-- **Archaellum stall-torque equality case:** `τ = n_ATP · ΔG_ATP / (2π) ↔ Q = 0`. -/
theorem stallTorque_eq_iff (M : AtpMotorCycle Ω bath) :
    M.cycle.torque = atpStallTorque M.nAtp M.deltaGAtp ↔ M.cycle.proc.heat = 0 := by
  unfold atpStallTorque
  rw [← M.energy_eq]
  exact M.cycle.stallTorque_iff_zero_heat

/-- **Implied lower bound on ATP stoichiometry per revolution:**
`minAtpPerRev τ ΔG_ATP ≤ n_ATP`. -/
theorem minAtpPerRev_le (M : AtpMotorCycle Ω bath) :
    minAtpPerRev M.cycle.torque M.deltaGAtp ≤ M.nAtp := by
  unfold minAtpPerRev
  rw [div_le_iff₀ M.hdG]
  exact M.efficiency_bound

end AtpMotorCycle

/-! ### Section 3: Connection to Gibbs Relaxation (`GibbsClausius`) and Non-Vacuous Witnesses -/

/-- A periodic Gibbs-relaxation revolution starting and ending at `gibbs bath E` with heat
`Q = E_in - τ · 2π ≥ 0`, verified via `Unification.Landauer.second_law_of_heat_ge_entropy_drop`. -/
def mkPeriodicGibbsCycle {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (bath : ThermalBath) (E : Ω → ℝ) (energyInput torque : ℝ)
    (hQ : torque * (2 * Real.pi) ≤ energyInput) : RotaryMotorCycle Ω bath where
  proc :=
    { initial := gibbs bath E
      final := gibbs bath E
      heat := energyInput - torque * (2 * Real.pi)
      second_law := second_law_of_heat_ge_entropy_drop (gibbs bath E) (gibbs bath E) (by
        rw [sub_self, mul_zero]
        linarith) }
  periodic := rfl
  energyInput := energyInput
  torque := torque
  first_law := rfl

/-- When a motor also undergoes a non-equilibrium relaxation from distribution `p` to `gibbs bath E`
at fixed energy `E`, `Unification.GibbsClausius.relaxation_production_eq_kl` shows the additional
irreversible entropy production is `k_B · D_KL(p ‖ γ_E) ≥ 0`. -/
theorem gibbs_relaxation_dissipation_nonneg {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (bath : ThermalBath) (E : Ω → ℝ) (p : ProbDist Ω) :
    0 ≤ gibbsEntropy bath.k (gibbs bath E) - gibbsEntropy bath.k p +
      bath.entropyChange (stateEnergy p E - stateEnergy (gibbs bath E) E) := by
  rw [relaxation_production_eq_kl]
  exact mul_nonneg bath.hk.le (kl_gibbs_nonneg p E)

/-- Non-vacuous witness for `IonMotorCycle` (unit bath, 2-state stator, `n = 1601`, `q = 1`,
`Δp = 1`, `τ = 200`). -/
def ionMotorWitness (bath : ThermalBath) : IonMotorCycle Bool bath where
  cycle := mkPeriodicGibbsCycle bath (fun _ => 0) 1601 200 (by
    have hpi : Real.pi < 4 := Real.pi_lt_four
    linarith)
  nIons := 1601
  charge := 1
  imf := 1
  hq := one_pos
  himf := one_pos
  energy_eq := by dsimp [mkPeriodicGibbsCycle]; ring

/-- Non-vacuous witness for `AtpMotorCycle` (archaellum-scale witness: `n_ATP = 6`, `ΔG_ATP = 80`,
`τ = 50`). -/
def atpMotorWitness (bath : ThermalBath) : AtpMotorCycle Bool bath where
  cycle := mkPeriodicGibbsCycle bath (fun _ => 0) (6 * 80) 50 (by
    have hpi : Real.pi < 4 := Real.pi_lt_four
    linarith)
  nAtp := 6
  deltaGAtp := 80
  hdG := by norm_num
  energy_eq := rfl

end

end Unification.CellBio.Motors.Energetics

#print axioms Unification.CellBio.Motors.Energetics.RotaryMotorCycle.heat_nonneg
#print axioms Unification.CellBio.Motors.Energetics.RotaryMotorCycle.torque_mul_two_pi_le
#print axioms Unification.CellBio.Motors.Energetics.RotaryMotorCycle.torque_le_stallTorque
#print axioms Unification.CellBio.Motors.Energetics.RotaryMotorCycle.stallTorque_iff_zero_heat
#print axioms Unification.CellBio.Motors.Energetics.RotaryMotorCycle.efficiency_le_one
#print axioms Unification.CellBio.Motors.Energetics.RotaryMotorCycle.efficiency_eq_one_iff
#print axioms Unification.CellBio.Motors.Energetics.IonMotorCycle.efficiency_bound
#print axioms Unification.CellBio.Motors.Energetics.IonMotorCycle.stallTorque_eq_iff
#print axioms Unification.CellBio.Motors.Energetics.IonMotorCycle.minIonsPerRev_le
#print axioms Unification.CellBio.Motors.Energetics.minIonsPerRev_strictMono_torque
#print axioms Unification.CellBio.Motors.Energetics.minIonsPerRev_strictAnti_imf
#print axioms Unification.CellBio.Motors.Energetics.AtpMotorCycle.efficiency_bound
#print axioms Unification.CellBio.Motors.Energetics.AtpMotorCycle.stallTorque_eq_iff
#print axioms Unification.CellBio.Motors.Energetics.AtpMotorCycle.minAtpPerRev_le
#print axioms Unification.CellBio.Motors.Energetics.gibbs_relaxation_dissipation_nonneg
