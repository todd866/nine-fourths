/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Torque–Speed Curve of a Two-Step Stator Cycle

**Tier A** — standard biophysics (stator mechanochemical kinetics), upstreamable, no programme
ontology.

This module formalises a two-step stator mechanochemical cycle with a load-independent chemical /
ion-translocation step (rate `k_c > 0`, waiting time `1 / k_c`) in series with a load-dependent
overdamped mechanical powerstroke of angular step `δ > 0`, driving free energy `Δμ > 0`
(thermodynamic stall torque `τ_stall = Δμ / δ`), and internal viscous drag `γ > 0`:

  t_step(τ) = 1 / k_c + γ · δ / (τ_stall - τ),      0 ≤ τ < τ_stall.

Inverting `ω(τ) = δ / t_step(τ)` yields the exact closed-form torque–speed relation

  τ(ω) = τ_stall - (γ · ω_c · ω) / (ω_c - ω),       ω_c = δ · k_c,

on `0 ≤ ω ≤ ω_max`, where `ω_max = ω_c · τ_stall / (τ_stall + γ · ω_c)` is the zero-torque
maximum speed (cf. Chen & Berg 2000, *Biophys. J.* 78:1036–1041; Berg 2003, *Annu. Rev.
Biochem.* 72:19–54).

## Main results (`PROVED` in this stator-cycle model)

1. **Exact step-time inversion (`speed_torque_inverse`, `torque_speed_inverse`):**
   `speed(torque(ω)) = ω` on `[0, ω_max]` and `torque(speed(τ)) = τ` on `[0, τ_stall)`.
2. **Boundary limits (`torque_zero`, `torque_at_maxSpeed`, `maxSpeed_lt_kineticCeiling`):**
   - At zero speed (`ω = 0`), torque equals the thermodynamic bound `τ_stall = Δμ / δ`,
     independent of the kinetic rate `k_c`.
   - At zero torque, speed is `ω_max = ω_c · τ_stall / (τ_stall + γ · ω_c) < ω_c`, bounded
     strictly by the kinetic ceiling `ω_c = δ · k_c`.
3. **Strict concavity and two-regime knee (`hasDerivAt_torque`, `torque_strictAntiOn`,
   `torqueSlope_strictAntiOn`, `two_regime_knee`):**
   - The slope `dτ/dω = -γ · ω_c² / (ω_c - ω)²` is strictly negative and strictly decreasing
     on `[0, ω_max]` (concave downward).
   - Define the closed-form knee speed
       `ω_knee = ω_c · (1 - √(γ · ω_c / (τ_stall + γ · ω_c)))`.
     Then `ω_max / 2 < ω_knee < ω_max`, and the slope magnitude `|dτ/dω|` crosses the mean
     secant slope `τ_stall / ω_max` **uniquely at `ω = ω_knee`**:
     - **Low-speed plateau regime (`0 ≤ ω < ω_knee`):** `|dτ/dω| < τ_stall / ω_max` (torque
       stays close to the thermodynamic stall plateau).
     - **High-speed kinetic-fall regime (`ω_knee < ω ≤ ω_max`):** `|dτ/dω| > τ_stall / ω_max`
       (torque drops sharply toward zero as speed approaches the kinetic limit).
4. **Power optimality of the knee (`power_le_at_knee`, `power_lt_at_knee_of_ne`):**
   Mechanical power `P(ω) = ω · τ(ω)` attains its unique strict global maximum on `[0, ω_max]`
   at the exact same closed-form knee speed `ω_knee`.
-/

namespace Unification.CellBio.Motors.TorqueSpeed

open Set

noncomputable section

/-- Parameters of a two-step stator mechanochemical cycle:
chemical translocation rate `k_c`, angular step `δ`, step free energy `Δμ`, and internal
mechanical drag `γ`. -/
structure StatorCycle where
  /-- Load-independent chemical / ion-translocation step rate `k_c > 0`. -/
  kChem : ℝ
  /-- Angular advance per mechanochemical cycle `δ > 0`. -/
  stepAngle : ℝ
  /-- Electrochemical free energy supplied per step `Δμ > 0`. -/
  stepFreeEnergy : ℝ
  /-- Internal mechanical friction coefficient of the powerstroke `γ > 0`. -/
  internalDrag : ℝ
  hkChem : 0 < kChem
  hstepAngle : 0 < stepAngle
  hstepFreeEnergy : 0 < stepFreeEnergy
  hinternalDrag : 0 < internalDrag

namespace StatorCycle

variable (M : StatorCycle)

/-- Thermodynamic stall torque `τ_stall = Δμ / δ`. -/
def stallTorque : ℝ := M.stepFreeEnergy / M.stepAngle

/-- Kinetic ceiling speed `ω_c = δ · k_c` set solely by the chemical rate limit. -/
def kineticCeiling : ℝ := M.stepAngle * M.kChem

/-- Dimensionless drag-to-drive ratio `ε = γ · ω_c / τ_stall > 0`. -/
def dragRatio : ℝ := M.internalDrag * M.kineticCeiling / M.stallTorque

/-- Zero-torque maximum angular speed `ω_max = ω_c · τ_stall / (τ_stall + γ · ω_c)`. -/
def maxSpeed : ℝ :=
  M.kineticCeiling * M.stallTorque / (M.stallTorque + M.internalDrag * M.kineticCeiling)

/-- Closed-form knee angular speed
`ω_knee = ω_c · (1 - √(γ · ω_c / (τ_stall + γ · ω_c)))`. -/
def kneeSpeed : ℝ :=
  M.kineticCeiling *
    (1 - Real.sqrt (M.internalDrag * M.kineticCeiling /
      (M.stallTorque + M.internalDrag * M.kineticCeiling)))

/-- Mean step waiting time at load torque `τ`: `t_step(τ) = 1 / k_c + γ · δ / (τ_stall - τ)`. -/
def stepTime (τ : ℝ) : ℝ :=
  1 / M.kChem + M.internalDrag * M.stepAngle / (M.stallTorque - τ)

/-- Steady-state angular velocity as a function of load torque `τ`: `ω(τ) = δ / t_step(τ)`. -/
def speed (τ : ℝ) : ℝ :=
  M.stepAngle / M.stepTime τ

/-- Closed-form torque–speed curve `τ(ω) = τ_stall - (γ · ω_c · ω) / (ω_c - ω)`. -/
def torque (ω : ℝ) : ℝ :=
  M.stallTorque - M.internalDrag * M.kineticCeiling * ω / (M.kineticCeiling - ω)

/-- Exact derivative `dτ/dω = -γ · ω_c² / (ω_c - ω)²`. -/
def torqueSlope (ω : ℝ) : ℝ :=
  -(M.internalDrag * M.kineticCeiling ^ 2 / (M.kineticCeiling - ω) ^ 2)

/-- Mechanical power output `P(ω) = ω · τ(ω)`. -/
def power (ω : ℝ) : ℝ :=
  ω * M.torque ω

theorem stallTorque_pos : 0 < M.stallTorque :=
  div_pos M.hstepFreeEnergy M.hstepAngle

theorem kineticCeiling_pos : 0 < M.kineticCeiling :=
  mul_pos M.hstepAngle M.hkChem

theorem dragRatio_pos : 0 < M.dragRatio :=
  div_pos (mul_pos M.hinternalDrag M.kineticCeiling_pos) M.stallTorque_pos

theorem denom_sum_pos : 0 < M.stallTorque + M.internalDrag * M.kineticCeiling :=
  add_pos M.stallTorque_pos (mul_pos M.hinternalDrag M.kineticCeiling_pos)

theorem maxSpeed_pos : 0 < M.maxSpeed :=
  div_pos (mul_pos M.kineticCeiling_pos M.stallTorque_pos) M.denom_sum_pos

/-- The zero-torque speed sits strictly below the chemical rate ceiling `ω_c = δ · k_c`. -/
theorem maxSpeed_lt_kineticCeiling : M.maxSpeed < M.kineticCeiling := by
  unfold maxSpeed
  rw [div_lt_iff₀ M.denom_sum_pos]
  have hpos : 0 < M.internalDrag * M.kineticCeiling :=
    mul_pos M.hinternalDrag M.kineticCeiling_pos
  nlinarith [M.kineticCeiling_pos]

/-- Exact formula for `ω_c - ω_max`. -/
theorem kineticCeiling_sub_maxSpeed :
    M.kineticCeiling - M.maxSpeed =
      M.internalDrag * M.kineticCeiling ^ 2 /
        (M.stallTorque + M.internalDrag * M.kineticCeiling) := by
  unfold maxSpeed
  have hden := M.denom_sum_pos.ne'
  rw [eq_div_iff hden]
  have hcancel : M.kineticCeiling * M.stallTorque /
      (M.stallTorque + M.internalDrag * M.kineticCeiling) *
        (M.stallTorque + M.internalDrag * M.kineticCeiling) =
      M.kineticCeiling * M.stallTorque := div_mul_cancel₀ _ hden
  linear_combination -hcancel

/-- For every `ω ≤ ω_max`, `0 < ω_c - ω`. -/
theorem kineticCeiling_sub_pos {ω : ℝ} (hω : ω ≤ M.maxSpeed) : 0 < M.kineticCeiling - ω := by
  linarith [M.maxSpeed_lt_kineticCeiling]

/-! ### Exact inversion between `speed` and `torque` -/

/-- Closed-form speed expression `ω(τ) = ω_c · (τ_stall - τ) / ((τ_stall - τ) + γ · ω_c)`. -/
theorem speed_eq {τ : ℝ} (hτ : τ < M.stallTorque) :
    M.speed τ =
      M.kineticCeiling * (M.stallTorque - τ) /
        ((M.stallTorque - τ) + M.internalDrag * M.kineticCeiling) := by
  unfold speed stepTime kineticCeiling
  have hsub : 0 < M.stallTorque - τ := sub_pos.mpr hτ
  have hkc : M.kChem ≠ 0 := M.hkChem.ne'
  have hden : (M.stallTorque - τ) + M.internalDrag * (M.stepAngle * M.kChem) ≠ 0 := by
    have : 0 < M.internalDrag * (M.stepAngle * M.kChem) :=
      mul_pos M.hinternalDrag (mul_pos M.hstepAngle M.hkChem)
    linarith
  field_simp [hsub.ne', hkc, hden]

/-- Exact right-inverse: `torque (speed τ) = τ` for every `τ < τ_stall`. -/
theorem torque_speed_inverse {τ : ℝ} (hτ : τ < M.stallTorque) :
    M.torque (M.speed τ) = τ := by
  rw [M.speed_eq hτ]
  unfold torque
  have hsub : 0 < M.stallTorque - τ := sub_pos.mpr hτ
  have hγwc : 0 < M.internalDrag * M.kineticCeiling :=
    mul_pos M.hinternalDrag M.kineticCeiling_pos
  set D := (M.stallTorque - τ) + M.internalDrag * M.kineticCeiling with hD_def
  have hD : 0 < D := by linarith
  have heq :
      M.kineticCeiling - M.kineticCeiling * (M.stallTorque - τ) / D =
        M.internalDrag * M.kineticCeiling ^ 2 / D := by
    rw [eq_div_iff hD.ne']
    have hc : M.kineticCeiling * (M.stallTorque - τ) / D * D =
        M.kineticCeiling * (M.stallTorque - τ) := div_mul_cancel₀ _ hD.ne'
    rw [sub_mul, hc, hD_def]
    ring
  rw [heq]
  have hγwc2 : M.internalDrag * M.kineticCeiling ^ 2 ≠ 0 :=
    (mul_pos M.hinternalDrag (sq_pos_of_pos M.kineticCeiling_pos)).ne'
  have hfrac :
      M.internalDrag * M.kineticCeiling * (M.kineticCeiling * (M.stallTorque - τ) / D) /
          (M.internalDrag * M.kineticCeiling ^ 2 / D) =
        M.stallTorque - τ := by
    rw [div_eq_iff (div_ne_zero hγwc2 hD.ne')]
    have hmul : (M.stallTorque - τ) * (M.internalDrag * M.kineticCeiling ^ 2 / D) =
        (M.stallTorque - τ) * (M.internalDrag * M.kineticCeiling ^ 2) / D := by ring
    rw [hmul, mul_div_assoc']
    congr 1
    ring
  rw [hfrac]
  ring

/-- Exact left-inverse: `speed (torque ω) = ω` for every `0 < ω ≤ ω_max`. -/
theorem speed_torque_inverse {ω : ℝ} (hω0 : 0 < ω) (hωmax : ω ≤ M.maxSpeed) :
    M.speed (M.torque ω) = ω := by
  have hgap : 0 < M.kineticCeiling - ω := M.kineticCeiling_sub_pos hωmax
  have hlt : M.torque ω < M.stallTorque := by
    unfold torque
    have hpos : 0 < M.internalDrag * M.kineticCeiling * ω / (M.kineticCeiling - ω) :=
      div_pos (mul_pos (mul_pos M.hinternalDrag M.kineticCeiling_pos) hω0) hgap
    linarith
  rw [M.speed_eq hlt]
  unfold torque
  have hsub :
      M.stallTorque -
          (M.stallTorque - M.internalDrag * M.kineticCeiling * ω / (M.kineticCeiling - ω)) =
        M.internalDrag * M.kineticCeiling * ω / (M.kineticCeiling - ω) := by ring
  rw [hsub]
  have hγwc : 0 < M.internalDrag * M.kineticCeiling :=
    mul_pos M.hinternalDrag M.kineticCeiling_pos
  have hden_eq :
      M.internalDrag * M.kineticCeiling * ω / (M.kineticCeiling - ω) +
          M.internalDrag * M.kineticCeiling =
        M.internalDrag * M.kineticCeiling ^ 2 / (M.kineticCeiling - ω) := by
    rw [eq_div_iff hgap.ne', add_mul, div_mul_cancel₀ _ hgap.ne']
    ring
  rw [hden_eq]
  have hγwc2 : M.internalDrag * M.kineticCeiling ^ 2 ≠ 0 :=
    (mul_pos M.hinternalDrag (sq_pos_of_pos M.kineticCeiling_pos)).ne'
  rw [div_eq_iff (div_ne_zero hγwc2 hgap.ne')]
  have h1 : M.kineticCeiling * (M.internalDrag * M.kineticCeiling * ω / (M.kineticCeiling - ω)) =
      (M.kineticCeiling * (M.internalDrag * M.kineticCeiling * ω)) / (M.kineticCeiling - ω) := by
    ring
  have h2 : ω * (M.internalDrag * M.kineticCeiling ^ 2 / (M.kineticCeiling - ω)) =
      (ω * (M.internalDrag * M.kineticCeiling ^ 2)) / (M.kineticCeiling - ω) := by ring
  rw [h1, h2]
  congr 1
  ring

/-! ### Boundary values, derivative, monotonicity, and concavity -/

/-- At zero speed, torque attains the thermodynamic stall plateau `τ_stall = Δμ / δ`. -/
@[simp]
theorem torque_zero : M.torque 0 = M.stallTorque := by
  simp [torque]

/-- At `ω = ω_max`, output torque vanishes. -/
theorem torque_at_maxSpeed : M.torque M.maxSpeed = 0 := by
  unfold torque
  rw [M.kineticCeiling_sub_maxSpeed]
  unfold maxSpeed
  have hden := M.denom_sum_pos.ne'
  have hwc := M.kineticCeiling_pos.ne'
  have hγ := M.hinternalDrag.ne'
  field_simp [hden, hwc, hγ]
  ring

/-- Nonnegative torque on `[0, ω_max]`. -/
theorem torque_nonneg {ω : ℝ} (hω0 : 0 ≤ ω) (hωmax : ω ≤ M.maxSpeed) : 0 ≤ M.torque ω := by
  have hgap : 0 < M.kineticCeiling - ω := M.kineticCeiling_sub_pos hωmax
  unfold torque
  rw [sub_nonneg, div_le_iff₀ hgap]
  have hmax : M.maxSpeed * (M.stallTorque + M.internalDrag * M.kineticCeiling) =
      M.kineticCeiling * M.stallTorque := by
    unfold maxSpeed
    exact div_mul_cancel₀ _ M.denom_sum_pos.ne'
  have hle : ω * (M.stallTorque + M.internalDrag * M.kineticCeiling) ≤
      M.kineticCeiling * M.stallTorque := by
    calc
      ω * (M.stallTorque + M.internalDrag * M.kineticCeiling)
          ≤ M.maxSpeed * (M.stallTorque + M.internalDrag * M.kineticCeiling) :=
            mul_le_mul_of_nonneg_right hωmax M.denom_sum_pos.le
      _ = M.kineticCeiling * M.stallTorque := hmax
  nlinarith

/-- Exact derivative of the torque–speed curve on `[0, ω_max]`. -/
theorem hasDerivAt_torque {ω : ℝ} (hgap : M.kineticCeiling - ω ≠ 0) :
    HasDerivAt M.torque (M.torqueSlope ω) ω := by
  unfold torque torqueSlope
  have hnum : HasDerivAt (fun x : ℝ => M.internalDrag * M.kineticCeiling * x)
      (M.internalDrag * M.kineticCeiling) ω := by
    simpa using (hasDerivAt_id ω).const_mul (M.internalDrag * M.kineticCeiling)
  have hden : HasDerivAt (fun x : ℝ => M.kineticCeiling - x) (-1) ω := by
    have h := (hasDerivAt_const ω M.kineticCeiling).fun_sub (hasDerivAt_id ω)
    simpa using h
  have hq := hnum.div hden hgap
  have hsub := (hasDerivAt_const ω M.stallTorque).fun_sub hq
  refine hsub.congr_deriv ?_
  field_simp [hgap]
  ring

/-- Torque is strictly decreasing on `[0, ω_max]`. -/
theorem torque_strictAntiOn : StrictAntiOn M.torque (Icc 0 M.maxSpeed) := by
  intro ω₁ h₁ ω₂ h₂ hlt
  have hg1 : 0 < M.kineticCeiling - ω₁ := M.kineticCeiling_sub_pos h₁.2
  have hg2 : 0 < M.kineticCeiling - ω₂ := M.kineticCeiling_sub_pos h₂.2
  unfold torque
  have hdiff :
      M.internalDrag * M.kineticCeiling * ω₁ / (M.kineticCeiling - ω₁) <
        M.internalDrag * M.kineticCeiling * ω₂ / (M.kineticCeiling - ω₂) := by
    rw [div_lt_div_iff₀ hg1 hg2]
    have hpos : 0 < M.internalDrag * M.kineticCeiling ^ 2 :=
      mul_pos M.hinternalDrag (sq_pos_of_pos M.kineticCeiling_pos)
    nlinarith
  linarith

/-- The slope `dτ/dω` is strictly decreasing on `[0, ω_max]` (strictly concave downward). -/
theorem torqueSlope_strictAntiOn : StrictAntiOn M.torqueSlope (Icc 0 M.maxSpeed) := by
  intro ω₁ h₁ ω₂ h₂ hlt
  have hg1 : 0 < M.kineticCeiling - ω₁ := M.kineticCeiling_sub_pos h₁.2
  have hg2 : 0 < M.kineticCeiling - ω₂ := M.kineticCeiling_sub_pos h₂.2
  unfold torqueSlope
  have hsq : (M.kineticCeiling - ω₂) ^ 2 < (M.kineticCeiling - ω₁) ^ 2 := by nlinarith
  have hnum : 0 < M.internalDrag * M.kineticCeiling ^ 2 :=
    mul_pos M.hinternalDrag (sq_pos_of_pos M.kineticCeiling_pos)
  have hdiv :
      M.internalDrag * M.kineticCeiling ^ 2 / (M.kineticCeiling - ω₁) ^ 2 <
        M.internalDrag * M.kineticCeiling ^ 2 / (M.kineticCeiling - ω₂) ^ 2 :=
    div_lt_div_of_pos_left hnum (sq_pos_of_pos hg2) hsq
  linarith

/-! ### Closed-form knee and two-regime separation -/

/-- Exact gap `ω_c - ω_knee = ω_c · √(γ · ω_c / (τ_stall + γ · ω_c))`. -/
theorem kineticCeiling_sub_kneeSpeed :
    M.kineticCeiling - M.kneeSpeed =
      M.kineticCeiling *
        Real.sqrt (M.internalDrag * M.kineticCeiling /
          (M.stallTorque + M.internalDrag * M.kineticCeiling)) := by
  unfold kneeSpeed
  ring

/-- The knee speed is strictly positive and strictly below `ω_max` (in fact `ω_max / 2 < ω_knee`). -/
theorem kneeSpeed_bounds : M.maxSpeed / 2 < M.kneeSpeed ∧ M.kneeSpeed < M.maxSpeed := by
  set r := M.internalDrag * M.kineticCeiling /
    (M.stallTorque + M.internalDrag * M.kineticCeiling) with hr_def
  have hr_pos : 0 < r :=
    div_pos (mul_pos M.hinternalDrag M.kineticCeiling_pos) M.denom_sum_pos
  have hr_lt_one : r < 1 := by
    rw [hr_def, div_lt_one M.denom_sum_pos]
    linarith [M.stallTorque_pos]
  have hs_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr_pos
  have hs_lt_one : Real.sqrt r < 1 := by
    rw [Real.sqrt_lt' one_pos]
    simpa using hr_lt_one
  have hs_sq : (Real.sqrt r) ^ 2 = r := Real.sq_sqrt hr_pos.le
  have hmax_eq : M.maxSpeed = M.kineticCeiling * (1 - r) := by
    unfold maxSpeed
    rw [hr_def]
    have hden := M.denom_sum_pos.ne'
    rw [div_eq_iff hden]
    have h1 : (1 - M.internalDrag * M.kineticCeiling /
        (M.stallTorque + M.internalDrag * M.kineticCeiling)) *
        (M.stallTorque + M.internalDrag * M.kineticCeiling) = M.stallTorque := by
      rw [sub_mul, one_mul, div_mul_cancel₀ _ hden]
      ring
    calc
      M.kineticCeiling * M.stallTorque
          = M.kineticCeiling * ((1 - M.internalDrag * M.kineticCeiling /
              (M.stallTorque + M.internalDrag * M.kineticCeiling)) *
              (M.stallTorque + M.internalDrag * M.kineticCeiling)) := by rw [h1]
      _ = M.kineticCeiling * (1 - M.internalDrag * M.kineticCeiling /
              (M.stallTorque + M.internalDrag * M.kineticCeiling)) *
            (M.stallTorque + M.internalDrag * M.kineticCeiling) := by ring
  have hknee_eq : M.kneeSpeed = M.kineticCeiling * (1 - Real.sqrt r) := rfl
  constructor
  · rw [hmax_eq, hknee_eq]
    have h1 : (1 - r) / 2 < 1 - Real.sqrt r := by
      have hfactor : 1 - r = (1 - Real.sqrt r) * (1 + Real.sqrt r) := by nlinarith [hs_sq]
      nlinarith
    have hwc := M.kineticCeiling_pos
    nlinarith
  · rw [hmax_eq, hknee_eq]
    have h1 : 1 - Real.sqrt r < 1 - r := by
      have : r < Real.sqrt r := by nlinarith [hs_sq, hs_pos, hs_lt_one]
      linarith
    exact mul_lt_mul_of_pos_left h1 M.kineticCeiling_pos

/-- `0 < ω_knee`. -/
theorem kneeSpeed_pos : 0 < M.kneeSpeed :=
  lt_trans (half_pos M.maxSpeed_pos) M.kneeSpeed_bounds.1

/-- **Exact slope at the knee equals the mean secant slope `-τ_stall / ω_max`.** -/
theorem torqueSlope_at_knee :
    M.torqueSlope M.kneeSpeed = -(M.stallTorque / M.maxSpeed) := by
  unfold torqueSlope
  rw [M.kineticCeiling_sub_kneeSpeed]
  have hγwc : 0 < M.internalDrag * M.kineticCeiling :=
    mul_pos M.hinternalDrag M.kineticCeiling_pos
  have hden := M.denom_sum_pos
  have hr_nn : 0 ≤ M.internalDrag * M.kineticCeiling /
      (M.stallTorque + M.internalDrag * M.kineticCeiling) := div_nonneg hγwc.le hden.le
  rw [mul_pow, Real.sq_sqrt hr_nn]
  unfold maxSpeed
  have hwc := M.kineticCeiling_pos.ne'
  have hτ := M.stallTorque_pos.ne'
  have hγ := M.hinternalDrag.ne'
  field_simp [hden.ne', hwc, hτ, hγ]

/-- **Two-regime torque–speed theorem (`PROVED` in `StatorCycle`):**
The closed-form knee `ω_knee` cleanly separates the curve into two regimes relative to the
secant slope `τ_stall / ω_max`:
- For `0 ≤ ω < ω_knee` (plateau regime), `|dτ/dω| < τ_stall / ω_max`;
- At `ω = ω_knee`, `|dτ/dω| = τ_stall / ω_max`;
- For `ω_knee < ω ≤ ω_max` (kinetic-fall regime), `|dτ/dω| > τ_stall / ω_max`. -/
theorem two_regime_knee :
    (∀ ω, 0 ≤ ω → ω < M.kneeSpeed → -M.torqueSlope ω < M.stallTorque / M.maxSpeed) ∧
    (-M.torqueSlope M.kneeSpeed = M.stallTorque / M.maxSpeed) ∧
    (∀ ω, M.kneeSpeed < ω → ω ≤ M.maxSpeed → M.stallTorque / M.maxSpeed < -M.torqueSlope ω) := by
  have hkneemem : M.kneeSpeed ∈ Icc 0 M.maxSpeed :=
    ⟨M.kneeSpeed_pos.le, M.kneeSpeed_bounds.2.le⟩
  refine ⟨?_, ?_, ?_⟩
  · intro ω h0 hlt
    have hslope := M.torqueSlope_strictAntiOn ⟨h0, (hlt.trans M.kneeSpeed_bounds.2).le⟩
      hkneemem hlt
    rw [M.torqueSlope_at_knee] at hslope
    linarith
  · rw [M.torqueSlope_at_knee, neg_neg]
  · intro ω hgt hmax
    have hslope := M.torqueSlope_strictAntiOn hkneemem
      ⟨(M.kneeSpeed_pos.trans hgt).le, hmax⟩ hgt
    rw [M.torqueSlope_at_knee] at hslope
    linarith

/-- **Mechanical power optimality of the knee:**
exact difference identity showing `P(ω_knee) - P(ω) ≥ 0` on `[0, ω_max]` with equality iff
`ω = ω_knee`. -/
theorem power_sub_eq_sq {ω : ℝ} (hωmax : ω ≤ M.maxSpeed) :
    M.power M.kneeSpeed - M.power ω =
      (M.stallTorque + M.internalDrag * M.kineticCeiling) *
        (ω - M.kneeSpeed) ^ 2 / (M.kineticCeiling - ω) := by
  have hgap : M.kineticCeiling - ω ≠ 0 := (M.kineticCeiling_sub_pos hωmax).ne'
  have hkgap : M.kineticCeiling - M.kneeSpeed ≠ 0 :=
    (M.kineticCeiling_sub_pos M.kneeSpeed_bounds.2.le).ne'
  set S := M.stallTorque + M.internalDrag * M.kineticCeiling with hS_def
  have hS : 0 < S := M.denom_sum_pos
  have hγwc : 0 < M.internalDrag * M.kineticCeiling :=
    mul_pos M.hinternalDrag M.kineticCeiling_pos
  have hsq : (M.kineticCeiling - M.kneeSpeed) ^ 2 =
      M.internalDrag * M.kineticCeiling ^ 3 / S := by
    rw [M.kineticCeiling_sub_kneeSpeed, mul_pow,
      Real.sq_sqrt (div_nonneg hγwc.le hS.le)]
    ring
  have hkey : S * (M.kineticCeiling - M.kneeSpeed) ^ 2 =
      M.internalDrag * M.kineticCeiling ^ 3 := by
    rw [hsq, mul_div_cancel₀ _ hS.ne']
  unfold power torque
  have hP2 (x : ℝ) (hx : M.kineticCeiling - x ≠ 0) :
      x * (M.stallTorque - M.internalDrag * M.kineticCeiling * x / (M.kineticCeiling - x)) =
        S * M.kineticCeiling + M.internalDrag * M.kineticCeiling ^ 2 -
          (S * (M.kineticCeiling - x) + M.internalDrag * M.kineticCeiling ^ 3 / (M.kineticCeiling - x)) := by
    rw [hS_def]
    field_simp [hx]
    ring
  rw [hP2 M.kneeSpeed hkgap, hP2 ω hgap]
  have hdiff :
      (S * (M.kineticCeiling - ω) + M.internalDrag * M.kineticCeiling ^ 3 / (M.kineticCeiling - ω)) -
        (S * (M.kineticCeiling - M.kneeSpeed) +
          M.internalDrag * M.kineticCeiling ^ 3 / (M.kineticCeiling - M.kneeSpeed)) =
      S * (ω - M.kneeSpeed) ^ 2 / (M.kineticCeiling - ω) := by
    rw [← hkey]
    field_simp [hgap, hkgap]
    ring
  linarith

/-- Mechanical power `P(ω) = ω · τ(ω)` is globally maximized on `[0, ω_max]` at `ω = ω_knee`. -/
theorem power_le_at_knee {ω : ℝ} (hωmax : ω ≤ M.maxSpeed) :
    M.power ω ≤ M.power M.kneeSpeed := by
  have hdiff := M.power_sub_eq_sq hωmax
  have hnn : 0 ≤ (M.stallTorque + M.internalDrag * M.kineticCeiling) *
      (ω - M.kneeSpeed) ^ 2 / (M.kineticCeiling - ω) :=
    div_nonneg (mul_nonneg M.denom_sum_pos.le (sq_nonneg _))
      (M.kineticCeiling_sub_pos hωmax).le
  linarith

/-- Strict uniqueness of the power optimum at `ω = ω_knee`. -/
theorem power_lt_at_knee_of_ne {ω : ℝ} (hωmax : ω ≤ M.maxSpeed) (hne : ω ≠ M.kneeSpeed) :
    M.power ω < M.power M.kneeSpeed := by
  have hdiff := M.power_sub_eq_sq hωmax
  have hpos : 0 < (M.stallTorque + M.internalDrag * M.kineticCeiling) *
      (ω - M.kneeSpeed) ^ 2 / (M.kineticCeiling - ω) :=
    div_pos (mul_pos M.denom_sum_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)))
      (M.kineticCeiling_sub_pos hωmax)
  linarith

end StatorCycle

/-- Non-vacuous witness matching *E. coli* stator-cycle scales. -/
def ecoliStatorWitness : StatorCycle where
  kChem := 10000
  stepAngle := 2 * Real.pi / 26
  stepFreeEnergy := 24
  internalDrag := 0.005
  hkChem := by norm_num
  hstepAngle := by positivity
  hstepFreeEnergy := by norm_num
  hinternalDrag := by norm_num

end

end Unification.CellBio.Motors.TorqueSpeed

#print axioms Unification.CellBio.Motors.TorqueSpeed.StatorCycle.torque_speed_inverse
#print axioms Unification.CellBio.Motors.TorqueSpeed.StatorCycle.speed_torque_inverse
#print axioms Unification.CellBio.Motors.TorqueSpeed.StatorCycle.torque_zero
#print axioms Unification.CellBio.Motors.TorqueSpeed.StatorCycle.torque_at_maxSpeed
#print axioms Unification.CellBio.Motors.TorqueSpeed.StatorCycle.hasDerivAt_torque
#print axioms Unification.CellBio.Motors.TorqueSpeed.StatorCycle.torque_strictAntiOn
#print axioms Unification.CellBio.Motors.TorqueSpeed.StatorCycle.torqueSlope_strictAntiOn
#print axioms Unification.CellBio.Motors.TorqueSpeed.StatorCycle.kneeSpeed_bounds
#print axioms Unification.CellBio.Motors.TorqueSpeed.StatorCycle.torqueSlope_at_knee
#print axioms Unification.CellBio.Motors.TorqueSpeed.StatorCycle.two_regime_knee
#print axioms Unification.CellBio.Motors.TorqueSpeed.StatorCycle.power_le_at_knee
#print axioms Unification.CellBio.Motors.TorqueSpeed.StatorCycle.power_lt_at_knee_of_ne
