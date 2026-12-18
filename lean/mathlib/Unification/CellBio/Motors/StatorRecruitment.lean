/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic
import Unification.Spine.MarkovChain

/-!
# Catch-Bond Stator Recruitment Under Mechanical Load

**Tier A** — standard biophysics (stator mechanosensing and catch-bond adsorption kinetics),
upstreamable, no programme ontology.

In the bacterial flagellar motor (Lele, Hosu & Berg 2013, *PNAS* 110:11839–11844; Tipping et al.
2013, *mBio* 4:e00551-13; Nord et al. 2017, *PNAS* 114:12952–12957), MotA/MotB (or PomA/PomB)
stator units dynamically bind and unbind from `N_max` independent docking sites around the rotor
ring (with `N_max ≥ 11` in *E. coli*, Reid et al. 2006). Higher mechanical load `L` increases the
dwell time of an anchored stator via a **catch bond** (`k_off(L)` decreasing in `L`), raising the
equilibrium number of bound stator units `N_eq(L)` and therefore the total high-load torque
`τ_eq(L) = τ₁ · N_eq(L)`.

## Main results (`PROVED` in the catch-bond Langmuir–Markov model)

1. **Per-site detailed-balance uniqueness (`siteOccupancy_unique`):**
   Reuses `Unification.Spine.MarkovChain.twoState_stationary_unique` to prove that each stator
   docking site has unique equilibrium occupancy `p_bound(L) = k_on / (k_on + k_off(L)) ∈ (0, 1)`.
2. **General catch-bond monotonicity (`eqStators_strictMono_of_catchBond`,
   `eqTorque_strictMono_of_catchBond`):**
   For any positive strictly decreasing unbinding rate `k_off(L)`, both `N_eq(L)` and high-load
   torque `τ_eq(L)` are strictly increasing in load `L`.
3. **Exponential catch-bond Bell model (`BellCatchBond`):**
   For `k_off(L) = k_off0 · exp(-α L)` with `α > 0`, the equilibrium mean increases strictly
   and tends to `N_max` as `L → ∞` (`eqStators_tendsto_max`). For `L ≥ 0`, its minimum occurs
   at zero load. Substitution gives `N_eq(0) = N_max · k_on / (k_on + k_off0)`.
4. **Slip-bond contrast (`slipBondAdsorption`, `slipBond_eqStators_strictAnti`,
   `slipBond_eqStators_tendsto_zero`):**
   For `k_off(L) = k_off0 · exp(+α L)` with `α > 0`, the equilibrium mean decreases strictly
   with load. It remains positive at every finite load and tends to zero as `L → ∞`.
-/

namespace Unification.CellBio.Motors.StatorRecruitment

open Filter Topology Unification.Spine.MarkovChain

noncomputable section

/-- General load-dependent stator adsorption model on `nMax ≥ 1` independent docking sites. -/
structure StatorAdsorption where
  /-- Maximum number of stator docking sites around the motor ring (`N_max ≥ 1`). -/
  nMax : ℕ
  /-- Load-independent stator arrival / binding rate `k_on > 0`. -/
  kOn : ℝ
  /-- Load-dependent stator unbinding / dissociation rate `k_off(L)`. -/
  kOff : ℝ → ℝ
  /-- Single-stator torque contribution at high load `τ₁ > 0`. -/
  unitTorque : ℝ
  hnMax : 0 < nMax
  hkOn : 0 < kOn
  hkOff_pos : ∀ L, 0 < kOff L
  hunitTorque : 0 < unitTorque

namespace StatorAdsorption

variable (S : StatorAdsorption)

/-- Equilibrium occupancy of a single docking site at load `L`, built directly from
`Unification.Spine.MarkovChain.stationaryA`. -/
def siteOccupancy (L : ℝ) : ℝ :=
  stationaryA S.kOn (S.kOff L)

/-- Equilibrium mean number of bound stator units `N_eq(L) = N_max · p_bound(L)`. -/
def eqStators (L : ℝ) : ℝ :=
  (S.nMax : ℝ) * S.siteOccupancy L

/-- Equilibrium total motor torque at high load `τ_eq(L) = τ₁ · N_eq(L)`. -/
def eqTorque (L : ℝ) : ℝ :=
  S.unitTorque * S.eqStators L

theorem rate_sum_pos (L : ℝ) : 0 < S.kOn + S.kOff L :=
  add_pos S.hkOn (S.hkOff_pos L)

/-- Uniqueness of the single-site equilibrium occupancy via
`Unification.Spine.MarkovChain.twoState_stationary_unique`. -/
theorem siteOccupancy_unique (L : ℝ) :
    S.siteOccupancy L + stationaryB S.kOn (S.kOff L) = 1 ∧
      stationaryB S.kOn (S.kOff L) * S.kOn = S.siteOccupancy L * S.kOff L ∧
      ∀ pBound pFree : ℝ, pBound + pFree = 1 → pFree * S.kOn = pBound * S.kOff L →
        pBound = S.siteOccupancy L ∧ pFree = stationaryB S.kOn (S.kOff L) :=
  twoState_stationary_unique (S.rate_sum_pos L).ne'

/-- Single-site occupancy lies strictly inside `(0, 1)`. -/
theorem siteOccupancy_bounds (L : ℝ) : 0 < S.siteOccupancy L ∧ S.siteOccupancy L < 1 := by
  unfold siteOccupancy stationaryA
  refine ⟨div_pos S.hkOn (S.rate_sum_pos L), ?_⟩
  rw [div_lt_one (S.rate_sum_pos L)]
  linarith [S.hkOff_pos L]

/-- Equilibrium bound stator count lies strictly in `(0, N_max)`. -/
theorem eqStators_bounds (L : ℝ) : 0 < S.eqStators L ∧ S.eqStators L < (S.nMax : ℝ) := by
  unfold eqStators
  have hN : (0 : ℝ) < (S.nMax : ℝ) := Nat.cast_pos.mpr S.hnMax
  obtain ⟨h0, h1⟩ := S.siteOccupancy_bounds L
  exact ⟨mul_pos hN h0, by nlinarith⟩

/-- **General catch-bond monotonicity:** if `k_off(L)` is strictly decreasing in load `L`, then
single-site occupancy is strictly increasing in `L`. -/
theorem siteOccupancy_strictMono_of_catchBond (hcatch : StrictAnti S.kOff) :
    StrictMono S.siteOccupancy := by
  intro L₁ L₂ hlt
  unfold siteOccupancy stationaryA
  have hden1 := S.rate_sum_pos L₁
  have hden2 := S.rate_sum_pos L₂
  have hoff : S.kOff L₂ < S.kOff L₁ := hcatch hlt
  exact div_lt_div_of_pos_left S.hkOn hden2 (by linarith)

/-- **Equilibrium stator count is strictly monotone in load** under any catch-bond unbinding
law (`StrictAnti k_off`). -/
theorem eqStators_strictMono_of_catchBond (hcatch : StrictAnti S.kOff) :
    StrictMono S.eqStators := by
  intro L₁ L₂ hlt
  unfold eqStators
  have hN : (0 : ℝ) < (S.nMax : ℝ) := Nat.cast_pos.mpr S.hnMax
  exact mul_lt_mul_of_pos_left (S.siteOccupancy_strictMono_of_catchBond hcatch hlt) hN

/-- **Equilibrium high-load torque is strictly monotone in load** under any catch-bond
unbinding law. -/
theorem eqTorque_strictMono_of_catchBond (hcatch : StrictAnti S.kOff) :
    StrictMono S.eqTorque := by
  intro L₁ L₂ hlt
  unfold eqTorque
  exact mul_lt_mul_of_pos_left (S.eqStators_strictMono_of_catchBond hcatch hlt) S.hunitTorque

/-- Weak monotonicity counterpart: an antitone `k_off` gives a monotone `eqStators`. -/
theorem eqStators_mono_of_antitone (hanti : Antitone S.kOff) : Monotone S.eqStators := by
  intro L₁ L₂ hle
  unfold eqStators siteOccupancy stationaryA
  have hN : (0 : ℝ) ≤ (S.nMax : ℝ) := Nat.cast_nonneg S.nMax
  have hoff : S.kOff L₂ ≤ S.kOff L₁ := hanti hle
  have hocc : S.kOn / (S.kOn + S.kOff L₁) ≤ S.kOn / (S.kOn + S.kOff L₂) :=
    div_le_div_of_nonneg_left S.hkOn.le (S.rate_sum_pos L₂) (by linarith)
  exact mul_le_mul_of_nonneg_left hocc hN

/-- **Slip-bond anti-monotonicity:** if `k_off(L)` is strictly increasing in load `L`, then
equilibrium bound stator count is strictly *decreasing* in `L`. -/
theorem eqStators_strictAnti_of_slipBond (hslip : StrictMono S.kOff) :
    StrictAnti S.eqStators := by
  intro L₁ L₂ hlt
  unfold eqStators siteOccupancy stationaryA
  have hN : (0 : ℝ) < (S.nMax : ℝ) := Nat.cast_pos.mpr S.hnMax
  have hoff : S.kOff L₁ < S.kOff L₂ := hslip hlt
  have hocc : S.kOn / (S.kOn + S.kOff L₂) < S.kOn / (S.kOn + S.kOff L₁) :=
    div_lt_div_of_pos_left S.hkOn (S.rate_sum_pos L₁) (by linarith)
  exact mul_lt_mul_of_pos_left hocc hN

end StatorAdsorption

/-! ### Exponential Bell Catch-Bond Model (Nord et al. 2017) -/

/-- Bell-type catch-bond stator recruitment parameters:
`k_off(L) = k_off0 · exp(-α · L)` with `α > 0`. -/
structure BellCatchBond where
  nMax : ℕ
  kOn : ℝ
  kOff0 : ℝ
  /-- Catch-bond force sensitivity `α > 0` (effective catch-bond distance over `k_B T`). -/
  alpha : ℝ
  unitTorque : ℝ
  hnMax : 0 < nMax
  hkOn : 0 < kOn
  hkOff0 : 0 < kOff0
  halpha : 0 < alpha
  hunitTorque : 0 < unitTorque

namespace BellCatchBond

variable (B : BellCatchBond)

/-- Associated general `StatorAdsorption` instance with `k_off(L) = k_off0 · exp(-α L)`. -/
def toAdsorption : StatorAdsorption where
  nMax := B.nMax
  kOn := B.kOn
  kOff := fun L => B.kOff0 * Real.exp (-B.alpha * L)
  unitTorque := B.unitTorque
  hnMax := B.hnMax
  hkOn := B.hkOn
  hkOff_pos := fun _ => mul_pos B.hkOff0 (Real.exp_pos _)
  hunitTorque := B.hunitTorque

/-- The Bell catch-bond unbinding rate is strictly decreasing in load `L`. -/
theorem kOff_strictAnti : StrictAnti B.toAdsorption.kOff := by
  intro L₁ L₂ hlt
  change B.kOff0 * Real.exp (-B.alpha * L₂) < B.kOff0 * Real.exp (-B.alpha * L₁)
  have hexp : Real.exp (-B.alpha * L₂) < Real.exp (-B.alpha * L₁) :=
    Real.exp_lt_exp.mpr (by nlinarith [B.halpha])
  exact mul_lt_mul_of_pos_left hexp B.hkOff0

/-- **Bell catch-bond stator recruitment is strictly increasing in load.** -/
theorem eqStators_strictMono : StrictMono B.toAdsorption.eqStators :=
  B.toAdsorption.eqStators_strictMono_of_catchBond B.kOff_strictAnti

/-- **Bell catch-bond high-load torque is strictly increasing in load.** -/
theorem eqTorque_strictMono : StrictMono B.toAdsorption.eqTorque :=
  B.toAdsorption.eqTorque_strictMono_of_catchBond B.kOff_strictAnti

/-- At high load (`L → ∞`), catch-bond recruitment saturates the ring: `N_eq(L) → N_max`. -/
theorem eqStators_tendsto_max :
    Tendsto B.toAdsorption.eqStators atTop (nhds (B.nMax : ℝ)) := by
  have hneg : Tendsto (fun L : ℝ => -B.alpha * L) atTop atBot := by
    have hmul : Tendsto (fun L : ℝ => B.alpha * L) atTop atTop :=
      Tendsto.const_mul_atTop B.halpha tendsto_id
    exact (tendsto_neg_atTop_atBot.comp hmul).congr fun L => by simp [neg_mul]
  have hkOff : Tendsto B.toAdsorption.kOff atTop (nhds 0) := by
    change Tendsto (fun L : ℝ => B.kOff0 * Real.exp (-B.alpha * L)) atTop (nhds 0)
    simpa using (Real.tendsto_exp_atBot.comp hneg).const_mul B.kOff0
  have hden : Tendsto (fun L : ℝ => B.kOn + B.toAdsorption.kOff L) atTop (nhds B.kOn) := by
    simpa using hkOff.const_add B.kOn
  have hocc : Tendsto B.toAdsorption.siteOccupancy atTop (nhds 1) := by
    change Tendsto (fun L : ℝ => B.kOn / (B.kOn + B.toAdsorption.kOff L)) atTop (nhds 1)
    have hdiv : Tendsto (fun L : ℝ => B.kOn / (B.kOn + B.toAdsorption.kOff L)) atTop
        (nhds (B.kOn / B.kOn)) :=
      tendsto_const_nhds.div hden B.hkOn.ne'
    simpa [div_self B.hkOn.ne'] using hdiv
  change Tendsto (fun L : ℝ => (B.nMax : ℝ) * B.toAdsorption.siteOccupancy L) atTop
    (nhds (B.nMax : ℝ))
  simpa using hocc.const_mul (B.nMax : ℝ)

end BellCatchBond

/-! ### Scope Counterexample: Slip-Bond Unbinding -/

/-- Bell-type slip-bond model (`k_off(L) = k_off0 · exp(+α · L)`, `α > 0`): force weakens the
stator anchor instead of strengthening it. -/
def slipBondAdsorption (B : BellCatchBond) : StatorAdsorption where
  nMax := B.nMax
  kOn := B.kOn
  kOff := fun L => B.kOff0 * Real.exp (B.alpha * L)
  unitTorque := B.unitTorque
  hnMax := B.hnMax
  hkOn := B.hkOn
  hkOff_pos := fun _ => mul_pos B.hkOff0 (Real.exp_pos _)
  hunitTorque := B.hunitTorque

/-- Under a slip bond, equilibrium bound stator count strictly *decreases* with load. -/
theorem slipBond_eqStators_strictAnti (B : BellCatchBond) :
    StrictAnti (slipBondAdsorption B).eqStators := by
  apply (slipBondAdsorption B).eqStators_strictAnti_of_slipBond
  intro L₁ L₂ hlt
  change B.kOff0 * Real.exp (B.alpha * L₁) < B.kOff0 * Real.exp (B.alpha * L₂)
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by nlinarith [B.halpha])) B.hkOff0

/-- For the exponential slip bond, the equilibrium mean `N_eq(L)` tends to zero as `L → ∞`. -/
theorem slipBond_eqStators_tendsto_zero (B : BellCatchBond) :
    Tendsto (slipBondAdsorption B).eqStators atTop (nhds 0) := by
  have hmul : Tendsto (fun L : ℝ => B.alpha * L) atTop atTop :=
    Tendsto.const_mul_atTop B.halpha tendsto_id
  have hkOff : Tendsto (slipBondAdsorption B).kOff atTop atTop := by
    change Tendsto (fun L : ℝ => B.kOff0 * Real.exp (B.alpha * L)) atTop atTop
    exact Tendsto.const_mul_atTop B.hkOff0 (Real.tendsto_exp_atTop.comp hmul)
  have hden : Tendsto (fun L : ℝ => B.kOn + (slipBondAdsorption B).kOff L) atTop atTop :=
    tendsto_atTop_add_const_left atTop B.kOn hkOff
  have hocc : Tendsto (slipBondAdsorption B).siteOccupancy atTop (nhds 0) := by
    unfold StatorAdsorption.siteOccupancy stationaryA
    exact tendsto_const_nhds.div_atTop hden
  change Tendsto (fun L : ℝ => (B.nMax : ℝ) * (slipBondAdsorption B).siteOccupancy L) atTop (nhds 0)
  simpa using hocc.const_mul (B.nMax : ℝ)

/-- Non-vacuous witness with `N_max = 11` docking sites (*E. coli*, Reid et al. 2006). -/
def ecoliCatchBondWitness : BellCatchBond where
  nMax := 11
  kOn := 0.02
  kOff0 := 0.2
  alpha := 0.5
  unitTorque := 120
  hnMax := by norm_num
  hkOn := by norm_num
  hkOff0 := by norm_num
  halpha := by norm_num
  hunitTorque := by norm_num

end

end Unification.CellBio.Motors.StatorRecruitment

#print axioms Unification.CellBio.Motors.StatorRecruitment.StatorAdsorption.siteOccupancy_unique
#print axioms Unification.CellBio.Motors.StatorRecruitment.StatorAdsorption.siteOccupancy_bounds
#print axioms Unification.CellBio.Motors.StatorRecruitment.StatorAdsorption.eqStators_strictMono_of_catchBond
#print axioms Unification.CellBio.Motors.StatorRecruitment.StatorAdsorption.eqTorque_strictMono_of_catchBond
#print axioms Unification.CellBio.Motors.StatorRecruitment.BellCatchBond.eqStators_strictMono
#print axioms Unification.CellBio.Motors.StatorRecruitment.BellCatchBond.eqTorque_strictMono
#print axioms Unification.CellBio.Motors.StatorRecruitment.BellCatchBond.eqStators_tendsto_max
#print axioms Unification.CellBio.Motors.StatorRecruitment.slipBond_eqStators_strictAnti
#print axioms Unification.CellBio.Motors.StatorRecruitment.slipBond_eqStators_tendsto_zero
