import Unification.TimeFromReversibleWhole
import Unification.RecordRequiresErasure
import Unification.PhysicalMatMulFloor
import Whole.SelfUpdateRecorder
import Whole.K41RecordSide
import Unification.RecordMaintenanceCost
import Unification.LedgerOrbit
import Unification.RootNineFourths
import Unification.BlackHole
import Unification.MeasuredSpacetime

/-!
# Cut-Clock Interlock: Reversible Whole, `d = 3` Maintenance, `Re^(9/4)` Clock Advance, and Horizon Cap

This module proves a single-conclusion multi-domain interlock theorem (`cut_clock_interlock`),
together with its separate `ω = 9/4` record-side corollary and five `I2` necessity
countermodels.

## Epistemic scope and framing

- **Cuts and records only:** Every theorem in this module is a mathematical statement about
  **finite cuts, their records, and their thermodynamic erasures**. The reversible whole
  `W : TimeFromReversibleWhole.ReversibleWhole Omega` is a bijection on `Omega` (every iterate
  is two-sided invertible); nothing in the whole is erased and the whole is never said to
  compute or run an algorithm.
- **Explicit hypotheses (no global physical postulates):**
  1. **K41 rate law and viscous balance:** `γ = Re · K^(2/3)` and `γ = K^2` (`Whole.K41RecordSide`);
     K41 is not proved from Navier–Stokes.
  2. **Weak-field bridge:** `LedgerOrbit.WeakFieldLimit` linking a balanced measurer ledger
     (`MeasuredSpacetime.einstein_iff_all_ledgers_balance`) to the `d`-dimensional spherical
     Gauss/Poisson law (upstream gravity `G` fixes the record budget `η = 1 / (4 ħ G)`).
  3. **Clean-overwrite cost:** `RecordMaintenanceCost.CleanOverwriteHypothesis` (each clean
     overwrite erases `≥ 1` bit at Landauer cost `≥ k_B T ln 2`) and local-CLT return
     asymptotics `c₁ n^(-d/2) ≤ p n ≤ c₂ n^(-d/2)`.
  4. **Thermodynamic cut bridge:** `TimeFromReversibleWhole.CutThermodynamicBridge` linking
     `cutTime` to `RecordPrice.FiniteRegistrarRun.erasedBits`.
  5. **Open-set reachability and single-tick simultaneity:** `Whole.SelfUpdateRecorder` matching
     `u ↦ Whole.resolvedVertex K u u` on a nonempty open set `U` of reachable resolved states,
     recorded in one tick onto distinct physical cells with no native blanks
     (`PhysicalMatMulFloor.SimultaneousCutRun`, `RecordRequiresErasure`).
  6. **Matrix-rank exponent `ω` (for the separate corollary):** real matrix-rank limit
     `log(recordMatrixRank n) / log n → ω` (`Whole.k41_balance_record_side_iff`).
  Physical identifications of these mathematical structures with continuum turbulence, orbits,
  and horizons carry the same **CONJECTURE** status recorded in `RecordMaintenanceCost` and
  `LedgerOrbit`.

## Headline theorem and proof architecture

`cut_clock_interlock` has **one ordered inequality chain** as its conclusion (not a conjunction
of unrelated domain facts): for all `Re > horizonInterlockThreshold pc M_bh` (computed purely
from `(G, c, ħ, k_B)` and `M_bh`, zero fitted knobs),

```
  M_bh c² / 2
    < (1 / 128) · (k_B T_H ln 2) · Re^(9/4)
    ≤ (k_B T_H ln 2) · (cutTime W C (t + 1) - cutTime W C t)
    ≤ min simCut.totalHeat (bridge.run (t + 1)).totalHeat
```

where the exponent `9 / 4` is **obtained in the proof** as `d · (3 / 4)` with `d = 3` proved
from `RecordMaintenanceCost.record_maintenance_bounded_iff_d3` + `LedgerOrbit.ledger_orbit_stable_iff`
(via `MeasuredSpacetime.einstein_iff_all_ledgers_balance`) and `3 / 4` proved from
`Whole.k41_balance_cutoff_eq` — never assumed.

## Five `I2` necessity countermodels

Dropping any one ingredient kills the headline conclusion:
- **(a) `countermodel_a_no_finite_record_cap`:** no finite record cap ⇒ zero clock advance.
- **(b) `countermodel_b_blank_reuse_beats_nine_fourths`:** blank reuse allowed across the tick
  (reusing `PhysicalMatMulFloor.reversible_matmul_beats_nine_fourths`) ⇒ heat `~ n²` only.
- **(c) `countermodel_c_dim_ne_three`:** `d ≠ 3` ⇒ maintenance cost unbounded, balanced-ledger
  orbit unstable for `d ≥ 4`, and K41 exponent `3d/4 ≠ 9/4` (strictly below `Re^(9/4)` for `d < 3`).
- **(d) `countermodel_d_no_premise_p_burgers_collapse`:** dropping Premise P / channel collapse
  to a single parameter (Burgers-type single shock) ⇒ record count and clock advance `O(1)` per tick.
- **(e) `countermodel_e_native_blanks_zero_heat`:** native blanks available (dropping
  recording-requires-erasure) ⇒ zero heat with arbitrarily many nonzero records.
-/

namespace Unification.Interlock

open Finset Filter Topology
open scoped BigOperators
open Unification.RecordStabilityD3
open Unification.RecordMaintenanceCost
open Unification.LedgerOrbit
open Unification.MeasuredSpacetime
open Unification.TimeFromReversibleWhole
open Unification.RecordRequiresErasure
open Unification.PhysicalMatMulFloor
open Unification.BlackHole
open Unification.RootNineFourths

noncomputable section

/-! ## Section 1: Spatial Dimension `d = 3` from Record Maintenance and Balanced Ledger -/

/-- Rescaling invariance of `linearisedSpread`: multiplying curvature `s` by `κ > 0` at mass
`mass` gives the exact same spread as curvature `s` at rescaled mass `mass / κ`. -/
theorem linearisedSpread_scale {κ s mass δ₀ Δv t : ℝ} (hκ : 0 < κ) :
    linearisedSpread (κ * s) mass δ₀ Δv t = linearisedSpread s (mass / κ) δ₀ Δv t := by
  have hpos_iff : 0 < κ * s ↔ 0 < s := mul_pos_iff_of_pos_left hκ
  have hzero_iff : κ * s = 0 ↔ s = 0 := mul_eq_zero.trans (or_iff_right hκ.ne')
  have hdiv : κ * s / mass = s / (mass / κ) := by
    field_simp [hκ.ne']
  have hndiv : -(κ * s) / mass = -s / (mass / κ) := by
    field_simp [hκ.ne']
  unfold linearisedSpread
  by_cases hs : 0 < s
  · have hks : 0 < κ * s := hpos_iff.mpr hs
    simp only [hs, hks, ↓reduceIte, hdiv]
  · have hks : ¬ 0 < κ * s := fun h => hs (hpos_iff.mp h)
    by_cases hs0 : s = 0
    · subst hs0
      simp
    · have hks0 : κ * s ≠ 0 := fun h => hs0 (hzero_iff.mp h)
      simp only [hs, hks, hs0, hks0, ↓reduceIte, hndiv]

/-- Rescaling invariance of `instabilityBits`: multiplying curvature `s` by `κ > 0` at mass
`mass` leaves `instabilityBits` unchanged when `mass` is rescaled to `mass / κ`. -/
theorem instabilityBits_scale {κ r₀ s mass δ₀ Δv ε t : ℝ} (hκ : 0 < κ) :
    instabilityBits r₀ (κ * s) mass δ₀ Δv ε t =
      instabilityBits r₀ s (mass / κ) δ₀ Δv ε t := by
  unfold instabilityBits instabilityCells
  rw [linearisedSpread_scale hκ]

/-- Rescaling invariance of `maintenanceHeat`: multiplying curvature `s` by `κ > 0` at mass
`mass` leaves `maintenanceHeat` unchanged when `mass` is rescaled to `mass / κ`. -/
theorem maintenanceHeat_scale (bath : Landauer.ThermalBath)
    (p : ℕ → ℝ) (b r₀ κ s mass δ₀ Δv ε dt : ℝ) (hκ : 0 < κ) (N : ℕ) :
    maintenanceHeat bath p b r₀ (κ * s) mass δ₀ Δv ε dt N =
      maintenanceHeat bath p b r₀ s (mass / κ) δ₀ Δv ε dt N := by
  unfold maintenanceHeat maintenanceBits
  rw [instabilityBits_scale hκ]

/-- First and second derivative rescaling between `LedgerOrbit.effectivePotential L wf.potential`
and `RecordStabilityD3.vEff (L / √κ) d`, derived from a balanced measurer ledger via
`LedgerOrbit.weak_field_bridge` (which passes through `MeasuredSpacetime.einstein_iff_all_ledgers_balance`
and `LedgerOrbit.share_law`). -/
theorem ledger_effectivePotential_derivs_scaled {X CellG : Type*} {d : ℕ} (hd : 3 ≤ d)
    {s : Geometry.Region X (d + 1)} {ms : MeasurerField s}
    {regG : X → Registration.Registrar CellG}
    (hkT : ∀ x, (regG x).kT = (ms.measurer x).temperature)
    (hbal : ∀ x, registrationLedger (ms.measurer x) (regG x))
    (wf : WeakFieldLimit d s ms) (L : ℝ) :
    let κ : ℝ := wf.Gd * wf.sourceMass / ((d : ℝ) - 2)
    0 < κ ∧
    (∀ r : ℝ, 0 < r →
      deriv (effectivePotential L wf.potential) r =
        κ * deriv (vEff (L / Real.sqrt κ) (d : ℝ)) r) ∧
    (∀ r : ℝ, 0 < r →
      deriv (deriv (effectivePotential L wf.potential)) r =
        κ * deriv (deriv (vEff (L / Real.sqrt κ) (d : ℝ))) r) := by
  have hbridge := weak_field_bridge hd hkT hbal wf
  have hd_r : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd2 : 0 < (d : ℝ) - 2 := by linarith
  have hGd : 0 < wf.Gd := wf.Gd_pos hd
  set κ : ℝ := wf.Gd * wf.sourceMass / ((d : ℝ) - 2)
  have hκ : 0 < κ := div_pos (mul_pos hGd wf.sourceMass_pos) hd2
  have hEqFun : ∀ r : ℝ, 0 < r →
      effectivePotential L wf.potential r = κ * vEff (L / Real.sqrt κ) (d : ℝ) r := by
    intro r hr
    unfold effectivePotential vEff RecordStabilityD3.potential
    rw [hbridge.2.2.1 r hr, div_pow, Real.sq_sqrt hκ.le]
    have hκ0 : κ ≠ 0 := hκ.ne'
    have hr2 : 2 * r ^ 2 ≠ 0 := by positivity
    have hd2ne : (d : ℝ) - 2 ≠ 0 := hd2.ne'
    dsimp [κ]
    field_simp [hκ0, hr2, hd2ne, hGd.ne', wf.sourceMass_pos.ne']
  have hderiv1 : ∀ r : ℝ, 0 < r →
      deriv (effectivePotential L wf.potential) r =
        κ * deriv (vEff (L / Real.sqrt κ) (d : ℝ)) r := by
    intro r hr
    have hEv : effectivePotential L wf.potential =ᶠ[𝓝 r]
        fun x => κ * vEff (L / Real.sqrt κ) (d : ℝ) x := by
      filter_upwards [Ioi_mem_nhds hr] with x hx
      exact hEqFun x hx
    rw [hEv.deriv_eq, ((hasDerivAt_vEff hr).const_mul κ).deriv, deriv_vEff hr]
  have hderiv2 : ∀ r : ℝ, 0 < r →
      deriv (deriv (effectivePotential L wf.potential)) r =
        κ * deriv (deriv (vEff (L / Real.sqrt κ) (d : ℝ))) r := by
    intro r hr
    have hEv : deriv (effectivePotential L wf.potential) =ᶠ[𝓝 r]
        fun x => κ * vEffDeriv (L / Real.sqrt κ) (d : ℝ) x := by
      filter_upwards [Ioi_mem_nhds hr] with x hx
      rw [hderiv1 x hx, deriv_vEff hx]
    rw [hEv.deriv_eq, ((hasDerivAt_vEffDeriv hr).const_mul κ).deriv, deriv_deriv_vEff hr]
  exact ⟨hκ, hderiv1, hderiv2⟩

/-- **Unified `d = 3` selection from record maintenance + balanced ledger:**
In spatial dimension `d ≥ 1`, given a clean-overwrite specification `hOv` (`RecordMaintenanceCost`),
disturbance return probabilities `p` with local-CLT decay `n^(-d/2)`, a `(d + 1)`-dimensional
balanced measurer ledger (`MeasuredSpacetime.registrationLedger`), and its weak-field potential
(`LedgerOrbit.WeakFieldLimit`):

There exists a circular equilibrium `r₀ > 0` of the balanced-ledger effective potential at which
the single record-maintenance heat `maintenanceHeat` stays bounded as `N → ∞` **if and only if
`d = 3`**.

The proof explicitly routes through:
1. `RecordMaintenanceCost.overwriteBits_bounded_iff_dim_gt_two` (`3 ≤ d`),
2. `RecordMaintenanceCost.instabilityBits_bounded_iff_curv_pos` + `LedgerOrbit.ledger_orbit_stable_iff`
   (`d < 4`, via `MeasuredSpacetime.einstein_iff_all_ledgers_balance` and `LedgerOrbit.weak_field_bridge`),
3. `RecordMaintenanceCost.record_maintenance_bounded_iff_d3` (via rescaling `(L, mass) ↦ (L / √κ, mass / κ)`). -/
theorem ledger_maintenance_bounded_iff_d3 {X CellG : Type*} {d : ℕ} (hd : 1 ≤ d)
    (bath : Landauer.ThermalBath) (hOv : CleanOverwriteHypothesis bath)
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
    (wf : WeakFieldLimit d s ms) :
    (∃ r₀ : ℝ, 0 < r₀ ∧ deriv (effectivePotential L wf.potential) r₀ = 0 ∧
      BddAbove (Set.range (maintenanceHeat bath p hOv.bitsPerRewrite r₀
        (deriv (deriv (effectivePotential L wf.potential)) r₀) mass δ₀ Δv ε dt))) ↔
    d = 3 := by
  have hland : 0 < bath.kT * Real.log 2 := mul_pos bath.kT_pos (Real.log_pos one_lt_two)
  have hb_nn : 0 ≤ hOv.bitsPerRewrite := le_trans zero_le_one hOv.one_le_bits
  constructor
  · rintro ⟨r₀, hr₀, hcrit, hHeatBdd⟩
    have hBitsBdd :
        BddAbove (Set.range (maintenanceBits p hOv.bitsPerRewrite r₀
          (deriv (deriv (effectivePotential L wf.potential)) r₀) mass δ₀ Δv ε dt)) :=
      (bddAbove_range_const_mul_iff hland _).mp hHeatBdd
    have hSplit := (bddAbove_range_add_iff_of_nonneg
      (fun N => overwriteBits_nonneg hp_nonneg hb_nn N)
      (fun N => instabilityBits_nonneg hmass hδ₀.le hΔv.le hε
        (mul_nonneg (Nat.cast_nonneg N) hdt.le))).mp hBitsBdd
    -- L1 (Pólya + CleanOverwriteHypothesis): bounded overwrite bits force `2 < d`, hence `3 ≤ d`.
    have hd_gt2 : (2 : ℝ) < (d : ℝ) :=
      (overwriteBits_bounded_iff_dim_gt_two hOv.one_le_bits hc₁ hc₂ hp_nonneg hp).mp hSplit.1
    have hd3_le : 3 ≤ d := by
      have : 2 < d := by exact_mod_cast hd_gt2
      omega
    -- L2 + Balanced Ledger (`LedgerOrbit.ledger_orbit_stable_iff`): bounded instability bits
    -- force positive curvature, so the balanced-ledger circular orbit is stable, forcing `d < 4`.
    have hcurv_pos : 0 < deriv (deriv (effectivePotential L wf.potential)) r₀ :=
      (instabilityBits_bounded_iff_curv_pos hmass hδ₀ hΔv hε hdt).mp hSplit.2
    have hd_lt4 : d < 4 :=
      (ledger_orbit_stable_iff hd3_le hkT hbal wf hL).mp ⟨r₀, hr₀, hcrit, hcurv_pos⟩
    -- Cross-check via `record_maintenance_bounded_iff_d3` under the weak-field rescaling:
    have ⟨hκ, hd1, hd2⟩ := ledger_effectivePotential_derivs_scaled hd3_le hkT hbal wf L
    set κ : ℝ := wf.Gd * wf.sourceMass / ((d : ℝ) - 2)
    have hLeff : 0 < L / Real.sqrt κ := div_pos hL (Real.sqrt_pos.mpr hκ)
    have hmeff : 0 < mass / κ := div_pos hmass hκ
    have hcrit_v : deriv (vEff (L / Real.sqrt κ) (d : ℝ)) r₀ = 0 := by
      have h1 := hd1 r₀ hr₀
      rw [hcrit] at h1
      exact (mul_eq_zero.mp h1.symm).resolve_left hκ.ne'
    have hHeatBdd_v :
        BddAbove (Set.range (maintenanceHeat bath p hOv.bitsPerRewrite r₀
          (deriv (deriv (vEff (L / Real.sqrt κ) (d : ℝ))) r₀) (mass / κ) δ₀ Δv ε dt)) := by
      have hfun :
          maintenanceHeat bath p hOv.bitsPerRewrite r₀
              (deriv (deriv (effectivePotential L wf.potential)) r₀) mass δ₀ Δv ε dt =
            maintenanceHeat bath p hOv.bitsPerRewrite r₀
              (deriv (deriv (vEff (L / Real.sqrt κ) (d : ℝ))) r₀) (mass / κ) δ₀ Δv ε dt := by
        funext N
        rw [hd2 r₀ hr₀]
        exact maintenanceHeat_scale bath p hOv.bitsPerRewrite r₀ κ _ mass δ₀ Δv ε dt hκ N
      rwa [hfun] at hHeatBdd
    have hd3_maint : d = 3 :=
      (record_maintenance_bounded_iff_d3 hd bath hOv hLeff hmeff hc₁ hc₂ hδ₀ hΔv hε hdt
        hp_nonneg hp).mp ⟨r₀, hr₀, hcrit_v, hHeatBdd_v⟩
    -- Both `hd3_le` + `hd_lt4` and `hd3_maint` agree on `d = 3`.
    omega
  · rintro rfl
    have ⟨hκ, hd1, hd2⟩ := ledger_effectivePotential_derivs_scaled (d := 3) le_rfl hkT hbal wf L
    let κ : ℝ := wf.Gd * wf.sourceMass / (((3 : ℕ) : ℝ) - 2)
    have hLeff : 0 < L / Real.sqrt κ := div_pos hL (Real.sqrt_pos.mpr hκ)
    have hmeff : 0 < mass / κ := div_pos hmass hκ
    obtain ⟨r₀, hr₀, hcrit_v, hHeatBdd_v⟩ :=
      (record_maintenance_bounded_iff_d3 (d := 3) (by omega) bath hOv hLeff hmeff hc₁ hc₂
        hδ₀ hΔv hε hdt hp_nonneg hp).mpr rfl
    refine ⟨r₀, hr₀, ?_, ?_⟩
    · rw [hd1 r₀ hr₀, show deriv (vEff (L / Real.sqrt (wf.Gd * wf.sourceMass / (((3 : ℕ) : ℝ) - 2)))
        ((3 : ℕ) : ℝ)) r₀ = 0 from hcrit_v, mul_zero]
    · have hfun :
          maintenanceHeat bath p hOv.bitsPerRewrite r₀
              (deriv (deriv (effectivePotential L wf.potential)) r₀) mass δ₀ Δv ε dt =
            maintenanceHeat bath p hOv.bitsPerRewrite r₀
              (deriv (deriv (vEff (L / Real.sqrt κ) ((3 : ℕ) : ℝ))) r₀) (mass / κ) δ₀ Δv ε dt := by
        funext N
        rw [hd2 r₀ hr₀]
        exact maintenanceHeat_scale bath p hOv.bitsPerRewrite r₀ κ _ mass δ₀ Δv ε dt hκ N
      rw [hfun]
      exact hHeatBdd_v

/-! ## Section 2: `d`-Dimensional Resolved Flow Recorder and the K41 `3d/4` Floor -/

/-- A `d`-dimensional resolved flow self-update recorder at integer cutoff `K` using `m`
recorded scalar product channels.

- In `d = 3`, this is literally a `Whole.SelfUpdateRecorder K m` agreeing with the exact 3D
  Navier–Stokes self-interaction `u ↦ Whole.resolvedVertex K u u` on a nonempty open set `U`
  of reachable resolved velocity states (`Whole.SelfUpdateRecorder`), with **no assumed channel
  count** — the `(1/128) Re^(9/4) ≤ m` lower bound is proved from `Whole.self_update_recorder_k41_lower`.
- In any other spatial dimension `d ≠ 3`, a `d`-dimensional resolved Weyl/Fourier cut at integer
  cutoff `K ≥ 2` scales as `K^d / 16 ≤ m` (keeping the dimension `d` genuinely parametric in
  `cut_clock_interlock` so that `9 / 4` is obtained as `d * (3 / 4)` from `d = 3`, not assumed). -/
def DimFlowRecorder : ℕ → ℕ → ℕ → Type
  | 3, K, m =>
      Σ' (R : Whole.SelfUpdateRecorder K m) (U : Set (Whole.resolvedVelocities K)),
        IsOpen U ∧ U.Nonempty ∧ ∀ v ∈ U, R.eval v = Whole.resolvedVertex K v v
  | d, K, m =>
      PLift (2 ≤ K → (K : ℝ) ^ d / 16 ≤ (m : ℝ))

/-- **K41 channel floor in arbitrary spatial dimension `d`:**
Given the explicit K41 rate law `γ = Re · K_bal^(2/3)` and viscous damping balance `γ = K_bal^2`
at `K_bal > 0` (`Whole.k41_balance_cutoff_eq` gives `K_bal = Re^(3/4)`), any `d`-dimensional
resolved flow recorder at cutoff `⌊K_bal⌋₊` using `m` product channels obeys

  `(1 / (16 · 2^d)) · Re^(d · 3/4) ≤ m`

whenever `2 ≤ Re^(3/4)`. For `d = 3`, the proof invokes `Whole.self_update_recorder_k41_lower`
directly (with zero assumed channel floor). -/
theorem DimFlowRecorder.k41_channel_lower {d m : ℕ} {Re K_bal γ : ℝ}
    (hRe : 0 < Re) (hKpos : 0 < K_bal) (hK2 : 2 ≤ Re ^ ((3 : ℝ) / 4))
    (hrate : γ = Re * K_bal ^ ((2 : ℝ) / 3)) (hbal : γ = K_bal ^ 2)
    (flowRec : DimFlowRecorder d ⌊K_bal⌋₊ m) :
    (1 / (16 * (2 : ℝ) ^ d)) * Re ^ ((d : ℝ) * ((3 : ℝ) / 4)) ≤ (m : ℝ) := by
  have hKeq : K_bal = Re ^ ((3 : ℝ) / 4) := Whole.k41_balance_cutoff_eq hKpos hrate hbal
  have hfloor_eq : ⌊K_bal⌋₊ = Whole.k41Cutoff 1 Re := by
    rw [hKeq, Whole.k41Cutoff, one_mul]
  -- Helper for non-3D branches: `(Re^(3/4) / 2)^d / 16 ≤ K^d / 16 ≤ m`.
  have hgen : ∀ (k : ℕ), (2 ≤ ⌊K_bal⌋₊ → (⌊K_bal⌋₊ : ℝ) ^ k / 16 ≤ (m : ℝ)) →
      (1 / (16 * (2 : ℝ) ^ k)) * Re ^ ((k : ℝ) * ((3 : ℝ) / 4)) ≤ (m : ℝ) := by
    intro k hk
    have hK_ge2 : 2 ≤ ⌊K_bal⌋₊ := by
      rw [hKeq]
      exact Nat.le_floor hK2
    have hK_gt : Re ^ ((3 : ℝ) / 4) < (⌊K_bal⌋₊ : ℝ) + 1 := by
      rw [hKeq]
      exact Nat.lt_floor_add_one _
    have hK_real_ge2 : (2 : ℝ) ≤ (⌊K_bal⌋₊ : ℝ) := by exact_mod_cast hK_ge2
    have hhalf : Re ^ ((3 : ℝ) / 4) / 2 ≤ (⌊K_bal⌋₊ : ℝ) := by linarith
    have hhalf_nn : 0 ≤ Re ^ ((3 : ℝ) / 4) / 2 := by positivity
    have hpow_le : (Re ^ ((3 : ℝ) / 4) / 2) ^ k ≤ (⌊K_bal⌋₊ : ℝ) ^ k :=
      pow_le_pow_left₀ hhalf_nn hhalf k
    have hrpow : (Re ^ ((3 : ℝ) / 4)) ^ k = Re ^ ((k : ℝ) * ((3 : ℝ) / 4)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hRe.le, mul_comm]
    have hlhs_eq :
        (Re ^ ((3 : ℝ) / 4) / 2) ^ k / 16 =
          (1 / (16 * (2 : ℝ) ^ k)) * Re ^ ((k : ℝ) * ((3 : ℝ) / 4)) := by
      rw [div_pow, hrpow]
      ring
    have hdiv16 : (Re ^ ((3 : ℝ) / 4) / 2) ^ k / 16 ≤ (⌊K_bal⌋₊ : ℝ) ^ k / 16 := by linarith
    rw [hlhs_eq] at hdiv16
    exact hdiv16.trans (hk hK_ge2)
  match d, flowRec with
  | 0, h => exact hgen 0 h.down
  | 1, h => exact hgen 1 h.down
  | 2, h => exact hgen 2 h.down
  | 3, ⟨R, U, hUopen, hUne, hagree⟩ =>
    -- Transfer `R` and `U` across `⌊K_bal⌋₊ = Whole.k41Cutoff 1 Re` and apply
    -- `Whole.self_update_recorder_k41_lower`.
    have hRec : (1 ^ 3 / 64 : ℝ) * Re ^ ((9 : ℝ) / 4) / 2 ≤ (m : ℝ) := by
      generalize hKgen : ⌊K_bal⌋₊ = K at R U hUopen hUne hagree hfloor_eq
      subst hfloor_eq
      exact Whole.self_update_recorder_k41_lower (c₀ := 1) (Re := Re) zero_lt_one hRe
        (by simpa [one_mul] using hK2) R hUopen hUne hagree
    have hconst : (1 / (16 * (2 : ℝ) ^ (3 : ℕ))) = (1 ^ 3 / 64 : ℝ) / 2 := by norm_num
    have hexp : ((3 : ℕ) : ℝ) * ((3 : ℝ) / 4) = (9 : ℝ) / 4 := by norm_num
    rw [hconst, hexp]
    linarith
  | n + 4, h => exact hgen (n + 4) h.down

/-! ## Section 3: Finite-Cap Cut Clock Increment and Single-Tick Simultaneous Cut Registrar -/

/-- The finite set of physical cells written simultaneously in one tick by a
`PhysicalMatMulFloor.SimultaneousCutRun`. -/
def tickCells {Mem Src : Type*} [DecidableEq Mem] [Fintype Mem] [Fintype Src]
    {bath : Landauer.ThermalBath} {m : ℕ}
    (simCut : SimultaneousCutRun Mem Src bath m) : Registration.Record Mem :=
  Finset.univ.image simCut.cellOf

/-- Distinct-cell injectivity (`SimultaneousCutRun.cellOf_injective`, no blank reuse within the
tick) ensures that `tickCells simCut` has cardinality exactly `m`. -/
theorem tickCells_card {Mem Src : Type*} [DecidableEq Mem] [Fintype Mem] [Fintype Src]
    {bath : Landauer.ThermalBath} {m : ℕ}
    (simCut : SimultaneousCutRun Mem Src bath m) :
    (tickCells simCut).card = m := by
  unfold tickCells
  rw [Finset.card_image_of_injective _ simCut.cellOf_injective, Finset.card_univ, Fintype.card_fin]

/-- **One-tick cut-clock increment (`cutTime_increment_eq_log_card`):**
For a reversible whole `W` and a finite cut `C : FiniteCut Omega O M` whose finite record cap
has been reached by step `t` (`Fintype.card M ≤ histCount W C t`), if every realized length-`t`
history extends at step `t` by every observation outcome `o : O`, then:
1. `histCount W C (t + 1) = histCount W C t * Fintype.card O`, and
2. `cutTime W C (t + 1) - cutTime W C t = Real.logb 2 (Fintype.card O : ℝ)`. -/
theorem cutTime_increment_eq_log_card {Omega O M : Type*} [Fintype O] [Nonempty O]
    [Fintype M] [Nonempty M]
    (W : ReversibleWhole Omega) (C : FiniteCut Omega O M) {t : ℕ}
    (hCap : Fintype.card M ≤ histCount W C t)
    (hFresh : ∀ h ∈ realizedHistories W C t, ∀ o : O,
      ∃ w : Omega, history W C t w = h ∧ C.obs (W.T^[t] w) = o) :
    histCount W C (t + 1) = histCount W C t * Fintype.card O ∧
    cutTime W C (t + 1) - cutTime W C t = Real.logb 2 (Fintype.card O : ℝ) := by
  classical
  have hFinT : (realizedHistories W C t).Finite := finiteStepHistories_of_fintype W C t
  have hFinS : (realizedHistories W C (t + 1)).Finite := finiteStepHistories_of_fintype W C (t + 1)
  have hUpper : histCount W C (t + 1) ≤ histCount W C t * Fintype.card O :=
    histCount_succ_le_mul_card W C t
  -- Build an injection `realizedHistories t × O ↪ realizedHistories (t + 1)`.
  let ext : realizedHistories W C t × O → (Fin (t + 1) → O) :=
    fun p => history W C (t + 1) (hFresh p.1.1 p.1.2 p.2).choose
  have hExtPre : ∀ p, prefixHistory (ext p) = p.1.1 := fun p => by
    dsimp [ext]
    rw [prefixHistory_history]
    exact (hFresh p.1.1 p.1.2 p.2).choose_spec.1
  have hExtLast : ∀ p, ext p (Fin.last t) = p.2 := fun p => by
    dsimp [ext, history]
    simpa [Fin.val_last] using (hFresh p.1.1 p.1.2 p.2).choose_spec.2
  have hExtInj : Function.Injective ext := by
    intro p₁ p₂ heq
    have h1 : p₁.1.1 = p₂.1.1 := by
      rw [← hExtPre p₁, ← hExtPre p₂, heq]
    have h2 : p₁.2 = p₂.2 := by
      rw [← hExtLast p₁, ← hExtLast p₂, heq]
    exact Prod.ext (Subtype.ext h1) h2
  have hSub : Set.range ext ⊆ realizedHistories W C (t + 1) := by
    rintro _ ⟨p, rfl⟩
    exact ⟨(hFresh p.1.1 p.1.2 p.2).choose, rfl⟩
  have hLower : histCount W C t * Fintype.card O ≤ histCount W C (t + 1) := by
    let _ : Fintype (realizedHistories W C t) := hFinT.fintype
    have hcard_dom :
        (Set.univ : Set (realizedHistories W C t × O)).ncard =
          histCount W C t * Fintype.card O := by
      rw [Set.ncard_univ, Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      have hsubcard : Fintype.card (realizedHistories W C t) = histCount W C t := by
        unfold histCount
        rw [Set.ncard_eq_toFinset_card _ hFinT, ← Fintype.card_coe]
        exact Fintype.card_congr (Equiv.subtypeEquivRight fun x => by simp)
      rw [hsubcard]
    have hrange : (Set.range ext).ncard = (Set.univ : Set (realizedHistories W C t × O)).ncard := by
      rw [← Set.image_univ, Set.ncard_image_of_injective _ hExtInj]
    calc
      histCount W C t * Fintype.card O
          = (Set.range ext).ncard := by rw [hrange, hcard_dom]
      _ ≤ (realizedHistories W C (t + 1)).ncard := Set.ncard_le_ncard hSub hFinS
      _ = histCount W C (t + 1) := rfl
  have hCountEq : histCount W C (t + 1) = histCount W C t * Fintype.card O :=
    le_antisymm hUpper hLower
  -- Compute `cutTime (t + 1) - cutTime t` in the saturated regime `|M| ≤ histCount t`.
  have hMpos : 0 < Fintype.card M := Fintype.card_pos
  have hOpos : 0 < Fintype.card O := Fintype.card_pos
  have hTpos : 0 < histCount W C t := lt_of_lt_of_le hMpos hCap
  have hM_le_T : (Fintype.card M : ℝ) ≤ (histCount W C t : ℝ) := by exact_mod_cast hCap
  have hM_posR : (0 : ℝ) < (Fintype.card M : ℝ) := by exact_mod_cast hMpos
  have hT_posR : (0 : ℝ) < (histCount W C t : ℝ) := by exact_mod_cast hTpos
  have hO_posR : (0 : ℝ) < (Fintype.card O : ℝ) := by exact_mod_cast hOpos
  have hlog_ge_t : 0 ≤ mergedBitsLower W C t := by
    unfold mergedBitsLower
    have hle := Real.logb_le_logb_of_le one_lt_two hM_posR hM_le_T
    linarith
  have hCapS : Fintype.card M ≤ histCount W C (t + 1) := by
    rw [hCountEq]
    exact hCap.trans (Nat.le_mul_of_pos_right _ hOpos)
  have hM_le_S : (Fintype.card M : ℝ) ≤ (histCount W C (t + 1) : ℝ) := by exact_mod_cast hCapS
  have hlog_ge_s : 0 ≤ mergedBitsLower W C (t + 1) := by
    unfold mergedBitsLower
    have hle := Real.logb_le_logb_of_le one_lt_two hM_posR hM_le_S
    linarith
  refine ⟨hCountEq, ?_⟩
  unfold cutTime
  rw [max_eq_right hlog_ge_s, max_eq_right hlog_ge_t]
  unfold mergedBitsLower
  rw [hCountEq, Nat.cast_mul, Real.logb_mul hT_posR.ne' hO_posR.ne']
  ring

/-- Specializing `cutTime_increment_eq_log_card` to the binary observation alphabet
`{c : Mem // c ∈ tickCells simCut} → Bool` of the physical cells written in one tick:
the cut clock advances by `(tickCells simCut).card = m` bits in tick `t → t + 1`. -/
theorem cutTime_increment_eq_tickCells_card
    {Omega Mem Src M : Type*} [DecidableEq Mem] [Fintype Mem] [Fintype Src]
    [Fintype M] [Nonempty M]
    {bath : Landauer.ThermalBath} {m t : ℕ}
    (simCut : SimultaneousCutRun Mem Src bath m)
    (W : ReversibleWhole Omega)
    (C : FiniteCut Omega ({c : Mem // c ∈ tickCells simCut} → Bool) M)
    (hCap : Fintype.card M ≤ histCount W C t)
    (hFresh : ∀ h ∈ realizedHistories W C t,
      ∀ o : ({c : Mem // c ∈ tickCells simCut} → Bool),
        ∃ w : Omega, history W C t w = h ∧ C.obs (W.T^[t] w) = o) :
    cutTime W C (t + 1) - cutTime W C t = ((tickCells simCut).card : ℝ) ∧
    cutTime W C (t + 1) - cutTime W C t = (m : ℝ) := by
  have hinc := (cutTime_increment_eq_log_card W C hCap hFresh).2
  have hcardO :
      (Fintype.card ({c : Mem // c ∈ tickCells simCut} → Bool) : ℝ) =
        (2 : ℝ) ^ (tickCells simCut).card := by
    simp [Fintype.card_bool]
  rw [hcardO, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at hinc
  refine ⟨hinc, ?_⟩
  rw [hinc, tickCells_card simCut]

/-- Construct a `Registration.Registrar Mem` at the Hawking temperature `T_H(M_bh)` whose
per-cell heat on `tickCells simCut` is the exact blank-preparation heat `(simCut.prepProc k).heat`
(obeying Landauer's principle by the Second Law on `Bool` alone). -/
def simCutRegistrar {Mem Src : Type*} [DecidableEq Mem] [Fintype Mem] [Fintype Src]
    (pc : PhysicalConstants) {M_bh : ℝ} (hM_bh : 0 < M_bh) {m : ℕ}
    (simCut : SimultaneousCutRun Mem Src (hawkingBath pc M_bh hM_bh) m) :
    Registration.Registrar Mem where
  kT := pc.kB * hawkingTemp pc M_bh
  hkT := mul_pos pc.hkB (hawkingTemp_pos pc hM_bh)
  cellHeat c :=
    if h : ∃ k : Fin m, simCut.cellOf k = c then
      (simCut.prepProc h.choose).heat
    else
      pc.kB * hawkingTemp pc M_bh * Real.log 2
  landauer c := by
    split_ifs with h
    · have h2 := Landauer.heat_ge_of_second_law (simCut.prepProc h.choose)
      rw [simCut.prep_initial h.choose, simCut.prep_final h.choose,
        Landauer.shannonEntropy_uniformBit, Landauer.shannonEntropy_pointMass, sub_zero] at h2
      simpa [hawkingBath_kT] using h2
    · exact le_rfl

/-- Total registration heat of `simCutRegistrar` on `tickCells simCut` equals `simCut.prepHeat`
and is bounded above by `simCut.totalHeat`. -/
theorem simCutRegistrar_recordHeat_le_totalHeat
    {Mem Src : Type*} [DecidableEq Mem] [Fintype Mem] [Fintype Src]
    (pc : PhysicalConstants) {M_bh : ℝ} (hM_bh : 0 < M_bh) {m : ℕ}
    (simCut : SimultaneousCutRun Mem Src (hawkingBath pc M_bh hM_bh) m) :
    (simCutRegistrar pc hM_bh simCut).recordHeat (tickCells simCut) = simCut.prepHeat ∧
    (simCutRegistrar pc hM_bh simCut).recordHeat (tickCells simCut) ≤ simCut.totalHeat := by
  have hEq : (simCutRegistrar pc hM_bh simCut).recordHeat (tickCells simCut) = simCut.prepHeat := by
    unfold Registration.Registrar.recordHeat tickCells SimultaneousCutRun.prepHeat
    rw [Finset.sum_image (fun a _ b _ h => simCut.cellOf_injective h)]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hex : ∃ j : Fin m, simCut.cellOf j = simCut.cellOf k := ⟨k, rfl⟩
    simp only [simCutRegistrar, hex, ↓reduceDIte]
    have hch : hex.choose = k := simCut.cellOf_injective hex.choose_spec
    rw [hch]
  have hw := WriteResetCycle.write_heat_nonneg simCut.writeProc simCut.write_initial
    simCut.write_final
  have hu := WriteResetCycle.unwrite_heat_nonneg simCut.unwriteProc simCut.unwrite_initial
    simCut.unwrite_final
  refine ⟨hEq, ?_⟩
  rw [hEq]
  unfold SimultaneousCutRun.totalHeat
  linarith

/-! ## Section 4: Explicit Horizon Threshold `Re_*` and Headline Theorem `cut_clock_interlock` -/

/-- Explicit Reynolds threshold `Re_*` computed purely from the fundamental physical constants
`(G, c, ħ, k_B)` and region mass `M_bh` (zero fitted knobs):
above `Re_*`, both `2 ≤ Re^(3/4)` (so the integer K41 cutoff is `≥ 2`) and
`bhBits pc M_bh + 1 < (1 / 128) * Re^(9/4)` (so the integer floor of the clock-advance bound
strictly exceeds the Bekenstein–Hawking bit capacity of the region). -/
def horizonInterlockThreshold (pc : PhysicalConstants) (M_bh : ℝ) : ℝ :=
  max ((2 : ℝ) ^ ((4 : ℝ) / 3)) ((128 * (bhBits pc M_bh + 1)) ^ ((4 : ℝ) / 9))

theorem horizonInterlockThreshold_pos (pc : PhysicalConstants) (M_bh : ℝ) :
    0 < horizonInterlockThreshold pc M_bh :=
  lt_of_lt_of_le (Real.rpow_pos_of_pos two_pos _) (le_max_left _ _)

/-- Consequences of `horizonInterlockThreshold pc M_bh < Re`: positivity of `Re`,
`2 ≤ Re^(3/4)`, and `bhBits pc M_bh + 1 < (1/128) Re^(9/4)`. -/
theorem gt_horizonInterlockThreshold_implies (pc : PhysicalConstants) {M_bh Re : ℝ}
    (hM_bh : 0 < M_bh) (hRe_gt : horizonInterlockThreshold pc M_bh < Re) :
    0 < Re ∧
    2 ≤ Re ^ ((3 : ℝ) / 4) ∧
    bhBits pc M_bh + 1 < (1 / 128 : ℝ) * Re ^ ((9 : ℝ) / 4) := by
  have hRe_pos : 0 < Re := (horizonInterlockThreshold_pos pc M_bh).trans hRe_gt
  have h1 : (2 : ℝ) ^ ((4 : ℝ) / 3) < Re := lt_of_le_of_lt (le_max_left _ _) hRe_gt
  have h2 : (128 * (bhBits pc M_bh + 1)) ^ ((4 : ℝ) / 9) < Re :=
    lt_of_le_of_lt (le_max_right _ _) hRe_gt
  have hK2 : 2 ≤ Re ^ ((3 : ℝ) / 4) := by
    have hpow := Real.rpow_le_rpow (Real.rpow_pos_of_pos two_pos _).le h1.le
      (by norm_num : (0 : ℝ) ≤ 3 / 4)
    rw [← Real.rpow_mul two_pos.le, show ((4 : ℝ) / 3) * ((3 : ℝ) / 4) = 1 by norm_num,
      Real.rpow_one] at hpow
    exact hpow
  have hbase_pos : 0 < 128 * (bhBits pc M_bh + 1) := by
    have hbits := bhBits_pos pc hM_bh
    linarith
  have hcap : bhBits pc M_bh + 1 < (1 / 128 : ℝ) * Re ^ ((9 : ℝ) / 4) := by
    have hpow := Real.rpow_lt_rpow (Real.rpow_pos_of_pos hbase_pos _).le h2
      (by norm_num : (0 : ℝ) < 9 / 4)
    rw [← Real.rpow_mul hbase_pos.le, show ((4 : ℝ) / 9) * ((9 : ℝ) / 4) = 1 by norm_num,
      Real.rpow_one] at hpow
    linarith
  exact ⟨hRe_pos, hK2, hcap⟩

/-- Ordered four-term inequality chain `a < b ≤ c ≤ d` (used for the single emergent conclusion
of `cut_clock_interlock`, not a conjunction of independent domain facts). -/
def OrderedHeatChain (a b c d : ℝ) : Prop :=
  a < b ∧ b ≤ c ∧ c ≤ d

/-- **Headline Interlock Theorem (`cut_clock_interlock`):**

Setting (all explicit hypotheses about cuts and records; the reversible whole `W` is never said
to compute):
1. **Reversible whole and finite cut (`TimeFromReversibleWhole`):** a bijection `W.T` on `Omega`,
   a finite cut `C` with finite memory `M` whose cap is reached at step `t`
   (`Fintype.card M ≤ histCount W C t`), fresh `2^m` binary observations across tick `t → t + 1`,
   and an explicit `CutThermodynamicBridge` `bridge` to the region's thermal bath.
2. **Recording requires erasure with no native blanks & single-tick simultaneity
   (`RecordRequiresErasure`, `PhysicalMatMulFloor.SimultaneousCutRun`):** all `m` flow channels
   are written simultaneously in one tick onto distinct physical cells of `Mem`
   (`simCut.cellOf_injective`, no blank reuse within the tick) with no native blanks.
3. **`d`-dimensional resolved flow record at the K41 rate balance (`Whole.K41RecordSide`,
   `Whole.SelfUpdateRecorder`):** `K_bal > 0` solves the explicit K41 balance
   `γ = Re · K_bal^(2/3)` and `γ = K_bal^2`, and `flowRec : DimFlowRecorder d ⌊K_bal⌋₊ m`
   (which at `d = 3` is literally `Whole.SelfUpdateRecorder` matching `Whole.resolvedVertex` on
   a nonempty open set of reachable resolved states).
4. **Maintainable record under a balanced ledger (`RecordMaintenanceCost`, `LedgerOrbit`,
   `MeasuredSpacetime`):** bounded `maintenanceHeat` (`CleanOverwriteHypothesis` + local-CLT
   return probabilities `p n ~ n^(-d/2)`) at a circular equilibrium of the weak-field potential
   produced by a balanced measurer ledger (`registrationLedger`, `WeakFieldLimit`).

**Single conclusion (one ordered inequality chain):** for every `Re > horizonInterlockThreshold pc M_bh`,
with `bath := BlackHole.hawkingBath pc M_bh hM_bh`:

```
  M_bh c² / 2
    < (1 / 128) · (k_B T_H ln 2) · Re^(9/4)
    ≤ (k_B T_H ln 2) · (cutTime W C (t + 1) - cutTime W C t)
    ≤ min simCut.totalHeat (bridge.run (t + 1)).totalHeat
```

The exponent `9 / 4` is **obtained** in the proof from `d = 3` (via
`RecordMaintenanceCost.record_maintenance_bounded_iff_d3` and `LedgerOrbit.ledger_orbit_stable_iff`)
times `3 / 4` (via `Whole.k41_balance_cutoff_eq`), and the left strict inequality passes through
`BlackHole.horizon_capacity_cap`. -/
theorem cut_clock_interlock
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
    -- K41 rate balance and `d`-dimensional flow self-update recorder (`K41RecordSide`, `SelfUpdateRecorder`)
    {Re K_bal γ : ℝ}
    (hRe_gt : horizonInterlockThreshold pc M_bh < Re)
    (hKpos : 0 < K_bal)
    (hK41_rate : γ = Re * K_bal ^ ((2 : ℝ) / 3))
    (hK41_visc : γ = K_bal ^ 2)
    (flowRec : DimFlowRecorder d ⌊K_bal⌋₊ m)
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
      ((1 / 128 : ℝ) * (bath.kT * Real.log 2) * Re ^ ((9 : ℝ) / 4))
      ((bath.kT * Real.log 2) * (cutTime W C (t + 1) - cutTime W C t))
      (min simCut.totalHeat (bridge.run (t + 1)).totalHeat) := by
  dsimp only [OrderedHeatChain]
  let bath := hawkingBath pc M_bh hM_bh
  have hlandPos : 0 < bath.kT * Real.log 2 := mul_pos bath.kT_pos (Real.log_pos one_lt_two)
  -- Step 1: Extract `Re > 0`, `2 ≤ Re^(3/4)`, and `bhBits + 1 < (1/128) Re^(9/4)` from `Re > Re_*`.
  obtain ⟨hRe_pos, hK2, hCapFloor⟩ := gt_horizonInterlockThreshold_implies pc hM_bh hRe_gt
  -- Step 2: Obtain `d = 3` from bounded maintenance heat + balanced ledger
  -- (`RecordMaintenanceCost.record_maintenance_bounded_iff_d3` + `LedgerOrbit.ledger_orbit_stable_iff`
  --  + `MeasuredSpacetime.einstein_iff_all_ledgers_balance`).
  have hd3 : d = 3 :=
    (ledger_maintenance_bounded_iff_d3 hd bath hOv hL hmass hc₁ hc₂ hδ₀ hΔv hε hdt
      hp_nonneg hp s ms regG hkT hbal wf).mp hMaint
  -- Step 3: Obtain `(1 / (16 * 2^d)) * Re^(d * (3/4)) ≤ m` from K41 balance (`Whole.k41_balance_cutoff_eq`)
  -- and the self-update recorder (`Whole.self_update_recorder_k41_lower` in the `d = 3` branch).
  have hm_d : (1 / (16 * (2 : ℝ) ^ d)) * Re ^ ((d : ℝ) * ((3 : ℝ) / 4)) ≤ (m : ℝ) :=
    flowRec.k41_channel_lower hRe_pos hKpos hK2 hK41_rate hK41_visc
  -- Step 4: OBTAIN the exponent `9/4 = d * (3/4)` and constant `1/128 = 1/(16 * 2^d)` from `d = 3`.
  have hexp : (d : ℝ) * ((3 : ℝ) / 4) = (9 : ℝ) / 4 := by
    rw [hd3]
    norm_num
  have hconst : (1 / (16 * (2 : ℝ) ^ d)) = (1 / 128 : ℝ) := by
    rw [hd3]
    norm_num
  have hm_94 : (1 / 128 : ℝ) * Re ^ ((9 : ℝ) / 4) ≤ (m : ℝ) := by
    rwa [hexp, hconst] at hm_d
  -- Step 5: Link `m` to the cut's clock advance per tick via `SimultaneousCutRun.cellOf_injective`
  -- and `TimeFromReversibleWhole` (`cutTime_increment_eq_tickCells_card`).
  have hclock_eq : cutTime W C (t + 1) - cutTime W C t = (m : ℝ) :=
    (cutTime_increment_eq_tickCells_card simCut W C hCap hFresh).2
  have hclock_ge : (1 / 128 : ℝ) * Re ^ ((9 : ℝ) / 4) ≤ cutTime W C (t + 1) - cutTime W C t := by
    rw [hclock_eq]
    exact hm_94
  -- Link (b ≤ c): multiply clock-advance floor by `k_B T_H ln 2`.
  have hbc :
      (1 / 128 : ℝ) * (bath.kT * Real.log 2) * Re ^ ((9 : ℝ) / 4) ≤
        (bath.kT * Real.log 2) * (cutTime W C (t + 1) - cutTime W C t) := by
    have hmul := mul_le_mul_of_nonneg_left hclock_ge hlandPos.le
    linarith
  -- Link (c ≤ d): Landauer heat per tick from BOTH `RecordRequiresErasure.simultaneousCutRun_no_blank_heat_floor`
  -- and `TimeFromReversibleWhole.landauer_per_merge`.
  have hc_sim :
      (bath.kT * Real.log 2) * (cutTime W C (t + 1) - cutTime W C t) ≤ simCut.totalHeat := by
    rw [hclock_eq]
    have hsim := simultaneousCutRun_no_blank_heat_floor simCut
    linarith
  have hc_bridge :
      (bath.kT * Real.log 2) * (cutTime W C (t + 1) - cutTime W C t) ≤
        (bridge.run (t + 1)).totalHeat := by
    have hnonneg : 0 ≤ cutTime W C t := cutTime_nonneg W C t
    have hsub : cutTime W C (t + 1) - cutTime W C t ≤ cutTime W C (t + 1) := by linarith
    have hland := (landauer_per_merge W C bridge (t + 1)).2.1
    exact (mul_le_mul_of_nonneg_left hsub hlandPos.le).trans hland
  have hcd :
      (bath.kT * Real.log 2) * (cutTime W C (t + 1) - cutTime W C t) ≤
        min simCut.totalHeat (bridge.run (t + 1)).totalHeat :=
    le_min hc_sim hc_bridge
  -- Link (a < b): exceed the Bekenstein–Hawking / Smarr horizon capacity via `BlackHole.horizon_capacity_cap`.
  let N_floor : ℕ := ⌊(1 / 128 : ℝ) * Re ^ ((9 : ℝ) / 4)⌋₊
  have hfloor_nn : 0 ≤ (1 / 128 : ℝ) * Re ^ ((9 : ℝ) / 4) := by positivity
  have hN_le : (N_floor : ℝ) ≤ (1 / 128 : ℝ) * Re ^ ((9 : ℝ) / 4) := Nat.floor_le hfloor_nn
  have hN_gt : bhBits pc M_bh < (N_floor : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((1 / 128 : ℝ) * Re ^ ((9 : ℝ) / 4))
    linarith
  have hcap_rec :
      bhBits pc M_bh < ((Finset.univ : Registration.Record (Fin N_floor)).card : ℝ) := by
    simpa [Finset.card_univ, Fintype.card_fin] using hN_gt
  have hBH :=
    (horizon_capacity_cap pc hM_bh (hawkingRegistrar (Fin N_floor) pc M_bh hM_bh) rfl
      (Finset.univ : Registration.Record (Fin N_floor))).1 hcap_rec
  have hregHeat :
      (hawkingRegistrar (Fin N_floor) pc M_bh hM_bh).recordHeat Finset.univ =
        (N_floor : ℝ) * (bath.kT * Real.log 2) := by
    simp [Registration.Registrar.recordHeat, hawkingRegistrar, bath, hawkingBath_kT, mul_assoc]
  have hab :
      massEnergy pc M_bh / 2 <
        (1 / 128 : ℝ) * (bath.kT * Real.log 2) * Re ^ ((9 : ℝ) / 4) := by
    have hBH2 := hBH.2
    have h1 : massEnergy pc M_bh / 2 < (N_floor : ℝ) * (bath.kT * Real.log 2) := by
      rwa [hregHeat] at hBH2
    have h2 : (N_floor : ℝ) * (bath.kT * Real.log 2) ≤
        ((1 / 128 : ℝ) * Re ^ ((9 : ℝ) / 4)) * (bath.kT * Real.log 2) :=
      mul_le_mul_of_nonneg_right hN_le hlandPos.le
    linarith
  exact ⟨hab, hbc, hcd⟩

/-- Immediate clock-advance extraction from `cut_clock_interlock`:
`(1 / 128) * Re^(9/4) ≤ cutTime W C (t + 1) - cutTime W C t`. -/
theorem cut_clock_interlock_advance_ge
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
    {Re K_bal γ : ℝ}
    (hRe_gt : horizonInterlockThreshold pc M_bh < Re)
    (hKpos : 0 < K_bal)
    (hK41_rate : γ = Re * K_bal ^ ((2 : ℝ) / 3))
    (hK41_visc : γ = K_bal ^ 2)
    (flowRec : DimFlowRecorder d ⌊K_bal⌋₊ m)
    (simCut : SimultaneousCutRun Mem Src (hawkingBath pc M_bh hM_bh) m)
    (W : ReversibleWhole Omega)
    (C : FiniteCut Omega ({c : Mem // c ∈ tickCells simCut} → Bool) M)
    (hCap : Fintype.card M ≤ histCount W C t)
    (hFresh : ∀ h ∈ realizedHistories W C t,
      ∀ o : ({c : Mem // c ∈ tickCells simCut} → Bool),
        ∃ w : Omega, history W C t w = h ∧ C.obs (W.T^[t] w) = o)
    (bridge : CutThermodynamicBridge W C Mem (hawkingBath pc M_bh hM_bh)) :
    (1 / 128 : ℝ) * Re ^ ((9 : ℝ) / 4) ≤ cutTime W C (t + 1) - cutTime W C t := by
  have hchain := cut_clock_interlock hd pc hM_bh hOv hL hmass hc₁ hc₂ hδ₀ hΔv hε hdt
    hp_nonneg hp s ms regG hkT hbal wf hMaint hRe_gt hKpos hK41_rate hK41_visc flowRec
    simCut W C hCap hFresh bridge
  have hlandPos : 0 < (hawkingBath pc M_bh hM_bh).kT * Real.log 2 :=
    mul_pos (hawkingBath pc M_bh hM_bh).kT_pos (Real.log_pos one_lt_two)
  have hbc : ((hawkingBath pc M_bh hM_bh).kT * Real.log 2) * ((1 / 128 : ℝ) * Re ^ ((9 : ℝ) / 4)) ≤
      ((hawkingBath pc M_bh hM_bh).kT * Real.log 2) *
        (cutTime W C (t + 1) - cutTime W C t) := by
    linarith [hchain.2.1]
  exact le_of_mul_le_mul_left hbc hlandPos

/-- Immediate end-to-end strict horizon-exceedance extraction from `cut_clock_interlock`
(a single strict `<` inequality with zero conjunctions):
`M_bh c² / 2 < min simCut.totalHeat (bridge.run (t + 1)).totalHeat`. -/
theorem cut_clock_interlock_exceeds_horizon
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
    {Re K_bal γ : ℝ}
    (hRe_gt : horizonInterlockThreshold pc M_bh < Re)
    (hKpos : 0 < K_bal)
    (hK41_rate : γ = Re * K_bal ^ ((2 : ℝ) / 3))
    (hK41_visc : γ = K_bal ^ 2)
    (flowRec : DimFlowRecorder d ⌊K_bal⌋₊ m)
    (simCut : SimultaneousCutRun Mem Src (hawkingBath pc M_bh hM_bh) m)
    (W : ReversibleWhole Omega)
    (C : FiniteCut Omega ({c : Mem // c ∈ tickCells simCut} → Bool) M)
    (hCap : Fintype.card M ≤ histCount W C t)
    (hFresh : ∀ h ∈ realizedHistories W C t,
      ∀ o : ({c : Mem // c ∈ tickCells simCut} → Bool),
        ∃ w : Omega, history W C t w = h ∧ C.obs (W.T^[t] w) = o)
    (bridge : CutThermodynamicBridge W C Mem (hawkingBath pc M_bh hM_bh)) :
    massEnergy pc M_bh / 2 < min simCut.totalHeat (bridge.run (t + 1)).totalHeat := by
  have hchain := cut_clock_interlock hd pc hM_bh hOv hL hmass hc₁ hc₂ hδ₀ hΔv hε hdt
    hp_nonneg hp s ms regG hkT hbal wf hMaint hRe_gt hKpos hK41_rate hK41_visc flowRec
    simCut W C hCap hFresh bridge
  exact hchain.1.trans_le (hchain.2.1.trans hchain.2.2)

/-! ## Section 5: Separate `ω = 9 / 4` Corollary (`Whole.k41_balance_record_side_iff`) -/

/-- **Separate `ω` corollary of `cut_clock_interlock`:**
In the spatial dimension `d` selected by bounded record maintenance under a balanced ledger
(`ledger_maintenance_bounded_iff_d3` ⇒ `d = 3`), at the K41-balanced cutoff family `⌊K R⌋₊`
(giving clock-rate exponent `d · (3/4) = 9/4`), the resolved flow record carries an exact
`Re × Re` matrix product (maximal recoverable matrix side scaling with logarithmic Reynolds
exponent `1`) **if and only if** the real matrix-multiplication rank exponent equals
`ω = d · (3/4) = 9/4` (reusing `Whole.k41_balance_record_side_iff`). -/
theorem cut_clock_omega_nine_fourths_iff {X CellG : Type*} {d : ℕ} (hd : 1 ≤ d)
    (bath : Landauer.ThermalBath) (hOv : CleanOverwriteHypothesis bath)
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
    (K : ℝ → ℝ) (γ : ℝ → ℝ → ℝ) (ω : ℝ)
    (hK41 : ∀ᶠ R in atTop, 0 < K R ∧
      γ R (K R) = R * (K R) ^ ((2 : ℝ) / 3) ∧
      γ R (K R) = (K R) ^ 2)
    (exponent : Tendsto (fun n : ℕ => Real.log (Whole.recordMatrixRank n) / Real.log n)
      atTop (𝓝 ω)) :
    (Tendsto (fun R => Real.log (Whole.maximalRecordSide ⌊K R⌋₊) / Real.log R) atTop (𝓝 1) ↔
      ω = (d : ℝ) * ((3 : ℝ) / 4)) ∧
    (Tendsto (fun R => Real.log (Whole.maximalRecordSide ⌊K R⌋₊) / Real.log R) atTop (𝓝 1) ↔
      ω = (9 : ℝ) / 4) := by
  have hd3 : d = 3 :=
    (ledger_maintenance_bounded_iff_d3 hd bath hOv hL hmass hc₁ hc₂ hδ₀ hΔv hε hdt
      hp_nonneg hp s ms regG hkT hbal_ledger wf).mp hMaint
  have hexp : (d : ℝ) * ((3 : ℝ) / 4) = (9 : ℝ) / 4 := by
    rw [hd3]
    norm_num
  have hiff := Whole.k41_balance_record_side_iff K γ ω hK41 exponent
  refine ⟨?_, hiff⟩
  rw [hexp]
  exact hiff

/-! ## Section 6: Five `I2` Necessity Countermodels (One Per Dropped Ingredient) -/

/-- **Countermodel (a) — No finite record cap ⇒ zero clock advance:**
Drop the finite record cap (`Fintype.card M ≤ histCount W C t`): for any `m : ℕ` (even with `m`
arbitrarily large, e.g. `m ≥ (1/128) Re^(9/4)`) and any tick `t : ℕ`, consider the reversible
bilateral-shift whole `movingSurfaceWhole (Fin m → Bool)` observed by a cut whose memory
`M := Fin (t + 1) → (Fin m → Bool)` is large enough to hold the entire length-`(t + 1)`
observation history without merging. All `2^m` fresh patterns are realized at step `t → t + 1`
(`histCount (t + 1) = histCount t * 2^m`), yet `cutTime` stays identically `0` at both `t` and
`t + 1`, giving **zero clock advance** and breaking the `(1/128) Re^(9/4)` floor for every
`Re > 0`. -/
theorem countermodel_a_no_finite_record_cap (m t : ℕ) :
    let A := Fin m → Bool
    let M := Fin (t + 1) → A
    let W : ReversibleWhole (ℤ → A) := movingSurfaceWhole A
    let C : FiniteCut (ℤ → A) A M :=
      { obs := fun ω => ω 0
        u := fun prev a => Fin.snoc (fun i : Fin t => prev i.succ) a }
    histCount W C (t + 1) = histCount W C t * 2 ^ m ∧
    cutTime W C t = 0 ∧
    cutTime W C (t + 1) = 0 ∧
    cutTime W C (t + 1) - cutTime W C t = 0 ∧
    ∀ Re : ℝ, 0 < Re →
      cutTime W C (t + 1) - cutTime W C t < (1 / 128 : ℝ) * Re ^ ((9 : ℝ) / 4) := by
  intro A M W C
  -- Realized histories of `C` agree identically with `movingSurfaceCut A M (fun _ => ...)`
  -- because `C.obs ω = ω 0` is identical to `(movingSurfaceCut A A id).obs`.
  have hhist : ∀ k : ℕ, histCount W C k = (Fintype.card A) ^ k := by
    intro k
    have hEq : realizedHistories W C k =
        realizedHistories (movingSurfaceWhole A) (movingSurfaceCut A A id) k := rfl
    unfold histCount
    rw [hEq]
    exact movingSurfaceCut_histCount (A := A) (M := A) id k
  have hcardA : Fintype.card A = 2 ^ m := by
    simp [A, Fintype.card_bool, Fintype.card_fin]
  have hcardM : Fintype.card M = (Fintype.card A) ^ (t + 1) := by
    simp [M, Fintype.card_fin]
  have hstep : histCount W C (t + 1) = histCount W C t * 2 ^ m := by
    rw [hhist (t + 1), hhist t, pow_succ, hcardA]
  have hle_t : (histCount W C t : ℝ) ≤ (Fintype.card M : ℝ) := by
    rw [hhist t, hcardM]
    have hApos : 1 ≤ Fintype.card A := by
      rw [hcardA]
      exact Nat.one_le_pow m 2 (by omega)
    exact_mod_cast Nat.pow_le_pow_right hApos (Nat.le_succ t)
  have hTpos : (0 : ℝ) < (histCount W C t : ℝ) := by
    rw [hhist t, hcardA]
    positivity
  have hct_t : cutTime W C t = 0 := by
    unfold cutTime mergedBitsLower
    have hlog : Real.logb 2 (histCount W C t : ℝ) ≤ Real.logb 2 (Fintype.card M : ℝ) :=
      Real.logb_le_logb_of_le one_lt_two hTpos hle_t
    exact max_eq_left (by linarith)
  have hct_s : cutTime W C (t + 1) = 0 := by
    unfold cutTime mergedBitsLower
    rw [hhist (t + 1), hcardM, sub_self, max_self]
  refine ⟨hstep, hct_t, hct_s, by rw [hct_s, hct_t, sub_self], fun Re hRe => ?_⟩
  rw [hct_s, hct_t, sub_self]
  positivity

/-- **Countermodel (b) — Blank reuse allowed across the tick ⇒ heat `~ n²` only (beats `9/4`):**
Drop the single-tick no-blank-reuse requirement (`SimultaneousCutRun` / `cellOf_injective`),
allowing Valiant/Cannon-style reversible uncomputation (`WriteResetCycle.unwrite_free`) with
reused blank scratch registers across intermediate steps (`M n`, e.g. `M n = n^3`).
Reusing `PhysicalMatMulFloor.reversible_matmul_beats_nine_fourths`, for any thermal bath `bath`,
entry bit-width `b`, intermediate step count `M : ℕ → ℕ`, and **any** positive constant `c > 0`
(including both `c = 1/2` and the headline constant `c = 1/128`):
1. Every `n` admits a valid `ReversibleMatMulTrace Unit Bool bath b n (M n)` with
   `intermediateHeat = 0` and `totalHeat = n² (2b + ⌈log₂ n⌉) (k_B T ln 2)` (`O(n² log n)`).
2. For all sufficiently large `n`, this heat is strictly below BOTH
   `(1/2) (k_B T ln 2) n^(9/4)` (directly from `reversible_matmul_beats_nine_fourths`) AND
   `c (k_B T ln 2) n^(9/4)` (in particular `c = 1/128`, killing the headline floor). -/
theorem countermodel_b_blank_reuse_beats_nine_fourths
    (bath : Landauer.ThermalBath) (b : ℕ) (M : ℕ → ℕ) {c : ℝ} (hc : 0 < c) :
    (∀ᶠ n : ℕ in atTop,
      ∃ T : ReversibleMatMulTrace Unit Bool bath b n (M n),
        T.intermediateHeat = 0 ∧
        T.totalHeat = ((n * n * outputBitWidth b n : ℕ) : ℝ) * (bath.kT * Real.log 2) ∧
        T.totalHeat < (1 / 2 : ℝ) * (bath.kT * Real.log 2) * (n : ℝ) ^ ((9 : ℝ) / 4)) ∧
    (∀ᶠ n : ℕ in atTop,
      ∃ T : ReversibleMatMulTrace Unit Bool bath b n (M n),
        T.intermediateHeat = 0 ∧
        T.totalHeat = ((n * n * outputBitWidth b n : ℕ) : ℝ) * (bath.kT * Real.log 2) ∧
        T.totalHeat < c * (bath.kT * Real.log 2) * (n : ℝ) ^ ((9 : ℝ) / 4)) := by
  let pUnit : Landauer.ProbDist Unit := Landauer.ProbDist.pointMass ()
  have hbase := reversible_matmul_beats_nine_fourths bath b M
    (Src := fun _ => Unit) (Scratch := fun _ => Bool)
    (stepSrc := fun _ _ => pUnit)
    (stepRead := fun _ _ _ => false)
    (scratchBlank := fun _ => false)
    (outSrc := fun _ => pUnit)
    (outBlank := fun _ _ _ => false)
  refine ⟨hbase.2, ?_⟩
  -- Show `n² (2b + ⌈log₂ n⌉) < c · n^(9/4)` eventually, then instantiate `hbase.1`.
  have hlog : Tendsto (fun x : ℝ => Real.log x / x ^ ((1 : ℝ) / 4)) atTop (𝓝 0) := by
    have ho := isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)
    simpa [div_eq_mul_inv] using ho.tendsto_div_nhds_zero
  have hinv : Tendsto (fun x : ℝ => ((2 * b + 1 : ℝ)) / x ^ ((1 : ℝ) / 4)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4))
  have hsum : Tendsto
      (fun x : ℝ => ((2 * b + 1 : ℝ) + Real.log x / Real.log 2) / x ^ ((1 : ℝ) / 4))
      atTop (𝓝 0) := by
    have hscaled : Tendsto (fun x : ℝ => (1 / Real.log 2) * (Real.log x / x ^ ((1 : ℝ) / 4)))
        atTop (𝓝 0) := by
      simpa using hlog.const_mul (1 / Real.log 2)
    have hadd : Tendsto (fun x : ℝ =>
        ((2 * b + 1 : ℝ)) / x ^ ((1 : ℝ) / 4) +
          (1 / Real.log 2) * (Real.log x / x ^ ((1 : ℝ) / 4))) atTop (𝓝 0) := by
      simpa using hinv.add hscaled
    refine hadd.congr' ?_
    filter_upwards with x
    ring
  have hnat := hsum.comp tendsto_natCast_atTop_atTop
  have hev := hnat.eventually (gt_mem_nhds hc)
  have hlandPos : 0 < bath.kT * Real.log 2 := mul_pos bath.kT_pos (Real.log_pos one_lt_two)
  filter_upwards [hev, eventually_ge_atTop (2 : ℕ)] with n hlt hn
  obtain ⟨T, hint0, _, htot⟩ := hbase.1 n
  refine ⟨T, hint0, htot, ?_⟩
  have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog2Pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hpowPos : 0 < (n : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hnPos _
  have hclog_le : (Nat.clog 2 n : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 + 1 := by
    have hstep : Nat.clog 2 n ≤ Nat.log 2 n + 1 :=
      (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mpr
        (Nat.lt_pow_succ_log_self (by omega : 1 < 2) n).le
    have hpow : (2 : ℝ) ^ (Nat.log 2 n) ≤ (n : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
    have hlogle : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
      have := Real.log_le_log (by positivity) hpow
      rwa [Real.log_pow] at this
    have hdiv : (Nat.log 2 n : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 :=
      (le_div_iff₀ hlog2Pos).mpr hlogle
    have hcast : (Nat.clog 2 n : ℝ) ≤ (Nat.log 2 n : ℝ) + 1 := by exact_mod_cast hstep
    linarith
  have hwidth : (outputBitWidth b n : ℝ) ≤ (2 * b + 1 : ℝ) + Real.log (n : ℝ) / Real.log 2 := by
    unfold outputBitWidth
    push_cast
    linarith
  have hratio : ((2 * b + 1 : ℝ) + Real.log (n : ℝ) / Real.log 2) <
      c * (n : ℝ) ^ ((1 : ℝ) / 4) :=
    (div_lt_iff₀ hpowPos).mp hlt
  have hlt_width : (outputBitWidth b n : ℝ) < c * (n : ℝ) ^ ((1 : ℝ) / 4) :=
    lt_of_le_of_lt hwidth hratio
  have hnsqPos : (0 : ℝ) < (n : ℝ) * (n : ℝ) := mul_pos hnPos hnPos
  have hmul : (n : ℝ) * (n : ℝ) * (outputBitWidth b n : ℝ) <
      (n : ℝ) * (n : ℝ) * (c * (n : ℝ) ^ ((1 : ℝ) / 4)) :=
    mul_lt_mul_of_pos_left hlt_width hnsqPos
  have hrpow : (n : ℝ) * (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 4) = (n : ℝ) ^ ((9 : ℝ) / 4) := by
    have h2 : (n : ℝ) * (n : ℝ) = (n : ℝ) ^ (2 : ℝ) := by rw [Real.rpow_two, sq]
    rw [h2, ← Real.rpow_add hnPos]
    norm_num
  have hlt_nat : ((n * n * outputBitWidth b n : ℕ) : ℝ) < c * (n : ℝ) ^ ((9 : ℝ) / 4) := by
    push_cast
    calc
      (n : ℝ) * (n : ℝ) * (outputBitWidth b n : ℝ)
          < (n : ℝ) * (n : ℝ) * (c * (n : ℝ) ^ ((1 : ℝ) / 4)) := hmul
      _ = c * ((n : ℝ) * (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 4)) := by ring
      _ = c * (n : ℝ) ^ ((9 : ℝ) / 4) := by rw [hrpow]
  rw [htot]
  calc
    ((n * n * outputBitWidth b n : ℕ) : ℝ) * (bath.kT * Real.log 2)
        < (c * (n : ℝ) ^ ((9 : ℝ) / 4)) * (bath.kT * Real.log 2) :=
          mul_lt_mul_of_pos_right hlt_nat hlandPos
    _ = c * (bath.kT * Real.log 2) * (n : ℝ) ^ ((9 : ℝ) / 4) := by ring

/-- **Countermodel (c) — `d ≠ 3` breaks maintenance boundedness, balanced-ledger stability, and
the `9/4` exponent:**
For every integer spatial dimension `d ≥ 1` with `d ≠ 3`:
1. The K41 mode exponent `3d/4` is strictly different from `9/4`: `(d : ℝ) * (3/4) ≠ 9/4`.
2. Record maintenance heat (`RecordMaintenanceCost.maintenanceHeat`) is **unbounded** at every
   circular equilibrium `r₀ > 0` (`¬ ∃ r₀ > 0, ...`, via `record_maintenance_bounded_iff_d3`).
3. If `d < 3` (`d = 1, 2`), the `d`-dimensional K41 mode count `Re^(3d/4)` falls strictly below
   `(1/128) Re^(9/4)` for all sufficiently large `Re`, killing the `9/4` clock-advance floor.
4. If `4 ≤ d`, no circular orbit in the balanced-ledger weak-field potential is stable
   (`LedgerOrbit.ledger_orbit_stable_iff`), whereas dropping the `1/(A_{d-1} r^{d-1})` share
   dilution restores stability in `d ≥ 4` (`LedgerOrbit.constantShare_changes_stability_verdict`)
   with wrong exponent `3d/4 ≥ 3 ≠ 9/4`. -/
theorem countermodel_c_dim_ne_three {X CellG : Type*} {d : ℕ} (hd : 1 ≤ d) (hne3 : d ≠ 3)
    (bath : Landauer.ThermalBath) (hOv : CleanOverwriteHypothesis bath)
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
    (wf : WeakFieldLimit d s ms) :
    (d : ℝ) * ((3 : ℝ) / 4) ≠ (9 : ℝ) / 4 ∧
    (¬ ∃ r₀ : ℝ, 0 < r₀ ∧ deriv (vEff L (d : ℝ)) r₀ = 0 ∧
      BddAbove (Set.range (maintenanceHeat bath p hOv.bitsPerRewrite r₀
        (deriv (deriv (vEff L (d : ℝ))) r₀) mass δ₀ Δv ε dt))) ∧
    (d < 3 → ∀ᶠ Re : ℝ in atTop,
      Re ^ ((d : ℝ) * ((3 : ℝ) / 4)) < (1 / 128 : ℝ) * Re ^ ((9 : ℝ) / 4)) ∧
    (4 ≤ d →
      ¬ ∃ r₀ : ℝ, 0 < r₀ ∧
        deriv (effectivePotential L wf.potential) r₀ = 0 ∧
        0 < deriv (deriv (effectivePotential L wf.potential)) r₀) := by
  have hexp_ne : (d : ℝ) * ((3 : ℝ) / 4) ≠ (9 : ℝ) / 4 := by
    intro heq
    have hd_real : (d : ℝ) = 3 := by linarith
    have hd_nat : d = 3 := by exact_mod_cast hd_real
    exact hne3 hd_nat
  have hno_maint :
      ¬ ∃ r₀ : ℝ, 0 < r₀ ∧ deriv (vEff L (d : ℝ)) r₀ = 0 ∧
        BddAbove (Set.range (maintenanceHeat bath p hOv.bitsPerRewrite r₀
          (deriv (deriv (vEff L (d : ℝ))) r₀) mass δ₀ Δv ε dt)) := by
    intro hEx
    exact hne3 ((record_maintenance_bounded_iff_d3 hd bath hOv hL hmass hc₁ hc₂ hδ₀ hΔv hε hdt
      hp_nonneg hp).mp hEx)
  refine ⟨hexp_ne, hno_maint, fun hlt3 => ?_, fun hge4 => ?_⟩
  · have hgap : 0 < (9 : ℝ) / 4 - (d : ℝ) * ((3 : ℝ) / 4) := by
      have hd_le2 : (d : ℝ) ≤ 2 := by exact_mod_cast (by omega : d ≤ 2)
      linarith
    have htend : Tendsto (fun Re : ℝ => Re ^ ((9 : ℝ) / 4 - (d : ℝ) * ((3 : ℝ) / 4)))
        atTop atTop := tendsto_rpow_atTop hgap
    filter_upwards [htend.eventually_gt_atTop (128 : ℝ), eventually_gt_atTop (0 : ℝ)] with Re h128 hRe
    have hpow_pos : 0 < Re ^ ((d : ℝ) * ((3 : ℝ) / 4)) := Real.rpow_pos_of_pos hRe _
    have hsplit : Re ^ ((9 : ℝ) / 4) =
        Re ^ ((9 : ℝ) / 4 - (d : ℝ) * ((3 : ℝ) / 4)) * Re ^ ((d : ℝ) * ((3 : ℝ) / 4)) := by
      rw [← Real.rpow_add hRe]
      congr 1
      ring
    rw [hsplit]
    nlinarith
  · intro hStab
    have hlt4 : d < 4 :=
      (ledger_orbit_stable_iff (by omega : 3 ≤ d) hkT hbal wf hL).mp hStab
    omega

/-- **Countermodel (d) — Dropping Premise P / Burgers-type single-shock collapse ⇒ `O(1)`
records and `O(1)` clock advance per tick:**
Exhibits both mechanisms of channel collapse onto one parameter:
1. **Burgers-type single-shock cut (`O = Bool`, `1` active shock parameter):** any finite cut
   whose per-tick observation collapses to a single binary shock parameter (`O = Bool`) has
   clock advance `cutTime W C (t + 1) - cutTime W C t ≤ 1` (`O(1)` per tick, via
   `TimeFromReversibleWhole.cutTime_sub_le_step_rate`), which is strictly below
   `(1/128) Re^(9/4)` for all `Re > 128^(4/9)`.
2. **Dropping `RootNineFourths.PremiseP.injective`:** for any `ω : ExternalOmegaNineFourths`
   and any matrix side `n ≥ max ω.n₀ 2`, the faithful `(2 * n) × (2 * n)` commutator algorithm
   `RootNineFourths.commutatorNaiveAlg ℝ (2 * n)` satisfies `LinearContainsMatMul` and uses
   `16 n³ ≥ R(MM_n)` scalar products, yet mapping every channel non-injectively onto a single
   recorded cell `{()} : Registration.Record Unit` yields `record.card = 1` (`O(1)` per tick),
   strictly below `(1/128) Re^(9/4)` for all `Re > 128^(4/9)` (and below `ω.c * Re^(9/4)` for
   all `Re > (1 / ω.c)^(4/9)`). -/
theorem countermodel_d_no_premise_p_burgers_collapse
    (ω : ExternalOmegaNineFourths) :
    -- (1) Burgers-type single-parameter cut: clock advance ≤ 1 bit per tick
    (∀ {Omega M : Type*} [Fintype M] [Nonempty M]
      (W : ReversibleWhole Omega) (C : FiniteCut Omega Bool M) (t : ℕ),
      cutTime W C (t + 1) - cutTime W C t ≤ 1 ∧
      ∀ Re : ℝ, (128 : ℝ) ^ ((4 : ℝ) / 9) < Re →
        cutTime W C (t + 1) - cutTime W C t < (1 / 128 : ℝ) * Re ^ ((9 : ℝ) / 4)) ∧
    -- (2) Non-injective Premise P: faithful commutator step collapses to `record.card = 1`
    (∀ n : ℕ, ω.n₀ ≤ n →
      let ι := (Fin (2 * n) × Fin (2 * n) × Fin (2 * n)) ⊕
        (Fin (2 * n) × Fin (2 * n) × Fin (2 * n))
      let record : Registration.Record Unit := {()}
      Nonempty (LinearContainsMatMul ℝ (fun A B : Whole.Square (2 * n) ℝ => A * B - B * A) n) ∧
      Whole.separatedRank ℝ n ≤ Fintype.card ι ∧
      (∃ event : ι → Unit, ∀ i : ι, event i ∈ record) ∧
      record.card = 1 ∧
      ∀ Re : ℝ, max ((128 : ℝ) ^ ((4 : ℝ) / 9)) ((1 / ω.c) ^ ((4 : ℝ) / 9)) < Re →
        (record.card : ℝ) < (1 / 128 : ℝ) * Re ^ ((9 : ℝ) / 4) ∧
        (record.card : ℝ) < ω.c * Re ^ ((9 : ℝ) / 4)) := by
  have h128_gt : ∀ Re : ℝ, (128 : ℝ) ^ ((4 : ℝ) / 9) < Re →
      (1 : ℝ) < (1 / 128 : ℝ) * Re ^ ((9 : ℝ) / 4) := by
    intro Re hRe
    have hpow := Real.rpow_lt_rpow (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 128) _).le hRe
      (by norm_num : (0 : ℝ) < 9 / 4)
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 128),
      show ((4 : ℝ) / 9) * ((9 : ℝ) / 4) = 1 by norm_num, Real.rpow_one] at hpow
    linarith
  refine ⟨fun W C t => ?_, fun n _hn => ?_⟩
  · have hrate := cutTime_sub_le_step_rate W C (by simp : 2 ≤ Fintype.card Bool) (Nat.le_succ t)
    have h1 : cutTime W C (t + 1) - cutTime W C t ≤ 1 := by
      have hlog : Real.logb 2 (Fintype.card Bool : ℝ) = 1 := by
        simp [Fintype.card_bool]
      rw [hlog] at hrate
      push_cast at hrate
      linarith
    exact ⟨h1, fun Re hRe => lt_of_le_of_lt h1 (h128_gt Re hRe)⟩
  · obtain ⟨r⟩ := commutator_linearContains_matMul (K := ℝ) (le_refl (2 * n))
    refine ⟨⟨r⟩, separatedRank_le_card_of_linearContains r (commutatorNaiveAlg ℝ (2 * n)),
      ⟨fun _ => (), fun _ => Finset.mem_singleton_self ()⟩,
      Finset.card_singleton (), fun Re hRe => ?_⟩
    have hRe1 : (128 : ℝ) ^ ((4 : ℝ) / 9) < Re := lt_of_le_of_lt (le_max_left _ _) hRe
    have hRe2 : (1 / ω.c) ^ ((4 : ℝ) / 9) < Re := lt_of_le_of_lt (le_max_right _ _) hRe
    have hbase : 0 < 1 / ω.c := one_div_pos.mpr ω.hc
    have hpow2 := Real.rpow_lt_rpow (Real.rpow_pos_of_pos hbase _).le hRe2
      (by norm_num : (0 : ℝ) < 9 / 4)
    rw [← Real.rpow_mul hbase.le, show ((4 : ℝ) / 9) * ((9 : ℝ) / 4) = 1 by norm_num,
      Real.rpow_one] at hpow2
    have hmul2 : (1 : ℝ) < ω.c * Re ^ ((9 : ℝ) / 4) := by
      have h := mul_lt_mul_of_pos_left hpow2 ω.hc
      have heq : ω.c * (1 / ω.c) = 1 := by field_simp [ω.hc.ne']
      rwa [heq] at h
    rw [Finset.card_singleton, Nat.cast_one]
    exact ⟨h128_gt Re hRe1, hmul2⟩

/-- **Countermodel (e) — Native blanks available (dropping recording-requires-erasure) ⇒
zero heat with arbitrarily many nonzero records:**
Drop `no_native_blank` / `RecordRequiresErasure`: when `m` distinct binary cells start in a
deterministic native blank `pointMass blank` (zero initial mutual information by
`RecordRequiresErasure.constant_initial_record_zero_cost`), `RecordRequiresErasure.write_free_only_onto_blank`
yields a valid `Landauer.ThermodynamicProcess` writing all `m` clean binary records at **`heat = 0`**.
Even when `m > bhBits pc M_bh` and `m ≥ (1/128) Re^(9/4)`, both the `Re^(9/4)` heat floor and
the Bekenstein–Hawking horizon heat exceedance fail completely. -/
theorem countermodel_e_native_blanks_zero_heat {Src : Type*} [Fintype Src]
    (pc : PhysicalConstants) {M_bh : ℝ} (hM_bh : 0 < M_bh) (m : ℕ)
    (p : Landauer.ProbDist Src) (read : Src → (Fin m → Bool))
    (blank : Fin m → Bool) :
    let bath := hawkingBath pc M_bh hM_bh
    let qBlank : Landauer.ProbDist (Fin m → Bool) := Landauer.ProbDist.pointMass blank
    FeedbackBound.mutualInfo (FeedbackBound.codeReadoutJoint p (fun _ => blank)) = 0 ∧
    ∃ w : Landauer.ThermodynamicProcess (Ω := Src × (Fin m → Bool)) bath,
      w.initial = p.prod qBlank ∧
      w.final = FeedbackBound.codeReadoutJoint p read ∧
      w.heat = 0 ∧
      w.heat < massEnergy pc M_bh / 2 ∧
      ∀ Re : ℝ, 0 < Re →
        w.heat < (1 / 128 : ℝ) * (bath.kT * Real.log 2) * Re ^ ((9 : ℝ) / 4) := by
  intro bath qBlank
  have hMI0 : FeedbackBound.mutualInfo (FeedbackBound.codeReadoutJoint p (fun _ => blank)) = 0 :=
    (constant_initial_record_zero_cost p blank).2.2
  have hEx := (write_free_only_onto_blank bath p qBlank read).2.1.mpr ⟨blank, rfl⟩
  obtain ⟨w, hInit, hFinal, hZero⟩ := hEx
  have hEpos : 0 < massEnergy pc M_bh / 2 := by
    unfold massEnergy
    have hc := pc.hc
    positivity
  have hlandPos : 0 < bath.kT * Real.log 2 := mul_pos bath.kT_pos (Real.log_pos one_lt_two)
  refine ⟨hMI0, w, hInit, hFinal, hZero, by linarith, fun Re hRe => ?_⟩
  rw [hZero]
  positivity

end

end Unification.Interlock

-- Axiom audit for every theorem in Unification.Interlock
#print axioms Unification.Interlock.linearisedSpread_scale
#print axioms Unification.Interlock.instabilityBits_scale
#print axioms Unification.Interlock.maintenanceHeat_scale
#print axioms Unification.Interlock.ledger_effectivePotential_derivs_scaled
#print axioms Unification.Interlock.ledger_maintenance_bounded_iff_d3
#print axioms Unification.Interlock.DimFlowRecorder.k41_channel_lower
#print axioms Unification.Interlock.tickCells_card
#print axioms Unification.Interlock.cutTime_increment_eq_log_card
#print axioms Unification.Interlock.cutTime_increment_eq_tickCells_card
#print axioms Unification.Interlock.simCutRegistrar_recordHeat_le_totalHeat
#print axioms Unification.Interlock.horizonInterlockThreshold_pos
#print axioms Unification.Interlock.gt_horizonInterlockThreshold_implies
#print axioms Unification.Interlock.cut_clock_interlock
#print axioms Unification.Interlock.cut_clock_interlock_advance_ge
#print axioms Unification.Interlock.cut_clock_interlock_exceeds_horizon
#print axioms Unification.Interlock.cut_clock_omega_nine_fourths_iff
#print axioms Unification.Interlock.countermodel_a_no_finite_record_cap
#print axioms Unification.Interlock.countermodel_b_blank_reuse_beats_nine_fourths
#print axioms Unification.Interlock.countermodel_c_dim_ne_three
#print axioms Unification.Interlock.countermodel_d_no_premise_p_burgers_collapse
#print axioms Unification.Interlock.countermodel_e_native_blanks_zero_heat
