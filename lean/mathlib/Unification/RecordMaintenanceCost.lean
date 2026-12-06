import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Int.Interval
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Unification.Polya
import Unification.RecordPrice
import Unification.RecordStabilityD3
import Unification.TimeFromReversibleWhole

/-!
# Record Maintenance Cost and Spatial Dimension `d = 3`

This module combines Pólya recurrence (`Unification.Polya`) and Ehrenfest/Green's-function orbital
stability (`Unification.RecordStabilityD3`) in a shared thermodynamic currency (`k_B T ln 2`):
`maintenanceBits` sums the expected bit erasures from (i) diffusive overwrites (`overwriteBits`)
and (ii) radial phase-space spreading refreshes (`instabilityBits`), with Landauer heat floor
`maintenanceHeat = k_B T ln 2 · maintenanceBits`.

## Honest scope, additive-channel structure, and CONJECTURE status

1. **Additive two-channel structure (no hidden claim of non-conjunctive coupling):**
   Because `overwriteBits ≥ 0` (driven by the combinatorial simple random walk `Polya.returnProb d`
   on `ℤ^d`) and `instabilityBits ≥ 0` (driven by linearised radial dynamics around a circular
   equilibrium of `vEffGreen L d`) are two independent nonnegative channels,
   `BddAbove (overwriteBits + instabilityBits)` is algebraically equivalent to
   `BddAbove overwriteBits ∧ BddAbove instabilityBits` (`bddAbove_range_add_iff_of_nonneg`).
   This module expresses both constraints in one shared Landauer-heat unit (`k_B T ln 2`) and
   justifies each term's Landauer lower bound (`expectedOverwriteHeat_ge_landauer`,
   `instabilityBits_landauer_bound`, `maintenanceHeat_le_overwrite_plus_refresh_heat`); it does
   **not** claim a nonlinear cross-term coupling random-walk returns to central-force potentials.
2. **Physical nonnegative radii (`r ≥ 0`):**
   `instabilityCells` clamps the evolved radial interval `[r₀ - W/2, r₀ + W/2]` to `[0, ∞)`, i.e.
   `[max 0 (r₀ - W/2), max 0 (r₀ + W/2)]`, so negative radii `r < 0` are never counted.
3. **True `d = 1, 2` radial Green's potentials (`vEffGreen`):**
   The primary `d = 3` theorems use `RecordStabilityD3.vEffGreen L d` (`r` in 1D, `log r` in 2D,
   `-r^(2 - d)` in `d ≥ 3`), where `d = 2` genuinely admits a stable circular orbit at `r₀ = L`
   and is excluded by Pólya recurrence (`Polya.returnProb 2`), not by orbital instability.
4. **Honest `d = 4, Δv = 0` boundary:**
   At `d = 4` with `L² = 2`, `vEffGreen L 4 ≡ 0` (`s = 0`). With nonzero velocity spread `Δv > 0`,
   ballistic drift drives `instabilityBits(t) → +∞` logarithmically; with `Δv = 0`, `instabilityBits`
   is constant and the `d = 3` biconditional is **false** at `d = 4, L = √2`
   (`countermodel_d4_zero_vel_spread`). The exact `Δv = 0` characterization is
   `d = 3 ∨ (d = 4 ∧ L² = 2)` (`record_maintenance_polya_green_zero_dv_iff`).
5. **CONJECTURE (physical identification, whole-to-record framing):**
   Spatial dimension `d` belongs to the record, not to the whole. Identifying `Polya.returnProb d`
   with overwrite disturbances on a physical record cell, and identifying linearised radial
   stability of `vEffGreen L d` with persistence of a bound physical record, is a **CONJECTURE**.

## Main results

1. **L1 — Overwrite cost (`Unification.Polya` + `RecordPrice`):**
   - `expectedRewrites_polya_eq_expectedVisits`: `expectedRewrites (Polya.returnProb d) N = Polya.expectedVisits d N`.
   - `L1_polya_overwrite_heat_bounded_iff`: with **zero** assumed `n^(-d/2)` asymptotic, bounded
     expected overwrite heat under `Polya.returnProb d` holds **iff** `Summable (Polya.returnProb d)`
     **iff** `3 ≤ d`.
   - Parametric local-CLT forms (`L1_overwrite_heat_bounded_iff`, `overwriteBits_bounded_iff_dim_gt_two`)
     are retained for general sequences `p`.
2. **L2 — Instability cost (true Green's potential + physical nonnegative radii + Landauer refresh):**
   - `instabilityCells_only_nonneg_cells` and `instabilityCells_eq_image_inter_Ici`: only nonnegative
     radial cells `k ≥ 0` are counted.
   - `instabilityBits_landauer_bound` (via `refresh_bits_landauer_bound`): any `Landauer.ThermodynamicProcess`
     compressing the uniform distribution over the covered positive-radius cells pays at least
     `k_B T ln 2 · instabilityBits`.
   - `L2_green_instability_bounded_iff`: for all integer `d ≥ 1` and `L, m, δ₀, Δv, ε, dt > 0`,
     bounded `instabilityBits` at a circular equilibrium of `vEffGreen L d` holds **iff** `d < 4`.
3. **L3 — Unique dimension `d = 3` and honest `Δv = 0` / registrar boundaries:**
   - `record_maintenance_polya_green_bounded_iff_d3` (and `_ofPhysicalRecord_iff_d3` via
     `CleanOverwriteHypothesis.ofPhysicalRecord`): using `Polya.returnProb d` and `vEffGreen L d`
     with `Δv > 0`, bounded `maintenanceHeat` holds **iff** `d = 3`.
   - `countermodel_d4_zero_vel_spread` & `record_maintenance_polya_green_zero_dv_iff`: exact
     treatment of `Δv = 0`.
   - `record_maintenance_registrar_heat_bounded_imp_d3`: non-circular one-way Landauer lower bound
     (no assumed `totalHeat ≤ C · maintenanceHeat` upper sandwich).
   - `record_maintenance_bounded_iff_d3`: legacy parametric local-CLT / `vEff` form retained for
     downstream compatibility (`Interlock`, `PolyaReturns`, `ResetFromCollisions`).
-/

namespace Unification.RecordMaintenanceCost

open Finset Filter Topology
open scoped Asymptotics
open Unification.RecordStabilityD3

noncomputable section

/-! ## Part 1: Single Maintenance Quantity (`maintenanceBits` and `maintenanceHeat`) -/

/-- Expected number of disturbance returns (rewrites) up to discrete horizon `N`,
defined as the cumulative sum `∑_{n ≤ N} p n = ∑ n ∈ Finset.range (N + 1), p n`. -/
def expectedRewrites (p : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range (N + 1), p n

/-- `expectedRewrites p N` equals the sum over `Finset.Iic N` (`{n : ℕ | n ≤ N}`). -/
theorem expectedRewrites_eq_sum_Iic (p : ℕ → ℝ) (N : ℕ) :
    expectedRewrites p N = ∑ n ∈ Finset.Iic N, p n := by
  unfold expectedRewrites
  rw [Nat.range_succ_eq_Iic]

/-- Expected rewrites are nonnegative when return probabilities are nonnegative. -/
theorem expectedRewrites_nonneg {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n) (N : ℕ) :
    0 ≤ expectedRewrites p N :=
  Finset.sum_nonneg fun n _ => hp n

/-- Expected rewrites are monotone nondecreasing in the horizon `N`. -/
theorem expectedRewrites_mono {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n) :
    Monotone (expectedRewrites p) := by
  intro M N hMN
  unfold expectedRewrites
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.succ_le_succ hMN)) fun n _ _ => hp n

/-- Expected bit erasures from clean overwrites up to horizon `N`, when each rewrite erases
`bitsPerRewrite` bits. -/
def overwriteBits (p : ℕ → ℝ) (bitsPerRewrite : ℝ) (N : ℕ) : ℝ :=
  bitsPerRewrite * expectedRewrites p N

/-- Overwrite bits are nonnegative when `bitsPerRewrite ≥ 0` and return probabilities are
nonnegative. -/
theorem overwriteBits_nonneg {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n) {b : ℝ} (hb : 0 ≤ b) (N : ℕ) :
    0 ≤ overwriteBits p b N :=
  mul_nonneg hb (expectedRewrites_nonneg hp N)

/-- Quantizer of a finite-resolution cut of cell width `ε > 0`, mapping coordinate `x : ℝ`
to its integer resolution cell `⌊x / ε⌋`. -/
def resolutionCell (ε x : ℝ) : ℤ :=
  ⌊x / ε⌋

/-- Finite set of integer resolution cells of width `ε` spanned between `a` and `b`:
`Finset.Icc ⌊a / ε⌋ ⌊b / ε⌋`. Proved equal to `resolutionCell ε '' Set.Icc a b` for `a ≤ b`,
`0 < ε` in `coveredCellFinset_eq_image`. -/
def coveredCellFinset (a b ε : ℝ) : Finset ℤ :=
  Finset.Icc ⌊a / ε⌋ ⌊b / ε⌋

/-- Number of distinct width-`ε` resolution cells covered by the interval `[a, b]`. -/
def coveredCellCount (a b ε : ℝ) : ℕ :=
  (coveredCellFinset a b ε).card

/-- Exponential instability (Lyapunov) rate `λ = √(max(0, -s / m))` at a critical point of
second derivative `s = V_eff''(r₀)` for mass `m > 0`. Equals `√(-s / m) > 0` for `s < 0` and
`0` for `s ≥ 0`. -/
def instabilityRate (s m : ℝ) : ℝ :=
  Real.sqrt (max 0 (-s / m))

/-- Exact solution `u(t)` to the linearised radial equation `u''(t) = -(s / m) u(t)` around a
critical radius `r₀` (`s = V_eff''(r₀)`, mass `m > 0`) with initial displacement `u(0) = u₀` and
initial radial velocity `u'(0) = v₀`:
- `s > 0`: harmonic oscillation `u₀ cos(ω t) + (v₀ / ω) sin(ω t)`, `ω = √(s / m)`;
- `s = 0`: ballistic drift `u₀ + v₀ t`;
- `s < 0`: hyperbolic saddle separation `u₀ cosh(λ t) + (v₀ / λ) sinh(λ t)`, `λ = √(-s / m)`. -/
def linearisedSol (s m u₀ v₀ t : ℝ) : ℝ :=
  if 0 < s then
    let ω := Real.sqrt (s / m)
    u₀ * Real.cos (ω * t) + (v₀ / ω) * Real.sin (ω * t)
  else if s = 0 then
    u₀ + v₀ * t
  else
    let lam := Real.sqrt (-s / m)
    u₀ * Real.cosh (lam * t) + (v₀ / lam) * Real.sinh (lam * t)

/-- Exact radial width of the evolved phase-space uncertainty box
`(u₀, v₀) ∈ [-δ₀/2, δ₀/2] × [-Δv/2, Δv/2]` at time `t ≥ 0` under `linearisedSol s m`. -/
def linearisedSpread (s m δ₀ Δv t : ℝ) : ℝ :=
  if 0 < s then
    let ω := Real.sqrt (s / m)
    δ₀ * |Real.cos (ω * t)| + (Δv / ω) * |Real.sin (ω * t)|
  else if s = 0 then
    δ₀ + Δv * t
  else
    let lam := Real.sqrt (-s / m)
    δ₀ * Real.cosh (lam * t) + (Δv / lam) * Real.sinh (lam * t)

/-- Number of width-`ε` resolution cells covered at time `t` by the physical nonnegative radial
interval `[r₀ - W(t)/2, r₀ + W(t)/2] ∩ [0, ∞) = [max 0 (r₀ - W(t)/2), max 0 (r₀ + W(t)/2)]`,
where `W(t) = linearisedSpread s m δ₀ Δv t`. Clamping to `[0, ∞)` ensures negative radii `r < 0`
are never counted. -/
def instabilityCells (r₀ s m δ₀ Δv ε t : ℝ) : ℕ :=
  let W := linearisedSpread s m δ₀ Δv t
  coveredCellCount (max 0 (r₀ - W / 2)) (max 0 (r₀ + W / 2)) ε

/-- Minimum bits refreshed by time `t` for a width-`ε` cut to distinguish which of the
`instabilityCells r₀ s m δ₀ Δv ε t` evolved resolution cells the record occupies. -/
def instabilityBits (r₀ s m δ₀ Δv ε t : ℝ) : ℝ :=
  Real.logb 2 (instabilityCells r₀ s m δ₀ Δv ε t : ℝ)

/-- **Single unified maintenance quantity (`maintenanceBits`):**
Expected total bit erasures needed by a finite-resolution cut to maintain one record over
discrete horizon `N` (physical time `t = N · dt`), summing:
1. `overwriteBits p bitsPerRewrite N`: expected erasures from clean overwrites on disturbance
   returns (`p n`, `n ≤ N`), and
2. `instabilityBits r₀ s m δ₀ Δv ε (N · dt)`: bits refreshed to keep the record within resolution
   width `ε` against linearised radial dynamics around `(r₀, s = V_eff''(r₀))`. -/
def maintenanceBits (p : ℕ → ℝ) (bitsPerRewrite r₀ s m δ₀ Δv ε dt : ℝ) (N : ℕ) : ℝ :=
  overwriteBits p bitsPerRewrite N + instabilityBits r₀ s m δ₀ Δv ε ((N : ℝ) * dt)

/-- **Landauer minimum maintenance heat (`maintenanceHeat`):**
Minimum heat `k_B T ln 2 · maintenanceBits` required by Landauer's principle (`RecordPrice`)
to maintain one record up to horizon `N` against a thermal bath `bath`. -/
def maintenanceHeat (bath : Landauer.ThermalBath)
    (p : ℕ → ℝ) (bitsPerRewrite r₀ s m δ₀ Δv ε dt : ℝ) (N : ℕ) : ℝ :=
  bath.kT * Real.log 2 * maintenanceBits p bitsPerRewrite r₀ s m δ₀ Δv ε dt N

/-! ## Part 2: L1 — Overwrite Cost from Disturbance Returns (Pólya + `RecordPrice`) -/

/-- For a nonnegative sequence `p : ℕ → ℝ`, `Summable p` holds if and only if the cumulative
expected rewrite sums `expectedRewrites p N = ∑_{n ≤ N} p n` are bounded above. -/
theorem summable_iff_bddAbove_expectedRewrites {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n) :
    Summable p ↔ BddAbove (Set.range (expectedRewrites p)) := by
  constructor
  · intro hsum
    refine ⟨∑' n, p n, ?_⟩
    rintro _ ⟨N, rfl⟩
    unfold expectedRewrites
    exact hsum.sum_le_tsum (Finset.range (N + 1)) fun n _ => hp n
  · rintro ⟨B, hB⟩
    refine summable_of_sum_range_le hp (c := B) fun N => ?_
    calc
      ∑ n ∈ Finset.range N, p n
        ≤ ∑ n ∈ Finset.range (N + 1), p n :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ N))
            fun n _ _ => hp n
      _ = expectedRewrites p N := rfl
      _ ≤ B := hB ⟨N, rfl⟩

/-- Explicit hypothesis for clean-overwrite thermodynamics of a record cell coupled to `bath`
(citing `Unification.RecordPrice`):
- each clean overwrite erases at least `1` bit (`1 ≤ bitsPerRewrite`), and
- each clean overwrite dissipates at least `k_B T ln 2 · bitsPerRewrite` of heat
  (`landauer_cost`), as proved for finite-memory registrars in
  `RecordPrice.FiniteRegistrarRun.totalHeat_ge_erasedBits`. -/
structure CleanOverwriteHypothesis (bath : Landauer.ThermalBath) where
  /-- Bits of Shannon information erased by one clean overwrite of the record cell. -/
  bitsPerRewrite : ℝ
  /-- Explicit clean-overwrite hypothesis: each overwrite erases at least `1` bit. -/
  one_le_bits : 1 ≤ bitsPerRewrite
  /-- Heat dissipated per clean overwrite of the record cell. -/
  heatPerRewrite : ℝ
  /-- Landauer lower bound per clean overwrite (`RecordPrice.FiniteRegistrarRun.totalHeat_ge_erasedBits`). -/
  landauer_cost : bath.kT * Real.log 2 * bitsPerRewrite ≤ heatPerRewrite

/-- Constructive realization of `CleanOverwriteHypothesis` from any `RecordPrice.PhysicalRecord`
satisfying `UniformCellReset`: the `≥ 1` bit erasure and Landauer heat floor are proved directly
from `RecordPrice.steady_registrar_heat` and `RecordPrice.FiniteRegistrarRun.totalHeat_ge_erasedBits`. -/
def CleanOverwriteHypothesis.ofPhysicalRecord {Mem : Type*} [DecidableEq Mem] [Fintype Mem]
    {bath : Landauer.ThermalBath} (rec : RecordPrice.PhysicalRecord Mem bath)
    (hUniform : rec.run.UniformCellReset) : CleanOverwriteHypothesis bath where
  bitsPerRewrite := rec.run.erasedBits
  one_le_bits := by
    have hbits := (RecordPrice.steady_registrar_heat rec.run rfl rfl rec.steady hUniform).2.2.1
    rw [hbits]
    exact_mod_cast rec.fresh_write
  heatPerRewrite := rec.run.totalHeat
  landauer_cost := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using rec.run.totalHeat_ge_erasedBits

/-- Under `CleanOverwriteHypothesis`, every clean overwrite costs at least `k_B T ln 2`. -/
theorem CleanOverwriteHypothesis.heatPerRewrite_ge_landauer {bath : Landauer.ThermalBath}
    (h : CleanOverwriteHypothesis bath) :
    bath.kT * Real.log 2 ≤ h.heatPerRewrite := by
  have hbit : 0 < bath.kT * Real.log 2 := mul_pos bath.kT_pos (Real.log_pos one_lt_two)
  calc
    bath.kT * Real.log 2 = bath.kT * Real.log 2 * 1 := (mul_one _).symm
    _ ≤ bath.kT * Real.log 2 * h.bitsPerRewrite :=
        mul_le_mul_of_nonneg_left h.one_le_bits hbit.le
    _ ≤ h.heatPerRewrite := h.landauer_cost

/-- Per-rewrite heat is strictly positive under `CleanOverwriteHypothesis`. -/
theorem CleanOverwriteHypothesis.heatPerRewrite_pos {bath : Landauer.ThermalBath}
    (h : CleanOverwriteHypothesis bath) :
    0 < h.heatPerRewrite :=
  lt_of_lt_of_le (mul_pos bath.kT_pos (Real.log_pos one_lt_two)) h.heatPerRewrite_ge_landauer

/-- Expected cumulative overwrite heat up to horizon `N` for disturbance return probabilities
`p : ℕ → ℝ` under a clean-overwrite specification `h`. -/
def expectedOverwriteHeat {bath : Landauer.ThermalBath}
    (h : CleanOverwriteHypothesis bath) (p : ℕ → ℝ) (N : ℕ) : ℝ :=
  h.heatPerRewrite * expectedRewrites p N

/-- Scaling a real sequence by a strictly positive constant preserves `BddAbove (Set.range ·)`. -/
theorem bddAbove_range_const_mul_iff {c : ℝ} (hc : 0 < c) (f : ℕ → ℝ) :
    BddAbove (Set.range (fun N => c * f N)) ↔ BddAbove (Set.range f) := by
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨B / c, ?_⟩
    rintro _ ⟨N, rfl⟩
    rw [le_div_iff₀' hc]
    exact hB ⟨N, rfl⟩
  · rintro ⟨B, hB⟩
    refine ⟨c * B, ?_⟩
    rintro _ ⟨N, rfl⟩
    exact mul_le_mul_of_nonneg_left (hB ⟨N, rfl⟩) hc.le

/-- Expected overwrite heat is bounded below by both `k_B T ln 2 · overwriteBits` and
`k_B T ln 2 · expectedRewrites`. -/
theorem expectedOverwriteHeat_ge_landauer {bath : Landauer.ThermalBath}
    (h : CleanOverwriteHypothesis bath) {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n) (N : ℕ) :
    bath.kT * Real.log 2 * overwriteBits p h.bitsPerRewrite N ≤ expectedOverwriteHeat h p N ∧
    bath.kT * Real.log 2 * expectedRewrites p N ≤ expectedOverwriteHeat h p N := by
  have hrew : 0 ≤ expectedRewrites p N := expectedRewrites_nonneg hp N
  refine ⟨?_, mul_le_mul_of_nonneg_right h.heatPerRewrite_ge_landauer hrew⟩
  unfold overwriteBits expectedOverwriteHeat
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right h.landauer_cost hrew

/-- **L1 (Overwrite maintenance heat iff `Summable p` iff `d > 2`):**
For a record cell rewritten on each return of a disturbance with nonnegative return probabilities
`p n` obeying the local-CLT asymptotic `c₁ n^(-d/2) ≤ p n ≤ c₂ n^(-d/2)` eventually (`c₁, c₂ > 0`),
under `CleanOverwriteHypothesis` (each clean overwrite erases `≥ 1` bit and costs `≥ k_B T ln 2`):
1. expected overwrite heat up to `N` is bounded as `N → ∞` iff `Summable p`,
2. `Summable p` iff `2 < d` (reusing `RecordStabilityD3.transience_iff`),
3. hence expected overwrite heat is bounded as `N → ∞` iff `2 < d`, and equivalently
   `overwriteBits` is bounded iff `2 < d`. -/
theorem L1_overwrite_heat_bounded_iff {bath : Landauer.ThermalBath}
    (h : CleanOverwriteHypothesis bath) {d c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    {p : ℕ → ℝ} (hp_nonneg : ∀ n, 0 ≤ p n)
    (hp : ∀ᶠ n : ℕ in atTop,
      c₁ * (n : ℝ) ^ (-(d / 2)) ≤ p n ∧ p n ≤ c₂ * (n : ℝ) ^ (-(d / 2))) :
    (BddAbove (Set.range (expectedOverwriteHeat h p)) ↔ Summable p) ∧
    (Summable p ↔ 2 < d) ∧
    (BddAbove (Set.range (expectedOverwriteHeat h p)) ↔ 2 < d) ∧
    (BddAbove (Set.range (overwriteBits p h.bitsPerRewrite)) ↔ 2 < d) := by
  have h1 : BddAbove (Set.range (expectedOverwriteHeat h p)) ↔ Summable p := by
    unfold expectedOverwriteHeat
    rw [bddAbove_range_const_mul_iff h.heatPerRewrite_pos,
      summable_iff_bddAbove_expectedRewrites hp_nonneg]
  have h2 : Summable p ↔ 2 < d := transience_iff hc₁ hc₂ hp
  have hbits_pos : 0 < h.bitsPerRewrite := lt_of_lt_of_le zero_lt_one h.one_le_bits
  have h4 : BddAbove (Set.range (overwriteBits p h.bitsPerRewrite)) ↔ 2 < d := by
    unfold overwriteBits
    rw [bddAbove_range_const_mul_iff hbits_pos,
      ← summable_iff_bddAbove_expectedRewrites hp_nonneg]
    exact h2
  exact ⟨h1, h2, h1.trans h2, h4⟩

/-- For the combinatorial simple random walk on `ℤ^d` (`Unification.Polya.returnProb d`),
`expectedRewrites` equals `Polya.expectedVisits d N` identically. -/
theorem expectedRewrites_polya_eq_expectedVisits (d N : ℕ) :
    expectedRewrites (Polya.returnProb d) N = Polya.expectedVisits d N :=
  (Polya.expectedVisits_eq_sum_returnProb d N).symm

/-- **L1 (Discharged Pólya overwrite heat iff `3 ≤ d`, zero assumed `n^(-d/2)` asymptotic):**
For the combinatorial simple random walk `Polya.returnProb d` on `ℤ^d` (`Unification.Polya`),
under `CleanOverwriteHypothesis`:
1. expected overwrite heat up to `N` is bounded iff `Summable (Polya.returnProb d)`,
2. `Summable (Polya.returnProb d)` iff `3 ≤ d` (`RecordStabilityD3.transient_iff_polya`),
3. expected overwrite heat is bounded iff `3 ≤ d`, and
4. `overwriteBits (Polya.returnProb d) h.bitsPerRewrite` is bounded iff `3 ≤ d`. -/
theorem L1_polya_overwrite_heat_bounded_iff {d : ℕ} {bath : Landauer.ThermalBath}
    (h : CleanOverwriteHypothesis bath) :
    (BddAbove (Set.range (expectedOverwriteHeat h (Polya.returnProb d))) ↔
      Summable (Polya.returnProb d)) ∧
    (Summable (Polya.returnProb d) ↔ 3 ≤ d) ∧
    (BddAbove (Set.range (expectedOverwriteHeat h (Polya.returnProb d))) ↔ 3 ≤ d) ∧
    (BddAbove (Set.range (overwriteBits (Polya.returnProb d) h.bitsPerRewrite)) ↔ 3 ≤ d) := by
  have h1 : BddAbove (Set.range (expectedOverwriteHeat h (Polya.returnProb d))) ↔
      Summable (Polya.returnProb d) := by
    unfold expectedOverwriteHeat
    rw [bddAbove_range_const_mul_iff h.heatPerRewrite_pos,
      summable_iff_bddAbove_expectedRewrites (Polya.returnProb_nonneg d)]
  have h2 : Summable (Polya.returnProb d) ↔ 3 ≤ d := by
    rw [← transient_iff_polya d, transient]
    omega
  have hbits_pos : 0 < h.bitsPerRewrite := lt_of_lt_of_le zero_lt_one h.one_le_bits
  have h4 : BddAbove (Set.range (overwriteBits (Polya.returnProb d) h.bitsPerRewrite)) ↔ 3 ≤ d := by
    unfold overwriteBits
    rw [bddAbove_range_const_mul_iff hbits_pos,
      ← summable_iff_bddAbove_expectedRewrites (Polya.returnProb_nonneg d)]
    exact h2
  exact ⟨h1, h2, h1.trans h2, h4⟩

/-- Direct corollary of `L1_polya_overwrite_heat_bounded_iff` for `overwriteBits` with `1 ≤ b`. -/
theorem overwriteBits_polya_bounded_iff {d : ℕ} {b : ℝ} (hb : 1 ≤ b) :
    BddAbove (Set.range (overwriteBits (Polya.returnProb d) b)) ↔ 3 ≤ d := by
  have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one hb
  unfold overwriteBits
  rw [bddAbove_range_const_mul_iff hb_pos,
    ← summable_iff_bddAbove_expectedRewrites (Polya.returnProb_nonneg d),
    ← transient_iff_polya d, transient]
  omega

/-- Direct corollary of L1 for the `overwriteBits` component of `maintenanceBits`. -/
theorem overwriteBits_bounded_iff_dim_gt_two {b d c₁ c₂ : ℝ} (hb : 1 ≤ b)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) {p : ℕ → ℝ} (hp_nonneg : ∀ n, 0 ≤ p n)
    (hp : ∀ᶠ n : ℕ in atTop,
      c₁ * (n : ℝ) ^ (-(d / 2)) ≤ p n ∧ p n ≤ c₂ * (n : ℝ) ^ (-(d / 2))) :
    BddAbove (Set.range (overwriteBits p b)) ↔ 2 < d := by
  have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one hb
  unfold overwriteBits
  rw [bddAbove_range_const_mul_iff hb_pos, ← summable_iff_bddAbove_expectedRewrites hp_nonneg]
  exact transience_iff hc₁ hc₂ hp

/-- Asymptotic-equivalence variant of L1 (`p n ~ c · n^(-d/2)`), reusing
`RecordStabilityD3.transience_iff_isEquivalent`. -/
theorem L1_overwrite_heat_bounded_iff_isEquivalent {bath : Landauer.ThermalBath}
    (h : CleanOverwriteHypothesis bath) {d c : ℝ} (hc : 0 < c)
    {p : ℕ → ℝ} (hp_nonneg : ∀ n, 0 ≤ p n)
    (hp : p ~[atTop] fun n : ℕ => c * (n : ℝ) ^ (-(d / 2))) :
    BddAbove (Set.range (expectedOverwriteHeat h p)) ↔ 2 < d := by
  unfold expectedOverwriteHeat
  rw [bddAbove_range_const_mul_iff h.heatPerRewrite_pos,
    ← summable_iff_bddAbove_expectedRewrites hp_nonneg]
  exact transience_iff_isEquivalent hc hp

/-- Finite-memory registrar backing for L1: any family `runs : ℕ → RecordPrice.FiniteRegistrarRun`
whose erased bits cover `overwriteBits p b N` (`1 ≤ b`) dissipates at least
`k_B T ln 2 · overwriteBits p b N` of heat (via `TimeFromReversibleWhole.landauer_of_merged_bits`),
so bounded total registrar heat forces `d > 2`. -/
theorem registrar_overwrite_heat_bounded_imp_dim_gt_two
    {Cell : Type*} [DecidableEq Cell] [Fintype Cell] {bath : Landauer.ThermalBath}
    (runs : ℕ → RecordPrice.FiniteRegistrarRun Cell bath)
    {b d c₁ c₂ : ℝ} (hb : 1 ≤ b) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    {p : ℕ → ℝ} (hp_nonneg : ∀ n, 0 ≤ p n)
    (hp : ∀ᶠ n : ℕ in atTop,
      c₁ * (n : ℝ) ^ (-(d / 2)) ≤ p n ∧ p n ≤ c₂ * (n : ℝ) ^ (-(d / 2)))
    (hBridge : ∀ N : ℕ, overwriteBits p b N ≤ (runs N).erasedBits)
    (hBdd : BddAbove (Set.range (fun N => (runs N).totalHeat))) :
    2 < d := by
  have hbit : 0 < bath.kT * Real.log 2 := mul_pos bath.kT_pos (Real.log_pos one_lt_two)
  rcases hBdd with ⟨Q, hQ⟩
  have hOvBdd : BddAbove (Set.range (overwriteBits p b)) := by
    refine ⟨Q / (bath.kT * Real.log 2), ?_⟩
    rintro _ ⟨N, rfl⟩
    rw [le_div_iff₀' hbit]
    exact (TimeFromReversibleWhole.landauer_of_merged_bits (runs N) (hBridge N)).2.trans
      (hQ ⟨N, rfl⟩)
  exact (overwriteBits_bounded_iff_dim_gt_two hb hc₁ hc₂ hp_nonneg hp).mp hOvBdd

/-! ## Part 3: L2 — Instability Cost from Curvature, Linearised Dynamics, and Resolution Counting -/

/-! ### 3a. Resolution-cell counting and Landauer refresh cost -/

/-- Exact image characterization: for `a ≤ b` and `ε > 0`, the set of integer resolution cells
`resolutionCell ε x = ⌊x / ε⌋` attained by points `x ∈ [a, b]` is exactly
`coveredCellFinset a b ε = Finset.Icc ⌊a / ε⌋ ⌊b / ε⌋`. -/
theorem coveredCellFinset_eq_image {a b ε : ℝ} (hab : a ≤ b) (hε : 0 < ε) :
    ((coveredCellFinset a b ε : Finset ℤ) : Set ℤ) = resolutionCell ε '' Set.Icc a b := by
  ext k
  simp only [coveredCellFinset, Finset.coe_Icc, Set.mem_Icc, Set.mem_image, resolutionCell]
  constructor
  · rintro ⟨hk_lo, hk_hi⟩
    by_cases heq : k = ⌊a / ε⌋
    · exact ⟨a, ⟨le_rfl, hab⟩, heq.symm⟩
    · have hk_gt : ⌊a / ε⌋ < k := lt_of_le_of_ne hk_lo (Ne.symm heq)
      have ha_lt : a / ε < (k : ℝ) := by
        have hlt1 : a / ε < (⌊a / ε⌋ : ℝ) + 1 := Int.lt_floor_add_one (a / ε)
        have hk1 : (⌊a / ε⌋ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (Int.add_one_le_iff.mpr hk_gt)
        linarith
      have hb_ge : (k : ℝ) ≤ b / ε :=
        le_trans (by exact_mod_cast hk_hi) (Int.floor_le (b / ε))
      refine ⟨(k : ℝ) * ε, ⟨?_, ?_⟩, ?_⟩
      · exact ((div_lt_iff₀ hε).mp ha_lt).le
      · exact (le_div_iff₀ hε).mp hb_ge
      · rw [mul_div_cancel_right₀ _ hε.ne', Int.floor_intCast]
  · rintro ⟨x, ⟨hax, hxb⟩, rfl⟩
    exact ⟨Int.floor_mono (div_le_div_of_nonneg_right hax hε.le),
      Int.floor_mono (div_le_div_of_nonneg_right hxb hε.le)⟩

/-- Exact cardinality formula and two-sided width bounds for the number of width-`ε` resolution
cells covered by `[a, b]` (`a ≤ b`, `0 < ε`):
1. `1 ≤ coveredCellCount a b ε` (at least one cell is covered),
2. `(b - a) / ε < (coveredCellCount a b ε : ℝ)` (strictly more than `width / ε` cells),
3. `(coveredCellCount a b ε : ℝ) < (b - a) / ε + 2` (at most `width / ε + 2` cells). -/
theorem coveredCellCount_bounds {a b ε : ℝ} (hab : a ≤ b) (hε : 0 < ε) :
    1 ≤ coveredCellCount a b ε ∧
    (b - a) / ε < (coveredCellCount a b ε : ℝ) ∧
    (coveredCellCount a b ε : ℝ) < (b - a) / ε + 2 := by
  have hle : ⌊a / ε⌋ ≤ ⌊b / ε⌋ := Int.floor_mono (div_le_div_of_nonneg_right hab hε.le)
  have hcard_eq : (coveredCellCount a b ε : ℝ) = (⌊b / ε⌋ : ℝ) - (⌊a / ε⌋ : ℝ) + 1 := by
    unfold coveredCellCount coveredCellFinset
    have hZ : ((Finset.Icc ⌊a / ε⌋ ⌊b / ε⌋).card : ℤ) = ⌊b / ε⌋ + 1 - ⌊a / ε⌋ :=
      Int.card_Icc_of_le ⌊a / ε⌋ ⌊b / ε⌋ (by omega)
    have hR : (((Finset.Icc ⌊a / ε⌋ ⌊b / ε⌋).card : ℤ) : ℝ) = ((⌊b / ε⌋ + 1 - ⌊a / ε⌋ : ℤ) : ℝ) :=
      congrArg (Int.cast (R := ℝ)) hZ
    push_cast at hR
    linarith
  have h1 : 1 ≤ coveredCellCount a b ε := by
    unfold coveredCellCount coveredCellFinset
    rw [Int.card_Icc]
    omega
  have ha1 : (⌊a / ε⌋ : ℝ) ≤ a / ε := Int.floor_le (a / ε)
  have ha2 : a / ε < (⌊a / ε⌋ : ℝ) + 1 := Int.lt_floor_add_one (a / ε)
  have hb1 : (⌊b / ε⌋ : ℝ) ≤ b / ε := Int.floor_le (b / ε)
  have hb2 : b / ε < (⌊b / ε⌋ : ℝ) + 1 := Int.lt_floor_add_one (b / ε)
  have hsub : (b - a) / ε = b / ε - a / ε := sub_div b a ε
  refine ⟨h1, ?_, ?_⟩
  · rw [hcard_eq, hsub]
    linarith
  · rw [hcard_eq, hsub]
    linarith

/-- Distinguishing which of the `coveredCellCount a b ε` resolution cells an evolved state
occupies (compressing a uniform uncertainty over those covered cells to a single target cell,
entropy `0`) dissipates at least `k_B T ln 2 · log₂(coveredCellCount a b ε)` of heat.
Proved directly from `TimeFromReversibleWhole.landauer_per_merge_process`. -/
theorem refresh_bits_landauer_bound {a b ε : ℝ} (hab : a ≤ b) (hε : 0 < ε)
    {bath : Landauer.ThermalBath}
    (proc : Landauer.ThermodynamicProcess (Ω := Fin (coveredCellCount a b ε)) bath)
    (target : Fin (coveredCellCount a b ε))
    (hInit : proc.initial = Landauer.ProbDist.uniformOn Finset.univ
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, (coveredCellCount_bounds hab hε).1⟩⟩))
    (hFinal : proc.final = Landauer.ProbDist.pointMass target) :
    bath.kT * Real.log 2 * Real.logb 2 (coveredCellCount a b ε : ℝ) ≤ proc.heat := by
  have hS : (Finset.univ : Finset (Fin (coveredCellCount a b ε))).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, (coveredCellCount_bounds hab hε).1⟩⟩
  have hFinEnt : Landauer.shannonEntropy proc.final ≤ Real.log (Fintype.card Unit : ℝ) := by
    rw [hFinal, Landauer.shannonEntropy_pointMass]
    simp
  have hbound :=
    TimeFromReversibleWhole.landauer_per_merge_process (M := Unit) proc Finset.univ hS hInit hFinEnt
  simpa using hbound

/-! ### 3b. Linearised radial dynamics (`u'' = -(s/m) u`) and exact uncertainty spread -/

/-- Exact ODE verification for `linearisedSol`: for any curvature `s : ℝ`, mass `m > 0`, and
initial phase-space coordinates `(u₀, v₀)`, `u(t) = linearisedSol s m u₀ v₀ t` satisfies:
1. `u(0) = u₀`,
2. `u'(0) = v₀`,
3. `u''(t) = -(s / m) * u(t)` for every `t : ℝ`. -/
theorem linearisedSol_ode {s m : ℝ} (hm : 0 < m) (u₀ v₀ : ℝ) :
    linearisedSol s m u₀ v₀ 0 = u₀ ∧
    deriv (linearisedSol s m u₀ v₀) 0 = v₀ ∧
    ∀ t : ℝ, deriv (deriv (linearisedSol s m u₀ v₀)) t = -(s / m) * linearisedSol s m u₀ v₀ t := by
  by_cases hs : 0 < s
  · set ω : ℝ := Real.sqrt (s / m)
    have hω : 0 < ω := Real.sqrt_pos.mpr (div_pos hs hm)
    have hω_sq : ω ^ 2 = s / m := Real.sq_sqrt (div_pos hs hm).le
    have hfun : linearisedSol s m u₀ v₀ =
        fun t => u₀ * Real.cos (ω * t) + (v₀ / ω) * Real.sin (ω * t) := by
      funext t; simp [linearisedSol, hs, ω]
    have hd1 : ∀ t : ℝ, HasDerivAt (linearisedSol s m u₀ v₀)
        (-(u₀ * ω) * Real.sin (ω * t) + v₀ * Real.cos (ω * t)) t := by
      intro t
      rw [hfun]
      have hlin : HasDerivAt (fun x : ℝ => ω * x) ω t := by
        simpa using (hasDerivAt_id t).const_mul ω
      have hc : HasDerivAt (fun x : ℝ => u₀ * Real.cos (ω * x))
          (u₀ * (-Real.sin (ω * t) * ω)) t := (hlin.cos).const_mul u₀
      have hsi : HasDerivAt (fun x : ℝ => (v₀ / ω) * Real.sin (ω * x))
          ((v₀ / ω) * (Real.cos (ω * t) * ω)) t := (hlin.sin).const_mul (v₀ / ω)
      convert hc.add hsi using 1
      field_simp [hω.ne']
    have hderiv1 : deriv (linearisedSol s m u₀ v₀) =
        fun t => -(u₀ * ω) * Real.sin (ω * t) + v₀ * Real.cos (ω * t) := by
      funext t; exact (hd1 t).deriv
    refine ⟨?_, ?_, fun t => ?_⟩
    · rw [hfun]; simp
    · rw [hderiv1]; simp
    · rw [hderiv1]
      have hlin : HasDerivAt (fun x : ℝ => ω * x) ω t := by
        simpa using (hasDerivAt_id t).const_mul ω
      have hs1 : HasDerivAt (fun x : ℝ => -(u₀ * ω) * Real.sin (ω * x))
          (-(u₀ * ω) * (Real.cos (ω * t) * ω)) t := (hlin.sin).const_mul (-(u₀ * ω))
      have hc1 : HasDerivAt (fun x : ℝ => v₀ * Real.cos (ω * x))
          (v₀ * (-Real.sin (ω * t) * ω)) t := (hlin.cos).const_mul v₀
      have hder : HasDerivAt (fun x : ℝ => -(u₀ * ω) * Real.sin (ω * x) + v₀ * Real.cos (ω * x))
          (-(u₀ * ω) * (Real.cos (ω * t) * ω) + v₀ * (-Real.sin (ω * t) * ω)) t := hs1.add hc1
      rw [hder.deriv, hfun]
      have h1 : -(u₀ * ω) * (Real.cos (ω * t) * ω) + v₀ * (-Real.sin (ω * t) * ω) =
          -(ω ^ 2) * (u₀ * Real.cos (ω * t) + (v₀ / ω) * Real.sin (ω * t)) := by
        field_simp [hω.ne']
        ring
      rw [h1, hω_sq]
  · by_cases hs0 : s = 0
    · have hfun : linearisedSol s m u₀ v₀ = fun t => u₀ + v₀ * t := by
        funext t; simp [linearisedSol, hs0]
      have hd1 : ∀ t : ℝ, HasDerivAt (linearisedSol s m u₀ v₀) v₀ t := by
        intro t
        rw [hfun]
        have hlin : HasDerivAt (fun x : ℝ => v₀ * x) v₀ t := by
          simpa using (hasDerivAt_id t).const_mul v₀
        have hadd : HasDerivAt (fun x : ℝ => u₀ + v₀ * x) (0 + v₀) t :=
          (hasDerivAt_const t u₀).add hlin
        simpa using hadd
      have hderiv1 : deriv (linearisedSol s m u₀ v₀) = fun _ => v₀ := by
        funext t; exact (hd1 t).deriv
      refine ⟨?_, ?_, fun t => ?_⟩
      · rw [hfun]; simp
      · rw [hderiv1]
      · rw [hderiv1, deriv_const, hs0]
        simp
    · have hs_neg : s < 0 := lt_of_le_of_ne (not_lt.mp hs) hs0
      set lam : ℝ := Real.sqrt (-s / m)
      have hlam : 0 < lam := Real.sqrt_pos.mpr (div_pos (neg_pos.mpr hs_neg) hm)
      have hlam_sq : lam ^ 2 = -s / m := Real.sq_sqrt (div_pos (neg_pos.mpr hs_neg) hm).le
      have hfun : linearisedSol s m u₀ v₀ =
          fun t => u₀ * Real.cosh (lam * t) + (v₀ / lam) * Real.sinh (lam * t) := by
        funext t; simp [linearisedSol, hs, hs0, lam]
      have hd1 : ∀ t : ℝ, HasDerivAt (linearisedSol s m u₀ v₀)
          (u₀ * lam * Real.sinh (lam * t) + v₀ * Real.cosh (lam * t)) t := by
        intro t
        rw [hfun]
        have hlin : HasDerivAt (fun x : ℝ => lam * x) lam t := by
          simpa using (hasDerivAt_id t).const_mul lam
        have hc : HasDerivAt (fun x : ℝ => u₀ * Real.cosh (lam * x))
            (u₀ * (Real.sinh (lam * t) * lam)) t := (hlin.cosh).const_mul u₀
        have hsi : HasDerivAt (fun x : ℝ => (v₀ / lam) * Real.sinh (lam * x))
            ((v₀ / lam) * (Real.cosh (lam * t) * lam)) t := (hlin.sinh).const_mul (v₀ / lam)
        convert hc.add hsi using 1
        field_simp [hlam.ne']
      have hderiv1 : deriv (linearisedSol s m u₀ v₀) =
          fun t => u₀ * lam * Real.sinh (lam * t) + v₀ * Real.cosh (lam * t) := by
        funext t; exact (hd1 t).deriv
      refine ⟨?_, ?_, fun t => ?_⟩
      · rw [hfun]; simp
      · rw [hderiv1]; simp
      · rw [hderiv1]
        have hlin : HasDerivAt (fun x : ℝ => lam * x) lam t := by
          simpa using (hasDerivAt_id t).const_mul lam
        have hs1 : HasDerivAt (fun x : ℝ => u₀ * lam * Real.sinh (lam * x))
            (u₀ * lam * (Real.cosh (lam * t) * lam)) t := (hlin.sinh).const_mul (u₀ * lam)
        have hc1 : HasDerivAt (fun x : ℝ => v₀ * Real.cosh (lam * x))
            (v₀ * (Real.sinh (lam * t) * lam)) t := (hlin.cosh).const_mul v₀
        have hder : HasDerivAt
            (fun x : ℝ => u₀ * lam * Real.sinh (lam * x) + v₀ * Real.cosh (lam * x))
            (u₀ * lam * (Real.cosh (lam * t) * lam) + v₀ * (Real.sinh (lam * t) * lam)) t :=
          hs1.add hc1
        rw [hder.deriv, hfun]
        have h1 : u₀ * lam * (Real.cosh (lam * t) * lam) + v₀ * (Real.sinh (lam * t) * lam) =
            lam ^ 2 * (u₀ * Real.cosh (lam * t) + (v₀ / lam) * Real.sinh (lam * t)) := by
          field_simp [hlam.ne']
        rw [h1, hlam_sq]
        ring

/-- Elementary hyperbolic identity `cosh x + sinh x = exp x`. -/
private lemma cosh_add_sinh_eq (x : ℝ) : Real.cosh x + Real.sinh x = Real.exp x := by
  rw [Real.cosh_eq, Real.sinh_eq]
  ring

/-- For `s < 0` and `m > 0`, the pure unstable eigenmode `u(t) = u₀ · exp(λ t)` (`λ = √(-s / m)`)
solves `u''(t) = -(s / m) u(t)` and equals `linearisedSol s m u₀ (λ * u₀) t`. -/
theorem unstable_eigenmode_eq_linearisedSol {s m : ℝ} (hs : s < 0) (hm : 0 < m) (u₀ t : ℝ) :
    let lam := Real.sqrt (-s / m)
    linearisedSol s m u₀ (lam * u₀) t = u₀ * Real.exp (lam * t) := by
  intro lam
  have hnot_pos : ¬ 0 < s := not_lt.mpr hs.le
  have hne0 : s ≠ 0 := hs.ne
  have hlam : 0 < lam := Real.sqrt_pos.mpr (div_pos (neg_pos.mpr hs) hm)
  simp only [linearisedSol, hnot_pos, hne0, ↓reduceIte]
  have hdiv : lam * u₀ / lam = u₀ := mul_div_cancel_left₀ u₀ hlam.ne'
  rw [show Real.sqrt (-s / m) = lam from rfl, hdiv, ← mul_add, cosh_add_sinh_eq]

/-- `linearisedSpread` is nonnegative for all `s`, `m > 0`, `δ₀ ≥ 0`, `Δv ≥ 0`, `t ≥ 0`. -/
theorem linearisedSpread_nonneg {s m δ₀ Δv t : ℝ} (hm : 0 < m) (hδ₀ : 0 ≤ δ₀) (hΔv : 0 ≤ Δv)
    (ht : 0 ≤ t) :
    0 ≤ linearisedSpread s m δ₀ Δv t := by
  unfold linearisedSpread
  split_ifs with hs hs0
  · have hω : 0 < Real.sqrt (s / m) := Real.sqrt_pos.mpr (div_pos hs hm)
    positivity
  · positivity
  · have hs_neg : s < 0 := lt_of_le_of_ne (not_lt.mp hs) hs0
    have hlam : 0 < Real.sqrt (-s / m) := Real.sqrt_pos.mpr (div_pos (neg_pos.mpr hs_neg) hm)
    have hcosh : 0 < Real.cosh (Real.sqrt (-s / m) * t) := Real.cosh_pos _
    have hsinh : 0 ≤ Real.sinh (Real.sqrt (-s / m) * t) :=
      Real.sinh_nonneg_iff.mpr (mul_nonneg hlam.le ht)
    positivity

/-- Exact image of a symmetric phase-space box `[-δ₀/2, δ₀/2] × [-Δv/2, Δv/2]` under a linear
projection `(u₀, v₀) ↦ r₀ + a * u₀ + b * v₀` is `[r₀ - W/2, r₀ + W/2]` with
`W = δ₀ * |a| + Δv * |b|`. -/
private lemma linear_box_image_eq_Icc {r₀ a b δ₀ Δv : ℝ} (hδ₀ : 0 ≤ δ₀) (hΔv : 0 ≤ Δv) :
    (fun p : ℝ × ℝ => r₀ + (a * p.1 + b * p.2)) ''
      (Set.Icc (-(δ₀ / 2)) (δ₀ / 2) ×ˢ Set.Icc (-(Δv / 2)) (Δv / 2)) =
    Set.Icc (r₀ - (δ₀ * |a| + Δv * |b|) / 2) (r₀ + (δ₀ * |a| + Δv * |b|) / 2) := by
  set W : ℝ := δ₀ * |a| + Δv * |b|
  ext y
  simp only [Set.mem_image, Set.mem_prod, Set.mem_Icc, Prod.exists]
  constructor
  · rintro ⟨u₀, v₀, ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩, rfl⟩
    have hu : |u₀| ≤ δ₀ / 2 := abs_le.mpr ⟨hu1, hu2⟩
    have hv : |v₀| ≤ Δv / 2 := abs_le.mpr ⟨hv1, hv2⟩
    have habs : |a * u₀ + b * v₀| ≤ W / 2 := by
      calc
        |a * u₀ + b * v₀| ≤ |a * u₀| + |b * v₀| := abs_add_le _ _
        _ = |a| * |u₀| + |b| * |v₀| := by rw [abs_mul, abs_mul]
        _ ≤ |a| * (δ₀ / 2) + |b| * (Δv / 2) :=
            add_le_add (mul_le_mul_of_nonneg_left hu (abs_nonneg _))
              (mul_le_mul_of_nonneg_left hv (abs_nonneg _))
        _ = W / 2 := by dsimp [W]; ring
    have hbounds := abs_le.mp habs
    constructor <;> linarith
  · rintro ⟨hy1, hy2⟩
    by_cases hW : W = 0
    · refine ⟨0, 0, ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, ?_⟩
      rw [hW] at hy1 hy2
      linarith
    · have hWpos : 0 < W := lt_of_le_of_ne (by dsimp [W]; positivity) (Ne.symm hW)
      set θ : ℝ := (y - r₀) / (W / 2)
      have hθ_lo : -1 ≤ θ := by
        rw [le_div_iff₀ (half_pos hWpos)]
        linarith
      have hθ_hi : θ ≤ 1 := by
        rw [div_le_iff₀ (half_pos hWpos)]
        linarith
      let sa : ℝ := if 0 ≤ a then 1 else -1
      let sb : ℝ := if 0 ≤ b then 1 else -1
      have hsa_abs : |sa| = 1 := by dsimp [sa]; split_ifs <;> norm_num
      have hsb_abs : |sb| = 1 := by dsimp [sb]; split_ifs <;> norm_num
      have hsa_mul : a * sa = |a| := by
        dsimp [sa]
        split_ifs with ha
        · rw [mul_one, abs_of_nonneg ha]
        · rw [mul_neg_one, abs_of_neg (not_le.mp ha)]
      have hsb_mul : b * sb = |b| := by
        dsimp [sb]
        split_ifs with hb
        · rw [mul_one, abs_of_nonneg hb]
        · rw [mul_neg_one, abs_of_neg (not_le.mp hb)]
      refine ⟨θ * (δ₀ / 2) * sa, θ * (Δv / 2) * sb, ⟨?_, ?_⟩, ?_⟩
      · have h1 : |θ * (δ₀ / 2) * sa| ≤ δ₀ / 2 := by
          rw [abs_mul, abs_mul, hsa_abs, mul_one, abs_of_nonneg (div_nonneg hδ₀ (by norm_num))]
          have hθabs : |θ| ≤ 1 := abs_le.mpr ⟨hθ_lo, hθ_hi⟩
          nlinarith
        exact abs_le.mp h1
      · have h2 : |θ * (Δv / 2) * sb| ≤ Δv / 2 := by
          rw [abs_mul, abs_mul, hsb_abs, mul_one, abs_of_nonneg (div_nonneg hΔv (by norm_num))]
          have hθabs : |θ| ≤ 1 := abs_le.mpr ⟨hθ_lo, hθ_hi⟩
          nlinarith
        exact abs_le.mp h2
      · have hlin :
            a * (θ * (δ₀ / 2) * sa) + b * (θ * (Δv / 2) * sb) = θ * (W / 2) := by
          calc
            a * (θ * (δ₀ / 2) * sa) + b * (θ * (Δv / 2) * sb)
              = θ * (δ₀ / 2) * (a * sa) + θ * (Δv / 2) * (b * sb) := by ring
            _ = θ * (δ₀ / 2) * |a| + θ * (Δv / 2) * |b| := by rw [hsa_mul, hsb_mul]
            _ = θ * (W / 2) := by dsimp [W]; ring
        rw [hlin]
        dsimp [θ]
        rw [div_mul_cancel₀ _ (half_pos hWpos).ne']
        ring

/-- **Exact radial image of the initial phase-space uncertainty box:**
Under `linearisedSol s m` (for `m > 0`, `δ₀ ≥ 0`, `Δv ≥ 0`, `t ≥ 0`), the image of
`[-δ₀/2, δ₀/2] × [-Δv/2, Δv/2]` around `r₀` is exactly `[r₀ - W/2, r₀ + W/2]` with
`W = linearisedSpread s m δ₀ Δv t`. -/
theorem linearisedFlow_image_eq_Icc {r₀ s m δ₀ Δv t : ℝ} (hm : 0 < m)
    (hδ₀ : 0 ≤ δ₀) (hΔv : 0 ≤ Δv) (ht : 0 ≤ t) :
    (fun p : ℝ × ℝ => r₀ + linearisedSol s m p.1 p.2 t) ''
      (Set.Icc (-(δ₀ / 2)) (δ₀ / 2) ×ˢ Set.Icc (-(Δv / 2)) (Δv / 2)) =
    Set.Icc (r₀ - linearisedSpread s m δ₀ Δv t / 2)
      (r₀ + linearisedSpread s m δ₀ Δv t / 2) := by
  by_cases hs : 0 < s
  · set ω : ℝ := Real.sqrt (s / m)
    have hω : 0 < ω := Real.sqrt_pos.mpr (div_pos hs hm)
    have hfun : (fun p : ℝ × ℝ => r₀ + linearisedSol s m p.1 p.2 t) =
        fun p : ℝ × ℝ => r₀ + (Real.cos (ω * t) * p.1 + (Real.sin (ω * t) / ω) * p.2) := by
      funext ⟨u₀, v₀⟩
      simp only [linearisedSol, hs, ↓reduceIte, ω]
      ring
    have hW : δ₀ * |Real.cos (ω * t)| + Δv * |Real.sin (ω * t) / ω| =
        linearisedSpread s m δ₀ Δv t := by
      simp only [linearisedSpread, hs, ↓reduceIte, ω, abs_div, abs_of_pos hω]
      ring
    rw [hfun, linear_box_image_eq_Icc hδ₀ hΔv, hW]
  · by_cases hs0 : s = 0
    · have hfun : (fun p : ℝ × ℝ => r₀ + linearisedSol s m p.1 p.2 t) =
          fun p : ℝ × ℝ => r₀ + (1 * p.1 + t * p.2) := by
        funext ⟨u₀, v₀⟩
        simp only [linearisedSol, hs0, lt_irrefl, ↓reduceIte]
        ring
      have hW : δ₀ * |(1 : ℝ)| + Δv * |t| = linearisedSpread s m δ₀ Δv t := by
        simp only [linearisedSpread, hs0, lt_irrefl, ↓reduceIte, abs_one, mul_one, abs_of_nonneg ht]
      rw [hfun, linear_box_image_eq_Icc hδ₀ hΔv, hW]
    · have hs_neg : s < 0 := lt_of_le_of_ne (not_lt.mp hs) hs0
      set lam : ℝ := Real.sqrt (-s / m)
      have hlam : 0 < lam := Real.sqrt_pos.mpr (div_pos (neg_pos.mpr hs_neg) hm)
      have hcosh : 0 < Real.cosh (lam * t) := Real.cosh_pos _
      have hsinh : 0 ≤ Real.sinh (lam * t) := Real.sinh_nonneg_iff.mpr (mul_nonneg hlam.le ht)
      have hfun : (fun p : ℝ × ℝ => r₀ + linearisedSol s m p.1 p.2 t) =
          fun p : ℝ × ℝ => r₀ + (Real.cosh (lam * t) * p.1 + (Real.sinh (lam * t) / lam) * p.2) := by
        funext ⟨u₀, v₀⟩
        simp only [linearisedSol, hs, hs0, ↓reduceIte, lam]
        ring
      have hW : δ₀ * |Real.cosh (lam * t)| + Δv * |Real.sinh (lam * t) / lam| =
          linearisedSpread s m δ₀ Δv t := by
        simp only [linearisedSpread, hs, hs0, ↓reduceIte, lam, abs_div, abs_of_pos hlam,
          abs_of_pos hcosh, abs_of_nonneg hsinh]
        ring
      rw [hfun, linear_box_image_eq_Icc hδ₀ hΔv, hW]

/-- Width bounds for the clamped nonnegative radial interval `[max 0 (r₀ - W/2), max 0 (r₀ + W/2)]`:
1. `max 0 (r₀ - W/2) ≤ max 0 (r₀ + W/2)` for all `W ≥ 0`,
2. the clamped width is always at most `W`,
3. when `0 ≤ r₀`, the clamped width is at least `W / 2`,
4. for arbitrary `r₀ : ℝ`, whenever `4 * |r₀| ≤ W`, the clamped width is at least `W / 4`. -/
private lemma clamped_interval_bounds {r₀ W : ℝ} (hW : 0 ≤ W) :
    max 0 (r₀ - W / 2) ≤ max 0 (r₀ + W / 2) ∧
    max 0 (r₀ + W / 2) - max 0 (r₀ - W / 2) ≤ W ∧
    (0 ≤ r₀ → W / 2 ≤ max 0 (r₀ + W / 2) - max 0 (r₀ - W / 2)) ∧
    (4 * |r₀| ≤ W → W / 4 ≤ max 0 (r₀ + W / 2) - max 0 (r₀ - W / 2)) := by
  refine ⟨max_le_max_left 0 (by linarith), ?_, ?_, ?_⟩
  · rcases le_total 0 (r₀ - W / 2) with h1 | h1
    · rw [max_eq_right h1, max_eq_right (by linarith : 0 ≤ r₀ + W / 2)]; linarith
    · rw [max_eq_left h1]
      rcases le_total 0 (r₀ + W / 2) with h2 | h2
      · rw [max_eq_right h2]; linarith
      · rw [max_eq_left h2]; linarith
  · intro hr₀
    rw [max_eq_right (by linarith : 0 ≤ r₀ + W / 2)]
    rcases le_total 0 (r₀ - W / 2) with h1 | h1
    · rw [max_eq_right h1]; linarith
    · rw [max_eq_left h1]; linarith
  · intro hbig
    have hlo : -|r₀| ≤ r₀ := neg_abs_le r₀
    have hhi : r₀ ≤ |r₀| := le_abs_self r₀
    rw [max_eq_right (by linarith : 0 ≤ r₀ + W / 2),
      max_eq_left (by linarith : r₀ - W / 2 ≤ 0)]
    linarith

/-- Every cell index counted by `instabilityCells` is nonnegative (`k ≥ 0`), confirming that
negative radii `r < 0` are never counted. -/
theorem instabilityCells_only_nonneg_cells {r₀ s m δ₀ Δv ε t : ℝ} (hε : 0 < ε) :
    let W := linearisedSpread s m δ₀ Δv t
    ∀ k ∈ coveredCellFinset (max 0 (r₀ - W / 2)) (max 0 (r₀ + W / 2)) ε, (0 : ℤ) ≤ k := by
  intro W k hk
  have hk_lo : ⌊max 0 (r₀ - W / 2) / ε⌋ ≤ k := (Finset.mem_Icc.mp hk).1
  have hnonneg : (0 : ℤ) ≤ ⌊max 0 (r₀ - W / 2) / ε⌋ :=
    Int.floor_nonneg.mpr (div_nonneg (le_max_left 0 _) hε.le)
  exact le_trans hnonneg hk_lo

/-- Exact nonnegative-radius cell-image characterization: for `0 ≤ r₀`, `0 < m`, `0 ≤ δ₀`,
`0 ≤ Δv`, `0 < ε`, `0 ≤ t`, the cells counted by `instabilityCells` are precisely the width-`ε`
resolution cells hit by trajectories in the evolved box intersected with physical radii `[0, ∞)`. -/
theorem instabilityCells_eq_image_inter_Ici {r₀ s m δ₀ Δv ε t : ℝ} (hr₀ : 0 ≤ r₀)
    (hm : 0 < m) (hδ₀ : 0 ≤ δ₀) (hΔv : 0 ≤ Δv) (hε : 0 < ε) (ht : 0 ≤ t) :
    let W := linearisedSpread s m δ₀ Δv t
    ((coveredCellFinset (max 0 (r₀ - W / 2)) (max 0 (r₀ + W / 2)) ε : Finset ℤ) : Set ℤ) =
      resolutionCell ε ''
        (((fun p : ℝ × ℝ => r₀ + linearisedSol s m p.1 p.2 t) ''
          (Set.Icc (-(δ₀ / 2)) (δ₀ / 2) ×ˢ Set.Icc (-(Δv / 2)) (Δv / 2))) ∩ Set.Ici 0) := by
  intro W
  have hW : 0 ≤ W := linearisedSpread_nonneg hm hδ₀ hΔv ht
  have hab : max 0 (r₀ - W / 2) ≤ max 0 (r₀ + W / 2) := (clamped_interval_bounds hW).1
  rw [coveredCellFinset_eq_image hab hε, linearisedFlow_image_eq_Icc hm hδ₀ hΔv ht]
  congr 1
  ext x
  rw [max_eq_right (by linarith : 0 ≤ r₀ + W / 2)]
  simp only [Set.mem_Icc, Set.mem_inter_iff, Set.mem_Ici, max_le_iff]
  change (0 ≤ x ∧ r₀ - W / 2 ≤ x) ∧ x ≤ r₀ + W / 2 ↔
    (r₀ - W / 2 ≤ x ∧ x ≤ r₀ + W / 2) ∧ 0 ≤ x
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨h2, h3⟩, h1⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨h3, h1⟩, h2⟩

/-- `instabilityBits` is always nonnegative for `m > 0`, `δ₀ ≥ 0`, `Δv ≥ 0`, `ε > 0`, `t ≥ 0`. -/
theorem instabilityBits_nonneg {r₀ s m δ₀ Δv ε t : ℝ} (hm : 0 < m) (hδ₀ : 0 ≤ δ₀)
    (hΔv : 0 ≤ Δv) (hε : 0 < ε) (ht : 0 ≤ t) :
    0 ≤ instabilityBits r₀ s m δ₀ Δv ε t := by
  unfold instabilityBits instabilityCells
  have hW : 0 ≤ linearisedSpread s m δ₀ Δv t := linearisedSpread_nonneg hm hδ₀ hΔv ht
  have hab : max 0 (r₀ - linearisedSpread s m δ₀ Δv t / 2) ≤
      max 0 (r₀ + linearisedSpread s m δ₀ Δv t / 2) := (clamped_interval_bounds hW).1
  have h1 : (1 : ℝ) ≤ (coveredCellCount (max 0 (r₀ - linearisedSpread s m δ₀ Δv t / 2))
      (max 0 (r₀ + linearisedSpread s m δ₀ Δv t / 2)) ε : ℝ) := by
    exact_mod_cast (coveredCellCount_bounds hab hε).1
  exact Real.logb_nonneg one_lt_two h1

/-- **Landauer lower bound for `instabilityBits` (wiring `refresh_bits_landauer_bound`):**
Compressing a uniform uncertainty over the `instabilityCells r₀ s m δ₀ Δv ε t` physical
nonnegative-radius cells back to a single target cell dissipates at least
`bath.kT * Real.log 2 * instabilityBits r₀ s m δ₀ Δv ε t` of heat. -/
theorem instabilityBits_landauer_bound {r₀ s m δ₀ Δv ε t : ℝ} (hm : 0 < m)
    (hδ₀ : 0 ≤ δ₀) (hΔv : 0 ≤ Δv) (hε : 0 < ε) (ht : 0 ≤ t)
    {bath : Landauer.ThermalBath}
    (proc : Landauer.ThermodynamicProcess (Ω := Fin (instabilityCells r₀ s m δ₀ Δv ε t)) bath)
    (target : Fin (instabilityCells r₀ s m δ₀ Δv ε t))
    (hInit : proc.initial = Landauer.ProbDist.uniformOn Finset.univ
      (Finset.univ_nonempty_iff.mpr
        ⟨⟨0, (coveredCellCount_bounds
          (clamped_interval_bounds (r₀ := r₀) (linearisedSpread_nonneg (s := s) hm hδ₀ hΔv ht)).1 hε).1⟩⟩))
    (hFinal : proc.final = Landauer.ProbDist.pointMass target) :
    bath.kT * Real.log 2 * instabilityBits r₀ s m δ₀ Δv ε t ≤ proc.heat := by
  have hab := (clamped_interval_bounds (r₀ := r₀) (linearisedSpread_nonneg (s := s) hm hδ₀ hΔv ht)).1
  exact refresh_bits_landauer_bound hab hε proc target hInit hFinal

/-- **Additive Landauer heat justification for `maintenanceHeat`:**
At every horizon `N`, `maintenanceHeat` is bounded above by the sum of the actual overwrite heat
(`expectedOverwriteHeat`) and the Landauer heat of any refresh process `proc` compressing the
covered positive-radius resolution cells at `t = N * dt`. -/
theorem maintenanceHeat_le_overwrite_plus_refresh_heat {bath : Landauer.ThermalBath}
    (h : CleanOverwriteHypothesis bath) {p : ℕ → ℝ} (hp_nonneg : ∀ n, 0 ≤ p n)
    {r₀ s m δ₀ Δv ε dt : ℝ} (hm : 0 < m) (hδ₀ : 0 ≤ δ₀) (hΔv : 0 ≤ Δv) (hε : 0 < ε)
    (hdt : 0 ≤ dt) (N : ℕ)
    (proc : Landauer.ThermodynamicProcess
      (Ω := Fin (instabilityCells r₀ s m δ₀ Δv ε ((N : ℝ) * dt))) bath)
    (target : Fin (instabilityCells r₀ s m δ₀ Δv ε ((N : ℝ) * dt)))
    (hInit : proc.initial = Landauer.ProbDist.uniformOn Finset.univ
      (Finset.univ_nonempty_iff.mpr
        ⟨⟨0, (coveredCellCount_bounds
          (clamped_interval_bounds (r₀ := r₀)
            (linearisedSpread_nonneg (s := s) hm hδ₀ hΔv (mul_nonneg (Nat.cast_nonneg N) hdt))).1 hε).1⟩⟩))
    (hFinal : proc.final = Landauer.ProbDist.pointMass target) :
    maintenanceHeat bath p h.bitsPerRewrite r₀ s m δ₀ Δv ε dt N ≤
      expectedOverwriteHeat h p N + proc.heat := by
  have h1 := (expectedOverwriteHeat_ge_landauer h hp_nonneg N).1
  have h2 := instabilityBits_landauer_bound hm hδ₀ hΔv hε (mul_nonneg (Nat.cast_nonneg N) hdt)
    proc target hInit hFinal
  unfold maintenanceHeat maintenanceBits
  rw [mul_add]
  exact add_le_add h1 h2

/-! ### 3c. Three curvature regimes (`s < 0`, `s > 0`, `s = 0`) -/

/-- **Unstable eigenmode counting & bit-erasure theorem (`s < 0`, physical nonnegative radii):**
At a saddle with `s < 0`, `m > 0`, `0 ≤ r₀`, and `λ = √(-s/m) > 0`, the unstable eigenmode
`u(t) = u₀ exp(λ t)` (`u₀ ∈ [-δ₀/2, δ₀/2]`) clamped to `[0, ∞)` has width at least
`(δ₀ / 2) exp(λ t)`:
1. The number of nonnegative width-`ε` resolution cells covered exceeds `(δ₀ / (2 ε)) exp(λ t)`.
2. Distinguishing which cell the state occupies requires at least `λ t / ln 2 + log₂(δ₀ / (2 ε))`
   bits refreshed — and at least `λ t / ln 2` bits whenever `2 * ε ≤ δ₀`. -/
theorem unstable_eigenmode_bits_ge {r₀ s m δ₀ ε t : ℝ} (hr₀ : 0 ≤ r₀) (_hs : s < 0) (_hm : 0 < m)
    (hδ₀ : 0 < δ₀) (hε : 0 < ε) :
    let lam := Real.sqrt (-s / m)
    let N := coveredCellCount (max 0 (r₀ - δ₀ * Real.exp (lam * t) / 2))
      (max 0 (r₀ + δ₀ * Real.exp (lam * t) / 2)) ε
    (δ₀ / (2 * ε)) * Real.exp (lam * t) < (N : ℝ) ∧
    lam * t / Real.log 2 + Real.logb 2 (δ₀ / (2 * ε)) ≤ Real.logb 2 (N : ℝ) ∧
    (2 * ε ≤ δ₀ → lam * t / Real.log 2 ≤ Real.logb 2 (N : ℝ)) := by
  intro lam N
  have hexp : 0 < Real.exp (lam * t) := Real.exp_pos _
  have hW : 0 < δ₀ * Real.exp (lam * t) := mul_pos hδ₀ hexp
  have hcl := clamped_interval_bounds (r₀ := r₀) hW.le
  have hcnt := (coveredCellCount_bounds hcl.1 hε).2.1
  have hwidth_ge : (δ₀ / (2 * ε)) * Real.exp (lam * t) ≤
      (max 0 (r₀ + δ₀ * Real.exp (lam * t) / 2) - max 0 (r₀ - δ₀ * Real.exp (lam * t) / 2)) / ε := by
    have h1 := div_le_div_of_nonneg_right (hcl.2.2.1 hr₀) hε.le
    refine (le_of_eq ?_).trans h1
    ring
  have hstrict : (δ₀ / (2 * ε)) * Real.exp (lam * t) < (N : ℝ) := lt_of_le_of_lt hwidth_ge hcnt
  have hpos : 0 < (δ₀ / (2 * ε)) * Real.exp (lam * t) :=
    mul_pos (div_pos hδ₀ (by positivity)) hexp
  have hlog_ge : lam * t / Real.log 2 + Real.logb 2 (δ₀ / (2 * ε)) ≤ Real.logb 2 (N : ℝ) := by
    have hle := Real.logb_le_logb_of_le one_lt_two hpos hstrict.le
    rw [Real.logb_mul (div_pos hδ₀ (by positivity)).ne' hexp.ne'] at hle
    have hexp_log : Real.logb 2 (Real.exp (lam * t)) = lam * t / Real.log 2 := by
      simp [Real.logb, Real.log_exp]
    rw [hexp_log] at hle
    linarith
  refine ⟨hstrict, hlog_ge, fun hεδ => ?_⟩
  have hratio : 1 ≤ δ₀ / (2 * ε) := (one_le_div (by positivity)).mpr hεδ
  have hlogr : 0 ≤ Real.logb 2 (δ₀ / (2 * ε)) := Real.logb_nonneg one_lt_two hratio
  linarith

/-- **Negative curvature (`s < 0`) phase-space spread lower/upper bounds & exact Pesin bit rate
(restricted to physical nonnegative radii `[0, ∞)`):**
For `s < 0`, `m > 0`, `δ₀ > 0`, `Δv ≥ 0`, `ε > 0`, letting `λ = √(-s / m) > 0`:
1. `instabilityRate s m = λ > 0`.
2. For `0 ≤ r₀` and every `t ≥ 0`, `λ t / ln 2 + log₂(δ₀ / (4 ε)) ≤ instabilityBits r₀ s m δ₀ Δv ε t`
   (and `λ t / ln 2 ≤ instabilityBits` whenever `2 * ε ≤ δ₀` and `λ δ₀ ≤ Δv`).
3. For every `r₀ : ℝ`, `instabilityBits(t) → +∞` as `t → +∞`.
4. For every `r₀ : ℝ`, `instabilityBits(t) / t → λ / ln 2` as `t → +∞` (exact Lyapunov/Pesin rate). -/
theorem instabilityBits_neg_curv_rate {r₀ s m δ₀ Δv ε : ℝ} (hs : s < 0) (hm : 0 < m)
    (hδ₀ : 0 < δ₀) (hΔv : 0 ≤ Δv) (hε : 0 < ε) :
    let lam := Real.sqrt (-s / m)
    instabilityRate s m = lam ∧
    0 < lam ∧
    (0 ≤ r₀ → ∀ t : ℝ, 0 ≤ t →
      lam * t / Real.log 2 + Real.logb 2 (δ₀ / (4 * ε)) ≤ instabilityBits r₀ s m δ₀ Δv ε t) ∧
    (0 ≤ r₀ → 2 * ε ≤ δ₀ → lam * δ₀ ≤ Δv → ∀ t : ℝ, 0 ≤ t →
      lam * t / Real.log 2 ≤ instabilityBits r₀ s m δ₀ Δv ε t) ∧
    Tendsto (fun t : ℝ => instabilityBits r₀ s m δ₀ Δv ε t) atTop atTop ∧
    Tendsto (fun t : ℝ => instabilityBits r₀ s m δ₀ Δv ε t / t) atTop (𝓝 (lam / Real.log 2)) := by
  intro lam
  have hnot_pos : ¬ 0 < s := not_lt.mpr hs.le
  have hne0 : s ≠ 0 := hs.ne
  have hlam : 0 < lam := Real.sqrt_pos.mpr (div_pos (neg_pos.mpr hs) hm)
  have hrate : instabilityRate s m = lam := by
    unfold instabilityRate
    rw [max_eq_right (div_pos (neg_pos.mpr hs) hm).le]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hW_lower : ∀ t : ℝ, 0 ≤ t → (δ₀ / 2) * Real.exp (lam * t) ≤ linearisedSpread s m δ₀ Δv t := by
    intro t ht
    have hW_eq : linearisedSpread s m δ₀ Δv t =
        δ₀ * Real.cosh (lam * t) + (Δv / lam) * Real.sinh (lam * t) := by
      simp [linearisedSpread, hnot_pos, hne0, lam]
    have hcosh_ge : Real.exp (lam * t) / 2 ≤ Real.cosh (lam * t) := by
      rw [Real.cosh_eq]
      have : 0 < Real.exp (-(lam * t)) := Real.exp_pos _
      linarith
    have hsinh_nn : 0 ≤ Real.sinh (lam * t) :=
      Real.sinh_nonneg_iff.mpr (mul_nonneg hlam.le ht)
    rw [hW_eq]
    have h1 : (δ₀ / 2) * Real.exp (lam * t) ≤ δ₀ * Real.cosh (lam * t) := by
      have := mul_le_mul_of_nonneg_left hcosh_ge hδ₀.le
      linarith
    have h2 : 0 ≤ (Δv / lam) * Real.sinh (lam * t) := by positivity
    linarith
  have hlower : 0 ≤ r₀ → ∀ t : ℝ, 0 ≤ t →
      lam * t / Real.log 2 + Real.logb 2 (δ₀ / (4 * ε)) ≤ instabilityBits r₀ s m δ₀ Δv ε t := by
    intro hr₀ t ht
    have hW_ge := hW_lower t ht
    have hW_nn : 0 ≤ linearisedSpread s m δ₀ Δv t := linearisedSpread_nonneg hm hδ₀.le hΔv ht
    have hcl := clamped_interval_bounds (r₀ := r₀) hW_nn
    have hcnt := (coveredCellCount_bounds hcl.1 hε).2.1
    have hN_ge : (δ₀ / (4 * ε)) * Real.exp (lam * t) ≤
        (instabilityCells r₀ s m δ₀ Δv ε t : ℝ) := by
      unfold instabilityCells
      have hdiv1 : (δ₀ / (4 * ε)) * Real.exp (lam * t) ≤ linearisedSpread s m δ₀ Δv t / (2 * ε) := by
        calc
          (δ₀ / (4 * ε)) * Real.exp (lam * t)
            = ((δ₀ / 2) * Real.exp (lam * t)) / (2 * ε) := by ring
          _ ≤ linearisedSpread s m δ₀ Δv t / (2 * ε) :=
              div_le_div_of_nonneg_right hW_ge (by positivity)
      have hdiv2 : linearisedSpread s m δ₀ Δv t / (2 * ε) ≤
          (max 0 (r₀ + linearisedSpread s m δ₀ Δv t / 2) -
            max 0 (r₀ - linearisedSpread s m δ₀ Δv t / 2)) / ε := by
        have := div_le_div_of_nonneg_right (hcl.2.2.1 hr₀) hε.le
        refine (le_of_eq ?_).trans this
        ring
      exact (hdiv1.trans hdiv2).trans hcnt.le
    have hpos : 0 < (δ₀ / (4 * ε)) * Real.exp (lam * t) :=
      mul_pos (div_pos hδ₀ (by positivity)) (Real.exp_pos _)
    have hle := Real.logb_le_logb_of_le one_lt_two hpos hN_ge
    rw [Real.logb_mul (div_pos hδ₀ (by positivity)).ne' (Real.exp_pos _).ne'] at hle
    have hexp_log : Real.logb 2 (Real.exp (lam * t)) = lam * t / Real.log 2 := by
      simp [Real.logb, Real.log_exp]
    rw [hexp_log] at hle
    unfold instabilityBits
    linarith
  have hzero_off : 0 ≤ r₀ → 2 * ε ≤ δ₀ → lam * δ₀ ≤ Δv → ∀ t : ℝ, 0 ≤ t →
      lam * t / Real.log 2 ≤ instabilityBits r₀ s m δ₀ Δv ε t := by
    intro hr₀ hεδ hΔv_ge t ht
    have hW_eq : linearisedSpread s m δ₀ Δv t =
        δ₀ * Real.cosh (lam * t) + (Δv / lam) * Real.sinh (lam * t) := by
      simp [linearisedSpread, hnot_pos, hne0, lam]
    have hsinh_nn : 0 ≤ Real.sinh (lam * t) :=
      Real.sinh_nonneg_iff.mpr (mul_nonneg hlam.le ht)
    have hδ_le_div : δ₀ ≤ Δv / lam := (le_div_iff₀ hlam).mpr (by linarith)
    have hW_ge : δ₀ * Real.exp (lam * t) ≤ linearisedSpread s m δ₀ Δv t := by
      rw [hW_eq, ← cosh_add_sinh_eq (lam * t), mul_add]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hδ_le_div hsinh_nn)
    have hW_nn : 0 ≤ linearisedSpread s m δ₀ Δv t := linearisedSpread_nonneg hm hδ₀.le hΔv ht
    have hcl := clamped_interval_bounds (r₀ := r₀) hW_nn
    have hcnt := (coveredCellCount_bounds hcl.1 hε).2.1
    have hN_ge : Real.exp (lam * t) ≤ (instabilityCells r₀ s m δ₀ Δv ε t : ℝ) := by
      unfold instabilityCells
      have h1 : Real.exp (lam * t) ≤ (δ₀ / (2 * ε)) * Real.exp (lam * t) := by
        have hrat : 1 ≤ δ₀ / (2 * ε) := (one_le_div (by positivity)).mpr hεδ
        nlinarith [Real.exp_pos (lam * t)]
      have h2 : (δ₀ / (2 * ε)) * Real.exp (lam * t) ≤
          (max 0 (r₀ + linearisedSpread s m δ₀ Δv t / 2) -
            max 0 (r₀ - linearisedSpread s m δ₀ Δv t / 2)) / ε := by
        have hdiv1 : (δ₀ / (2 * ε)) * Real.exp (lam * t) ≤
            (linearisedSpread s m δ₀ Δv t / 2) / ε := by
          rw [show (δ₀ / (2 * ε)) * Real.exp (lam * t) = (δ₀ * Real.exp (lam * t) / 2) / ε by ring]
          exact div_le_div_of_nonneg_right (by linarith) hε.le
        exact hdiv1.trans (div_le_div_of_nonneg_right (hcl.2.2.1 hr₀) hε.le)
      exact (h1.trans h2).trans hcnt.le
    have hle := Real.logb_le_logb_of_le one_lt_two (Real.exp_pos _) hN_ge
    have hexp_log : Real.logb 2 (Real.exp (lam * t)) = lam * t / Real.log 2 := by
      simp [Real.logb, Real.log_exp]
    rw [hexp_log] at hle
    exact hle
  -- Eventual lower bound valid for ANY `r₀ : ℝ` (once `W(t) ≥ 4 * |r₀|`).
  have hlower_ev : ∀ᶠ t : ℝ in atTop,
      lam * t / Real.log 2 + Real.logb 2 (δ₀ / (8 * ε)) ≤ instabilityBits r₀ s m δ₀ Δv ε t := by
    have hexp_inf : Tendsto (fun t : ℝ => (δ₀ / 2) * Real.exp (lam * t)) atTop atTop :=
      Tendsto.const_mul_atTop (half_pos hδ₀)
        (Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop hlam tendsto_id))
    filter_upwards [eventually_ge_atTop (0 : ℝ),
      tendsto_atTop.mp hexp_inf (4 * |r₀|)] with t ht hbig
    have hW_ge := hW_lower t ht
    have hW_nn : 0 ≤ linearisedSpread s m δ₀ Δv t := linearisedSpread_nonneg hm hδ₀.le hΔv ht
    have hcl := clamped_interval_bounds (r₀ := r₀) hW_nn
    have hcnt := (coveredCellCount_bounds hcl.1 hε).2.1
    have hN_ge : (δ₀ / (8 * ε)) * Real.exp (lam * t) ≤
        (instabilityCells r₀ s m δ₀ Δv ε t : ℝ) := by
      unfold instabilityCells
      have hdiv1 : (δ₀ / (8 * ε)) * Real.exp (lam * t) ≤
          (linearisedSpread s m δ₀ Δv t / 4) / ε := by
        rw [show (δ₀ / (8 * ε)) * Real.exp (lam * t) =
            (((δ₀ / 2) * Real.exp (lam * t)) / 4) / ε by ring]
        exact div_le_div_of_nonneg_right (by linarith) hε.le
      have hdiv2 := div_le_div_of_nonneg_right (hcl.2.2.2 (hbig.trans hW_ge)) hε.le
      exact (hdiv1.trans hdiv2).trans hcnt.le
    have hpos : 0 < (δ₀ / (8 * ε)) * Real.exp (lam * t) :=
      mul_pos (div_pos hδ₀ (by positivity)) (Real.exp_pos _)
    have hle := Real.logb_le_logb_of_le one_lt_two hpos hN_ge
    rw [Real.logb_mul (div_pos hδ₀ (by positivity)).ne' (Real.exp_pos _).ne'] at hle
    have hexp_log : Real.logb 2 (Real.exp (lam * t)) = lam * t / Real.log 2 := by
      simp [Real.logb, Real.log_exp]
    rw [hexp_log] at hle
    unfold instabilityBits
    linarith
  have htend_inf : Tendsto (fun t : ℝ => instabilityBits r₀ s m δ₀ Δv ε t) atTop atTop := by
    have hlin : Tendsto (fun t : ℝ => lam * t / Real.log 2 + Real.logb 2 (δ₀ / (8 * ε)))
        atTop atTop := by
      have h1 : Tendsto (fun t : ℝ => (lam / Real.log 2) * t) atTop atTop :=
        Tendsto.const_mul_atTop (div_pos hlam hlog2) tendsto_id
      have h2 := h1.atTop_add (tendsto_const_nhds (x := Real.logb 2 (δ₀ / (8 * ε))))
      refine h2.congr fun t => ?_
      ring
    exact tendsto_atTop_mono' atTop hlower_ev hlin
  have htend_rate :
      Tendsto (fun t : ℝ => instabilityBits r₀ s m δ₀ Δv ε t / t) atTop (𝓝 (lam / Real.log 2)) := by
    set C_up : ℝ := (δ₀ + Δv / lam) / ε + 2
    have hCup : 0 < C_up := by dsimp [C_up]; positivity
    have hlo_t :
        Tendsto (fun t : ℝ => lam / Real.log 2 + Real.logb 2 (δ₀ / (8 * ε)) / t)
          atTop (𝓝 (lam / Real.log 2)) := by
      simpa using tendsto_const_nhds.add
        ((tendsto_const_nhds (x := Real.logb 2 (δ₀ / (8 * ε)))).div_atTop tendsto_id)
    have hhi_t :
        Tendsto (fun t : ℝ => lam / Real.log 2 + Real.logb 2 C_up / t)
          atTop (𝓝 (lam / Real.log 2)) := by
      simpa using tendsto_const_nhds.add
        ((tendsto_const_nhds (x := Real.logb 2 C_up)).div_atTop tendsto_id)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_t hhi_t ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ), hlower_ev] with t ht hlo
      have h1 := div_le_div_of_nonneg_right hlo ht.le
      refine (le_of_eq ?_).trans h1
      field_simp [ht.ne', hlog2.ne']
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hW_eq : linearisedSpread s m δ₀ Δv t =
          δ₀ * Real.cosh (lam * t) + (Δv / lam) * Real.sinh (lam * t) := by
        simp [linearisedSpread, hnot_pos, hne0, lam]
      have hlt_exp1 : Real.cosh (lam * t) ≤ Real.exp (lam * t) := by
        rw [Real.cosh_eq]
        have h1 : Real.exp (-(lam * t)) ≤ Real.exp (lam * t) :=
          Real.exp_le_exp.mpr (by nlinarith [hlam, ht])
        linarith
      have hlt_exp2 : Real.sinh (lam * t) ≤ Real.exp (lam * t) := by
        rw [Real.sinh_eq]
        have h1 : 0 < Real.exp (-(lam * t)) := Real.exp_pos _
        have h2 : 0 < Real.exp (lam * t) := Real.exp_pos _
        linarith
      have hW_le : linearisedSpread s m δ₀ Δv t ≤ (δ₀ + Δv / lam) * Real.exp (lam * t) := by
        rw [hW_eq]
        have h1 := mul_le_mul_of_nonneg_left hlt_exp1 hδ₀.le
        have h2 := mul_le_mul_of_nonneg_left hlt_exp2 (div_nonneg hΔv hlam.le)
        linarith
      have hW_nn : 0 ≤ linearisedSpread s m δ₀ Δv t := linearisedSpread_nonneg hm hδ₀.le hΔv ht.le
      have hcl := clamped_interval_bounds (r₀ := r₀) hW_nn
      have hcnt := coveredCellCount_bounds hcl.1 hε
      have hcnt_hi : (instabilityCells r₀ s m δ₀ Δv ε t : ℝ) <
          linearisedSpread s m δ₀ Δv t / ε + 2 := by
        unfold instabilityCells
        have hdiv := div_le_div_of_nonneg_right hcl.2.1 hε.le
        linarith [hcnt.2.2]
      have hexp1 : 1 ≤ Real.exp (lam * t) := Real.one_le_exp (mul_nonneg hlam.le ht.le)
      have hN_le : (instabilityCells r₀ s m δ₀ Δv ε t : ℝ) ≤ C_up * Real.exp (lam * t) := by
        have hdiv : linearisedSpread s m δ₀ Δv t / ε ≤
            ((δ₀ + Δv / lam) / ε) * Real.exp (lam * t) := by
          rw [show ((δ₀ + Δv / lam) / ε) * Real.exp (lam * t) =
              ((δ₀ + Δv / lam) * Real.exp (lam * t)) / ε by ring]
          exact div_le_div_of_nonneg_right hW_le hε.le
        have h2 : (2 : ℝ) ≤ 2 * Real.exp (lam * t) := by linarith
        dsimp [C_up]
        linarith
      have hN_pos : (0 : ℝ) < (instabilityCells r₀ s m δ₀ Δv ε t : ℝ) := by
        exact_mod_cast hcnt.1
      have hlog_le := Real.logb_le_logb_of_le one_lt_two hN_pos hN_le
      rw [Real.logb_mul hCup.ne' (Real.exp_pos _).ne'] at hlog_le
      have hexp_log : Real.logb 2 (Real.exp (lam * t)) = lam * t / Real.log 2 := by
        simp [Real.logb, Real.log_exp]
      rw [hexp_log] at hlog_le
      have hdiv := div_le_div_of_nonneg_right hlog_le ht.le
      refine hdiv.trans (le_of_eq ?_)
      field_simp [ht.ne', hlog2.ne']
      ring
  exact ⟨hrate, hlam, hlower, hzero_off, htend_inf, htend_rate⟩

/-- **Positive curvature (`s > 0`) uniform boundedness:**
At a strict local minimum (`s = V_eff''(r₀) > 0`, `m > 0`), harmonic oscillation keeps the
evolved radial spread uniformly bounded by `δ₀ + Δv / √(s / m)` for all `t ≥ 0`, so
`instabilityBits` stays uniformly bounded by `log₂((δ₀ + Δv / √(s / m)) / ε + 2)`. -/
theorem instabilityBits_pos_curv_bounded {r₀ s m δ₀ Δv ε : ℝ} (hs : 0 < s) (hm : 0 < m)
    (hδ₀ : 0 ≤ δ₀) (hΔv : 0 ≤ Δv) (hε : 0 < ε) :
    instabilityRate s m = 0 ∧
    (∀ t : ℝ, 0 ≤ t →
      instabilityBits r₀ s m δ₀ Δv ε t ≤
        Real.logb 2 ((δ₀ + Δv / Real.sqrt (s / m)) / ε + 2)) ∧
    ∀ dt : ℝ, 0 ≤ dt →
      BddAbove (Set.range (fun N : ℕ => instabilityBits r₀ s m δ₀ Δv ε ((N : ℝ) * dt))) := by
  have hω : 0 < Real.sqrt (s / m) := Real.sqrt_pos.mpr (div_pos hs hm)
  have hrate : instabilityRate s m = 0 := by
    unfold instabilityRate
    have hneg : -s / m ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.le) hm.le
    rw [max_eq_left hneg, Real.sqrt_zero]
  have hbound : ∀ t : ℝ, 0 ≤ t →
      instabilityBits r₀ s m δ₀ Δv ε t ≤
        Real.logb 2 ((δ₀ + Δv / Real.sqrt (s / m)) / ε + 2) := by
    intro t ht
    have hW_eq : linearisedSpread s m δ₀ Δv t =
        δ₀ * |Real.cos (Real.sqrt (s / m) * t)| +
          (Δv / Real.sqrt (s / m)) * |Real.sin (Real.sqrt (s / m) * t)| := by
      simp [linearisedSpread, hs]
    have hW_le : linearisedSpread s m δ₀ Δv t ≤ δ₀ + Δv / Real.sqrt (s / m) := by
      rw [hW_eq]
      have hc : |Real.cos (Real.sqrt (s / m) * t)| ≤ 1 := Real.abs_cos_le_one _
      have hsi : |Real.sin (Real.sqrt (s / m) * t)| ≤ 1 := Real.abs_sin_le_one _
      have h1 : δ₀ * |Real.cos (Real.sqrt (s / m) * t)| ≤ δ₀ * 1 :=
        mul_le_mul_of_nonneg_left hc hδ₀
      have h2 : (Δv / Real.sqrt (s / m)) * |Real.sin (Real.sqrt (s / m) * t)| ≤
          (Δv / Real.sqrt (s / m)) * 1 :=
        mul_le_mul_of_nonneg_left hsi (div_nonneg hΔv hω.le)
      linarith
    have hW_nn : 0 ≤ linearisedSpread s m δ₀ Δv t := linearisedSpread_nonneg hm hδ₀ hΔv ht
    have hcl := clamped_interval_bounds (r₀ := r₀) hW_nn
    have hcnt := coveredCellCount_bounds hcl.1 hε
    have hN_pos : (0 : ℝ) < (instabilityCells r₀ s m δ₀ Δv ε t : ℝ) := by
      exact_mod_cast hcnt.1
    have hN_le : (instabilityCells r₀ s m δ₀ Δv ε t : ℝ) ≤
        (δ₀ + Δv / Real.sqrt (s / m)) / ε + 2 := by
      unfold instabilityCells
      have hdiv1 := div_le_div_of_nonneg_right hcl.2.1 hε.le
      have hdiv2 : linearisedSpread s m δ₀ Δv t / ε ≤ (δ₀ + Δv / Real.sqrt (s / m)) / ε :=
        div_le_div_of_nonneg_right hW_le hε.le
      linarith [hcnt.2.2]
    exact Real.logb_le_logb_of_le one_lt_two hN_pos hN_le
  refine ⟨hrate, hbound, fun dt hdt => ?_⟩
  refine ⟨Real.logb 2 ((δ₀ + Δv / Real.sqrt (s / m)) / ε + 2), ?_⟩
  rintro _ ⟨N, rfl⟩
  exact hbound ((N : ℝ) * dt) (mul_nonneg (Nat.cast_nonneg N) hdt)

/-- **Zero curvature (`s = 0`, marginal) logarithmic divergence (for `Δv > 0`):**
At a flat critical point (`s = 0`), the exponential Lyapunov rate vanishes (`λ = 0` and
`instabilityBits(t) / t → 0`), yet ballistic drift `u(t) = u₀ + v₀ t` spreads any nonzero
initial velocity uncertainty `Δv > 0` linearly as `δ₀ + Δv t`, so `instabilityBits(t)` still
diverges logarithmically (`→ +∞`). Note: when `Δv = 0`, this fails (`instabilityBits` is
constant; see `instabilityBits_zero_curv_zero_dv_bounded`). -/
theorem instabilityBits_zero_curv_marginal {r₀ m δ₀ Δv ε : ℝ} (hm : 0 < m)
    (hδ₀ : 0 < δ₀) (hΔv : 0 < Δv) (hε : 0 < ε) :
    instabilityRate 0 m = 0 ∧
    (0 ≤ r₀ → ∀ t : ℝ, 0 ≤ t →
      Real.logb 2 ((δ₀ + Δv * t) / (2 * ε)) ≤ instabilityBits r₀ 0 m δ₀ Δv ε t) ∧
    Tendsto (fun t : ℝ => instabilityBits r₀ 0 m δ₀ Δv ε t) atTop atTop ∧
    Tendsto (fun t : ℝ => instabilityBits r₀ 0 m δ₀ Δv ε t / t) atTop (𝓝 0) := by
  have hrate : instabilityRate 0 m = 0 := by simp [instabilityRate]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlower : 0 ≤ r₀ → ∀ t : ℝ, 0 ≤ t →
      Real.logb 2 ((δ₀ + Δv * t) / (2 * ε)) ≤ instabilityBits r₀ 0 m δ₀ Δv ε t := by
    intro hr₀ t ht
    have hW_eq : linearisedSpread 0 m δ₀ Δv t = δ₀ + Δv * t := by
      simp [linearisedSpread]
    have hW_pos : 0 < linearisedSpread 0 m δ₀ Δv t := by rw [hW_eq]; positivity
    have hcl := clamped_interval_bounds (r₀ := r₀) hW_pos.le
    have hcnt := (coveredCellCount_bounds hcl.1 hε).2.1
    have hwidth : (δ₀ + Δv * t) / (2 * ε) ≤
        (max 0 (r₀ + linearisedSpread 0 m δ₀ Δv t / 2) -
          max 0 (r₀ - linearisedSpread 0 m δ₀ Δv t / 2)) / ε := by
      have h1 := div_le_div_of_nonneg_right (hcl.2.2.1 hr₀) hε.le
      calc
        (δ₀ + Δv * t) / (2 * ε) = (linearisedSpread 0 m δ₀ Δv t / 2) / ε := by rw [hW_eq]; ring
        _ ≤ (max 0 (r₀ + linearisedSpread 0 m δ₀ Δv t / 2) -
              max 0 (r₀ - linearisedSpread 0 m δ₀ Δv t / 2)) / ε := h1
    exact Real.logb_le_logb_of_le one_lt_two (div_pos (by positivity) (by positivity))
      (hwidth.trans hcnt.le)
  have htend_inf : Tendsto (fun t : ℝ => instabilityBits r₀ 0 m δ₀ Δv ε t) atTop atTop := by
    have hlin_W : Tendsto (fun t : ℝ => δ₀ + Δv * t) atTop atTop := by
      have h1 : Tendsto (fun t : ℝ => Δv * t) atTop atTop := Tendsto.const_mul_atTop hΔv tendsto_id
      simpa [add_comm] using h1.atTop_add (tendsto_const_nhds (x := δ₀))
    have harg : Tendsto (fun t : ℝ => (δ₀ + Δv * t) / (4 * ε)) atTop atTop := by
      have hmul : Tendsto (fun t : ℝ => (Δv / (4 * ε)) * t) atTop atTop :=
        Tendsto.const_mul_atTop (div_pos hΔv (by positivity)) tendsto_id
      have hadd := hmul.atTop_add (tendsto_const_nhds (x := δ₀ / (4 * ε)))
      refine hadd.congr fun t => ?_
      ring
    have hlog_inf : Tendsto (fun t : ℝ => Real.logb 2 ((δ₀ + Δv * t) / (4 * ε))) atTop atTop := by
      have hnat : Tendsto (fun t : ℝ => Real.log ((δ₀ + Δv * t) / (4 * ε))) atTop atTop :=
        Real.tendsto_log_atTop.comp harg
      have hdiv := Tendsto.atTop_div_const hlog2 hnat
      exact hdiv.congr fun t => rfl
    refine tendsto_atTop_mono' atTop ?_ hlog_inf
    filter_upwards [eventually_ge_atTop (0 : ℝ),
      tendsto_atTop.mp hlin_W (4 * |r₀|)] with t ht hbig
    have hW_eq : linearisedSpread 0 m δ₀ Δv t = δ₀ + Δv * t := by simp [linearisedSpread]
    have hW_pos : 0 < linearisedSpread 0 m δ₀ Δv t := by rw [hW_eq]; positivity
    have hcl := clamped_interval_bounds (r₀ := r₀) hW_pos.le
    have hcnt := (coveredCellCount_bounds hcl.1 hε).2.1
    have hwidth : (δ₀ + Δv * t) / (4 * ε) ≤
        (max 0 (r₀ + linearisedSpread 0 m δ₀ Δv t / 2) -
          max 0 (r₀ - linearisedSpread 0 m δ₀ Δv t / 2)) / ε := by
      have h1 := div_le_div_of_nonneg_right (hcl.2.2.2 (by rwa [hW_eq])) hε.le
      calc
        (δ₀ + Δv * t) / (4 * ε) = (linearisedSpread 0 m δ₀ Δv t / 4) / ε := by rw [hW_eq]; ring
        _ ≤ (max 0 (r₀ + linearisedSpread 0 m δ₀ Δv t / 2) -
              max 0 (r₀ - linearisedSpread 0 m δ₀ Δv t / 2)) / ε := h1
    exact Real.logb_le_logb_of_le one_lt_two (div_pos (by positivity) (by positivity))
      (hwidth.trans hcnt.le)
  have htend_rate :
      Tendsto (fun t : ℝ => instabilityBits r₀ 0 m δ₀ Δv ε t / t) atTop (𝓝 0) := by
    set A : ℝ := δ₀ / ε + 2
    set B : ℝ := Δv / ε
    have hA : 0 < A := by dsimp [A]; positivity
    have hB : 0 < B := by dsimp [B]; positivity
    have hhi_t : Tendsto (fun t : ℝ => Real.logb 2 (A + B * t) / t) atTop (𝓝 0) := by
      have hlin : Tendsto (fun t : ℝ => A + B * t) atTop atTop := by
        have h1 : Tendsto (fun t : ℝ => B * t) atTop atTop := Tendsto.const_mul_atTop hB tendsto_id
        simpa [add_comm] using h1.atTop_add (tendsto_const_nhds (x := A))
      have hlog_div_self : Tendsto (fun u : ℝ => Real.log u / u) atTop (𝓝 0) := by
        simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      have h1 : Tendsto (fun t : ℝ => Real.log (A + B * t) / (A + B * t)) atTop (𝓝 0) :=
        hlog_div_self.comp hlin
      have h2 : Tendsto (fun t : ℝ => (A + B * t) / t) atTop (𝓝 B) := by
        have h0 : Tendsto (fun t : ℝ => A / t + B) atTop (𝓝 (0 + B)) :=
          ((tendsto_const_nhds (x := A)).div_atTop tendsto_id).add tendsto_const_nhds
        rw [zero_add] at h0
        refine h0.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        field_simp [ht.ne']
      have h3 : Tendsto (fun t : ℝ =>
          (Real.log (A + B * t) / (A + B * t)) * ((A + B * t) / t) / Real.log 2)
          atTop (𝓝 (0 * B / Real.log 2)) :=
        (h1.mul h2).div_const (Real.log 2)
      rw [zero_mul, zero_div] at h3
      refine h3.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hAB_pos : 0 < A + B * t := by positivity
      simp only [Real.logb]
      field_simp [ht.ne', hAB_pos.ne', hlog2.ne']
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi_t ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      exact div_nonneg (instabilityBits_nonneg hm hδ₀.le hΔv.le hε ht.le) ht.le
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hW_eq : linearisedSpread 0 m δ₀ Δv t = δ₀ + Δv * t := by simp [linearisedSpread]
      have hW_nn : 0 ≤ linearisedSpread 0 m δ₀ Δv t := by rw [hW_eq]; positivity
      have hcl := clamped_interval_bounds (r₀ := r₀) hW_nn
      have hcnt := coveredCellCount_bounds hcl.1 hε
      have hN_pos : (0 : ℝ) < (instabilityCells r₀ 0 m δ₀ Δv ε t : ℝ) := by
        exact_mod_cast hcnt.1
      have hN_le : (instabilityCells r₀ 0 m δ₀ Δv ε t : ℝ) ≤ A + B * t := by
        unfold instabilityCells
        have hdiv := div_le_div_of_nonneg_right hcl.2.1 hε.le
        have hAB : linearisedSpread 0 m δ₀ Δv t / ε + 2 = A + B * t := by
          rw [hW_eq]; dsimp [A, B]; ring
        linarith [hcnt.2.2]
      exact div_le_div_of_nonneg_right (Real.logb_le_logb_of_le one_lt_two hN_pos hN_le) ht.le
  exact ⟨hrate, hlower, htend_inf, htend_rate⟩

/-- **Zero curvature with zero velocity uncertainty (`s = 0, Δv = 0`):**
When `Δv = 0` and `s = 0`, `linearisedSpread 0 m δ₀ 0 t = δ₀` is constant in time, so
`instabilityBits r₀ 0 m δ₀ 0 ε t` is constant and uniformly bounded above! -/
theorem instabilityBits_zero_curv_zero_dv_bounded (r₀ m δ₀ ε dt : ℝ) :
    (∀ t : ℝ, instabilityBits r₀ 0 m δ₀ 0 ε t =
      Real.logb 2 (coveredCellCount (max 0 (r₀ - δ₀ / 2)) (max 0 (r₀ + δ₀ / 2)) ε : ℝ)) ∧
    BddAbove (Set.range (fun N : ℕ => instabilityBits r₀ 0 m δ₀ 0 ε ((N : ℝ) * dt))) := by
  have hconst : ∀ t : ℝ, instabilityBits r₀ 0 m δ₀ 0 ε t =
      Real.logb 2 (coveredCellCount (max 0 (r₀ - δ₀ / 2)) (max 0 (r₀ + δ₀ / 2)) ε : ℝ) := by
    intro t
    simp [instabilityBits, instabilityCells, linearisedSpread]
  refine ⟨hconst, Real.logb 2 (coveredCellCount (max 0 (r₀ - δ₀ / 2)) (max 0 (r₀ + δ₀ / 2)) ε : ℝ), ?_⟩
  rintro _ ⟨N, rfl⟩
  dsimp only
  rw [hconst]

/-- **Curvature dichotomy when `Δv = 0`:**
With zero velocity uncertainty (`Δv = 0`), `instabilityBits r₀ s m δ₀ 0 ε (N * dt)` is bounded
above **if and only if `0 ≤ s`** (NOT `0 < s`!): flat manifolds `s = 0` survive when `Δv = 0`. -/
theorem instabilityBits_bounded_iff_curv_nonneg_of_zero_dv {r₀ s m δ₀ ε dt : ℝ}
    (hm : 0 < m) (hδ₀ : 0 < δ₀) (hε : 0 < ε) (hdt : 0 < dt) :
    BddAbove (Set.range (fun N : ℕ => instabilityBits r₀ s m δ₀ 0 ε ((N : ℝ) * dt))) ↔ 0 ≤ s := by
  constructor
  · intro hBdd
    by_contra hlt
    have hs_neg : s < 0 := lt_of_not_ge hlt
    have hmul_inf : Tendsto (fun N : ℕ => (N : ℝ) * dt) atTop atTop :=
      Tendsto.atTop_mul_const hdt tendsto_natCast_atTop_atTop
    have hinf :=
      (instabilityBits_neg_curv_rate (r₀ := r₀) hs_neg hm hδ₀ le_rfl hε).2.2.2.2.1.comp hmul_inf
    rcases hBdd with ⟨B, hB⟩
    rcases (tendsto_atTop.mp hinf (B + 1)).exists with ⟨N, hN⟩
    dsimp only [Function.comp_apply] at hN
    have hleB : instabilityBits r₀ s m δ₀ 0 ε ((N : ℝ) * dt) ≤ B := hB ⟨N, rfl⟩
    linarith
  · intro hs
    rcases lt_or_eq_of_le hs with hs_pos | rfl
    · exact (instabilityBits_pos_curv_bounded hs_pos hm hδ₀.le le_rfl hε).2.2 dt hdt.le
    · exact (instabilityBits_zero_curv_zero_dv_bounded r₀ m δ₀ ε dt).2

/-- **Curvature dichotomy for discrete horizons (`t = N * dt`, `Δv > 0`):**
For any `m, δ₀, Δv, ε, dt > 0`, the instability refresh bits `instabilityBits r₀ s m δ₀ Δv ε (N * dt)`
stay bounded above as `N → ∞` **if and only if** the curvature is strictly positive (`0 < s`). -/
theorem instabilityBits_bounded_iff_curv_pos {r₀ s m δ₀ Δv ε dt : ℝ}
    (hm : 0 < m) (hδ₀ : 0 < δ₀) (hΔv : 0 < Δv) (hε : 0 < ε) (hdt : 0 < dt) :
    BddAbove (Set.range (fun N : ℕ => instabilityBits r₀ s m δ₀ Δv ε ((N : ℝ) * dt))) ↔ 0 < s := by
  constructor
  · intro hBdd
    by_contra hle
    have hmul_inf : Tendsto (fun N : ℕ => (N : ℝ) * dt) atTop atTop :=
      (Tendsto.atTop_mul_const hdt tendsto_natCast_atTop_atTop)
    rcases lt_or_eq_of_le (not_lt.mp hle) with hs_neg | rfl
    · have hinf :=
        (instabilityBits_neg_curv_rate (r₀ := r₀) hs_neg hm hδ₀ hΔv.le hε).2.2.2.2.1.comp hmul_inf
      rcases hBdd with ⟨B, hB⟩
      rcases (tendsto_atTop.mp hinf (B + 1)).exists with ⟨N, hN⟩
      dsimp only [Function.comp_apply] at hN
      have hleB : instabilityBits r₀ s m δ₀ Δv ε ((N : ℝ) * dt) ≤ B := hB ⟨N, rfl⟩
      linarith
    · have hinf :=
        (instabilityBits_zero_curv_marginal (r₀ := r₀) hm hδ₀ hΔv hε).2.2.1.comp hmul_inf
      rcases hBdd with ⟨B, hB⟩
      rcases (tendsto_atTop.mp hinf (B + 1)).exists with ⟨N, hN⟩
      dsimp only [Function.comp_apply] at hN
      have hleB : instabilityBits r₀ 0 m δ₀ Δv ε ((N : ℝ) * dt) ≤ B := hB ⟨N, rfl⟩
      linarith
  · intro hs
    exact (instabilityBits_pos_curv_bounded hs hm hδ₀.le hΔv.le hε).2.2 dt hdt.le

/-! ### 3d. Combining L2 with Ehrenfest (`vEff_second_deriv_at_crit`, `d = 4` marginal, `d < 4`) -/

/-- **L2 marginal boundary (`d = 4`, treated separately):**
At `d = 4`, `vEff L 4` fails to support bounded instability maintenance for every `L > 0`:
1. If `L² ≠ 2`, `vEff L 4` has no positive critical radius at all.
2. If `L² = 2`, every `r₀ > 0` is a flat critical point (`V_eff'(r₀) = 0`, `s = V_eff''(r₀) = 0`),
   so the exponential Lyapunov rate is `0` (`instabilityRate = 0`, `instabilityBits(t) / t → 0`),
   yet ballistic spreading still drives `instabilityBits(t) → +∞` logarithmically.
3. In every case (`L > 0`), no circular critical radius `r₀ > 0` has bounded `instabilityBits`. -/
theorem L2_ehrenfest_instability_d4_marginal {L m δ₀ Δv ε dt : ℝ}
    (hL : 0 < L) (hm : 0 < m) (hδ₀ : 0 < δ₀) (hΔv : 0 < Δv) (hε : 0 < ε) (hdt : 0 < dt) :
    (L ^ 2 ≠ 2 → ∀ r : ℝ, 0 < r → deriv (vEff L 4) r ≠ 0) ∧
    (L ^ 2 = 2 → ∀ r₀ : ℝ, 0 < r₀ →
      deriv (vEff L 4) r₀ = 0 ∧
      deriv (deriv (vEff L 4)) r₀ = 0 ∧
      instabilityRate (deriv (deriv (vEff L 4)) r₀) m = 0 ∧
      Tendsto (fun t : ℝ => instabilityBits r₀ (deriv (deriv (vEff L 4)) r₀) m δ₀ Δv ε t)
        atTop atTop ∧
      Tendsto (fun t : ℝ => instabilityBits r₀ (deriv (deriv (vEff L 4)) r₀) m δ₀ Δv ε t / t)
        atTop (𝓝 0)) ∧
    ¬ ∃ r₀ : ℝ, 0 < r₀ ∧ deriv (vEff L 4) r₀ = 0 ∧
        BddAbove (Set.range (fun N : ℕ =>
          instabilityBits r₀ (deriv (deriv (vEff L 4)) r₀) m δ₀ Δv ε ((N : ℝ) * dt))) := by
  have hd4 := ehrenfest_d4_degenerate hL
  refine ⟨hd4.1, fun hL2 r₀ hr₀ => ?_, ?_⟩
  · have hflat := hd4.2.1 hL2 r₀ hr₀
    have hmarg := instabilityBits_zero_curv_marginal (r₀ := r₀) hm hδ₀ hΔv hε
    refine ⟨hflat.2.1, hflat.2.2, ?_, ?_, ?_⟩
    · rw [hflat.2.2]; exact hmarg.1
    · rw [hflat.2.2]; exact hmarg.2.2.1
    · rw [hflat.2.2]; exact hmarg.2.2.2
  · rintro ⟨r₀, hr₀, hcrit, hBdd⟩
    have hs_pos : 0 < deriv (deriv (vEff L 4)) r₀ :=
      (instabilityBits_bounded_iff_curv_pos hm hδ₀ hΔv hε hdt).mp hBdd
    have hs0 : deriv (deriv (vEff L 4)) r₀ = 0 := by
      rw [vEff_second_deriv_at_crit hr₀ hcrit]
      norm_num
    linarith

/-- **L2 supercritical instability (`d > 4`):**
For any real dimension `d > 4` and `L > 0`, at the unique critical radius `r₀ > 0` of `vEff L d`,
the second derivative `s = (d - 2)(4 - d) r₀^(-d)` is strictly negative (`vEff_second_deriv_at_crit`),
so nearby states separate at rate `λ = √(-s / m) > 0` and `instabilityBits(t) → +∞` with exact
asymptotic rate `λ / ln 2 > 0`. -/
theorem L2_ehrenfest_instability_gt_four {d L m δ₀ Δv ε : ℝ}
    (hd : 4 < d) (hL : 0 < L) (hm : 0 < m) (hδ₀ : 0 < δ₀) (hΔv : 0 ≤ Δv) (hε : 0 < ε) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ deriv (vEff L d) r₀ = 0 ∧
      let s := deriv (deriv (vEff L d)) r₀
      let lam := Real.sqrt (-s / m)
      s < 0 ∧
      0 < lam ∧
      Tendsto (fun t : ℝ => instabilityBits r₀ s m δ₀ Δv ε t) atTop atTop ∧
      Tendsto (fun t : ℝ => instabilityBits r₀ s m δ₀ Δv ε t / t) atTop (𝓝 (lam / Real.log 2)) := by
  have hd3 : 3 ≤ d := by linarith
  obtain ⟨r₀, ⟨hr₀, hcrit⟩, _⟩ := ehrenfest_crit_exists_unique hd3 (ne_of_gt hd) hL
  have hs_eq : deriv (deriv (vEff L d)) r₀ = (d - 2) * (4 - d) * r₀ ^ (-d) :=
    vEff_second_deriv_at_crit hr₀ hcrit
  have hs_neg : deriv (deriv (vEff L d)) r₀ < 0 := by
    rw [hs_eq]
    have hd2 : 0 < d - 2 := by linarith
    have h4d : 4 - d < 0 := by linarith
    have hpow : 0 < r₀ ^ (-d) := Real.rpow_pos_of_pos hr₀ (-d)
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hd2 h4d) hpow
  have hrate := instabilityBits_neg_curv_rate (r₀ := r₀) hs_neg hm hδ₀ hΔv hε
  exact ⟨r₀, hr₀, hcrit, hs_neg, hrate.2.1, hrate.2.2.2.2.1, hrate.2.2.2.2.2⟩

/-- **L2 (Ehrenfest instability-erasure boundedness iff `d < 4`):**
For real spatial dimension `d ≥ 3` and `L, m, δ₀, Δv, ε, dt > 0`, there exists a circular
equilibrium `r₀ > 0` of `vEff L d` at which the finite-resolution instability refresh bits
`instabilityBits r₀ (V_eff''(r₀)) m δ₀ Δv ε (N * dt)` stay bounded as `N → ∞` **if and only if**
`d < 4`. -/
theorem L2_ehrenfest_instability_bounded_iff {d L m δ₀ Δv ε dt : ℝ}
    (hd : 3 ≤ d) (hL : 0 < L) (hm : 0 < m) (hδ₀ : 0 < δ₀) (hΔv : 0 < Δv) (hε : 0 < ε)
    (hdt : 0 < dt) :
    (∃ r₀ : ℝ, 0 < r₀ ∧ deriv (vEff L d) r₀ = 0 ∧
      BddAbove (Set.range (fun N : ℕ =>
        instabilityBits r₀ (deriv (deriv (vEff L d)) r₀) m δ₀ Δv ε ((N : ℝ) * dt)))) ↔
    d < 4 := by
  constructor
  · rintro ⟨r₀, hr₀, hcrit, hBdd⟩
    have hs_pos : 0 < deriv (deriv (vEff L d)) r₀ :=
      (instabilityBits_bounded_iff_curv_pos hm hδ₀ hΔv hε hdt).mp hBdd
    rw [vEff_second_deriv_at_crit hr₀ hcrit] at hs_pos
    have hd2 : 0 < d - 2 := by linarith
    have hpow : 0 < r₀ ^ (-d) := Real.rpow_pos_of_pos hr₀ (-d)
    by_contra hge
    have h4le : 4 ≤ d := not_lt.mp hge
    have hle : (d - 2) * (4 - d) * r₀ ^ (-d) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hd2.le (by linarith)) hpow.le
    linarith
  · intro hd4
    obtain ⟨r₀, ⟨hr₀, hcrit⟩, _⟩ := ehrenfest_crit_exists_unique hd (ne_of_lt hd4) hL
    have hs_pos : 0 < deriv (deriv (vEff L d)) r₀ := by
      rw [vEff_second_deriv_at_crit hr₀ hcrit]
      have hd2 : 0 < d - 2 := by linarith
      have h4d : 0 < 4 - d := by linarith
      have hpow : 0 < r₀ ^ (-d) := Real.rpow_pos_of_pos hr₀ (-d)
      positivity
    refine ⟨r₀, hr₀, hcrit, ?_⟩
    exact (instabilityBits_bounded_iff_curv_pos hm hδ₀ hΔv hε hdt).mpr hs_pos

/-- **L2 across ALL integer spatial dimensions `d ≥ 1` using the true radial Green's potential
`vEffGreen L d`:**
For `1 ≤ d` and `L, m, δ₀, Δv, ε, dt > 0`, there exists a circular equilibrium `r₀ > 0` of
`vEffGreen L d` (`r` in 1D, `log r` in 2D with circular orbit at `r₀ = L`, `-r^(2 - d)` in
`d ≥ 3`) with bounded `instabilityBits` **if and only if `d < 4`**. -/
theorem L2_green_instability_bounded_iff {d : ℕ} (hd : 1 ≤ d) {L m δ₀ Δv ε dt : ℝ}
    (hL : 0 < L) (hm : 0 < m) (hδ₀ : 0 < δ₀) (hΔv : 0 < Δv) (hε : 0 < ε) (hdt : 0 < dt) :
    (∃ r₀ : ℝ, 0 < r₀ ∧ deriv (vEffGreen L d) r₀ = 0 ∧
      BddAbove (Set.range (fun N : ℕ =>
        instabilityBits r₀ (deriv (deriv (vEffGreen L d)) r₀) m δ₀ Δv ε ((N : ℝ) * dt)))) ↔
    d < 4 := by
  have hcurv : ∀ r₀ : ℝ,
      BddAbove (Set.range (fun N : ℕ =>
        instabilityBits r₀ (deriv (deriv (vEffGreen L d)) r₀) m δ₀ Δv ε ((N : ℝ) * dt))) ↔
      0 < deriv (deriv (vEffGreen L d)) r₀ :=
    fun _ => instabilityBits_bounded_iff_curv_pos hm hδ₀ hΔv hε hdt
  simp_rw [hcurv]
  exact ehrenfest_green_stable_iff hd hL

/-! ## Part 4: L3 — Record Maintenance Bounded on Both Counts iff `d = 3` -/

/-- For two nonnegative sequences `f, g : ℕ → ℝ`, their sum `f + g` is bounded above iff both
`f` and `g` are bounded above. (Explicitly: boundedness of the additive total Landauer cost
`overwriteBits + instabilityBits` is algebraically equivalent to boundedness of both channels.) -/
theorem bddAbove_range_add_iff_of_nonneg {f g : ℕ → ℝ}
    (hf : ∀ N, 0 ≤ f N) (hg : ∀ N, 0 ≤ g N) :
    BddAbove (Set.range (fun N => f N + g N)) ↔
      BddAbove (Set.range f) ∧ BddAbove (Set.range g) := by
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨⟨B, ?_⟩, ⟨B, ?_⟩⟩
    · rintro _ ⟨N, rfl⟩
      linarith [hB ⟨N, rfl⟩, hg N]
    · rintro _ ⟨N, rfl⟩
      linarith [hB ⟨N, rfl⟩, hf N]
  · rintro ⟨⟨Bf, hBf⟩, ⟨Bg, hBg⟩⟩
    refine ⟨Bf + Bg, ?_⟩
    rintro _ ⟨N, rfl⟩
    exact add_le_add (hBf ⟨N, rfl⟩) (hBg ⟨N, rfl⟩)

/-- **Primary L3 (`record_maintenance_polya_green_bounded_iff_d3`):**
Discharged combinatorial Pólya + true radial Green's potential + nonnegative radii:
For integer spatial dimension `d ≥ 1`, thermal bath `bath`, clean-overwrite specification `h`,
and finite-resolution cut `(L, m, δ₀, Δv, ε, dt > 0)` holding a record at a circular equilibrium
of the true `d`-dimensional radial Green's effective potential `vEffGreen L d` (`r` in 1D,
`log r` in 2D, `-r^(2 - d)` in `d ≥ 3`) against the combinatorial simple random walk
`Polya.returnProb d` on `ℤ^d` (zero assumed `p n ~ n^(-d/2)` asymptotic):

There exists `r₀ > 0` with `deriv (vEffGreen L d) r₀ = 0` such that `maintenanceHeat` stays
bounded as `N → ∞` **if and only if `d = 3`**.

Note on scope & honesty:
- Because `overwriteBits ≥ 0` and `instabilityBits ≥ 0` are two independent nonnegative additive
  channels, `BddAbove (overwriteBits + instabilityBits)` is algebraically equivalent to
  `BddAbove overwriteBits ∧ BddAbove instabilityBits` (`3 ≤ d ∧ d < 4`).
- The hypothesis `hΔv : 0 < Δv` is strictly load-bearing to exclude `d = 4, L² = 2` (see
  `countermodel_d4_zero_vel_spread`, `record_maintenance_polya_green_zero_dv_iff`, and
  `d4_zero_velocity_spread_bounded_instability`).
- **CONJECTURE (physical identification):** Identifying this mathematical maintenance-heat
  boundedness with persistence of physical records in a spatial record is a CONJECTURE. -/
theorem record_maintenance_polya_green_bounded_iff_d3 {d : ℕ} (hd : 1 ≤ d)
    (bath : Landauer.ThermalBath) (h : CleanOverwriteHypothesis bath)
    {L m δ₀ Δv ε dt : ℝ}
    (hL : 0 < L) (hm : 0 < m)
    (hδ₀ : 0 < δ₀) (hΔv : 0 < Δv) (hε : 0 < ε) (hdt : 0 < dt) :
    (∃ r₀ : ℝ, 0 < r₀ ∧ deriv (vEffGreen L d) r₀ = 0 ∧
      BddAbove (Set.range (maintenanceHeat bath (Polya.returnProb d) h.bitsPerRewrite r₀
        (deriv (deriv (vEffGreen L d)) r₀) m δ₀ Δv ε dt))) ↔
    d = 3 := by
  have hland : 0 < bath.kT * Real.log 2 := mul_pos bath.kT_pos (Real.log_pos one_lt_two)
  have hb_nn : 0 ≤ h.bitsPerRewrite := le_trans zero_le_one h.one_le_bits
  constructor
  · rintro ⟨r₀, hr₀, hcrit, hHeatBdd⟩
    have hBitsBdd :
        BddAbove (Set.range (maintenanceBits (Polya.returnProb d) h.bitsPerRewrite r₀
          (deriv (deriv (vEffGreen L d)) r₀) m δ₀ Δv ε dt)) :=
      (bddAbove_range_const_mul_iff hland _).mp hHeatBdd
    have hSplit := (bddAbove_range_add_iff_of_nonneg
      (fun N => overwriteBits_nonneg (Polya.returnProb_nonneg d) hb_nn N)
      (fun N => instabilityBits_nonneg hm hδ₀.le hΔv.le hε
        (mul_nonneg (Nat.cast_nonneg N) hdt.le))).mp hBitsBdd
    have hd_ge3 : 3 ≤ d :=
      (overwriteBits_polya_bounded_iff h.one_le_bits).mp hSplit.1
    have hd_lt4 : d < 4 :=
      (L2_green_instability_bounded_iff hd hL hm hδ₀ hΔv hε hdt).mp ⟨r₀, hr₀, hcrit, hSplit.2⟩
    omega
  · rintro rfl
    have hOvBdd : BddAbove (Set.range (overwriteBits (Polya.returnProb 3) h.bitsPerRewrite)) :=
      (overwriteBits_polya_bounded_iff h.one_le_bits).mpr (le_refl 3)
    obtain ⟨r₀, hr₀, hcrit, hInstBdd⟩ :=
      (L2_green_instability_bounded_iff (d := 3) (by omega) hL hm hδ₀ hΔv hε hdt).mpr (by omega)
    refine ⟨r₀, hr₀, hcrit, ?_⟩
    have hBitsBdd :
        BddAbove (Set.range (maintenanceBits (Polya.returnProb 3) h.bitsPerRewrite r₀
          (deriv (deriv (vEffGreen L 3)) r₀) m δ₀ Δv ε dt)) :=
      (bddAbove_range_add_iff_of_nonneg
        (fun N => overwriteBits_nonneg (Polya.returnProb_nonneg 3) hb_nn N)
        (fun N => instabilityBits_nonneg hm hδ₀.le hΔv.le hε
          (mul_nonneg (Nat.cast_nonneg N) hdt.le))).mpr ⟨hOvBdd, hInstBdd⟩
    exact (bddAbove_range_const_mul_iff hland _).mpr hBitsBdd

/-- **Constructive `RecordPrice.PhysicalRecord` realization of `record_maintenance_polya_green_bounded_iff_d3`:**
Wires `CleanOverwriteHypothesis.ofPhysicalRecord` directly into the discharged Polya + Green's-potential
headline theorem. -/
theorem record_maintenance_polya_green_ofPhysicalRecord_iff_d3
    {Mem : Type*} [DecidableEq Mem] [Fintype Mem] {d : ℕ} (hd : 1 ≤ d)
    {bath : Landauer.ThermalBath} (rec : RecordPrice.PhysicalRecord Mem bath)
    (hUniform : rec.run.UniformCellReset)
    {L m δ₀ Δv ε dt : ℝ}
    (hL : 0 < L) (hm : 0 < m) (hδ₀ : 0 < δ₀) (hΔv : 0 < Δv) (hε : 0 < ε) (hdt : 0 < dt) :
    (∃ r₀ : ℝ, 0 < r₀ ∧ deriv (vEffGreen L d) r₀ = 0 ∧
      BddAbove (Set.range (maintenanceHeat bath (Polya.returnProb d)
        (CleanOverwriteHypothesis.ofPhysicalRecord rec hUniform).bitsPerRewrite r₀
        (deriv (deriv (vEffGreen L d)) r₀) m δ₀ Δv ε dt))) ↔
    d = 3 :=
  record_maintenance_polya_green_bounded_iff_d3 hd bath
    (CleanOverwriteHypothesis.ofPhysicalRecord rec hUniform) hL hm hδ₀ hΔv hε hdt

/-- **Countermodel (`d = 4, L = √2, Δv = 0`):**
When radial velocity uncertainty vanishes (`Δv = 0`), the `d = 3` biconditional is **FALSE**:
at `d = 4` and `L = √2`, every positive radius `r₀ > 0` is a flat critical point of `vEffGreen (√2) 4`
(`V_eff' = 0`, `V_eff'' = 0`), `Polya.returnProb 4` is summable, and `maintenanceHeat` stays
uniformly bounded above! This proves `hΔv : 0 < Δv` (or generic `L² ≠ 2`) is load-bearing. -/
theorem countermodel_d4_zero_vel_spread (bath : Landauer.ThermalBath)
    (h : CleanOverwriteHypothesis bath) {r₀ m δ₀ ε dt : ℝ}
    (hr₀ : 0 < r₀) (hm : 0 < m) (hδ₀ : 0 < δ₀) (hε : 0 < ε) (hdt : 0 < dt) :
    deriv (vEffGreen (Real.sqrt 2) 4) r₀ = 0 ∧
    deriv (deriv (vEffGreen (Real.sqrt 2) 4)) r₀ = 0 ∧
    BddAbove (Set.range (maintenanceHeat bath (Polya.returnProb 4) h.bitsPerRewrite r₀
      (deriv (deriv (vEffGreen (Real.sqrt 2) 4)) r₀) m δ₀ 0 ε dt)) := by
  have hfun : vEffGreen (Real.sqrt 2) 4 = vEff (Real.sqrt 2) 4 :=
    funext (vEffGreen_of_ge_three (by omega) (Real.sqrt 2))
  have hL2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hflat := (ehrenfest_d4_degenerate (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))).2.1
    hL2 r₀ hr₀
  rw [hfun]
  refine ⟨hflat.2.1, hflat.2.2, ?_⟩
  rw [hflat.2.2]
  have hland : 0 < bath.kT * Real.log 2 := mul_pos bath.kT_pos (Real.log_pos one_lt_two)
  have hb_nn : 0 ≤ h.bitsPerRewrite := le_trans zero_le_one h.one_le_bits
  have hOvBdd : BddAbove (Set.range (overwriteBits (Polya.returnProb 4) h.bitsPerRewrite)) :=
    (overwriteBits_polya_bounded_iff h.one_le_bits).mpr (by omega)
  have hInstBdd : BddAbove (Set.range (fun N : ℕ =>
      instabilityBits r₀ 0 m δ₀ 0 ε ((N : ℝ) * dt))) :=
    (instabilityBits_zero_curv_zero_dv_bounded r₀ m δ₀ ε dt).2
  have hBitsBdd : BddAbove (Set.range (maintenanceBits (Polya.returnProb 4) h.bitsPerRewrite r₀
      0 m δ₀ 0 ε dt)) :=
    (bddAbove_range_add_iff_of_nonneg
      (fun N => overwriteBits_nonneg (Polya.returnProb_nonneg 4) hb_nn N)
      (fun N => instabilityBits_nonneg hm hδ₀.le le_rfl hε
        (mul_nonneg (Nat.cast_nonneg N) hdt.le))).mpr ⟨hOvBdd, hInstBdd⟩
  exact (bddAbove_range_const_mul_iff hland _).mpr hBitsBdd

/-- **Honest `Δv = 0` classification (`record_maintenance_polya_green_zero_dv_iff`):**
When radial velocity uncertainty vanishes (`Δv = 0`), bounded `maintenanceHeat` under
`Polya.returnProb d` and `vEffGreen L d` holds **if and only if `d = 3 ∨ (d = 4 ∧ L² = 2)`**.
Thus for generic angular momentum (`L² ≠ 2`), `d = 3` is still uniquely selected even at `Δv = 0`;
at the fine-tuned `L² = 2` manifold, `d = 4` escapes unless `Δv > 0`. -/
theorem record_maintenance_polya_green_zero_dv_iff {d : ℕ} (hd : 1 ≤ d)
    (bath : Landauer.ThermalBath) (h : CleanOverwriteHypothesis bath)
    {L m δ₀ ε dt : ℝ}
    (hL : 0 < L) (hm : 0 < m) (hδ₀ : 0 < δ₀) (hε : 0 < ε) (hdt : 0 < dt) :
    (∃ r₀ : ℝ, 0 < r₀ ∧ deriv (vEffGreen L d) r₀ = 0 ∧
      BddAbove (Set.range (maintenanceHeat bath (Polya.returnProb d) h.bitsPerRewrite r₀
        (deriv (deriv (vEffGreen L d)) r₀) m δ₀ 0 ε dt))) ↔
    d = 3 ∨ (d = 4 ∧ L ^ 2 = 2) := by
  have hland : 0 < bath.kT * Real.log 2 := mul_pos bath.kT_pos (Real.log_pos one_lt_two)
  have hb_nn : 0 ≤ h.bitsPerRewrite := le_trans zero_le_one h.one_le_bits
  constructor
  · rintro ⟨r₀, hr₀, hcrit, hHeatBdd⟩
    have hBitsBdd :
        BddAbove (Set.range (maintenanceBits (Polya.returnProb d) h.bitsPerRewrite r₀
          (deriv (deriv (vEffGreen L d)) r₀) m δ₀ 0 ε dt)) :=
      (bddAbove_range_const_mul_iff hland _).mp hHeatBdd
    have hSplit := (bddAbove_range_add_iff_of_nonneg
      (fun N => overwriteBits_nonneg (Polya.returnProb_nonneg d) hb_nn N)
      (fun N => instabilityBits_nonneg hm hδ₀.le le_rfl hε
        (mul_nonneg (Nat.cast_nonneg N) hdt.le))).mp hBitsBdd
    have hd_ge3 : 3 ≤ d :=
      (overwriteBits_polya_bounded_iff h.one_le_bits).mp hSplit.1
    have hs_nn : 0 ≤ deriv (deriv (vEffGreen L d)) r₀ :=
      (instabilityBits_bounded_iff_curv_nonneg_of_zero_dv hm hδ₀ hε hdt).mp hSplit.2
    have hfun : vEffGreen L d = vEff L (d : ℝ) := funext (vEffGreen_of_ge_three hd_ge3 L)
    rw [hfun] at hcrit hs_nn
    rw [vEff_second_deriv_at_crit hr₀ hcrit] at hs_nn
    have hd2 : 0 < (d : ℝ) - 2 := by
      have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge3
      linarith
    have hpow : 0 < r₀ ^ (-(d : ℝ)) := Real.rpow_pos_of_pos hr₀ _
    have h4_ge : (d : ℝ) ≤ 4 := by
      by_contra hgt
      have hgt' : 4 < (d : ℝ) := lt_of_not_ge hgt
      have hneg : ((d : ℝ) - 2) * (4 - (d : ℝ)) * r₀ ^ (-(d : ℝ)) < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hd2 (by linarith)) hpow
      linarith
    have hd_le4 : d ≤ 4 := by exact_mod_cast h4_ge
    have hcases : d = 3 ∨ d = 4 := by omega
    rcases hcases with rfl | rfl
    · exact Or.inl rfl
    · refine Or.inr ⟨rfl, ?_⟩
      by_contra hL2
      exact (ehrenfest_d4_degenerate hL).1 hL2 r₀ hr₀ (by simpa using hcrit)
  · rintro (rfl | ⟨rfl, hL2⟩)
    · have hOvBdd : BddAbove (Set.range (overwriteBits (Polya.returnProb 3) h.bitsPerRewrite)) :=
        (overwriteBits_polya_bounded_iff h.one_le_bits).mpr (le_refl 3)
      obtain ⟨r₀, hr₀, hcrit, hpos⟩ :=
        (ehrenfest_green_stable_iff (d := 3) (by omega) hL).mpr (by omega)
      have hInstBdd : BddAbove (Set.range (fun N : ℕ =>
          instabilityBits r₀ (deriv (deriv (vEffGreen L 3)) r₀) m δ₀ 0 ε ((N : ℝ) * dt))) :=
        (instabilityBits_bounded_iff_curv_nonneg_of_zero_dv hm hδ₀ hε hdt).mpr hpos.le
      refine ⟨r₀, hr₀, hcrit, ?_⟩
      have hBitsBdd := (bddAbove_range_add_iff_of_nonneg
        (fun N => overwriteBits_nonneg (Polya.returnProb_nonneg 3) hb_nn N)
        (fun N => instabilityBits_nonneg hm hδ₀.le le_rfl hε
          (mul_nonneg (Nat.cast_nonneg N) hdt.le))).mpr ⟨hOvBdd, hInstBdd⟩
      exact (bddAbove_range_const_mul_iff hland _).mpr hBitsBdd
    · have hfun : vEffGreen L 4 = vEff L 4 := funext (vEffGreen_of_ge_three (by omega) L)
      have hflat := (ehrenfest_d4_degenerate hL).2.1 hL2 1 zero_lt_one
      refine ⟨1, zero_lt_one, ?_, ?_⟩
      · rw [hfun]; exact hflat.2.1
      · rw [hfun, hflat.2.2]
        have hOvBdd : BddAbove (Set.range (overwriteBits (Polya.returnProb 4) h.bitsPerRewrite)) :=
          (overwriteBits_polya_bounded_iff h.one_le_bits).mpr (by omega)
        have hInstBdd := (instabilityBits_zero_curv_zero_dv_bounded 1 m δ₀ ε dt).2
        have hBitsBdd := (bddAbove_range_add_iff_of_nonneg
          (fun N => overwriteBits_nonneg (Polya.returnProb_nonneg 4) hb_nn N)
          (fun N => instabilityBits_nonneg hm hδ₀.le le_rfl hε
            (mul_nonneg (Nat.cast_nonneg N) hdt.le))).mpr ⟨hOvBdd, hInstBdd⟩
        exact (bddAbove_range_const_mul_iff hland _).mpr hBitsBdd

/-- **Legacy parametric local-CLT / `d ≥ 3`-potential form (`record_maintenance_bounded_iff_d3`):**
Retained for downstream compatibility with `Unification.Interlock`, `Unification.PolyaReturns`,
and `Unification.ResetFromCollisions`. Prefer `record_maintenance_polya_green_bounded_iff_d3`
(which discharges `hp` via `Unification.Polya` and uses the true `d = 1, 2` radial Green's
potentials `vEffGreen`). -/
theorem record_maintenance_bounded_iff_d3 {d : ℕ} (_hd : 1 ≤ d)
    (bath : Landauer.ThermalBath) (h : CleanOverwriteHypothesis bath)
    {L m c₁ c₂ δ₀ Δv ε dt : ℝ}
    (hL : 0 < L) (hm : 0 < m) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hδ₀ : 0 < δ₀) (hΔv : 0 < Δv) (hε : 0 < ε) (hdt : 0 < dt)
    {p : ℕ → ℝ} (hp_nonneg : ∀ n, 0 ≤ p n)
    (hp : ∀ᶠ n : ℕ in atTop,
      c₁ * (n : ℝ) ^ (-((d : ℝ) / 2)) ≤ p n ∧ p n ≤ c₂ * (n : ℝ) ^ (-((d : ℝ) / 2))) :
    (∃ r₀ : ℝ, 0 < r₀ ∧ deriv (vEff L (d : ℝ)) r₀ = 0 ∧
      BddAbove (Set.range (maintenanceHeat bath p h.bitsPerRewrite r₀
        (deriv (deriv (vEff L (d : ℝ))) r₀) m δ₀ Δv ε dt))) ↔
    d = 3 := by
  have hland : 0 < bath.kT * Real.log 2 := mul_pos bath.kT_pos (Real.log_pos one_lt_two)
  have hb_nn : 0 ≤ h.bitsPerRewrite := le_trans zero_le_one h.one_le_bits
  constructor
  · rintro ⟨r₀, hr₀, hcrit, hHeatBdd⟩
    have hBitsBdd :
        BddAbove (Set.range (maintenanceBits p h.bitsPerRewrite r₀
          (deriv (deriv (vEff L (d : ℝ))) r₀) m δ₀ Δv ε dt)) :=
      (bddAbove_range_const_mul_iff hland _).mp hHeatBdd
    have hSplit := (bddAbove_range_add_iff_of_nonneg
      (fun N => overwriteBits_nonneg hp_nonneg hb_nn N)
      (fun N => instabilityBits_nonneg hm hδ₀.le hΔv.le hε
        (mul_nonneg (Nat.cast_nonneg N) hdt.le))).mp hBitsBdd
    -- Step 1 (L1): bounded overwrite bits force `2 < d`, hence `3 ≤ d`.
    have hd_gt2 : (2 : ℝ) < (d : ℝ) :=
      (overwriteBits_bounded_iff_dim_gt_two h.one_le_bits hc₁ hc₂ hp_nonneg hp).mp hSplit.1
    have hd_ge3_nat : 3 ≤ d := by
      have : 2 < d := by exact_mod_cast hd_gt2
      omega
    have hd_ge3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge3_nat
    -- Step 2 (L2): with `3 ≤ d`, bounded instability bits at `r₀` force `d < 4`.
    have hd_lt4 : (d : ℝ) < 4 :=
      (L2_ehrenfest_instability_bounded_iff hd_ge3 hL hm hδ₀ hΔv hε hdt).mp
        ⟨r₀, hr₀, hcrit, hSplit.2⟩
    have hd_lt4_nat : d < 4 := by exact_mod_cast hd_lt4
    omega
  · rintro rfl
    -- Step 1 (L1): `2 < 3` yields bounded overwrite bits.
    have hOvBdd : BddAbove (Set.range (overwriteBits p h.bitsPerRewrite)) :=
      (overwriteBits_bounded_iff_dim_gt_two h.one_le_bits hc₁ hc₂ hp_nonneg hp).mpr (by norm_num)
    -- Step 2 (L2): `3 ≤ 3` and `3 < 4` yield a critical radius `r₀ > 0` with bounded instability bits.
    obtain ⟨r₀, hr₀, hcrit, hInstBdd⟩ :=
      (L2_ehrenfest_instability_bounded_iff (d := (3 : ℝ)) (by norm_num) hL hm hδ₀ hΔv hε hdt).mpr
        (by norm_num)
    refine ⟨r₀, hr₀, hcrit, ?_⟩
    have hBitsBdd :
        BddAbove (Set.range (maintenanceBits p h.bitsPerRewrite r₀
          (deriv (deriv (vEff L (3 : ℝ))) r₀) m δ₀ Δv ε dt)) :=
      (bddAbove_range_add_iff_of_nonneg
        (fun N => overwriteBits_nonneg hp_nonneg hb_nn N)
        (fun N => instabilityBits_nonneg hm hδ₀.le hΔv.le hε
          (mul_nonneg (Nat.cast_nonneg N) hdt.le))).mpr ⟨hOvBdd, hInstBdd⟩
    exact (bddAbove_range_const_mul_iff hland _).mpr hBitsBdd

/-- **Non-circular registrar realization (`record_maintenance_registrar_heat_bounded_imp_d3`):**
For any family `runs : ℝ → ℕ → RecordPrice.FiniteRegistrarRun Cell bath` whose erased bits cover
`maintenanceBits (Polya.returnProb d) ... N` (`hLower`), with **no** circular upper-overhead
sandwich assumption `totalHeat ≤ C · maintenanceHeat`:
1. `(runs r₀ N).totalHeat ≥ maintenanceHeat ... N` at every horizon `N` (by Landauer's principle,
   `TimeFromReversibleWhole.landauer_of_merged_bits`), and
2. bounded total registrar heat at a circular equilibrium of `vEffGreen L d` forces `d = 3`.
(Note: a converse `d = 3 → BddAbove totalHeat` cannot hold for an arbitrary `runs` without
either constructing an explicit Landauer-efficient registrar or assuming an upper overhead bound
`totalHeat ≤ C · maintenanceHeat`, which was the circular sandwich removed here.) -/
theorem record_maintenance_registrar_heat_bounded_imp_d3
    {Cell : Type*} [DecidableEq Cell] [Fintype Cell] {d : ℕ} (hd : 1 ≤ d)
    (bath : Landauer.ThermalBath) (h : CleanOverwriteHypothesis bath)
    {L m δ₀ Δv ε dt : ℝ}
    (hL : 0 < L) (hm : 0 < m)
    (hδ₀ : 0 < δ₀) (hΔv : 0 < Δv) (hε : 0 < ε) (hdt : 0 < dt)
    (runs : ℝ → ℕ → RecordPrice.FiniteRegistrarRun Cell bath)
    (hLower : ∀ r₀ N,
      maintenanceBits (Polya.returnProb d) h.bitsPerRewrite r₀
        (deriv (deriv (vEffGreen L d)) r₀) m δ₀ Δv ε dt N ≤
        (runs r₀ N).erasedBits) :
    (∀ r₀ N,
      maintenanceHeat bath (Polya.returnProb d) h.bitsPerRewrite r₀
        (deriv (deriv (vEffGreen L d)) r₀) m δ₀ Δv ε dt N ≤ (runs r₀ N).totalHeat) ∧
    ((∃ r₀ : ℝ, 0 < r₀ ∧ deriv (vEffGreen L d) r₀ = 0 ∧
      BddAbove (Set.range (fun N => (runs r₀ N).totalHeat))) → d = 3) := by
  have hFloor : ∀ r₀ N,
      maintenanceHeat bath (Polya.returnProb d) h.bitsPerRewrite r₀
        (deriv (deriv (vEffGreen L d)) r₀) m δ₀ Δv ε dt N ≤ (runs r₀ N).totalHeat :=
    fun r₀ N => (TimeFromReversibleWhole.landauer_of_merged_bits (runs r₀ N) (hLower r₀ N)).2
  refine ⟨hFloor, ?_⟩
  rintro ⟨r₀, hr₀, hcrit, ⟨B, hB⟩⟩
  refine (record_maintenance_polya_green_bounded_iff_d3 hd bath h hL hm hδ₀ hΔv hε hdt).mp ?_
  refine ⟨r₀, hr₀, hcrit, ⟨B, ?_⟩⟩
  rintro _ ⟨N, rfl⟩
  exact (hFloor r₀ N).trans (hB ⟨N, rfl⟩)

/-- **Load-bearing necessity of `hΔv : 0 < Δv` at `d = 4` (`d4_zero_velocity_spread_bounded_instability`):**
At `d = 4` and `L = √2`, every radius `r₀ > 0` (in particular `r₀ = 1`) has `V_eff'(r₀) = 0` and
`s = V_eff''(r₀) = 0`. When initial radial-velocity spread vanishes (`Δv = 0`), `linearisedSpread`
stays constant equal to `δ₀` for all `t ≥ 0` and `instabilityBits` remains uniformly bounded for
all `N`. Thus excluding `d = 4` in `record_maintenance_bounded_iff_d3` strictly depends on
positive ballistic velocity uncertainty `0 < Δv` rather than orbital curvature instability. -/
theorem d4_zero_velocity_spread_bounded_instability
    {m δ₀ ε dt : ℝ} (_hm : 0 < m) (_hδ₀ : 0 ≤ δ₀) (_hε : 0 < ε) (hdt : 0 ≤ dt) :
    let L : ℝ := Real.sqrt 2
    let r₀ : ℝ := 1
    let s : ℝ := deriv (deriv (vEff L 4)) r₀
    deriv (vEff L 4) r₀ = 0 ∧
    s = 0 ∧
    (∀ t : ℝ, 0 ≤ t → linearisedSpread s m δ₀ 0 t = δ₀) ∧
    BddAbove (Set.range (fun N : ℕ => instabilityBits r₀ s m δ₀ 0 ε (N * dt))) := by
  intro L r₀ s
  have hLpos : 0 < L := Real.sqrt_pos.mpr (by norm_num)
  have hLsq : L ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hdeg := (ehrenfest_d4_degenerate hLpos).2.1 hLsq 1 zero_lt_one
  have hcrit : deriv (vEff L 4) r₀ = 0 := hdeg.2.1
  have hs0 : s = 0 := hdeg.2.2
  have hspread : ∀ t : ℝ, 0 ≤ t → linearisedSpread s m δ₀ 0 t = δ₀ := by
    intro t _
    rw [hs0]
    simp [linearisedSpread]
  have hbdd : BddAbove (Set.range (fun N : ℕ => instabilityBits r₀ s m δ₀ 0 ε (N * dt))) := by
    refine ⟨Real.logb 2 ((coveredCellCount (max 0 (r₀ - δ₀ / 2)) (max 0 (r₀ + δ₀ / 2)) ε : ℕ) : ℝ), ?_⟩
    rintro _ ⟨N, rfl⟩
    unfold instabilityBits instabilityCells
    have hsp := hspread (N * dt) (mul_nonneg (Nat.cast_nonneg N) hdt)
    dsimp only [s] at hsp ⊢
    rw [hsp]
  exact ⟨hcrit, hs0, hspread, hbdd⟩

end

end Unification.RecordMaintenanceCost

-- Axiom audit for every theorem proved in Unification.RecordMaintenanceCost
#print axioms Unification.RecordMaintenanceCost.expectedRewrites_eq_sum_Iic
#print axioms Unification.RecordMaintenanceCost.expectedRewrites_nonneg
#print axioms Unification.RecordMaintenanceCost.expectedRewrites_mono
#print axioms Unification.RecordMaintenanceCost.overwriteBits_nonneg
#print axioms Unification.RecordMaintenanceCost.summable_iff_bddAbove_expectedRewrites
#print axioms Unification.RecordMaintenanceCost.CleanOverwriteHypothesis.heatPerRewrite_ge_landauer
#print axioms Unification.RecordMaintenanceCost.CleanOverwriteHypothesis.heatPerRewrite_pos
#print axioms Unification.RecordMaintenanceCost.bddAbove_range_const_mul_iff
#print axioms Unification.RecordMaintenanceCost.expectedOverwriteHeat_ge_landauer
#print axioms Unification.RecordMaintenanceCost.L1_overwrite_heat_bounded_iff
#print axioms Unification.RecordMaintenanceCost.expectedRewrites_polya_eq_expectedVisits
#print axioms Unification.RecordMaintenanceCost.L1_polya_overwrite_heat_bounded_iff
#print axioms Unification.RecordMaintenanceCost.overwriteBits_polya_bounded_iff
#print axioms Unification.RecordMaintenanceCost.overwriteBits_bounded_iff_dim_gt_two
#print axioms Unification.RecordMaintenanceCost.L1_overwrite_heat_bounded_iff_isEquivalent
#print axioms Unification.RecordMaintenanceCost.registrar_overwrite_heat_bounded_imp_dim_gt_two
#print axioms Unification.RecordMaintenanceCost.coveredCellFinset_eq_image
#print axioms Unification.RecordMaintenanceCost.coveredCellCount_bounds
#print axioms Unification.RecordMaintenanceCost.refresh_bits_landauer_bound
#print axioms Unification.RecordMaintenanceCost.linearisedSol_ode
#print axioms Unification.RecordMaintenanceCost.unstable_eigenmode_eq_linearisedSol
#print axioms Unification.RecordMaintenanceCost.linearisedSpread_nonneg
#print axioms Unification.RecordMaintenanceCost.linearisedFlow_image_eq_Icc
#print axioms Unification.RecordMaintenanceCost.instabilityCells_only_nonneg_cells
#print axioms Unification.RecordMaintenanceCost.instabilityCells_eq_image_inter_Ici
#print axioms Unification.RecordMaintenanceCost.instabilityBits_nonneg
#print axioms Unification.RecordMaintenanceCost.instabilityBits_landauer_bound
#print axioms Unification.RecordMaintenanceCost.maintenanceHeat_le_overwrite_plus_refresh_heat
#print axioms Unification.RecordMaintenanceCost.unstable_eigenmode_bits_ge
#print axioms Unification.RecordMaintenanceCost.instabilityBits_neg_curv_rate
#print axioms Unification.RecordMaintenanceCost.instabilityBits_pos_curv_bounded
#print axioms Unification.RecordMaintenanceCost.instabilityBits_zero_curv_marginal
#print axioms Unification.RecordMaintenanceCost.instabilityBits_zero_curv_zero_dv_bounded
#print axioms Unification.RecordMaintenanceCost.instabilityBits_bounded_iff_curv_nonneg_of_zero_dv
#print axioms Unification.RecordMaintenanceCost.instabilityBits_bounded_iff_curv_pos
#print axioms Unification.RecordMaintenanceCost.L2_ehrenfest_instability_d4_marginal
#print axioms Unification.RecordMaintenanceCost.L2_ehrenfest_instability_gt_four
#print axioms Unification.RecordMaintenanceCost.L2_ehrenfest_instability_bounded_iff
#print axioms Unification.RecordMaintenanceCost.L2_green_instability_bounded_iff
#print axioms Unification.RecordMaintenanceCost.bddAbove_range_add_iff_of_nonneg
#print axioms Unification.RecordMaintenanceCost.record_maintenance_polya_green_bounded_iff_d3
#print axioms Unification.RecordMaintenanceCost.record_maintenance_polya_green_ofPhysicalRecord_iff_d3
#print axioms Unification.RecordMaintenanceCost.countermodel_d4_zero_vel_spread
#print axioms Unification.RecordMaintenanceCost.record_maintenance_polya_green_zero_dv_iff
#print axioms Unification.RecordMaintenanceCost.record_maintenance_bounded_iff_d3
#print axioms Unification.RecordMaintenanceCost.record_maintenance_registrar_heat_bounded_imp_d3
#print axioms Unification.RecordMaintenanceCost.d4_zero_velocity_spread_bounded_instability
