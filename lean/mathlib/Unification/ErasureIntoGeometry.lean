import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Unification.TimeFromReversibleWhole
import Unification.MeasuredSpacetime
import Unification.BlackHole
import Unification.Cosmology
import Unification.Interlock

/-!
# Erasure Into Geometry: Cut Information Flow Into Horizon Area

This module formalizes how logical erasure at a finite cut is written into horizon geometry:
information erased by a finite cut does not disappear; global injectivity of the joint dynamics
exports it to the unread whole (`TimeFromReversibleWhole.erased_goes_to_whole_inj`, requiring
no surjectivity/bijectivity of the whole), Landauer's principle prices each merged bit at
`≥ k_B T ln 2` (`CutStepThermodynamicModel.landauer_heat_ge_updateCutTime` /
`landauer_per_merge`), and a balanced Jacobson horizon ledger (`MeasuredSpacetime.LedgerBalances`)
records that heat flux as a horizon area increase of at least `4 ln 2 · l_P²` per bit.

## Prior art and narrowed scope of claims

- **Part 1 (`erasure_raises_horizon_area`, `erasure_raises_horizon_area_update` — algebraic
  formalisation of known prior art, NOT a new physical derivation):**
  Combining Landauer's principle (`δQ ≥ k_B T ln 2` per erased bit) with Jacobson's (1995) local
  Rindler horizon thermodynamics (`δQ = T η δA`, `η = 1 / (4 ħ G)`) to deduce a horizon area
  increase `δA ≥ 4 ln 2 · l_P²` per erased bit is established prior art:
  - J.-W. Lee, H.-C. Kim, and J. Lee, *Gravity from quantum information*,
    arXiv:1001.5445, J. Korean Phys. Soc. **63** (2013) 1094–1098 (`10.3938/jkps.63.1094`).
  - H.-C. Kim, J.-W. Lee, and J. Lee, *Black hole as an information eraser*,
    Mod. Phys. Lett. A **25** (2010) 1581–1594 (`10.1142/S0217732310033347`).
  - D. D. Song and E. Winstanley, *Information erasure and the generalized second law of black
    hole thermodynamics*, arXiv:gr-qc/0009083, Int. J. Theor. Phys. **47** (2008) 1692–1698
    (`10.1007/s10773-007-9610-0`).
  - B. Bagchi, A. Ghosh, and S. Sen, *Landauer's principle and black hole area quantization*,
    Gen. Relativ. Gravit. **56** (2024) (`10.1007/s10714-024-03296-8`).
  - J. M. Isidro, B. Koch, and Á. Rincón, *Landauer entropy of spacetime*, arXiv:2605.22172 (2026).
  Here Part 1 formalizes that known algebraic link (`k_B T ln 2 · b ≤ T η δA ⟹ 4 ln 2 · l_P² · b
  ≤ δA`) inside `TimeFromReversibleWhole` + `MeasuredSpacetime` with zero extra constants
  (`l_P² = ħ · Jacobson.newtonG ħ η = 1 / (4 η)`). Both the update-sensitive
  `CutStepThermodynamicModel` form (`erasure_raises_horizon_area_update`, where `updateCutTime ≤
  erasedBits` is proved rather than postulated) and the legacy `cutTime` forms are provided.
- **Part 2 (`no_silent_discard`, `no_silent_discard_clean`, `no_silent_discard_update` —
  conditional accounting corollary):**
  **Explicit assumption caveat:** `RenormalizationMap` *assumes* (via `bridge` + `heat_exported`)
  the physically contested identification that coarse-graining / renormalization incurs physical
  Landauer heat exported across the horizon (cf. the critiques of equating epistemic
  coarse-graining with physical Landauer erasure in M. Hemmo & O. Shenker 2019,
  `10.1016/j.shpsb.2019.07.001`; R. E. Kastner & A. Schlatter 2024, `10.3390/math12020206`;
  J. D. Norton 2026, `10.1017/psa.2026.10221`). Under those explicit assumptions and a balanced
  horizon ledger, zero exported heat or zero area change forces zero merges; conjunct 4
  (`erased_goes_to_whole_inj`) is an independent export property of any globally injective joint
  map `F` (no surjectivity needed; `no_silent_discard_clean` omits this unrelated conjunct).
- **Part 3 (`turbulent_erasure_area_growth_interlock`):**
  Direct algebraic composition with `Unification.Interlock.cut_clock_interlock`, converting the
  Smarr/Hawking heat chain into a four-term area chain (`horizonArea < (ln 2 / 32) Re^(9/4) l_P²
  ≤ 4 ln 2 l_P² ΔcutTime ≤ δA`); inherits every premise and CONJECTURE label of `Interlock`.
- **Part 4 (`cosmic_erasure_bounds_horizon_area_per_hubble_time` &
  `cosmic_erasure_bounds_horizon_area_growth_integral` — formalisation of cosmological-horizon
  Landauer accounting, citing prior art):**
  Applying Landauer's principle to the cosmological apparent horizon and comparing erased bits
  against Misner–Sharp energy / horizon area growth is established prior art:
  - O. Trivedi, *Landauer's principle and information at the cosmological horizon*,
    arXiv:2407.15231 (2024).
  - B. Vakili, *Landauer erasure and horizon information in an expanding universe*,
    arXiv:2611.18879 (2026).
  - M. Cortês and A. R. Liddle, *Hawking evaporation and the Landauer Principle*,
    arXiv:2407.08777 (2024).
  - J. M. Isidro, B. Koch, and Á. Rincón, *Landauer entropy of spacetime*, arXiv:2605.22172 (2026).
  **Equilibrium vs. non-equilibrium tension with `SliceVsContainerDelta`:** Part 4 assumes the
  *equilibrium* Cai–Kim apparent-horizon balance (`apparentHeatFlux = reg.minHeat (deriv
  apparentBits)`, i.e. zero non-equilibrium horizon entropy production `σ_irr = 0`), placing the
  cut's erasure heat *inside* `apparentHeatFlux` (`stepRun.totalHeat ≤ apparentHeatFlux * t_H`).
  By contrast, `SliceVsContainerDelta` models non-equilibrium horizon drag `σ_irr > 0` *outside*
  `apparentHeatFlux` (and proves bulk/turbulent sourcing of `ε ~ 0.1` fails by 17–35 orders of
  magnitude). Part 4 is therefore a conditional equilibrium accounting bound, not a bulk-sourcing
  claim for dark energy.
- **Part 5 (Countermodels — fixed witnesses):**
  - `countermodel_unbalanced_ledger_breaks_area_bound` uses a genuine 1-bit **clean-overwrite**
    cut (`u _ o = o`) on the Bernoulli shift (NOT the reversible XOR gate), erasing `1` full bit
    of `updateCutTime` in tick `1 → 2` with `δQ ≥ k_B T ln 2` yet `δA = 0` on a non-Einstein
    measurer.
  - `countermodel_reversible_cut_zero_area` uses a genuinely **reversible** (slice-bijective AND
    globally bijective `jointStep`) XOR/CNOT cut (`u m o = xor m o`) on the Bernoulli shift:
    `updateCutTime = 0` for all `t`, admitting a zero-heat `UpdateCutThermodynamicBridge` and
    `δA = 0` on `vacuumMeasurer`.

## Epistemic status and framing

- **Whole to record:** Every theorem is a mathematical statement about finite cuts, their
  records, finite-memory registrars, and horizon area functionals. The whole carries no spatial
  dimension; horizon-area inequalities require only a `ForwardWhole` (`T : Omega → Omega`), and
  erased-distinction export requires only an injective joint map (`InjectiveWhole` / `Function.Injective F`).
- **Explicit bridges and CONJECTURE labels:**
  - Jacobson's local Clausius equivalence (`MeasuredSpacetime.einstein_iff_all_ledgers_balance`)
    and Cai–Kim's apparent-horizon Friedmann equivalence
    (`Cosmology.apparent_registration_iff_friedmann_raychaudhuri`) are established results
    cited from those modules.
  - **CONJECTURE (cut-to-horizon export):** Identifying the Landauer heat dissipated by a
    finite cut's registrar with heat flux exported across a bounding local Rindler horizon
    (`totalHeat ≤ m.deltaQ k`) or cosmological apparent horizon
    (`totalHeat ≤ apparentHeatFlux U t * hubbleTime U t`) goes beyond Jacobson (1995) and
    Cai–Kim (2005) and enters as an explicit hypothesis of each theorem.
  - **CONJECTURE (turbulent / cosmic horizon identification):** Applying the balanced local
    horizon ledger at `T = k_B T_H` (resolution `ℓ = 2 r_s`) to a 3D turbulent cut (`Interlock`)
    or identifying sub-cutoff renormalization erasures with the FLRW apparent-horizon matter
    heat flux carries the same **CONJECTURE** status as `Interlock` and `Cosmology`.
-/

namespace Unification.ErasureIntoGeometry

open Filter MeasureTheory Set
open scoped BigOperators Topology
open Unification.Jacobson
open Unification.MeasuredSpacetime
open Unification.TimeFromReversibleWhole
open Unification.BlackHole
open Unification.Cosmology
open Unification.Interlock
open Unification.RecordMaintenanceCost
open Unification.LedgerOrbit
open Unification.PhysicalMatMulFloor

noncomputable section

/-! ## Section 1: Erasure Raises Horizon Area (Formalisation of Lee–Kim–Lee 2010/2013) -/

/-- Planck area `l_P² = ħ · G_N = 1 / (4 η)` derived directly from a `MeasuredSpacetime.Measurer`
via `Jacobson.newtonG m.ħ m.η = 1 / (4 ħ η)` with no new constants. -/
def measurerPlanckArea {d : ℕ} (m : Measurer d) : ℝ :=
  m.ħ * newtonG m.ħ m.η

/-- `measurerPlanckArea m` simplifies identically to `1 / (4 η)`. -/
theorem measurerPlanckArea_eq_inv_four_eta {d : ℕ} (m : Measurer d) :
    measurerPlanckArea m = 1 / (4 * m.η) := by
  unfold measurerPlanckArea newtonG
  field_simp [m.ħ_pos.ne', m.η_pos.ne']

/-- `measurerPlanckArea m` is strictly positive. -/
theorem measurerPlanckArea_pos {d : ℕ} (m : Measurer d) :
    0 < measurerPlanckArea m := by
  rw [measurerPlanckArea_eq_inv_four_eta]
  have hη := m.η_pos
  positivity

/-- Exact identity `ln 2 / η = 4 ln 2 · l_P²` with no extra constants. -/
theorem log_two_div_eta_eq_four_log_two_planckArea {d : ℕ} (m : Measurer d) :
    Real.log 2 / m.η = 4 * Real.log 2 * measurerPlanckArea m := by
  rw [measurerPlanckArea_eq_inv_four_eta]
  field_simp [m.η_pos.ne']

/-- Whenever a measurer's entropy density matches Bekenstein–Hawking / Jacobson
`m.η = BlackHole.jacobsonEta pc = c³ / (4 G ħ)`, `measurerPlanckArea m` equals
`BlackHole.planckArea pc = ħ G / c³` identically in all unit systems `(G, c, ħ, k_B)`. -/
theorem measurerPlanckArea_eq_blackHole_planckArea {d : ℕ} (m : Measurer d)
    (pc : PhysicalConstants) (hEta : m.η = jacobsonEta pc) :
    measurerPlanckArea m = planckArea pc := by
  rw [measurerPlanckArea_eq_inv_four_eta, hEta]
  unfold jacobsonEta planckArea
  field_simp [pc.hG.ne', pc.hc.ne', pc.hħ.ne']

/-- Exact area-per-heat relation on a balanced local Rindler horizon:
from `m.deltaQ k = m.temperature * m.η * m.deltaA k`, any heat lower bound
`m.temperature * Real.log 2 * b ≤ m.deltaQ k` yields `4 ln 2 · l_P² · b ≤ m.deltaA k`
with `T = m.temperature` cancelling identically. -/
theorem area_ge_of_balanced_ledger_heat {d : ℕ} (m : Measurer d)
    (hBal : LedgerBalances m) {k : Fin d → ℝ} (hk : IsNull k) {b : ℝ}
    (hHeat : m.bath.kT * Real.log 2 * b ≤ m.deltaQ k) :
    4 * Real.log 2 * measurerPlanckArea m * b ≤ m.deltaA k := by
  have hT_pos : 0 < m.temperature := temperature_pos m
  have hη_pos : 0 < m.η := m.η_pos
  have hLed : m.deltaQ k = m.temperature * m.η * m.deltaA k := hBal k hk
  rw [bath_kT, hLed] at hHeat
  have hmul : m.temperature * (Real.log 2 * b) ≤ m.temperature * (m.η * m.deltaA k) := by
    linarith
  have hηA : Real.log 2 * b ≤ m.η * m.deltaA k := le_of_mul_le_mul_left hmul hT_pos
  have hdiv : Real.log 2 * b / m.η ≤ m.deltaA k := (div_le_iff₀' hη_pos).mpr hηA
  have hrew : Real.log 2 * b / m.η = 4 * Real.log 2 * measurerPlanckArea m * b := by
    rw [← log_two_div_eta_eq_four_log_two_planckArea m]
    ring
  rwa [hrew] at hdiv

/-- **Part 1 (`erasure_raises_horizon_area`, formalising Lee–Kim–Lee 2010/2013):**
For a finite cut `C` of a reversible whole `W` inside a region bounded by a local Rindler
horizon `m : MeasuredSpacetime.Measurer d` whose ledger balances (`LedgerBalances m`), if a
finite-memory registrar step `stepRun` at the horizon temperature `m.bath` erases at least the
tick's `cutTime` increment (`cutTime W C (t + 1) - cutTime W C t ≤ stepRun.erasedBits`) and
exports its heat across the horizon along null generator `k` (`stepRun.totalHeat ≤ m.deltaQ k`),
then:
1. The exported heat satisfies Landauer's bound at the horizon temperature `T = m.temperature`:
   `k_B T ln 2 · (cutTime W C (t + 1) - cutTime W C t) ≤ m.deltaQ k`.
2. The horizon area increases by at least `4 ln 2 · l_P²` per erased bit:
   `4 ln 2 · l_P² · (cutTime W C (t + 1) - cutTime W C t) ≤ m.deltaA k`,
   with `l_P² = measurerPlanckArea m = ħ · Jacobson.newtonG ħ η` (no new constants).
3. In particular, if the cut erases at least `1` bit in the tick, then
   `k_B T ln 2 ≤ m.deltaQ k` and `4 ln 2 · l_P² ≤ m.deltaA k`.

Physical identification (CONJECTURE beyond Jacobson 1995): `stepRun.totalHeat ≤ m.deltaQ k`
models the export of the cut's Landauer erasure heat across the surrounding local horizon. -/
theorem erasure_raises_horizon_area {Omega O M Cell : Type*} {d : ℕ}
    [Fintype M] [DecidableEq Cell] [Fintype Cell]
    (W : ReversibleWhole Omega) (C : FiniteCut Omega O M)
    (m : Measurer d) (hBal : LedgerBalances m)
    {k : Fin d → ℝ} (hk : IsNull k)
    (t : ℕ) (stepRun : RecordPrice.FiniteRegistrarRun Cell m.bath)
    (hErased : cutTime W C (t + 1) - cutTime W C t ≤ stepRun.erasedBits)
    (hExport : stepRun.totalHeat ≤ m.deltaQ k) :
    m.bath.kT * Real.log 2 * (cutTime W C (t + 1) - cutTime W C t) ≤ m.deltaQ k ∧
    4 * Real.log 2 * measurerPlanckArea m * (cutTime W C (t + 1) - cutTime W C t) ≤ m.deltaA k ∧
    (1 ≤ cutTime W C (t + 1) - cutTime W C t →
      m.bath.kT * Real.log 2 ≤ m.deltaQ k ∧
      4 * Real.log 2 * measurerPlanckArea m ≤ m.deltaA k) := by
  have hLand := (landauer_of_merged_bits stepRun hErased).2
  have hQ : m.bath.kT * Real.log 2 * (cutTime W C (t + 1) - cutTime W C t) ≤ m.deltaQ k :=
    hLand.trans hExport
  have hA : 4 * Real.log 2 * measurerPlanckArea m * (cutTime W C (t + 1) - cutTime W C t) ≤
      m.deltaA k :=
    area_ge_of_balanced_ledger_heat m hBal hk hQ
  refine ⟨hQ, hA, fun hOne => ?_⟩
  have hLandPos : 0 ≤ m.bath.kT * Real.log 2 :=
    (mul_pos m.bath.kT_pos (Real.log_pos one_lt_two)).le
  have hAreaUnitPos : 0 ≤ 4 * Real.log 2 * measurerPlanckArea m := by
    have hlog := Real.log_pos one_lt_two
    have hlp := measurerPlanckArea_pos m
    positivity
  constructor
  · calc
      m.bath.kT * Real.log 2 = m.bath.kT * Real.log 2 * 1 := by ring
      _ ≤ m.bath.kT * Real.log 2 * (cutTime W C (t + 1) - cutTime W C t) :=
          mul_le_mul_of_nonneg_left hOne hLandPos
      _ ≤ m.deltaQ k := hQ
  · calc
      4 * Real.log 2 * measurerPlanckArea m = 4 * Real.log 2 * measurerPlanckArea m * 1 := by ring
      _ ≤ 4 * Real.log 2 * measurerPlanckArea m * (cutTime W C (t + 1) - cutTime W C t) :=
          mul_le_mul_of_nonneg_left hOne hAreaUnitPos
      _ ≤ m.deltaA k := hA

/-- **Part 1 (`erasure_raises_horizon_area_update` — Tier 1 `ForwardWhole` + update-sensitive
`updateCutTime` + derived `CutStepThermodynamicModel`, formalising Lee–Kim–Lee 2010/2013):**
Uses only a forward whole `W : Metatime.ForwardWhole Omega` and a physical step model
`CutStepThermodynamicModel W C m₀ m.bath` (so `updateCutTime ≤ erasedBits` is **derived** from
the Second Law, not postulated!). If `model.totalHeat t ≤ m.deltaQ k` across a balanced local
Rindler horizon (`LedgerBalances m`), then:
1. `m.bath.kT * Real.log 2 * updateCutTime W C m₀ t ≤ m.deltaQ k`,
2. `4 * Real.log 2 * measurerPlanckArea m * updateCutTime W C m₀ t ≤ m.deltaA k`.

The area conclusion is a scalar lower bound. Distinct erased records that share one heat can
share one area increment; this theorem does not supply distinguishable geometric states or a
decoder. Relocation of particular records into geometry is **CONJECTURE**.
Physical identification (CONJECTURE beyond Jacobson 1995): `model.totalHeat t ≤ m.deltaQ k`. -/
theorem erasure_raises_horizon_area_update {Omega O M : Type*} {d : ℕ}
    [Fintype M] [DecidableEq M]
    (W : Metatime.ForwardWhole Omega) (C : FiniteCut Omega O M) (m₀ : M)
    (m : Measurer d) (hBal : LedgerBalances m)
    {k : Fin d → ℝ} (hk : IsNull k)
    (model : CutStepThermodynamicModel W C m₀ m.bath) (t : ℕ)
    (hExport : model.totalHeat t ≤ m.deltaQ k) :
    m.bath.kT * Real.log 2 * updateCutTime W C m₀ t ≤ m.deltaQ k ∧
    4 * Real.log 2 * measurerPlanckArea m * updateCutTime W C m₀ t ≤ m.deltaA k := by
  have hQ : m.bath.kT * Real.log 2 * updateCutTime W C m₀ t ≤ m.deltaQ k :=
    (model.landauer_heat_ge_updateCutTime t).trans hExport
  exact ⟨hQ, area_ge_of_balanced_ledger_heat m hBal hk hQ⟩

/-- Cumulative `CutThermodynamicBridge` companion to `erasure_raises_horizon_area`,
directly invoking `TimeFromReversibleWhole.landauer_per_merge`. -/
theorem erasure_raises_horizon_area_of_bridge {Omega O M Cell : Type*} {d : ℕ}
    [Fintype M] [DecidableEq Cell] [Fintype Cell]
    (W : ReversibleWhole Omega) (C : FiniteCut Omega O M)
    (m : Measurer d) (hBal : LedgerBalances m)
    {k : Fin d → ℝ} (hk : IsNull k)
    (bridge : CutThermodynamicBridge W C Cell m.bath) (t : ℕ)
    (hExport : (bridge.run t).totalHeat ≤ m.deltaQ k) :
    m.bath.kT * Real.log 2 * cutTime W C t ≤ m.deltaQ k ∧
    4 * Real.log 2 * measurerPlanckArea m * cutTime W C t ≤ m.deltaA k := by
  have hLand := (landauer_per_merge W C bridge t).2.1
  have hQ : m.bath.kT * Real.log 2 * cutTime W C t ≤ m.deltaQ k := hLand.trans hExport
  exact ⟨hQ, area_ge_of_balanced_ledger_heat m hBal hk hQ⟩

/-- SI-units specialization of `erasure_raises_horizon_area`: when `m.η = BlackHole.jacobsonEta pc`,
the area floor is literally `4 * Real.log 2 * BlackHole.planckArea pc` per erased bit. -/
theorem erasure_raises_horizon_area_si {Omega O M Cell : Type*} {d : ℕ}
    [Fintype M] [DecidableEq Cell] [Fintype Cell]
    (pc : PhysicalConstants)
    (W : ReversibleWhole Omega) (C : FiniteCut Omega O M)
    (m : Measurer d) (hEta : m.η = jacobsonEta pc) (hBal : LedgerBalances m)
    {k : Fin d → ℝ} (hk : IsNull k)
    (t : ℕ) (stepRun : RecordPrice.FiniteRegistrarRun Cell m.bath)
    (hErased : cutTime W C (t + 1) - cutTime W C t ≤ stepRun.erasedBits)
    (hExport : stepRun.totalHeat ≤ m.deltaQ k) :
    m.bath.kT * Real.log 2 * (cutTime W C (t + 1) - cutTime W C t) ≤ m.deltaQ k ∧
    4 * Real.log 2 * planckArea pc * (cutTime W C (t + 1) - cutTime W C t) ≤ m.deltaA k := by
  have h := erasure_raises_horizon_area W C m hBal hk t stepRun hErased hExport
  rw [measurerPlanckArea_eq_blackHole_planckArea m pc hEta] at h
  exact ⟨h.1, h.2.1⟩

/-- **Einstein-region corollary via `MeasuredSpacetime.einstein_iff_all_ledgers_balance`:**
In any spacetime region `s : Geometry.Region X d` (`3 ≤ d`) obeying Einstein's field equation
with coupling `8π G_N = 8π / (4 ħ η)`, every local measurer's ledger balances automatically, so
erasure at a cut inside the region raises the local horizon area by `≥ 4 ln 2 · l_P²` per bit. -/
theorem erasure_raises_horizon_area_of_einstein {X Omega O M Cell CellR : Type*} {d : ℕ}
    (hd : 3 ≤ d) [Fintype M] [DecidableEq Cell] [Fintype Cell]
    (s : Geometry.Region X d) (ms : MeasurerField s)
    (reg : X → Registration.Registrar CellR)
    (hkT : ∀ x, (reg x).kT = (ms.measurer x).temperature)
    (hEin : ∃ Λ : ℝ, ∀ x : X,
      s.R x - ((1 / 2 : ℝ) * minkowskiTrace (s.R x)) • minkowskiMatrix d +
        Λ • minkowskiMatrix d =
        (8 * Real.pi * newtonG ms.ħ ms.η) • s.T x)
    (x : X) {k : Fin d → ℝ} (hk : IsNull k)
    (W : ReversibleWhole Omega) (C : FiniteCut Omega O M)
    (t : ℕ) (stepRun : RecordPrice.FiniteRegistrarRun Cell (ms.measurer x).bath)
    (hErased : cutTime W C (t + 1) - cutTime W C t ≤ stepRun.erasedBits)
    (hExport : stepRun.totalHeat ≤ (ms.measurer x).deltaQ k) :
    (ms.measurer x).bath.kT * Real.log 2 * (cutTime W C (t + 1) - cutTime W C t) ≤
      (ms.measurer x).deltaQ k ∧
    4 * Real.log 2 * measurerPlanckArea (ms.measurer x) *
      (cutTime W C (t + 1) - cutTime W C t) ≤ (ms.measurer x).deltaA k := by
  have hRegAll := (einstein_iff_all_ledgers_balance hd s ms reg hkT).mpr hEin
  have hBal : LedgerBalances (ms.measurer x) :=
    (registrationLedger_iff_ledger (ms.measurer x) (reg x) (hkT x)).mp (hRegAll x)
  have h := erasure_raises_horizon_area W C (ms.measurer x) hBal hk t stepRun hErased hExport
  exact ⟨h.1, h.2.1⟩

/-! ## Section 2: No Silent Discard — Renormalization Is Accounting, Not Ontology (H3) -/

/-- A coarse-graining ("renormalization map") acting as a finite cut `C : FiniteCut Omega O M`
on a reversible whole `W : ReversibleWhole Omega`, with a thermodynamic registrar bridge
`bridge` coupled to a surrounding local Rindler horizon `m : Measurer d` along null generator
`k` (`IsNull k`), exporting its erasure heat into `m.deltaQ k`.

Note: `LedgerBalances m` is intentionally kept outside this structure so that the same
interface can be tested under both balanced (Einstein) and unbalanced (non-Einstein) regions. -/
structure RenormalizationMap (Omega O M Cell : Type*) (d : ℕ)
    [Fintype M] [DecidableEq Cell] [Fintype Cell] where
  /-- Reversible whole carrying all fine-grained states without loss. -/
  W : ReversibleWhole Omega
  /-- Coarse-graining cut mapping fine observations into finite coarse memory `M`. -/
  C : FiniteCut Omega O M
  /-- Surrounding local Rindler horizon measurer. -/
  m : Measurer d
  /-- Null generator of the bounding local horizon. -/
  k : Fin d → ℝ
  /-- Proof that `k` is a null vector. -/
  hk : IsNull k
  /-- Thermodynamic registrar bridge pricing the cut's merged bits at `m.bath`. -/
  bridge : CutThermodynamicBridge W C Cell m.bath
  /-- Horizon export accounting at step `t`: the cut's cumulative erasure heat up to step `t`
  does not exceed the heat flux `m.deltaQ k` across the horizon (CONJECTURE beyond Jacobson). -/
  step : ℕ
  heat_exported : (bridge.run step).totalHeat ≤ m.deltaQ k

/-- Single-step coarse-graining ("renormalization step") pricing one tick `t → t + 1` of a
`FiniteCut` against a single-step `FiniteRegistrarRun` and exporting its heat across a local
Rindler horizon `m` along null generator `k`. -/
structure RenormalizationStep (Omega O M Cell : Type*) (d : ℕ)
    [Fintype M] [DecidableEq Cell] [Fintype Cell] where
  W : ReversibleWhole Omega
  C : FiniteCut Omega O M
  m : Measurer d
  k : Fin d → ℝ
  hk : IsNull k
  step : ℕ
  stepRun : RecordPrice.FiniteRegistrarRun Cell m.bath
  erased_ge_increment : cutTime W C (step + 1) - cutTime W C step ≤ stepRun.erasedBits
  heat_exported : stepRun.totalHeat ≤ m.deltaQ k

/-- Every `FiniteRegistrarRun` has nonnegative `erasedBits`, because each reset ends at a
zero-entropy point mass and Shannon entropy is nonnegative. -/
theorem finiteRegistrarRun_erasedBits_nonneg {Cell : Type*} [DecidableEq Cell] [Fintype Cell]
    {bath : Landauer.ThermalBath} (R : RecordPrice.FiniteRegistrarRun Cell bath) :
    0 ≤ R.erasedBits := by
  unfold RecordPrice.FiniteRegistrarRun.erasedBits
  rw [R.erasedEntropy_eq_sum_initial]
  exact div_nonneg
    (Finset.sum_nonneg fun i _ => Landauer.shannonEntropy_nonneg _)
    (Real.log_pos one_lt_two).le

/-- Pigeonhole converse: `cutTime W C t = 0` forces `histCount W C t ≤ Fintype.card M`
(the realized histories up to step `t` cannot overflow the coarse memory `M`). -/
theorem histCount_le_card_of_cutTime_eq_zero {Omega O M : Type*} [Fintype M] [Nonempty M]
    (W : ReversibleWhole Omega) (C : FiniteCut Omega O M) (t : ℕ)
    (hZero : cutTime W C t = 0) :
    histCount W C t ≤ Fintype.card M := by
  by_contra hgt
  push Not at hgt
  have hMpos : (0 : ℝ) < (Fintype.card M : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hltR : (Fintype.card M : ℝ) < (histCount W C t : ℝ) := by exact_mod_cast hgt
  have hlog : Real.logb 2 (Fintype.card M : ℝ) < Real.logb 2 (histCount W C t : ℝ) :=
    Real.logb_lt_logb one_lt_two hMpos hltR
  have hpos : 0 < cutTime W C t := by
    unfold cutTime mergedBitsLower
    exact lt_of_lt_of_le (by linarith) (le_max_right 0 _)
  linarith

/-- **Part 2 (`no_silent_discard`, formalizing Hack Ledger H3):**
For any coarse-graining `R : RenormalizationMap Omega O M Cell d` coupled to a balanced local
Rindler horizon (`hBal : LedgerBalances R.m`):
1. **Zero exported heat forces zero merges and zero area change.**
2. **Zero geometric effect forces zero merges and zero exported heat.**
3. **Merging at least one bit contradicts zero geometric effect (and zero exported heat).**
4. **Relocation, not destruction (standalone global-injectivity companion):**
   under any injective joint evolution `F : (Omega × M) ≃ (Omega × M)`, merging distinct states
   `m₁ ≠ m₂` distinguishes their whole-state images (`erased_goes_to_whole`).
   *(Scope note: Clause 4 is a standalone companion independent of `R`'s fields;
   `no_silent_discard_clean` below gives Clauses 1–3 cleanly without this unrelated conjunct, and
   note `RenormalizationMap` assumes `heat_exported` / `mergedBits_le_erasedBits` explicitly,
   leaving the physical Hemmo–Shenker / Norton objection open.)* -/
theorem no_silent_discard {Omega O M Cell : Type*} {d : ℕ}
    [Fintype M] [Nonempty M] [DecidableEq Cell] [Fintype Cell]
    (R : RenormalizationMap Omega O M Cell d) (hBal : LedgerBalances R.m) :
    (R.m.deltaQ R.k = 0 →
      cutTime R.W R.C R.step = 0 ∧
      histCount R.W R.C R.step ≤ Fintype.card M ∧
      (R.bridge.run R.step).erasedBits = 0 ∧
      R.m.deltaA R.k = 0) ∧
    (R.m.deltaA R.k = 0 →
      R.m.deltaQ R.k = 0 ∧
      cutTime R.W R.C R.step = 0 ∧
      histCount R.W R.C R.step ≤ Fintype.card M ∧
      (R.bridge.run R.step).erasedBits = 0) ∧
    (1 ≤ cutTime R.W R.C R.step →
      R.m.deltaQ R.k ≠ 0 ∧
      R.m.deltaA R.k ≠ 0 ∧
      4 * Real.log 2 * measurerPlanckArea R.m ≤ R.m.deltaA R.k) ∧
    (∀ (F : (Omega × M) ≃ (Omega × M)) {w₁ w₂ : Omega} {m₁ m₂ : M},
      m₁ ≠ m₂ → (F (w₁, m₁)).2 = (F (w₂, m₂)).2 →
      (F (w₁, m₁)).1 ≠ (F (w₂, m₂)).1) := by
  have hLed : R.m.deltaQ R.k = R.m.temperature * R.m.η * R.m.deltaA R.k := hBal R.k R.hk
  have hTη_pos : 0 < R.m.temperature * R.m.η := mul_pos (temperature_pos R.m) R.m.η_pos
  have hLandPos : 0 < R.m.bath.kT * Real.log 2 :=
    mul_pos R.m.bath.kT_pos (Real.log_pos one_lt_two)
  have hZeroQ : R.m.deltaQ R.k = 0 →
      cutTime R.W R.C R.step = 0 ∧
      histCount R.W R.C R.step ≤ Fintype.card M ∧
      (R.bridge.run R.step).erasedBits = 0 ∧
      R.m.deltaA R.k = 0 := by
    intro hQ0
    have hA0 : R.m.deltaA R.k = 0 := by
      rw [hQ0] at hLed
      exact (mul_eq_zero.mp hLed.symm).resolve_left hTη_pos.ne'
    have hHeatRun : (R.bridge.run R.step).erasedBits * (R.m.bath.kT * Real.log 2) ≤ 0 := by
      have h1 := (R.bridge.run R.step).totalHeat_ge_erasedBits
      linarith [R.heat_exported, hQ0]
    have hErasedLe : (R.bridge.run R.step).erasedBits ≤ 0 :=
      nonpos_of_mul_nonpos_left hHeatRun hLandPos
    have hErased0 : (R.bridge.run R.step).erasedBits = 0 :=
      le_antisymm hErasedLe (finiteRegistrarRun_erasedBits_nonneg (R.bridge.run R.step))
    have hCutLe : cutTime R.W R.C R.step ≤ 0 := by
      linarith [R.bridge.mergedBits_le_erasedBits R.step, hErased0]
    have hCut0 : cutTime R.W R.C R.step = 0 :=
      le_antisymm hCutLe (cutTime_nonneg R.W R.C R.step)
    exact ⟨hCut0, histCount_le_card_of_cutTime_eq_zero R.W R.C R.step hCut0, hErased0, hA0⟩
  have hZeroA : R.m.deltaA R.k = 0 →
      R.m.deltaQ R.k = 0 ∧
      cutTime R.W R.C R.step = 0 ∧
      histCount R.W R.C R.step ≤ Fintype.card M ∧
      (R.bridge.run R.step).erasedBits = 0 := by
    intro hA0
    have hQ0 : R.m.deltaQ R.k = 0 := by rw [hLed, hA0, mul_zero]
    obtain ⟨hCut0, hHist, hEr0, _⟩ := hZeroQ hQ0
    exact ⟨hQ0, hCut0, hHist, hEr0⟩
  refine ⟨hZeroQ, hZeroA, fun hOne => ?_, fun F _ _ _ _ hm hMerge =>
    erased_goes_to_whole F hm hMerge⟩
  have hBound := erasure_raises_horizon_area_of_bridge R.W R.C R.m hBal R.hk
    R.bridge R.step R.heat_exported
  have hAreaUnitPos : 0 < 4 * Real.log 2 * measurerPlanckArea R.m := by
    have hlog := Real.log_pos one_lt_two
    have hlp := measurerPlanckArea_pos R.m
    positivity
  have hAreaGe : 4 * Real.log 2 * measurerPlanckArea R.m ≤ R.m.deltaA R.k := by
    calc
      4 * Real.log 2 * measurerPlanckArea R.m = 4 * Real.log 2 * measurerPlanckArea R.m * 1 := by
        ring
      _ ≤ 4 * Real.log 2 * measurerPlanckArea R.m * cutTime R.W R.C R.step :=
        mul_le_mul_of_nonneg_left hOne hAreaUnitPos.le
      _ ≤ R.m.deltaA R.k := hBound.2
  have hA_ne : R.m.deltaA R.k ≠ 0 := (lt_of_lt_of_le hAreaUnitPos hAreaGe).ne'
  have hQ_ne : R.m.deltaQ R.k ≠ 0 := fun hQ0 => hA_ne (hZeroQ hQ0).2.2.2
  exact ⟨hQ_ne, hA_ne, hAreaGe⟩

/-- Clean 3-clause version of `no_silent_discard` omitting the unrelated 4th `erased_goes_to_whole`
conjunct (all three clauses bind directly to `R` and `hBal`). -/
theorem no_silent_discard_clean {Omega O M Cell : Type*} {d : ℕ}
    [Fintype M] [Nonempty M] [DecidableEq Cell] [Fintype Cell]
    (R : RenormalizationMap Omega O M Cell d) (hBal : LedgerBalances R.m) :
    (R.m.deltaQ R.k = 0 →
      cutTime R.W R.C R.step = 0 ∧
      histCount R.W R.C R.step ≤ Fintype.card M ∧
      (R.bridge.run R.step).erasedBits = 0 ∧
      R.m.deltaA R.k = 0) ∧
    (R.m.deltaA R.k = 0 →
      R.m.deltaQ R.k = 0 ∧
      cutTime R.W R.C R.step = 0 ∧
      histCount R.W R.C R.step ≤ Fintype.card M ∧
      (R.bridge.run R.step).erasedBits = 0) ∧
    (1 ≤ cutTime R.W R.C R.step →
      R.m.deltaQ R.k ≠ 0 ∧
      R.m.deltaA R.k ≠ 0 ∧
      4 * Real.log 2 * measurerPlanckArea R.m ≤ R.m.deltaA R.k) := by
  have h := no_silent_discard R hBal
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- **Part 2 (`no_silent_discard_update` — Tier 1 `ForwardWhole` + `updateCutTime` + derived
`CutStepThermodynamicModel` + Tier 2 injective export):**
Under a balanced horizon ledger `LedgerBalances m` and exported heat `model.totalHeat t ≤ m.deltaQ k`
(CONJECTURE beyond Jacobson 1995; assumes coarse-graining heat is physically exported across the
horizon — cf. Hemmo–Shenker 2019 / Norton 2026):
1. `m.deltaQ k = 0` or `m.deltaA k = 0` forces `updateCutTime W C m₀ t = 0` (every step `s < t`
   is slice-injective on `compatibleMem`).
2. `1 ≤ updateCutTime W C m₀ t` forces `m.deltaQ k ≠ 0`, `m.deltaA k ≠ 0`, and
   `4 ln 2 · l_P² ≤ m.deltaA k`.
3. Independently, any globally **injective** (not necessarily surjective) joint map
   `F : Omega × M → Omega × M` exports every memory merge `m₁ ≠ m₂` into `Omega`. -/
theorem no_silent_discard_update {Omega O M : Type*} {d : ℕ}
    [Fintype M] [DecidableEq M]
    (W : Metatime.ForwardWhole Omega) (C : FiniteCut Omega O M) (m₀ : M)
    (m : Measurer d) (hBal : LedgerBalances m)
    {k : Fin d → ℝ} (hk : IsNull k)
    (model : CutStepThermodynamicModel W C m₀ m.bath) (t : ℕ)
    (hExport : model.totalHeat t ≤ m.deltaQ k) :
    ((m.deltaQ k = 0 ∨ m.deltaA k = 0) → updateCutTime W C m₀ t = 0) ∧
    (1 ≤ updateCutTime W C m₀ t →
      m.deltaQ k ≠ 0 ∧ m.deltaA k ≠ 0 ∧
      4 * Real.log 2 * measurerPlanckArea m ≤ m.deltaA k) ∧
    (∀ (F : Omega × M → Omega × M), Function.Injective F →
      ∀ {w₁ w₂ : Omega} {m₁ m₂ : M},
        m₁ ≠ m₂ → (F (w₁, m₁)).2 = (F (w₂, m₂)).2 →
        (F (w₁, m₁)).1 ≠ (F (w₂, m₂)).1) := by
  have hLed : m.deltaQ k = m.temperature * m.η * m.deltaA k := hBal k hk
  have hLandPos : 0 < m.bath.kT * Real.log 2 :=
    mul_pos m.bath.kT_pos (Real.log_pos one_lt_two)
  have hBound := erasure_raises_horizon_area_update W C m₀ m hBal hk model t hExport
  have hZero : m.deltaQ k = 0 ∨ m.deltaA k = 0 → updateCutTime W C m₀ t = 0 := by
    intro hQA
    have hQ0 : m.deltaQ k = 0 := by
      rcases hQA with hQ0 | hA0
      · exact hQ0
      · rw [hLed, hA0, mul_zero]
    have hLe : m.bath.kT * Real.log 2 * updateCutTime W C m₀ t ≤ 0 := by linarith [hBound.1]
    have hNonpos : updateCutTime W C m₀ t ≤ 0 := nonpos_of_mul_nonpos_right hLe hLandPos
    exact le_antisymm hNonpos (updateCutTime_nonneg W C m₀ t)
  refine ⟨hZero, fun hOne => ?_, fun F hF _ _ _ _ hm hMerge =>
    erased_goes_to_whole_inj hF hm hMerge⟩
  have hAreaUnitPos : 0 < 4 * Real.log 2 * measurerPlanckArea m := by
    have hlog := Real.log_pos one_lt_two
    have hlp := measurerPlanckArea_pos m
    positivity
  have hAreaGe : 4 * Real.log 2 * measurerPlanckArea m ≤ m.deltaA k := by
    calc
      4 * Real.log 2 * measurerPlanckArea m = 4 * Real.log 2 * measurerPlanckArea m * 1 := by ring
      _ ≤ 4 * Real.log 2 * measurerPlanckArea m * updateCutTime W C m₀ t :=
        mul_le_mul_of_nonneg_left hOne hAreaUnitPos.le
      _ ≤ m.deltaA k := hBound.2
  have hA_ne : m.deltaA k ≠ 0 := (lt_of_lt_of_le hAreaUnitPos hAreaGe).ne'
  have hQ_ne : m.deltaQ k ≠ 0 := fun hQ0 => by linarith [hZero (Or.inl hQ0)]
  exact ⟨hQ_ne, hA_ne, hAreaGe⟩

/-- **Single-tick companion to `no_silent_discard`:**
For a one-tick coarse-graining `S : RenormalizationStep Omega O M Cell d` on a cut with finite
step histories (`FiniteStepHistories S.W S.C`) bounded by a balanced horizon (`LedgerBalances S.m`),
zero exported heat OR zero horizon area change forces zero clock increment
`cutTime S.W S.C (S.step + 1) - cutTime S.W S.C S.step = 0` and zero erased bits; conversely,
merging at least `1` bit in the tick forbids both `S.m.deltaQ S.k = 0` and `S.m.deltaA S.k = 0`. -/
theorem no_silent_discard_step {Omega O M Cell : Type*} {d : ℕ}
    [Fintype M] [Nonempty M] [DecidableEq Cell] [Fintype Cell]
    (S : RenormalizationStep Omega O M Cell d)
    (hFin : FiniteStepHistories S.W S.C) (hBal : LedgerBalances S.m) :
    ((S.m.deltaQ S.k = 0 ∨ S.m.deltaA S.k = 0) →
      cutTime S.W S.C (S.step + 1) - cutTime S.W S.C S.step = 0 ∧
      S.stepRun.erasedBits = 0) ∧
    (1 ≤ cutTime S.W S.C (S.step + 1) - cutTime S.W S.C S.step →
      S.m.deltaQ S.k ≠ 0 ∧
      S.m.deltaA S.k ≠ 0 ∧
      4 * Real.log 2 * measurerPlanckArea S.m ≤ S.m.deltaA S.k) := by
  have hLed : S.m.deltaQ S.k = S.m.temperature * S.m.η * S.m.deltaA S.k := hBal S.k S.hk
  have hLandPos : 0 < S.m.bath.kT * Real.log 2 :=
    mul_pos S.m.bath.kT_pos (Real.log_pos one_lt_two)
  have hIncNonneg : 0 ≤ cutTime S.W S.C (S.step + 1) - cutTime S.W S.C S.step :=
    sub_nonneg.mpr (cutTime_mono S.W S.C hFin (Nat.le_succ S.step))
  have hAreaUnitPos : 0 < 4 * Real.log 2 * measurerPlanckArea S.m := by
    have hlog := Real.log_pos one_lt_two
    have hlp := measurerPlanckArea_pos S.m
    positivity
  have hZero : S.m.deltaQ S.k = 0 ∨ S.m.deltaA S.k = 0 →
      cutTime S.W S.C (S.step + 1) - cutTime S.W S.C S.step = 0 ∧
      S.stepRun.erasedBits = 0 := by
    intro hQA
    have hQ0 : S.m.deltaQ S.k = 0 := by
      rcases hQA with hQ0 | hA0
      · exact hQ0
      · rw [hLed, hA0, mul_zero]
    have hHeatRun : S.stepRun.erasedBits * (S.m.bath.kT * Real.log 2) ≤ 0 := by
      linarith [S.stepRun.totalHeat_ge_erasedBits, S.heat_exported, hQ0]
    have hEr0 : S.stepRun.erasedBits = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_left hHeatRun hLandPos)
        (finiteRegistrarRun_erasedBits_nonneg S.stepRun)
    have hInc0 : cutTime S.W S.C (S.step + 1) - cutTime S.W S.C S.step = 0 :=
      le_antisymm (by linarith [S.erased_ge_increment, hEr0]) hIncNonneg
    exact ⟨hInc0, hEr0⟩
  refine ⟨hZero, fun hOne => ?_⟩
  have hBound := (erasure_raises_horizon_area S.W S.C S.m hBal S.hk S.step S.stepRun
    S.erased_ge_increment S.heat_exported).2.2 hOne
  have hA_ne : S.m.deltaA S.k ≠ 0 := (lt_of_lt_of_le hAreaUnitPos hBound.2).ne'
  have hQ_ne : S.m.deltaQ S.k ≠ 0 := fun hQ0 => by
    have h0 := (hZero (Or.inl hQ0)).1
    linarith
  exact ⟨hQ_ne, hA_ne, hBound.2⟩

/-! ## Section 3: Interlock Link — Turbulent Cut Horizon Area Growth Rate `≥ (ln 2 / 32) Re^(9/4) l_P²` -/

/-- Exact Smarr–Jacobson identity: `M c² / 2 = (k_B T_H) · η · A_BH`, linking the Schwarzschild
Smarr heat budget in `Interlock.cut_clock_interlock` directly to the black-hole horizon area
`BlackHole.horizonArea pc M_bh` with zero extra constants. -/
theorem smarr_half_energy_eq_kT_eta_horizonArea (pc : PhysicalConstants) {M_bh : ℝ}
    (hM_bh : 0 < M_bh) :
    massEnergy pc M_bh / 2 =
      (hawkingBath pc M_bh hM_bh).kT * jacobsonEta pc * horizonArea pc M_bh := by
  have hsmarr := smarr_schwarzschild pc hM_bh
  have hent := (bhEntropy_eq_jacobsonEta_mul_area pc M_bh).1
  rw [hawkingBath_kT]
  rw [hent] at hsmarr
  linarith

/-- Explicit resolution match: a local Rindler measurer at resolution length `ℓ = 2 r_s`
(the Schwarzschild diameter) has derived Unruh temperature `m.temperature = k_B T_H(M_bh)`
identically. -/
theorem measurer_temperature_eq_hawking_kT {d : ℕ} (pc : PhysicalConstants) {M_bh : ℝ}
    (hM_bh : 0 < M_bh) (m : Measurer d)
    (hħ : m.ħ = pc.ħ) (hc : m.c = pc.c) (hℓ : m.ℓ = 2 * schwarzschildRadius pc M_bh) :
    m.temperature = (hawkingBath pc M_bh hM_bh).kT := by
  rw [measurer_temperature, hħ, hc, hℓ, hawkingBath_kT]
  unfold schwarzschildRadius hawkingTemp
  field_simp [pc.hG.ne', pc.hc.ne', pc.hkB.ne', Real.pi_pos.ne', hM_bh.ne']
  ring

/-- Ordered four-term geometric area inequality chain `a < b ≤ c ≤ d`. -/
def OrderedAreaChain (a b c d : ℝ) : Prop :=
  a < b ∧ b ≤ c ∧ c ≤ d

/-- **Part 3 (`turbulent_erasure_area_growth_interlock`):**
Direct composition of `Unification.Interlock.cut_clock_interlock` with the balanced local
Rindler horizon ledger (`MeasuredSpacetime.LedgerBalances`).

Given all hypotheses of `Interlock.cut_clock_interlock` (reversible whole `W`, finite cut `C`
at cap, K41 rate balance, `d = 3` from maintainable record + balanced weak-field ledger,
single-tick simultaneous cut `simCut`, and `Re > horizonInterlockThreshold pc M_bh`) together
with a bounding local Rindler horizon `m_hor : Measurer d_hor` whose ledger balances
(`LedgerBalances m_hor`), whose entropy density matches Jacobson's `jacobsonEta pc`, whose
temperature matches the Hawking bath `(hawkingBath pc M_bh hM_bh).kT` (realized at `ℓ = 2 r_s`
by `measurer_temperature_eq_hawking_kT`), and across which the tick's erasure heat is exported
(`min simCut.totalHeat (bridge.run (t + 1)).totalHeat ≤ m_hor.deltaQ k_hor`):

We obtain **one single ordered geometric area chain** (no conjunction of unrelated facts,
explicit constant `c = ln 2 / 32 = (1 / 128) · 4 ln 2`, zero fitted knobs):

```
  horizonArea pc M_bh
    < (Real.log 2 / 32) · Re^(9/4) · planckArea pc
    ≤ 4 · Real.log 2 · planckArea pc · (cutTime W C (t + 1) - cutTime W C t)
    ≤ m_hor.deltaA k_hor
```

Every exponent (`9 / 4`) and constant (`ln 2 / 32`) is inherited directly from
`Interlock.cut_clock_interlock` (`1 / 128`) and the balanced Jacobson ledger (`4 ln 2 l_P²`).

Physical identification (CONJECTURE beyond Jacobson 1995): identifying the bounding horizon's
heat flux `m_hor.deltaQ k_hor` with the turbulent cut's exported Landauer heat per tick. -/
theorem turbulent_erasure_area_growth_interlock
    {Omega Mem Src M X CellG : Type*}
    [DecidableEq Mem] [Fintype Mem] [Fintype Src] [Fintype M] [Nonempty M]
    {d d_hor m t : ℕ} (hd : 1 ≤ d)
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
    (bridge : CutThermodynamicBridge W C Mem (hawkingBath pc M_bh hM_bh))
    -- Bounding local Rindler horizon receiving the tick's exported erasure heat (`MeasuredSpacetime`)
    (m_hor : Measurer d_hor) (hBal_hor : LedgerBalances m_hor)
    {k_hor : Fin d_hor → ℝ} (hk_hor : IsNull k_hor)
    (hTemp_hor : m_hor.temperature = (hawkingBath pc M_bh hM_bh).kT)
    (hEta_hor : m_hor.η = jacobsonEta pc)
    (hExport_hor : min simCut.totalHeat (bridge.run (t + 1)).totalHeat ≤ m_hor.deltaQ k_hor) :
    OrderedAreaChain
      (horizonArea pc M_bh)
      ((Real.log 2 / 32) * Re ^ ((9 : ℝ) / 4) * planckArea pc)
      (4 * Real.log 2 * planckArea pc * (cutTime W C (t + 1) - cutTime W C t))
      (m_hor.deltaA k_hor) := by
  have hchain := cut_clock_interlock hd pc hM_bh hOv hL hmass hc₁ hc₂ hδ₀ hΔv hε hdt
    hp_nonneg hp s ms regG hkT hbal wf hMaint hRe_gt hKpos hK41_rate hK41_visc flowRec
    simCut W C hCap hFresh bridge
  dsimp only [OrderedHeatChain] at hchain
  dsimp only [OrderedAreaChain]
  set kT_H : ℝ := (hawkingBath pc M_bh hM_bh).kT
  set η_pc : ℝ := jacobsonEta pc
  have hkT_pos : 0 < kT_H := (hawkingBath pc M_bh hM_bh).kT_pos
  have hη_pos : 0 < η_pc := jacobsonEta_pos pc
  have hDen_pos : 0 < kT_H * η_pc := mul_pos hkT_pos hη_pos
  have hEta_planck : 4 * planckArea pc * η_pc = 1 := by
    unfold η_pc jacobsonEta planckArea
    field_simp [pc.hG.ne', pc.hc.ne', pc.hħ.ne']
  -- Term 1: `M_bh c² / 2 = (kT_H * η_pc) * horizonArea pc M_bh`.
  have hTerm1 : massEnergy pc M_bh / 2 = (kT_H * η_pc) * horizonArea pc M_bh :=
    smarr_half_energy_eq_kT_eta_horizonArea pc hM_bh
  -- Term 2: `(1/128) * (kT_H * ln 2) * Re^(9/4) = (kT_H * η_pc) * ((ln 2 / 32) * Re^(9/4) * l_P²)`.
  have hTerm2 :
      (1 / 128 : ℝ) * (kT_H * Real.log 2) * Re ^ ((9 : ℝ) / 4) =
        (kT_H * η_pc) * ((Real.log 2 / 32) * Re ^ ((9 : ℝ) / 4) * planckArea pc) := by
    calc
      (1 / 128 : ℝ) * (kT_H * Real.log 2) * Re ^ ((9 : ℝ) / 4)
          = (1 / 128 : ℝ) * (kT_H * Real.log 2) * Re ^ ((9 : ℝ) / 4) * 1 := by ring
      _ = (1 / 128 : ℝ) * (kT_H * Real.log 2) * Re ^ ((9 : ℝ) / 4) *
            (4 * planckArea pc * η_pc) := by rw [hEta_planck]
      _ = (kT_H * η_pc) * ((Real.log 2 / 32) * Re ^ ((9 : ℝ) / 4) * planckArea pc) := by ring
  -- Term 3: `(kT_H * ln 2) * ΔcutTime = (kT_H * η_pc) * (4 ln 2 * l_P² * ΔcutTime)`.
  have hTerm3 :
      (kT_H * Real.log 2) * (cutTime W C (t + 1) - cutTime W C t) =
        (kT_H * η_pc) *
          (4 * Real.log 2 * planckArea pc * (cutTime W C (t + 1) - cutTime W C t)) := by
    calc
      (kT_H * Real.log 2) * (cutTime W C (t + 1) - cutTime W C t)
          = (kT_H * Real.log 2) * (cutTime W C (t + 1) - cutTime W C t) * 1 := by ring
      _ = (kT_H * Real.log 2) * (cutTime W C (t + 1) - cutTime W C t) *
            (4 * planckArea pc * η_pc) := by rw [hEta_planck]
      _ = (kT_H * η_pc) *
            (4 * Real.log 2 * planckArea pc * (cutTime W C (t + 1) - cutTime W C t)) := by ring
  -- Term 4: `m_hor.deltaQ k_hor = (kT_H * η_pc) * m_hor.deltaA k_hor` from the balanced ledger.
  have hTerm4 : m_hor.deltaQ k_hor = (kT_H * η_pc) * m_hor.deltaA k_hor := by
    rw [hBal_hor k_hor hk_hor, hTemp_hor, hEta_hor]
  -- Cancel the positive factor `kT_H * η_pc` across each link of the chain.
  refine ⟨?_, ?_, ?_⟩
  · have hlt : (kT_H * η_pc) * horizonArea pc M_bh <
        (kT_H * η_pc) * ((Real.log 2 / 32) * Re ^ ((9 : ℝ) / 4) * planckArea pc) := by
      rw [← hTerm1, ← hTerm2]
      exact hchain.1
    exact lt_of_mul_lt_mul_left hlt hDen_pos.le
  · have hle : (kT_H * η_pc) * ((Real.log 2 / 32) * Re ^ ((9 : ℝ) / 4) * planckArea pc) ≤
        (kT_H * η_pc) *
          (4 * Real.log 2 * planckArea pc * (cutTime W C (t + 1) - cutTime W C t)) := by
      rw [← hTerm2, ← hTerm3]
      exact hchain.2.1
    exact le_of_mul_le_mul_left hle hDen_pos
  · have hle : (kT_H * η_pc) *
          (4 * Real.log 2 * planckArea pc * (cutTime W C (t + 1) - cutTime W C t)) ≤
        (kT_H * η_pc) * m_hor.deltaA k_hor := by
      rw [← hTerm3, ← hTerm4]
      exact hchain.2.2.trans hExport_hor
    exact le_of_mul_le_mul_left hle hDen_pos

/-- Direct one-inequality extraction from `turbulent_erasure_area_growth_interlock`:
the turbulent cut's horizon area growth per tick is at least `(ln 2 / 32) · Re^(9/4) · l_P²`. -/
theorem turbulent_erasure_area_growth_rate_ge
    {Omega Mem Src M X CellG : Type*}
    [DecidableEq Mem] [Fintype Mem] [Fintype Src] [Fintype M] [Nonempty M]
    {d d_hor m t : ℕ} (hd : 1 ≤ d)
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
    (bridge : CutThermodynamicBridge W C Mem (hawkingBath pc M_bh hM_bh))
    (m_hor : Measurer d_hor) (hBal_hor : LedgerBalances m_hor)
    {k_hor : Fin d_hor → ℝ} (hk_hor : IsNull k_hor)
    (hTemp_hor : m_hor.temperature = (hawkingBath pc M_bh hM_bh).kT)
    (hEta_hor : m_hor.η = jacobsonEta pc)
    (hExport_hor : min simCut.totalHeat (bridge.run (t + 1)).totalHeat ≤ m_hor.deltaQ k_hor) :
    (Real.log 2 / 32) * Re ^ ((9 : ℝ) / 4) * planckArea pc ≤ m_hor.deltaA k_hor := by
  have h := turbulent_erasure_area_growth_interlock hd pc hM_bh hOv hL hmass hc₁ hc₂ hδ₀ hΔv hε
    hdt hp_nonneg hp s ms regG hkT hbal wf hMaint hRe_gt hKpos hK41_rate hK41_visc flowRec
    simCut W C hCap hFresh bridge m_hor hBal_hor hk_hor hTemp_hor hEta_hor hExport_hor
  exact h.2.1.trans h.2.2

/-! ## Section 4: Cosmic Link — Erasure per Hubble Time Bounds Cosmological Horizon Area Growth
    (Equilibrium Cai–Kim Formulation; cf. Trivedi 2024 arXiv:2407.15231 & Vakili 2026 arXiv:2611.18879)

    Note on relationship to `Unification.SliceVsContainerDelta`: Section 4 assumes equilibrium
    Cai–Kim balance (`σ_irr = 0`, placing exported cut heat inside `apparentHeatFlux`), whereas
    `SliceVsContainerDelta` models non-equilibrium horizon entropy production `σ_irr` outside
    `apparentHeatFlux`. -/

/-- Instantaneous Hubble time `t_H(t) = 1 / H(t)` of a spatially flat FLRW history `U`. -/
def hubbleTime {pc : PhysicalConstants} (U : FLRWHistory pc) (t : ℝ) : ℝ :=
  1 / U.H t

theorem hubbleTime_pos {pc : PhysicalConstants} (U : FLRWHistory pc) (t : ℝ) :
    0 < hubbleTime U t :=
  one_div_pos.mpr (U.hH_pos t)

/-- Exact time derivative of the FLRW apparent-horizon area `A_A(t) = 4 π c² / H(t)²`:
`dA_A / dt = -8 π c² H'(t) / H(t)³`. -/
theorem hasDerivAt_apparentArea {pc : PhysicalConstants} (U : FLRWHistory pc) (t : ℝ) :
    HasDerivAt (apparentArea U)
      (-8 * Real.pi * pc.c ^ 2 * U.H' t / (U.H t) ^ 3) t := by
  have hfun : apparentArea U = fun s : ℝ => (4 * Real.pi * pc.c ^ 2) * ((U.H s) ^ 2)⁻¹ := by
    funext s
    rw [apparentArea_eq]
    ring
  rw [hfun]
  have hH_ne : U.H t ≠ 0 := (U.hH_pos t).ne'
  have hsq : HasDerivAt (fun s : ℝ => (U.H s) ^ 2) (2 * U.H t * U.H' t) t := by
    convert (U.hH_deriv t).pow 2 using 1
    ring
  have hinv : HasDerivAt (fun s : ℝ => ((U.H s) ^ 2)⁻¹)
      (-(2 * U.H t * U.H' t) / ((U.H t) ^ 2) ^ 2) t :=
    hsq.inv (pow_ne_zero 2 hH_ne)
  have hmul := hinv.const_mul (4 * Real.pi * pc.c ^ 2)
  have hval :
      (4 * Real.pi * pc.c ^ 2) * (-(2 * U.H t * U.H' t) / ((U.H t) ^ 2) ^ 2) =
        -8 * Real.pi * pc.c ^ 2 * U.H' t / (U.H t) ^ 3 := by
    field_simp [hH_ne]
    ring
  rw [hval] at hmul
  exact hmul

/-- Exact proportionality between the FLRW apparent-horizon area rate and bit-capacity rate:
`dA_A / dt = 4 ln 2 · l_P² · dN_A / dt`. -/
theorem deriv_apparentArea_eq_four_log_two_planckArea_mul_deriv_apparentBits
    {pc : PhysicalConstants} (U : FLRWHistory pc) (t : ℝ) :
    deriv (apparentArea U) t =
      4 * Real.log 2 * planckArea pc * deriv (apparentBits U) t := by
  rw [(hasDerivAt_apparentArea U t).deriv, (hasDerivAt_apparentBits U t).deriv]
  unfold planckArea
  have hG := pc.hG.ne'
  have hc := pc.hc.ne'
  have hħ := pc.hħ.ne'
  have hH := (U.hH_pos t).ne'
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  field_simp [hG, hc, hħ, hH, hlog]
  ring

/-- Instantaneous balanced cosmological ledger in area form:
whenever `apparentHeatFlux U t = reg.minHeat (deriv (apparentBits U) t)` at the Cai–Kim
temperature `reg.kT = (apparentBath U t).kT` (equivalently, the Friedmann–Raychaudhuri equation
`U.H' t = -4 π G (ρ + p / c²)` by `Cosmology.apparent_registration_iff_friedmann_raychaudhuri`),
we have `apparentHeatFlux U t = ((apparentBath U t).kT / (4 · l_P²)) · dA_A / dt`. -/
theorem apparentHeatFlux_eq_kT_div_planckArea_mul_deriv_apparentArea {Cell : Type*}
    {pc : PhysicalConstants} (U : FLRWHistory pc) (t : ℝ)
    (reg : Registration.Registrar Cell)
    (hTemp : reg.kT = (apparentBath U t).kT)
    (hBal : apparentHeatFlux U t = reg.minHeat (deriv (apparentBits U) t)) :
    apparentHeatFlux U t =
      (apparentBath U t).kT / (4 * planckArea pc) * deriv (apparentArea U) t := by
  rw [hBal, deriv_apparentArea_eq_four_log_two_planckArea_mul_deriv_apparentBits]
  unfold Registration.Registrar.minHeat
  rw [hTemp]
  have hlp : planckArea pc ≠ 0 := (planckArea_pos pc).ne'
  field_simp [hlp]

/-- **Part 4a (`cosmic_erasure_bounds_horizon_area_per_hubble_time`):**
Formalization of cosmological apparent-horizon Landauer-area accounting (prior art:
O. Trivedi, arXiv:2407.15231 [2024]; B. Vakili, arXiv:2611.18879 [2026]; M. Cortês &
A. R. Liddle, arXiv:2407.08777 [2024]; J. M. Isidro, B. Koch & Á. Rincón, arXiv:2605.22172
[2026]) over one Hubble time `t_H = 1 / H(t)` in a spatially flat FLRW universe `U` obeying the
**equilibrium** Cai–Kim apparent-horizon ledger (`σ_irr = 0`; see module docstring for contrast
with the non-equilibrium `σ_irr > 0` model in `SliceVsContainerDelta`).

If a finite-memory registrar step `stepRun` at the Cai–Kim bath `Cosmology.apparentBath U t`
erases at least `Δb = cutTime W C (n + 1) - cutTime W C n` bits during one Hubble time and
exports its heat inside the outward apparent-horizon flux
(`stepRun.totalHeat ≤ apparentHeatFlux U t * t_H`), then:
1. **Horizon area growth per Hubble time (`4 ln 2 · l_P²` per bit):**
   `4 * Real.log 2 * planckArea pc * Δb ≤ hubbleTime U t * deriv (apparentArea U) t`.
2. **Hubble deceleration lower bound (`G ħ ln 2 / (2 π c⁵)`):**
   `(pc.G * pc.ħ * Real.log 2 / (2 * Real.pi * pc.c ^ 5)) * (U.H t) ^ 4 * Δb ≤ -U.H' t`.
   (In particular, pure de Sitter `H' = 0` admits zero exported erasure.)

Physical identification (CONJECTURE beyond Cai & Kim 2005): `stepRun.totalHeat ≤
apparentHeatFlux U t * hubbleTime U t` places the cut's erasure heat *inside* the equilibrium
outward Misner–Sharp heat flux across the apparent horizon. -/
theorem cosmic_erasure_bounds_horizon_area_per_hubble_time
    {Omega O M Cell CellR : Type*} {pc : PhysicalConstants}
    [Fintype M] [DecidableEq Cell] [Fintype Cell]
    (U : FLRWHistory pc) (t : ℝ)
    (reg : Registration.Registrar CellR)
    (hTemp : reg.kT = (apparentBath U t).kT)
    (hBal : apparentHeatFlux U t = reg.minHeat (deriv (apparentBits U) t))
    (W : ReversibleWhole Omega) (C : FiniteCut Omega O M) (n : ℕ)
    (stepRun : RecordPrice.FiniteRegistrarRun Cell (apparentBath U t))
    (hErased : cutTime W C (n + 1) - cutTime W C n ≤ stepRun.erasedBits)
    (hExport : stepRun.totalHeat ≤ apparentHeatFlux U t * hubbleTime U t) :
    4 * Real.log 2 * planckArea pc * (cutTime W C (n + 1) - cutTime W C n) ≤
      hubbleTime U t * deriv (apparentArea U) t ∧
    (pc.G * pc.ħ * Real.log 2 / (2 * Real.pi * pc.c ^ 5)) * (U.H t) ^ 4 *
      (cutTime W C (n + 1) - cutTime W C n) ≤ -U.H' t := by
  have hLand := (landauer_of_merged_bits stepRun hErased).2
  have hQ : (apparentBath U t).kT * Real.log 2 * (cutTime W C (n + 1) - cutTime W C n) ≤
      apparentHeatFlux U t * hubbleTime U t :=
    hLand.trans hExport
  have hFlux := apparentHeatFlux_eq_kT_div_planckArea_mul_deriv_apparentArea U t reg hTemp hBal
  rw [hFlux] at hQ
  have hkT_pos : 0 < (apparentBath U t).kT := (apparentBath U t).kT_pos
  have hlp_pos : 0 < planckArea pc := planckArea_pos pc
  have hDen_pos : 0 < (apparentBath U t).kT / (4 * planckArea pc) := by positivity
  have hScaled :
      ((apparentBath U t).kT / (4 * planckArea pc)) *
          (4 * Real.log 2 * planckArea pc * (cutTime W C (n + 1) - cutTime W C n)) ≤
        ((apparentBath U t).kT / (4 * planckArea pc)) *
          (hubbleTime U t * deriv (apparentArea U) t) := by
    have hlhs :
        ((apparentBath U t).kT / (4 * planckArea pc)) *
            (4 * Real.log 2 * planckArea pc * (cutTime W C (n + 1) - cutTime W C n)) =
          (apparentBath U t).kT * Real.log 2 * (cutTime W C (n + 1) - cutTime W C n) := by
      field_simp [hlp_pos.ne']
    rw [hlhs]
    linarith
  have hArea :
      4 * Real.log 2 * planckArea pc * (cutTime W C (n + 1) - cutTime W C n) ≤
        hubbleTime U t * deriv (apparentArea U) t :=
    le_of_mul_le_mul_left hScaled hDen_pos
  refine ⟨hArea, ?_⟩
  rw [(hasDerivAt_apparentArea U t).deriv] at hArea
  unfold hubbleTime planckArea at hArea
  have hPosFac : 0 < 8 * Real.pi * pc.c ^ 2 / (U.H t) ^ 4 := by
    have hc := pc.hc
    have hH := U.hH_pos t
    have hpi := Real.pi_pos
    positivity
  have hRewrite :
      (8 * Real.pi * pc.c ^ 2 / (U.H t) ^ 4) *
          ((pc.G * pc.ħ * Real.log 2 / (2 * Real.pi * pc.c ^ 5)) * (U.H t) ^ 4 *
            (cutTime W C (n + 1) - cutTime W C n)) ≤
        (8 * Real.pi * pc.c ^ 2 / (U.H t) ^ 4) * (-U.H' t) := by
    have hlhs :
        (8 * Real.pi * pc.c ^ 2 / (U.H t) ^ 4) *
            ((pc.G * pc.ħ * Real.log 2 / (2 * Real.pi * pc.c ^ 5)) * (U.H t) ^ 4 *
              (cutTime W C (n + 1) - cutTime W C n)) =
          4 * Real.log 2 * (pc.ħ * pc.G / pc.c ^ 3) *
            (cutTime W C (n + 1) - cutTime W C n) := by
      field_simp [pc.hc.ne', Real.pi_pos.ne', (U.hH_pos t).ne']
      ring
    have hrhs :
        (8 * Real.pi * pc.c ^ 2 / (U.H t) ^ 4) * (-U.H' t) =
          1 / U.H t * (-8 * Real.pi * pc.c ^ 2 * U.H' t / (U.H t) ^ 3) := by
      field_simp [(U.hH_pos t).ne']
    rw [hlhs, hrhs]
    exact hArea
  exact le_of_mul_le_mul_left hRewrite hPosFac

/-- **Part 4b (`cosmic_erasure_bounds_horizon_area_growth_integral`, exact finite Hubble-time FTC):**
Over one full finite Hubble-time interval `[t₀, t₀ + 1 / H(t₀)]` with continuous `U.H'` and
balanced apparent-horizon ledger at every `s ∈ [t₀, t₀ + 1 / H(t₀)]`, if a continuous erasure
bit-rate `bitRate : ℝ → ℝ` exports Landauer heat `(apparentBath U s).kT * ln 2 * bitRate s ≤
apparentHeatFlux U s` across the cosmological apparent horizon, then the **exact finite horizon
area growth** `A_A(t₀ + t_H) - A_A(t₀)` is bounded below by `4 ln 2 · l_P²` times the total
erased bits `∫_{t₀}^{t₀ + t_H} bitRate(s) ds`:

```
  4 * Real.log 2 * planckArea pc * (∫ s in t₀..(t₀ + hubbleTime U t₀), bitRate s)
    ≤ apparentArea U (t₀ + hubbleTime U t₀) - apparentArea U t₀
```

Specializing to a constant erasure rate `r` (`B_H = r * hubbleTime U t₀` bits erased per Hubble
time) gives `4 * Real.log 2 * planckArea pc * B_H ≤ apparentArea U (t₀ + hubbleTime U t₀) -
apparentArea U t₀`. -/
theorem cosmic_erasure_bounds_horizon_area_growth_integral {CellR : Type*}
    {pc : PhysicalConstants} (U : FLRWHistory pc) (t₀ : ℝ)
    (reg : ℝ → Registration.Registrar CellR)
    (hTemp : ∀ s ∈ Icc t₀ (t₀ + hubbleTime U t₀), (reg s).kT = (apparentBath U s).kT)
    (hBal : ∀ s ∈ Icc t₀ (t₀ + hubbleTime U t₀),
      apparentHeatFlux U s = (reg s).minHeat (deriv (apparentBits U) s))
    (hH'_cont : ContinuousOn U.H' (Icc t₀ (t₀ + hubbleTime U t₀)))
    (bitRate : ℝ → ℝ)
    (hRate_cont : ContinuousOn bitRate (Icc t₀ (t₀ + hubbleTime U t₀)))
    (hExport : ∀ s ∈ Icc t₀ (t₀ + hubbleTime U t₀),
      (apparentBath U s).kT * Real.log 2 * bitRate s ≤ apparentHeatFlux U s) :
    4 * Real.log 2 * planckArea pc *
        (∫ s in t₀..(t₀ + hubbleTime U t₀), bitRate s) ≤
      apparentArea U (t₀ + hubbleTime U t₀) - apparentArea U t₀ := by
  set t₁ : ℝ := t₀ + hubbleTime U t₀
  have ht01 : t₀ ≤ t₁ := by linarith [hubbleTime_pos U t₀]
  have hH_cont : ContinuousOn U.H (Icc t₀ t₁) :=
    fun s _ => (U.hH_deriv s).continuousAt.continuousWithinAt
  have hDeriv_cont : ContinuousOn (fun s => -8 * Real.pi * pc.c ^ 2 * U.H' s / (U.H s) ^ 3)
      (Icc t₀ t₁) := by
    refine ContinuousOn.div ?_ (hH_cont.pow 3) ?_
    · exact continuousOn_const.mul hH'_cont
    · intro s _
      exact pow_ne_zero 3 (U.hH_pos s).ne'
  have hIntA : IntervalIntegrable (fun s => -8 * Real.pi * pc.c ^ 2 * U.H' s / (U.H s) ^ 3)
      volume t₀ t₁ :=
    hDeriv_cont.intervalIntegrable_of_Icc ht01
  have hFTC :
      ∫ s in t₀..t₁, (-8 * Real.pi * pc.c ^ 2 * U.H' s / (U.H s) ^ 3) =
        apparentArea U t₁ - apparentArea U t₀ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => hasDerivAt_apparentArea U s) hIntA
  have hPointwise : ∀ s ∈ Icc t₀ t₁,
      4 * Real.log 2 * planckArea pc * bitRate s ≤
        -8 * Real.pi * pc.c ^ 2 * U.H' s / (U.H s) ^ 3 := by
    intro s hs
    have hFlux := apparentHeatFlux_eq_kT_div_planckArea_mul_deriv_apparentArea U s (reg s)
      (hTemp s hs) (hBal s hs)
    have hQ := hExport s hs
    rw [hFlux] at hQ
    have hlp_pos : 0 < planckArea pc := planckArea_pos pc
    have hDen_pos : 0 < (apparentBath U s).kT / (4 * planckArea pc) :=
      div_pos (apparentBath U s).kT_pos (by positivity)
    have hScaled :
        ((apparentBath U s).kT / (4 * planckArea pc)) *
            (4 * Real.log 2 * planckArea pc * bitRate s) ≤
          ((apparentBath U s).kT / (4 * planckArea pc)) * deriv (apparentArea U) s := by
      have hlhs :
          ((apparentBath U s).kT / (4 * planckArea pc)) *
              (4 * Real.log 2 * planckArea pc * bitRate s) =
            (apparentBath U s).kT * Real.log 2 * bitRate s := by
        field_simp [hlp_pos.ne']
      rw [hlhs]
      exact hQ
    have hle := le_of_mul_le_mul_left hScaled hDen_pos
    rwa [(hasDerivAt_apparentArea U s).deriv] at hle
  have hIntR : IntervalIntegrable (fun s => 4 * Real.log 2 * planckArea pc * bitRate s)
      volume t₀ t₁ :=
    (continuousOn_const.mul hRate_cont).intervalIntegrable_of_Icc ht01
  have hMono := intervalIntegral.integral_mono_on ht01 hIntR hIntA hPointwise
  rw [intervalIntegral.integral_const_mul, hFTC] at hMono
  exact hMono

/-! ## Section 5: Countermodels (Unbalanced Non-Einstein Ledger & Reversible Zero-Merge Cut) -/

private lemma symm_zero_3 : (0 : Matrix (Fin 3) (Fin 3) ℝ).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_zero]

private lemma symm_one_3 : (1 : Matrix (Fin 3) (Fin 3) ℝ).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_one]

/-- Unbalanced measurer with nonzero stress-energy `T = 1` and zero curvature `R = 0` at
`ℓ = c = ħ = η = pencil = 1`: heat flux `δQ k > 0` crosses the horizon, yet the area change
`δA k = 0` vanishes identically (non-Einstein region). -/
def nonEinsteinZeroAreaMeasurer : Measurer 3 :=
  quadraticMeasurer 3 1 1 1 1 1 zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one
    1 0 symm_one_3 symm_zero_3

/-- Standard null vector `k = e₀ + e₁` in `Fin 3 → ℝ`. -/
def nullVec3 : Fin 3 → ℝ :=
  (1 : ℝ) • basisVec ⟨0, by omega⟩ + (1 : ℝ) • basisVec ⟨1, by omega⟩

theorem nullVec3_isNull : IsNull nullVec3 :=
  isNull_time_add_space (by omega : 3 ≤ 3) ⟨1, by omega⟩ (by decide) 1 (by norm_num)

/-- **Countermodel 5a (`countermodel_unbalanced_ledger_breaks_area_bound`):**
Dropping `LedgerBalances` (entering a non-Einstein region) breaks Part 1
(`erasure_raises_horizon_area` / `erasure_raises_horizon_area_update`).

Explicit witness (fixed from the audit: uses the genuine 1-bit **clean-overwrite** cut
`u _ o = o`, NOT the reversible XOR gate):
- `m := nonEinsteinZeroAreaMeasurer` (`T = 1`, `R = 0`, `ℓ = c = ħ = η = pencil = 1`),
- `W` = two-sided Bernoulli shift on `ℤ → Bool`,
- `C` = 1-bit clean-overwrite cut (`M = Bool`, `obs f = f 0`, `u _ o = o`),
- `stepRun` = a valid `RecordPrice.FiniteRegistrarRun Unit m.bath` erasing `1` uniform bit
  at exact Landauer heat `m.bath.kT * ln 2 = ln 2 / (2 π)`.

Then:
1. `¬ LedgerBalances m`, and Einstein's field equation fails for **every** `Λ : ℝ`.
2. The overwrite cut genuinely merges `1` full bit in tick `1 → 2`
   (`updateCutTime W.toForwardWhole C false 2 - updateCutTime W.toForwardWhole C false 1 = 1`),
   with `stepRun.erasedBits = 1` and `m.bath.kT * Real.log 2 ≤ stepRun.totalHeat ≤ m.deltaQ nullVec3`.
3. Yet the horizon area change is identically zero (`m.deltaA nullVec3 = 0`), strictly below
   `4 * Real.log 2 * measurerPlanckArea m * 1`. -/
theorem countermodel_unbalanced_ledger_breaks_area_bound :
    let m := nonEinsteinZeroAreaMeasurer
    let W : ReversibleWhole (ℤ → Bool) := bernoulliReversibleWhole
    let C : FiniteCut (ℤ → Bool) Bool Bool := ⟨fun f => f 0, fun _ o => o⟩
    ¬ LedgerBalances m ∧
    (∀ Λ : ℝ,
      m.R - ((1 / 2 : ℝ) * minkowskiTrace m.R) • minkowskiMatrix 3 +
        Λ • minkowskiMatrix 3 ≠ (8 * Real.pi * newtonG m.ħ m.η) • m.T) ∧
    ∃ stepRun : RecordPrice.FiniteRegistrarRun Unit m.bath,
      updateCutTime W.toForwardWhole C false 2 - updateCutTime W.toForwardWhole C false 1 = 1 ∧
      updateCutTime W.toForwardWhole C false 2 - updateCutTime W.toForwardWhole C false 1 ≤
        stepRun.erasedBits ∧
      m.bath.kT * Real.log 2 ≤ stepRun.totalHeat ∧
      stepRun.totalHeat ≤ m.deltaQ nullVec3 ∧
      m.deltaA nullVec3 = 0 ∧
      m.deltaA nullVec3 <
        4 * Real.log 2 * measurerPlanckArea m *
          (updateCutTime W.toForwardWhole C false 2 - updateCutTime W.toForwardWhole C false 1) := by
  intro m W C
  -- 1. Evaluate `m.deltaQ nullVec3 = 2` and `m.deltaA nullVec3 = 0`.
  have hQ_eq : m.deltaQ nullVec3 = 2 := by
    rw [m.heat_flux nullVec3 nullVec3_isNull]
    have hc : m.c = 1 := rfl
    have hℓ : m.ℓ = 1 := rfl
    have hp : m.pencil = 1 := rfl
    have hT : m.T = 1 := rfl
    rw [hc, hℓ, hp, hT]
    unfold nullVec3
    rw [symm_quad_two symm_one_3 1 1 ⟨0, by omega⟩ ⟨1, by omega⟩]
    norm_num [Matrix.one_apply]
  have hA_eq : m.deltaA nullVec3 = 0 := by
    rw [m.raychaudhuri_area nullVec3 nullVec3_isNull]
    have hR : m.R = 0 := rfl
    rw [hR, Matrix.zero_mulVec, dotProduct_zero, mul_zero]
  -- 2. Show `¬ LedgerBalances m`.
  have hNotBal : ¬ LedgerBalances m := by
    intro hbal
    have h := hbal nullVec3 nullVec3_isNull
    rw [hQ_eq, hA_eq, mul_zero] at h
    norm_num at h
  -- 3. Show Einstein fails for every `Λ` (comparing `(0,0)` and `(1,1)` diagonal entries).
  have hNotEin : ∀ Λ : ℝ,
      m.R - ((1 / 2 : ℝ) * minkowskiTrace m.R) • minkowskiMatrix 3 +
        Λ • minkowskiMatrix 3 ≠ (8 * Real.pi * newtonG m.ħ m.η) • m.T := by
    intro Λ heq
    have hR : m.R = 0 := rfl
    have hT : m.T = 1 := rfl
    have hħ : m.ħ = 1 := rfl
    have hη : m.η = 1 := rfl
    have htr : minkowskiTrace m.R = 0 := by
      rw [hR, minkowskiTrace, Matrix.mul_zero, Matrix.trace_zero]
    rw [htr, hR, hT, hħ, hη] at heq
    have h00 := congrFun (congrFun heq ⟨0, by omega⟩) ⟨0, by omega⟩
    have h11 := congrFun (congrFun heq ⟨1, by omega⟩) ⟨1, by omega⟩
    simp [minkowskiMatrix] at h00 h11
    have hGpos : 0 < newtonG 1 1 := by
      unfold newtonG
      norm_num
    have hpi : 0 < Real.pi := Real.pi_pos
    nlinarith
  -- 4. Compute `updateCutTime W.toForwardWhole C false 2 - updateCutTime W.toForwardWhole C false 1 = 1`
  --    for the clean-overwrite cut on the Bernoulli shift.
  have hOw := overwriteCut_updateCutTime_eq false
  have hct1 : updateCutTime W.toForwardWhole C false 1 = 0 := hOw.2.2.2.1
  have hct2 : updateCutTime W.toForwardWhole C false 2 = 1 := by
    have h := hOw.2.2.2.2.1 2 (by omega)
    norm_num at h
    exact h
  have hInc :
      updateCutTime W.toForwardWhole C false 2 - updateCutTime W.toForwardWhole C false 1 = 1 := by
    rw [hct2, hct1]; ring
  -- 5. Build a valid 1-bit reset `FiniteRegistrarRun Unit m.bath` at exact Landauer heat.
  let reset1 : Landauer.ThermodynamicProcess (Ω := Bool) m.bath :=
    { initial := Landauer.ProbDist.uniformBit
      final := Landauer.ProbDist.pointMass false
      heat := m.bath.kT * Real.log 2
      second_law := by
        rw [Landauer.gibbsEntropy_pointMass, Landauer.gibbsEntropy_uniformBit]
        unfold Landauer.ThermalBath.entropyChange Landauer.ThermalBath.kT
        have hT : m.bath.T ≠ 0 := m.bath.hT.ne'
        field_simp [hT]
        linarith }
  let stepRun : RecordPrice.FiniteRegistrarRun Unit m.bath :=
    { ops := [SteadyRegistrar.Op.reset ()]
      start := {()}
      final := ∅
      valid := by simp [SteadyRegistrar.run, SteadyRegistrar.step]
      writeDist := fun j => Fin.elim0 j
      writeBlank := fun j => Fin.elim0 j
      writeProc := fun j => Fin.elim0 j
      write_init := fun j => Fin.elim0 j
      write_final := fun j => Fin.elim0 j
      resetBlank := fun _ => false
      resetProc := fun _ => reset1
      reset_final := fun _ => rfl }
  have hStepErased : stepRun.erasedBits = 1 := by
    have hU : stepRun.UniformCellReset := fun _ => rfl
    have hres := (stepRun.erasedBits_eq_resets_of_uniform hU).2
    simpa [stepRun, SteadyRegistrar.resets] using hres
  have hStepHeat : stepRun.totalHeat = m.bath.kT * Real.log 2 := by
    unfold RecordPrice.FiniteRegistrarRun.totalHeat RecordPrice.FiniteRegistrarRun.writeHeat
      RecordPrice.FiniteRegistrarRun.resetHeat
    have hw0 : ∑ j : Fin (SteadyRegistrar.writes stepRun.ops), (stepRun.writeProc j).heat = 0 :=
      Finset.sum_eq_zero fun j _ => Fin.elim0 j
    have hr1 : ∑ i : Fin (SteadyRegistrar.resets stepRun.ops), (stepRun.resetProc i).heat =
        m.bath.kT * Real.log 2 := by
      change (∑ _i : Fin 1, m.bath.kT * Real.log 2) = m.bath.kT * Real.log 2
      simp
    rw [hw0, hr1, zero_add]
  have hHeatLeQ : stepRun.totalHeat ≤ m.deltaQ nullVec3 := by
    rw [hStepHeat, hQ_eq, bath_kT, measurer_temperature]
    have hc : m.c = 1 := rfl
    have hℓ : m.ℓ = 1 := rfl
    have hħ : m.ħ = 1 := rfl
    rw [hc, hℓ, hħ]
    have hlog2_le : Real.log 2 ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    have hdiv : 1 * 1 / (2 * Real.pi * 1) * Real.log 2 ≤ 1 := by
      rw [show 1 * 1 / (2 * Real.pi * 1) * Real.log 2 = Real.log 2 / (2 * Real.pi) by ring]
      rw [div_le_one (by positivity)]
      linarith
    linarith
  have hAreaUnitPos : 0 < 4 * Real.log 2 * measurerPlanckArea m := by
    have hlog := Real.log_pos one_lt_two
    have hlp := measurerPlanckArea_pos m
    positivity
  refine ⟨hNotBal, hNotEin, stepRun, hInc, by linarith, by rw [hStepHeat], hHeatLeQ, hA_eq, ?_⟩
  rw [hA_eq, hInc, mul_one]
  exact hAreaUnitPos

/-- **Countermodel 5b (general form — `reversible_cut_zero_merges_zero_area`):**
Any genuinely slice-injective (locally reversible) cut (`∀ o, Function.Injective (fun m => C.u m o)`)
over ANY `ForwardWhole` has identically zero `updateCutTime` (`updateCutTime W C m₀ t = 0`),
admits a zero-operation zero-heat `UpdateCutThermodynamicBridge` to any balanced local Rindler
horizon `m`, and when `m.deltaQ k = 0`, gives `m.deltaA k = 0`. -/
theorem reversible_cut_zero_merges_zero_area {Omega O M : Type*} {d : ℕ}
    [Fintype M]
    (W : Metatime.ForwardWhole Omega) (C : FiniteCut Omega O M) (m₀ : M)
    (hSlice : ∀ o : O, Function.Injective (fun m => C.u m o))
    (m : Measurer d) (hBal : LedgerBalances m)
    {k : Fin d → ℝ} (hk : IsNull k)
    (hZeroQ : m.deltaQ k = 0) :
    (∀ t : ℕ, updateCutTime W C m₀ t = 0) ∧
    (∀ t : ℕ, updateCutTime W C m₀ (t + 1) - updateCutTime W C m₀ t = 0) ∧
    (∃ bridge : UpdateCutThermodynamicBridge W C m₀ Unit m.bath,
      ∀ t : ℕ, (bridge.run t).totalHeat = 0 ∧ (bridge.run t).totalHeat = m.deltaQ k) ∧
    m.deltaA k = 0 := by
  have hct0 : ∀ t : ℕ, updateCutTime W C m₀ t = 0 :=
    fun t => sliceInjective_updateCutTime_eq_zero W C hSlice m₀ t
  let zeroRun : RecordPrice.FiniteRegistrarRun Unit m.bath :=
    { ops := []
      start := ∅
      final := ∅
      valid := rfl
      writeDist := fun j => Fin.elim0 j
      writeBlank := fun j => Fin.elim0 j
      writeProc := fun j => Fin.elim0 j
      write_init := fun j => Fin.elim0 j
      write_final := fun j => Fin.elim0 j
      resetBlank := fun i => Fin.elim0 i
      resetProc := fun i => Fin.elim0 i
      reset_final := fun i => Fin.elim0 i }
  have hZeroErased : zeroRun.erasedBits = 0 := by
    unfold RecordPrice.FiniteRegistrarRun.erasedBits RecordPrice.FiniteRegistrarRun.erasedEntropy
    have hsum : ∑ i : Fin (SteadyRegistrar.resets zeroRun.ops),
        (Landauer.shannonEntropy (zeroRun.resetProc i).initial -
          Landauer.shannonEntropy (zeroRun.resetProc i).final) = 0 :=
      Finset.sum_eq_zero fun i _ => Fin.elim0 i
    rw [hsum, zero_div]
  have hZeroHeat : zeroRun.totalHeat = 0 := by
    unfold RecordPrice.FiniteRegistrarRun.totalHeat RecordPrice.FiniteRegistrarRun.writeHeat
      RecordPrice.FiniteRegistrarRun.resetHeat
    have hw : ∑ j : Fin (SteadyRegistrar.writes zeroRun.ops), (zeroRun.writeProc j).heat = 0 :=
      Finset.sum_eq_zero fun j _ => Fin.elim0 j
    have hr : ∑ i : Fin (SteadyRegistrar.resets zeroRun.ops), (zeroRun.resetProc i).heat = 0 :=
      Finset.sum_eq_zero fun i _ => Fin.elim0 i
    rw [hw, hr, add_zero]
  let bridge : UpdateCutThermodynamicBridge W C m₀ Unit m.bath :=
    { run := fun _ => zeroRun
      mergedBits_le_erasedBits := fun t => by rw [hct0 t, hZeroErased] }
  have hA0 : m.deltaA k = 0 := by
    have hLed := hBal k hk
    rw [hZeroQ] at hLed
    exact (mul_eq_zero.mp hLed.symm).resolve_left (mul_pos (temperature_pos m) m.η_pos).ne'
  refine ⟨hct0, fun t => by rw [hct0 (t + 1), hct0 t, sub_self],
    ⟨bridge, fun _ => ⟨hZeroHeat, hZeroHeat.trans hZeroQ.symm⟩⟩, hA0⟩

/-- **Countermodel 5b (concrete witness — `countermodel_reversible_cut_zero_area`):**
Fixed from the audit (which flagged that the old witness `fun _ o => o` was an overwrite cut,
not a reversible cut): an explicit genuinely **reversible** XOR/CNOT cut
(`C = ⟨fun f => f 0, fun m o => xor m o⟩`, `M = Bool`) on the rich Bernoulli shift
`bernoulliReversibleWhole` coupled to the balanced `MeasuredSpacetime.vacuumMeasurer`:
1. `LedgerBalances vacuumMeasurer` holds.
2. Every fixed-`o` slice `m ↦ C.u m o` is bijective AND `jointStep W C` is globally bijective
   (genuinely reversible cut with zero back-reaction, even though `RichHistory W C` holds!).
3. Zero memory bits are merged at every step: `updateCutTime W.toForwardWhole C false t = 0`.
4. There is a zero-heat `UpdateCutThermodynamicBridge` matching `vacuumMeasurer.deltaQ nullVec3 = 0`,
   giving zero horizon area change `vacuumMeasurer.deltaA nullVec3 = 0`. -/
theorem countermodel_reversible_cut_zero_area :
    let W : ReversibleWhole (ℤ → Bool) := bernoulliReversibleWhole
    let C : FiniteCut (ℤ → Bool) Bool Bool := ⟨fun f => f 0, fun m o => xor m o⟩
    LedgerBalances vacuumMeasurer ∧
    (∀ o : Bool, Function.Bijective (fun m => C.u m o)) ∧
    Function.Bijective (jointStep W C) ∧
    (∀ t : ℕ, updateCutTime W.toForwardWhole C false t = 0) ∧
    (∀ t : ℕ,
      updateCutTime W.toForwardWhole C false (t + 1) -
        updateCutTime W.toForwardWhole C false t = 0) ∧
    (∃ bridge : UpdateCutThermodynamicBridge W.toForwardWhole C false Unit vacuumMeasurer.bath,
      ∀ t : ℕ, (bridge.run t).totalHeat = 0 ∧
        (bridge.run t).totalHeat = vacuumMeasurer.deltaQ nullVec3) ∧
    vacuumMeasurer.deltaA nullVec3 = 0 := by
  intro W C
  have hSliceBij : ∀ o : Bool, Function.Bijective (fun m => C.u m o) := by
    intro o
    refine ⟨fun m₁ m₂ h => by cases o <;> cases m₁ <;> cases m₂ <;> simp_all [C],
      fun m => ⟨xor m o, by cases o <;> cases m <;> simp [C]⟩⟩
  have hJointBij : Function.Bijective (jointStep W C) := by
    refine ⟨jointStepF_injective_of_slice_injective W.toInjectiveWhole C
      (fun o => (hSliceBij o).1), ?_⟩
    rintro ⟨w', m'⟩
    refine ⟨(W.T.symm w', xor m' (C.obs (W.T.symm w'))), ?_⟩
    simp only [jointStep, Equiv.apply_symm_apply, Prod.mk.injEq, true_and, C, Bool.xor_assoc,
      Bool.xor_self, Bool.xor_false]
  have hQ0 : vacuumMeasurer.deltaQ nullVec3 = 0 := by
    rw [vacuumMeasurer.heat_flux nullVec3 nullVec3_isNull]
    simp [show vacuumMeasurer.T = 0 from rfl, Matrix.zero_mulVec, dotProduct_zero]
  have hRev := reversible_cut_zero_merges_zero_area W.toForwardWhole C false
    (fun o => (hSliceBij o).1) vacuumMeasurer vacuumMeasurer_ledger nullVec3_isNull hQ0
  exact ⟨vacuumMeasurer_ledger, hSliceBij, hJointBij, hRev.1, hRev.2.1, hRev.2.2.1, hRev.2.2.2⟩

end

end Unification.ErasureIntoGeometry

-- Axiom audit for every theorem in Unification.ErasureIntoGeometry
#print axioms Unification.ErasureIntoGeometry.measurerPlanckArea_eq_inv_four_eta
#print axioms Unification.ErasureIntoGeometry.measurerPlanckArea_pos
#print axioms Unification.ErasureIntoGeometry.log_two_div_eta_eq_four_log_two_planckArea
#print axioms Unification.ErasureIntoGeometry.measurerPlanckArea_eq_blackHole_planckArea
#print axioms Unification.ErasureIntoGeometry.area_ge_of_balanced_ledger_heat
#print axioms Unification.ErasureIntoGeometry.erasure_raises_horizon_area
#print axioms Unification.ErasureIntoGeometry.erasure_raises_horizon_area_update
#print axioms Unification.ErasureIntoGeometry.erasure_raises_horizon_area_of_bridge
#print axioms Unification.ErasureIntoGeometry.erasure_raises_horizon_area_si
#print axioms Unification.ErasureIntoGeometry.erasure_raises_horizon_area_of_einstein
#print axioms Unification.ErasureIntoGeometry.finiteRegistrarRun_erasedBits_nonneg
#print axioms Unification.ErasureIntoGeometry.histCount_le_card_of_cutTime_eq_zero
#print axioms Unification.ErasureIntoGeometry.no_silent_discard
#print axioms Unification.ErasureIntoGeometry.no_silent_discard_clean
#print axioms Unification.ErasureIntoGeometry.no_silent_discard_update
#print axioms Unification.ErasureIntoGeometry.no_silent_discard_step
#print axioms Unification.ErasureIntoGeometry.smarr_half_energy_eq_kT_eta_horizonArea
#print axioms Unification.ErasureIntoGeometry.measurer_temperature_eq_hawking_kT
#print axioms Unification.ErasureIntoGeometry.turbulent_erasure_area_growth_interlock
#print axioms Unification.ErasureIntoGeometry.turbulent_erasure_area_growth_rate_ge
#print axioms Unification.ErasureIntoGeometry.hubbleTime_pos
#print axioms Unification.ErasureIntoGeometry.hasDerivAt_apparentArea
#print axioms Unification.ErasureIntoGeometry.deriv_apparentArea_eq_four_log_two_planckArea_mul_deriv_apparentBits
#print axioms Unification.ErasureIntoGeometry.apparentHeatFlux_eq_kT_div_planckArea_mul_deriv_apparentArea
#print axioms Unification.ErasureIntoGeometry.cosmic_erasure_bounds_horizon_area_per_hubble_time
#print axioms Unification.ErasureIntoGeometry.cosmic_erasure_bounds_horizon_area_growth_integral
#print axioms Unification.ErasureIntoGeometry.nullVec3_isNull
#print axioms Unification.ErasureIntoGeometry.countermodel_unbalanced_ledger_breaks_area_bound
#print axioms Unification.ErasureIntoGeometry.reversible_cut_zero_merges_zero_area
#print axioms Unification.ErasureIntoGeometry.countermodel_reversible_cut_zero_area
