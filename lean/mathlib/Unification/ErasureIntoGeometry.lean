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

This module formalizes how logical erasure at a finite cut is written into horizon geometry
(addressing residual **H3**, no silent discard):
information erased by a finite cut does not disappear; global reversibility exports it to the
unread whole (`TimeFromReversibleWhole.erased_goes_to_whole`), Landauer's principle prices each
erased bit at `≥ k_B T ln 2` (`TimeFromReversibleWhole.landauer_per_merge`), and a balanced
Jacobson horizon ledger (`MeasuredSpacetime.LedgerBalances`) records that heat flux as a
horizon area increase of at least `4 ln 2 · l_P²` per bit.

## Prior art and scope of new content

- **Part 1 (`erasure_raises_horizon_area`, formalisation of known physics):**
  The core physical link — combining Landauer's principle (`δQ ≥ k_B T ln 2` per erased bit)
  with Jacobson's local Rindler horizon thermodynamics (`δQ = T η δA`, `η = 1 / (4 ħ G)`) to
  deduce a horizon area increase `δA ≥ 4 ln 2 · l_P²` per erased bit — is published prior art:
  - J.-W. Lee, H.-C. Kim, and J. Lee, *Gravity from quantum information*,
    arXiv:1001.5445, J. Korean Phys. Soc. **63** (2013) 1094–1098.
  - H.-C. Kim, J.-W. Lee, and J. Lee, *Black hole as an information eraser*,
    Mod. Phys. Lett. A **25** (2010) 1581–1594.
  Here Part 1 formalizes that known link inside the library's `TimeFromReversibleWhole` +
  `MeasuredSpacetime` framework with **zero new constants** (`l_P² = ħ · Jacobson.newtonG ħ η =
  1 / (4 η)` directly from the measurer's `(ħ, η)`, proved identical to `BlackHole.planckArea pc`
  whenever `η = BlackHole.jacobsonEta pc`).
- **New content in this module:**
  - **Part 2 (`no_silent_discard`, formalizing H3):**
    Renormalization / coarse-graining is an accounting device, not ontology: read as a claim
    about the world, silently discarding sub-cutoff information contradicts a balanced horizon
    ledger. Any coarse-graining (`FiniteCut` merging histories) with zero exported heat or zero
    horizon area change is forced to perform zero merges (`cutTime = 0`, `histCount ≤ |M|`,
    `ΔcutTime = 0`, `erasedBits = 0`); merging at least one bit forbids `δA = 0` and relocates
    the erased distinction into the unread whole (`erased_goes_to_whole`) and horizon geometry.
  - **Part 3 (`turbulent_erasure_area_growth_interlock`):**
    Direct composition with `Unification.Interlock.cut_clock_interlock`, yielding a single
    ordered geometric inequality chain bounding the turbulent cut's horizon area growth per tick:
    `horizonArea pc M_bh < (ln 2 / 32) · Re^(9/4) · l_P² ≤ 4 ln 2 · l_P² · ΔcutTime ≤ δA`.
  - **Part 4 (`cosmic_erasure_bounds_horizon_area_per_hubble_time` &
    `cosmic_erasure_bounds_horizon_area_growth_integral`):**
    The same accounting on the cosmological apparent horizon (`Unification.Cosmology`):
    erased bits per Hubble time `t_H = 1 / H(t)` bound the apparent-horizon area growth with
    explicit constant `4 ln 2 · l_P²` per bit (proved both per Hubble time for a `FiniteCut`
    registrar and as an exact Fundamental-Theorem-of-Calculus integral over `[t₀, t₀ + 1 / H(t₀)]`),
    forcing Hubble deceleration `H'(t) < 0` whenever positive erasure is exported.
    **Prior-art note:** Comparing cosmological-horizon Landauer erasure
    against Misner–Sharp flux and apparent-horizon area growth follows **Trivedi (2024,
    `arXiv:2407.15231`)** and **Vakili (2026, `arXiv:2611.18879`)**. Note also the physical
    modeling split with `Unification.SliceVsContainerDelta`: Part 4 below uses the **equilibrium**
    Cai–Kim balance `Q_flux = minHeat(N_A')` (`σ_irr = 0`, placing cut erasure inside `Q_flux`),
    whereas `SliceVsContainerDelta` places non-equilibrium entropy production `σ_irr` **outside**
    `Q_flux`.
  - **Part 5 (Countermodels):**
    An explicit unbalanced-ledger (non-Einstein) measurer breaks Part 1 (erasing `1` bit via a
    clean-overwrite cut `u _ o := o` on a concrete Bernoulli shift with `δQ ≥ k_B T ln 2` yet
    `δA = 0`), while a genuinely reversible slice-injective cut (`IsSliceInjective C`, bijective
    `jointStep W C`, zero memory erasure) yields `cutTime = 0` and `δA = 0` on a balanced horizon.

## Epistemic status and framing

- **Cuts and records only:** Every theorem is a mathematical statement about finite cuts,
  their records, finite-memory registrars, and horizon area functionals. The reversible whole
  `W` is a bijection on `Omega` and is never described as running an algorithm.
- **Explicit bridges and CONJECTURE labels:**
  - Jacobson's local Clausius equivalence (`MeasuredSpacetime.einstein_iff_all_ledgers_balance`)
    and Cai–Kim's apparent-horizon Friedmann equivalence
    (`Cosmology.apparent_registration_iff_friedmann_raychaudhuri`) are established results
    cited from those modules.
  - **CONJECTURE (cut-to-horizon export):** Identifying the Landauer heat dissipated by a
    finite cut's registrar (`stepRun.totalHeat` or `(bridge.run t).totalHeat`) with heat flux
    exported across a bounding local Rindler horizon (`stepRun.totalHeat ≤ m.deltaQ k`) or
    cosmological apparent horizon (`stepRun.totalHeat ≤ apparentHeatFlux U t * hubbleTime U t`)
    goes beyond Jacobson (1995) and enters as an explicit hypothesis of each theorem.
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

/-- **Part 2 (`no_silent_discard`, formalizing H3):**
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
Cosmological horizon accounting for a finite cut `C` of a reversible whole `W` over one Hubble
time `t_H = 1 / H(t)` in a spatially flat FLRW universe `U` obeying the balanced apparent-horizon
ledger (equivalently, Friedmann–Raychaudhuri `H' = -4 π G (ρ + p / c²)` via
`Cosmology.apparent_registration_iff_friedmann_raychaudhuri`):

If a finite-memory registrar step `stepRun` at the Cai–Kim bath `Cosmology.apparentBath U t`
erases at least `Δb = cutTime W C (n + 1) - cutTime W C n` bits during one Hubble time and
exports its heat across the apparent horizon (`stepRun.totalHeat ≤ apparentHeatFlux U t * t_H`),
then:
1. **Horizon area growth per Hubble time (explicit constant `4 ln 2 · l_P²` per bit):**
   `4 * Real.log 2 * planckArea pc * Δb ≤ hubbleTime U t * deriv (apparentArea U) t`.
2. **Hubble deceleration lower bound (explicit constant `G ħ ln 2 / (2 π c⁵)`):**
   `(pc.G * pc.ħ * Real.log 2 / (2 * Real.pi * pc.c ^ 5)) * (U.H t) ^ 4 * Δb ≤ -U.H' t`.
   (In particular, pure de Sitter `H' = 0` admits zero exported erasure.)

Physical identification (CONJECTURE beyond Cai & Kim 2005): `stepRun.totalHeat ≤
apparentHeatFlux U t * hubbleTime U t` identifies the cut's erasure heat over one Hubble time
with the outward Misner–Sharp heat flux across the apparent horizon. -/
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
(`erasure_raises_horizon_area`).

Explicit witness:
- `m := nonEinsteinZeroAreaMeasurer` (`T = 1`, `R = 0`, `ℓ = c = ħ = η = pencil = 1`),
- `W` = two-sided Bernoulli shift on `ℤ → Bool`, `C` = 1-bit clean-overwrite cut (`M = Bool`,
  `C.u _ o := o`, which genuinely erases 1 memory bit per tick via `stepMemoryErasureBits`),
- `stepRun` = a valid `RecordPrice.FiniteRegistrarRun Unit m.bath` erasing `1` uniform bit
  at exact Landauer heat `m.bath.kT * ln 2 = ln 2 / (2 π)`.

Then:
1. `¬ LedgerBalances m`, and Einstein's field equation fails for **every** `Λ : ℝ`.
2. The cut erases `1` full bit in tick `1 → 2` (`cutTime W C 2 - cutTime W C 1 = 1` and
   `∀ o, stepMemoryErasureBits C o = 1`),
   with `stepRun.erasedBits = 1` and `m.bath.kT * Real.log 2 ≤ stepRun.totalHeat ≤ m.deltaQ nullVec3`.
3. Yet the horizon area change is identically zero (`m.deltaA nullVec3 = 0`), strictly below
   `4 * Real.log 2 * measurerPlanckArea m * (cutTime W C 2 - cutTime W C 1)`. -/
theorem countermodel_unbalanced_ledger_breaks_area_bound :
    let m := nonEinsteinZeroAreaMeasurer
    let shift : (ℤ → Bool) ≃ (ℤ → Bool) :=
      { toFun := fun f n => f (n + 1)
        invFun := fun f n => f (n - 1)
        left_inv := fun f => by ext n; simp
        right_inv := fun f => by ext n; simp }
    let W : ReversibleWhole (ℤ → Bool) := ⟨shift⟩
    let C : FiniteCut (ℤ → Bool) Bool Bool := ⟨fun f => f 0, fun _ o => o⟩
    ¬ LedgerBalances m ∧
    (∀ Λ : ℝ,
      m.R - ((1 / 2 : ℝ) * minkowskiTrace m.R) • minkowskiMatrix 3 +
        Λ • minkowskiMatrix 3 ≠ (8 * Real.pi * newtonG m.ħ m.η) • m.T) ∧
    ∃ stepRun : RecordPrice.FiniteRegistrarRun Unit m.bath,
      cutTime W C 2 - cutTime W C 1 = 1 ∧
      cutTime W C 2 - cutTime W C 1 ≤ stepRun.erasedBits ∧
      m.bath.kT * Real.log 2 ≤ stepRun.totalHeat ∧
      stepRun.totalHeat ≤ m.deltaQ nullVec3 ∧
      m.deltaA nullVec3 = 0 ∧
      m.deltaA nullVec3 <
        4 * Real.log 2 * measurerPlanckArea m * (cutTime W C 2 - cutTime W C 1) := by
  intro m shift W C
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
  -- 4. Compute `cutTime W C 2 - cutTime W C 1 = 1` on the Bernoulli shift.
  have hshift_iter : ∀ (k : ℕ) (f : ℤ → Bool) (n : ℤ), (shift^[k] f) n = f (n + k) := by
    intro k
    induction k with
    | zero => intro f n; simp
    | succ k ih =>
      intro f n
      rw [Function.iterate_succ_apply',
        show shift (shift^[k] f) n = (shift^[k] f) (n + 1) from rfl, ih]
      congr 1
      push_cast
      ring
  have hsurj : ∀ t : ℕ, realizedHistories W C t = Set.univ := by
    intro t
    ext h
    simp only [Set.mem_univ, iff_true, realizedHistories, Set.mem_range]
    refine ⟨fun n => if hn : 0 ≤ n ∧ n < (t : ℤ) then h ⟨n.toNat, by omega⟩ else false, ?_⟩
    ext i
    simp only [history, C, W, hshift_iter, zero_add]
    have hi1 : (0 : ℤ) ≤ (i.val : ℤ) := Nat.cast_nonneg _
    have hi2 : (i.val : ℤ) < (t : ℤ) := Nat.cast_lt.mpr i.isLt
    simp [hi1, hi2]
  have hcount : ∀ t : ℕ, histCount W C t = 2 ^ t := by
    intro t
    unfold histCount
    rw [hsurj t]
    simp
  have hct1 : cutTime W C 1 = 0 := by
    unfold cutTime mergedBitsLower
    rw [hcount 1]
    simp
  have hct2 : cutTime W C 2 = 1 := by
    unfold cutTime mergedBitsLower
    rw [hcount 2]
    have hlog4 : Real.logb 2 ((2 ^ 2 : ℕ) : ℝ) = 2 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
      norm_num
    have hlog2 : Real.logb 2 (Fintype.card Bool : ℝ) = 1 := by
      simp [Fintype.card_bool]
    rw [hlog4, hlog2]
    norm_num
  have hInc : cutTime W C 2 - cutTime W C 1 = 1 := by rw [hct2, hct1]; ring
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
Any reversible cut whose realized histories never overflow its memory (`∀ t, histCount W C t ≤
Fintype.card M`, in particular whenever `Function.Injective (Function.uncurry C.u)`) has
identically zero `cutTime` (`cutTime W C t = 0`), admits a zero-operation zero-heat
`CutThermodynamicBridge` to any balanced local Rindler horizon `m`, and when the horizon
receives only that zero exported heat (`m.deltaQ k = 0`), the horizon area change is
identically zero (`m.deltaA k = 0`). -/
theorem reversible_cut_zero_merges_zero_area {Omega O M : Type*} {d : ℕ}
    [Fintype M] [Nonempty M]
    (W : ReversibleWhole Omega) (C : FiniteCut Omega O M)
    (hNoOverflow : ∀ t : ℕ, histCount W C t ≤ Fintype.card M)
    (m : Measurer d) (hBal : LedgerBalances m)
    {k : Fin d → ℝ} (hk : IsNull k)
    (hZeroQ : m.deltaQ k = 0) :
    (∀ t : ℕ, cutTime W C t = 0) ∧
    (∀ t : ℕ, cutTime W C (t + 1) - cutTime W C t = 0) ∧
    (∃ bridge : CutThermodynamicBridge W C Unit m.bath,
      ∀ t : ℕ, (bridge.run t).totalHeat = 0 ∧ (bridge.run t).totalHeat = m.deltaQ k) ∧
    m.deltaA k = 0 := by
  have hct0 : ∀ t : ℕ, cutTime W C t = 0 := by
    intro t
    unfold cutTime mergedBitsLower
    by_cases h0 : histCount W C t = 0
    · rw [h0, Nat.cast_zero, Real.logb_zero]
      have hM : (1 : ℝ) ≤ (Fintype.card M : ℝ) := by exact_mod_cast Fintype.card_pos (α := M)
      have hlogM : 0 ≤ Real.logb 2 (Fintype.card M : ℝ) := Real.logb_nonneg one_lt_two hM
      exact max_eq_left (by linarith)
    · have hpos : (0 : ℝ) < (histCount W C t : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
      have hle : (histCount W C t : ℝ) ≤ (Fintype.card M : ℝ) := by exact_mod_cast hNoOverflow t
      have hlog : Real.logb 2 (histCount W C t : ℝ) ≤ Real.logb 2 (Fintype.card M : ℝ) :=
        Real.logb_le_logb_of_le one_lt_two hpos hle
      exact max_eq_left (by linarith)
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
  let bridge : CutThermodynamicBridge W C Unit m.bath :=
    { run := fun _ => zeroRun
      mergedBits_le_erasedBits := fun t => by rw [hct0 t, hZeroErased] }
  have hA0 : m.deltaA k = 0 := by
    have hLed := hBal k hk
    rw [hZeroQ] at hLed
    exact (mul_eq_zero.mp hLed.symm).resolve_left (mul_pos (temperature_pos m) m.η_pos).ne'
  refine ⟨hct0, fun t => by rw [hct0 (t + 1), hct0 t, sub_self],
    ⟨bridge, fun _ => ⟨hZeroHeat, hZeroHeat.trans hZeroQ.symm⟩⟩, hA0⟩

/-- **Countermodel 5b (concrete witness — `countermodel_reversible_cut_zero_area`):**
An explicit reversible 1-bit whole (`W.T = Equiv.swap false true` on `Bool`) observed by a
genuinely slice-injective (zero-memory-erasure) cut (`C = ⟨id, fun m _ => m⟩`, `M = Bool`)
coupled to the balanced `MeasuredSpacetime.vacuumMeasurer` along `nullVec3`:
1. `LedgerBalances vacuumMeasurer` holds.
2. No memory bits are ever erased: `IsSliceInjective C` and `Function.Bijective (jointStep W C)`
   (with `∀ o, stepMemoryErasureBits C o = 0`), and `cutTime W C t = 0` for all `t`.
3. There is a zero-heat `CutThermodynamicBridge` matching `vacuumMeasurer.deltaQ nullVec3 = 0`,
   giving zero horizon area change `vacuumMeasurer.deltaA nullVec3 = 0`. -/
theorem countermodel_reversible_cut_zero_area :
    let W : ReversibleWhole Bool := ⟨Equiv.swap false true⟩
    let C : FiniteCut Bool Bool Bool := ⟨id, fun m _ => m⟩
    LedgerBalances vacuumMeasurer ∧
    (IsSliceInjective C ∧ Function.Bijective (jointStep W C) ∧
      ∀ o : Bool, stepMemoryErasureBits C o = 0) ∧
    (∀ t : ℕ, cutTime W C t = 0) ∧
    (∀ t : ℕ, cutTime W C (t + 1) - cutTime W C t = 0) ∧
    (∃ bridge : CutThermodynamicBridge W C Unit vacuumMeasurer.bath,
      ∀ t : ℕ, (bridge.run t).totalHeat = 0 ∧
        (bridge.run t).totalHeat = vacuumMeasurer.deltaQ nullVec3) ∧
    vacuumMeasurer.deltaA nullVec3 = 0 := by
  intro W C
  have hNoOverflow : ∀ t : ℕ, histCount W C t ≤ Fintype.card Bool := by
    intro t
    unfold histCount realizedHistories
    calc
      (Set.range (history W C t)).ncard
          ≤ (Set.univ : Set Bool).ncard := by
            rw [← Set.image_univ]
            exact Set.ncard_image_le (Set.toFinite _)
      _ = Fintype.card Bool := by simp
  have hSlice : IsSliceInjective C := fun _ _ _ h => h
  have hBij : Function.Bijective (jointStep W C) :=
    jointStep_bijective_of_sliceInjective W C hSlice
  have hZeroMem : ∀ o : Bool, stepMemoryErasureBits C o = 0 :=
    fun o => stepMemoryErasureBits_eq_zero_of_sliceInjective C hSlice o
  have hQ0 : vacuumMeasurer.deltaQ nullVec3 = 0 := by
    rw [vacuumMeasurer.heat_flux nullVec3 nullVec3_isNull]
    simp [show vacuumMeasurer.T = 0 from rfl, Matrix.zero_mulVec, dotProduct_zero]
  have hRev := reversible_cut_zero_merges_zero_area W C hNoOverflow vacuumMeasurer
    vacuumMeasurer_ledger nullVec3_isNull hQ0
  exact ⟨vacuumMeasurer_ledger, ⟨hSlice, hBij, hZeroMem⟩,
    hRev.1, hRev.2.1, hRev.2.2.1, hRev.2.2.2⟩

end

end Unification.ErasureIntoGeometry

-- Axiom audit for every theorem in Unification.ErasureIntoGeometry
#print axioms Unification.ErasureIntoGeometry.measurerPlanckArea_eq_inv_four_eta
#print axioms Unification.ErasureIntoGeometry.measurerPlanckArea_pos
#print axioms Unification.ErasureIntoGeometry.log_two_div_eta_eq_four_log_two_planckArea
#print axioms Unification.ErasureIntoGeometry.measurerPlanckArea_eq_blackHole_planckArea
#print axioms Unification.ErasureIntoGeometry.area_ge_of_balanced_ledger_heat
#print axioms Unification.ErasureIntoGeometry.erasure_raises_horizon_area
#print axioms Unification.ErasureIntoGeometry.erasure_raises_horizon_area_of_bridge
#print axioms Unification.ErasureIntoGeometry.erasure_raises_horizon_area_si
#print axioms Unification.ErasureIntoGeometry.erasure_raises_horizon_area_of_einstein
#print axioms Unification.ErasureIntoGeometry.finiteRegistrarRun_erasedBits_nonneg
#print axioms Unification.ErasureIntoGeometry.histCount_le_card_of_cutTime_eq_zero
#print axioms Unification.ErasureIntoGeometry.no_silent_discard
#print axioms Unification.ErasureIntoGeometry.no_silent_discard_clean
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
