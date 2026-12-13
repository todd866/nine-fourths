import Unification.K41FromLedger
import Unification.StosszahlFromErasure
import Unification.ErasureIntoGeometry
import Unification.AlignmentArrow
import Unification.Foundations
import Unification.Interlock
import Whole.SelfUpdateRecorder

/-!
# Genuine Single-Conclusion Cross-Domain Interlock Chains (`I1–I3`)

This module replaces the audited conjunction bundles (`CrossDomainInterlock.*_bundle`,
`Chain.unification_bundle`, `Spine.*_bundle`) with **single-conclusion cross-domain theorems**
whose proofs genuinely compose the newly merged root modules (`K41FromLedger`,
`StosszahlFromErasure`, `ErasureIntoGeometry`, `AlignmentArrow`, `Interlock`, `Foundations`,
`Whole.SelfUpdateRecorder`, `MeasuredSpacetime`, `BlackHole`, `Cosmology`).

**Canonical spine entry point:** For the unified seven-item capstone theorem across the whole
repository (which composes `viscous_arrow_d3_ordered_area_chain` with `PolyaReturns`,
`OneInterface`, and `Chain.horizonRegistrar` to discharge all intermediate hypotheses), see
`Unification.Spine.emergent_spacetime` (`Unification/Spine.lean`).

Every headline theorem in this file has **one single inequality** (or one `OrderedAreaChain`) as
its conclusion — never an `And.intro` bundle of unrelated domain facts — and its proof requires
each contributing module in sequence:

1. **Viscous-Arrow-to-Geometry Chain (Section 1 — replaces the fluid/horizon/viscosity core of
   `CrossDomainInterlock.k41_root_fluid_horizon_interlock_bundle`):**
   - `viscous_arrow_to_geometry` & `viscous_arrow_to_geometry_si`:
     `K41FromLedger.CascadeCutoffLedger` (`K = Re^(3/4)` from shell ledger balance, no dimensional
     analysis) → `Whole.SelfUpdateRecorder` (`(1/128) Re^(9/4) ≤ m` on an open set, no `H1`) →
     `StosszahlFromErasure` (marginal-cut correlation discard → Landauer heat
     `≥ k_B T ln 2 · I_bits`, no postulated `StosszahlansatzBridge`) → `ErasureIntoGeometry`
     (balanced Jacobson horizon ledger `LedgerBalances m_hor` → `4 ln 2 · l_P²` per bit) →
     **one inequality:**
     `(Real.log 2 / 32) * CL.reynolds ^ (9 / 4) * l_P² ≤ m_hor.deltaA k_hor`.
   - `kac_viscous_arrow_to_geometry` & `kac_cleanOverwrite_viscous_arrow_to_geometry`:
     Concrete Kac-ring (`MovingSurfaceArrow.kacStep S`) instantiation via
     `StosszahlFromErasure.kac_perTick_coarseEntropy_eq_discarded_mutualInfo` and
     `kac_perTick_heat_floor`, plus `kac_exists_ensemble_covering_k41` proving non-vacuity.
   - `viscous_arrow_d3_exceeds_horizon_area` & `viscous_arrow_d3_ordered_area_chain`:
     Full `d = 3` chain adding `Interlock.ledger_maintenance_bounded_iff_d3`
     (`RecordMaintenanceCost` + `LedgerOrbit` + `MeasuredSpacetime`) and `BlackHole` Smarr
     capacity (`horizonInterlockThreshold pc M_bh < CL.reynolds`) to conclude
     **one strict inequality:** `BlackHole.horizonArea pc M_bh < m_hor.deltaA k_hor`.

2. **Ledger-Derived CKN Container vs. Horizon Reynolds Ratio (Section 2 — replaces the core of
   `CrossDomainInterlock.horizon_vs_container_reynolds_one_ninth_gap_bundle`):**
   - `ledger_flow_ckn_container_reynolds_cap` & `ledger_flow_ckn_container_reynolds_ratio_le`:
     Composes `K41FromLedger.CascadeCutoffLedger` + `Whole.SelfUpdateRecorder` (no `H1`) +
     `SliceVsContainerDelta.cknBulkEntropy` + `Foundations.maxHorizonRe` / `horizonBitsAtRadius`
     to prove **one inequality** bounding `CL.reynolds / maxHorizonRe pc L` by
     `(128 C ln 2 / π)^(4/9) (L / ℓ_P)^(-2/9)` (and `CL.reynolds ∝ N_H^(1/3)`).

3. **Oscillator Alignment Arrow to Horizon Geometry & Cosmic Deceleration (Section 3):**
   - `alignment_arrow_raises_horizon_area` & `alignment_cutTime_raises_horizon_area`:
     Composes `AlignmentArrow` (`K > 0`, `orderParamSq θ`, `liouville_export` /
     `cutTime_alignment_heat_rate`) + `RecordPrice` + `ErasureIntoGeometry` (`LedgerBalances`) →
     **one inequality:** `4 l_P² · K (N r² - 1) dt ≤ m_hor.deltaA k_hor`.
   - `alignment_arrow_forces_hubble_deceleration`:
     Composes `AlignmentArrow` + `ErasureIntoGeometry` + `Cosmology` → **one inequality** bounding
     FLRW Hubble deceleration `-U.H' t` below by `(G ħ / (2 π c⁵)) H³ K (N r² - 1)`.

4. **Viscous Arrow to Cosmological Horizon Area & Hubble Deceleration (Section 4):**
   - `viscous_arrow_bounds_cosmic_area_per_hubble_time` &
     `viscous_arrow_forces_hubble_deceleration`:
     Composes `K41FromLedger` + `Whole.SelfUpdateRecorder` + `StosszahlFromErasure` +
     `ErasureIntoGeometry` + `Cosmology` → **one inequality** bounding FLRW apparent-horizon area
     growth per Hubble time and Hubble deceleration `-U.H' t` directly from `CL.reynolds^(9/4)`.

5. **I2 Necessity Countermodels (Section 5):**
   - `countermodel_product_update_zero_viscous_area`: dropping correlation creation (`T = f × g`)
     gives zero discarded bits, zero heat, and zero horizon area growth on a balanced horizon.
   - `countermodel_unbalanced_horizon_breaks_viscous_area`: dropping `LedgerBalances m_hor`
     admits strictly positive Kac marginal-cut discard heat yet `m_hor.deltaA k_hor = 0`.
   - `countermodel_zero_coupling_zero_alignment_area`: dropping `K > 0` in `AlignmentArrow`
     gives zero divergence, zero heat, and zero horizon area growth.

## Epistemic Status and Framing

All theorems are mathematical statements about finite cuts, their shell/marginal ledgers,
finite-memory registrars, and horizon area functionals. Physical identifications exporting cut
Landauer heat into a bounding Rindler or cosmological apparent horizon carry the explicit
**CONJECTURE** status documented in `Unification.ErasureIntoGeometry`.
-/

namespace Unification.InterlockChains

open Finset Filter Topology
open scoped BigOperators
open Unification.K41FromLedger
open Unification.StosszahlFromErasure
open Unification.ErasureIntoGeometry
open Unification.AlignmentArrow
open Unification.Interlock
open Unification.MeasuredSpacetime
open Unification.Jacobson
open Unification.BlackHole
open Unification.Cosmology
open Unification.TimeFromReversibleWhole
open Unification.RecordMaintenanceCost
open Unification.LedgerOrbit

noncomputable section

/-! ## Section 1: Viscous-Arrow-to-Geometry Chain
    (`StosszahlFromErasure` + `K41FromLedger` + `SelfUpdateRecorder` + `ErasureIntoGeometry`) -/

/-- Helper lemma: on any `CascadeCutoffLedger` with `2 ≤ CL.reynolds^(3/4)`, an `m`-product
`Whole.SelfUpdateRecorder` agreeing with `Whole.resolvedVertex ⌊CL.cutoffRatio⌋₊` on a nonempty
open set obeys `(1 / 128) * CL.reynolds^(9/4) ≤ m` (zero K41 dimensional analysis, zero `H1`). -/
theorem self_update_recorder_lower_of_cascadeLedger
    (CL : CascadeCutoffLedger)
    (hK2 : 2 ≤ CL.reynolds ^ ((3 : ℝ) / 4))
    {m : ℕ}
    (R_rec : Whole.SelfUpdateRecorder ⌊CL.cutoffRatio⌋₊ m)
    {U : Set (Whole.resolvedVelocities ⌊CL.cutoffRatio⌋₊)}
    (hUopen : IsOpen U) (hUne : U.Nonempty)
    (hagree : ∀ v ∈ U, R_rec.eval v = Whole.resolvedVertex ⌊CL.cutoffRatio⌋₊ v v) :
    (1 / 128 : ℝ) * CL.reynolds ^ ((9 : ℝ) / 4) ≤ (m : ℝ) := by
  have hfloor_eq : ⌊CL.cutoffRatio⌋₊ = Whole.k41Cutoff 1 CL.reynolds := by
    rw [CL.cutoffRatio_eq, Whole.k41Cutoff, one_mul]
  have hRec : (1 ^ 3 / 64 : ℝ) * CL.reynolds ^ ((9 : ℝ) / 4) / 2 ≤ (m : ℝ) := by
    generalize hKgen : ⌊CL.cutoffRatio⌋₊ = K at R_rec U hUopen hUne hagree hfloor_eq
    subst hfloor_eq
    exact Whole.self_update_recorder_k41_lower (c₀ := 1) (Re := CL.reynolds) zero_lt_one
      CL.reynolds_pos (by simpa [one_mul] using hK2) R_rec hUopen hUne hagree
  linarith

/-- **Target Chain 1a (`viscous_arrow_to_geometry` — General Marginal-Cut Form):**
One theorem, one conclusion, genuinely composing four domain modules:
1. `K41FromLedger` (`CascadeCutoffLedger`): derives `K = Re^(3/4)` from zero-storage shell ledger
   balance + quadratic coupling + viscous reset balance (no K41 dimensional analysis).
2. `Whole.SelfUpdateRecorder`: derives `(1 / 128) Re^(9/4) ≤ m` on a nonempty open set of resolved
   velocity states (no `H1` record-size assumption).
3. `StosszahlFromErasure`: a finite reversible two-component marginal cut `(A × B, T)` discarding
   correlation bits `coarseEntropyIncreaseBits T pA pB = mutualInfoBits q` (`m ≤` discarded bits)
   forces per-tick Landauer heat `≥ k_B T ln 2 · coarseEntropyIncreaseBits T pA pB` on any
   `RecordPrice.FiniteRegistrarRun` erasing at least `mutualInfoBits q` bits (no postulated
   `StosszahlansatzBridge`).
4. `ErasureIntoGeometry` + `MeasuredSpacetime`: exporting that heat across a balanced local Rindler
   horizon (`LedgerBalances m_hor`, `stepRun.totalHeat ≤ m_hor.deltaQ k_hor`) cancels
   `m_hor.temperature` identically and raises horizon area by `≥ 4 ln 2 · l_P²` per bit.

**Single conclusion:**
`(Real.log 2 / 32) * CL.reynolds ^ (9 / 4) * measurerPlanckArea m_hor ≤ m_hor.deltaA k_hor`. -/
theorem viscous_arrow_to_geometry
    {A B Cell : Type*} [Fintype A] [Fintype B] [DecidableEq Cell] [Fintype Cell]
    {d_hor m : ℕ}
    -- (1) Root-level shell cascade ledger (derives K = Re^(3/4), zero K41 input)
    (CL : CascadeCutoffLedger)
    (hK2 : 2 ≤ CL.reynolds ^ ((3 : ℝ) / 4))
    -- (2) Open-set 3D self-update recorder (derives (1/128) Re^(9/4) ≤ m, zero H1 input)
    (R_rec : Whole.SelfUpdateRecorder ⌊CL.cutoffRatio⌋₊ m)
    {U : Set (Whole.resolvedVelocities ⌊CL.cutoffRatio⌋₊)}
    (hUopen : IsOpen U) (hUne : U.Nonempty)
    (hagree : ∀ v ∈ U, R_rec.eval v = Whole.resolvedVertex ⌊CL.cutoffRatio⌋₊ v v)
    -- (3) Reversible two-component marginal cut discarding ≥ m bits per tick (StosszahlFromErasure)
    (T : (A × B) ≃ (A × B))
    (pA : Landauer.ProbDist A) (pB : Landauer.ProbDist B)
    (hDiscard : (m : ℝ) ≤ coarseEntropyIncreaseBits T pA pB)
    -- (4) Balanced local Rindler horizon & exported registrar heat (ErasureIntoGeometry)
    (m_hor : Measurer d_hor) (hBal : LedgerBalances m_hor)
    {k_hor : Fin d_hor → ℝ} (hk_hor : IsNull k_hor)
    (stepRun : RecordPrice.FiniteRegistrarRun Cell m_hor.bath)
    (hErase : mutualInfoBits ((pA.prod pB).mapEquiv T) ≤ stepRun.erasedBits)
    (hExport : stepRun.totalHeat ≤ m_hor.deltaQ k_hor) :
    (Real.log 2 / 32) * CL.reynolds ^ ((9 : ℝ) / 4) * measurerPlanckArea m_hor ≤
      m_hor.deltaA k_hor := by
  -- Step 1+2 (`K41FromLedger` + `Whole.SelfUpdateRecorder`): `(1/128) Re^(9/4) ≤ m`.
  have hm : (1 / 128 : ℝ) * CL.reynolds ^ ((9 : ℝ) / 4) ≤ (m : ℝ) :=
    self_update_recorder_lower_of_cascadeLedger CL hK2 R_rec hUopen hUne hagree
  -- Step 3 (`StosszahlFromErasure`): marginal-cut discard forces Landauer heat per tick.
  have hHeatTick :
      m_hor.bath.kT * Real.log 2 * coarseEntropyIncreaseBits T pA pB ≤ stepRun.totalHeat :=
    (registrar_discarded_correlation_heat_ge T pA pB stepRun hErase).2
  have hLandPos : 0 ≤ m_hor.bath.kT * Real.log 2 :=
    (mul_pos m_hor.bath.kT_pos (Real.log_pos one_lt_two)).le
  have hHeatRe :
      m_hor.bath.kT * Real.log 2 * ((1 / 128 : ℝ) * CL.reynolds ^ ((9 : ℝ) / 4)) ≤
        m_hor.deltaQ k_hor := by
    calc
      m_hor.bath.kT * Real.log 2 * ((1 / 128 : ℝ) * CL.reynolds ^ ((9 : ℝ) / 4))
          ≤ m_hor.bath.kT * Real.log 2 * (m : ℝ) :=
            mul_le_mul_of_nonneg_left hm hLandPos
      _ ≤ m_hor.bath.kT * Real.log 2 * coarseEntropyIncreaseBits T pA pB :=
            mul_le_mul_of_nonneg_left hDiscard hLandPos
      _ ≤ stepRun.totalHeat := hHeatTick
      _ ≤ m_hor.deltaQ k_hor := hExport
  -- Step 4 (`ErasureIntoGeometry`): balanced Jacobson horizon converts heat to `4 ln 2 l_P²` / bit.
  have hArea := area_ge_of_balanced_ledger_heat m_hor hBal hk_hor hHeatRe
  have hlhs :
      (Real.log 2 / 32) * CL.reynolds ^ ((9 : ℝ) / 4) * measurerPlanckArea m_hor =
        4 * Real.log 2 * measurerPlanckArea m_hor *
          ((1 / 128 : ℝ) * CL.reynolds ^ ((9 : ℝ) / 4)) := by
    ring
  rwa [hlhs]

/-- SI-units specialization of `viscous_arrow_to_geometry`: when `m_hor.η = jacobsonEta pc`,
`measurerPlanckArea m_hor` equals `BlackHole.planckArea pc` identically, giving one inequality
`(Real.log 2 / 32) * CL.reynolds ^ (9 / 4) * planckArea pc ≤ m_hor.deltaA k_hor`. -/
theorem viscous_arrow_to_geometry_si
    {A B Cell : Type*} [Fintype A] [Fintype B] [DecidableEq Cell] [Fintype Cell]
    {d_hor m : ℕ} (pc : PhysicalConstants)
    (CL : CascadeCutoffLedger)
    (hK2 : 2 ≤ CL.reynolds ^ ((3 : ℝ) / 4))
    (R_rec : Whole.SelfUpdateRecorder ⌊CL.cutoffRatio⌋₊ m)
    {U : Set (Whole.resolvedVelocities ⌊CL.cutoffRatio⌋₊)}
    (hUopen : IsOpen U) (hUne : U.Nonempty)
    (hagree : ∀ v ∈ U, R_rec.eval v = Whole.resolvedVertex ⌊CL.cutoffRatio⌋₊ v v)
    (T : (A × B) ≃ (A × B))
    (pA : Landauer.ProbDist A) (pB : Landauer.ProbDist B)
    (hDiscard : (m : ℝ) ≤ coarseEntropyIncreaseBits T pA pB)
    (m_hor : Measurer d_hor) (hEta : m_hor.η = jacobsonEta pc) (hBal : LedgerBalances m_hor)
    {k_hor : Fin d_hor → ℝ} (hk_hor : IsNull k_hor)
    (stepRun : RecordPrice.FiniteRegistrarRun Cell m_hor.bath)
    (hErase : mutualInfoBits ((pA.prod pB).mapEquiv T) ≤ stepRun.erasedBits)
    (hExport : stepRun.totalHeat ≤ m_hor.deltaQ k_hor) :
    (Real.log 2 / 32) * CL.reynolds ^ ((9 : ℝ) / 4) * planckArea pc ≤ m_hor.deltaA k_hor := by
  have h := viscous_arrow_to_geometry CL hK2 R_rec hUopen hUne hagree T pA pB hDiscard
    m_hor hBal hk_hor stepRun hErase hExport
  rwa [measurerPlanckArea_eq_blackHole_planckArea m_hor pc hEta] at h

/-- Non-vacuity helper for the Kac-ring instantiation: for any nontrivial Kac ring
(`0 < S.card < N`) with nonzero magnetization `Δ_t ≠ 0` at tick `t`, the per-tick coarse entropy
increase in bits is strictly positive (`StosszahlFromErasure.kac_perTick_coarseEntropy_eq_discarded_mutualInfo`),
so there always exists a finite ensemble size `K_ens : ℕ` covering any finite channel count `m`. -/
theorem kac_exists_ensemble_covering_k41 {N : ℕ} [NeZero N]
    (S : Finset (ZMod N)) (Δ₀ : ℝ) (hΔ₀ : |Δ₀| ≤ 1) (t : ℕ)
    (hSpos : 0 < S.card) (hSlt : S.card < N)
    (hΔt : MovingSurfaceArrow.kacCoarseDelta (kacMarkerFraction S) Δ₀ t ≠ 0) (m : ℕ) :
    let μ := kacMarkerFraction S
    let Δ_t := MovingSurfaceArrow.kacCoarseDelta μ Δ₀ t
    let ΔH_bits :=
      (MovingSurfaceArrow.binEntropy ((1 + MovingSurfaceArrow.kacCoarseDelta μ Δ₀ (t + 1)) / 2) -
        MovingSurfaceArrow.binEntropy ((1 + Δ_t) / 2)) / Real.log 2
    ∃ K_ens : ℕ, (m : ℝ) ≤ (K_ens : ℝ) * ΔH_bits := by
  dsimp only
  have hpos := (kac_perTick_coarseEntropy_eq_discarded_mutualInfo S Δ₀ hΔ₀ t).2.2.mpr
    ⟨hSpos, hSlt, hΔt⟩
  obtain ⟨K_ens, hK⟩ := exists_nat_gt ((m : ℝ) /
    ((MovingSurfaceArrow.binEntropy ((1 + MovingSurfaceArrow.kacCoarseDelta (kacMarkerFraction S) Δ₀ (t + 1)) / 2) -
      MovingSurfaceArrow.binEntropy ((1 + MovingSurfaceArrow.kacCoarseDelta (kacMarkerFraction S) Δ₀ t) / 2)) /
      Real.log 2))
  refine ⟨K_ens, ?_⟩
  exact ((div_lt_iff₀ hpos).mp hK).le

/-- **Target Chain 1b (`kac_viscous_arrow_to_geometry` — Explicit Kac-Ring Instantiation):**
Instantiates the viscous-arrow-to-geometry chain directly on `K_ens` parallel Kac rings
(`MovingSurfaceArrow.kacStep S`, Kac 1956):
1. Each Kac ring discards `ΔH_bits = I_bits(q_t)` of site–spin correlation at tick `t`
   (`StosszahlFromErasure.kac_perTick_coarseEntropy_eq_discarded_mutualInfo`) and pays
   `≥ k_B T · ΔH_nats = k_B T ln 2 · ΔH_bits` on its `FiniteRegistrarRun` (`kac_perTick_heat_floor`).
2. With `K41FromLedger.CascadeCutoffLedger` + `Whole.SelfUpdateRecorder` (`(1/128) Re^(9/4) ≤ m`)
   accounted for by the `K_ens` Kac marginal-cut discards (`(m : ℝ) ≤ K_ens * ΔH_bits`),
3. Exporting the summed Kac heat across a balanced local Rindler horizon (`LedgerBalances m_hor`)
   yields **one single geometric inequality**:
   `(Real.log 2 / 32) * CL.reynolds ^ (9 / 4) * measurerPlanckArea m_hor ≤ m_hor.deltaA k_hor`. -/
theorem kac_viscous_arrow_to_geometry
    {N K_ens d_hor m : ℕ} [NeZero N] {Cell : Type*} [DecidableEq Cell] [Fintype Cell]
    -- (1) Root-level shell cascade ledger + open-set 3D self-update recorder
    (CL : CascadeCutoffLedger)
    (hK2 : 2 ≤ CL.reynolds ^ ((3 : ℝ) / 4))
    (R_rec : Whole.SelfUpdateRecorder ⌊CL.cutoffRatio⌋₊ m)
    {U : Set (Whole.resolvedVelocities ⌊CL.cutoffRatio⌋₊)}
    (hUopen : IsOpen U) (hUne : U.Nonempty)
    (hagree : ∀ v ∈ U, R_rec.eval v = Whole.resolvedVertex ⌊CL.cutoffRatio⌋₊ v v)
    -- (2) Concrete Kac ring parameters at tick `t`
    (S : Finset (ZMod N)) (Δ₀ : ℝ) (hΔ₀ : |Δ₀| ≤ 1) (t : ℕ)
    (hDiscard :
      let μ := kacMarkerFraction S
      let Δ_t := MovingSurfaceArrow.kacCoarseDelta μ Δ₀ t
      (m : ℝ) ≤ (K_ens : ℝ) *
        ((MovingSurfaceArrow.binEntropy ((1 + MovingSurfaceArrow.kacCoarseDelta μ Δ₀ (t + 1)) / 2) -
          MovingSurfaceArrow.binEntropy ((1 + Δ_t) / 2)) / Real.log 2))
    -- (3) Balanced local Rindler horizon & per-ring registrar runs exporting total heat
    (m_hor : Measurer d_hor) (hBal : LedgerBalances m_hor)
    {k_hor : Fin d_hor → ℝ} (hk_hor : IsNull k_hor)
    (runs : Fin K_ens → RecordPrice.FiniteRegistrarRun Cell m_hor.bath)
    (hErase : ∀ i : Fin K_ens,
      let μ := kacMarkerFraction S
      let Δ_t := MovingSurfaceArrow.kacCoarseDelta μ Δ₀ t
      let hΔ_t := abs_kacCoarseDelta_le_one (kacMarkerFraction_nonneg S)
        (kacMarkerFraction_le_one S) hΔ₀ t
      mutualInfoBits ((Landauer.ProbDist.uniform.prod (spinDist Δ_t hΔ_t)).mapEquiv
        (MovingSurfaceArrow.kacStep S)) ≤ (runs i).erasedBits)
    (hExport : (∑ i : Fin K_ens, (runs i).totalHeat) ≤ m_hor.deltaQ k_hor) :
    (Real.log 2 / 32) * CL.reynolds ^ ((9 : ℝ) / 4) * measurerPlanckArea m_hor ≤
      m_hor.deltaA k_hor := by
  set μ := kacMarkerFraction S
  set Δ_t := MovingSurfaceArrow.kacCoarseDelta μ Δ₀ t
  set ΔH_nats :=
    MovingSurfaceArrow.binEntropy ((1 + MovingSurfaceArrow.kacCoarseDelta μ Δ₀ (t + 1)) / 2) -
      MovingSurfaceArrow.binEntropy ((1 + Δ_t) / 2)
  have hlogPos : 0 < Real.log 2 := Real.log_pos one_lt_two
  -- Step 1 (`K41FromLedger` + `Whole.SelfUpdateRecorder`): `(1/128) Re^(9/4) ≤ m`.
  have hm : (1 / 128 : ℝ) * CL.reynolds ^ ((9 : ℝ) / 4) ≤ (m : ℝ) :=
    self_update_recorder_lower_of_cascadeLedger CL hK2 R_rec hUopen hUne hagree
  -- Step 2 (`StosszahlFromErasure.kac_perTick_heat_floor`): each Kac ring pays `k_B T · ΔH_nats`.
  have hRingHeat : ∀ i : Fin K_ens, m_hor.bath.kT * ΔH_nats ≤ (runs i).totalHeat := fun i =>
    (kac_perTick_heat_floor (Src := Unit) (bath := m_hor.bath) S Δ₀ hΔ₀ t).2.2 (runs i) (hErase i)
  have hSumHeat : (K_ens : ℝ) * (m_hor.bath.kT * ΔH_nats) ≤ ∑ i : Fin K_ens, (runs i).totalHeat := by
    calc
      (K_ens : ℝ) * (m_hor.bath.kT * ΔH_nats)
          = ∑ _i : Fin K_ens, (m_hor.bath.kT * ΔH_nats) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ i : Fin K_ens, (runs i).totalHeat := Finset.sum_le_sum fun i _ => hRingHeat i
  have hSumBitForm :
      m_hor.bath.kT * Real.log 2 * ((K_ens : ℝ) * (ΔH_nats / Real.log 2)) =
        (K_ens : ℝ) * (m_hor.bath.kT * ΔH_nats) := by
    field_simp [hlogPos.ne']
  have hLandPos : 0 ≤ m_hor.bath.kT * Real.log 2 := (mul_pos m_hor.bath.kT_pos hlogPos).le
  have hHeatRe :
      m_hor.bath.kT * Real.log 2 * ((1 / 128 : ℝ) * CL.reynolds ^ ((9 : ℝ) / 4)) ≤
        m_hor.deltaQ k_hor := by
    calc
      m_hor.bath.kT * Real.log 2 * ((1 / 128 : ℝ) * CL.reynolds ^ ((9 : ℝ) / 4))
          ≤ m_hor.bath.kT * Real.log 2 * (m : ℝ) :=
            mul_le_mul_of_nonneg_left hm hLandPos
      _ ≤ m_hor.bath.kT * Real.log 2 * ((K_ens : ℝ) * (ΔH_nats / Real.log 2)) :=
            mul_le_mul_of_nonneg_left hDiscard hLandPos
      _ = (K_ens : ℝ) * (m_hor.bath.kT * ΔH_nats) := hSumBitForm
      _ ≤ ∑ i : Fin K_ens, (runs i).totalHeat := hSumHeat
      _ ≤ m_hor.deltaQ k_hor := hExport
  -- Step 3 (`ErasureIntoGeometry`): balanced Jacobson horizon yields `≥ (ln 2 / 32) Re^(9/4) l_P²`.
  have hArea := area_ge_of_balanced_ledger_heat m_hor hBal hk_hor hHeatRe
  have hlhs :
      (Real.log 2 / 32) * CL.reynolds ^ ((9 : ℝ) / 4) * measurerPlanckArea m_hor =
        4 * Real.log 2 * measurerPlanckArea m_hor *
          ((1 / 128 : ℝ) * CL.reynolds ^ ((9 : ℝ) / 4)) := by
    ring
  rwa [hlhs]

/-- **Target Chain 1b' (`kac_cleanOverwrite_viscous_arrow_to_geometry`):**
Companion to `kac_viscous_arrow_to_geometry` replacing `FiniteRegistrarRun` + `hErase` with
`RecordRequiresErasure.CleanRecordRun` on each Kac spin register (zero `erasedBits` hypothesis:
clean marginal overwrite automatically pays `≥ k_B T · ΔH_nats` by
`StosszahlFromErasure.kac_perTick_heat_floor`). -/
theorem kac_cleanOverwrite_viscous_arrow_to_geometry
    {N K_ens d_hor m : ℕ} [NeZero N] {Src : Type*} [Fintype Src]
    (CL : CascadeCutoffLedger)
    (hK2 : 2 ≤ CL.reynolds ^ ((3 : ℝ) / 4))
    (R_rec : Whole.SelfUpdateRecorder ⌊CL.cutoffRatio⌋₊ m)
    {U : Set (Whole.resolvedVelocities ⌊CL.cutoffRatio⌋₊)}
    (hUopen : IsOpen U) (hUne : U.Nonempty)
    (hagree : ∀ v ∈ U, R_rec.eval v = Whole.resolvedVertex ⌊CL.cutoffRatio⌋₊ v v)
    (S : Finset (ZMod N)) (Δ₀ : ℝ) (hΔ₀ : |Δ₀| ≤ 1) (t : ℕ)
    (hDiscard :
      let μ := kacMarkerFraction S
      let Δ_t := MovingSurfaceArrow.kacCoarseDelta μ Δ₀ t
      (m : ℝ) ≤ (K_ens : ℝ) *
        ((MovingSurfaceArrow.binEntropy ((1 + MovingSurfaceArrow.kacCoarseDelta μ Δ₀ (t + 1)) / 2) -
          MovingSurfaceArrow.binEntropy ((1 + Δ_t) / 2)) / Real.log 2))
    (m_hor : Measurer d_hor) (hBal : LedgerBalances m_hor)
    {k_hor : Fin d_hor → ℝ} (hk_hor : IsNull k_hor)
    (runs : Fin K_ens →
      RecordRequiresErasure.CleanRecordRun Src Bool m_hor.bath 1
        (mutualInfoBits
          ((Landauer.ProbDist.uniform.prod
            (spinDist (MovingSurfaceArrow.kacCoarseDelta (kacMarkerFraction S) Δ₀ t)
              (abs_kacCoarseDelta_le_one (kacMarkerFraction_nonneg S)
                (kacMarkerFraction_le_one S) hΔ₀ t))).mapEquiv
            (MovingSurfaceArrow.kacStep S))))
    (hExport : (∑ i : Fin K_ens, (runs i).totalHeat) ≤ m_hor.deltaQ k_hor) :
    (Real.log 2 / 32) * CL.reynolds ^ ((9 : ℝ) / 4) * measurerPlanckArea m_hor ≤
      m_hor.deltaA k_hor := by
  set μ := kacMarkerFraction S
  set Δ_t := MovingSurfaceArrow.kacCoarseDelta μ Δ₀ t
  set ΔH_nats :=
    MovingSurfaceArrow.binEntropy ((1 + MovingSurfaceArrow.kacCoarseDelta μ Δ₀ (t + 1)) / 2) -
      MovingSurfaceArrow.binEntropy ((1 + Δ_t) / 2)
  have hlogPos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hm : (1 / 128 : ℝ) * CL.reynolds ^ ((9 : ℝ) / 4) ≤ (m : ℝ) :=
    self_update_recorder_lower_of_cascadeLedger CL hK2 R_rec hUopen hUne hagree
  have hRingHeat : ∀ i : Fin K_ens, m_hor.bath.kT * ΔH_nats ≤ (runs i).totalHeat := fun i =>
    (kac_perTick_heat_floor (Cell := Unit) (Src := Src) (bath := m_hor.bath) S Δ₀ hΔ₀ t).2.1 (runs i)
  have hSumHeat : (K_ens : ℝ) * (m_hor.bath.kT * ΔH_nats) ≤ ∑ i : Fin K_ens, (runs i).totalHeat := by
    calc
      (K_ens : ℝ) * (m_hor.bath.kT * ΔH_nats)
          = ∑ _i : Fin K_ens, (m_hor.bath.kT * ΔH_nats) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ i : Fin K_ens, (runs i).totalHeat := Finset.sum_le_sum fun i _ => hRingHeat i
  have hSumBitForm :
      m_hor.bath.kT * Real.log 2 * ((K_ens : ℝ) * (ΔH_nats / Real.log 2)) =
        (K_ens : ℝ) * (m_hor.bath.kT * ΔH_nats) := by
    field_simp [hlogPos.ne']
  have hLandPos : 0 ≤ m_hor.bath.kT * Real.log 2 := (mul_pos m_hor.bath.kT_pos hlogPos).le
  have hHeatRe :
      m_hor.bath.kT * Real.log 2 * ((1 / 128 : ℝ) * CL.reynolds ^ ((9 : ℝ) / 4)) ≤
        m_hor.deltaQ k_hor := by
    calc
      m_hor.bath.kT * Real.log 2 * ((1 / 128 : ℝ) * CL.reynolds ^ ((9 : ℝ) / 4))
          ≤ m_hor.bath.kT * Real.log 2 * (m : ℝ) :=
            mul_le_mul_of_nonneg_left hm hLandPos
      _ ≤ m_hor.bath.kT * Real.log 2 * ((K_ens : ℝ) * (ΔH_nats / Real.log 2)) :=
            mul_le_mul_of_nonneg_left hDiscard hLandPos
      _ = (K_ens : ℝ) * (m_hor.bath.kT * ΔH_nats) := hSumBitForm
      _ ≤ ∑ i : Fin K_ens, (runs i).totalHeat := hSumHeat
      _ ≤ m_hor.deltaQ k_hor := hExport
  have hArea := area_ge_of_balanced_ledger_heat m_hor hBal hk_hor hHeatRe
  have hlhs :
      (Real.log 2 / 32) * CL.reynolds ^ ((9 : ℝ) / 4) * measurerPlanckArea m_hor =
        4 * Real.log 2 * measurerPlanckArea m_hor *
          ((1 / 128 : ℝ) * CL.reynolds ^ ((9 : ℝ) / 4)) := by
    ring
  rwa [hlhs]

/-- **Target Chain 1c (`viscous_arrow_d3_ordered_area_chain`):**
Full `d = 3` + Ledger-K41 + Marginal-Cut + Balanced-Horizon + Black-Hole Area Overflow chain,
replacing the fluid/horizon/viscosity core of `CrossDomainInterlock.k41_root_fluid_horizon_interlock_bundle`:
1. `Interlock.ledger_maintenance_bounded_iff_d3` (`RecordMaintenanceCost` + `LedgerOrbit` +
   `MeasuredSpacetime.einstein_iff_all_ledgers_balance`) selects `d = 3`.
2. `K41FromLedger.CascadeCutoffLedger` derives `K = Re^(3/4)` from shell ledger balance.
3. `Interlock.DimFlowRecorder.k41_channel_lower` (via `Whole.self_update_recorder_k41_lower` in
   `d = 3`) **obtains** the exponent `9/4 = d * (3/4)` and `(1 / 128) Re^(9/4) ≤ m`.
4. `StosszahlFromErasure.registrar_discarded_correlation_heat_ge` derives the per-tick Landauer
   heat floor from marginal-cut correlation discard (`m ≤ coarseEntropyIncreaseBits T pA pB`).
5. `ErasureIntoGeometry.area_ge_of_balanced_ledger_heat` + `BlackHole.horizon_capacity_cap`
   deliver one ordered four-term geometric area chain:
   ```
   horizonArea pc M_bh
     < (Real.log 2 / 32) · CL.reynolds^(9/4) · planckArea pc
     ≤ 4 · Real.log 2 · planckArea pc · coarseEntropyIncreaseBits T pA pB
     ≤ m_hor.deltaA k_hor
   ```
-/
theorem viscous_arrow_d3_ordered_area_chain
    {A B Cell X CellG : Type*} [Fintype A] [Fintype B] [DecidableEq Cell] [Fintype Cell]
    {d d_hor m : ℕ} (hd : 1 ≤ d)
    -- Region constants and Hawking thermal bath (`BlackHole`)
    (pc : PhysicalConstants) {M_bh : ℝ} (hM_bh : 0 < M_bh)
    -- Record maintenance + balanced weak-field ledger selecting `d = 3`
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
    (hbal_g : ∀ x, registrationLedger (ms.measurer x) (regG x))
    (wf : WeakFieldLimit d s ms)
    (hMaint : ∃ r₀ : ℝ, 0 < r₀ ∧ deriv (effectivePotential L wf.potential) r₀ = 0 ∧
      BddAbove (Set.range (maintenanceHeat (hawkingBath pc M_bh hM_bh) p hOv.bitsPerRewrite r₀
        (deriv (deriv (effectivePotential L wf.potential)) r₀) mass δ₀ Δv ε dt)))
    -- Root-level shell cascade ledger & `d`-dimensional flow recorder
    (CL : CascadeCutoffLedger)
    (hRe_gt : horizonInterlockThreshold pc M_bh < CL.reynolds)
    (flowRec : DimFlowRecorder d ⌊CL.cutoffRatio⌋₊ m)
    -- Marginal-cut correlation discard (`StosszahlFromErasure`)
    (T : (A × B) ≃ (A × B))
    (pA : Landauer.ProbDist A) (pB : Landauer.ProbDist B)
    (hDiscard : (m : ℝ) ≤ coarseEntropyIncreaseBits T pA pB)
    -- Bounding balanced local Rindler horizon (`ErasureIntoGeometry`)
    (m_hor : Measurer d_hor) (hBal_hor : LedgerBalances m_hor)
    {k_hor : Fin d_hor → ℝ} (hk_hor : IsNull k_hor)
    (hEta_hor : m_hor.η = jacobsonEta pc)
    (stepRun : RecordPrice.FiniteRegistrarRun Cell m_hor.bath)
    (hErase : mutualInfoBits ((pA.prod pB).mapEquiv T) ≤ stepRun.erasedBits)
    (hExport : stepRun.totalHeat ≤ m_hor.deltaQ k_hor) :
    OrderedAreaChain
      (horizonArea pc M_bh)
      ((Real.log 2 / 32) * CL.reynolds ^ ((9 : ℝ) / 4) * planckArea pc)
      (4 * Real.log 2 * planckArea pc * coarseEntropyIncreaseBits T pA pB)
      (m_hor.deltaA k_hor) := by
  dsimp only [OrderedAreaChain]
  -- Step 1: Extract `Re > 0`, `2 ≤ Re^(3/4)`, and `bhBits + 1 < (1/128) Re^(9/4)`.
  obtain ⟨hRe_pos, hK2, hCapFloor⟩ := gt_horizonInterlockThreshold_implies pc hM_bh hRe_gt
  -- Step 2: Obtain `d = 3` from bounded maintenance heat + balanced weak-field ledger.
  have hd3 : d = 3 :=
    (ledger_maintenance_bounded_iff_d3 hd (hawkingBath pc M_bh hM_bh) hOv hL hmass hc₁ hc₂
      hδ₀ hΔv hε hdt hp_nonneg hp s ms regG hkT hbal_g wf).mp hMaint
  -- Step 3: Obtain `(1 / (16 * 2^d)) * Re^(d * (3/4)) ≤ m` from `CascadeCutoffLedger` + `DimFlowRecorder`.
  have hm_d :
      (1 / (16 * (2 : ℝ) ^ d)) * CL.reynolds ^ ((d : ℝ) * ((3 : ℝ) / 4)) ≤ (m : ℝ) :=
    flowRec.k41_channel_lower hRe_pos CL.cutoffRatio_pos hK2 CL.hK41_rate_derived CL.hK41_visc_derived
  have hm_94 : (1 / 128 : ℝ) * CL.reynolds ^ ((9 : ℝ) / 4) ≤ (m : ℝ) := by
    rw [hd3] at hm_d
    norm_num at hm_d
    exact hm_d
  -- Step 4: Left strict inequality `horizonArea pc M_bh < (ln 2 / 32) Re^(9/4) l_P²` via `BlackHole`.
  have hlogPos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlpPos : 0 < planckArea pc := planckArea_pos pc
  have hAreaUnitPos : 0 < 4 * Real.log 2 * planckArea pc := by positivity
  have hAreaEq : horizonArea pc M_bh = 4 * Real.log 2 * planckArea pc * bhBits pc M_bh := by
    unfold bhBits
    have hη_planck : 4 * planckArea pc * jacobsonEta pc = 1 := by
      unfold planckArea jacobsonEta
      field_simp [pc.hG.ne', pc.hc.ne', pc.hħ.ne']
    have hent := (bhEntropy_eq_jacobsonEta_mul_area pc M_bh).1
    rw [hent]
    calc
      horizonArea pc M_bh = horizonArea pc M_bh * 1 := by ring
      _ = horizonArea pc M_bh * (4 * planckArea pc * jacobsonEta pc) := by rw [hη_planck]
      _ = 4 * Real.log 2 * planckArea pc *
            (jacobsonEta pc * horizonArea pc M_bh * pc.kB / (pc.kB * Real.log 2)) := by
          field_simp [pc.hkB.ne', hlogPos.ne']
  have hLink1 :
      horizonArea pc M_bh <
        (Real.log 2 / 32) * CL.reynolds ^ ((9 : ℝ) / 4) * planckArea pc := by
    rw [hAreaEq,
      show (Real.log 2 / 32) * CL.reynolds ^ ((9 : ℝ) / 4) * planckArea pc =
        4 * Real.log 2 * planckArea pc * ((1 / 128 : ℝ) * CL.reynolds ^ ((9 : ℝ) / 4)) by ring]
    exact mul_lt_mul_of_pos_left (by linarith) hAreaUnitPos
  -- Step 5: Middle link `(ln 2 / 32) Re^(9/4) l_P² ≤ 4 ln 2 l_P² * coarseEntropyIncreaseBits`.
  have hLink2 :
      (Real.log 2 / 32) * CL.reynolds ^ ((9 : ℝ) / 4) * planckArea pc ≤
        4 * Real.log 2 * planckArea pc * coarseEntropyIncreaseBits T pA pB := by
    rw [show (Real.log 2 / 32) * CL.reynolds ^ ((9 : ℝ) / 4) * planckArea pc =
      4 * Real.log 2 * planckArea pc * ((1 / 128 : ℝ) * CL.reynolds ^ ((9 : ℝ) / 4)) by ring]
    exact mul_le_mul_of_nonneg_left (hm_94.trans hDiscard) hAreaUnitPos.le
  -- Step 6: Right link via `StosszahlFromErasure` + `ErasureIntoGeometry`.
  have hHeatTick :
      m_hor.bath.kT * Real.log 2 * coarseEntropyIncreaseBits T pA pB ≤ m_hor.deltaQ k_hor :=
    (registrar_discarded_correlation_heat_ge T pA pB stepRun hErase).2.trans hExport
  have hLink3 :
      4 * Real.log 2 * planckArea pc * coarseEntropyIncreaseBits T pA pB ≤ m_hor.deltaA k_hor := by
    have h := area_ge_of_balanced_ledger_heat m_hor hBal_hor hk_hor hHeatTick
    rwa [measurerPlanckArea_eq_blackHole_planckArea m_hor pc hEta_hor] at h
  exact ⟨hLink1, hLink2, hLink3⟩

/-- Single strict-inequality extraction from `viscous_arrow_d3_ordered_area_chain`:
above `horizonInterlockThreshold pc M_bh`, the turbulent viscous-arrow horizon area growth per tick
strictly exceeds the Schwarzschild horizon area `BlackHole.horizonArea pc M_bh`. -/
theorem viscous_arrow_d3_exceeds_horizon_area
    {A B Cell X CellG : Type*} [Fintype A] [Fintype B] [DecidableEq Cell] [Fintype Cell]
    {d d_hor m : ℕ} (hd : 1 ≤ d)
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
    (hbal_g : ∀ x, registrationLedger (ms.measurer x) (regG x))
    (wf : WeakFieldLimit d s ms)
    (hMaint : ∃ r₀ : ℝ, 0 < r₀ ∧ deriv (effectivePotential L wf.potential) r₀ = 0 ∧
      BddAbove (Set.range (maintenanceHeat (hawkingBath pc M_bh hM_bh) p hOv.bitsPerRewrite r₀
        (deriv (deriv (effectivePotential L wf.potential)) r₀) mass δ₀ Δv ε dt)))
    (CL : CascadeCutoffLedger)
    (hRe_gt : horizonInterlockThreshold pc M_bh < CL.reynolds)
    (flowRec : DimFlowRecorder d ⌊CL.cutoffRatio⌋₊ m)
    (T : (A × B) ≃ (A × B))
    (pA : Landauer.ProbDist A) (pB : Landauer.ProbDist B)
    (hDiscard : (m : ℝ) ≤ coarseEntropyIncreaseBits T pA pB)
    (m_hor : Measurer d_hor) (hBal_hor : LedgerBalances m_hor)
    {k_hor : Fin d_hor → ℝ} (hk_hor : IsNull k_hor)
    (hEta_hor : m_hor.η = jacobsonEta pc)
    (stepRun : RecordPrice.FiniteRegistrarRun Cell m_hor.bath)
    (hErase : mutualInfoBits ((pA.prod pB).mapEquiv T) ≤ stepRun.erasedBits)
    (hExport : stepRun.totalHeat ≤ m_hor.deltaQ k_hor) :
    horizonArea pc M_bh < m_hor.deltaA k_hor := by
  have h := viscous_arrow_d3_ordered_area_chain hd pc hM_bh hOv hL hmass hc₁ hc₂ hδ₀ hΔv hε hdt
    hp_nonneg hp s ms regG hkT hbal_g wf hMaint CL hRe_gt flowRec T pA pB hDiscard
    m_hor hBal_hor hk_hor hEta_hor stepRun hErase hExport
  exact h.1.trans_le (h.2.1.trans h.2.2)

/-! ## Section 2: Ledger-Derived CKN Container vs. Horizon Reynolds Cap
    (Replaces the genuine core of `CrossDomainInterlock.horizon_vs_container_reynolds_one_ninth_gap_bundle`) -/

/-- **Chain 2a (`ledger_flow_ckn_container_reynolds_cap`):**
Replaces the algebraic `N^(4/9)/N^(1/3) = N^(1/9)` bundle with a genuine single-conclusion theorem
requiring `K41FromLedger` + `Whole.SelfUpdateRecorder` (zero `H1`, zero K41 dimensional analysis) +
`SliceVsContainerDelta.cknBulkEntropy` + `Foundations.horizonBitsAtRadius`:
any `CascadeCutoffLedger` flow whose open-set 3D self-update recorder (`m` channels) fits inside
the 4D CKN bulk entropy ceiling `C · (L / ℓ_P)^(3/2)` obeys **one inequality** with exponent `1/3`
in the horizon bit capacity `N_H(L)`:
```
  CL.reynolds ≤ (128 * C * (ln 2 / π)^(3/4))^(4/9) * (horizonBitsAtRadius pc L)^(1/3)
```
-/
theorem ledger_flow_ckn_container_reynolds_cap
    (pc : PhysicalConstants) {C L : ℝ} (hC : 0 < C) (hL : 0 < L)
    (CL : CascadeCutoffLedger)
    (hK2 : 2 ≤ CL.reynolds ^ ((3 : ℝ) / 4))
    {m : ℕ}
    (R_rec : Whole.SelfUpdateRecorder ⌊CL.cutoffRatio⌋₊ m)
    {U : Set (Whole.resolvedVelocities ⌊CL.cutoffRatio⌋₊)}
    (hUopen : IsOpen U) (hUne : U.Nonempty)
    (hagree : ∀ v ∈ U, R_rec.eval v = Whole.resolvedVertex ⌊CL.cutoffRatio⌋₊ v v)
    (hCKN : (m : ℝ) ≤ SliceVsContainerDelta.cknBulkEntropy C (Foundations.planckLength pc) L) :
    CL.reynolds ≤
      (128 * C * (Real.log 2 / Real.pi) ^ ((3 : ℝ) / 4)) ^ ((4 : ℝ) / 9) *
        (Foundations.horizonBitsAtRadius pc L) ^ ((1 : ℝ) / 3) := by
  have hRe_pos : 0 < CL.reynolds := CL.reynolds_pos
  have hℓP : 0 < Foundations.planckLength pc := Foundations.planckLength_pos pc
  have hℓP_sq : (Foundations.planckLength pc) ^ 2 = planckArea pc := Foundations.planckLength_sq pc
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hpi : 0 < Real.pi := Real.pi_pos
  have hm : (1 / 128 : ℝ) * CL.reynolds ^ ((9 : ℝ) / 4) ≤ (m : ℝ) :=
    self_update_recorder_lower_of_cascadeLedger CL hK2 R_rec hUopen hUne hagree
  have h94 :
      CL.reynolds ^ ((9 : ℝ) / 4) ≤
        SliceVsContainerDelta.cknBulkEntropy (128 * C) (Foundations.planckLength pc) L := by
    have hle := hm.trans hCKN
    unfold SliceVsContainerDelta.cknBulkEntropy at hle ⊢
    linarith
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hRe_pos.le _) h94 (by norm_num : (0 : ℝ) ≤ 4 / 9)
  have hRe_le :
      CL.reynolds ≤
        (SliceVsContainerDelta.cknBulkEntropy (128 * C) (Foundations.planckLength pc) L) ^
          ((4 : ℝ) / 9) := by
    have hlhs : (CL.reynolds ^ ((9 : ℝ) / 4)) ^ ((4 : ℝ) / 9) = CL.reynolds := by
      rw [← Real.rpow_mul hRe_pos.le]
      norm_num
    rwa [hlhs] at hpow
  have hx_pos : 0 < L / Foundations.planckLength pc := div_pos hL hℓP
  have h128C : 0 < 128 * C := by positivity
  have hsplit :
      (SliceVsContainerDelta.cknBulkEntropy (128 * C) (Foundations.planckLength pc) L) ^
          ((4 : ℝ) / 9) =
        (128 * C) ^ ((4 : ℝ) / 9) * (L / Foundations.planckLength pc) ^ ((2 : ℝ) / 3) := by
    unfold SliceVsContainerDelta.cknBulkEntropy
    rw [Real.mul_rpow h128C.le (Real.rpow_nonneg hx_pos.le _), ← Real.rpow_mul hx_pos.le]
    congr 2
    norm_num
  have hbits_pos : 0 < Foundations.horizonBitsAtRadius pc L := by
    unfold Foundations.horizonBitsAtRadius
    have hpa := planckArea_pos pc
    positivity
  have hbits_id :
      (Real.log 2 / Real.pi) ^ ((1 : ℝ) / 3) * (Foundations.horizonBitsAtRadius pc L) ^ ((1 : ℝ) / 3) =
        (L / Foundations.planckLength pc) ^ ((2 : ℝ) / 3) := by
    rw [← Real.mul_rpow (by positivity) hbits_pos.le]
    have harg :
        (Real.log 2 / Real.pi) * Foundations.horizonBitsAtRadius pc L =
          (L / Foundations.planckLength pc) ^ (2 : ℝ) := by
      unfold Foundations.horizonBitsAtRadius
      rw [← hℓP_sq]
      have h1 : (L / Foundations.planckLength pc) ^ (2 : ℝ) =
          (L / Foundations.planckLength pc) ^ (2 : ℕ) := by norm_cast
      rw [h1]
      field_simp [hpi.ne', hlog.ne', hℓP.ne']
    rw [harg, ← Real.rpow_mul hx_pos.le]
    congr 1
    norm_num
  have hexp_c :
      (128 * C * (Real.log 2 / Real.pi) ^ ((3 : ℝ) / 4)) ^ ((4 : ℝ) / 9) =
        (128 * C) ^ ((4 : ℝ) / 9) * (Real.log 2 / Real.pi) ^ ((1 : ℝ) / 3) := by
    rw [Real.mul_rpow h128C.le (Real.rpow_nonneg (by positivity) _), ← Real.rpow_mul (by positivity)]
    congr 2
    norm_num
  calc
    CL.reynolds
        ≤ (128 * C) ^ ((4 : ℝ) / 9) * (L / Foundations.planckLength pc) ^ ((2 : ℝ) / 3) :=
          hRe_le.trans_eq hsplit
    _ = (128 * C * (Real.log 2 / Real.pi) ^ ((3 : ℝ) / 4)) ^ ((4 : ℝ) / 9) *
          (Foundations.horizonBitsAtRadius pc L) ^ ((1 : ℝ) / 3) := by
          rw [hexp_c, mul_assoc, hbits_id]

/-- **Chain 2b (`ledger_flow_ckn_container_reynolds_ratio_le`):**
Ratio form of `ledger_flow_ckn_container_reynolds_cap`: dividing by `Foundations.maxHorizonRe pc L`
gives **one single inequality** showing the `(L / ℓ_P)^(-2/9)` suppression of any ledger-derived
3D turbulent flow confined to a 4D CKN container relative to the horizon budget. -/
theorem ledger_flow_ckn_container_reynolds_ratio_le
    (pc : PhysicalConstants) {C L : ℝ} (hC : 0 < C) (hL : 0 < L)
    (CL : CascadeCutoffLedger)
    (hK2 : 2 ≤ CL.reynolds ^ ((3 : ℝ) / 4))
    {m : ℕ}
    (R_rec : Whole.SelfUpdateRecorder ⌊CL.cutoffRatio⌋₊ m)
    {U : Set (Whole.resolvedVelocities ⌊CL.cutoffRatio⌋₊)}
    (hUopen : IsOpen U) (hUne : U.Nonempty)
    (hagree : ∀ v ∈ U, R_rec.eval v = Whole.resolvedVertex ⌊CL.cutoffRatio⌋₊ v v)
    (hCKN : (m : ℝ) ≤ SliceVsContainerDelta.cknBulkEntropy C (Foundations.planckLength pc) L) :
    CL.reynolds / Foundations.maxHorizonRe pc L ≤
      (128 * C * Real.log 2 / Real.pi) ^ ((4 : ℝ) / 9) *
        (L / Foundations.planckLength pc) ^ (-(2 : ℝ) / 9) := by
  have hRe_pos : 0 < CL.reynolds := CL.reynolds_pos
  have h128C : 0 < 128 * C := by positivity
  have hm : (1 / 128 : ℝ) * CL.reynolds ^ ((9 : ℝ) / 4) ≤ (m : ℝ) :=
    self_update_recorder_lower_of_cascadeLedger CL hK2 R_rec hUopen hUne hagree
  have h94 :
      CL.reynolds ^ ((9 : ℝ) / 4) ≤
        SliceVsContainerDelta.cknBulkEntropy (128 * C) (Foundations.planckLength pc) L := by
    have hle := hm.trans hCKN
    unfold SliceVsContainerDelta.cknBulkEntropy at hle ⊢
    linarith
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hRe_pos.le _) h94 (by norm_num : (0 : ℝ) ≤ 4 / 9)
  have hRe_le :
      CL.reynolds ≤ Foundations.maxContainerRe (128 * C) (Foundations.planckLength pc) L := by
    have hlhs : (CL.reynolds ^ ((9 : ℝ) / 4)) ^ ((4 : ℝ) / 9) = CL.reynolds := by
      rw [← Real.rpow_mul hRe_pos.le]
      norm_num
    unfold Foundations.maxContainerRe
    rwa [hlhs] at hpow
  have hH_pos : 0 < Foundations.maxHorizonRe pc L := by
    unfold Foundations.maxHorizonRe Foundations.horizonBitsAtRadius
    have hpa := planckArea_pos pc
    have hpi := Real.pi_pos
    have hlog := Real.log_pos one_lt_two
    positivity
  have hgap := (Foundations.ckn_container_vs_horizon_reynolds_gap.{0} pc).2.1 (128 * C) L h128C hL
  calc
    CL.reynolds / Foundations.maxHorizonRe pc L
        ≤ Foundations.maxContainerRe (128 * C) (Foundations.planckLength pc) L /
            Foundations.maxHorizonRe pc L := div_le_div_of_nonneg_right hRe_le hH_pos.le
    _ = (128 * C * Real.log 2 / Real.pi) ^ ((4 : ℝ) / 9) *
          (L / Foundations.planckLength pc) ^ (-(2 : ℝ) / 9) := hgap

/-! ## Section 3: Oscillator Alignment Arrow to Horizon Geometry & Cosmic Deceleration
    (`AlignmentArrow` + `RecordPrice` + `ErasureIntoGeometry` + `Cosmology`) -/

/-- **Chain 3a (`alignment_arrow_raises_horizon_area`):**
Composes `AlignmentArrow` (attractive Kuramoto phase coupling `K`, order parameter `r²`,
`LiouvilleKuramotoSystem`, `KuramotoRegistrarExport`) with `ErasureIntoGeometry` (balanced local
Rindler horizon `LedgerBalances m_hor`):
1. `AlignmentArrow.liouville_export` proves phase-space contraction `-div F = K (N r² - 1)` nats
   per unit time and bath heat `≥ k_B T · K (N r² - 1) · dt` over window `dt > 0`.
2. Exporting that heat across a balanced local Rindler horizon (`reg.run.totalHeat ≤ m_hor.deltaQ k_hor`)
   cancels `m_hor.temperature` identically via `LedgerBalances m_hor` and yields **one inequality**:
   `4 * measurerPlanckArea m_hor * (K * (N * orderParamSq θ - 1) * reg.dt) ≤ m_hor.deltaA k_hor`. -/
theorem alignment_arrow_raises_horizon_area
    {N d_hor : ℕ} (hN : 1 ≤ N)
    {K : ℝ} {ω : Fin N → ℝ} {θ : Fin N → ℝ}
    (sys : LiouvilleKuramotoSystem K ω θ)
    {Cell : Type*} [DecidableEq Cell] [Fintype Cell]
    (m_hor : Measurer d_hor) (hBal : LedgerBalances m_hor)
    {k_hor : Fin d_hor → ℝ} (hk_hor : IsNull k_hor)
    (reg : KuramotoRegistrarExport sys Cell m_hor.bath)
    (hExport : reg.run.totalHeat ≤ m_hor.deltaQ k_hor) :
    4 * measurerPlanckArea m_hor * (K * ((N : ℝ) * orderParamSq θ - 1) * reg.dt) ≤
      m_hor.deltaA k_hor := by
  have hrate := (liouville_export hN sys reg).2.2.2.2
  have hQ_win :
      m_hor.bath.kT * (K * ((N : ℝ) * orderParamSq θ - 1) * reg.dt) ≤ m_hor.deltaQ k_hor := by
    have hmul := (le_div_iff₀ reg.hdt).mp hrate
    linarith [hExport]
  have hlogPos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hQ_bits :
      m_hor.bath.kT * Real.log 2 *
          (K * ((N : ℝ) * orderParamSq θ - 1) * reg.dt / Real.log 2) ≤ m_hor.deltaQ k_hor := by
    have heq :
        m_hor.bath.kT * Real.log 2 *
            (K * ((N : ℝ) * orderParamSq θ - 1) * reg.dt / Real.log 2) =
          m_hor.bath.kT * (K * ((N : ℝ) * orderParamSq θ - 1) * reg.dt) := by
      field_simp [hlogPos.ne']
    rwa [heq]
  have hArea := area_ge_of_balanced_ledger_heat m_hor hBal hk_hor hQ_bits
  have hsimp :
      4 * Real.log 2 * measurerPlanckArea m_hor *
          (K * ((N : ℝ) * orderParamSq θ - 1) * reg.dt / Real.log 2) =
        4 * measurerPlanckArea m_hor * (K * ((N : ℝ) * orderParamSq θ - 1) * reg.dt) := by
    field_simp [hlogPos.ne']
  rwa [hsimp] at hArea

/-- **Chain 3b (`alignment_cutTime_raises_horizon_area`):**
`cutTime`-mediated companion to `alignment_arrow_raises_horizon_area`: routes through
`AlignmentArrow.cutTime_alignment_heat_rate` and `TimeFromReversibleWhole.landauer_per_merge`
before applying `ErasureIntoGeometry.area_ge_of_balanced_ledger_heat`, yielding **one inequality**
linking Kuramoto coherence directly to local horizon area growth. -/
theorem alignment_cutTime_raises_horizon_area
    {N d_hor : ℕ} (hN : 1 ≤ N)
    {Omega O M Cell : Type*} [Fintype M] [DecidableEq Cell] [Fintype Cell]
    (m_hor : Measurer d_hor) (hBal : LedgerBalances m_hor)
    {k_hor : Fin d_hor → ℝ} (hk_hor : IsNull k_hor)
    (W : ReversibleWhole Omega) (C : FiniteCut Omega O M)
    (bridge : CutThermodynamicBridge W C Cell m_hor.bath)
    (K : ℝ) (ω : Fin N → ℝ) (θ : Fin N → ℝ)
    {t : ℕ} {dt : ℝ} (hdt : 0 < dt)
    (hCut : (-vecDiv (kuramotoField K ω) θ) * dt / Real.log 2 ≤ cutTime W C t)
    (hExport : (bridge.run t).totalHeat ≤ m_hor.deltaQ k_hor) :
    4 * measurerPlanckArea m_hor * (K * ((N : ℝ) * orderParamSq θ - 1) * dt) ≤
      m_hor.deltaA k_hor := by
  have hrate := (cutTime_alignment_heat_rate hN W C bridge K ω θ hdt hCut).2
  have hQ_win :
      m_hor.bath.kT * (K * ((N : ℝ) * orderParamSq θ - 1) * dt) ≤ m_hor.deltaQ k_hor := by
    have hmul := (le_div_iff₀ hdt).mp hrate
    linarith [hExport]
  have hlogPos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hQ_bits :
      m_hor.bath.kT * Real.log 2 *
          (K * ((N : ℝ) * orderParamSq θ - 1) * dt / Real.log 2) ≤ m_hor.deltaQ k_hor := by
    have heq :
        m_hor.bath.kT * Real.log 2 *
            (K * ((N : ℝ) * orderParamSq θ - 1) * dt / Real.log 2) =
          m_hor.bath.kT * (K * ((N : ℝ) * orderParamSq θ - 1) * dt) := by
      field_simp [hlogPos.ne']
    rwa [heq]
  have hArea := area_ge_of_balanced_ledger_heat m_hor hBal hk_hor hQ_bits
  have hsimp :
      4 * Real.log 2 * measurerPlanckArea m_hor *
          (K * ((N : ℝ) * orderParamSq θ - 1) * dt / Real.log 2) =
        4 * measurerPlanckArea m_hor * (K * ((N : ℝ) * orderParamSq θ - 1) * dt) := by
    field_simp [hlogPos.ne']
  rwa [hsimp] at hArea

/-- **Chain 3c (`alignment_arrow_forces_hubble_deceleration`):**
Composes `AlignmentArrow` (neural/oscillator phase alignment) + `RecordPrice` (thermodynamics) +
`ErasureIntoGeometry` (gravity/horizon) + `Cosmology` (FLRW apparent horizon):
when a coherent Kuramoto oscillator ensemble exports its Landauer heat rate across a balanced
cosmological apparent horizon (`reg.run.totalHeat / reg.dt ≤ apparentHeatFlux U t`), the
Hubble deceleration `-U.H' t` satisfies **one single inequality** bounded directly by the
oscillator order parameter `r²`:
```
  (pc.G * pc.ħ / (2 * Real.pi * pc.c ^ 5)) * (U.H t) ^ 3 * (K * (N * orderParamSq θ - 1))
    ≤ -U.H' t
```
-/
theorem alignment_arrow_forces_hubble_deceleration
    {N : ℕ} (hN : 1 ≤ N)
    {Cell CellR : Type*} [DecidableEq Cell] [Fintype Cell]
    {pc : PhysicalConstants} (U : FLRWHistory pc) (t : ℝ)
    (regH : Registration.Registrar CellR)
    (hTemp : regH.kT = (apparentBath U t).kT)
    (hBal : apparentHeatFlux U t = regH.minHeat (deriv (apparentBits U) t))
    {K : ℝ} {ω : Fin N → ℝ} {θ : Fin N → ℝ}
    (sys : LiouvilleKuramotoSystem K ω θ)
    (reg : KuramotoRegistrarExport sys Cell (apparentBath U t))
    (hExport : reg.run.totalHeat / reg.dt ≤ apparentHeatFlux U t) :
    (pc.G * pc.ħ / (2 * Real.pi * pc.c ^ 5)) * (U.H t) ^ 3 *
        (K * ((N : ℝ) * orderParamSq θ - 1)) ≤ -U.H' t := by
  have hHeatRate :
      (apparentBath U t).kT * (K * ((N : ℝ) * orderParamSq θ - 1)) ≤ apparentHeatFlux U t :=
    (liouville_export hN sys reg).2.2.2.2.trans hExport
  have hFlux := apparentHeatFlux_eq_kT_div_planckArea_mul_deriv_apparentArea U t regH hTemp hBal
  rw [hFlux] at hHeatRate
  have hkT_pos : 0 < (apparentBath U t).kT := (apparentBath U t).kT_pos
  have hlp_pos : 0 < planckArea pc := planckArea_pos pc
  have hDen_pos : 0 < (apparentBath U t).kT / (4 * planckArea pc) := by positivity
  have hAreaRate :
      4 * planckArea pc * (K * ((N : ℝ) * orderParamSq θ - 1)) ≤ deriv (apparentArea U) t := by
    have hScaled :
        ((apparentBath U t).kT / (4 * planckArea pc)) *
            (4 * planckArea pc * (K * ((N : ℝ) * orderParamSq θ - 1))) ≤
          ((apparentBath U t).kT / (4 * planckArea pc)) * deriv (apparentArea U) t := by
      have hlhs :
          ((apparentBath U t).kT / (4 * planckArea pc)) *
              (4 * planckArea pc * (K * ((N : ℝ) * orderParamSq θ - 1))) =
            (apparentBath U t).kT * (K * ((N : ℝ) * orderParamSq θ - 1)) := by
        field_simp [hlp_pos.ne']
      rw [hlhs]
      exact hHeatRate
    exact le_of_mul_le_mul_left hScaled hDen_pos
  rw [(hasDerivAt_apparentArea U t).deriv] at hAreaRate
  unfold planckArea at hAreaRate
  have hPosFac : 0 < 8 * Real.pi * pc.c ^ 2 / (U.H t) ^ 3 := by
    have hc := pc.hc
    have hH := U.hH_pos t
    have hpi := Real.pi_pos
    positivity
  have hRewrite :
      (8 * Real.pi * pc.c ^ 2 / (U.H t) ^ 3) *
          ((pc.G * pc.ħ / (2 * Real.pi * pc.c ^ 5)) * (U.H t) ^ 3 *
            (K * ((N : ℝ) * orderParamSq θ - 1))) ≤
        (8 * Real.pi * pc.c ^ 2 / (U.H t) ^ 3) * (-U.H' t) := by
    have hlhs :
        (8 * Real.pi * pc.c ^ 2 / (U.H t) ^ 3) *
            ((pc.G * pc.ħ / (2 * Real.pi * pc.c ^ 5)) * (U.H t) ^ 3 *
              (K * ((N : ℝ) * orderParamSq θ - 1))) =
          4 * (pc.ħ * pc.G / pc.c ^ 3) * (K * ((N : ℝ) * orderParamSq θ - 1)) := by
      field_simp [pc.hc.ne', Real.pi_pos.ne', (U.hH_pos t).ne']
      ring
    have hrhs :
        (8 * Real.pi * pc.c ^ 2 / (U.H t) ^ 3) * (-U.H' t) =
          -8 * Real.pi * pc.c ^ 2 * U.H' t / (U.H t) ^ 3 := by
      field_simp [(U.hH_pos t).ne']
    rw [hlhs, hrhs]
    exact hAreaRate
  exact le_of_mul_le_mul_left hRewrite hPosFac

/-! ## Section 4: Viscous Arrow to Cosmological Apparent-Horizon Area & Deceleration
    (`K41FromLedger` + `SelfUpdateRecorder` + `StosszahlFromErasure` + `ErasureIntoGeometry` + `Cosmology`) -/

/-- **Chain 4a (`viscous_arrow_bounds_cosmic_area_per_hubble_time`):**
Composes `K41FromLedger`, `Whole.SelfUpdateRecorder`, `StosszahlFromErasure`, `ErasureIntoGeometry`,
and `Cosmology`: when a marginal-cut viscous tick covering the `K41FromLedger` resolved channels
exports its Landauer heat across a balanced FLRW apparent horizon over one Hubble time
`t_H = 1 / H(t)`, the apparent-horizon area growth per Hubble time obeys **one inequality**:
```
  (Real.log 2 / 32) * CL.reynolds ^ (9 / 4) * planckArea pc
    ≤ hubbleTime U t * deriv (apparentArea U) t
```
-/
theorem viscous_arrow_bounds_cosmic_area_per_hubble_time
    {A B Cell CellR : Type*} [Fintype A] [Fintype B] [DecidableEq Cell] [Fintype Cell]
    {pc : PhysicalConstants} (U : FLRWHistory pc) (t : ℝ)
    (regH : Registration.Registrar CellR)
    (hTemp : regH.kT = (apparentBath U t).kT)
    (hBal : apparentHeatFlux U t = regH.minHeat (deriv (apparentBits U) t))
    (CL : CascadeCutoffLedger)
    (hK2 : 2 ≤ CL.reynolds ^ ((3 : ℝ) / 4))
    {m : ℕ}
    (R_rec : Whole.SelfUpdateRecorder ⌊CL.cutoffRatio⌋₊ m)
    {U_open : Set (Whole.resolvedVelocities ⌊CL.cutoffRatio⌋₊)}
    (hUopen : IsOpen U_open) (hUne : U_open.Nonempty)
    (hagree : ∀ v ∈ U_open, R_rec.eval v = Whole.resolvedVertex ⌊CL.cutoffRatio⌋₊ v v)
    (T : (A × B) ≃ (A × B))
    (pA : Landauer.ProbDist A) (pB : Landauer.ProbDist B)
    (hDiscard : (m : ℝ) ≤ coarseEntropyIncreaseBits T pA pB)
    (stepRun : RecordPrice.FiniteRegistrarRun Cell (apparentBath U t))
    (hErase : mutualInfoBits ((pA.prod pB).mapEquiv T) ≤ stepRun.erasedBits)
    (hExport : stepRun.totalHeat ≤ apparentHeatFlux U t * hubbleTime U t) :
    (Real.log 2 / 32) * CL.reynolds ^ ((9 : ℝ) / 4) * planckArea pc ≤
      hubbleTime U t * deriv (apparentArea U) t := by
  have hm : (1 / 128 : ℝ) * CL.reynolds ^ ((9 : ℝ) / 4) ≤ (m : ℝ) :=
    self_update_recorder_lower_of_cascadeLedger CL hK2 R_rec hUopen hUne hagree
  have hHeatTick :
      (apparentBath U t).kT * Real.log 2 * coarseEntropyIncreaseBits T pA pB ≤ stepRun.totalHeat :=
    (registrar_discarded_correlation_heat_ge T pA pB stepRun hErase).2
  have hLandPos : 0 ≤ (apparentBath U t).kT * Real.log 2 :=
    (mul_pos (apparentBath U t).kT_pos (Real.log_pos one_lt_two)).le
  have hQ :
      (apparentBath U t).kT * Real.log 2 * ((1 / 128 : ℝ) * CL.reynolds ^ ((9 : ℝ) / 4)) ≤
        apparentHeatFlux U t * hubbleTime U t := by
    calc
      (apparentBath U t).kT * Real.log 2 * ((1 / 128 : ℝ) * CL.reynolds ^ ((9 : ℝ) / 4))
          ≤ (apparentBath U t).kT * Real.log 2 * (m : ℝ) :=
            mul_le_mul_of_nonneg_left hm hLandPos
      _ ≤ (apparentBath U t).kT * Real.log 2 * coarseEntropyIncreaseBits T pA pB :=
            mul_le_mul_of_nonneg_left hDiscard hLandPos
      _ ≤ stepRun.totalHeat := hHeatTick
      _ ≤ apparentHeatFlux U t * hubbleTime U t := hExport
  have hFlux := apparentHeatFlux_eq_kT_div_planckArea_mul_deriv_apparentArea U t regH hTemp hBal
  rw [hFlux] at hQ
  have hkT_pos : 0 < (apparentBath U t).kT := (apparentBath U t).kT_pos
  have hlp_pos : 0 < planckArea pc := planckArea_pos pc
  have hDen_pos : 0 < (apparentBath U t).kT / (4 * planckArea pc) := by positivity
  have hScaled :
      ((apparentBath U t).kT / (4 * planckArea pc)) *
          ((Real.log 2 / 32) * CL.reynolds ^ ((9 : ℝ) / 4) * planckArea pc) ≤
        ((apparentBath U t).kT / (4 * planckArea pc)) *
          (hubbleTime U t * deriv (apparentArea U) t) := by
    have hlhs :
        ((apparentBath U t).kT / (4 * planckArea pc)) *
            ((Real.log 2 / 32) * CL.reynolds ^ ((9 : ℝ) / 4) * planckArea pc) =
          (apparentBath U t).kT * Real.log 2 * ((1 / 128 : ℝ) * CL.reynolds ^ ((9 : ℝ) / 4)) := by
      field_simp [hlp_pos.ne']
      ring
    rw [hlhs]
    linarith
  exact le_of_mul_le_mul_left hScaled hDen_pos

/-- **Chain 4b (`viscous_arrow_forces_hubble_deceleration`):**
Direct Hubble-deceleration form of `viscous_arrow_bounds_cosmic_area_per_hubble_time`:
**one inequality** bounding `-U.H' t` below by `(G ħ ln 2 / (256 π c⁵)) · H⁴ · Re^(9/4)`. -/
theorem viscous_arrow_forces_hubble_deceleration
    {A B Cell CellR : Type*} [Fintype A] [Fintype B] [DecidableEq Cell] [Fintype Cell]
    {pc : PhysicalConstants} (U : FLRWHistory pc) (t : ℝ)
    (regH : Registration.Registrar CellR)
    (hTemp : regH.kT = (apparentBath U t).kT)
    (hBal : apparentHeatFlux U t = regH.minHeat (deriv (apparentBits U) t))
    (CL : CascadeCutoffLedger)
    (hK2 : 2 ≤ CL.reynolds ^ ((3 : ℝ) / 4))
    {m : ℕ}
    (R_rec : Whole.SelfUpdateRecorder ⌊CL.cutoffRatio⌋₊ m)
    {U_open : Set (Whole.resolvedVelocities ⌊CL.cutoffRatio⌋₊)}
    (hUopen : IsOpen U_open) (hUne : U_open.Nonempty)
    (hagree : ∀ v ∈ U_open, R_rec.eval v = Whole.resolvedVertex ⌊CL.cutoffRatio⌋₊ v v)
    (T : (A × B) ≃ (A × B))
    (pA : Landauer.ProbDist A) (pB : Landauer.ProbDist B)
    (hDiscard : (m : ℝ) ≤ coarseEntropyIncreaseBits T pA pB)
    (stepRun : RecordPrice.FiniteRegistrarRun Cell (apparentBath U t))
    (hErase : mutualInfoBits ((pA.prod pB).mapEquiv T) ≤ stepRun.erasedBits)
    (hExport : stepRun.totalHeat ≤ apparentHeatFlux U t * hubbleTime U t) :
    (pc.G * pc.ħ * Real.log 2 / (256 * Real.pi * pc.c ^ 5)) * (U.H t) ^ 4 *
        CL.reynolds ^ ((9 : ℝ) / 4) ≤ -U.H' t := by
  have hArea := viscous_arrow_bounds_cosmic_area_per_hubble_time U t regH hTemp hBal
    CL hK2 R_rec hUopen hUne hagree T pA pB hDiscard stepRun hErase hExport
  rw [(hasDerivAt_apparentArea U t).deriv] at hArea
  unfold hubbleTime planckArea at hArea
  have hPosFac : 0 < 8 * Real.pi * pc.c ^ 2 / (U.H t) ^ 4 := by
    have hc := pc.hc
    have hH := U.hH_pos t
    have hpi := Real.pi_pos
    positivity
  have hRewrite :
      (8 * Real.pi * pc.c ^ 2 / (U.H t) ^ 4) *
          ((pc.G * pc.ħ * Real.log 2 / (256 * Real.pi * pc.c ^ 5)) * (U.H t) ^ 4 *
            CL.reynolds ^ ((9 : ℝ) / 4)) ≤
        (8 * Real.pi * pc.c ^ 2 / (U.H t) ^ 4) * (-U.H' t) := by
    have hlhs :
        (8 * Real.pi * pc.c ^ 2 / (U.H t) ^ 4) *
            ((pc.G * pc.ħ * Real.log 2 / (256 * Real.pi * pc.c ^ 5)) * (U.H t) ^ 4 *
              CL.reynolds ^ ((9 : ℝ) / 4)) =
          (Real.log 2 / 32) * CL.reynolds ^ ((9 : ℝ) / 4) * (pc.ħ * pc.G / pc.c ^ 3) := by
      field_simp [pc.hc.ne', Real.pi_pos.ne', (U.hH_pos t).ne']
      ring
    have hrhs :
        (8 * Real.pi * pc.c ^ 2 / (U.H t) ^ 4) * (-U.H' t) =
          1 / U.H t * (-8 * Real.pi * pc.c ^ 2 * U.H' t / (U.H t) ^ 3) := by
      field_simp [(U.hH_pos t).ne']
    rw [hlhs, hrhs]
    exact hArea
  exact le_of_mul_le_mul_left hRewrite hPosFac

/-! ## Section 5: `I2` Necessity Countermodels for the New Chains -/

/-- **I2 Countermodel 1 (Drop Correlation Creation `T = f × g`):**
For any product bijection `T = Equiv.prodCongr f g`, the marginal cut discards `0` bits
(`coarseEntropyIncreaseBits = 0`), admits a zero-heat registrar run erasing `0` bits, and exports
zero heat into `MeasuredSpacetime.vacuumMeasurer` (balanced!), producing `vacuumMeasurer.deltaA nullVec3 = 0`. -/
theorem countermodel_product_update_zero_viscous_area
    {A B : Type*} [Fintype A] [Fintype B]
    (f : A ≃ A) (g : B ≃ B)
    (pA : Landauer.ProbDist A) (pB : Landauer.ProbDist B) :
    LedgerBalances vacuumMeasurer ∧
    coarseEntropyIncreaseBits (Equiv.prodCongr f g) pA pB = 0 ∧
    (∃ stepRun : RecordPrice.FiniteRegistrarRun Unit vacuumMeasurer.bath,
      stepRun.erasedBits = mutualInfoBits ((pA.prod pB).mapEquiv (Equiv.prodCongr f g)) ∧
      stepRun.totalHeat = 0 ∧
      stepRun.totalHeat ≤ vacuumMeasurer.deltaQ nullVec3) ∧
    vacuumMeasurer.deltaA nullVec3 = 0 := by
  have hprod := productMap_zero_discard_and_zero_heat (Cell := Unit) vacuumMeasurer.bath f g pA pB
    (fun _ => 0) (fun _ => 0)
  obtain ⟨stepRun, hEr, hHeat⟩ := hprod.2.2.2.2.2.2
  have hQ0 : vacuumMeasurer.deltaQ nullVec3 = 0 := by
    rw [vacuumMeasurer.heat_flux nullVec3 nullVec3_isNull]
    simp [show vacuumMeasurer.T = 0 from rfl, Matrix.zero_mulVec, dotProduct_zero]
  have hA0 : vacuumMeasurer.deltaA nullVec3 = 0 := by
    have hLed := vacuumMeasurer_ledger nullVec3 nullVec3_isNull
    rw [hQ0] at hLed
    exact (mul_eq_zero.mp hLed.symm).resolve_left
      (mul_pos (temperature_pos vacuumMeasurer) vacuumMeasurer.η_pos).ne'
  exact ⟨vacuumMeasurer_ledger, hprod.2.2.1, ⟨stepRun, hEr, hHeat, by linarith⟩, hA0⟩

/-- **I2 Countermodel 2 (Drop `LedgerBalances` — Non-Einstein Horizon):**
On the unbalanced `ErasureIntoGeometry.nonEinsteinZeroAreaMeasurer`, a concrete 1-bit Kac ring
(`N = 2`, `S = {0}`, `Δ₀ = 1`) discards `1` full bit of correlation (`mutualInfoBits = 1`),
dissipates Landauer heat `m.bath.kT * ln 2 ≤ m.deltaQ nullVec3`, yet produces zero horizon area
change (`m.deltaA nullVec3 = 0 < 4 ln 2 l_P²`). -/
theorem countermodel_unbalanced_horizon_breaks_viscous_area :
    let m := nonEinsteinZeroAreaMeasurer
    let S : Finset (ZMod 2) := {0}
    let hΔ₀ : |(1 : ℝ)| ≤ 1 := by norm_num
    let q := (Landauer.ProbDist.uniform.prod (spinDist 1 hΔ₀)).mapEquiv (MovingSurfaceArrow.kacStep S)
    ¬ LedgerBalances m ∧
    0 < coarseEntropyIncreaseBits (MovingSurfaceArrow.kacStep S)
      Landauer.ProbDist.uniform (spinDist 1 hΔ₀) ∧
    ∃ stepRun : RecordPrice.FiniteRegistrarRun Unit m.bath,
      mutualInfoBits q ≤ stepRun.erasedBits ∧
      stepRun.totalHeat ≤ m.deltaQ nullVec3 ∧
      m.deltaA nullVec3 = 0 ∧
      m.deltaA nullVec3 <
        4 * Real.log 2 * measurerPlanckArea m *
          coarseEntropyIncreaseBits (MovingSurfaceArrow.kacStep S)
            Landauer.ProbDist.uniform (spinDist 1 hΔ₀) := by
  intro m S hΔ₀ q
  have hUnbal := countermodel_unbalanced_ledger_breaks_area_bound
  obtain ⟨hNotBal, _, stepRun, hInc1, hStepEr, _, hHeatLeQ, hA0, _⟩ := hUnbal
  have hSpos : 0 < S.card := by decide
  have hSlt : S.card < 2 := by decide
  have hCorr : q ≠ productProject q :=
    (kac_step_creates_correlation_iff S 1 hΔ₀).mpr ⟨hSpos, hSlt, one_ne_zero⟩
  have hPosInc :
      0 < coarseEntropyIncreaseBits (MovingSurfaceArrow.kacStep S)
        Landauer.ProbDist.uniform (spinDist 1 hΔ₀) :=
    (coarseEntropyIncreaseBits_pos_iff (MovingSurfaceArrow.kacStep S)
      Landauer.ProbDist.uniform (spinDist 1 hΔ₀)).mpr hCorr
  -- Bound `mutualInfoBits q ≤ 1` via `I(q) ≤ H(sndMarginal q) ≤ log 2`.
  have hMI_le_one : mutualInfoBits q ≤ 1 := by
    have h1 := (mutualInfoBits_mul_log_two_le_marginals q).2
    have h2 := Landauer.shannonEntropy_le_log_card (FeedbackBound.sndMarginal q)
    simp only [Fintype.card_bool, Nat.cast_ofNat] at h2
    have hlogPos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hmul : mutualInfoBits q * Real.log 2 ≤ 1 * Real.log 2 := by linarith
    exact le_of_mul_le_mul_right hmul hlogPos
  have hStepEr1 : 1 ≤ stepRun.erasedBits := by linarith
  have hAreaUnitPos : 0 < 4 * Real.log 2 * measurerPlanckArea m := by
    have hlog := Real.log_pos one_lt_two
    have hlp := measurerPlanckArea_pos m
    positivity
  refine ⟨hNotBal, hPosInc, stepRun, hMI_le_one.trans hStepEr1, hHeatLeQ, hA0, ?_⟩
  rw [hA0]
  exact mul_pos hAreaUnitPos hPosInc

/-- **I2 Countermodel 3 (Drop Attractive Coupling `K > 0` in `AlignmentArrow`):**
With `K = 0`, for any `N ≥ 1`, `ω`, `θ`, and window `dt > 0`, `AlignmentArrow.zero_coupling_no_arrow`
yields a valid zero-export, zero-heat `KuramotoRegistrarExport` on the balanced `vacuumMeasurer`
with `vacuumMeasurer.deltaA nullVec3 = 0`. -/
theorem countermodel_zero_coupling_zero_alignment_area
    {N : ℕ} (hN : 1 ≤ N) (ω : Fin N → ℝ) (θ : Fin N → ℝ) {dt : ℝ} (hdt : 0 < dt) :
    LedgerBalances vacuumMeasurer ∧
    vecDiv (kuramotoField 0 ω) θ = 0 ∧
    (∃ (sys : LiouvilleKuramotoSystem 0 ω θ)
      (reg : KuramotoRegistrarExport sys Bool vacuumMeasurer.bath),
      reg.dt = dt ∧
      reg.run.totalHeat = 0 ∧
      reg.run.totalHeat ≤ vacuumMeasurer.deltaQ nullVec3) ∧
    vacuumMeasurer.deltaA nullVec3 = 0 := by
  have hz := zero_coupling_no_arrow hN ω θ vacuumMeasurer.bath hdt
  obtain ⟨_, hdiv, _, sys, reg, _, _, hdt_eq, _, htot0⟩ := hz
  have hQ0 : vacuumMeasurer.deltaQ nullVec3 = 0 := by
    rw [vacuumMeasurer.heat_flux nullVec3 nullVec3_isNull]
    simp [show vacuumMeasurer.T = 0 from rfl, Matrix.zero_mulVec, dotProduct_zero]
  have hA0 : vacuumMeasurer.deltaA nullVec3 = 0 := by
    have hLed := vacuumMeasurer_ledger nullVec3 nullVec3_isNull
    rw [hQ0] at hLed
    exact (mul_eq_zero.mp hLed.symm).resolve_left
      (mul_pos (temperature_pos vacuumMeasurer) vacuumMeasurer.η_pos).ne'
  exact ⟨vacuumMeasurer_ledger, hdiv, ⟨sys, reg, hdt_eq, htot0, by linarith⟩, hA0⟩

end

end Unification.InterlockChains

-- Axiom audit for every theorem in Unification.InterlockChains
#print axioms Unification.InterlockChains.self_update_recorder_lower_of_cascadeLedger
#print axioms Unification.InterlockChains.viscous_arrow_to_geometry
#print axioms Unification.InterlockChains.viscous_arrow_to_geometry_si
#print axioms Unification.InterlockChains.kac_exists_ensemble_covering_k41
#print axioms Unification.InterlockChains.kac_viscous_arrow_to_geometry
#print axioms Unification.InterlockChains.kac_cleanOverwrite_viscous_arrow_to_geometry
#print axioms Unification.InterlockChains.viscous_arrow_d3_ordered_area_chain
#print axioms Unification.InterlockChains.viscous_arrow_d3_exceeds_horizon_area
#print axioms Unification.InterlockChains.ledger_flow_ckn_container_reynolds_cap
#print axioms Unification.InterlockChains.ledger_flow_ckn_container_reynolds_ratio_le
#print axioms Unification.InterlockChains.alignment_arrow_raises_horizon_area
#print axioms Unification.InterlockChains.alignment_cutTime_raises_horizon_area
#print axioms Unification.InterlockChains.alignment_arrow_forces_hubble_deceleration
#print axioms Unification.InterlockChains.viscous_arrow_bounds_cosmic_area_per_hubble_time
#print axioms Unification.InterlockChains.viscous_arrow_forces_hubble_deceleration
#print axioms Unification.InterlockChains.countermodel_product_update_zero_viscous_area
#print axioms Unification.InterlockChains.countermodel_unbalanced_horizon_breaks_viscous_area
#print axioms Unification.InterlockChains.countermodel_zero_coupling_zero_alignment_area
