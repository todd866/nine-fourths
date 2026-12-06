import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Unification.BlackHole
import Unification.Cosmology
import Unification.GravityRecord
import Unification.Jacobson
import Unification.Landauer
import Unification.MeasurementAsErasure
import Unification.RecordRequiresErasure
import Unification.RegistrationCount
import Unification.TripodRecord

/-!
# The Record as a Condensate Surface: Full-Rank Cuts, Threshold Condensation, and the Hubble Check

## Mandatory Framing: Whole → Record

This module follows the **whole → record** direction:

1. **The whole is upstream of spacetime** and carries branching structure (modeled on the
   three-site side by `Unification.TripodRecord`'s CAT(0) tripod geometry with `2 < costRatio ≤ 9/4`).
2. **Gravity is upstream of the cut:** Newton's constant `G` fixes the per-area gravitational
   record budget `η = c³ / (4 G ħ)` (`Unification.GravityRecord.recordCap`, `Unification.BlackHole.jacobsonEta`),
   rather than gravity emerging from records.
3. **Measurement is block-diagonalisation at a cut (`Unification.MeasurementAsErasure`):**
   the classical record is the centre of the block-diagonal observable algebra, and writing
   clean records in a full memory costs Landauer erasure heat (`Unification.RecordRequiresErasure`).
4. **Never explain via Navier–Stokes:** fluid dynamics plays no explanatory role here.

## Main Results

1. **Section 1 — Record Surface and Full-Rank Cut (The Horizon Reading):**
   - Defines `areaBitBudget pc A := GravityRecord.recordCap pc.ħ (pc.G / pc.c ^ 3) A / Real.log 2`
     and proves `areaBitBudget pc A = jacobsonEta pc * A / Real.log 2 = A / (4 * planckArea pc * Real.log 2)`.
   - Defines an algebraic **full-rank cut** `IsFullRankCut blk := Function.Bijective blk` on `ℂ^ι`
     (every basis state resolves into its own 1D block, saturating the Hilbert-space rank `|ι|`).
   - Proves directly from `Unification.MeasurementAsErasure`:
     - `fullRankCut_pinch_isDiagonal`: pinching erases **every** off-diagonal entry (`i ≠ j`).
     - `fullRankCut_blockDiagonal_eq_center`: the block-diagonal observable algebra is **abelian
       and coincides with its own centre** (`IsBlockDiagonal blk A ↔ ∀ B, IsBlockDiagonal blk B →
       A * B = B * A`) — maximal centre with zero surviving non-commuting internal degrees of freedom.
     - `fullRankCut_erases_all_coherence`: any nonzero off-diagonal coherence (`∃ i ≠ j, ρ i j ≠ 0`)
       is completely removed by pinching, strictly lowers purity, and strictly raises von Neumann
       entropy (`vonNeumannEntropy ρ < vonNeumannEntropy (pinchDensity blk ρ)`).
   - Defines a **record surface** `recordSurface` as the set of patches where a full-rank cut
     saturates the gravitational per-area bit budget (`log₂ |β| = areaBitBudget pc A`), proves
     non-vacuity (`exists_recordSurface_area` for every `2 ≤ |ι|`), and proves
     `recordSurface_maximal_landauer_heat_per_area`:
     - Any cut respecting `log₂ |β| ≤ areaBitBudget pc A` has clean-record Landauer floor per unit
       area bounded by `maximalLandauerHeatPerArea bath pc := bath.kT * jacobsonEta pc =
       bath.kT * c³ / (4 G ħ)` (`ln 2` cancels identically).
     - Saturation holds **iff** the Landauer heat floor per unit area attains this maximal ceiling
       `bath.kT * jacobsonEta pc`; every clean write on a full register pays at least
       `bath.kT * jacobsonEta pc * A`.
     - For a Schwarzschild black hole of mass `M > 0`, `BlackHole.bhBits pc M = areaBitBudget pc
       (horizonArea pc M)`, and at Hawking temperature `T_H(M)` the maximal heat ceiling equals the
       exact Smarr energy `M c² / 2` (`schwarzschild_saturates_recordSurface_budget`).

2. **Section 2 — Condensation as a Threshold Phase Transition (Library Threshold-Knob Style):**
   - Uses the exact `WithTop ℝ` threshold-knob style of `Unification.RegistrationCount.ThresholdRegister`
     and `Unification.NearThreshold` without inventing ad-hoc dynamics: a mode with control
     parameter `x : ℝ` **condenses** (records) when `(x : WithTop ℝ) ≤ θ` and **stays branching**
     when `θ < (x : WithTop ℝ)`.
   - Proves exact equivalence with `RegistrationCount.ThresholdRegister` (`condensationRegister`,
     `condenses_iff_thresholdRegister_crosses`):
     - Below/at threshold (`x ≤ θ`): threshold crossing, non-injective merge
       (`¬ Function.Injective step`), export of prior states to the unread whole
       (`superthreshold_exports_to_whole`), flat classical record geometry (`costRatio = 2`).
     - Above threshold (`θ < x`): strictly subthreshold reversible pass-through (`heat = 0`,
       bijective via `subthreshold_reversible_pass_through`), branching tripod cost ratio
       `2 < costRatio ≤ 9/4` (`TripodRecord`).
   - Proves threshold-knob monotonicity (`condensedCount_split_added`, `condensedCount_mono_threshold`,
     `transition_band_switches_branching_to_condensed`), sharp cost-ratio discontinuity across `θ`
     (`phaseCostRatio_jump_at_threshold`, exact jump `1 / 4` at the unit tripod), and extreme-knob
     limits (`fully_branching_at_low_threshold`, `fully_condensed_at_top_threshold`).

3. **Section 3 — The Black-Hole Reading (CONJECTURE) and Exact Friedmann Quantitative Check:**
   - Proves `schwarzschildRadius_hubbleMass_eq_omega_mul_hubbleRadius`: for any `H > 0` and
     uniform density `ρ`, the Schwarzschild radius of the mass enclosed inside the Hubble sphere
     `R_H = c / H` satisfies `r_s(M_H) = Ω * R_H` identically (`Ω = ρ / ρ_c`, `ρ_c = 3 H² / (8 π G)`).
   - Proves `schwarzschildRadius_hubbleMass_eq_hubbleRadius_iff`:
     `r_s(M_H) = c / H ↔ Ω = 1 ↔ ρ = ρ_c ↔ H² = (8 π G / 3) * ρ` (the spatially flat Friedmann
     equation).
   - Proves `friedmann_omega_one_matches_apparentHorizon`: when `Ω = 1`,
     `M_H = c³ / (2 G H)` (Misner–Sharp apparent-horizon mass), `r_s(M_H) = apparentRadius U t`,
     `horizonArea pc M_H = apparentArea U t`, and `bhBits pc M_H = apparentBits U t =
     areaBitBudget pc (apparentArea U t)`.
   - Proves `schwarzschildRatio_general_sphere`: for an arbitrary sphere of radius `R > 0` at
     density `ρ = Ω ρ_c`, `r_s(M(R)) / R = Ω * (R / R_H)²`, demonstrating mathematically what
     `r_s(M_H) = c / H` does and does **not** show.

## Epistemic Status and CONJECTURE Labels

- **PROVED THEOREMS:** All theorems below are kernel-checked mathematical statements about
  finite-dimensional complex matrices, pinching cuts, `ThresholdRegister`, Landauer thermal baths,
  `BlackHole` / `Cosmology` formulas, and real algebra, using only the standard Lean axioms
  `[propext, Classical.choice, Quot.sound]`.
- **CONJECTURE (horizon / condensate-surface identification):** Identifying our locally flat 3D
  present (and 4D causal record) with a condensed, full-rank record surface separating us from a
  branching higher-dimensional whole — and reading `r_s(M_H) = c / H` as "living on the surface
  of a black hole" — is a **CONJECTURE**, not proved by the algebraic identities below.
- **What `r_s(M_H) = c / H` DOES show:** Under spatially flat Friedmann cosmology (`Ω = 1`,
  Planck 2018 VI: `Ω_k = 0.001 ± 0.002`, `H_0 = 67.4 km s⁻¹ Mpc⁻¹`), the mass-energy inside the
  Hubble sphere equals the Misner–Sharp horizon mass `c³ / (2 G H)`, so the apparent horizon sits
  at the exact Bekenstein–Hawking bit-budget saturation (`N_A ≈ 3.27 × 10¹²²` bits).
- **What `r_s(M_H) = c / H` DOES NOT show:** It is an algebraic identity of spatially flat FLRW
  (`k = 0`), not an independent coincidence; an expanding FLRW spacetime has a dynamical apparent
  horizon (homogeneous interior, no static exterior vacuum) rather than a static Schwarzschild
  event horizon; matter alone (`Ω_m ≈ 0.315`) yields `r_s = 0.315 R_H < R_H`; and larger spheres
  (`R > R_H / √Ω`, e.g. the particle horizon `~ 46.5 Gly`) satisfy `r_s(M(R)) > R`.
-/

namespace Unification.CondensateSurface

open Finset Matrix
open scoped BigOperators
open Unification.BlackHole
open Unification.Cosmology
open Unification.GravityRecord
open Unification.Landauer
open Unification.MeasurementAsErasure
open Unification.RecordRequiresErasure
open Unification.RegistrationCount
open Unification.TripodRecord

noncomputable section

/-! ## Section 1: Record Surface and Full-Rank Cut (The Horizon Reading) -/

section RecordSurfaceHorizon

/-- Gravitational per-area bit budget of a surface of area `A`, derived directly from
`GravityRecord.recordCap` (`A c³ / (4 G ħ ln 2)`). Gravity (`G`) is upstream and fixes this cap. -/
def areaBitBudget (pc : PhysicalConstants) (A : ℝ) : ℝ :=
  recordCap pc.ħ (pc.G / pc.c ^ 3) A / Real.log 2

/-- Equivalent form in terms of Jacobson's entropy density `η = c³ / (4 G ħ)`:
`areaBitBudget pc A = η * A / ln 2`. -/
theorem areaBitBudget_eq_eta_div_log2 (pc : PhysicalConstants) (A : ℝ) :
    areaBitBudget pc A = jacobsonEta pc * A / Real.log 2 := by
  unfold areaBitBudget
  rw [recordCap_blackHole]

/-- Equivalent form in terms of Planck area `l_P² = ħ G / c³`:
`areaBitBudget pc A = A / (4 * l_P² * ln 2)`. -/
theorem areaBitBudget_eq_area_div_four_planckArea_log2 (pc : PhysicalConstants) (A : ℝ) :
    areaBitBudget pc A = A / (4 * planckArea pc * Real.log 2) := by
  rw [areaBitBudget_eq_eta_div_log2]
  unfold jacobsonEta planckArea
  have hG := pc.hG.ne'
  have hc := pc.hc.ne'
  have hħ := pc.hħ.ne'
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  field_simp [hG, hc, hħ, hlog]

theorem areaBitBudget_pos (pc : PhysicalConstants) {A : ℝ} (hA : 0 < A) :
    0 < areaBitBudget pc A := by
  rw [areaBitBudget_eq_eta_div_log2]
  have hη := jacobsonEta_pos pc
  have hlog := Real.log_pos one_lt_two
  positivity

/-- Maximal Landauer heat density per unit area permitted by the gravitational bit budget
`η / ln 2` at thermal bath `bath`:
`(k_B T ln 2) * (η / ln 2) = k_B T * η = k_B T c³ / (4 G ħ)`. -/
def maximalLandauerHeatPerArea (bath : ThermalBath) (pc : PhysicalConstants) : ℝ :=
  bath.kT * jacobsonEta pc

/-- Exact cancellation of `ln 2` between Landauer's per-bit floor `k_B T ln 2` and the
gravitational per-area bit budget `areaBitBudget pc A = η A / ln 2`. -/
theorem landauer_areaBitBudget_eq_maximalHeat (bath : ThermalBath) (pc : PhysicalConstants)
    (A : ℝ) :
    landauerBit bath * areaBitBudget pc A = maximalLandauerHeatPerArea bath pc * A := by
  unfold landauerBit maximalLandauerHeatPerArea
  rw [areaBitBudget_eq_eta_div_log2]
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  field_simp [hlog]

/-- An algebraic **full-rank cut** `blk : ι → β` on `ℂ^ι`: every basis element resolves into its
own 1D block (`blk` is bijective, so the record rank `|β|` equals the full Hilbert dimension `|ι|`). -/
def IsFullRankCut {ι β : Type*} (blk : ι → β) : Prop :=
  Function.Bijective blk

/-- **Full-rank pinching kills every off-diagonal entry (`i ≠ j`):**
when `blk` is injective (in particular, a full-rank cut), `pinch blk ρ` is strictly diagonal. -/
theorem fullRankCut_pinch_isDiagonal {ι β : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype β] [DecidableEq β] {blk : ι → β} (hFull : IsFullRankCut blk)
    (ρ : Matrix ι ι ℂ) :
    (∀ i j : ι, i ≠ j → pinch blk ρ i j = 0) ∧
    (∀ i j : ι, i ≠ j → offBlock blk ρ i j = ρ i j) := by
  constructor
  · intro i j hij
    have hblk : blk i ≠ blk j := fun h => hij (hFull.1 h)
    exact pinch_kills_offBlock blk ρ hblk
  · intro i j hij
    have hblk : blk i ≠ blk j := fun h => hij (hFull.1 h)
    simp [offBlock_apply, hblk]

/-- Under a full-rank cut, `IsBlockDiagonal blk A` holds iff `A` is strictly diagonal. -/
theorem fullRankCut_isBlockDiagonal_iff_diagonal {ι β : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype β] [DecidableEq β] {blk : ι → β} (hFull : IsFullRankCut blk)
    (A : Matrix ι ι ℂ) :
    IsBlockDiagonal blk A ↔ ∀ i j : ι, i ≠ j → A i j = 0 := by
  constructor
  · intro hA i j hij
    exact hA i j (fun h => hij (hFull.1 h))
  · intro hD i j hblk
    exact hD i j (fun h => hblk (congrArg blk h))

/-- **Maximal centre theorem (`fullRankCut_blockDiagonal_eq_center`):**
For a full-rank cut (`IsFullRankCut blk`), the block-diagonal observable algebra is **abelian and
equals its own centre**: a matrix `Z` is block-diagonal **if and only if** it lies in the centre
of the block-diagonal algebra (`∀ A, IsBlockDiagonal blk A → Z * A = A * Z`), **if and only if**
`Z = ∑_b c_b Π_b` (purely classical record functions of the block label). No non-commuting
internal degrees of freedom remain inside any block. -/
theorem fullRankCut_blockDiagonal_eq_center {ι β : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype β] [DecidableEq β] {blk : ι → β} (hFull : IsFullRankCut blk)
    (Z : Matrix ι ι ℂ) :
    IsBlockDiagonal blk Z ↔
      (∀ A : Matrix ι ι ℂ, IsBlockDiagonal blk A → Z * A = A * Z) := by
  rw [center_of_blockDiagonal_iff blk Z]
  constructor
  · intro hZ
    have hDiag := (fullRankCut_isBlockDiagonal_iff_diagonal hFull Z).mp hZ
    obtain ⟨inv, hleft, hright⟩ := Function.bijective_iff_has_inverse.mp hFull
    refine ⟨fun b => Z (inv b) (inv b), ?_⟩
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, blockProj_apply]
    by_cases hij : i = j
    · subst hij
      rw [Finset.sum_eq_single (blk i)]
      · simp [hleft i]
      · intro b _ hb
        have : blk i ≠ b := Ne.symm hb
        simp [this]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · rw [hDiag i j hij]
      symm
      refine Finset.sum_eq_zero fun b _ => ?_
      simp [hij]
  · rintro ⟨c, rfl⟩ i j hblk
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, blockProj_apply]
    refine Finset.sum_eq_zero fun b _ => ?_
    have hij : i ≠ j := fun h => hblk (congrArg blk h)
    simp [hij]

/-- **All coherence across a full-rank cut is erased:**
For any density matrix `ρ` on `ℂ^ι` and full-rank cut `blk`:
1. `pinch blk ρ` is block-diagonal (strictly diagonal) and lies in the maximal centre;
2. `offBlock blk ρ` equals all off-diagonal entries of `ρ`;
3. If `ρ` carries any off-diagonal coherence (`∃ i ≠ j, ρ.mat i j ≠ 0`), pinching strictly lowers
   purity and strictly increases von Neumann entropy (`S(ρ) < S(P(ρ))`). -/
theorem fullRankCut_erases_all_coherence {ι β : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype β] [DecidableEq β] {blk : ι → β} (hFull : IsFullRankCut blk)
    (ρ : DensityMatrix ι) :
    IsBlockDiagonal blk (pinch blk ρ.mat) ∧
    (∀ A : Matrix ι ι ℂ, IsBlockDiagonal blk A →
      pinch blk ρ.mat * A = A * pinch blk ρ.mat) ∧
    (∀ i j : ι, i ≠ j → pinch blk ρ.mat i j = 0) ∧
    ((∃ i j : ι, i ≠ j ∧ ρ.mat i j ≠ 0) →
      purity (pinch blk ρ.mat) < purity ρ.mat ∧
      vonNeumannEntropy ρ < vonNeumannEntropy (pinchDensity blk ρ)) := by
  have hBD : IsBlockDiagonal blk (pinch blk ρ.mat) := pinch_isBlockDiagonal blk ρ.mat
  refine ⟨hBD, (fullRankCut_blockDiagonal_eq_center hFull (pinch blk ρ.mat)).mp hBD,
    (fullRankCut_pinch_isDiagonal hFull ρ.mat).1, ?_⟩
  rintro ⟨i, j, hij, hne⟩
  have hblk : blk i ≠ blk j := fun h => hij (hFull.1 h)
  exact ⟨(purity_pinch_lt_iff blk ρ.isHermitian).mpr ⟨i, j, hblk, hne⟩,
    (vonNeumann_pinch_gt_iff blk ρ).mpr ⟨i, j, hblk, hne⟩⟩

/-- A **cut patch** on a surface of positive area `A > 0` at bath temperature `bath`:
a finite Hilbert space `ℂ^ι` cut by `blk : ι → β` into `|β|` record sectors (`2 ≤ |β|`). -/
structure CutPatch (pc : PhysicalConstants) where
  /-- Basis index type of the cut patch. -/
  ι : Type
  [fintypeι : Fintype ι]
  [decEqι : DecidableEq ι]
  /-- Record-sector label type of the cut. -/
  β : Type
  [fintypeβ : Fintype β]
  [decEqβ : DecidableEq β]
  /-- Block-partition map defining the cut. -/
  blk : ι → β
  /-- Nontrivial record alphabet (`|β| ≥ 2`). -/
  hCardβ : 2 ≤ Fintype.card β
  /-- Positive surface area `A > 0` of the patch. -/
  area : ℝ
  /-- Positivity of `area`. -/
  hArea : 0 < area
  /-- Local thermal bath setting the Landauer price `k_B T ln 2` per bit. -/
  bath : ThermalBath
  /-- Gravitational per-area bit budget bound (Bekenstein–Hawking / Bousso): `log₂ |β| ≤ areaBitBudget pc A`. -/
  hBudget : Real.logb 2 (Fintype.card β : ℝ) ≤ areaBitBudget pc area

attribute [instance] CutPatch.fintypeι CutPatch.decEqι CutPatch.fintypeβ CutPatch.decEqβ

/-- Bit rank of a cut patch: `log₂ |β|`. -/
def CutPatch.bitRank {pc : PhysicalConstants} (P : CutPatch pc) : ℝ :=
  Real.logb 2 (Fintype.card P.β : ℝ)

/-- Clean-record Landauer heat floor per unit area for a cut patch:
`(k_B T ln 2 * log₂ |β|) / A`. -/
def CutPatch.landauerHeatPerArea {pc : PhysicalConstants} (P : CutPatch pc) : ℝ :=
  landauerBit P.bath * P.bitRank / P.area

/-- A cut patch lies on the **record surface** (the horizon locus) iff its cut is algebraically
full-rank (`IsFullRankCut P.blk`) **and** its record bit rank saturates the gravitational per-area
budget (`log₂ |β| = areaBitBudget pc P.area`). -/
def CutPatch.IsSaturatedHorizonCut {pc : PhysicalConstants} (P : CutPatch pc) : Prop :=
  IsFullRankCut P.blk ∧ P.bitRank = areaBitBudget pc P.area

/-- **Record surface (`recordSurface`):** given a family of cut patches `patch : X → CutPatch pc`
over a domain `X`, the record surface is the subset of points whose cut is full-rank and saturates
the gravitational per-area bit budget. -/
def recordSurface {X : Type*} {pc : PhysicalConstants} (patch : X → CutPatch pc) : Set X :=
  {x : X | (patch x).IsSaturatedHorizonCut}

/-- **Non-vacuity of the record surface:** for every finite basis `ι` with `2 ≤ |ι|`, the exact
area `A = 4 * planckArea pc * Real.log |ι|` is strictly positive and saturates `areaBitBudget pc A = log₂ |ι|`. -/
theorem exists_recordSurface_area (pc : PhysicalConstants) (n : ℕ) (hn : 2 ≤ n) :
    ∃ A : ℝ, 0 < A ∧ Real.logb 2 (n : ℝ) = areaBitBudget pc A := by
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
  have hlp : 0 < planckArea pc := planckArea_pos pc
  refine ⟨4 * planckArea pc * Real.log (n : ℝ), by positivity, ?_⟩
  rw [areaBitBudget_eq_area_div_four_planckArea_log2]
  unfold Real.logb
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  field_simp [hlp.ne', hlog2]

/-- **Horizon Reading Theorem (`recordSurface_maximal_landauer_heat_per_area`):**
For any cut patch `P : CutPatch pc`:
1. Its clean-record Landauer heat floor per unit area is always bounded above by
   `maximalLandauerHeatPerArea P.bath pc = k_B T * η = k_B T c³ / (4 G ħ)`.
2. It attains this maximal Landauer heat per unit area **if and only if** `P.bitRank` saturates
   `areaBitBudget pc P.area`.
3. On the record surface (`P.IsSaturatedHorizonCut`):
   - the cut is block-diagonal with **maximal abelian centre** (all off-diagonal coherence erased);
   - every universal clean-record register `M` accepting `P.β` via injective `enc : P.β → M`
     (`MeasurementAsErasure.blockRecord_universal_register_heat_ge`) dissipates at least
     `maximalLandauerHeatPerArea P.bath pc * P.area = k_B T * η * A` per write (both via a
     `CleanWriteBridge` and directly for every uniform-prior `ThermodynamicProcess` on `M`). -/
theorem recordSurface_maximal_landauer_heat_per_area
    {pc : PhysicalConstants} (P : CutPatch pc) :
    P.landauerHeatPerArea ≤ maximalLandauerHeatPerArea P.bath pc ∧
    (P.landauerHeatPerArea = maximalLandauerHeatPerArea P.bath pc ↔
      P.bitRank = areaBitBudget pc P.area) ∧
    (P.IsSaturatedHorizonCut →
      (∀ Z : Matrix P.ι P.ι ℂ,
        IsBlockDiagonal P.blk Z ↔
          ∀ A : Matrix P.ι P.ι ℂ, IsBlockDiagonal P.blk A → Z * A = A * Z) ∧
      (∀ {Omega M Cell : Type*} [Fintype M] [DecidableEq M] [DecidableEq Cell] [Fintype Cell]
        (enc : P.β → M), Function.Injective enc →
        ∀ (C : TimeFromReversibleWhole.FiniteCut Omega P.β M),
        IsCleanRecord C enc →
        ∀ (bridge : CleanWriteBridge C Cell P.bath) (b : P.β),
        maximalLandauerHeatPerArea P.bath pc * P.area ≤ (bridge.writeRun b).totalHeat) ∧
      (∀ {M : Type*} [Fintype M] [DecidableEq M]
        (enc : P.β → M) (henc : Function.Injective enc)
        (C : TimeFromReversibleWhole.FiniteCut P.β P.β M),
        IsCleanRecord C enc →
        ∀ (b : P.β) (proc : ThermodynamicProcess (Ω := M) P.bath),
        proc.initial =
          @ProbDist.uniform M _ (Fintype.card_pos_iff.mp
            (lt_of_lt_of_le (by have := P.hCardβ; omega : 0 < Fintype.card P.β)
              (Fintype.card_le_of_injective enc henc))) →
        proc.final = ProbDist.pointMass (enc b) →
        maximalLandauerHeatPerArea P.bath pc * P.area ≤ proc.heat)) := by
  have hLandPos : 0 < landauerBit P.bath := landauerBit_pos P.bath
  have hAreaPos : 0 < P.area := P.hArea
  have hMaxEq : landauerBit P.bath * areaBitBudget pc P.area / P.area =
      maximalLandauerHeatPerArea P.bath pc := by
    rw [landauer_areaBitBudget_eq_maximalHeat]
    field_simp [hAreaPos.ne']
  have hLe : P.landauerHeatPerArea ≤ maximalLandauerHeatPerArea P.bath pc := by
    unfold CutPatch.landauerHeatPerArea
    rw [← hMaxEq]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left P.hBudget hLandPos.le) hAreaPos.le
  have hSatIff : P.landauerHeatPerArea = maximalLandauerHeatPerArea P.bath pc ↔
      P.bitRank = areaBitBudget pc P.area := by
    unfold CutPatch.landauerHeatPerArea
    rw [← hMaxEq]
    constructor
    · intro heq
      have hmul : landauerBit P.bath * P.bitRank = landauerBit P.bath * areaBitBudget pc P.area :=
        (div_left_inj₀ hAreaPos.ne').mp heq
      exact mul_left_cancel₀ hLandPos.ne' hmul
    · intro hbit
      rw [hbit]
  refine ⟨hLe, hSatIff, fun hSat => ?_⟩
  have hFloorEq : landauerBit P.bath * Real.logb 2 (Fintype.card P.β : ℝ) =
      maximalLandauerHeatPerArea P.bath pc * P.area := by
    change landauerBit P.bath * P.bitRank = _
    rw [hSat.2, landauer_areaBitBudget_eq_maximalHeat]
  refine ⟨fun Z => fullRankCut_blockDiagonal_eq_center hSat.1 Z, ?_, ?_⟩
  · intro Omega M Cell _ _ _ _ enc henc C hClean bridge b
    have hUniv :=
      (blockRecord_universal_register_heat_ge (Src := Unit)
        P.hCardβ enc henc C hClean bridge).2.2.1 b
    have hGe : landauerBit P.bath * Real.logb 2 (Fintype.card P.β : ℝ) ≤
        (bridge.writeRun b).totalHeat := hUniv.2
    rwa [hFloorEq] at hGe
  · intro M _ _ enc henc C hClean b proc hInit hFinal
    have hcard : Fintype.card P.β ≤ Fintype.card M := Fintype.card_le_of_injective enc henc
    have hM : 2 ≤ Fintype.card M := le_trans P.hCardβ hcard
    have hβpos : (0 : ℝ) < (Fintype.card P.β : ℝ) := by
      exact_mod_cast (show 0 < Fintype.card P.β by have := P.hCardβ; omega)
    have hlog : Real.logb 2 (Fintype.card P.β : ℝ) ≤ Real.logb 2 (Fintype.card M : ℝ) :=
      Real.logb_le_logb_of_le one_lt_two hβpos (by exact_mod_cast hcard)
    have hProc := clean_record_process_heat_ge C enc hClean hM b proc hInit hFinal
    have hGe : landauerBit P.bath * Real.logb 2 (Fintype.card P.β : ℝ) ≤ proc.heat :=
      (mul_le_mul_of_nonneg_left hlog hLandPos.le).trans hProc.1
    rwa [hFloorEq] at hGe

/-- **Schwarzschild event horizon saturates the record-surface budget:**
For a Schwarzschild black hole of mass `M > 0`, its Bekenstein–Hawking bit count `bhBits pc M`
equals `areaBitBudget pc (horizonArea pc M)`, and at Hawking temperature `hawkingBath pc M hM`,
the maximal horizon heat ceiling `maximalLandauerHeatPerArea * horizonArea` equals the exact Smarr
energy `M c² / 2` (`BlackHole.smarr_schwarzschild`). -/
theorem schwarzschild_saturates_recordSurface_budget (pc : PhysicalConstants) {M : ℝ}
    (hM : 0 < M) :
    bhBits pc M = areaBitBudget pc (horizonArea pc M) ∧
    maximalLandauerHeatPerArea (hawkingBath pc M hM) pc * horizonArea pc M =
      massEnergy pc M / 2 := by
  constructor
  · exact bhBits_eq_recordCap pc M
  · unfold maximalLandauerHeatPerArea
    rw [hawkingBath_kT]
    have hS := (bhEntropy_eq_jacobsonEta_mul_area pc M).1
    have hSmarr := smarr_schwarzschild pc hM
    calc
      pc.kB * hawkingTemp pc M * jacobsonEta pc * horizonArea pc M
          = hawkingTemp pc M * (jacobsonEta pc * horizonArea pc M * pc.kB) := by ring
      _ = hawkingTemp pc M * bhEntropy pc M := by rw [← hS]
      _ = massEnergy pc M / 2 := by linarith

end RecordSurfaceHorizon

/-! ## Section 2: Condensation Phase Transition (Threshold-Knob Style) -/

section CondensationTransition

/-- Condensation predicate at threshold knob `θ : WithTop ℝ` (using the `WithTop ℝ` knob style of
`Unification.RegistrationCount.ThresholdRegister` and `Unification.NearThreshold`):
a mode with control coordinate `x : ℝ` **condenses** (records) when `x ≤ θ`. -/
def condenses (θ : WithTop ℝ) (x : ℝ) : Prop :=
  (x : WithTop ℝ) ≤ θ

/-- Branching predicate at threshold knob `θ : WithTop ℝ`:
a mode with control coordinate `x : ℝ` **stays branching** (uncondensed, reversible) when `θ < x`. -/
def branches (θ : WithTop ℝ) (x : ℝ) : Prop :=
  θ < (x : WithTop ℝ)

theorem branches_iff_not_condenses (θ : WithTop ℝ) (x : ℝ) :
    branches θ x ↔ ¬ condenses θ x :=
  lt_iff_not_ge

theorem condenses_iff_not_branches (θ : WithTop ℝ) (x : ℝ) :
    condenses θ x ↔ ¬ branches θ x :=
  not_lt.symm

/-- Direct translation into a `RegistrationCount.ThresholdRegister` at a finite real threshold
`θ : ℝ`: negating the barrier (`-θ`) and control coordinate (`-x`) turns "below threshold
condenses (`x ≤ θ`)" verbatim into `ThresholdRegister.crosses` (`-θ ≤ -x`) without inventing new
dynamics. -/
def condensationRegister {B Inner : Type*} [Fintype B] [DecidableEq B]
    [Fintype Inner] [DecidableEq Inner] (attractor : B → Inner) (θ : ℝ) :
    ThresholdRegister B Inner where
  barrier := ((-θ : ℝ) : WithTop ℝ)
  attractor := attractor

/-- Mode pulse carrying control coordinate `x : ℝ` into `condensationRegister` via `amp := -x`. -/
def condensationPulse {B Inner : Type*} (x : ℝ) (target : B) (kick : Inner ≃ Inner) :
    Pulse B Inner where
  amp := -x
  target := target
  withinKick := kick

/-- **Exact dictionary with `RegistrationCount.ThresholdRegister`:**
a mode condenses (`x ≤ θ`) iff its pulse crosses `condensationRegister`, and stays branching
(`θ < x`) iff its pulse is strictly subthreshold. -/
theorem condenses_iff_thresholdRegister_crosses {B Inner : Type*} [Fintype B] [DecidableEq B]
    [Fintype Inner] [DecidableEq Inner] (attractor : B → Inner) (θ x : ℝ)
    (target : B) (kick : Inner ≃ Inner) :
    (condenses (θ : WithTop ℝ) x ↔
      (condensationRegister attractor θ).crosses (condensationPulse x target kick)) ∧
    (branches (θ : WithTop ℝ) x ↔
      (condensationRegister attractor θ).subthreshold (condensationPulse x target kick)) := by
  constructor
  · unfold condenses ThresholdRegister.crosses condensationRegister condensationPulse
    rw [WithTop.coe_le_coe, WithTop.coe_le_coe, neg_le_neg_iff]
  · unfold branches ThresholdRegister.subthreshold condensationRegister condensationPulse
    rw [WithTop.coe_lt_coe, WithTop.coe_lt_coe, neg_lt_neg_iff]

/-- **Phase dichotomy from `RegistrationCount.ThresholdRegister` and `TripodRecord`:**
For any finite real threshold `θ : ℝ`, nontrivial register `2 ≤ |B × Inner|`, positive tripod arms
`(a₁, a₂, a₃)`, thermal bath `bath`, and prior distribution `q`:
1. **Condensed phase (`x ≤ θ`):** the register step is non-injective (merges prior states), exports
   all prior register states into the unread whole under any reversible dilation
   (`ThresholdRegister.superthreshold_exports_to_whole`), and the classical cut-averaged record has
   Euclidean flat geometry (`costRatio = 2`, `TripodRecord.classicalCutPrice_isEuclideanFlat`).
2. **Branching phase (`θ < x`):** the register step is bijective, preserves the basin, admits a
   zero-heat reversible thermodynamic process (`heat = 0`, `subthreshold_reversible_pass_through`),
   and the uncondensed three-site structure carries a strictly branching tripod cost ratio
   `2 < costRatio ≤ 9/4` (`TripodRecord.tripod_cost_ratio_gt_two`,
   `TripodRecord.tripod_cost_ratio_le_nine_fourths`). -/
theorem condensation_phase_dichotomy {B Inner : Type*} [Fintype B] [DecidableEq B]
    [Fintype Inner] [DecidableEq Inner]
    (attractor : B → Inner) (θ x : ℝ) (target : B) (kick : Inner ≃ Inner)
    (hCard : 2 ≤ Fintype.card (B × Inner))
    (bath : ThermalBath) (q : ProbDist (B × Inner))
    {a₁ a₂ a₃ : ℝ} (h₁ : 0 < a₁) (h₂ : 0 < a₂) (h₃ : 0 < a₃) :
    let R := condensationRegister attractor θ
    let p := condensationPulse x target kick
    let c : ClassicalCutPrice := ⟨a₁, a₂, a₃, h₁.le, h₂.le, h₃.le, by linarith⟩
    let gBranch := tripodGeometry a₁ a₂ a₃ h₁ h₂ h₃
    (condenses (θ : WithTop ℝ) x →
      ¬ Function.Injective (fun s => R.step s p) ∧
      (∀ {Omega : Type*} (F : (Omega × (B × Inner)) ≃ (Omega × (B × Inner))) (w : Omega),
        (∀ s, (F (w, s)).2 = R.step s p) →
        Function.Injective (fun s : B × Inner => (F (w, s)).1)) ∧
      c.toGeometry.IsEuclideanFlat ∧
      c.toGeometry.costRatio = 2) ∧
    (branches (θ : WithTop ℝ) x →
      Function.Bijective (fun s => R.step s p) ∧
      (∀ s : B × Inner, (R.step s p).1 = s.1) ∧
      (∃ proc : ThermodynamicProcess (Ω := B × Inner) bath,
        proc.initial = q ∧ proc.heat = 0) ∧
      ¬ gBranch.IsEuclideanFlat ∧
      2 < gBranch.costRatio ∧
      gBranch.costRatio ≤ (9 : ℝ) / 4) := by
  dsimp only
  set R := condensationRegister attractor θ
  set p := condensationPulse x target kick
  set c : ClassicalCutPrice := ⟨a₁, a₂, a₃, h₁.le, h₂.le, h₃.le, by linarith⟩
  set gBranch := tripodGeometry a₁ a₂ a₃ h₁ h₂ h₃
  have hDict := condenses_iff_thresholdRegister_crosses attractor θ x target kick
  constructor
  · intro hCond
    have hCross : R.crosses p := hDict.1.mp hCond
    have hNotInj := (R.step_injective_iff_subthreshold p hCard).2.mpr hCross
    have hFlat := classicalCutPrice_isEuclideanFlat c
    refine ⟨hNotInj, fun F w hFw => R.superthreshold_exports_to_whole hCross F w hFw,
      hFlat.1, hFlat.2⟩
  · intro hBr
    have hSub : R.subthreshold p := hDict.2.mp hBr
    have hPass := R.subthreshold_reversible_pass_through hSub bath q
    obtain ⟨proc, hI, _, hZero⟩ := hPass.2.2
    exact ⟨hPass.2.1, hPass.1, ⟨proc, hI, hZero⟩,
      tripod_not_euclideanFlat h₁ h₂ h₃,
      tripod_cost_ratio_gt_two h₁ h₂ h₃,
      tripod_cost_ratio_le_nine_fourths h₁ h₂ h₃⟩

/-- Effective pairwise-to-shared cost ratio across the condensation transition at threshold `θ`:
flat `2` in the condensed record phase (`x ≤ θ`), and branching tripod ratio `per / D_* ∈ (2, 9/4]`
in the branching phase (`θ < x`). -/
def phaseCostRatio (θ : WithTop ℝ) {a₁ a₂ a₃ : ℝ} (h₁ : 0 < a₁) (h₂ : 0 < a₂) (h₃ : 0 < a₃)
    (x : ℝ) : ℝ := by
  classical
  exact if condenses θ x then (2 : ℝ) else (tripodGeometry a₁ a₂ a₃ h₁ h₂ h₃).costRatio

/-- **Sharp phase-transition jump at the condensation threshold `θ`:**
Every condensed mode (`x_c ≤ θ`) has cost ratio `2`, every branching mode (`θ < x_b`) has cost
ratio `∈ (2, 9/4]`, and the jump across `θ` is strictly positive:
`phaseCostRatio θ x_b - phaseCostRatio θ x_c = 2 * (a₁⁻¹ + a₂⁻¹ + a₃⁻¹)⁻¹ / D_*(a₁, a₂, a₃) > 0`,
equaling `1 / 4` at the isotropic unit tripod `(1, 1, 1)` (`2` condensed vs. `9 / 4` branching). -/
theorem phaseCostRatio_jump_at_threshold (θ : WithTop ℝ)
    {a₁ a₂ a₃ : ℝ} (h₁ : 0 < a₁) (h₂ : 0 < a₂) (h₃ : 0 < a₃)
    {x_c x_b : ℝ} (hc : condenses θ x_c) (hb : branches θ x_b) :
    phaseCostRatio θ h₁ h₂ h₃ x_c = 2 ∧
    2 < phaseCostRatio θ h₁ h₂ h₃ x_b ∧
    phaseCostRatio θ h₁ h₂ h₃ x_b ≤ (9 : ℝ) / 4 ∧
    phaseCostRatio θ h₁ h₂ h₃ x_b - phaseCostRatio θ h₁ h₂ h₃ x_c =
      2 * (a₁⁻¹ + a₂⁻¹ + a₃⁻¹)⁻¹ / OmegaBridge.dStar a₁ a₂ a₃ := by
  classical
  have hnb : ¬ condenses θ x_b := (branches_iff_not_condenses θ x_b).mp hb
  have hvc : phaseCostRatio θ h₁ h₂ h₃ x_c = 2 := by simp [phaseCostRatio, hc]
  have hvb : phaseCostRatio θ h₁ h₂ h₃ x_b = (tripodGeometry a₁ a₂ a₃ h₁ h₂ h₃).costRatio := by
    simp [phaseCostRatio, hnb]
  refine ⟨hvc, hvb ▸ tripod_cost_ratio_gt_two h₁ h₂ h₃,
    hvb ▸ tripod_cost_ratio_le_nine_fourths h₁ h₂ h₃, ?_⟩
  rw [hvc, hvb]
  unfold ThreeSiteGeometry.costRatio
  rw [tripodGeometry_perimeter, tripodGeometry_sharedRate]
  have hd_pos : 0 < OmegaBridge.dStar a₁ a₂ a₃ := OmegaBridge.dStar_pos h₁ h₂ h₃
  have hd_eq := dStar_eq_sub_inv_sum_inv h₁ h₂ h₃
  have hfrac : 2 * (a₁ + a₂ + a₃) / OmegaBridge.dStar a₁ a₂ a₃ - 2 =
      (2 * (a₁ + a₂ + a₃) - 2 * OmegaBridge.dStar a₁ a₂ a₃) / OmegaBridge.dStar a₁ a₂ a₃ := by
    rw [sub_div, mul_div_cancel_right₀ _ hd_pos.ne']
  rw [hfrac]
  congr 1
  linarith

/-- Isotropic unit-tripod specialization: condensed phase has cost ratio `2`, branching phase has
cost ratio `9 / 4`, with exact jump `1 / 4`. -/
theorem unit_tripod_condensation_jump (θ : WithTop ℝ) {x_c x_b : ℝ}
    (hc : condenses θ x_c) (hb : branches θ x_b) :
    phaseCostRatio θ zero_lt_one zero_lt_one zero_lt_one x_c = 2 ∧
    phaseCostRatio θ zero_lt_one zero_lt_one zero_lt_one x_b = (9 : ℝ) / 4 ∧
    phaseCostRatio θ zero_lt_one zero_lt_one zero_lt_one x_b -
      phaseCostRatio θ zero_lt_one zero_lt_one zero_lt_one x_c = (1 : ℝ) / 4 := by
  classical
  have hnb : ¬ condenses θ x_b := (branches_iff_not_condenses θ x_b).mp hb
  have hvc : phaseCostRatio θ zero_lt_one zero_lt_one zero_lt_one x_c = 2 := by
    simp [phaseCostRatio, hc]
  have hvb : phaseCostRatio θ zero_lt_one zero_lt_one zero_lt_one x_b = (9 : ℝ) / 4 := by
    simp only [phaseCostRatio, hnb, ↓reduceIte]
    exact unit_tripod_cost_ratio_eq_nine_fourths.2.2.1
  exact ⟨hvc, hvb, by linarith⟩

/-- Number of condensed (recording) modes in a finite ensemble `xs : Fin T → ℝ` at threshold `θ`. -/
def condensedCount (θ : WithTop ℝ) {T : ℕ} (xs : Fin T → ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter fun i : Fin T => condenses θ (xs i)).card

/-- Subset of mode indices that switch from branching to condensed when raising the threshold knob
from `θ₁` to `θ₂` (`θ₁ < xs i ≤ θ₂`). -/
def newlyCondensed (θ₁ θ₂ : WithTop ℝ) {T : ℕ} (xs : Fin T → ℝ) : Finset (Fin T) := by
  classical
  exact Finset.univ.filter fun i : Fin T => branches θ₁ (xs i) ∧ condenses θ₂ (xs i)

/-- **Exact transition-band decomposition under raising the condensation knob (`θ₁ ≤ θ₂`):**
mirroring `NearThreshold.crossingCount_split_removed`, raising `θ₁ → θ₂` expands the condensed
count by exactly `(newlyCondensed θ₁ θ₂ xs).card`. -/
theorem condensedCount_split_added {θ₁ θ₂ : WithTop ℝ} (hθ : θ₁ ≤ θ₂)
    {T : ℕ} (xs : Fin T → ℝ) :
    condensedCount θ₂ xs = condensedCount θ₁ xs + (newlyCondensed θ₁ θ₂ xs).card := by
  classical
  unfold condensedCount newlyCondensed
  let C₁ := Finset.univ.filter fun i : Fin T => condenses θ₁ (xs i)
  let C₂ := Finset.univ.filter fun i : Fin T => condenses θ₂ (xs i)
  let N := Finset.univ.filter fun i : Fin T => branches θ₁ (xs i) ∧ condenses θ₂ (xs i)
  change C₂.card = C₁.card + N.card
  have hdisj : Disjoint C₁ N := by
    rw [Finset.disjoint_left]
    intro i hi1 hiN
    have hc1 : condenses θ₁ (xs i) := (Finset.mem_filter.mp hi1).2
    have hb1 : branches θ₁ (xs i) := (Finset.mem_filter.mp hiN).2.1
    exact ((branches_iff_not_condenses θ₁ (xs i)).mp hb1) hc1
  have hunion : C₁ ∪ N = C₂ := by
    ext i
    simp only [C₁, C₂, N, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (h1 | ⟨_, h2⟩)
      · exact h1.trans hθ
      · exact h2
    · intro h2
      by_cases h1 : condenses θ₁ (xs i)
      · exact Or.inl h1
      · exact Or.inr ⟨(branches_iff_not_condenses θ₁ (xs i)).mpr h1, h2⟩
  rw [← hunion, Finset.card_union_of_disjoint hdisj]

/-- **Monotonicity in the condensation knob:** raising `θ₁ ≤ θ₂` can only increase or preserve the
condensed mode count and the ensemble Landauer heat floor `condensedCount * k_B T ln 2`. -/
theorem condensedCount_mono_threshold {θ₁ θ₂ : WithTop ℝ} (hθ : θ₁ ≤ θ₂)
    {T : ℕ} (xs : Fin T → ℝ) (bath : ThermalBath) :
    condensedCount θ₁ xs ≤ condensedCount θ₂ xs ∧
    (condensedCount θ₁ xs : ℝ) * landauerBit bath ≤
      (condensedCount θ₂ xs : ℝ) * landauerBit bath := by
  have hle : condensedCount θ₁ xs ≤ condensedCount θ₂ xs := by
    rw [condensedCount_split_added hθ xs]
    exact Nat.le_add_right _ _
  refine ⟨hle, mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (landauerBit_pos bath).le⟩

/-- **Transition-band switching theorem:** any mode `i ∈ newlyCondensed (θ₁ : WithTop ℝ) (θ₂ : WithTop ℝ) xs`
is reversible/zero-heat branching at `θ₁` and non-injective condensed recording at `θ₂`. -/
theorem transition_band_switches_branching_to_condensed
    {B Inner : Type*} [Fintype B] [DecidableEq B] [Fintype Inner] [DecidableEq Inner]
    (attractor : B → Inner) {θ₁ θ₂ : ℝ} {T : ℕ} (xs : Fin T → ℝ) {i : Fin T}
    (hi : i ∈ newlyCondensed (θ₁ : WithTop ℝ) (θ₂ : WithTop ℝ) xs)
    (target : B) (kick : Inner ≃ Inner)
    (hCard : 2 ≤ Fintype.card (B × Inner))
    (bath : ThermalBath) (q : ProbDist (B × Inner)) :
    Function.Bijective (fun s => (condensationRegister attractor θ₁).step s
      (condensationPulse (xs i) target kick)) ∧
    (∃ proc : ThermodynamicProcess (Ω := B × Inner) bath,
      proc.initial = q ∧ proc.heat = 0) ∧
    ¬ Function.Injective (fun s => (condensationRegister attractor θ₂).step s
      (condensationPulse (xs i) target kick)) := by
  classical
  have hmem : branches (θ₁ : WithTop ℝ) (xs i) ∧ condenses (θ₂ : WithTop ℝ) (xs i) := by
    simpa [newlyCondensed] using hi
  have hDict1 := condenses_iff_thresholdRegister_crosses attractor θ₁ (xs i) target kick
  have hDict2 := condenses_iff_thresholdRegister_crosses attractor θ₂ (xs i) target kick
  have hSub1 := hDict1.2.mp hmem.1
  have hPass1 := (condensationRegister attractor θ₁).subthreshold_reversible_pass_through hSub1 bath q
  obtain ⟨proc, hI, _, hZero⟩ := hPass1.2.2
  have hCross2 := hDict2.1.mp hmem.2
  have hNotInj2 :=
    ((condensationRegister attractor θ₂).step_injective_iff_subthreshold
      (condensationPulse (xs i) target kick) hCard).2.mpr hCross2
  exact ⟨hPass1.2.1, ⟨proc, hI, hZero⟩, hNotInj2⟩

/-- **Extreme-knob limit (fully branching):** if every mode lies strictly above `θ`, zero modes
condense and the ensemble Landauer floor is `0`. -/
theorem fully_branching_at_low_threshold (θ : WithTop ℝ) {T : ℕ} (xs : Fin T → ℝ)
    (hAll : ∀ i : Fin T, branches θ (xs i)) (bath : ThermalBath) :
    condensedCount θ xs = 0 ∧ (condensedCount θ xs : ℝ) * landauerBit bath = 0 := by
  classical
  have h0 : condensedCount θ xs = 0 := by
    unfold condensedCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _
    exact (branches_iff_not_condenses θ (xs i)).mp (hAll i)
  exact ⟨h0, by simp [h0]⟩

/-- **Extreme-knob limit (fully condensed, `θ = ⊤`):** at `θ = ⊤`, every mode condenses
(`condensedCount ⊤ xs = T`), so the condensate fraction is `1` and the ensemble Landauer floor is
`T * k_B T ln 2`. -/
theorem fully_condensed_at_top_threshold {T : ℕ} (xs : Fin T → ℝ) (bath : ThermalBath) :
    condensedCount ⊤ xs = T ∧
    (condensedCount ⊤ xs : ℝ) * landauerBit bath = (T : ℝ) * landauerBit bath := by
  classical
  have hT : condensedCount ⊤ xs = T := by
    unfold condensedCount condenses
    have hfilt : (Finset.univ.filter fun i : Fin T => (xs i : WithTop ℝ) ≤ ⊤) = Finset.univ := by
      ext i; simp
    convert congrArg Finset.card hfilt
    simp
  exact ⟨hT, by simp [hT]⟩

end CondensationTransition

/-! ## Section 3: The Black-Hole Reading (CONJECTURE) and Exact Friedmann Quantitative Check -/

section HubbleSchwarzschildCheck

/-- Hubble radius `R_H = c / H` for positive expansion rate `H > 0`. -/
def hubbleRadius (pc : PhysicalConstants) (H : ℝ) : ℝ :=
  pc.c / H

theorem hubbleRadius_pos (pc : PhysicalConstants) {H : ℝ} (hH : 0 < H) :
    0 < hubbleRadius pc H :=
  div_pos pc.hc hH

/-- Friedmann critical mass-energy density `ρ_c = 3 H² / (8 π G)` (Friedmann 1922). -/
def criticalDensity (pc : PhysicalConstants) (H : ℝ) : ℝ :=
  3 * H ^ 2 / (8 * Real.pi * pc.G)

theorem criticalDensity_pos (pc : PhysicalConstants) {H : ℝ} (hH : 0 < H) :
    0 < criticalDensity pc H := by
  unfold criticalDensity
  have hG := pc.hG
  have hpi := Real.pi_pos
  positivity

/-- Euclidean sphere volume `V(R) = (4 / 3) π R³`. -/
def sphereVolume (R : ℝ) : ℝ :=
  (4 / 3 : ℝ) * Real.pi * R ^ 3

/-- Mass-energy enclosed inside the Hubble sphere `R_H = c / H` at homogeneous density `ρ`:
`M_H(ρ) = (4 / 3) π (c / H)³ ρ`. -/
def hubbleEnclosedMass (pc : PhysicalConstants) (H ρ : ℝ) : ℝ :=
  sphereVolume (hubbleRadius pc H) * ρ

/-- Cosmological density parameter `Ω = ρ / ρ_c` relative to the Friedmann critical density. -/
def densityParam (pc : PhysicalConstants) (H ρ : ℝ) : ℝ :=
  ρ / criticalDensity pc H

/-- **Exact identity `r_s(M_H) = Ω · R_H`:**
For any positive Hubble rate `H > 0` and homogeneous mass-energy density `ρ`, the Schwarzschild
radius `2 G M_H / c²` of the mass enclosed inside the Hubble sphere `R_H = c / H` equals
`Ω * R_H` identically (where `Ω = ρ / ρ_c`). -/
theorem schwarzschildRadius_hubbleMass_eq_omega_mul_hubbleRadius
    (pc : PhysicalConstants) {H : ℝ} (hH : 0 < H) (ρ : ℝ) :
    schwarzschildRadius pc (hubbleEnclosedMass pc H ρ) =
      densityParam pc H ρ * hubbleRadius pc H := by
  unfold schwarzschildRadius hubbleEnclosedMass sphereVolume hubbleRadius densityParam
    criticalDensity
  have hG := pc.hG.ne'
  have hc := pc.hc.ne'
  have hpi := Real.pi_pos.ne'
  have hH' := hH.ne'
  field_simp [hG, hc, hpi, hH']
  ring

/-- **Exact ratio `r_s(M_H) / R_H = Ω`:** dividing by `R_H > 0` gives the dimensionless density
parameter directly. -/
theorem schwarzschildRadius_hubbleMass_div_hubbleRadius
    (pc : PhysicalConstants) {H : ℝ} (hH : 0 < H) (ρ : ℝ) :
    schwarzschildRadius pc (hubbleEnclosedMass pc H ρ) / hubbleRadius pc H =
      densityParam pc H ρ := by
  rw [schwarzschildRadius_hubbleMass_eq_omega_mul_hubbleRadius pc hH ρ]
  have hr : hubbleRadius pc H ≠ 0 := (hubbleRadius_pos pc hH).ne'
  field_simp [hr]

/-- **Exact equivalence (`r_s(M_H) = c / H ↔ Ω = 1 ↔ spatially flat Friedmann equation`):**
For any `H > 0` and mass-energy density `ρ`, the following four statements are algebraically
equivalent:
1. `schwarzschildRadius pc (hubbleEnclosedMass pc H ρ) = c / H` (`r_s = R_H`);
2. `densityParam pc H ρ = 1` (`Ω = 1`);
3. `ρ = criticalDensity pc H` (`ρ = ρ_c`);
4. `H² = (8 π G / 3) ρ` (spatially flat `k = 0` Friedmann first equation). -/
theorem schwarzschildRadius_hubbleMass_eq_hubbleRadius_iff
    (pc : PhysicalConstants) {H : ℝ} (hH : 0 < H) (ρ : ℝ) :
    (schwarzschildRadius pc (hubbleEnclosedMass pc H ρ) = pc.c / H ↔
      densityParam pc H ρ = 1) ∧
    (densityParam pc H ρ = 1 ↔ ρ = criticalDensity pc H) ∧
    (ρ = criticalDensity pc H ↔ H ^ 2 = (8 * Real.pi * pc.G / 3) * ρ) := by
  have hr_pos : 0 < hubbleRadius pc H := hubbleRadius_pos pc hH
  have hρc_pos : 0 < criticalDensity pc H := criticalDensity_pos pc hH
  have h1 : schwarzschildRadius pc (hubbleEnclosedMass pc H ρ) = pc.c / H ↔
      densityParam pc H ρ = 1 := by
    change schwarzschildRadius pc (hubbleEnclosedMass pc H ρ) = hubbleRadius pc H ↔ _
    rw [schwarzschildRadius_hubbleMass_eq_omega_mul_hubbleRadius pc hH ρ]
    constructor
    · intro h
      have hmul : densityParam pc H ρ * hubbleRadius pc H = 1 * hubbleRadius pc H := by
        simpa using h
      exact mul_right_cancel₀ hr_pos.ne' hmul
    · intro h
      rw [h, one_mul]
  have h2 : densityParam pc H ρ = 1 ↔ ρ = criticalDensity pc H := by
    unfold densityParam
    exact div_eq_one_iff_eq hρc_pos.ne'
  have h3 : ρ = criticalDensity pc H ↔ H ^ 2 = (8 * Real.pi * pc.G / 3) * ρ := by
    unfold criticalDensity
    have hG := pc.hG.ne'
    have hpi := Real.pi_pos.ne'
    constructor
    · intro h
      rw [h]
      field_simp [hG, hpi]
    · intro h
      have h' : 3 * H ^ 2 = 8 * Real.pi * pc.G * ρ := by linarith
      field_simp [hG, hpi]
      linarith
  exact ⟨h1, h2, h3⟩

/-- **Misner–Sharp mass and apparent-horizon bit saturation at `Ω = 1`:**
For any spatially flat `FLRWHistory` `U` satisfying `H(t)² = (8 π G / 3) ρ(t)` (total effective
energy density including `Λ`, so `Ω = 1`):
1. The enclosed Hubble mass equals the exact Misner–Sharp mass `c³ / (2 G H(t))`.
2. Its formal Schwarzschild radius equals `Cosmology.apparentRadius U t = c / H(t)`.
3. Its formal horizon area equals `Cosmology.apparentArea U t`.
4. Its Bekenstein–Hawking bit count equals `Cosmology.apparentBits U t =
   areaBitBudget pc (Cosmology.apparentArea U t)`.

**CONJECTURE (physical reading):** Identifying our spatially flat cosmic apparent horizon with a
saturated condensate record surface (analogous to living on a black-hole horizon) is a conjecture,
not implied by this algebraic identity of flat FLRW kinematics. -/
theorem friedmann_omega_one_matches_apparentHorizon
    (pc : PhysicalConstants) (U : FLRWHistory pc) (t : ℝ)
    (hFlat : (U.H t) ^ 2 = (8 * Real.pi * pc.G / 3) * U.ρ t) :
    let M_H := hubbleEnclosedMass pc (U.H t) (U.ρ t)
    M_H = pc.c ^ 3 / (2 * pc.G * U.H t) ∧
    schwarzschildRadius pc M_H = apparentRadius U t ∧
    horizonArea pc M_H = apparentArea U t ∧
    bhBits pc M_H = apparentBits U t ∧
    apparentBits U t = areaBitBudget pc (apparentArea U t) := by
  dsimp only
  have hH_pos : 0 < U.H t := U.hH_pos t
  have hiff := schwarzschildRadius_hubbleMass_eq_hubbleRadius_iff pc hH_pos (U.ρ t)
  have hρc : U.ρ t = criticalDensity pc (U.H t) := hiff.2.2.mpr hFlat
  have hOm : densityParam pc (U.H t) (U.ρ t) = 1 := hiff.2.1.mpr hρc
  have hrs : schwarzschildRadius pc (hubbleEnclosedMass pc (U.H t) (U.ρ t)) = apparentRadius U t :=
    hiff.1.mpr hOm
  have hMass : hubbleEnclosedMass pc (U.H t) (U.ρ t) = pc.c ^ 3 / (2 * pc.G * U.H t) := by
    unfold hubbleEnclosedMass sphereVolume hubbleRadius
    rw [hρc]
    unfold criticalDensity
    have hG := pc.hG.ne'
    have hc := pc.hc.ne'
    have hpi := Real.pi_pos.ne'
    have hH' := hH_pos.ne'
    field_simp [hG, hc, hpi, hH']
    ring
  have hArea : horizonArea pc (hubbleEnclosedMass pc (U.H t) (U.ρ t)) = apparentArea U t := by
    unfold horizonArea apparentArea
    rw [hrs]
  have hBits : bhBits pc (hubbleEnclosedMass pc (U.H t) (U.ρ t)) = apparentBits U t := by
    rw [bhBits_eq_recordCap, hArea]
    unfold apparentBits
    rw [recordCap_blackHole]
  have hAppBudget : apparentBits U t = areaBitBudget pc (apparentArea U t) := by
    rw [areaBitBudget_eq_eta_div_log2]
    rfl
  exact ⟨hMass, hrs, hArea, hBits, hAppBudget⟩

/-- **What `r_s = c / H` does NOT show (general-sphere quadratic scaling):**
For an arbitrary Euclidean sphere of radius `R > 0` filled with homogeneous density `ρ = Ω ρ_c`,
`r_s(M(R)) / R = Ω * (R / R_H)²`.
- At `R = R_H` and matter-only `Ω_m < 1` (Planck 2018: `Ω_m ≈ 0.315`), `r_s < R_H`.
- For any larger sphere `R > R_H / √Ω` (such as the observable particle horizon `~ 46.5 Gly`),
  `r_s(M(R)) > R` even for matter alone — showing that `r_s(M_H) = R_H` is specifically the
  flat-FLRW apparent-horizon Misner–Sharp condition, not proof of a static Schwarzschild interior
  or boundary. -/
theorem schwarzschildRatio_general_sphere
    (pc : PhysicalConstants) {H R : ℝ} (hH : 0 < H) (hR : 0 < R) (ρ : ℝ) :
    schwarzschildRadius pc (sphereVolume R * ρ) / R =
      densityParam pc H ρ * (R / hubbleRadius pc H) ^ 2 := by
  unfold schwarzschildRadius sphereVolume densityParam criticalDensity hubbleRadius
  have hG := pc.hG.ne'
  have hc := pc.hc.ne'
  have hpi := Real.pi_pos.ne'
  have hH' := hH.ne'
  have hR' := hR.ne'
  field_simp [hG, hc, hpi, hH', hR']
  ring

end HubbleSchwarzschildCheck

end

end Unification.CondensateSurface

/-! ### Foundation Axiom Audit -/

#print axioms Unification.CondensateSurface.areaBitBudget_eq_eta_div_log2
#print axioms Unification.CondensateSurface.areaBitBudget_eq_area_div_four_planckArea_log2
#print axioms Unification.CondensateSurface.fullRankCut_pinch_isDiagonal
#print axioms Unification.CondensateSurface.fullRankCut_blockDiagonal_eq_center
#print axioms Unification.CondensateSurface.fullRankCut_erases_all_coherence
#print axioms Unification.CondensateSurface.exists_recordSurface_area
#print axioms Unification.CondensateSurface.recordSurface_maximal_landauer_heat_per_area
#print axioms Unification.CondensateSurface.schwarzschild_saturates_recordSurface_budget
#print axioms Unification.CondensateSurface.condenses_iff_thresholdRegister_crosses
#print axioms Unification.CondensateSurface.condensation_phase_dichotomy
#print axioms Unification.CondensateSurface.phaseCostRatio_jump_at_threshold
#print axioms Unification.CondensateSurface.unit_tripod_condensation_jump
#print axioms Unification.CondensateSurface.condensedCount_split_added
#print axioms Unification.CondensateSurface.condensedCount_mono_threshold
#print axioms Unification.CondensateSurface.transition_band_switches_branching_to_condensed
#print axioms Unification.CondensateSurface.fully_branching_at_low_threshold
#print axioms Unification.CondensateSurface.fully_condensed_at_top_threshold
#print axioms Unification.CondensateSurface.schwarzschildRadius_hubbleMass_eq_omega_mul_hubbleRadius
#print axioms Unification.CondensateSurface.schwarzschildRadius_hubbleMass_eq_hubbleRadius_iff
#print axioms Unification.CondensateSurface.friedmann_omega_one_matches_apparentHorizon
#print axioms Unification.CondensateSurface.schwarzschildRatio_general_sphere
