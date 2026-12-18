import Unification.Spine.Resolution
import Unification.BitFromIt.TimeRoot
import Unification.BitFromIt.DimensionLadder
import Unification.MeanDimensionSampling
import Unification.PhaseSlipClock
import Unification.Physlib.NewtonianGravity
import Unification.GravityRecord
import Unification.HorizonCoherence
import Unification.MRIEcho
import Unification.TimeRecordWeights
import Unification.ShearClockGenerator
import Unification.PrimeTicks
import Unification.Chain
import Unification.Quantum
import Unification.InfiniteWhole
import Unification.Metatime
import Unification.Collapse
import Unification.BlackHole
import Unification.PhaseCascade
import Unification.KerrNewman
import Unification.PageCurve
import Unification.Cosmology
import Unification.Primes
import Unification.Correspondence
import Unification.Synchrony
import Unification.SteadyRegistrar
import Unification.OmegaUpper
import Unification.LoopsDetermine
import Unification.Premises
import Unification.FeedbackBound
import Unification.GibbsClausius
import Unification.RecordPrice
import Unification.RecordRequiresErasure
import Unification.MeasurementAsErasure
import Unification.StosszahlFromErasure
import Unification.CausalTime
import Unification.Physlib.Bridges
import Unification.Physlib.Relativity
import Unification.PolyaReturns
import Unification.OneInterface
import Unification.ResetFromCollisions
import Unification.InterlockChains
import Unification.OrbitStability
import Unification.TsirelsonBridge
import Unification.Anchors.AreaTheoremGW150914
import Unification.Anchors.BellCHSH
import Unification.Anchors.InverseSquareLaw
import Unification.Anchors.LandauerErasure
import Unification.Anchors.PathDependentTime
import Unification.Anchors.SzilardEngine
import Unification.CosmologicalDelta
import Unification.RegistrationAssistedTransport
import Unification.NestedPulse
import Unification.StationaryWholeClock
import Unification.ReversibleSurvival
import Unification.PhysicsSpine
import Unification.PrimeBathArrow
import Unification.RecordMultiplicity
import Unification.ThresholdRecord
import Unification.NearThreshold
import Unification.ReceiverOnset
import Games.Replicator
import Unification.Anthro.Price
import Unification.BitFromIt.InformationVsIdea

/-!
# The Canonical Spine Capstone (`Unification.Spine.emergent_spacetime`)

This module is the **single canonical entry point** of the `nine-fourths` Lean 4 + Mathlib
library. Its headline theorem, `Unification.Spine.emergent_spacetime`, states the full seven-item
spine in one seven-way conjunction over `SpinePremises`:

1. **Bulk (`BulkClause`):** a high-dimensional reversible whole with no global central clock and
   no finite separated-product record (`Simultaneity`, `Physlib.Bridges`, `Whole.CutsVsWhole`,
   `QuantumClassical`, `InfiniteWhole`, `OmegaUpper`, `StationaryWholeClock`, `ReversibleSurvival`).
2. **Fixed sector (`FixedSectorClause`):** clock-shift invariants are precisely functions of closed
   loop products, loop traces determine semisimple wholes up to conjugacy, and Lax/unitary dynamics
   conserve all Casimirs (`Clocks`, `QuantumClassical`, `Quantum`, `LoopsDetermine`).
3. **Mobile sector (`MobileSectorClause`):** finite cuts of forward/injective/reversible wholes
   generate an update-sensitive thermodynamic arrow, capacity overflow forces compressing codes
   bounded in steering work by mutual information, and the registered past leaves *which* merge
   occurs undetermined (`TimeFromReversibleWhole`, `Premises`, `FeedbackBound`).
4. **Records (`RecordsClause`):** Clausius for finite Gibbs relaxation and detailed-balance
   protocols, Landauer heat from the Second Law and finite memory, clean-record erasure and
   absence of native blanks, quantum measurement as unitary dilation plus partial-trace pinching,
   marginal-cut correlation discard discharging `StosszahlansatzBridge`, classical entropy
   grouping, and Planck-grain volume collisions (`GibbsClausius`, `RecordPrice`,
   `RecordRequiresErasure`, `MeasurementAsErasure`, `StosszahlFromErasure`, `PhysicsSpine`).
5. **Emergent spacetime (`EmergentSpacetimeClause`):** atemporal causal partial orders and
   relativity of simultaneity across linear extensions, Lorentzian light-cone preservation and
   Einstein 1905 boost uniqueness bridged to Physlib's `LorentzGroup`, Malament's timelike-curve
   topology premise, unique spatial dimension `d = 3` (discharging local-CLT return asymptotics via
   `PolyaReturns` and finite-variance collision reset via `ResetFromCollisions`), Unruh temperature
   and Einstein's field equation from canonical Second-Law horizon ledgers (`MeasuredSpacetime`),
   and the `d = 3` viscous-arrow ordered horizon-area chain discharging `IsUniformExcess`, K41
   balance, `hp`, `CleanOverwriteHypothesis`, and `StosszahlansatzBridge` (`OneInterface`,
   `PolyaReturns`, `InterlockChains`).
6. **Matches observation (`ObservationMatchClause`):** Busch Born rule and Tsirelson / Bell-CHSH
   Schmidt-rank certification, Schwarzschild/Kerr–Newman thermodynamics and LIGO GW150914 /
   GW250114 area-law comparisons, optical-clock path-dependent proper time, short-range
   torsion-balance `d = 4` exclusion, First Friedmann equation with emergent `Λ`, exact horizon
   vacuum density and CKN `2/9` Reynolds ratio, cosmic-web `1/2` fraction, Landauer 2014 and
   Szilard 2010 experimental anchors, K41 `-1/3` and `3/4` cascade laws from a self-similar
   single-bath interface, and unimodal ENAQT / Kramers / Marcus / kinetic-proofreading turnovers
   (`Physlib.Bridges`, `TsirelsonBridge`, `Anchors.*`, `BlackHole`, `KerrNewman`, `Cosmology`,
   `Foundations`, `InterlockChains`, `CosmologicalDelta`, `OneInterface`,
   `RegistrationAssistedTransport`).
7. **Per-pulse laws (`PerPulseLawsClause`):** nested multi-band oscillator hierarchies maximize
   contraction precisely at `JointPulse`, squeeze relative phases to a 1D neutral kernel, advance
   cut time and dissipate Landauer heat per pulse with minimal period fixed by the slowest band,
   and Page–Wootters stationary conditioning yields zero-cost unread relational evolution versus
   paid registered clock readings (`NestedPulse`, `StationaryWholeClock`).

Every premise already proved elsewhere in the repository (`RecordPrice`, `GibbsClausius`,
`Unruh`, `PolyaReturns`, `K41FromLedger`, `OneInterface`, `StosszahlFromErasure`,
`ResetFromCollisions`, `OmegaUpper`, `Chain.horizonRegistrar`) is **discharged inside the proof**
rather than assumed in `SpinePremises`. Every remaining field of `SpinePremises` is labelled as
**Physics input**, **Measurement**, **Conjecture** (one physical identification), or a
mathematical statement not yet proved in this library (open, or proved elsewhere but not yet
formalized).

The legacy `Chain` / `LaterBridges` conjunction bundles (`laterBridges_bundle`, `spine_bundle`,
`spine_zeitlin_bundle`, `spine_of_coherent_bundle` and their deprecated aliases) are retained
below under their public names for downstream compatibility. See `survey/SPINE_ENTRY_AUDIT.md`
for the full audit of spine/chain modules and discharged premises.
-/

namespace Unification.Spine

open Filter Topology Set
open scoped BigOperators ComplexOrder Matrix TensorProduct

noncomputable section

/-! ## Section 1: Discharged Premise Helpers -/

/-- **Discharged `CleanOverwriteHypothesis`:** constructed directly from `Chain.idealBitCycle`
at the Landauer floor (`1` bit, `k_B T ln 2` heat), so `SpinePremises` does not assume
`RecordMaintenanceCost.CleanOverwriteHypothesis`. -/
def canonicalCleanOverwrite (bath : Landauer.ThermalBath) :
    RecordMaintenanceCost.CleanOverwriteHypothesis bath where
  bitsPerRewrite := 1
  one_le_bits := le_rfl
  heatPerRewrite := (Chain.idealBitCycle bath).totalHeat
  landauer_cost := by
    have h := (Chain.idealBitCycle bath).totalHeat_ge_landauer
    simpa [mul_one] using h

/-- The bit count of `canonicalCleanOverwrite` is `1`. -/
@[simp] theorem canonicalCleanOverwrite_bits (bath : Landauer.ThermalBath) :
    (canonicalCleanOverwrite bath).bitsPerRewrite = 1 := rfl

/-- **Discharged thermal-bath registrar:** constructed directly from `Chain.idealBitCycle` at any
thermal bath `bath`, with `kT = bath.kT`. Used to discharge `flrwReg` and `flrwTemp` in
`SpinePremises`. -/
def canonicalBathRegistrar (bath : Landauer.ThermalBath) : Registration.Registrar Unit :=
  ({ bath := bath, cycle := fun _ => Chain.idealBitCycle bath } :
    Landauer.MemoryRegistrarModel Unit).toRegistrar

/-- `canonicalBathRegistrar` matches the thermal bath temperature identically. -/
@[simp] theorem canonicalBathRegistrar_kT (bath : Landauer.ThermalBath) :
    (canonicalBathRegistrar bath).kT = bath.kT := rfl

/-! ## Section 2: `SpinePremises` — Remaining Unproved Inputs Only -/

/-- The exact collection of premises that remain unproved in `lean/mathlib` after discharging
every premise already proved elsewhere in the library (`RecordPrice`, `GibbsClausius`, `Unruh`,
`PolyaReturns`, `K41FromLedger`, `OneInterface`, `StosszahlFromErasure`, `ResetFromCollisions`,
`OmegaUpper`, `Chain.horizonRegistrar`).

Each field states what it represents and classifies itself as:
- **Physics input** (established physical principle or domain modelling structure),
- **Measurement** (published experimental interval / bound entered as a hypothesis),
- **Conjecture** (a physical identification not yet derived), or
- **Mathematical statement not proved here** (open, or proved in the literature but not yet
  formalized in Lean / Mathlib; each field says which). -/
structure SpinePremises where
  -- ### Physics inputs
  /-- **Physics input:** fundamental physical constants `(G, c, ħ, k_B > 0)` (SI / CODATA). -/
  pc : BlackHole.PhysicalConstants
  /-- **Physics input:** positive Schwarzschild horizon mass `M_bh > 0`. -/
  M_bh : ℝ
  /-- **Physics input:** positivity of `M_bh`. -/
  hM_bh : 0 < M_bh
  /-- **Physics input:** candidate spatial record dimension `d ≥ 1` (not fixed to `3` in advance;
  `emergent_spacetime` proves `spatialDim = 3`). -/
  spatialDim : ℕ
  /-- **Physics input:** positivity of `spatialDim` (`1 ≤ spatialDim`). -/
  hSpatialDim : 1 ≤ spatialDim
  /-- **Physics input:** manifold / point carrier for a local coordinate spacetime region. -/
  Spacetime : Type
  /-- **Physics input:** local `(d + 1)`-dimensional coordinate spacetime region with normal charts
  and conserved stress-energy (`Unification.Geometry.Region`). -/
  spacetimeRegion : Geometry.Region Spacetime (spatialDim + 1)
  /-- **Physics input:** resolution-parameterised local measurer field on `spacetimeRegion`
  (Unruh temperature `ħ c / (2π ℓ)` is derived, and the Second-Law horizon registrar is
  discharged canonically via `Chain.horizonRegistrar`). -/
  measurerField : MeasuredSpacetime.MeasurerField spacetimeRegion
  /-- **Physics input:** local Rindler horizon Clausius balance in canonical Second-Law
  registration notation (`Jacobson 1995`, `MeasuredSpacetime.registrationLedger`). -/
  ledgersBalance : ∀ x,
    MeasuredSpacetime.registrationLedger (measurerField.measurer x)
      (Chain.horizonRegistrar measurerField.toPencils x)
  /-- **Physics input:** weak-field Gauss/Poisson limit of the balanced measurer ledger
  (`LedgerOrbit.WeakFieldLimit`). -/
  weakField : LedgerOrbit.WeakFieldLimit spatialDim spacetimeRegion measurerField
  /-- **Physics input:** orbital angular momentum `L > 0` for weak-field record stability. -/
  orbL : ℝ
  /-- **Physics input:** positivity of `orbL`. -/
  hOrbL : 0 < orbL
  /-- **Physics input:** test-record mass `m > 0` for weak-field radial dynamics. -/
  orbMass : ℝ
  /-- **Physics input:** positivity of `orbMass`. -/
  hOrbMass : 0 < orbMass
  /-- **Physics input:** initial radial position spread `δ₀ > 0`. -/
  orbDelta0 : ℝ
  /-- **Physics input:** positivity of `orbDelta0`. -/
  hOrbDelta0 : 0 < orbDelta0
  /-- **Physics input:** initial radial velocity spread `Δv > 0`. -/
  orbDeltaV : ℝ
  /-- **Physics input:** positivity of `orbDeltaV`. -/
  hOrbDeltaV : 0 < orbDeltaV
  /-- **Physics input:** cut radial resolution width `ε > 0`. -/
  orbEps : ℝ
  /-- **Physics input:** positivity of `orbEps`. -/
  hOrbEps : 0 < orbEps
  /-- **Physics input:** discrete maintenance step duration `dt > 0`. -/
  orbDt : ℝ
  /-- **Physics input:** positivity of `orbDt`. -/
  hOrbDt : 0 < orbDt
  /-- **Physics input:** existence of a circular equilibrium of `weakField.potential` at which
  simple-random-walk record-maintenance heat stays bounded (local-CLT asymptotics `hp`,
  `CleanOverwriteHypothesis`, and horizon registrars are all discharged inside the proof). -/
  maintainsOrbit :
    ∃ r₀ : ℝ, 0 < r₀ ∧ deriv (LedgerOrbit.effectivePotential orbL weakField.potential) r₀ = 0 ∧
      BddAbove (Set.range (RecordMaintenanceCost.maintenanceHeat
        (BlackHole.hawkingBath pc M_bh hM_bh) (PolyaReturns.srwReturnProb spatialDim) 1 r₀
        (deriv (deriv (LedgerOrbit.effectivePotential orbL weakField.potential)) r₀)
        orbMass orbDelta0 orbDeltaV orbEps orbDt))
  /-- **Physics input:** common thermal bath coupled to the shell cascade. -/
  cascadeBath : Landauer.ThermalBath
  /-- **Physics input:** zero-storage dyadic shell cascade with quadratic inter-shell coupling
  and viscous reset at the resolving cutoff (`BitPriceUniform.SingleBathCutoffCascade`). -/
  cascade : BitPriceUniform.SingleBathCutoffCascade cascadeBath
  /-- **Physics input:** single self-similar registration interface template across all shells and
  the resolving cutoff (discharging `IsUniformExcess`, `eBit`, and K41 dimensional analysis via
  `OneInterface.selfSimilarCutoff_implies_uniformExcessCutoff`). -/
  selfSimilar : OneInterface.SelfSimilarCutoffInterface cascade
  /-- **Physics input:** Reynolds number exceeding the parameter-free Schwarzschild interlock
  threshold (`Interlock.horizonInterlockThreshold pc M_bh < cascade.reynolds`). -/
  hRe_gt : Interlock.horizonInterlockThreshold pc M_bh < cascade.reynolds
  /-- **Physics input:** number of recorded scalar-product channels `m` of the resolved flow cut. -/
  flowChannels : ℕ
  /-- **Physics input:** `d`-dimensional resolved flow self-update recorder (at `d = 3`, a
  `Whole.SelfUpdateRecorder` agreeing with `Whole.resolvedVertex` on a nonempty open set; no
  `H1.record_resolves_kolmogorov` hypothesis is assumed). -/
  flowRec : Interlock.DimFlowRecorder spatialDim ⌊cascade.cutoffRatio⌋₊ flowChannels
  /-- **Physics input:** first finite component state space for the reversible marginal cut. -/
  MargA : Type
  /-- **Physics input:** finiteness of `MargA`. -/
  [instFintypeMargA : Fintype MargA]
  /-- **Physics input:** second finite component state space for the reversible marginal cut. -/
  MargB : Type
  /-- **Physics input:** finiteness of `MargB`. -/
  [instFintypeMargB : Fintype MargB]
  /-- **Physics input:** finite physical memory cell type of the horizon-exporting registrar. -/
  HorCell : Type
  /-- **Physics input:** decidable equality on `HorCell`. -/
  [instDecEqHorCell : DecidableEq HorCell]
  /-- **Physics input:** finiteness of `HorCell`. -/
  [instFintypeHorCell : Fintype HorCell]
  /-- **Physics input:** reversible two-component microscopic bijection `T : (A × B) ≃ (A × B)`
  (discharging `StosszahlansatzBridge` via `StosszahlFromErasure`). -/
  marginalStep : (MargA × MargB) ≃ (MargA × MargB)
  /-- **Physics input:** initial marginal distribution on `MargA`. -/
  pA : Landauer.ProbDist MargA
  /-- **Physics input:** initial marginal distribution on `MargB`. -/
  pB : Landauer.ProbDist MargB
  /-- **Physics input:** the reversible marginal cut discards at least `flowChannels` correlation
  bits per tick (`StosszahlFromErasure.coarseEntropyIncreaseBits`). -/
  hDiscard : (flowChannels : ℝ) ≤ StosszahlFromErasure.coarseEntropyIncreaseBits marginalStep pA pB
  /-- **Physics input:** spacetime dimension of the bounding local Rindler horizon. -/
  horDim : ℕ
  /-- **Physics input:** bounding local Rindler horizon measurer receiving exported cut heat. -/
  horMeasurer : MeasuredSpacetime.Measurer horDim
  /-- **Physics input:** Clausius balance of the bounding local Rindler horizon
  (`MeasuredSpacetime.LedgerBalances horMeasurer`). -/
  horBalanced : MeasuredSpacetime.LedgerBalances horMeasurer
  /-- **Physics input:** null generator of the bounding local Rindler horizon. -/
  horNull : Fin horDim → ℝ
  /-- **Physics input:** nullity of `horNull`. -/
  hHorNull : Jacobson.IsNull horNull
  /-- **Physics input:** Bekenstein–Hawking / Jacobson entropy density identification
  `horMeasurer.η = BlackHole.jacobsonEta pc`. -/
  hHorEta : horMeasurer.η = BlackHole.jacobsonEta pc
  /-- **Physics input:** finite-memory registrar run executing the marginal-cut erasure in the
  horizon's thermal bath (`RecordPrice.FiniteRegistrarRun`). -/
  stepRun : RecordPrice.FiniteRegistrarRun HorCell horMeasurer.bath
  /-- **Physics input:** the registrar run erases at least the discarded mutual-information bits
  per tick (`StosszahlFromErasure.mutualInfoBits`). -/
  hErase :
    StosszahlFromErasure.mutualInfoBits ((pA.prod pB).mapEquiv marginalStep) ≤ stepRun.erasedBits
  /-- **Conjecture (physical identification):** cut-to-horizon heat export (from
  `ErasureIntoGeometry`: `stepRun.totalHeat ≤ horMeasurer.deltaQ horNull`). -/
  hExport : stepRun.totalHeat ≤ horMeasurer.deltaQ horNull
  /-- **Physics input:** conserved FLRW cosmological history (`Cosmology.ConservedFLRW pc`). -/
  flrw : Cosmology.ConservedFLRW pc
  /-- **Physics input:** Cai–Kim apparent-horizon Clausius registration balance at every epoch
  against the canonical Second-Law registrar at `Cosmology.apparentBath` (discharging `flrwReg`
  and `flrwTemp`). -/
  flrwBalance : ∀ t : ℝ,
    Cosmology.apparentHeatFlux flrw.toFLRWHistory t =
      (canonicalBathRegistrar (Cosmology.apparentBath flrw.toFLRWHistory t)).minHeat
        (deriv (Cosmology.apparentBits flrw.toFLRWHistory) t)
  /-- **Physics input:** probability measure on real `3 × 3` symmetric tidal tensors (`Sym3`) for
  the cosmic-web alphabet (`CosmologicalDelta`). -/
  cosmicWebMeasure : MeasureTheory.Measure Unification.CosmicWebAlphabet.Sym3
  /-- **Physics input:** normalization of `cosmicWebMeasure` as a probability measure. -/
  [instCosmicWebProb : MeasureTheory.IsProbabilityMeasure cosmicWebMeasure]
  /-- **Physics input:** sign-inversion symmetry of `cosmicWebMeasure`. -/
  cosmicWebNeg :
    MeasureTheory.Measure.map
      (Neg.neg : Unification.CosmicWebAlphabet.Sym3 → Unification.CosmicWebAlphabet.Sym3)
      cosmicWebMeasure = cosmicWebMeasure
  /-- **Physics input:** zero measure on the singular (zero-eigenvalue) set of `Sym3`. -/
  cosmicWebSing : cosmicWebMeasure Unification.CosmicWebAlphabet.singularSet = 0
  -- ### Measurements (published experimental intervals / bounds)
  /-- **Measurement:** GW150914 primary progenitor mass in solar masses (`[32, 41]`, Abbott et al.
  2016, PRL 116, 061102). -/
  gwM1 : ℝ
  /-- **Measurement:** lower bound `32 ≤ gwM1`. -/
  hGwM1Lo : (Anchors.AreaTheoremGW150914.m1Lo : ℝ) ≤ gwM1
  /-- **Measurement:** upper bound `gwM1 ≤ 41`. -/
  hGwM1Hi : gwM1 ≤ (Anchors.AreaTheoremGW150914.m1Hi : ℝ)
  /-- **Measurement:** GW150914 secondary progenitor mass in solar masses (`[25, 33]`, Abbott et al.
  2016, PRL 116, 061102). -/
  gwM2 : ℝ
  /-- **Measurement:** lower bound `25 ≤ gwM2`. -/
  hGwM2Lo : (Anchors.AreaTheoremGW150914.m2Lo : ℝ) ≤ gwM2
  /-- **Measurement:** upper bound `gwM2 ≤ 33`. -/
  hGwM2Hi : gwM2 ≤ (Anchors.AreaTheoremGW150914.m2Hi : ℝ)
  /-- **Measurement:** GW150914 remnant mass in solar masses (`≥ 58`, Abbott et al. 2016, PRL 116,
  061102). -/
  gwMf : ℝ
  /-- **Measurement:** lower bound `58 ≤ gwMf`. -/
  hGwMfLo : (Anchors.AreaTheoremGW150914.mfLo : ℝ) ≤ gwMf
  /-- **Measurement:** GW150914 primary progenitor dimensionless spin in `[0, 1]`. -/
  gwChi1 : ℝ
  /-- **Measurement:** `0 ≤ gwChi1`. -/
  hGwChi1Lo : 0 ≤ gwChi1
  /-- **Measurement:** `gwChi1 ≤ 1`. -/
  hGwChi1Hi : gwChi1 ≤ 1
  /-- **Measurement:** GW150914 secondary progenitor dimensionless spin in `[0, 1]`. -/
  gwChi2 : ℝ
  /-- **Measurement:** `0 ≤ gwChi2`. -/
  hGwChi2Lo : 0 ≤ gwChi2
  /-- **Measurement:** `gwChi2 ≤ 1`. -/
  hGwChi2Hi : gwChi2 ≤ 1
  /-- **Measurement:** GW150914 remnant dimensionless spin in `[0.60, 0.72]` (Abbott et al. 2016,
  PRL 116, 241102). -/
  gwChif : ℝ
  /-- **Measurement:** lower bound `0.60 ≤ gwChif`. -/
  hGwChifLo : (Anchors.AreaTheoremGW150914.chiFLo : ℝ) ≤ gwChif
  /-- **Measurement:** upper bound `gwChif ≤ 0.72`. -/
  hGwChifHi : gwChif ≤ (Anchors.AreaTheoremGW150914.chiFHi : ℝ)
  /-- **Measurement:** GW250114 progenitor mass at or above the reported lower bound `30.9 M⊙`
  (Abac et al. 2025, PRL 135). -/
  gw250114M : ℝ
  /-- **Measurement:** lower bound `30.9 ≤ gw250114M`. -/
  hGw250114M : (30.9 : ℝ) ≤ gw250114M
  /-- **Measurement:** reported loophole-free Bell CHSH value `S ≥ 2.0714` (2015 NV-centre &
  2023 superconducting-circuit experiments). -/
  bellS : ℝ
  /-- **Measurement:** lower bound `2.0714 ≤ bellS`. -/
  hBellS : (Anchors.BellCHSH.circuitLo : ℝ) ≤ bellS
  /-- **Measurement:** optical-clock moving-clock rms speed `0 < v < 10` m/s (Chou et al. 2010,
  Science 329, 1630–1633, Fig. 2 inset). -/
  opticalClockV : ℚ
  /-- **Measurement:** `0 < opticalClockV ∧ opticalClockV < 10`. -/
  hOpticalClockV : 0 < opticalClockV ∧ opticalClockV < 10
  /-- **Measurement:** torsion-balance inverse-square coupling constant `k₃ > 0` over
  `[52 μm, 3.0 mm]` (Lee et al. 2020, PRL 124, 101101). -/
  torsionK3 : ℝ
  /-- **Measurement:** positivity of `torsionK3`. -/
  hTorsionK3 : 0 < torsionK3
  /-- **Measurement:** assumed fractional deviation ceiling `ε < 737 / 763` on the torsion-balance
  window. -/
  torsionEps : ℝ
  /-- **Measurement:** `torsionEps < 737 / 763`. -/
  hTorsionEps : torsionEps < (Anchors.InverseSquareLaw.deviationFloor : ℝ)
  /-- **Measurement:** measured force profile `F(r)` compared against `k₃ / r²` at the window
  endpoints `52 μm` and `3.0 mm`. -/
  torsionF : ℝ → ℝ
  /-- **Measurement:** fractional-deviation bound at `52 μm`. -/
  hTorsionFitLo :
    |torsionF (Anchors.InverseSquareLaw.rMinMicron : ℝ) -
        torsionK3 / (Anchors.InverseSquareLaw.rMinMicron : ℝ) ^ 2| ≤
      torsionEps * (torsionK3 / (Anchors.InverseSquareLaw.rMinMicron : ℝ) ^ 2)
  /-- **Measurement:** fractional-deviation bound at `3.0 mm`. -/
  hTorsionFitHi :
    |torsionF (Anchors.InverseSquareLaw.rMaxMicron : ℝ) -
        torsionK3 / (Anchors.InverseSquareLaw.rMaxMicron : ℝ) ^ 2| ≤
      torsionEps * (torsionK3 / (Anchors.InverseSquareLaw.rMaxMicron : ℝ) ^ 2)
  /-- **Measurement:** thermal bath for the 2014 feedback-trap Landauer erasure comparison
  (PRL 113, 190601). -/
  landauerBath : Landauer.ThermalBath
  /-- **Measurement:** uniform-bit erasure process bounded above by the reported `0.74 k_B T`
  ceiling. -/
  landauerProc : Landauer.ThermodynamicProcess (Ω := Bool) landauerBath
  /-- **Measurement:** target deterministic blank state of `landauerProc`. -/
  landauerBlank : Bool
  /-- **Measurement:** uniform initial bit distribution for `landauerProc`. -/
  hLandauerInit : landauerProc.initial = Landauer.ProbDist.uniformBit
  /-- **Measurement:** point-mass final blank distribution for `landauerProc`. -/
  hLandauerFinal : landauerProc.final = Landauer.ProbDist.pointMass landauerBlank
  /-- **Measurement:** assumed heat ceiling `landauerProc.heat ≤ 0.74 k_B T` from the 2014
  mean-work upper endpoint. -/
  hLandauerCeil : landauerProc.heat ≤ (Anchors.LandauerErasure.erasureHi : ℝ) * landauerBath.kT
  /-- **Measurement:** thermal bath for the 2010 Szilard colloidal feedback comparison
  (Toyabe et al. 2010, Nature Physics 6, 988–992). -/
  szilardBath : Landauer.ThermalBath
  /-- **Measurement:** feedback process with error-free region readout and assumed excess ceiling
  `≤ 0.062 k_B T`. -/
  szilardProc : FeedbackBound.FeedbackProcess (X := Bool) (M := Bool) szilardBath
  /-- **Measurement:** joint distribution matching `codeReadoutJoint regionLaw id`. -/
  hSzilardJoint :
    szilardProc.joint = FeedbackBound.codeReadoutJoint Anchors.SzilardEngine.regionLaw id
  /-- **Measurement:** assumed excess ceiling `meanWorkExt + deltaF ≤ 0.062 k_B T`. -/
  hSzilardCeil :
    szilardProc.meanWorkExt + szilardProc.deltaF ≤
      (Anchors.SzilardEngine.excess : ℝ) * szilardBath.kT
  -- ### Mathematical statements not proved in this library
  /-- **Proved theorem, not yet formalized in Lean / Mathlib:** first spacetime carrier for Malament's
  (1977) timelike-curve topology theorem. -/
  MalamentM₁ : Type
  /-- **Proved theorem, not yet formalized in Lean / Mathlib:** topology on `MalamentM₁`. -/
  [instTopM₁ : TopologicalSpace MalamentM₁]
  /-- **Proved theorem, not yet formalized in Lean / Mathlib:** second spacetime carrier for Malament's
  (1977) timelike-curve topology theorem. -/
  MalamentM₂ : Type
  /-- **Proved theorem, not yet formalized in Lean / Mathlib:** topology on `MalamentM₂`. -/
  [instTopM₂ : TopologicalSpace MalamentM₂]
  /-- **Proved theorem, not yet formalized in Lean / Mathlib:** Malament (1977), *J. Math. Phys.* 18,
  1399–1404 — in past- and future-distinguishing spacetimes, a bijection preserving continuous
  timelike curves in both directions is a homeomorphism (`CausalTime.MalamentTimelikeTopologyPremise`). -/
  malament : CausalTime.MalamentTimelikeTopologyPremise MalamentM₁ MalamentM₂
  /-- **Proved theorem, not yet formalized in Lean / Mathlib:** past- and future-distinguishing
  hypothesis of `malament`. -/
  hMalamentDist : malament.pastFutureDistinguishing
  /-- **Proved externally, not in this library (upstream proof unrefereed):** matrix-multiplication bilinear rank
  lower bound `c * n^(9/4) ≤ Whole.separatedRank ℝ n` (`RootNineFourths.ExternalOmegaNineFourths`).
  The matching upper bound `ω ≤ 9/4` is proved unconditionally in `Unification.OmegaUpper`; the
  lower bound is external to `lean/mathlib` and separately bridged in `lean/omega-bridge`. -/
  omegaLower : RootNineFourths.ExternalOmegaNineFourths

attribute [instance]
  SpinePremises.instFintypeMargA
  SpinePremises.instFintypeMargB
  SpinePremises.instDecEqHorCell
  SpinePremises.instFintypeHorCell
  SpinePremises.instCosmicWebProb
  SpinePremises.instTopM₁
  SpinePremises.instTopM₂

/-! ## Section 3: Discharged Cross-Domain Composition Lemmas -/

/-- **`d = 3` selection from `SpinePremises`:** `d = 3` follows from the premise
`maintainsOrbit` (bounded record-maintenance heat on a circular orbit) through the proved
equivalence `PolyaReturns.ledger_maintenance_bounded_iff_d3_srw`; the proof also discharges `hp` via `PolyaReturns.srwEvenReturnProb_local_clt_bounds`, `regG`/`hkT` via
`Chain.horizonRegistrar`, and `CleanOverwriteHypothesis` via `canonicalCleanOverwrite`, proving
`P.spatialDim = 3`. -/
theorem spatialDim_eq_three_of_premises (P : SpinePremises) : P.spatialDim = 3 := by
  let bath := BlackHole.hawkingBath P.pc P.M_bh P.hM_bh
  let hOv := canonicalCleanOverwrite bath
  let regG := Chain.horizonRegistrar P.measurerField.toPencils
  have hkT : ∀ x, (regG x).kT = (P.measurerField.measurer x).temperature := fun x => by
    rw [Chain.horizonRegistrar_kT, Chain.horizonBath_kT, P.measurerField.measurer_temperature_eq_TU x]
  exact (PolyaReturns.ledger_maintenance_bounded_iff_d3_srw P.hSpatialDim bath hOv
    P.hOrbL P.hOrbMass P.hOrbDelta0 P.hOrbDeltaV P.hOrbEps P.hOrbDt
    P.spacetimeRegion P.measurerField regG hkT P.ledgersBalance P.weakField).mp P.maintainsOrbit

/-- **Discharged `d = 3` viscous-arrow ordered horizon-area chain from `SpinePremises`:**
simultaneously discharges:
- `hp` (via `PolyaReturns.srwEvenReturnProb_local_clt_bounds`),
- `CleanOverwriteHypothesis` (via `canonicalCleanOverwrite` / `Chain.idealBitCycle`),
- `regG` and `hkT` (via `Chain.horizonRegistrar`),
- `IsUniformExcess`, `eBit`, `hK41_rate`, `hK41_visc` (via `OneInterface.selfSimilarCutoff_implies_uniformExcessCutoff`),
- `StosszahlansatzBridge` (via `StosszahlFromErasure`), and
- `H1.record_resolves_kolmogorov` (via `Interlock.DimFlowRecorder.k41_channel_lower` at derived `d = 3`),
yielding the full four-term geometric area chain of `InterlockChains.viscous_arrow_d3_ordered_area_chain`. -/
theorem viscous_arrow_d3_area_chain_of_premises (P : SpinePremises) :
    ErasureIntoGeometry.OrderedAreaChain
      (BlackHole.horizonArea P.pc P.M_bh)
      ((Real.log 2 / 32) * P.cascade.reynolds ^ ((9 : ℝ) / 4) * BlackHole.planckArea P.pc)
      (4 * Real.log 2 * BlackHole.planckArea P.pc *
        StosszahlFromErasure.coarseEntropyIncreaseBits P.marginalStep P.pA P.pB)
      (P.horMeasurer.deltaA P.horNull) := by
  let bath := BlackHole.hawkingBath P.pc P.M_bh P.hM_bh
  let hOv := canonicalCleanOverwrite bath
  let regG := Chain.horizonRegistrar P.measurerField.toPencils
  have hkT : ∀ x, (regG x).kT = (P.measurerField.measurer x).temperature := fun x => by
    rw [Chain.horizonRegistrar_kT, Chain.horizonBath_kT, P.measurerField.measurer_temperature_eq_TU x]
  obtain ⟨hc₁, hc₂, hp⟩ := PolyaReturns.srwEvenReturnProb_local_clt_bounds P.hSpatialDim
  have hMaintEven :
      ∃ r₀ : ℝ, 0 < r₀ ∧ deriv (LedgerOrbit.effectivePotential P.orbL P.weakField.potential) r₀ = 0 ∧
        BddAbove (Set.range (RecordMaintenanceCost.maintenanceHeat bath
          (PolyaReturns.srwEvenReturnProb P.spatialDim) hOv.bitsPerRewrite r₀
          (deriv (deriv (LedgerOrbit.effectivePotential P.orbL P.weakField.potential)) r₀)
          P.orbMass P.orbDelta0 P.orbDeltaV P.orbEps P.orbDt)) := by
    rcases P.maintainsOrbit with ⟨r₀, hr₀, hcrit, hBdd⟩
    exact ⟨r₀, hr₀, hcrit,
      (PolyaReturns.bddAbove_maintenanceHeat_srwReturnProb_iff_even bath hOv
        P.hOrbMass P.hOrbDelta0 P.hOrbDeltaV P.hOrbEps P.hOrbDt).mp hBdd⟩
  let hUnif := OneInterface.selfSimilarCutoff_implies_uniformExcessCutoff P.selfSimilar
  let CL := P.cascade.toCascadeCutoffLedger_of_uniformExcess hUnif
  have hCL_re : CL.reynolds = P.cascade.reynolds := rfl
  have hCL_cut : CL.cutoffRatio = P.cascade.cutoffRatio := rfl
  exact InterlockChains.viscous_arrow_d3_ordered_area_chain
    P.hSpatialDim P.pc P.hM_bh hOv P.hOrbL P.hOrbMass hc₁ hc₂ P.hOrbDelta0 P.hOrbDeltaV P.hOrbEps
    P.hOrbDt (PolyaReturns.srwEvenReturnProb_nonneg P.spatialDim) hp
    P.spacetimeRegion P.measurerField regG hkT P.ledgersBalance P.weakField hMaintEven
    CL P.hRe_gt P.flowRec P.marginalStep P.pA P.pB P.hDiscard
    P.horMeasurer P.horBalanced P.hHorNull P.hHorEta P.stepRun P.hErase P.hExport

/-! ## Section 4: The Seven Spine Clauses and Capstone Theorem `emergent_spacetime` -/

/-- **Spine Item 1 — Bulk:** no boost-invariant global central clock in 1+1, 1+3, or `(1 + d)`
Minkowski space (`Simultaneity.no_central_clock`, `Simultaneity.not_exists_central_clock_4d`,
`Physlib.Bridges.no_lorentzGroup_invariant_clock`); matrix multiplication has no separated cut
description (`QuantumClassical.matMulLaw_carriesWhole`, `Whole.cuts_do_not_fix_whole`); the
continuum 3D symmetric triad law and infinite matrix multiplication have infinite separated border
rank (`InfiniteWhole.fullSymTriadLaw_no_finite_borderRank`, `InfiniteWhole.infMatMulLaw_borderRank_eq_top`);
unconditional `separatedOmega ℝ ≤ 9/4` (`OmegaUpper.separatedOmega_le_nine_fourths`) and, with
`P.omegaLower`, exact `separatedOmega ℝ = 9/4` with full log-rank limit
(`OmegaUpper.externalOmegaNineFourths_implies_omega_eq_nine_fourths`); genuine reversible change
at zero Landauer cost (`StationaryWholeClock.contrast_identity_vs_nontrivial_reversible_evolution`)
and Poincaré recurrence (`ReversibleSurvival.recurrence`). -/
def BulkClause (P : SpinePremises) : Prop :=
  IsEmpty Simultaneity.GlobalCentralClock ∧
  (¬ ∃ τ : Simultaneity.Event4 → ℝ,
      (∀ v : Simultaneity.Velocity, ∀ e : Simultaneity.Event4,
        τ (Simultaneity.boostX v e) = τ e) ∧
      (∀ x y z t₁ t₂ : ℝ, t₁ < t₂ → τ ![t₁, x, y, z] < τ ![t₂, x, y, z])) ∧
  (∀ (d : ℕ) [NeZero d], type_of% (Physlib.Bridges.no_lorentzGroup_invariant_clock d)) ∧
  (∀ {n : ℕ}, 2 ≤ n →
      QuantumClassical.CarriesWhole (QuantumClassical.matMulLaw n) ∧
      (¬ ∃ (P_cut Q_cut : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] (Fin (n * n) → ℝ))
          (R_cut : (Fin (n * n) → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ),
          ∀ A B, A * B = R_cut (P_cut A * Q_cut B))) ∧
  ((∀ r : ℕ, ¬ InfiniteWhole.HasBorderRankLe r InfiniteWhole.fullSymTriadLaw) ∧
    InfiniteWhole.borderRank InfiniteWhole.infMatMulLaw = ⊤) ∧
  (OmegaUpper.separatedOmega ℝ ≤ (9 : ℝ) / 4 ∧
    type_of% (OmegaUpper.externalOmegaNineFourths_implies_omega_eq_nine_fourths P.omegaLower)) ∧
  (∀ (bath : Landauer.ThermalBath) (pBool : Landauer.ProbDist Bool),
      type_of% (StationaryWholeClock.contrast_identity_vs_nontrivial_reversible_evolution
        bath pBool)) ∧
  (∀ {X : Type} [MeasurableSpace X] {μ : MeasureTheory.Measure X}
      [MeasureTheory.IsFiniteMeasure μ] {T : X → X}
      (hT : MeasureTheory.MeasurePreserving T μ μ) {U : Set X} (hU : MeasurableSet U),
      type_of% (ReversibleSurvival.recurrence hT hU))

/-- **Spine Item 2 — Fixed sector:** clock-shift invariant functions on nonzero pair data are
precisely functions of closed loop products (`Clocks.shiftInvariant_iff_factors_through_cycles`)
while individual off-diagonal entries are non-invariant
(`Clocks.exists_noninvariant_entry_of_card_ge_two`); the shift-equivariant bilinear family carries
a whole iff closed-triangle content `α ≠ 0` (`QuantumClassical.pairDataLaw_dichotomy`); polynomial
clock records are precisely linear combinations of closed-loop monomials
(`Quantum.clockRecord_iff_closedLoops`); loop records classify semisimple complex matrix wholes up
to simultaneous similarity (`LoopsDetermine.loopRecords_determine_up_to_conjugacy`); and every Lax
flow conserves its characteristic polynomial and every trace Casimir (`Quantum.lax_isospectral`,
`Quantum.lax_trace_powers`). -/
def FixedSectorClause : Prop :=
  (∀ {n : ℕ} {Obs : Type} (F : Clocks.NonzeroPairData (Fin n) ℝ → Obs),
      type_of% (Clocks.shiftInvariant_iff_factors_through_cycles F)) ∧
  (∀ {n : ℕ}, 2 ≤ n →
      ∃ i j : Fin n, i ≠ j ∧
        ¬ Clocks.ShiftInvariant (fun X : Clocks.NonzeroPairData (Fin n) ℝ => X.1 i j)) ∧
  (∀ {n : ℕ}, 2 ≤ n → ∀ α β : ℝ,
      QuantumClassical.CarriesWhole (QuantumClassical.pairDataLaw n α β) ↔ α ≠ 0) ∧
  (∀ (n : ℕ) [NeZero n] (p : MvPolynomial (Quantum.Entry (Fin 3) (Fin n)) ℂ),
      Quantum.IsClockRecord p ↔ ∀ d ∈ p.support, Quantum.ClosedLoops d) ∧
  (∀ {L V : Type} [Fintype V] [DecidableEq V] (A B : L → Matrix V V ℂ)
      (hA : LoopsDetermine.SemisimpleWordAction A) (hB : LoopsDetermine.SemisimpleWordAction B)
      (h : ∀ w : List L,
        MvPolynomial.eval (fun (l, i, j) => A l i j) (Quantum.wordTrace w) =
          MvPolynomial.eval (fun (l, i, j) => B l i j) (Quantum.wordTrace w)),
      type_of% (LoopsDetermine.loopRecords_determine_up_to_conjugacy A B hA hB h)) ∧
  (∀ (n : ℕ) [NeZero n] (F B : ℝ → Matrix (Fin n) (Fin n) ℂ),
      (∀ t, HasDerivAt F (B t * F t - F t * B t) t) → ∀ s t,
        (F s).charpoly = (F t).charpoly ∧ ∀ k : ℕ, (F s ^ k).trace = (F t ^ k).trace)

open PrimeBathArrow TimeInfiniteD TimeFromReversibleWhole in
/-- Even with any extra finite readout, one joint record recurs along each
trajectory with arbitrarily large gaps in history overflow. Clock 3 advances
by a nonzero phase between those ticks. Overflow counts possible histories
across initial states. It need not measure heat or actual memory erasures. -/
theorem prime_record_return {M A : Type} [Fintype M] [Nonempty M] [Fintype A]
    (u : M → Bool → M) (m₀ : M) (θ : PrimeTorus) (extra : ℕ → A) :
    let W := primeBathWhole primeStep2
    let C := primeAlignmentCut u
    let obs := fun t => (recordAt W C m₀ t θ, extra t)
    ∃ s : ℕ, {t | (CodesFromCollisions.collisionKernel obs).r s t}.Infinite ∧
      ∀ B : ℝ, ∃ t : ℕ, s < t ∧
      recordAt W C m₀ t θ = recordAt W C m₀ s θ ∧ extra t = extra s ∧
      (t - s) • primeFlow primeStep2 primeThree ≠ 0 ∧
      B < cutTime W C t - cutTime W C s := by
  intro W C readout
  obtain ⟨a, hf⟩ := Finite.exists_infinite_fiber readout
  have ha := Set.infinite_coe_iff.mp hf
  obtain ⟨s, hs⟩ := ha.nonempty
  refine ⟨s, ?_, fun B => ?_⟩
  · rw [RecordMultiplicity.GenericRecordMultiplicity.collisionKernel_class_eq_fibre,
        show readout s = a from hs]
    exact ha
  have hlim := cutTime_tendsto_atTop W C (primeAlignmentCut_richHistory u)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (eventually_gt_atTop (B + cutTime W C s)))
  obtain ⟨t, ht, hst⟩ := ha.exists_gt (max s N)
  have hlt := (max_lt_iff.mp hst).1
  have heq : readout t = readout s := (show readout t = a from ht).trans
    (show readout s = a from hs).symm
  exact ⟨t, hlt, congrArg Prod.fst heq, congrArg Prod.snd heq,
    primeThreePhase_infiniteOrder (Nat.sub_pos_of_lt hlt).ne',
    (lt_sub_iff_add_lt).2 (hN t (max_lt_iff.mp hst).2.le)⟩

section
open TimeInfiniteD PrimeBathArrow TimeFromReversibleWhole MeasureTheory Set Filter
local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- A continuous function of the whole prime phase state that never increases
along even one forward orbit is constant on the entire torus. -/
theorem no_strict_phase_descent (F : PrimeTorus → ℝ) (hF : Continuous F)
    (θ : PrimeTorus) (h : AntitoneOn (fun t => F (θ + primeFlow t)) (Ici 0)) :
    ∀ x y : PrimeTorus, F x = F y := by
  have hd (a : ℝ) (S : Set PrimeTorus) (hc : IsClosed S)
      (hs : ∀ t : ℝ, a ≤ t → θ + primeFlow t ∈ S) (y : PrimeTorus) : y ∈ S := by
    have sub : primeFlow '' Ici a ⊆ (fun z => θ + z) ⁻¹' S := by
      rintro _ ⟨t, ht, rfl⟩
      exact hs t ht
    have hy := closure_minimal sub (hc.preimage (continuous_const.add continuous_id))
      (dense_primeFlow_tail a (y - θ))
    change θ + (y - θ) ∈ S at hy
    rwa [add_comm, sub_add_cancel] at hy
  have lower (y : PrimeTorus) (t : ℝ) (ht : 0 ≤ t) : F y ≤ F (θ + primeFlow t) :=
    hd t _ (isClosed_le hF (continuous_const (y := F (θ + primeFlow t))))
      (fun s hs => h ht (ht.trans hs) hs) y
  have bound (x y : PrimeTorus) : F x ≤ F y :=
    hd 0 _ (isClosed_le (continuous_const (y := F x)) hF) (lower x) y
  exact fun x y => le_antisymm (bound x y) (bound y x)

/-- At the clock-2 samples an exact zero of clock 3 almost surely never occurs
under normalized Haar initial phases. This statement does not concern a finite window. -/
theorem exact_alignment_ae_absent :
    ∀ᵐ θ ∂primeHaar, ∀ n : ℕ, ((primeBathWhole primeStep2).T^[n] θ) primeThree ≠ 0 := by
  let T : PrimeTorus → PrimeTorus := (primeBathWhole primeStep2).T
  have hT : MeasurePreserving T primeHaar primeHaar :=
    measurePreserving_add_right primeHaar (primeFlow primeStep2)
  let U : Set PrimeTorus := {θ | θ primeThree = 0}
  have hU : MeasurableSet U :=
    (isClosed_eq (continuous_apply primeThree) continuous_const).measurableSet
  have hn : primeHaar U = 0 := by
    by_contra hn
    obtain ⟨x, hx, n, hn0, hr⟩ := hT.exists_mem_iterate_mem hU.nullMeasurableSet hn
    have hit : ∀ k : ℕ, T^[k] x = x + k • primeFlow primeStep2 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih, succ_nsmul, ← add_assoc]
        rfl
    change x primeThree = 0 at hx
    change (T^[n] x) primeThree = 0 at hr
    apply primeThreePhase_infiniteOrder hn0
    simpa only [hit, Pi.add_apply, Pi.smul_apply, hx, zero_add] using hr
  apply ae_all_iff.2
  intro n
  rw [ae_iff]
  simp only [not_ne_iff]
  exact ((hT.iterate n).measure_preimage hU.nullMeasurableSet).trans hn

end

section
open FeedbackBound Landauer WriteFluctuation BitFromIt.InformationVsIdea

/-- Equilibrium response to changing only the coefficient of a statistic C.
This compares two Gibbs states. It assumes no path of relaxation between them. -/
theorem equilibrium_response {X : Type} [Fintype X] [Nonempty X]
    (bath : ThermalBath) (E C : X → ℝ) {a b : ℝ} (hab : a < b) :
    meanEnergy (gibbs bath (fun x => E x - a * C x)) C ≤
    meanEnergy (gibbs bath (fun x => E x - b * C x)) C := by
  let H := fun (j : ℝ) (x : X) => E x - j * C x
  let p := fun j => gibbs bath (H j)
  have split (j : ℝ) (q : ProbDist X) :
      noneqFreeEnergy bath (H j) q = noneqFreeEnergy bath E q - j * meanEnergy q C := by
    unfold noneqFreeEnergy meanEnergy WriteRate.meanEnergy H
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [show (∑ x, q.prob x * (j * C x)) = ∑ x, j * (q.prob x * C x) from
      Finset.sum_congr rfl fun x _ => by ring]
    ring
  have opt (i j : ℝ) : noneqFreeEnergy bath (H i) (p i) ≤
      noneqFreeEnergy bath (H i) (p j) := by
    rw [show p i = gibbs bath (H i) from rfl, noneqFreeEnergy_gibbs]
    exact freeEnergy_le_noneqFreeEnergy _ _ _
  have h₁ := opt a b
  have h₂ := opt b a
  simp only [split] at h₁ h₂
  change meanEnergy (p a) C ≤ meanEnergy (p b) C
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hab)
  linarith only [h₁, h₂]

/-- An n-way parity interaction cannot be evaluated from a proper subtuple.
Increasing its coupling weakly increases its equilibrium mean. -/
theorem parity_response {n : ℕ} (S : Finset (Fin n)) (hs : S ≠ Finset.univ)
    (bath : ThermalBath) (E : (Fin n → Bool) → ℝ) {a b : ℝ} (hab : a < b) :
    let C := fun x : Fin n → Bool => if signParity x then (1 : ℝ) else -1
    (¬ ∃ f : (S → Bool) → ℝ, ∀ x : Fin n → Bool, f (fun i => x i.1) = C x) ∧
    meanEnergy (gibbs bath (fun x => E x - a * C x)) C ≤
    meanEnergy (gibbs bath (fun x => E x - b * C x)) C := by
  intro C
  refine ⟨?_, equilibrium_response bath E C hab⟩
  rintro ⟨f, hf⟩
  apply parity_not_function_of_proper_subset S hs
  refine ⟨fun y => decide (0 < f y), fun x => ?_⟩
  simp only [hf, C]
  cases signParity x <;> norm_num

end

section
open ReceiverOnset ReceiverOnset.Directional
/-- For initial amplitudes x and y in [3/4, 1], the calibrated probe (z/4)u
along the trained unit direction u, with z in [-1, 1], gives zero
on a blank receiver and reproduces its scalar input after two training steps
and any finite lineage of the specified partition and recovery protocol.
The test holds the carrier at zero before the next update. One cell here
counts a scalar channel, with no claim about its bit precision. -/
theorem receiver_code_event {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : E) (hu : ‖u‖ = 1) {x y : ℝ}
    (hx : 3 / 4 ≤ x) (hx' : x ≤ 1) (hy : 3 / 4 ≤ y) (hy' : y ≤ 1)
    (path : List Bool) :
    let initial := liftState u (blank x y)
    let acquired := followFieldFissions path (evolve (evolve initial))
    let test := fun (r : E) (z : ℝ) => (evolve (⟨0, (z / 4) • u, r⟩ : ReceiverOnset.Directional.Field E)).x
    CodeShadow.cellsWritten (influence initial.r) = 0 ∧
    CodeShadow.cellsWritten (influence acquired.r) = 1 ∧
    ∀ z : ℝ, -1 ≤ z → z ≤ 1 → test initial.r z = 0 ∧ test acquired.r z = z := by
  intro initial acquired test
  have hi : initial.r = 0 := zero_smul ℝ u
  have ha : acquired = liftState u trained := by
    unfold acquired initial
    rw [form_direction u hu hx hx' hy hy', ← formedAlong_eq u hu]
    exact direction_persists_through_partition u hu path |>.trans (formedAlong_eq u hu).symm
  have hr : acquired.r = u := by rw [ha]; exact one_smul ℝ u
  have hc := formed_channel_cells u hu hx hx' hy hy'
  rw [form_direction u hu hx hx' hy hy'] at hc
  refine ⟨hc.1, by rw [ha]; exact hc.2, ?_⟩
  intro z hlo hhi
  rw [hi, hr]
  simp only [test, evolve_uses_influence,
    zero_div, zero_add, influence_apply, real_inner_smul_right, real_inner_self_eq_norm_sq, hu]
  rw [show 4 * (z / 4 * (1 : ℝ) ^ 2) = z by ring]
  exact ⟨by norm_num [clip], clip_of_mem hlo hhi⟩
end

section
open Games.Core Games.Replicator TimeInfiniteD FeedbackBound Anthro.Price
open ReceiverOnset.Directional

open PageCurve HorizonCoherence in
/-- At a stage beyond half the area capacity, the emitted basis labels
exceed the remaining register. The same area excess bounds both the exterior
bits needed for an injective encoding and the Hawking-bath heat of an
interior-only uniform reset. The latter is a separate encoding process,
not a heat claim about the unitary evaporation schedule itself. -/
theorem page_area_cost (pc : BlackHole.PhysicalConstants) (M : ℝ) {N : ℕ}
    (B : BekensteinBoundedSchedule pc M N) (k : Fin (N + 1)) :
    let cap := GravityRecord.recordCap pc.ħ (pc.G / pc.c ^ 3) (BlackHole.horizonArea pc M)
    let excess := 2 * (k.val : ℝ) - cap / Real.log 2
    0 < excess →
      PageCurve.renyiTwo (PageCurve.reducedRight (B.state k)) ≤ cap / 2 ∧
      (∀ (e : ℕ) (f : QubitReg k.val → QubitReg (N - k.val) × QubitReg e),
        Function.Injective f → excess ≤ (e : ℝ)) ∧
      (∀ (f : QubitReg k.val → QubitReg (N - k.val))
        (run : Coherence.EncodingProcess (BlackHole.hawkingBath pc M B.mass_pos) f),
        ¬ Function.Injective f ∧
        pc.kB * BlackHole.hawkingTemp pc M * Real.log 2 * excess ≤ run.process.heat) := by
  intro cap excess hpos
  have hcap : BlackHole.bhBits pc M = cap / Real.log 2 :=
    GravityRecord.bhBits_eq_recordCap pc M
  have hn := B.qubit_cap
  rw [hcap] at hn
  have hk : k.val ≤ N := Nat.lt_succ_iff.mp k.isLt
  have hgap : excess ≤ (k.val : ℝ) - ((N - k.val : ℕ) : ℝ) := by
    rw [Nat.cast_sub hk]
    unfold excess
    linarith
  have hlt : N - k.val < k.val := by
    have h : ((N - k.val : ℕ) : ℝ) < (k.val : ℝ) := by linarith
    exact_mod_cast h
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨?_, ?_, ?_⟩
  · have h := (bhBits_page_time_cap B k).2.2.1
    rw [hcap] at h
    refine h.trans (le_of_eq ?_)
    field_simp
  · intro e f hf
    have h := overflow_requires_exterior_bits k hf
    have hc : ((k.val - (N - k.val) : ℕ) : ℝ) ≤ (e : ℝ) := by exact_mod_cast h
    rw [Nat.cast_sub hlt.le] at hc
    exact hgap.trans hc
  · intro f run
    obtain ⟨hmerge, hheat, _⟩ := overflow_heat_hawking B.mass_pos k (by omega) run
    have hprice := mul_pos (mul_pos pc.hkB (BlackHole.hawkingTemp_pos pc B.mass_pos)) hlog
    exact ⟨hmerge, (mul_le_mul_of_nonneg_left hgap hprice.le).trans hheat⟩

open MRIEcho Matrix in
/-- For independent phase draws, a qubit dephased by the echo magnitude
retains an overlap deficit of at least one quarter the mean squared chord
distance. A subsequent unitary on the qubit alone cannot remove this deficit
when two distinct phase factors have positive probability. -/
theorem echo_overlap_gap {Ω : Type} [Fintype Ω] (ν : Landauer.ProbDist Ω) (δ : Ω → ℝ)
    (a b : Ω) (ha : 0 < ν.prob a) (hb : 0 < ν.prob b)
    (hne : Complex.exp (Complex.I * (δ a : ℂ)) ≠ Complex.exp (Complex.I * (δ b : ℂ)))
    (V : Matrix (Fin 2) (Fin 2) ℂ) (h₁ : V * Vᴴ = 1) (h₂ : Vᴴ * V = 1) :
    let γ := ‖stochasticEchoFactor ν δ‖
    let gap := (1 / 4 : ℝ) * ∑ i : Ω, ∑ j : Ω, ν.prob i * ν.prob j *
      Complex.normSq (Complex.exp (Complex.I * (δ i : ℂ)) - Complex.exp (Complex.I * (δ j : ℂ)))
    0 < gap ∧ gap ≤ 1 - EchoRecord.echoOverlap EchoRecord.plusState
      (MeasurementAsErasure.unitaryConjDensity h₂
        (dephaseDensity γ ⟨by dsimp [γ]; linarith [norm_nonneg (stochasticEchoFactor ν δ)],
          norm_stochasticEchoFactor_le_one ν δ⟩ EchoRecord.plusState)) := by
  intro γ gap
  have bound := plusState_overlap_le_of_unitary_after_dephasing
    (norm_nonneg (stochasticEchoFactor ν δ)) (norm_stochasticEchoFactor_le_one ν δ) h₁ h₂
  have loss : γ = 1 - 2 * gap := by
    unfold γ gap
    rw [stochasticEchoFactor_eq_normSq_charFn, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg _), phaseCharFn_eq_expectation,
      ← Complex.normSq_eq_norm_sq, NeuroImaging.Echo.randomPhase_normSq_identity]
    ring
  have strict : γ < 1 := stochastic_t2_echo_strictly_lt_one ν δ a b ha hb hne
  constructor
  · linarith only [loss, strict]
  · unfold γ at loss
    linarith only [bound, loss]

open TimeRecordWeights ShearClockGenerator in
/-- At prime labels the full cyclic record, its support, and any resolving
shear band recover the same generator. No equality at composite labels is assumed. -/
theorem resolved_prime_clock {K : ℕ} (p : Nat.Primes) (hp : p.val ≤ K) :
    connected full p.val = connected (support full) p.val ∧
    connected (support full) p.val = ShearPrimeRecord.logSlope K p.val ∧
    ShearPrimeRecord.logSlope K p.val = logRate (primeMode p hp) ∧
    logRate (primeMode p hp) = PrimeTicks.delivered p.val := by
  have h16 : ¬ 16 ∣ p.val := by
    intro hd
    have he := (Nat.dvd_prime_two_le p.property (show 2 ≤ 16 by decide)).mp hd
    exact (by decide : ¬ Nat.Prime 16) (he.symm ▸ p.property)
  rw [full_weight_of_not_dvd p.property.pos h16, support_full,
    bare_agrees_shear p.property.pos hp, ShearPrimeRecord.logSlope_eq_vonMangoldt K _ p.property.pos hp,
    ArithmeticFunction.vonMangoldt_apply_prime p.property, primeMode_rate, PrimeTicks.delivered_eq_log]
  exact ⟨rfl, rfl, rfl, rfl⟩

open TimeRecordWeights in
/-- Reconstruct a dense tail from full record coefficients. The band grows
with the prime, so this makes no infinite resolution claim for a fixed detector. -/
theorem full_record_dense_tail (a : ℝ) :
    Dense ((fun t : ℝ => fun p : Nat.Primes =>
      (↑(t * connected full p.val) : TimeInfiniteD.Phase)) '' Set.Ici a) := by
  have h : (fun t : ℝ => fun p : Nat.Primes =>
      (↑(t * connected full p.val) : TimeInfiniteD.Phase)) = primeFlow := by
    funext t p
    obtain ⟨h₁, h₂, h₃, h₄⟩ := resolved_prime_clock (K := p.val) p le_rfl
    change (↑(t * connected full p.val) : TimeInfiniteD.Phase) = ↑(t * Real.log (p.val : ℝ))
    rw [h₁, h₂, h₃, h₄, PrimeTicks.delivered_eq_log]
  rw [h]
  exact dense_primeFlow_tail a

section
open BitFromIt.InformationVsIdea
local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- One scalar prime flow realises any prescribed pattern of parity bits on
finitely many disjoint blocks of clocks, with bounded gaps for that query.
In each block one may simultaneously prescribe any proper subset of the raw
bits. Constant targets give agreement across blocks. The detector is fixed
before the query. Recurring agreement alone implies no causal interaction,
learned decoder, spatial adjacency or permanent synchronisation. -/
theorem prime_block_codes {B n : ℕ} (p : (Fin B × Fin n) ↪ Nat.Primes)
    (c : Phase) (hc : c ≠ 0) (S : Fin B → Finset (Fin n))
    (hs : ∀ b, S b ≠ Finset.univ) (v : Fin B → Fin n → Bool) (code : Fin B → Bool) :
    ∃ L : ℝ, 0 < L ∧ ∀ a : ℝ, ∃ t ∈ Set.Ioc a (a + L), ∀ b : Fin B,
      let word := fun i : Fin n =>
        ThresholdRecord.threshold (dist c 0 / 2) (dist (primeFlow t (p (b, i))) 0)
      (∀ i ∈ S b, word i = v b i) ∧ signParity word = code b := by
  classical
  have complete : ∀ b, ∃ x : Fin n → Bool,
      (∀ i ∈ S b, x i = v b i) ∧ signParity x = code b := by
    intro b
    by_cases h : signParity (v b) = code b
    · exact ⟨v b, fun _ _ => rfl, h⟩
    have hmiss : ∃ j, j ∉ S b := by
      by_contra! hall
      exact hs b (Finset.eq_univ_iff_forall.mpr hall)
    obtain ⟨j, hj⟩ := hmiss
    refine ⟨flipCoord j (v b), ?_, ?_⟩
    · intro i hi
      have hij : i ≠ j := fun e => hj (e ▸ hi)
      simp [flipCoord, hij]
    · rw [signParity_flipCoord]
      revert h
      cases signParity (v b) <;> cases code b <;> decide
  choose x hx hcode using complete
  let ε := dist c 0 / 2
  have he : 0 < ε := half_pos (dist_pos.mpr hc)
  let center := fun bit : Bool => if bit then c else (0 : Phase)
  have decode (bit : Bool) (z : Phase) (hz : dist z (center bit) < ε) :
      ThresholdRecord.threshold ε (dist z 0) = bit := by
    cases bit
    · exact Bool.eq_false_of_not_eq_true fun h =>
        (not_le.mpr (show dist z 0 < ε from hz)) ((ThresholdRecord.threshold_fires _ _).mp h)
    · apply (ThresholdRecord.threshold_fires _ _).mpr
      change dist z c < dist c 0 / 2 at hz
      have h := dist_triangle c z 0
      rw [dist_comm c z] at h
      unfold ε
      linarith
  let s := Finset.univ.image (fun k => p k)
  let aim := fun k : Fin B × Fin n => center (x k.1 k.2)
  let θ : TimeKronecker.Torus s := fun q => Function.extend p aim (fun _ => 0) q.val
  obtain ⟨L, hL, hvisit⟩ := TimeKronecker.visits_relatively_dense θ he
  refine ⟨L, hL, fun a => ?_⟩
  obtain ⟨t, ht, hit⟩ := hvisit a
  refine ⟨t, ht, ?_⟩
  intro b word
  have hword : word = x b := by
    funext i
    have hp : p (b, i) ∈ s := Finset.mem_image.mpr ⟨(b, i), Finset.mem_univ _, rfl⟩
    have hd : dist (primeFlow t (p (b, i))) (θ ⟨p (b, i), hp⟩) < ε := hit ⟨p (b, i), hp⟩
    change dist (primeFlow t (p (b, i))) (Function.extend p aim (fun _ => 0) (p (b, i))) < ε at hd
    rw [p.injective.extend_apply] at hd
    exact decode (x b i) (primeFlow t (p (b, i))) hd
  rw [hword]
  exact ⟨hx b, hcode b⟩
end

section
open scoped ENNReal
open MeanDimension MeanDimensionMaps MeanDimensionFlow MeanDimensionCoords
open BitFromIt.DimensionLadder RecordMultiplicity

/-- Below the rate, even an arbitrary finite string attached to the entire
two-sided record leaves an uncountable class. No bound on string length
and no continuity of the annotation are needed. -/
theorem finite_trace_cannot_repair {X : Type} [MetricSpace X] [CompactSpace X]
    (T : X ≃ₜ X) {d : ℕ} (hgt : (d : ℝ≥0∞) < mdim (T : X → X))
    (f : C(X, Fin d → unitInterval)) (k : ℕ) (note : X → FiniteTrace k) :
    ∃ z : CubeShift d, ∃ w : FiniteTrace k,
      ¬ {x : X | orbitRecord T f x = z ∧ note x = w}.Countable := by
  letI : Countable (FiniteTrace k) := countable_finiteTrace k
  by_contra! h
  apply not_countable_to_one_orbitRecord T hgt f.continuous
  intro z
  refine (Set.countable_iUnion (h z)).mono ?_
  intro x hx
  exact Set.mem_iUnion.mpr ⟨note x, hx, rfl⟩

open BitFromIt.CouplingSpace in
/-- On the joint kernel of the finite readout and current integral, the
future drive at one time ranges over all of ℝ by scaling a hidden history. -/
theorem delayed_drive_range {τ : ℝ} (hτ : 0 < τ)
    (w : C(DelayWindow τ, ℝ)) (hw : ∀ s, 0 < w s)
    {V : Type} [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]
    (P : C(DelayWindow τ, ℝ) →ₗ[ℝ] V) :
    ∃ t : Set.Icc (0 : ℝ) τ, 0 < t.val ∧
      ∀ y : ℝ, ∃ f : C(DelayWindow τ, ℝ), P f = 0 ∧
        (delayIntegralCoupling hτ w hw).eval f = 0 ∧ delayFutureDrive w f t = y := by
  let D := (delayIntegralCoupling hτ w hw).eval
  let Q := P.prod D
  have hex : ∃ f, Q f = 0 ∧ f ≠ 0 := by
    by_contra! h
    apply BitFromIt.TimeRoot.continuousDelayHistory_not_finite_dim hτ
    apply Module.Finite.of_injective Q
    intro f g he
    exact sub_eq_zero.mp (h (f - g) (by rw [map_sub, he, sub_self]))
  obtain ⟨f, hf, hne⟩ := hex
  have hp : P f = 0 := congrArg Prod.fst hf
  have hd : D f = 0 := congrArg Prod.snd hf
  have scale (c : ℝ) (t : Set.Icc (0 : ℝ) τ) :
      delayFutureDrive w (c • f) t = c * delayFutureDrive w f t := by
    have he : (fun s => delayExtend w s * delayExtend (c • f) s) =
        (fun s => c * (delayExtend w s * delayExtend f s)) := by
      funext s
      by_cases hs : s ∈ Set.Icc (-τ) 0
      · simp [delayExtend, hs]; ring
      · simp [delayExtend, hs]
    unfold delayFutureDrive
    rw [he, intervalIntegral.integral_const_mul]
  have ht : ∃ t, delayFutureDrive w f t ≠ 0 := by
    by_contra! h
    apply hne
    apply delayFutureDrive_injective hτ w hw
    funext t
    simpa only [zero_smul, zero_mul, h t] using (scale 0 t).symm
  obtain ⟨t, ht⟩ := ht
  have hpos : 0 < t.val := by
    refine lt_of_le_of_ne t.property.1 ?_
    intro h
    apply ht
    unfold delayFutureDrive
    rw [← h, zero_sub]
    exact hd
  refine ⟨t, hpos, ?_⟩
  intro y
  let c := y / delayFutureDrive w f t
  refine ⟨c • f, ?_, ?_, ?_⟩
  · rw [map_smul, hp, smul_zero]
  · change D (c • f) = 0
    rw [map_smul, hd, smul_zero]
  · rw [scale]
    exact div_mul_cancel₀ y ht

open BitFromIt.CouplingSpace in
/-- A finite linear readout of a continuous history, even augmented with the
current weighted integral and an arbitrary finite string, leaves uncountably
many values of the history contribution at a single later time. The time
can be fixed before the annotation rule is chosen. -/
theorem delayed_drive_ambiguity {τ : ℝ} (hτ : 0 < τ)
    (w : C(DelayWindow τ, ℝ)) (hw : ∀ s, 0 < w s)
    {V : Type} [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]
    (P : C(DelayWindow τ, ℝ) →ₗ[ℝ] V) :
    ∃ t : Set.Icc (0 : ℝ) τ, 0 < t.val ∧
      ∀ (k : ℕ) (note : C(DelayWindow τ, ℝ) → FiniteTrace k), ∃ a : FiniteTrace k,
        ¬ {y : ℝ | ∃ f : C(DelayWindow τ, ℝ), P f = 0 ∧
          (delayIntegralCoupling hτ w hw).eval f = 0 ∧ note f = a ∧
          delayFutureDrive w f t = y}.Countable := by
  obtain ⟨t, ht, realise⟩ := delayed_drive_range hτ w hw P
  refine ⟨t, ht, ?_⟩
  intro k note
  letI : Countable (FiniteTrace k) := countable_finiteTrace k
  by_contra! hall
  apply Cardinal.not_countable_real
  refine (Set.countable_iUnion hall).mono ?_
  intro y _
  obtain ⟨f, hp, hd, hy⟩ := realise y
  exact Set.mem_iUnion.mpr ⟨note f, f, hp, hd, rfl, hy⟩

open RegistrationCount in
/-- On a reset bit the threshold record is the output of the register.
It fires precisely when that pulse merges some prior register states. -/
theorem threshold_bit_step (θ x : ℝ) :
    let R := NearThreshold.regOfThreshold (fun _ : Bool => ()) (θ : WithTop ℝ)
    let u : Pulse Bool Unit := ⟨x, true, Equiv.refl Unit⟩
    ((R.step (false, ()) u).1 = true ↔ ThresholdRecord.threshold θ x = true) ∧
    ((R.step (false, ()) u).1 = true ↔ ¬ Restoring.IsCarryForward (fun s => R.step s u)) := by
  intro R u
  have hcross : R.crosses u ↔ θ ≤ x := by
    change ((θ : WithTop ℝ) ≤ (x : WithTop ℝ)) ↔ θ ≤ x
    simp
  have hstep : (R.step (false, ()) u).1 = true ↔ R.crosses u := by
    by_cases hc : R.crosses u
    · rw [R.step_of_crosses _ hc]
      exact iff_of_true rfl hc
    · rw [R.step_of_subthreshold _ ((R.subthreshold_iff_not_crosses u).mpr hc)]
      exact iff_of_false Bool.false_ne_true hc
  exact ⟨hstep.trans (hcross.trans (ThresholdRecord.threshold_fires θ x).symm),
    hstep.trans (R.step_injective_iff_subthreshold u (by simp)).2.symm⟩

open BitFromIt.CouplingSpace RegistrationCount in
/-- Fix the sampling time before attaching any finite string. For each
annotation rule, outside a countable exceptional set of thresholds, identical
records can lead to opposite next register bits. No classifier of the record
decides that bit. The exceptional set may depend on the annotation, which
can encode the answer at a chosen threshold. This is a single sampled pulse
on unrestricted continuous histories, with no probabilistic hypothesis. -/
theorem delayed_threshold_blind_spot {τ : ℝ} (hτ : 0 < τ)
    (w : C(DelayWindow τ, ℝ)) (hw : ∀ s, 0 < w s)
    {V : Type} [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]
    (P : C(DelayWindow τ, ℝ) →ₗ[ℝ] V) :
    ∃ t : Set.Icc (0 : ℝ) τ, 0 < t.val ∧
      ∀ (k : ℕ) (note : C(DelayWindow τ, ℝ) → FiniteTrace k),
        ∃ E : Set ℝ, E.Countable ∧ ∀ θ ∉ E,
          let stat := fun f => (P f, (delayIntegralCoupling hτ w hw).eval f, note f)
          let R := NearThreshold.regOfThreshold (fun _ : Bool => ()) (θ : WithTop ℝ)
          let pulse := fun f => (⟨delayFutureDrive w f t, true, Equiv.refl Unit⟩ : Pulse Bool Unit)
          let fires := fun f => (R.step (false, ()) (pulse f)).1 = true
          StatAudit.BlindSpot stat fires ∧
          (¬ ∃ g : V × ℝ × FiniteTrace k → Prop, ∀ f, g (stat f) ↔ fires f) ∧
          (∀ f, fires f ↔ ¬ Restoring.IsCarryForward (fun s => R.step s (pulse f))) := by
  obtain ⟨t, ht, realise⟩ := delayed_drive_range hτ w hw P
  refine ⟨t, ht, ?_⟩
  intro k note
  letI : Countable (FiniteTrace k) := countable_finiteTrace k
  let readout := fun f => (P f, (delayIntegralCoupling hτ w hw).eval f, note f)
  have hS := Set.countable_range (fun a : FiniteTrace k => ((0 : V), (0 : ℝ), a))
  obtain ⟨E, hE, hblind⟩ := ThresholdRecord.blind_except_countable readout
    (fun f => delayFutureDrive w f t) hS (by
      intro y
      obtain ⟨f, hp, hd, hy⟩ := realise y
      exact ⟨f, hy, note f, by simp [readout, hp, hd]⟩)
  refine ⟨E, hE, ?_⟩
  intro θ hθ stat R pulse fires
  obtain ⟨f, g, he, hf, hg⟩ := (hblind θ hθ).exists_pair
  have hb : StatAudit.BlindSpot stat fires := by
    refine StatAudit.BlindSpot.ofPair f g he ?_ ?_
    · exact (threshold_bit_step θ (delayFutureDrive w f t)).1.mpr hf
    · exact fun h => hg ((threshold_bit_step θ (delayFutureDrive w g t)).1.mp h)
  exact ⟨hb, hb.not_decidable_by_stat, fun f => (threshold_bit_step θ (delayFutureDrive w f t)).2⟩

/-- Above the rate, one dense Gδ family works for every extra annotation.
The generic fibre theorem supplies the code library's multiplicity premise.
Its bound is an upper bound and need not be attained. -/
theorem annotated_record_bound {X : Type} [MetricSpace X] [CompactSpace X]
    (T : X ≃ₜ X) (hmark : HasMarkerProperty T) {d : ℕ}
    (hlt : mdim (T : X → X) < (d : ℝ≥0∞)) (hsum : CountableClosedSumDim.{0}) :
    ∃ S : Set C(X, Fin d → unitInterval), Dense S ∧ IsGδ S ∧
      ∀ f ∈ S, ∀ (k : ℕ) (note : X → FiniteTrace k),
        GenericRecordMultiplicity (fun x => (orbitRecord T f x, note x))
          (d : ℝ) (mdim (T : X → X)).toReal := by
  have h := (MeanDimensionSampling.record_regimes T hmark hsum d).2.1 hlt
  let S : Set C(X, Fin d → unitInterval) := {f | ∀ z : CubeShift d,
    (orbitRecord T f ⁻¹' {z}).Finite ∧ (orbitRecord T f ⁻¹' {z}).ncard ≤
      multiplicityBound (d : ℝ) (mdim (T : X → X)).toReal}
  refine ⟨S, h.1, h.2, ?_⟩
  intro f hf k note
  have hrate : (mdim (T : X → X)).toReal < (d : ℝ) := by
    have hn := ne_of_lt (hlt.trans_le le_top)
    simpa using (ENNReal.toReal_lt_toReal hn (ENNReal.natCast_ne_top d)).mpr hlt
  have sub (z : CubeShift d × FiniteTrace k) :
      (fun x => (orbitRecord T f x, note x)) ⁻¹' {z} ⊆ orbitRecord T f ⁻¹' {z.1} := by
    intro x hx
    exact congrArg Prod.fst (show (orbitRecord T f x, note x) = z from hx)
  exact ⟨ENNReal.toReal_nonneg, hrate, fun z => (hf z.1).1.subset (sub z),
    fun z => (Set.ncard_le_ncard (sub z) (hf z.1).1).trans (hf z.1).2⟩

end

open PhaseSlipClock TimeRecordWeights in
/-- A full forward Adler turn sets a deadline for an orthogonal two-level
write. The branch energies are Newtonian rest energies at two separations.
The clock and detector are compared over one interval, without assuming
that the detector drives the clock or that writing entails erasure. -/
theorem prime_slip_write_window (p q : Nat.Primes) {K t₀ t₁ : ℝ}
    (hK : 0 ≤ K) (hweak : K < primeDetuning p q)
    {φ : ℝ → ℝ} (hφ : FollowsAdler (primeDetuning p q) K φ)
    (hturn : φ t₁ = φ t₀ + 2 * Real.pi)
    (sys : Physlib.VisViva) {d dx ħ : ℝ}
    (hG : 0 < sys.G) (hM : 0 < sys.M) (hm : 0 < sys.m)
    (hd : 0 < d) (hdx : 0 < dx) (hħ : 0 < ħ) (μ : Landauer.ProbDist Bool) :
    let E := fun b : Bool => sys.m * sys.specificOrbitalEnergy ⟨if b then d + dx else d⟩ 0
    let Δ := connected full p.val - connected full q.val
    (∃ t : ℝ, 0 ≤ t ∧ t ≤ t₁ - t₀ ∧ WriteRate.overlap μ E ħ t = 0) ↔
      μ = Landauer.ProbDist.uniformBit ∧
      Real.pi * ħ / (sys.G * sys.M * sys.m * dx / (d * (d + dx))) ≤ slipPeriod Δ K := by
  intro E Δ
  have rate (r : Nat.Primes) : connected full r.val = Real.log (r.val : ℝ) := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := resolved_prime_clock (K := r.val) r le_rfl
    rw [h₁, h₂, h₃, h₄, PrimeTicks.delivered_eq_log]
  have hΔ : Δ = primeDetuning p q := by
    unfold Δ primeDetuning
    rw [rate p, rate q]
  rw [elapsed_time_one_slip hK hweak hφ hturn, hΔ]
  constructor
  · rintro ⟨t, ht, hle, hw⟩
    exact ⟨WriteRate.two_level_uniform_of_write μ E hw,
      (Physlib.NewtonianGravity.gravitational_write_time_ge_of_visViva
        sys μ hG hM hm hd hdx hħ ht hw).trans hle⟩
  · rintro ⟨rfl, hle⟩
    have gap : E true - E false = sys.G * sys.M * sys.m * dx / (d * (d + dx)) := by
      have he : E = WriteRate.newtonianEnergy sys.G sys.M sys.m d dx := by
        funext b
        exact (Physlib.NewtonianGravity.newtonianEnergy_eq_visViva_rest
          sys.G sys.M sys.m d dx b).symm
      rw [he, WriteRate.newtonian_energy_gap _ _ _ hd hdx.le]
    have hg : 0 < E true - E false := by rw [gap]; positivity
    have first := (WriteRate.two_level_first_write E hħ (sub_pos.mp hg).ne').1
    have hs : 2 * WriteRate.energySpread Landauer.ProbDist.uniformBit E =
        sys.G * sys.M * sys.m * dx / (d * (d + dx)) := by
      rw [WriteRate.two_level_energySpread, abs_of_pos (half_pos hg)]
      linarith only [gap]
    rw [hs] at first
    exact ⟨_, first.1, hle, first.2⟩

/-- A strict Lyapunov observable of an instantaneous continuous prime phase
readout must already vanish. This assumes the representation for all real times. -/
theorem phase_descent_zero {V D : ℝ → ℝ} (h : ContinuousLyapunovDescent V D)
    (F : PrimeTorus → ℝ) (hF : Continuous F) (θ : PrimeTorus)
    (rep : ∀ t, V t = F (θ + primeFlow t)) (t : ℝ) : V t = 0 := by
  have hm : AntitoneOn (fun s => F (θ + primeFlow s)) (Ici 0) := by
    intro a _ b _ hab
    change F (θ + primeFlow b) ≤ F (θ + primeFlow a)
    rw [← rep b, ← rep a]
    exact h.antitone hab
  have hc : V = fun _ => F θ := funext fun s =>
    (rep s).trans (no_strict_phase_descent F hF θ hm _ _)
  have hd := h.hasDeriv t
  rw [hc] at hd
  have hz : D t = 0 := hd.unique (hasDerivAt_const t (F θ))
  exact le_antisymm (le_of_not_gt fun hp => (h.strict_neg_of_pos t hp).ne hz) (h.nonneg t)

/-- If the divergence to an interior evolutionarily stable strategy is such a
readout, the interior replicator population already equals that strategy. -/
theorem phase_ess_stationary {A : Type} [Fintype A] {G : SymmetricGame A}
    (traj : ReplicatorTrajectory G) {p : MixedStrategy A} (hp : p.IsInterior)
    (he : IsESS G p) (F : PrimeTorus → ℝ) (hF : Continuous F) (θ : PrimeTorus)
    (rep : ∀ t, klDiv p (traj.x t) = F (θ + primeFlow t)) (t : ℝ) : traj.x t = p := by
  have h := phase_descent_zero (interior_ess_to_continuousLyapunovDescent traj hp he)
    F hF θ rep t
  exact ((klDiv_eq_zero_iff (p := p) (q := traj.x t)
    fun i h0 => absurd h0 (traj.interior t i).ne').mp h).symm

/-- The same obstruction applies to the squared error of a diffusively
coupled pair. This identifies a common constraint, not identical dynamics. -/
theorem phase_pair_synchronous {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Synchrony.CoupledPair E) (F : PrimeTorus → ℝ) (hF : Continuous F)
    (θ : PrimeTorus) (rep : ∀ t, ‖S.err t‖ ^ 2 = F (θ + primeFlow t))
    (t : ℝ) : S.err t = 0 := by
  have h := phase_descent_zero (coupledPair_to_continuousLyapunovDescent S) F hF θ rep t
  simpa using h

/-- One positive-payoff replicator step weights receiver types by their row
payoffs. With fixed probes, recovery preserves every type's response, so the
sum of between-group and mean within-group covariances is positive
exactly when the mean response rises. Group labels partition types. -/
theorem recovered_response_rises_iff {A B E : Type} [Fintype A] [Fintype B]
    [DecidableEq B] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (G : SymmetricGame A) (hpos : ∀ i j, 0 < G.payoff i j) (x : MixedStrategy A)
    (grp : A → B) (u probe : A → E) (hu : ∀ i, ‖u i‖ = 1) (path : A → List Bool) :
    let z := fun i => weakProbeOutput (formedAlong (u i)) (probe i)
    let child := fun i => weakProbeOutput (followFieldFissions (path i) (formedAlong (u i))) (probe i)
    let w := fun i => rowPayoff G.payoff i x
    let q := x.prob
    let s := Finset.univ
    wMean s q z < wMean s (discreteReplicatorStep G hpos x).prob child ↔
      -wMean Finset.univ (groupWeight s q grp) (withinGroupCov s q grp w z) <
        wCov Finset.univ (groupWeight s q grp) (groupMean s q grp w) (groupMean s q grp z) := by
  intro z child w q s
  have same : child = z := by
    funext i
    exact congrArg (fun s => weakProbeOutput s (probe i))
      ((direction_persists_through_partition (u i) (hu i) (path i)).trans
        (formedAlong_eq (u i) (hu i)).symm)
  have hw : wMean s q w = G.expectedPayoff x x := by
    exact (bilinearPayoff_eq_sum_rowPayoff G.payoff x x).symm
  have eq : wMean s (discreteReplicatorStep G hpos x).prob child = descendantMean s q w z := by
    rw [same, descendantMean, hw]
    unfold wMean
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    change x.prob i * w i / G.expectedPayoff x x * z i =
      x.prob i * (w i * z i) / G.expectedPayoff x x
    ring
  rw [eq, ← sub_pos]
  exact costly_trait_rises_iff (s := s) (G := Finset.univ) (grp := grp)
    (fun _ _ => Finset.mem_univ _) x.sum_eq_one (fun i _ => x.nonneg i)
    (show 0 < wMean s q w by rw [hw]; exact expectedPayoff_pos_of_pos hpos x) z
end

/-- **Spine Item 3 — Mobile sector:** any finite cut of a forward or injective whole with
persistent memory merges produces an unbounded update-sensitive clock `updateCutTime` bounded in
erased bits and Landauer heat by `CutStepThermodynamicModel` while exporting merged distinctions
under any injective joint map (`TimeFromReversibleWhole.arrow_at_the_cut_forward`,
`TimeFromReversibleWhole.arrow_at_the_cut_injective`); finite-capacity overflow forces collisions
and a heat-minimising compressing code retaining positive entropy (`Premises.P'.forced`,
`Premises.H2'.minimum`); closed-loop steering advantage over open-loop replay is bounded by
`k_B T · I(code; whole)` (`FeedbackBound.steering_advantage_le_info`); and the registered past
leaves *which* merge occurs undetermined while ruling out complete self-records
(`Premises.FW.not_which`, `Premises.FW.no_selection_from_record`, `Premises.FW.no_self_record`). On the prime torus
one joint memory and finite readout recurs with unbounded history-overflow gaps and a nonzero
phase advance. This recurrence needs no thermodynamic model. With Haar initial phases
the exact detector almost surely never fires, and continuous monotone descent on the
whole phase flow is trivial. At a finite thermal cut an imposed parity coupling has
a monotone equilibrium response. No relaxation dynamics is inferred. -/
def MobileSectorClause : Prop :=
  (∀ {Omega O M : Type} [Fintype M] [DecidableEq M] {bath : Landauer.ThermalBath}
      (W : TimeFromReversibleWhole.ForwardWhole Omega)
      (C : TimeFromReversibleWhole.FiniteCut Omega O M) (m₀ : M)
      (hPers : TimeFromReversibleWhole.PersistentMemoryMerges W C m₀)
      (model : TimeFromReversibleWhole.CutStepThermodynamicModel W C m₀ bath),
      type_of% (TimeFromReversibleWhole.arrow_at_the_cut_forward W C m₀ hPers model)) ∧
  (∀ {Omega O M : Type} [Fintype M] [DecidableEq M] {bath : Landauer.ThermalBath}
      (W : TimeFromReversibleWhole.InjectiveWhole Omega)
      (hArrow : W.HasIntrinsicForwardArrow)
      (C : TimeFromReversibleWhole.FiniteCut Omega O M) (m₀ : M)
      (hPers : TimeFromReversibleWhole.PersistentMemoryMerges W.toForwardWhole C m₀)
      (model : TimeFromReversibleWhole.CutStepThermodynamicModel W.toForwardWhole C m₀ bath),
      type_of% (TimeFromReversibleWhole.arrow_at_the_cut_injective W hArrow C m₀ hPers model)) ∧
  (∀ {K B : Type} [Fintype K] [Fintype B] {T : ℕ}
      (encode : Coherence.History K T → B) (overflow : Fintype.card B < Fintype.card K ^ T),
      type_of% (Premises.P'.forced encode overflow)) ∧
  (∀ {K B : Type} [Fintype K] [Nonempty K] [DecidableEq K] [Fintype B] [Nonempty B] [DecidableEq B] {T : ℕ}
      (bath : Landauer.ThermalBath) (hcap : 1 < Fintype.card B)
      (overflow : Fintype.card B < Fintype.card K ^ T),
      type_of% (Premises.H2'.minimum (K := K) (B := B) (T := T) bath hcap overflow)) ∧
  (∀ {X M : Type} [Fintype X] [Nonempty X] [Fintype M] {bath : Landauer.ThermalBath}
      (F : FeedbackBound.FeedbackProcess (X := X) (M := M) bath),
      type_of% (FeedbackBound.feedback_work_bound F)) ∧
  (∀ {Cell State Shadow B K W : Type}
      [PseudoMetricSpace State] [AddCommGroup State] [Module ℝ State]
      [AddCommGroup Shadow] [Module ℝ Shadow] [Module.Finite ℝ Shadow]
      [Fintype B] [Nonempty B] [DecidableEq B]
      [Fintype K] [Nonempty K] [DecidableEq K]
      [Fintype W] [Nonempty W]
      {system : Hinge.IntelligentSystem Cell State Shadow}
      (hc : Hinge.H2Coherent system B K)
      (closed replay : FeedbackBound.FeedbackProcess (X := W) (M := Fin hc.codeBits → Bool) hc.bath)
      (hE₀ : replay.E₀ = closed.E₀) (hE₁ : replay.E₁ = closed.E₁)
      (replayDist : Landauer.ProbDist (Fin hc.codeBits → Bool))
      (hReplay : replay.joint = (WriteFluctuation.gibbs hc.bath replay.E₀).prod replayDist),
      type_of% (FeedbackBound.steering_advantage_le_info hc closed replay hE₀ hE₁ replayDist
        hReplay)) ∧
  (∀ {Past K B : Type} [Fintype K] [Nonempty K] [DecidableEq K] [Fintype B] [Nonempty B] [DecidableEq B]
      {T : ℕ} (past : Past) (bath : Landauer.ThermalBath)
      (hcap : 1 < Fintype.card B) (overflow : Fintype.card B < Fintype.card K ^ T),
      type_of% (Premises.FW.not_which (K := K) (B := B) (T := T) past bath hcap overflow) ∧
      type_of% (Premises.FW.no_selection_from_record (K := K) (B := B) (T := T)
        past bath hcap overflow)) ∧
  (∀ {K B : Type} [Fintype K] [Fintype B] [Nonempty B] {T : ℕ}
      (nontrivial : 1 < Fintype.card K ^ T),
      type_of% (Premises.FW.no_self_record (K := K) (B := B) (T := T) nontrivial)) ∧
  (∀ {M A : Type} [Fintype M] [Nonempty M] [Fintype A]
      (u : M → Bool → M) (m₀ : M) (θ : TimeInfiniteD.PrimeTorus) (extra : ℕ → A),
      type_of% (prime_record_return u m₀ θ extra)) ∧
  (type_of% exact_alignment_ae_absent) ∧
  (type_of% no_strict_phase_descent) ∧
  (type_of% (@parity_response)) ∧
  (type_of% (@receiver_code_event)) ∧
  (type_of% (@ReceiverOnset.Basin.clocks_write.{0})) ∧
  (type_of% (@ReceiverOnset.Basin.separate_quiet.{0})) ∧
  (type_of% (@echo_overlap_gap)) ∧
  (type_of% full_record_dense_tail) ∧
  (type_of% (@prime_block_codes)) ∧
  (type_of% (@finite_trace_cannot_repair)) ∧
  (type_of% (@delayed_drive_ambiguity)) ∧
  (type_of% (@delayed_threshold_blind_spot)) ∧
  (type_of% (@annotated_record_bound)) ∧
  (type_of% (@prime_slip_write_window)) ∧
  (type_of% (@phase_ess_stationary)) ∧
  (type_of% (@phase_pair_synchronous)) ∧
  (type_of% (@recovered_response_rises_iff))

/-- **Spine Item 4 — Records:** Clausius entropy production equals KL divergence for Gibbs
relaxation and `(⟨W⟩ - ΔF) / T` for detailed-balance protocols (`GibbsClausius`); Premise P
follows from the Second Law plus fixed finite memory (`RecordPrice.steady_registrar_heat`,
`RecordPrice.record_rate_heat`, `RecordPrice.reversible_copy_free`); clean records on a full
memory require erasure and have no free blank without a prior reset
(`RecordRequiresErasure.record_requires_erasure`, `write_free_only_onto_blank`); finite-dim
quantum measurement is unitary dilation plus partial-trace block pinching with exact von Neumann
entropy jump `S(P(ρ)) - S(ρ) = D(ρ ‖ P(ρ))` (`MeasurementAsErasure`); classical block grouping and
pigeonhole ceiling (`PhysicsSpine.classical_cut`, `PhysicsSpine.measurement_ceiling`); marginal-cut
correlation discard equals coarse entropy increase in bits and discharges `StosszahlansatzBridge`
(`StosszahlFromErasure`); and Planck-grain volume filling collides past the explicit threshold
`a ℓ_P / (4 ln 2)` (`PhysicsSpine.volume_filling_collides_beyond_explicit_size`). -/
def RecordsClause : Prop :=
  (∀ {Ω : Type} [Fintype Ω] [Nonempty Ω] {bath : Landauer.ThermalBath}
      (p : Landauer.ProbDist Ω) (E : Ω → ℝ),
      type_of% (GibbsClausius.relaxation_production_eq_kl (bath := bath) p E)) ∧
  (∀ {Ω : Type} [Fintype Ω] [Nonempty Ω] {bath : Landauer.ThermalBath} {n : ℕ}
      (P_prot : WriteFluctuation.Protocol Ω bath n),
      type_of% (GibbsClausius.equilibrium_production P_prot)) ∧
  (∀ {Cell : Type} [DecidableEq Cell] [Fintype Cell] {bath : Landauer.ThermalBath}
      (R : RecordPrice.FiniteRegistrarRun Cell bath)
      (hSteady : R.IsSteadyCycle) (hUnif : R.UniformCellReset),
      type_of% (RecordPrice.steady_registrar_heat R rfl rfl hSteady hUnif)) ∧
  (∀ {Cell : Type} [DecidableEq Cell] [Fintype Cell] {bath : Landauer.ThermalBath}
      (r : ℝ) (runs : ℝ → RecordPrice.FiniteRegistrarRun Cell bath)
      (hRate : ∀ t : ℝ, 0 < t → r * t ≤ (SteadyRegistrar.writes (runs t).ops : ℝ))
      (hUnif : ∀ t : ℝ, 0 < t → (runs t).UniformCellReset),
      type_of% (RecordPrice.record_rate_heat rfl r runs hRate hUnif)) ∧
  (∀ {Omega O M Cell : Type} [Fintype M] [DecidableEq M] [DecidableEq Cell] [Fintype Cell]
      {bath : Landauer.ThermalBath} (C : TimeFromReversibleWhole.FiniteCut Omega O M)
      (f : O → M) (hClean : RecordRequiresErasure.IsCleanRecord C f) (hM : 2 ≤ Fintype.card M)
      (bridge : RecordRequiresErasure.CleanWriteBridge C Cell bath),
      type_of% (RecordRequiresErasure.record_requires_erasure C f hClean hM bridge)) ∧
  (∀ {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]
      (blk : ι → β) (b₀ : β) (ρ : MeasurementAsErasure.DensityMatrix ι),
      type_of% (MeasurementAsErasure.partialTraceRight_measurementDilation blk b₀ ρ.mat) ∧
      type_of% (MeasurementAsErasure.vonNeumann_pinch_sub_eq_relEnt blk ρ) ∧
      type_of% (MeasurementAsErasure.vonNeumann_pinch_gt_iff blk ρ)) ∧
  (∀ {Ω κ : Type} [Fintype Ω] [Fintype κ] [DecidableEq κ]
      (d : Landauer.ProbDist Ω) (blk : Ω → κ),
      type_of% (PhysicsSpine.classical_cut d blk)) ∧
  (∀ {n k : ℕ} (hk : k < n), type_of% (PhysicsSpine.measurement_ceiling hk)) ∧
  (∀ {A B Cell : Type} [Fintype A] [Fintype B] [DecidableEq Cell] [Fintype Cell]
      {bath : Landauer.ThermalBath} (T : (A × B) ≃ (A × B))
      (pA : Landauer.ProbDist A) (pB : Landauer.ProbDist B)
      (run : RecordPrice.FiniteRegistrarRun Cell bath)
      (hErase : StosszahlFromErasure.mutualInfoBits ((pA.prod pB).mapEquiv T) ≤ run.erasedBits),
      type_of% (StosszahlFromErasure.coarseEntropyIncreaseBits_eq_mutualInfoBits T pA pB) ∧
      type_of% (StosszahlFromErasure.registrar_discarded_correlation_heat_ge T pA pB run hErase)) ∧
  (∀ (a ℓP : ℝ) (ha : 0 < a) (hℓP : 0 < ℓP),
      type_of% (PhysicsSpine.volume_filling_collides_beyond_explicit_size a ℓP ha hℓP))

/-- **Spine Item 5 — Emergent spacetime:**
1. *Atemporal causal partial order & relativity of simultaneity:* every finite acyclic causal graph
   yields a strict partial order (`CausalTime.CausalGraph.isStrictOrder_ancestor`); causal ancestry
   is never reversed by any `LinearTimeExtension` (`CausalTime.causally_related_never_reversed`)
   while any causally unrelated pair admits oppositely ordered extensions
   (`CausalTime.unrelated_events_orderable_oppositely`).
2. *Lorentzian causal cones & boosts:* Einstein's 1905 postulates force Lorentz boosts
   (`Simultaneity.einstein_postulates_force_lorentz_boost`), boosts preserve 1+1 Minkowski future
   light cones while flipping rest-frame simultaneous spacelike pairs
   (`CausalTime.boost_preserves_minkowskiCausalLt`, `CausalTime.minkowski_spacelike_flips`), and
   Physlib's `LorentzGroup d` is the exact isometry group of the Jacobson Minkowski metric
   preserving causal character (`Physlib.Bridges.mem_lorentzGroup_iff_jacobson_isometry`,
   `Physlib.Causality.causalCharacter_invariant`).
3. *Malament spacetime topology (from `P.malament`):* any bijection preserving continuous timelike
   curves in both directions is a homeomorphism.
4. *Unique spatial dimension `d = 3`:* unconditionally selected by Pólya escape plus Gauss-law
   orbital stability (`OrbitStability.stable_dimension_gaussPotential_iff_three`), pinned jointly
   with the `3/4` cascade depth by finite-variance bath collisions
   (`ResetFromCollisions.finite_variance_pins_nine_fourths`), and proved for `P.spatialDim = 3`
   with `hp`, `CleanOverwriteHypothesis`, and horizon registrars discharged
   (`spatialDim_eq_three_of_premises`).
5. *Unruh temperature & Einstein's field equation:* local measurer temperature `ħ c / (2π ℓ)` is
   uniquely fixed by Rindler Gibbs/Bogoliubov mode weights
   (`MeasuredSpacetime.measurer_gibbs_iff_temperature`, `measurer_temperature_unique`), and
   canonical Second-Law horizon ledger balance gives Einstein's field equation with cosmological
   constant `Λ` and `G_N = 1 / (4 ħ η)` (`MeasuredSpacetime.einstein_iff_canonical_landauer_ledgers_balance`).
6. *Cut erasure into horizon geometry:* the full `d = 3` viscous-arrow ordered horizon-area chain
   `horizonArea pc M_bh < (ln 2 / 32) Re^(9/4) l_P² ≤ 4 ln 2 l_P² · I_bits ≤ deltaA k_hor`
   (`viscous_arrow_d3_area_chain_of_premises`, discharging K41, `IsUniformExcess`, `hp`,
   `CleanOverwriteHypothesis`, `StosszahlansatzBridge`, and `H1`). -/
def EmergentSpacetimeClause (P : SpinePremises) : Prop :=
  -- (5a) Atemporal causal partial order and relativity of simultaneity
  (∀ {V : Type} [Fintype V] (G : CausalTime.CausalGraph V),
      IsStrictOrder V G.Ancestor ∧
      (∀ (O₁ O₂ : CausalTime.LinearTimeExtension G) {u v : V},
        G.Ancestor u v → O₁.lin.lt u v ∧ O₂.lin.lt u v ∧ ¬ O₂.lin.lt v u) ∧
      (∀ {a b : V}, G.Unrelated a b →
        ∃ O₁ O₂ : CausalTime.LinearTimeExtension G, O₁.lin.lt a b ∧ O₂.lin.lt b a)) ∧
  -- (5b) Lorentzian causal cones, Einstein 1905 boost uniqueness, and Physlib Lorentz group
  (∀ (v : Simultaneity.Velocity) (E : Simultaneity.EinsteinBoostPostulates v)
      (e : Simultaneity.Event), E.apply e = Simultaneity.boost v e) ∧
  (∀ (v : Simultaneity.Velocity) {e₁ e₂ : Simultaneity.Event},
      CausalTime.minkowskiCausalLt e₁ e₂ →
        CausalTime.minkowskiCausalLt (Simultaneity.boost v e₁) (Simultaneity.boost v e₂)) ∧
  (∀ {e₁ e₂ : Simultaneity.Event} (hdt : e₁.1 = e₂.1) (hdx : e₁.2 < e₂.2),
      type_of% (CausalTime.minkowski_spacelike_flips hdt hdx)) ∧
  (∀ {d : ℕ} (Λ : Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ),
      type_of% (Physlib.Bridges.mem_lorentzGroup_iff_jacobson_isometry Λ)) ∧
  (∀ {d : ℕ} (Λ : Physlib.LorentzGroup d) (u : Fin 1 ⊕ Fin d → ℝ),
      Physlib.Causality.causalCharacter (Λ.1 *ᵥ u) = Physlib.Causality.causalCharacter u) ∧
  -- (5c) Malament timelike-curve topology (from open mathematical premise `P.malament`)
  (∀ f : P.MalamentM₁ ≃ P.MalamentM₂,
      (∀ γ : ℝ → P.MalamentM₁, γ ∈ P.malament.timelikeCurve₁ ↔ (⇑f ∘ γ) ∈ P.malament.timelikeCurve₂) →
      Continuous (⇑f) ∧ Continuous (⇑f.symm)) ∧
  -- (5d) Unique spatial dimension `d = 3` (unconditional + finite-variance 9/4 + discharged from `P`)
  (∀ (d : ℕ) {m k L : ℝ} (hm : 0 < m) (hk : 0 < k) (hL : 0 < L),
      type_of% (OrbitStability.stable_dimension_gaussPotential_iff_three d hm hk hL)) ∧
  (∀ {d : ℕ} (hd : 1 ≤ d) {a dt : ℝ} (ha : 0 < a) (hdt : 0 < dt)
      (lr : ResetFromCollisions.LevyRecurrence d 2) (bath : Landauer.ThermalBath)
      {L_orb mass δ₀ Δv ε dt_cut : ℝ} (hL_orb : 0 < L_orb) (hmass : 0 < mass)
      (hδ₀ : 0 < δ₀) (hΔv : 0 < Δv) (hε : 0 < ε) (hdt_cut : 0 < dt_cut)
      (hMaint : ∃ r₀ : ℝ, 0 < r₀ ∧ deriv (RecordStabilityD3.vEff L_orb (d : ℝ)) r₀ = 0 ∧
        BddAbove (Set.range (RecordMaintenanceCost.maintenanceHeat bath lr.returnProb
          1 r₀ (deriv (deriv (RecordStabilityD3.vEff L_orb (d : ℝ))) r₀)
          mass δ₀ Δv ε dt_cut)))
      (C : K41FromLedger.CascadeLedger)
      (hnu_eq : C.nu = ResetFromCollisions.collisionDiffusivity (a ^ 2) dt)
      {k_d : ℝ} (hk_d : 0 < k_d)
      (hbal : ResetFromCollisions.generalResetRate C.nu 2 k_d =
        1 / K41FromLedger.derivedTau C.eps k_d),
      type_of% (ResetFromCollisions.finite_variance_pins_nine_fourths hd ha hdt lr bath
        (canonicalCleanOverwrite bath) hL_orb hmass hδ₀ hΔv hε hdt_cut hMaint C hnu_eq hk_d
        hbal)) ∧
  (P.spatialDim = 3) ∧
  -- (5e) Unruh temperature & Einstein's field equation from canonical Second-Law ledgers
  (∀ (x : P.Spacetime) (β : ℝ),
      (P.measurerField.measurer x).temperature =
        P.measurerField.ħ * P.measurerField.c / (2 * Real.pi * P.measurerField.ℓ x) ∧
      type_of% (MeasuredSpacetime.measurer_temperature_unique (P.measurerField.measurer x) β)) ∧
  (∃ Λ : ℝ, ∀ x : P.Spacetime,
      P.spacetimeRegion.R x -
          ((1 / 2 : ℝ) * Jacobson.minkowskiTrace (P.spacetimeRegion.R x)) •
            Jacobson.minkowskiMatrix (P.spatialDim + 1) +
        Λ • Jacobson.minkowskiMatrix (P.spatialDim + 1) =
        (8 * Real.pi * Jacobson.newtonG P.measurerField.ħ P.measurerField.η) •
          P.spacetimeRegion.T x) ∧
  -- (5f) Cut erasure into horizon geometry (discharged `d = 3` viscous-arrow ordered area chain)
  ErasureIntoGeometry.OrderedAreaChain
    (BlackHole.horizonArea P.pc P.M_bh)
    ((Real.log 2 / 32) * P.cascade.reynolds ^ ((9 : ℝ) / 4) * BlackHole.planckArea P.pc)
    (4 * Real.log 2 * BlackHole.planckArea P.pc *
      StosszahlFromErasure.coarseEntropyIncreaseBits P.marginalStep P.pA P.pB)
    (P.horMeasurer.deltaA P.horNull)

/-- **Spine Item 6 — Matches observation:**
1. *Quantum Born rule & Bell / Tsirelson anchors:* unique Busch density matrix on QuantumInfo
   `MState` (`Physlib.Bridges.busch_mstate_unique`), classical CHSH `≤ 2` vs quantum `≤ 2√2`
   attained by the Bell state (`TsirelsonBridge`), and loophole-free measured `S ≥ 2.0714`
   certifying Schmidt rank `> 1` (`Anchors.BellCHSH.certifies_schmidt_rank_gt_one`).
2. *Black-hole thermodynamics & LIGO GW150914 / GW250114 anchors:* Schwarzschild Landauer
   evaporation `dE / dN_BH = k_B T_H ln 2` (`BlackHole.evaporation_at_landauer_bound`), Kerr–Newman
   Smarr identity (`KerrNewman.smarr_kerr_newman`), GW150914 remnant Kerr area strictly exceeding
   progenitor sum (`Anchors.AreaTheoremGW150914.kerr_area_sum_lt_remnant_over_box`), and GW250114
   mass lower bound certifying positive area & entropy (`gw250114_initial_pos`).
3. *Optical-clock & torsion-balance anchors:* proper time along broken vs straight worldlines and
   moving optical-clock shift (`Anchors.PathDependentTime.witness_broken_proper_time_lt_straight`,
   `fig2_moving_leg_has_less_proper_time`), plus torsion-balance exclusion of `d = 4` inverse-cube
   gravity over `[52 μm, 3.0 mm]` (`Anchors.InverseSquareLaw.measuredWindow_excludes_d4`).
4. *Cosmology:* First Friedmann equation with unique emergent `Λ`
   (`Cosmology.friedmann_first_equation_of_registration_and_continuity`), exact horizon vacuum
   density `3 c⁴ / (8π G L²)` (`Foundations.horizon_record_vacuum_density_exact`), and cosmic-web
   filament + node mass fraction `1/2` (`CosmologicalDelta.filament_add_node_mass_eq_half`).
5. *Landauer, Szilard, K41 turbulence, and physical-chemistry turnovers:* 2014 feedback-trap
   interval containing `ln 2` and excess `< 0.05 k_B T` (`Anchors.LandauerErasure`), 2010 Szilard
   feedback excess below `k_B T · I` (`Anchors.SzilardEngine`), K41 `-1/3` amplitude law and `3/4`
   cutoff derived from the self-similar single-bath interface (`OneInterface.selfSimilar_derives_k41`),
   and unimodal ENAQT, Kramers, Marcus, and kinetic-proofreading bounds
   (`RegistrationAssistedTransport`). -/
def ObservationMatchClause (P : SpinePremises) : Prop :=
  -- (6a) Busch Born rule & Bell / Tsirelson anchors
  (∀ {ι : Type} [Fintype ι] [DecidableEq ι] (μ : Quantum.EffectProbability ι),
      type_of% (Physlib.Bridges.busch_mstate_unique μ)) ∧
  (∀ {ι : Type} [Fintype ι] (w a0 a1 b0 b1 : ι → ℝ)
      (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
      (ha0 : ∀ i, a0 i = -1 ∨ a0 i = 1) (ha1 : ∀ i, a1 i = -1 ∨ a1 i = 1)
      (hb0 : ∀ i, b0 i = -1 ∨ b0 i = 1) (hb1 : ∀ i, b1 i = -1 ∨ b1 i = 1),
      |∑ i, w i * TsirelsonBridge.chsh (a0 i * b0 i) (a0 i * b1 i)
        (a1 i * b0 i) (a1 i * b1 i)| ≤ 2) ∧
  (∀ {A : Type} [CStarAlgebra A] (M : TsirelsonBridge.CHSHObservables A)
      (φ : A →L[ℂ] ℂ) (_ : ‖φ‖ ≤ 1),
      ‖φ M.operator‖ ≤ 2 * Real.sqrt 2) ∧
  (TsirelsonBridge.bellExpectation TsirelsonBridge.bellObservables.operator =
      ((2 * Real.sqrt 2 : ℝ) : ℂ)) ∧
  (∀ {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
      (ψ : (ι → ℂ) ⊗[ℂ] (κ → ℂ)) (hψ : (RecordRank.pureDensity ψ).trace = 1)
      (A : Fin 2 → RecordRank.BinaryObservable ι) (B : Fin 2 → RecordRank.BinaryObservable κ),
      RecordRank.chsh (RecordRank.quantumCorrelation (RecordRank.pureDensity ψ) A B) = P.bellS →
      1 < Quantum.schmidtRank ψ) ∧
  -- (6b) Black-hole evaporation, Kerr-Newman Smarr, and LIGO GW150914 / GW250114 anchors
  (type_of% (@page_area_cost P.pc P.M_bh)) ∧
  (type_of% (BlackHole.evaporation_at_landauer_bound P.pc P.hM_bh)) ∧
  (∀ {a Q : ℝ} (hsub : a ^ 2 + (KerrNewman.chargeLength P.pc Q) ^ 2 ≤
      (KerrNewman.gravRadius P.pc P.M_bh) ^ 2),
      type_of% (KerrNewman.smarr_kerr_newman P.pc P.hM_bh hsub)) ∧
  (Anchors.AreaTheoremGW150914.kerrArea P.gwM1 P.gwChi1 +
      Anchors.AreaTheoremGW150914.kerrArea P.gwM2 P.gwChi2 <
    Anchors.AreaTheoremGW150914.kerrArea P.gwMf P.gwChif) ∧
  (0 < BlackHole.horizonArea BlackHole.naturalUnits P.gw250114M ∧
    0 < BlackHole.bhEntropy BlackHole.naturalUnits P.gw250114M) ∧
  -- (6c) Optical-clock proper time & torsion-balance inverse-square anchors
  (type_of% Anchors.PathDependentTime.witness_broken_proper_time_lt_straight) ∧
  (type_of% (Anchors.PathDependentTime.fig2_moving_leg_has_less_proper_time
    (-P.opticalClockV ^ 2 / (2 * Anchors.PathDependentTime.siLightSpeed ^ 2))
    P.opticalClockV P.hOpticalClockV rfl)) ∧
  (¬ ∃ k4 : ℝ, 0 ≤ k4 ∧
      P.torsionF (Anchors.InverseSquareLaw.rMinMicron : ℝ) =
        |OrbitStability.centralForce 4 k4 (Anchors.InverseSquareLaw.rMinMicron : ℝ)| ∧
      P.torsionF (Anchors.InverseSquareLaw.rMaxMicron : ℝ) =
        |OrbitStability.centralForce 4 k4 (Anchors.InverseSquareLaw.rMaxMicron : ℝ)|) ∧
  -- (6d) Cosmology: First Friedmann equation, exact horizon vacuum density, and cosmic-web 1/2
  (type_of% (Cosmology.friedmann_first_equation_of_registration_and_continuity
    P.flrw (fun t => canonicalBathRegistrar (Cosmology.apparentBath P.flrw.toFLRWHistory t))
    (fun _ => rfl) P.flrwBalance)) ∧
  (type_of% (Foundations.horizon_record_vacuum_density_exact.{0} P.pc)) ∧
  ((P.cosmicWebMeasure (Unification.CosmicWebAlphabet.classSet .filament)).toReal +
    (P.cosmicWebMeasure (Unification.CosmicWebAlphabet.classSet .node)).toReal = 1 / 2) ∧
  -- (6e) Landauer 2014, Szilard 2010, K41 cascade scaling, and chemistry turnovers
  (type_of% Anchors.LandauerErasure.floor_inside_measured_interval ∧
    P.landauerBath.kT * Real.log 2 ≤ P.landauerProc.heat ∧
    P.landauerProc.heat - P.landauerBath.kT * Real.log 2 < 0.05 * P.landauerBath.kT) ∧
  (P.szilardProc.meanWorkExt ≤ -P.szilardProc.deltaF +
      P.szilardBath.kT * FeedbackBound.mutualInfo P.szilardProc.joint ∧
    P.szilardProc.meanWorkExt + P.szilardProc.deltaF <
      P.szilardBath.kT * FeedbackBound.mutualInfo P.szilardProc.joint) ∧
  (type_of% (OneInterface.selfSimilar_derives_k41 P.selfSimilar.toSelfSimilarInterface) ∧
    P.cascade.cutoffRatio = P.cascade.reynolds ^ ((3 : ℝ) / 4)) ∧
  ((∀ {J Δ : ℝ} (hJ : J ≠ 0) (hΔ : Δ ≠ 0),
      type_of% (RegistrationAssistedTransport.enaqtLorentzian_turnover hJ hΔ)) ∧
    (∀ {k_tst c_ed c_sd : ℝ} (hk : 0 < k_tst) (hed : 0 < c_ed) (hsd : 0 < c_sd),
      type_of% (RegistrationAssistedTransport.kramersTurnover_properties hk hed hsd)) ∧
    (∀ {A lam kT : ℝ} (hA : 0 < A) (hlam : 0 < lam) (hkT : 0 < kT) (dG : ℝ),
      RegistrationAssistedTransport.marcusRate A lam kT dG ≤
        RegistrationAssistedTransport.marcusRate A lam kT (-lam)) ∧
    (∀ {f_eq kT dmu f : ℝ} (hf0 : 0 < f_eq) (hf1 : f_eq < 1) (hkT : 0 < kT)
      (hf_lo : f_eq ^ 2 < f) (hf_hi : f ≤ f_eq)
      (hach : RegistrationAssistedTransport.drivenErrorFloor f_eq kT dmu ≤ f),
      type_of% (RegistrationAssistedTransport.proofreading_sharp_dissipation_bound
        hf0 hf1 hkT hf_lo hf_hi hach)))

/-- **Spine Item 7 — Per-pulse laws:**
1. *Nested pulse contraction & dimensional squeeze:* attractive multi-band oscillator hierarchies
   maximize phase-space contraction precisely at `JointPulse`
   (`NestedPulse.contractionRate_max_iff_jointPulse`) and squeeze all `(∑ N_b) - M` relative phase
   directions to a 1-dimensional neutral kernel (`NestedPulse.pulse_dimensional_squeeze`).
2. *Per-pulse erasure & slow-band time grain:* each pulse merges `K_merge` configurations,
   advancing `cutTime` by `≥ log₂ K_merge` at Landauer heat `≥ k_B T ln 2 · log₂ K_merge`, with
   minimal period `1 / f₀` fixed by the slowest band while fast bands supply `∑_{b>0} (N_b - 1)`
   squeezed relative degrees of freedom (`NestedPulse.slow_pulse_grain_and_fast_info`).
3. *Page–Wootters relational evolution vs. paid clock registration:* stationary `H_tot Ψ = 0`
   states carry exact unitary relational evolution `ψ(t + 1) = U_s ψ(t)` at zero Landauer cost when
   unread (`StationaryWholeClock.pageWootters_relational_evolution`,
   `unregistered_relational_time_zero_cost_no_arrow`), while reading the clock into a full register
   block-diagonalises the state and pays `≥ k_B T ln 2 · H₂` (`clock_registration_pinch_and_heat`). -/
def PerPulseLawsClause : Prop :=
  (∀ {M : ℕ} {N : Fin M → ℕ} (hN : ∀ b, 1 ≤ N b) {q : ℕ}
      {K : Fin M → ℝ} (hK : ∀ b, 0 < K b) {J : Fin (M - 1) → ℝ} (hJ : ∀ e, 0 < J e)
      (ω θ : NestedPulse.NestedPhase N),
      type_of% (NestedPulse.contractionRate_max_iff_jointPulse hN q hK hJ ω θ)) ∧
  (∀ {M : ℕ} (hM : 1 ≤ M) {N : Fin M → ℕ} (hN2 : ∀ b, 2 ≤ N b) {q : ℕ}
      (hndiv : ∀ e : Fin (M - 1), ¬ (N (NestedPulse.bandLo e) ∣ q))
      {K : Fin M → ℝ} (hK : ∀ b, 0 < K b) {J : Fin (M - 1) → ℝ} (hJ : ∀ e, 0 < J e)
      {θ : NestedPulse.NestedPhase N} (hPulse : NestedPulse.JointPulse q θ),
      type_of% (NestedPulse.pulse_dimensional_squeeze hM hN2 hndiv hK hJ hPulse)) ∧
  (∀ {M : ℕ} (hM : 1 ≤ M) {N : Fin M → ℕ} (hN : ∀ b, 1 ≤ N b)
      {f₀ : ℝ} (hf₀ : 0 < f₀) {q : ℕ} (hq : 1 < q)
      {Omega O M_mem Cell : Type} [Fintype M_mem] [Nonempty M_mem] [DecidableEq Cell] [Fintype Cell]
      {bath : Landauer.ThermalBath}
      (W : TimeFromReversibleWhole.ReversibleWhole Omega)
      (C : TimeFromReversibleWhole.FiniteCut Omega O M_mem)
      (bridge : TimeFromReversibleWhole.CutThermodynamicBridge W C Cell bath)
      {t₀ K_merge n : ℕ} (hK : 1 ≤ K_merge) (hn : 1 ≤ n)
      (hSat : Fintype.card M_mem ≤ TimeFromReversibleWhole.histCount W C t₀)
      (hBranch : ∀ k < n,
        TimeFromReversibleWhole.histCount W C (t₀ + k) * K_merge ≤
          TimeFromReversibleWhole.histCount W C (t₀ + k + 1)),
      type_of% (NestedPulse.slow_pulse_grain_and_fast_info hM hN hf₀ hq W C bridge hK hn hSat
        hBranch)) ∧
  (∀ {σ : Type} [Fintype σ] [DecidableEq σ] (c : ℕ) [NeZero c] {H_s : Matrix σ σ ℂ}
      (hHs : H_s.IsHermitian) {Ψ : ZMod c × σ → ℂ}
      (hWdW : StationaryWholeClock.totalHamiltonian c H_s *ᵥ Ψ = 0),
      type_of% (StationaryWholeClock.pageWootters_relational_evolution c hHs hWdW)) ∧
  (∀ {σ Src : Type} [Fintype σ] [DecidableEq σ] [Fintype Src] (c : ℕ) [NeZero c]
      (bath : Landauer.ThermalBath) (ρ : MeasurementAsErasure.DensityMatrix (ZMod c × σ))
      (pSrc : Landauer.ProbDist Src) (read : Src → ZMod c),
      type_of% (StationaryWholeClock.clock_registration_pinch_and_heat c bath ρ pSrc read)) ∧
  (∀ {σ : Type} [Fintype σ] [DecidableEq σ] (c : ℕ) [NeZero c] {H_s : Matrix σ σ ℂ}
      (hHs : H_s.IsHermitian) (hComm : StationaryWholeClock.ClockCommensurate c hHs)
      (ψ₀ : σ → ℂ) (hNorm : ∑ s : σ, ‖ψ₀ s‖ ^ 2 = 1) (bath : Landauer.ThermalBath),
      type_of% (StationaryWholeClock.unregistered_relational_time_zero_cost_no_arrow c hHs hComm
        ψ₀ hNorm bath))

/-- **Canonical Capstone Theorem (`emergent_spacetime`):**
One seven-clause conjunction stating the whole spine of `nine-fourths` from `SpinePremises`:
1. **Bulk (`BulkClause P`):** high-dimensional reversible whole with no global clock and no finite
   separated-product record;
2. **Fixed sector (`FixedSectorClause`):** clock-shift invariants are closed loop products and
   determine semisimple wholes up to conjugacy;
3. **Mobile sector (`MobileSectorClause`):** finite cuts generate an update-sensitive thermodynamic
   arrow, overflow forces bounded-advantage compressing codes, and the past leaves which merge
   occurs undetermined;
4. **Records (`RecordsClause`):** Landauer heat follows from the Second Law and finite memory,
   clean records require erasure, quantum measurement is unitary dilation plus partial-trace
   pinching, and marginal cuts discharge the Stosszahlansatz;
5. **Emergent spacetime (`EmergentSpacetimeClause P`):** atemporal causal partial orders,
   relativity of simultaneity, Lorentzian light cones and Physlib Lorentz-group isometry,
   Malament timelike-curve topology, unique spatial dimension `d = 3` (with `hp` and
   `CleanOverwriteHypothesis` discharged), Unruh temperature and Einstein's field equation from
   canonical Second-Law horizon ledgers, and the discharged `d = 3` viscous-arrow ordered
   horizon-area chain;
6. **Matches observation (`ObservationMatchClause P`):** Busch Born rule, Tsirelson / Bell-CHSH
   Schmidt-rank certification, Schwarzschild/Kerr–Newman thermodynamics and LIGO GW150914 /
   GW250114 area-law comparisons, optical-clock proper time, torsion-balance `d = 4` exclusion,
   First Friedmann equation with emergent `Λ`, horizon vacuum density, cosmic-web `1/2` fraction,
   Landauer 2014 and Szilard 2010 anchors, K41 `-1/3` and `3/4` cascade laws, and ENAQT / Kramers /
   Marcus / kinetic-proofreading turnovers;
7. **Per-pulse laws (`PerPulseLawsClause`):** nested multi-band dimensional squeeze at
   `JointPulse`, per-pulse erasure and slow-band time grain, and Page–Wootters relational evolution
   versus paid clock registration.

Uses only Lean's three standard foundations (`propext`, `Classical.choice`, `Quot.sound`). -/
theorem emergent_spacetime (P : SpinePremises) :
    BulkClause P ∧
    FixedSectorClause ∧
    MobileSectorClause ∧
    RecordsClause ∧
    EmergentSpacetimeClause P ∧
    ObservationMatchClause P ∧
    PerPulseLawsClause := by
  have hd3 : P.spatialDim = 3 := spatialDim_eq_three_of_premises P
  have hd3_ge : 3 ≤ P.spatialDim + 1 := by omega
  have hEin :
      ∃ Λ : ℝ, ∀ x : P.Spacetime,
        P.spacetimeRegion.R x -
            ((1 / 2 : ℝ) * Jacobson.minkowskiTrace (P.spacetimeRegion.R x)) •
              Jacobson.minkowskiMatrix (P.spatialDim + 1) +
          Λ • Jacobson.minkowskiMatrix (P.spatialDim + 1) =
          (8 * Real.pi * Jacobson.newtonG P.measurerField.ħ P.measurerField.η) •
            P.spacetimeRegion.T x :=
    (MeasuredSpacetime.einstein_iff_canonical_landauer_ledgers_balance hd3_ge P.spacetimeRegion
      P.measurerField).mp P.ledgersBalance
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Item 1: Bulk
    exact ⟨Simultaneity.no_central_clock,
      Simultaneity.not_exists_central_clock_4d,
      fun d _ => Physlib.Bridges.no_lorentzGroup_invariant_clock d,
      fun hn => ⟨QuantumClassical.matMulLaw_carriesWhole hn, Whole.cuts_do_not_fix_whole hn⟩,
      ⟨InfiniteWhole.fullSymTriadLaw_no_finite_borderRank,
        InfiniteWhole.infMatMulLaw_borderRank_eq_top⟩,
      ⟨OmegaUpper.separatedOmega_le_nine_fourths ℝ,
        OmegaUpper.externalOmegaNineFourths_implies_omega_eq_nine_fourths P.omegaLower⟩,
      fun bath pBool =>
        StationaryWholeClock.contrast_identity_vs_nontrivial_reversible_evolution bath pBool,
      by intro X _ μ _ T hT U hU; exact ReversibleSurvival.recurrence hT hU⟩
  · -- Item 2: Fixed sector
    exact ⟨fun F => Clocks.shiftInvariant_iff_factors_through_cycles F,
      fun hn => Clocks.exists_noninvariant_entry_of_card_ge_two (by simpa using hn),
      fun hn α β => QuantumClassical.pairDataLaw_dichotomy hn α β,
      fun n _ p => Quantum.clockRecord_iff_closedLoops p,
      fun A B hA hB h => LoopsDetermine.loopRecords_determine_up_to_conjugacy A B hA hB h,
      fun n _ F B hF s t =>
        ⟨Quantum.lax_isospectral hF s t, fun k => Quantum.lax_trace_powers hF k s t⟩⟩
  · -- Item 3: Mobile sector
    exact ⟨fun W C m₀ hPers model =>
        TimeFromReversibleWhole.arrow_at_the_cut_forward W C m₀ hPers model,
      fun W hArrow C m₀ hPers model =>
        TimeFromReversibleWhole.arrow_at_the_cut_injective W hArrow C m₀ hPers model,
      fun encode overflow => Premises.P'.forced encode overflow,
      fun bath hcap overflow => Premises.H2'.minimum bath hcap overflow,
      fun F => FeedbackBound.feedback_work_bound F,
      fun hc closed replay hE₀ hE₁ replayDist hReplay =>
        FeedbackBound.steering_advantage_le_info hc closed replay hE₀ hE₁ replayDist hReplay,
      fun past bath hcap overflow =>
        ⟨Premises.FW.not_which past bath hcap overflow,
          Premises.FW.no_selection_from_record past bath hcap overflow⟩,
      fun nontrivial => Premises.FW.no_self_record nontrivial,
      fun u m₀ θ extra => prime_record_return u m₀ θ extra,
      exact_alignment_ae_absent, no_strict_phase_descent, @parity_response, @receiver_code_event,
      @ReceiverOnset.Basin.clocks_write.{0}, @ReceiverOnset.Basin.separate_quiet.{0},
      @echo_overlap_gap, full_record_dense_tail, @prime_block_codes, @finite_trace_cannot_repair,
      @delayed_drive_ambiguity, @delayed_threshold_blind_spot,
      @annotated_record_bound, @prime_slip_write_window,
      @phase_ess_stationary, @phase_pair_synchronous, @recovered_response_rises_iff⟩
  · -- Item 4: Records
    exact ⟨fun p E => GibbsClausius.relaxation_production_eq_kl p E,
      fun P_prot => GibbsClausius.equilibrium_production P_prot,
      fun R hSteady hUnif => RecordPrice.steady_registrar_heat R rfl rfl hSteady hUnif,
      fun r runs hRate hUnif => RecordPrice.record_rate_heat rfl r runs hRate hUnif,
      fun C f hClean hM bridge => RecordRequiresErasure.record_requires_erasure C f hClean hM bridge,
      fun blk b₀ ρ =>
        ⟨MeasurementAsErasure.partialTraceRight_measurementDilation blk b₀ ρ.mat,
          MeasurementAsErasure.vonNeumann_pinch_sub_eq_relEnt blk ρ,
          MeasurementAsErasure.vonNeumann_pinch_gt_iff blk ρ⟩,
      fun d blk => PhysicsSpine.classical_cut d blk,
      fun hk => PhysicsSpine.measurement_ceiling hk,
      fun T pA pB run hErase =>
        ⟨StosszahlFromErasure.coarseEntropyIncreaseBits_eq_mutualInfoBits T pA pB,
          StosszahlFromErasure.registrar_discarded_correlation_heat_ge T pA pB run hErase⟩,
      fun a ℓP ha hℓP => PhysicsSpine.volume_filling_collides_beyond_explicit_size a ℓP ha hℓP⟩
  · -- Item 5: Emergent spacetime
    exact ⟨fun G =>
        ⟨G.isStrictOrder_ancestor,
          fun O₁ O₂ _ _ hanc => CausalTime.causally_related_never_reversed G O₁ O₂ hanc,
          fun hunrel => CausalTime.unrelated_events_orderable_oppositely G hunrel⟩,
      fun v E e => Simultaneity.einstein_postulates_force_lorentz_boost v E e,
      fun v _ _ hc => CausalTime.boost_preserves_minkowskiCausalLt v hc,
      fun hdt hdx => CausalTime.minkowski_spacelike_flips hdt hdx,
      fun Λ => Physlib.Bridges.mem_lorentzGroup_iff_jacobson_isometry Λ,
      fun Λ u => Physlib.Causality.causalCharacter_invariant u Λ.2,
      P.malament.timelikeCurves_determine_topology P.hMalamentDist,
      fun d _ _ _ hm hk hL => OrbitStability.stable_dimension_gaussPotential_iff_three d hm hk hL,
      fun hd _ _ ha hdt lr bath _ _ _ _ _ _ hL_orb hmass hδ₀ hΔv hε hdt_cut hMaint C hnu_eq _ hk_d
          hbal =>
        ResetFromCollisions.finite_variance_pins_nine_fourths hd ha hdt lr bath
          (canonicalCleanOverwrite bath) hL_orb hmass hδ₀ hΔv hε hdt_cut hMaint C hnu_eq hk_d hbal,
      hd3,
      fun x β =>
        ⟨MeasuredSpacetime.measurer_temperature (P.measurerField.measurer x),
          MeasuredSpacetime.measurer_temperature_unique (P.measurerField.measurer x) β⟩,
      hEin,
      viscous_arrow_d3_area_chain_of_premises P⟩
  · -- Item 6: Matches observation
    exact ⟨fun μ => Physlib.Bridges.busch_mstate_unique μ,
      fun w a0 a1 b0 b1 hw hsum ha0 ha1 hb0 hb1 =>
        TsirelsonBridge.classical_chsh_average_le w a0 a1 b0 b1 hw hsum ha0 ha1 hb0 hb1,
      fun M φ hφ => M.norm_expectation_le φ hφ,
      TsirelsonBridge.bell_chsh_eq,
      fun ψ hψ A B hrepro =>
        Anchors.BellCHSH.certifies_schmidt_rank_gt_one ψ hψ A B P.hBellS hrepro,
      @page_area_cost P.pc P.M_bh, BlackHole.evaporation_at_landauer_bound P.pc P.hM_bh,
      fun hsub => KerrNewman.smarr_kerr_newman P.pc P.hM_bh hsub,
      Anchors.AreaTheoremGW150914.kerr_area_sum_lt_remnant_over_box
        P.hGwM1Lo P.hGwM1Hi P.hGwM2Lo P.hGwM2Hi P.hGwMfLo
        P.hGwChi1Lo P.hGwChi1Hi P.hGwChi2Lo P.hGwChi2Hi P.hGwChifLo P.hGwChifHi,
      Anchors.AreaTheoremGW150914.gw250114_initial_pos P.hGw250114M,
      Anchors.PathDependentTime.witness_broken_proper_time_lt_straight,
      Anchors.PathDependentTime.fig2_moving_leg_has_less_proper_time
        (-P.opticalClockV ^ 2 / (2 * Anchors.PathDependentTime.siLightSpeed ^ 2))
        P.opticalClockV P.hOpticalClockV rfl,
      Anchors.InverseSquareLaw.measuredWindow_excludes_d4
        P.hTorsionK3 P.hTorsionEps P.torsionF P.hTorsionFitLo P.hTorsionFitHi,
      Cosmology.friedmann_first_equation_of_registration_and_continuity
        P.flrw (fun t => canonicalBathRegistrar (Cosmology.apparentBath P.flrw.toFLRWHistory t))
        (fun _ => rfl) P.flrwBalance,
      Foundations.horizon_record_vacuum_density_exact.{0} P.pc,
      CosmologicalDelta.filament_add_node_mass_eq_half
        P.cosmicWebMeasure P.cosmicWebNeg P.cosmicWebSing,
      ⟨Anchors.LandauerErasure.floor_inside_measured_interval,
        Anchors.LandauerErasure.heat_excess_lt_of_assumed_ceiling
          P.landauerProc P.landauerBlank P.hLandauerInit P.hLandauerFinal P.hLandauerCeil⟩,
      Anchors.SzilardEngine.measured_excess_below_feedback_bound
        P.szilardProc P.hSzilardJoint P.hSzilardCeil,
      ⟨OneInterface.selfSimilar_derives_k41 P.selfSimilar.toSelfSimilarInterface,
        OneInterface.selfSimilarCutoff_ratio_eq P.selfSimilar⟩,
      ⟨fun hJ hΔ => RegistrationAssistedTransport.enaqtLorentzian_turnover hJ hΔ,
        fun hk hed hsd => RegistrationAssistedTransport.kramersTurnover_properties hk hed hsd,
        fun hA hlam hkT dG => RegistrationAssistedTransport.marcusRate_le_peak hA hlam hkT dG,
        fun hf0 hf1 hkT hf_lo hf_hi hach =>
          RegistrationAssistedTransport.proofreading_sharp_dissipation_bound
            hf0 hf1 hkT hf_lo hf_hi hach⟩⟩
  · -- Item 7: Per-pulse laws
    exact ⟨fun hN q _ hK _ hJ ω θ => NestedPulse.contractionRate_max_iff_jointPulse hN q hK hJ ω θ,
      fun hM _ hN2 _ hndiv _ hK _ hJ _ hPulse =>
        NestedPulse.pulse_dimensional_squeeze hM hN2 hndiv hK hJ hPulse,
      by
        intro M hM N hN f₀ hf₀ q hq Omega O M_mem Cell _ _ _ _ bath W C bridge t₀ K_merge n hK hn
          hSat hBranch
        exact NestedPulse.slow_pulse_grain_and_fast_info hM hN hf₀ hq W C bridge hK hn hSat hBranch,
      by
        intro σ _ _ c _ H_s hHs Ψ hWdW
        exact StationaryWholeClock.pageWootters_relational_evolution c hHs hWdW,
      fun c _ bath ρ pSrc read =>
        StationaryWholeClock.clock_registration_pinch_and_heat c bath ρ pSrc read,
      by
        intro σ _ _ c _ H_s hHs hComm ψ₀ hNorm bath
        exact StationaryWholeClock.unregistered_relational_time_zero_cost_no_arrow
          c hHs hComm ψ₀ hNorm bath⟩

end

/-! ## Section 5: Legacy `Chain` / `LaterBridges` Bundles (Preserved for Compatibility)

For the canonical seven-item capstone discharging `RecordPrice`, `PolyaReturns`, `OneInterface`,
`StosszahlFromErasure`, `Unruh`, and `OmegaUpper`, use `Unification.Spine.emergent_spacetime`.
The declarations below are preserved under their original public names. -/

/-- **Turbulent record against a horizon.** Under H1 the record of a turbulent flow holds at
least `Re^(9/4)` cells (Kolmogorov 1941). If that exceeds the Bekenstein–Hawking capacity
of a Schwarzschild horizon of mass `M`, then any registrar working at the Hawking
temperature writes the record with Gibbs bit entropy above the horizon entropy, and pays
more heat than the Smarr budget `M c² / 2`. Inputs: H1, Landauer (in `Registration`),
Bekenstein–Hawking and Smarr (in `BlackHole`). -/
theorem turbulent_record_exceeds_horizon {Cell : Type*} {flow : Hinge.Flow Cell}
    (h1 : Hinge.H1 flow) (pc : BlackHole.PhysicalConstants) {M : ℝ} (hM : 0 < M)
    (reg : Registration.Registrar Cell) (hTemp : reg.kT = pc.kB * BlackHole.hawkingTemp pc M)
    (hcap : BlackHole.bhBits pc M < flow.scaling.Re ^ ((9 : ℝ) / 4)) :
    BlackHole.bhEntropy pc M < (flow.record.card : ℝ) * (pc.kB * Real.log 2) ∧
      BlackHole.massEnergy pc M / 2 < reg.recordHeat flow.record := by
  have cap := PhysicsSpine.horizon_record_budget pc hM reg hTemp flow.record
  have excess := hcap.trans_le
    (Hinge.record_card_ge_re_nine_fourths _ _ h1.record_resolves_kolmogorov)
  rw [cap.2.2.1] at excess
  exact (cap.2.1 excess).symm

/-- **Turbulent record against a rotating, charged horizon.** Extending
`turbulent_record_exceeds_horizon` from Schwarzschild to subextremal Kerr–Newman (`a² + q² < m²`):
once `Re^(9/4)` exceeds `KerrNewman.knBits`, any registrar at the Kerr–Newman Hawking temperature
writes `flow.record` with Gibbs bit entropy above `knEntropy` and pays strictly more heat than the
work-adjusted Smarr thermal budget `(M c² - 2 Ω_H J - Φ_H Q) / 2`. -/
theorem turbulent_record_exceeds_kerrNewman {Cell : Type*} {flow : Hinge.Flow Cell}
    (h1 : Hinge.H1 flow) (pc : BlackHole.PhysicalConstants) {M a Q : ℝ} (hM : 0 < M)
    (hsub : a ^ 2 + (KerrNewman.chargeLength pc Q) ^ 2 < (KerrNewman.gravRadius pc M) ^ 2)
    (reg : Registration.Registrar Cell)
    (hTemp : reg.kT = pc.kB * KerrNewman.knTemp pc M a (KerrNewman.chargeLength pc Q))
    (hcap : KerrNewman.knBits pc M a (KerrNewman.chargeLength pc Q) <
      flow.scaling.Re ^ ((9 : ℝ) / 4)) :
    let q := KerrNewman.chargeLength pc Q
    KerrNewman.knEntropy pc M a q < (flow.record.card : ℝ) * (pc.kB * Real.log 2) ∧
      (BlackHole.massEnergy pc M - 2 * KerrNewman.horizonOmega pc M a q * (M * a * pc.c) -
        KerrNewman.horizonPhi pc M a q Q * Q) / 2 < reg.recordHeat flow.record :=
  (KerrNewman.kn_horizon_capacity_cap pc hM hsub reg hTemp flow.record).1
    (hcap.trans_le
      (Hinge.record_card_ge_re_nine_fourths _ _ h1.record_resolves_kolmogorov))

/-- **The turbulent truncation inside the continuum.** The Fourier truncation of any H1 flow
is a restriction of the continuum symmetric triad law, and that law has no finite border
rank: the finite whole the flow carries is a cut of a whole with no finite record. -/
theorem turbulent_truncation_in_continuum {Cell : Type*} (flow : Hinge.Flow Cell) :
    InfiniteWhole.IsRestriction (InfiniteWhole.truncSymTriadLaw flow.trunc)
        InfiniteWhole.fullSymTriadLaw ∧
      ∀ r : ℕ, ¬ InfiniteWhole.HasBorderRankLe r InfiniteWhole.fullSymTriadLaw :=
  ⟨InfiniteWhole.truncSymTriadLaw_isRestriction_full flow.trunc,
    InfiniteWhole.fullSymTriadLaw_no_finite_borderRank⟩

/-- The bridges proved after `Chain.unification`, for one H1 flow and one registrar. Each
field names the theorem that proves it; `type_of%` makes the field exactly that theorem's
statement, so nothing is restated by hand. See `emergent_spacetime` for the canonical
seven-item capstone. -/
structure LaterBridges {Cell : Type*} {flow : Hinge.Flow Cell} (h1 : Hinge.H1 flow)
    (M_reg : Landauer.MemoryRegistrarModel Cell) (X : Type*) [MetricSpace X] : Prop where
  /-- (5) Quantum description (`Quantum.galerkin_quantum`): clock records are closed loops,
  states are density matrices, the Born rule, unitary von Neumann dynamics with
  `ħ_N = 2π/N`, conserved Casimirs, the multiplication-tensor rank gap, and a state
  prepared from this flow's own triangle content. -/
  quantum : Quantum.FiniteQuantumLaws 2 (Triads.nsSlicesC flow.trunc)
  /-- (6) No finite record (`InfiniteWhole`): this flow's truncation is a cut of the
  continuum law, which has no finite border rank. -/
  continuum : InfiniteWhole.IsRestriction (InfiniteWhole.truncSymTriadLaw flow.trunc)
      InfiniteWhole.fullSymTriadLaw ∧
    ∀ r : ℕ, ¬ InfiniteWhole.HasBorderRankLe r InfiniteWhole.fullSymTriadLaw
  /-- (6') In the registrar of bridge 2, recording the continuum at a bounded rate costs
  unbounded heat and unbounded time (`continuum_registration_heat_and_time_unbounded`). -/
  continuumHeat : ∀ (ch : InfiniteWhole.BoundedRateChannel) (Q T_max : ℝ),
    type_of% (InfiniteWhole.continuum_registration_heat_and_time_unbounded
      M_reg.toRegistrar ch Q T_max)
  /-- (7) Metatime is necessary (`Metatime.metatime_from_nine_fourths`): on any continuous
  arc of change, a registered clock misses a stretch of positive measure; no count-based
  parameter orders the change; and writing this flow's record takes at least
  `Re^(9/4)/B` of the clock's own time. -/
  metatime : ∀ (x : ℝ → X) (C : Metatime.RegisteredClock) {a b : ℝ} (hab : a < b)
    (hx : ContinuousOn x (Icc a b)) (hne : x a ≠ x b),
    type_of% (Metatime.metatime_from_nine_fourths h1 x C hab hx hne)
  /-- (8) Collapse (`Collapse.collapse_ends_registered_time`), for every readout obeying
  premise P. An interpretation of collapse; no dynamics connects its two limits. -/
  collapse : ∀ model : Collapse.CollapseReadout,
    type_of% (Collapse.collapse_ends_registered_time h1 model)
  /-- (9) A horizon cannot hold this flow's record within its Smarr budget once
  `Re^(9/4)` exceeds its Bekenstein–Hawking bits (`turbulent_record_exceeds_horizon`). -/
  horizonRecord : ∀ (pc : BlackHole.PhysicalConstants) {M : ℝ} (hM : 0 < M)
    (reg : Registration.Registrar Cell)
    (hTemp : reg.kT = pc.kB * BlackHole.hawkingTemp pc M)
    (hcap : BlackHole.bhBits pc M < flow.scaling.Re ^ ((9 : ℝ) / 4)),
    type_of% (turbulent_record_exceeds_horizon h1 pc hM reg hTemp hcap)
  /-- (10) Along the Schwarzschild equilibrium family `dE/dN_BH = k_B T_H ln 2`, realised by an
  ideal one-bit erasure at `T_H` with zero excess entropy
  (`BlackHole.evaporation_at_landauer_bound`). Independent of the flow. -/
  evaporation : ∀ (pc : BlackHole.PhysicalConstants) {M : ℝ} (hM : 0 < M),
    type_of% (BlackHole.evaporation_at_landauer_bound pc hM)
  /-- (11) Counting as a code (`Primes.primes_bridge`): unique factorisation as an
  infinite-dimensional code with a rate-independent shadow, the Riemann gas, and the
  matrix Euler product over closed walks. Independent of the flow. -/
  primes : ∀ {β : ℝ} (hβ : 1 < β) (Mp : Landauer.MemoryRegistrarModel Nat.Primes)
    (S : Finset Nat.Primes) {V : Type} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (u : Clocks.ClockShift V ℝ) {k : ℕ} (hk : 0 < k),
    type_of% (Primes.primes_bridge hβ Mp S A u hk)
  /-- (12) The ideal matrix fluid is a quantum system (`Correspondence.fluid_is_quantum`):
  one correspondence, conjugation by the fluid's own transport, makes its state a density
  matrix obeying the von Neumann equation with `ħ_N = 2π/N`, its Casimirs conserved records
  and its transported interventions the effects, with constant Born probabilities. -/
  fluidQuantum : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (F : Correspondence.ZeitlinFluid ι) (G : Correspondence.Propagator F)
    {f : Matrix ι ι ℂ → Matrix ι ι ℂ} (hf : Correspondence.ConjEquivariant f)
    (hpos : (f (F.hamiltonian 0)).PosSemidef) (htr : (f (F.hamiltonian 0)).trace ≠ 0),
    type_of% (Correspondence.fluid_is_quantum F G hf hpos htr)
  /-- (13) Viscosity decoheres (`Correspondence.ViscousZeitlinFluid.viscosity_decoheres`):
  across any instant where the viscous term acts, enstrophy strictly falls, no unitary
  conjugation links the endpoints, the spectrum changes and purity strictly falls. -/
  viscosity : ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
    (F : Correspondence.ViscousZeitlinFluid ι) {a b t₀ : ℝ} (ha : a < t₀) (hb : t₀ < b)
    (hL : F.L (F.W t₀) ≠ 0) {ε : ℝ} (hε : ε ≠ 0)
    (hc : (1 + (ε : ℂ) • F.hamiltonian 0).trace ≠ 0),
    type_of% (F.viscosity_decoheres ha hb hL hε hc)
  /-- (14) Synchronisation without records, vector form
  (`Synchrony.CoupledPair.pair_synchronises_without_records`): the synchrony error decays as
  `e^{−2κt}` while a clocked readout of the mean below threshold writes nothing and costs no
  registration heat; the coupling's energy is accounted for separately. -/
  pairSync : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Synchrony.CoupledPair E) (R : Synchrony.ClockedReadout (E × E))
    (hR : R.monitor = Synchrony.CoupledPair.meanMonitor) (hbelow : ‖S.mean 0‖ < R.threshold)
    (reg : Registration.Registrar ℝ),
    type_of% (S.pair_synchronises_without_records R hR hbelow reg)
  /-- (15) Two matrix wholes synchronise dynamically (`Synchrony.wholes_synchronise_dynamically`),
  with the separating-test witness of each law supplied by this flow's H1
  (`Synchrony.separatingWitness_of_hinge`) whenever the flow's response slices restrict to it. -/
  wholesSync : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (S : Synchrony.CoadvectedPair ι)
    {U : ℝ → Matrix ι ι ℂ} (hU : ∀ t, HasDerivAt U (S.B t * U t) t) (h0 : U 0 = 1)
    (L₁ L₂ : InfiniteWhole.TrilinearLaw (Matrix ι ι ℂ) (Matrix ι ι ℂ) (Matrix ι ι ℂ))
    (hres₁ : InfiniteWhole.IsRestriction
      (InfiniteWhole.sliceTripleLaw (Triads.nsSlicesR flow.trunc)) L₁)
    (hres₂ : InfiniteWhole.IsRestriction
      (InfiniteWhole.sliceTripleLaw (Triads.nsSlicesR flow.trunc)) L₂),
    type_of% (Synchrony.wholes_synchronise_dynamically S hU h0 L₁ L₂
      (Synchrony.separatingWitness_of_hinge h1 hres₁)
      (Synchrony.separatingWitness_of_hinge h1 hres₂))
  /-- (16) Scope of the heat bound (`SteadyRegistrar.steady_registration_heat`), in the bath of
  bridge 2's registrar: a finite memory in steady state pays `≥ (w − C) kT ln 2`, tending to
  `kT ln 2` per event; with memory at least `w`, zero heat is possible. -/
  steadyHeat : ∀ {C : Type} [DecidableEq C] [Fintype C] [Nonempty C],
    type_of% (SteadyRegistrar.steady_registration_heat (Cell := C) M_reg.bath)
  /-- Exact cycle validation on the registrar's cells. A batch of writes followed by
  its resets in reverse succeeds precisely for distinct, initially blank addresses,
  and restores the occupied set. For bit-addressed inputs the list-distinctness
  companion gives a circuit-size lower bound for deciding this condition. -/
  registrarCycleValidity : ∀ [DecidableEq Cell] (xs : List Cell) (s final : Finset Cell),
    type_of% (SteadyRegistrar.run_roundTrip_iff xs s final)
  /-- (16b) Bounded memory does not evade `ω = 9/4`
  (`SteadyRegistrar.bounded_whole_ratio_tendsto`): runs on one fixed finite memory whose write
  counts carry a `WholeProductScaling` whole have reset-heat over the `n²` cut's Landauer heat
  tending to `+∞`. The capacity enters only as `|Cell| / n²`. -/
  boundedRatio : ∀ {C : Type} [DecidableEq C] [Fintype C]
    (runs : ℕ → SteadyRegistrar.SteadyRegistrar C) (W : Registration.WholeProductScaling)
    (hwrite : ∀ n, W.r n ≤ (SteadyRegistrar.writes (runs n).ops : ℝ)),
    type_of% (SteadyRegistrar.bounded_whole_ratio_tendsto runs W hwrite)
  /-- (17) Fourier phase statistics and surrogate zero-cascade (`PhaseCascade.phase_cascade_synthesis`),
  on this flow's truncation: translation averaging kills single-mode phases and open triples while
  preserving closed triads, forward cascade requires coherent cross-cutoff closed triads,
  phase-randomised and sign-symmetric spectrum-matched ensembles have zero expected cascade,
  viscosity damps net high-scale power, and 1D collinear shear collapses to `S = 0` against this
  flow's `S ≠ 0`. -/
  phaseCascade : ∀ (regime : PhaseCascade.InertialCascadeRegime flow),
    type_of% (PhaseCascade.phase_cascade_synthesis regime)
  /-- (18) Rotating and charged Kerr–Newman horizons (`turbulent_record_exceeds_kerrNewman`,
  `KerrNewman.smarr_kerr_newman`, `KerrNewman.kn_evaporation_at_landauer_bound`): this flow's
  record against the work-adjusted Kerr–Newman Smarr budget, the general Smarr identity, and
  `∂E/∂N_BH|_{J,Q} = k_B T_H ln 2` along the subextremal equilibrium family. -/
  kerrNewman : ∀ (pc : BlackHole.PhysicalConstants) {M a Q : ℝ} (hM : 0 < M)
    (hsub : a ^ 2 + (KerrNewman.chargeLength pc Q) ^ 2 < (KerrNewman.gravRadius pc M) ^ 2)
    (reg : Registration.Registrar Cell)
    (hTemp : reg.kT = pc.kB * KerrNewman.knTemp pc M a (KerrNewman.chargeLength pc Q))
    (hcap : KerrNewman.knBits pc M a (KerrNewman.chargeLength pc Q) <
      flow.scaling.Re ^ ((9 : ℝ) / 4)),
    type_of% (turbulent_record_exceeds_kerrNewman h1 pc hM hsub reg hTemp hcap) ∧
      type_of% (KerrNewman.smarr_kerr_newman pc hM hsub.le) ∧
      type_of% (KerrNewman.kn_evaporation_at_landauer_bound pc hM hsub)
  /-- (19) Quantum code-shadow decoupling of this flow's prepared triangle state and the
  Bekenstein–Hawking Rényi-2 Page-curve bound (`PageCurve.codeShadow_hides_triangleDensity`,
  `PageCurve.bhBits_page_time_cap`). -/
  pageCurve : ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (Q : PageCurve.QuantumCodeShadow (Fin 2) A B)
    {W₂ : CodeShadow.SliceTriple (Fin 2) ℂ} (hW₂ : CodeShadow.HasTriangleContent W₂)
    {pc : BlackHole.PhysicalConstants} {M : ℝ} {N : ℕ}
    (sched : PageCurve.BekensteinBoundedSchedule pc M N) (k : Fin (N + 1)),
    type_of% (PageCurve.codeShadow_hides_triangleDensity Q
      (Triads.galerkin_separatingTest_complex_ne_zero flow.trunc h1.has_triad) hW₂) ∧
      type_of% (PageCurve.bhBits_page_time_cap sched k)
  /-- (20) Cosmological horizons (`Cosmology.cosmic_turbulence_reynolds_cap`,
  `Cosmology.friedmann_first_equation_of_registration_and_continuity`): when this flow's record
  fits inside a de Sitter patch of cosmological constant `Λ > 0`, `Re ≤ N_dS(Λ)^(4/9)`; and
  apparent-horizon registration-heat balance with fluid continuity yields the First Friedmann
  equation with a unique emergent `Λ`. -/
  cosmology : ∀ {pc : BlackHole.PhysicalConstants} {Λ : ℝ} (hΛ : 0 < Λ)
    (hcap : (flow.record.card : ℝ) ≤ Cosmology.deSitterBits pc Λ)
    (U : Cosmology.ConservedFLRW pc)
    (reg : ℝ → Registration.Registrar Cell)
    (hTemp : ∀ t : ℝ, (reg t).kT = (Cosmology.apparentBath U.toFLRWHistory t).kT)
    (hBalance : ∀ t : ℝ,
      Cosmology.apparentHeatFlux U.toFLRWHistory t =
        (reg t).minHeat (deriv (Cosmology.apparentBits U.toFLRWHistory) t)),
    type_of% (Cosmology.cosmic_turbulence_reynolds_cap ⟨hΛ, flow, h1, hcap⟩) ∧
      type_of% (Cosmology.friedmann_first_equation_of_registration_and_continuity
        U reg hTemp hBalance)

/-- **Demoted conjunction bundle (`laterBridges_bundle`):**
    See `Unification.Spine.emergent_spacetime` for the canonical seven-item capstone, and
    `Unification.Interlock.cut_clock_interlock` / `Unification.InterlockChains` for genuine
    single-conclusion cross-domain chains. -/
theorem laterBridges_bundle {Cell : Type*} {flow : Hinge.Flow Cell} (h1 : Hinge.H1 flow)
    (M_reg : Landauer.MemoryRegistrarModel Cell) (X : Type*) [MetricSpace X] :
    LaterBridges h1 M_reg X where
  quantum := Quantum.galerkin_quantum flow.trunc h1.has_triad
  continuum := turbulent_truncation_in_continuum flow
  continuumHeat ch Q T_max :=
    InfiniteWhole.continuum_registration_heat_and_time_unbounded M_reg.toRegistrar ch Q T_max
  metatime x C _ _ hab hx hne := Metatime.metatime_from_nine_fourths h1 x C hab hx hne
  collapse model := Collapse.collapse_ends_registered_time h1 model
  horizonRecord pc _ hM reg hTemp hcap := turbulent_record_exceeds_horizon h1 pc hM reg hTemp hcap
  evaporation pc _ hM := BlackHole.evaporation_at_landauer_bound pc hM
  primes hβ Mp S _ _ _ A u _ hk := Primes.primes_bridge hβ Mp S A u hk
  fluidQuantum F G _ hf hpos htr := Correspondence.fluid_is_quantum F G hf hpos htr
  viscosity F _ _ _ ha hb hL _ hε hc := F.viscosity_decoheres ha hb hL hε hc
  pairSync S R hR hbelow reg := S.pair_synchronises_without_records R hR hbelow reg
  wholesSync S _ hU h0 L₁ L₂ hres₁ hres₂ :=
    Synchrony.wholes_synchronise_dynamically S hU h0 L₁ L₂
      (Synchrony.separatingWitness_of_hinge h1 hres₁)
      (Synchrony.separatingWitness_of_hinge h1 hres₂)
  steadyHeat := SteadyRegistrar.steady_registration_heat M_reg.bath
  registrarCycleValidity := SteadyRegistrar.run_roundTrip_iff
  boundedRatio runs W hwrite := SteadyRegistrar.bounded_whole_ratio_tendsto runs W hwrite
  phaseCascade regime := PhaseCascade.phase_cascade_synthesis regime
  kerrNewman pc _ _ _ hM hsub reg hTemp hcap :=
    ⟨turbulent_record_exceeds_kerrNewman h1 pc hM hsub reg hTemp hcap,
      KerrNewman.smarr_kerr_newman pc hM hsub.le,
      KerrNewman.kn_evaporation_at_landauer_bound pc hM hsub⟩
  pageCurve Q _ hW₂ _ _ _ sched k :=
    ⟨PageCurve.codeShadow_hides_triangleDensity Q
      (Triads.galerkin_separatingTest_complex_ne_zero flow.trunc h1.has_triad) hW₂,
      PageCurve.bhBits_page_time_cap sched k⟩
  cosmology hΛ hcap U reg hTemp hBalance :=
    ⟨Cosmology.cosmic_turbulence_reynolds_cap ⟨hΛ, flow, h1, hcap⟩,
      Cosmology.friedmann_first_equation_of_registration_and_continuity U reg hTemp hBalance⟩

@[deprecated laterBridges_bundle (since := "v0.4")]
alias laterBridges := laterBridges_bundle

/-- The matrix-multiplication slice witness lives inside the skew-Hermitian Zeitlin
law, using the existing restriction on its three legs. -/
theorem zeitlin_separatingWitness {Cell : Type*} {m : ℕ} {flow : Hinge.Flow Cell}
    (hZ : Hinge.H1_zeitlin m flow) :
    InfiniteWhole.HasSeparatingWitness (InfiniteWhole.zeitlinLaw (2 * m)) :=
  (InfiniteWhole.matMulLaw_hasSeparatingWitness hZ.side_ge_two).of_restriction
    (InfiniteWhole.matMulLaw_isRestriction_zeitlinLaw m)

/-- The embedded square product supplies the finite-size border-rank lower
bound for the structure-preserving bracket. -/
theorem zeitlin_borderRank_ge {Cell : Type*} {m : ℕ} {flow : Hinge.Flow Cell}
    (hZ : Hinge.H1_zeitlin m flow) :
    ((m ^ 2 + 1 : ℕ) : ℕ∞) ≤ InfiniteWhole.borderRank (InfiniteWhole.zeitlinLaw (2 * m)) :=
  InfiniteWhole.zeitlinLaw_borderRank_ge hZ.side_ge_two

/-- The K41 record of the Zeitlin variant gives bridge 2's one-flow heat bounds. -/
theorem zeitlin_registration {Cell : Type*} {m : ℕ} {flow : Hinge.Flow Cell}
    (hZ : Hinge.H1_zeitlin m flow) (reg : Registration.Registrar Cell) :
    reg.kT * Real.log 2 * flow.scaling.Re ^ ((9 : ℝ) / 4) ≤ reg.recordHeat flow.record ∧
    flow.scaling.Re ^ ((1 : ℝ) / 4) ≤
      reg.recordHeat flow.record / reg.minHeat (flow.scaling.Re ^ (2 : ℕ)) :=
  ⟨Turbulence.turbulent_recordHeat_ge_landauer reg flow.scaling.toKolmogorovScaling
      flow.record hZ.record_resolves_kolmogorov,
    Chain.turbulent_whole_to_cut_ratio_ge_of_record reg (flow := flow)
      hZ.record_resolves_kolmogorov⟩

/-- A Zeitlin witness supplies the metatime description with its own slices.
The write-time lower bound is the K41 bound of the same record. -/
theorem zeitlin_metatime {Cell X : Type*} [MetricSpace X] {m : ℕ}
    {flow : Hinge.Flow Cell} (hZ : Hinge.H1_zeitlin m flow)
    (x : ℝ → X) (C : Metatime.RegisteredClock)
    {a b : ℝ} (hab : a < b) (hx : ContinuousOn x (Icc a b)) (hne : x a ≠ x b) :
    Metatime.MetatimeDescription (InfiniteWhole.matMulWitness m hZ.side_ge_two) x C ∧
    ∀ s t : ℝ, s ≤ t → C.work s = 0 → flow.record.card ≤ C.count t →
      flow.scaling.Re ^ ((9 : ℝ) / 4) / C.channel.rate ≤ C.ownTime t - C.ownTime s :=
  Metatime.metatime_from_triangle_and_record
    (InfiniteWhole.matMulWitness_separatingTest_ne_zero hZ.side_ge_two)
    flow.scaling.toKolmogorovScaling flow.record hZ.record_resolves_kolmogorov
    x C hab hx hne

/-- The co-advected pair preserves the Zeitlin separating witness when its two laws
    restrict to the chosen matrix bracket. The two restriction maps play the same
    role as the Fourier-slice restriction maps in `LaterBridges.wholesSync`. -/
theorem zeitlin_wholesSync {Cell ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    {flow : Hinge.Flow Cell} (hZ : Hinge.H1_zeitlin m flow)
    (S : Synchrony.CoadvectedPair ι) {U : ℝ → Matrix ι ι ℂ}
    (hU : ∀ t, HasDerivAt U (S.B t * U t) t) (h0 : U 0 = 1)
    (L₁ L₂ : InfiniteWhole.TrilinearLaw (Matrix ι ι ℂ) (Matrix ι ι ℂ) (Matrix ι ι ℂ))
    (hres₁ : InfiniteWhole.IsRestriction (InfiniteWhole.zeitlinLaw (2 * m)) L₁)
    (hres₂ : InfiniteWhole.IsRestriction (InfiniteWhole.zeitlinLaw (2 * m)) L₂) :
    type_of% (Synchrony.wholes_synchronise_dynamically S hU h0 L₁ L₂
      ((zeitlin_separatingWitness hZ).of_restriction hres₁)
      ((zeitlin_separatingWitness hZ).of_restriction hres₂)) :=
  Synchrony.wholes_synchronise_dynamically S hU h0 L₁ L₂
    ((zeitlin_separatingWitness hZ).of_restriction hres₁)
    ((zeitlin_separatingWitness hZ).of_restriction hres₂)

/-- **Demoted conjunction bundle (`spine_bundle`):**
    See `Unification.Spine.emergent_spacetime` for the canonical seven-item capstone, and
    `Unification.Interlock.cut_clock_interlock` / `Unification.InterlockChains` for genuine
    single-conclusion cross-domain chains. -/
theorem spine_bundle
    {n : ℕ} (hn : 2 ≤ n) {Obs : Type*} (α β : ℝ)
    {Cell State Shadow M : Type*} {d : ℕ} (hd : 3 ≤ d)
    [PseudoMetricSpace State] [AddCommGroup State] [Module ℝ State]
    [AddCommGroup Shadow] [Module ℝ Shadow] [Module.Finite ℝ Shadow]
    (M_reg : Landauer.MemoryRegistrarModel Cell)
    {flow : Hinge.Flow Cell} (h1 : Hinge.H1 flow)
    {flows : ℕ → Hinge.Flow Cell} (ladder : Hinge.ReynoldsLadder flows)
    (s : Geometry.Region M d) (l : Geometry.Pencils s)
    (hClausiusBits : ∀ x u, Jacobson.IsNull u →
      l.deltaQ x u = (Chain.horizonRegistrar l x).minHeat (Chain.horizonBits l x u))
    {system : Hinge.IntelligentSystem Cell State Shadow} (h2 : Hinge.H2 system)
    (X : Type*) [MetricSpace X] :
    type_of% (Chain.unification_bundle (Obs := Obs) hn α β hd M_reg h1 ladder s l hClausiusBits h2) ∧
      LaterBridges h1 M_reg X :=
  ⟨Chain.unification_bundle hn α β hd M_reg h1 ladder s l hClausiusBits h2,
    laterBridges_bundle h1 M_reg X⟩

@[deprecated spine_bundle (since := "v0.4")]
alias spine := spine_bundle

/-- **Demoted conjunction bundle (`spine_zeitlin_bundle`):**
    See `Unification.Spine.emergent_spacetime` for the canonical seven-item capstone. -/
theorem spine_zeitlin_bundle
    {n : ℕ} (hn : 2 ≤ n) {Obs : Type*} (α β : ℝ)
    {Cell State Shadow M : Type*} {d : ℕ} (hd : 3 ≤ d)
    [PseudoMetricSpace State] [AddCommGroup State] [Module ℝ State]
    [AddCommGroup Shadow] [Module ℝ Shadow] [Module.Finite ℝ Shadow]
    (M_reg : Landauer.MemoryRegistrarModel Cell)
    {m : ℕ} {flow : Hinge.Flow Cell} (hZ : Hinge.H1_zeitlin m flow)
    (htriad : Triads.witnessK ⊆ flow.trunc.K)
    {flows : ℕ → Hinge.Flow Cell} (ladder : Hinge.ReynoldsLadder flows)
    (s : Geometry.Region M d) (l : Geometry.Pencils s)
    (hClausiusBits : ∀ x u, Jacobson.IsNull u →
      l.deltaQ x u = (Chain.horizonRegistrar l x).minHeat (Chain.horizonBits l x u))
    {system : Hinge.IntelligentSystem Cell State Shadow} (h2 : Hinge.H2 system)
    (X : Type*) [MetricSpace X] :
    let h1 := hZ.toH1 htriad
    type_of% (Chain.unification_bundle (Obs := Obs) hn α β hd M_reg h1 ladder s l hClausiusBits h2) ∧
      LaterBridges h1 M_reg X ∧
      InfiniteWhole.HasSeparatingWitness (InfiniteWhole.zeitlinLaw (2 * m)) ∧
      type_of% (hZ.commutator_restriction) := by
  obtain ⟨chain, later⟩ := spine_bundle (Obs := Obs) hn α β hd M_reg (hZ.toH1 htriad)
    ladder s l hClausiusBits h2 X
  exact ⟨chain, later, zeitlin_separatingWitness hZ, hZ.commutator_restriction⟩

@[deprecated spine_zeitlin_bundle (since := "v0.4")]
alias spine_zeitlin := spine_zeitlin_bundle

/-- **Demoted conjunction bundle (`spine_of_coherent_bundle`):**
    See `Unification.Spine.emergent_spacetime` for the canonical seven-item capstone. -/
theorem spine_of_coherent_bundle
    {n : ℕ} (hn : 2 ≤ n) {Obs : Type*} (α β : ℝ)
    {Cell State Shadow B K M : Type*} {d : ℕ} (hd : 3 ≤ d)
    [PseudoMetricSpace State] [AddCommGroup State] [Module ℝ State]
    [AddCommGroup Shadow] [Module ℝ Shadow] [Module.Finite ℝ Shadow]
    [Fintype B] [Nonempty B] [DecidableEq B]
    [Fintype K] [Nonempty K] [DecidableEq K]
    (M_reg : Landauer.MemoryRegistrarModel Cell)
    {flow : Hinge.Flow Cell} (h1 : Hinge.H1 flow)
    {flows : ℕ → Hinge.Flow Cell} (ladder : Hinge.ReynoldsLadder flows)
    (s : Geometry.Region M d) (l : Geometry.Pencils s)
    (hClausiusBits : ∀ x u, Jacobson.IsNull u →
      l.deltaQ x u = (Chain.horizonRegistrar l x).minHeat (Chain.horizonBits l x u))
    {system : Hinge.IntelligentSystem Cell State Shadow}
    (hc : Hinge.H2Coherent system B K)
    (X : Type*) [MetricSpace X] :
    type_of% (Chain.unification_bundle (Obs := Obs) hn α β hd M_reg h1 ladder s l hClausiusBits
        (Hinge.h2coherent_implies_h2 hc)) ∧
      LaterBridges h1 M_reg X :=
  spine_bundle hn α β hd M_reg h1 ladder s l hClausiusBits (Hinge.h2coherent_implies_h2 hc) X

@[deprecated spine_of_coherent_bundle (since := "v0.4")]
alias spine_of_coherent := spine_of_coherent_bundle

end Unification.Spine

#print axioms Unification.Spine.canonicalCleanOverwrite_bits
#print axioms Unification.Spine.spatialDim_eq_three_of_premises
#print axioms Unification.Spine.viscous_arrow_d3_area_chain_of_premises
#print axioms Unification.Spine.prime_record_return
#print axioms Unification.Spine.exact_alignment_ae_absent
#print axioms Unification.Spine.no_strict_phase_descent
#print axioms Unification.Spine.equilibrium_response
#print axioms Unification.Spine.parity_response
#print axioms Unification.Spine.receiver_code_event
#print axioms Unification.Spine.emergent_spacetime
#print axioms Unification.Spine.turbulent_record_exceeds_horizon
#print axioms Unification.Spine.turbulent_record_exceeds_kerrNewman
#print axioms Unification.Spine.turbulent_truncation_in_continuum
#print axioms Unification.Spine.laterBridges_bundle
#print axioms Unification.Spine.spine_bundle
#print axioms Unification.Spine.zeitlin_separatingWitness
#print axioms Unification.Spine.zeitlin_metatime
#print axioms Unification.Spine.spine_zeitlin_bundle
#print axioms Unification.Spine.zeitlin_borderRank_ge
#print axioms Unification.Spine.zeitlin_registration
#print axioms Unification.Spine.zeitlin_wholesSync
#print axioms Unification.Spine.spine_of_coherent_bundle

#print axioms Unification.Spine.resolved_prime_clock
#print axioms Unification.Spine.page_area_cost
#print axioms Unification.Spine.echo_overlap_gap
#print axioms Unification.Spine.full_record_dense_tail
#print axioms Unification.Spine.finite_trace_cannot_repair
#print axioms Unification.Spine.prime_block_codes
#print axioms Unification.Spine.delayed_drive_range
#print axioms Unification.Spine.delayed_drive_ambiguity
#print axioms Unification.Spine.threshold_bit_step
#print axioms Unification.Spine.delayed_threshold_blind_spot
#print axioms Unification.Spine.annotated_record_bound
#print axioms Unification.Spine.prime_slip_write_window
#print axioms Unification.Spine.phase_descent_zero
#print axioms Unification.Spine.phase_ess_stationary
#print axioms Unification.Spine.phase_pair_synchronous
#print axioms Unification.Spine.recovered_response_rises_iff
