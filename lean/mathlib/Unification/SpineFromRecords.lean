import Unification.Spine
import Unification.LedgerFromRecords

/-!
# The seven spine clauses from horizon records

Erasure records and the Second Law give both horizon balances and hence all seven
clauses, including the field equation. The area law and the no-excess bound remain
hypotheses.

The records hypothesis factors the field equation through three assumed statements.
The process heat equals the horizon heat, the entropy drop equals the area change
times the entropy density, and the heat is at most the temperature times that drop.
Each statement alone falls short of the field equation. The Second Law supplies the
opposite heat inequality. The same argument applies separately to the bounding horizon.

For the measurer field in spacetime dimension at least three, the factorisation is
equivalent to the field equation in the scalar bit model. The converse supplies
signed bit counts. It does not reconstruct finite-memory processes.
-/

namespace Unification.SpineFromRecords

open Spine LedgerFromRecords MeasuredSpacetime

noncomputable section

/-- The fields shared by both entry theorems, generated from `SpinePremises` by
omitting `ledgersBalance` and `horBalanced`. The cosmological balance is separate. -/
structure CommonPremises where
  pc : BlackHole.PhysicalConstants
  M_bh : ℝ
  hM_bh : 0 < M_bh
  spatialDim : ℕ
  hSpatialDim : 1 ≤ spatialDim
  Spacetime : Type
  spacetimeRegion : Geometry.Region Spacetime (spatialDim + 1)
  measurerField : MeasuredSpacetime.MeasurerField spacetimeRegion
  weakField : LedgerOrbit.WeakFieldLimit spatialDim spacetimeRegion measurerField

  -- Orbital stability
  orbL : ℝ
  hOrbL : 0 < orbL
  orbMass : ℝ
  hOrbMass : 0 < orbMass
  orbDelta0 : ℝ
  hOrbDelta0 : 0 < orbDelta0
  orbDeltaV : ℝ
  hOrbDeltaV : 0 < orbDeltaV
  orbEps : ℝ
  hOrbEps : 0 < orbEps
  orbDt : ℝ
  hOrbDt : 0 < orbDt
  maintainsOrbit :
    ∃ r₀ : ℝ, 0 < r₀ ∧ deriv (LedgerOrbit.effectivePotential orbL weakField.potential) r₀ = 0 ∧
      BddAbove (Set.range (RecordMaintenanceCost.maintenanceHeat
        (BlackHole.hawkingBath pc M_bh hM_bh) (PolyaReturns.srwReturnProb spatialDim) 1 r₀
        (deriv (deriv (LedgerOrbit.effectivePotential orbL weakField.potential)) r₀)
        orbMass orbDelta0 orbDeltaV orbEps orbDt))

  -- Cascade and finite memory
  cascadeBath : Landauer.ThermalBath
  cascade : BitPriceUniform.SingleBathCutoffCascade cascadeBath
  selfSimilar : OneInterface.SelfSimilarCutoffInterface cascade
  hRe_gt : Interlock.horizonInterlockThreshold pc M_bh < cascade.reynolds
  flowChannels : ℕ
  flowRec : Interlock.DimFlowRecorder spatialDim ⌊cascade.cutoffRatio⌋₊ flowChannels
  MargA : Type
  [instFintypeMargA : Fintype MargA]
  MargB : Type
  [instFintypeMargB : Fintype MargB]
  HorCell : Type
  [instDecEqHorCell : DecidableEq HorCell]
  [instFintypeHorCell : Fintype HorCell]
  marginalStep : (MargA × MargB) ≃ (MargA × MargB)
  pA : Landauer.ProbDist MargA
  pB : Landauer.ProbDist MargB
  hDiscard : (flowChannels : ℝ) ≤ StosszahlFromErasure.coarseEntropyIncreaseBits marginalStep pA pB

  -- Bounding horizon and exported heat
  horDim : ℕ
  horMeasurer : MeasuredSpacetime.Measurer horDim
  horNull : Fin horDim → ℝ
  hHorNull : Jacobson.IsNull horNull
  hHorEta : horMeasurer.η = BlackHole.jacobsonEta pc
  stepRun : RecordPrice.FiniteRegistrarRun HorCell horMeasurer.bath
  hErase :
    StosszahlFromErasure.mutualInfoBits ((pA.prod pB).mapEquiv marginalStep) ≤ stepRun.erasedBits
  hExport : stepRun.totalHeat ≤ horMeasurer.deltaQ horNull

  -- Cosmology
  flrw : Cosmology.ConservedFLRW pc
  flrwBalance : ∀ t : ℝ,
    Cosmology.apparentHeatFlux flrw.toFLRWHistory t =
      (canonicalBathRegistrar (Cosmology.apparentBath flrw.toFLRWHistory t)).minHeat
        (deriv (Cosmology.apparentBits flrw.toFLRWHistory) t)
  cosmicWebMeasure : MeasureTheory.Measure Unification.CosmicWebAlphabet.Sym3
  [instCosmicWebProb : MeasureTheory.IsProbabilityMeasure cosmicWebMeasure]
  cosmicWebNeg :
    MeasureTheory.Measure.map
      (Neg.neg : Unification.CosmicWebAlphabet.Sym3 → Unification.CosmicWebAlphabet.Sym3)
      cosmicWebMeasure = cosmicWebMeasure
  cosmicWebSing : cosmicWebMeasure Unification.CosmicWebAlphabet.singularSet = 0

  -- Measurement bounds
  gwM1 : ℝ
  hGwM1Lo : (Anchors.AreaTheoremGW150914.m1Lo : ℝ) ≤ gwM1
  hGwM1Hi : gwM1 ≤ (Anchors.AreaTheoremGW150914.m1Hi : ℝ)
  gwM2 : ℝ
  hGwM2Lo : (Anchors.AreaTheoremGW150914.m2Lo : ℝ) ≤ gwM2
  hGwM2Hi : gwM2 ≤ (Anchors.AreaTheoremGW150914.m2Hi : ℝ)
  gwMf : ℝ
  hGwMfLo : (Anchors.AreaTheoremGW150914.mfLo : ℝ) ≤ gwMf
  gwChi1 : ℝ
  hGwChi1Lo : 0 ≤ gwChi1
  hGwChi1Hi : gwChi1 ≤ 1
  gwChi2 : ℝ
  hGwChi2Lo : 0 ≤ gwChi2
  hGwChi2Hi : gwChi2 ≤ 1
  gwChif : ℝ
  hGwChifLo : (Anchors.AreaTheoremGW150914.chiFLo : ℝ) ≤ gwChif
  hGwChifHi : gwChif ≤ (Anchors.AreaTheoremGW150914.chiFHi : ℝ)
  gw250114M : ℝ
  hGw250114M : (30.9 : ℝ) ≤ gw250114M
  bellS : ℝ
  hBellS : (Anchors.BellCHSH.circuitLo : ℝ) ≤ bellS
  opticalClockV : ℚ
  hOpticalClockV : 0 < opticalClockV ∧ opticalClockV < 10
  torsionK3 : ℝ
  hTorsionK3 : 0 < torsionK3
  torsionEps : ℝ
  hTorsionEps : torsionEps < (Anchors.InverseSquareLaw.deviationFloor : ℝ)
  torsionF : ℝ → ℝ
  hTorsionFitLo :
    |torsionF (Anchors.InverseSquareLaw.rMinMicron : ℝ) -
        torsionK3 / (Anchors.InverseSquareLaw.rMinMicron : ℝ) ^ 2| ≤
      torsionEps * (torsionK3 / (Anchors.InverseSquareLaw.rMinMicron : ℝ) ^ 2)
  hTorsionFitHi :
    |torsionF (Anchors.InverseSquareLaw.rMaxMicron : ℝ) -
        torsionK3 / (Anchors.InverseSquareLaw.rMaxMicron : ℝ) ^ 2| ≤
      torsionEps * (torsionK3 / (Anchors.InverseSquareLaw.rMaxMicron : ℝ) ^ 2)
  landauerBath : Landauer.ThermalBath
  landauerProc : Landauer.ThermodynamicProcess (Ω := Bool) landauerBath
  landauerBlank : Bool
  hLandauerInit : landauerProc.initial = Landauer.ProbDist.uniformBit
  hLandauerFinal : landauerProc.final = Landauer.ProbDist.pointMass landauerBlank
  hLandauerCeil : landauerProc.heat ≤ (Anchors.LandauerErasure.erasureHi : ℝ) * landauerBath.kT
  szilardBath : Landauer.ThermalBath
  szilardProc : FeedbackBound.FeedbackProcess (X := Bool) (M := Bool) szilardBath
  hSzilardJoint :
    szilardProc.joint = FeedbackBound.codeReadoutJoint Anchors.SzilardEngine.regionLaw id
  hSzilardCeil :
    szilardProc.meanWorkExt + szilardProc.deltaF ≤
      (Anchors.SzilardEngine.excess : ℝ) * szilardBath.kT

  -- Topology and rank
  MalamentM₁ : Type
  [instTopM₁ : TopologicalSpace MalamentM₁]
  MalamentM₂ : Type
  [instTopM₂ : TopologicalSpace MalamentM₂]
  malament : CausalTime.MalamentTimelikeTopologyPremise MalamentM₁ MalamentM₂
  hMalamentDist : malament.pastFutureDistinguishing
  omegaLower : RootNineFourths.ExternalOmegaNineFourths

attribute [instance]
  CommonPremises.instFintypeMargA
  CommonPremises.instFintypeMargB
  CommonPremises.instDecEqHorCell
  CommonPremises.instFintypeHorCell
  CommonPremises.instCosmicWebProb
  CommonPremises.instTopM₁
  CommonPremises.instTopM₂

/-- Erasures over the measurer field and on the independent bounding horizon.
The latter need not be a member of the field or have the same dimension. -/
structure RecordPremises extends CommonPremises where
  records : HorizonRecords measurerField
  horErasure : (Fin horDim → ℝ) → Erasure horMeasurer.bath
  horHeat : HeatIsErasureHeat horMeasurer horErasure
  horArea : AreaLaw horMeasurer horErasure
  horNoExcess : NoExcess horMeasurer horErasure

/-- Construct both missing balances from the respective erasures. -/
def toSpinePremises (R : RecordPremises) : SpinePremises :=
  { R.toCommonPremises with
    ledgersBalance := ledgersBalance_of_records R.measurerField R.records
    horBalanced := ledgerBalances_of_erasure R.horMeasurer R.horErasure
      R.horHeat R.horArea R.horNoExcess }

/-- The seven spine clauses follow from the record hypotheses and the remaining
spine inputs. No extra dimension bound is needed for this version. -/
theorem emergent_spacetime_of_records (R : RecordPremises) :
    BulkClause (toSpinePremises R) ∧
    FixedSectorClause ∧
    MobileSectorClause ∧
    RecordsClause ∧
    EmergentSpacetimeClause (toSpinePremises R) ∧
    ObservationMatchClause (toSpinePremises R) ∧
    PerPulseLawsClause :=
  emergent_spacetime (toSpinePremises R)

/-- Forget the two proofs of balance while retaining all the other data. -/
def forgetBalance (P : SpinePremises) : CommonPremises := { P with }

/-- Signed bit counts priced by heat and fixed by area, on the field and the
bounding horizon separately. -/
def ScalarRecords (B : CommonPremises) : Prop :=
  (∃ bits : B.Spacetime → (Fin (B.spatialDim + 1) → ℝ) → ℝ,
    (∀ x, BitsPriced (B.measurerField.measurer x) (bits x)) ∧
    (∀ x, BitsOnArea (B.measurerField.measurer x) (bits x))) ∧
  (∃ bits : (Fin B.horDim → ℝ) → ℝ,
    BitsPriced B.horMeasurer bits ∧ BitsOnArea B.horMeasurer bits)

/-- The remaining inputs extend to spine premises exactly when both scalar
counts exist. The forward implication recovers no erasure processes. Existence
of processes realising arbitrary balanced data is left open here. -/
theorem records_iff (B : CommonPremises) :
    (∃ P : SpinePremises, forgetBalance P = B) ↔ ScalarRecords B := by
  constructor
  · rintro ⟨P, rfl⟩
    exact ⟨(ledgersBalance_iff_exists_bits P.measurerField).mp P.ledgersBalance,
      (ledgerBalances_iff_exists_bits P.horMeasurer).mp P.horBalanced⟩
  · rintro ⟨fieldBits, horBits⟩
    exact ⟨{ B with
      ledgersBalance := (ledgersBalance_iff_exists_bits B.measurerField).mpr fieldBits
      horBalanced := (ledgerBalances_iff_exists_bits B.horMeasurer).mpr horBits }, rfl⟩

/-- Every original spine supplies both scalar bit counts. -/
theorem scalarRecords_of_spine (P : SpinePremises) : ScalarRecords (forgetBalance P) :=
  (records_iff _).mp ⟨P, rfl⟩

/-- Two families of erasure processes satisfy all three record conditions
on the same balanced vacuum horizon and differ on every generator. -/
theorem vacuum_erasure_not_unique :
    let valid := fun r : (Fin 3 → ℝ) → Erasure vacuumMeasurer.bath =>
      HeatIsErasureHeat vacuumMeasurer r ∧ AreaLaw vacuumMeasurer r ∧
        NoExcess vacuumMeasurer r
    LedgerBalances vacuumMeasurer ∧ ∃ r s, valid r ∧ valid s ∧ ∀ k, r k ≠ s k := by
  intro valid
  let single : (Fin 3 → ℝ) → Erasure vacuumMeasurer.bath := fun _ =>
    { Ω := Unit
      proc := {
        initial := Landauer.ProbDist.pointMass ()
        final := Landauer.ProbDist.pointMass ()
        heat := 0
        second_law := Landauer.second_law_of_heat_ge_entropy_drop _ _ (by
          rw [sub_self, mul_zero]) } }
  have drop (k) : (single k).entropyDrop = 0 := sub_self _
  refine ⟨vacuumMeasurer_ledger, single, idleRecord vacuumMeasurer,
    ⟨vacuum_records.1, ?_, ?_⟩, vacuum_records, ?_⟩
  · intro k hk
    rw [drop k, ← idleRecord_entropyDrop vacuumMeasurer k]
    exact vacuum_records.2.1 k hk
  · intro k _
    rw [drop k, mul_zero]
    exact le_rfl
  · intro k same
    have h := congrArg (fun e : Erasure vacuumMeasurer.bath => Fintype.card e.Ω) same
    change Fintype.card Unit = Fintype.card Bool at h
    simp at h

/-- Fan closure at a single measurer. Heat is identified as before, but the
area law becomes a lower bound and one sum replaces the generatorwise upper
bounds on dissipation. -/
structure FanRecords {d : ℕ} (hd : 3 ≤ d) (m : Measurer d) where
  erasure : (Fin d → ℝ) → Erasure m.bath
  heat : HeatIsErasureHeat m erasure
  area : ∀ k, Jacobson.IsNull k → m.η * m.deltaA k ≤ (erasure k).entropyDrop
  closure : ∑ k ∈ fan hd, (m.deltaQ k - m.temperature * m.η * m.deltaA k) ≤ 0

/-- Apply the fan criterion at each point and separately on the bounding
horizon. Each fan requires ambient dimension at least three. -/
structure FanPremises extends CommonPremises where
  hd : 3 ≤ spatialDim + 1
  horHd : 3 ≤ horDim
  records : ∀ x, FanRecords hd (measurerField.measurer x)
  horRecords : FanRecords horHd horMeasurer

/-- The Second Law supplies the lower bound on every generator. The two
fan criteria then give both balances. -/
def FanPremises.toSpinePremises (F : FanPremises) : SpinePremises :=
  { F.toCommonPremises with
    ledgersBalance := ledgersBalance_of_secondLaw_and_fan_closure F.hd F.measurerField
      (fun x => (F.records x).erasure) (fun x => (F.records x).heat)
      (fun x => (F.records x).area) (fun x => (F.records x).closure)
    horBalanced := ledgerBalances_of_erasure_and_fan_closure F.horHd F.horMeasurer
      F.horRecords.erasure F.horRecords.heat F.horRecords.area F.horRecords.closure }

/-- All seven clauses under the fan hypotheses, with one closure inequality
per point and one for the separate bounding horizon. -/
theorem emergent_spacetime_of_fan (F : FanPremises) :
    BulkClause F.toSpinePremises ∧
    FixedSectorClause ∧
    MobileSectorClause ∧
    RecordsClause ∧
    EmergentSpacetimeClause F.toSpinePremises ∧
    ObservationMatchClause F.toSpinePremises ∧
    PerPulseLawsClause :=
  emergent_spacetime F.toSpinePremises

end

end Unification.SpineFromRecords
