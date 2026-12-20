import Unification.SpineWitness
import Unification.SpineEmergentTime
import Unification.AreaFromCut

/-!
# What the spine's cut and registrar require at a fixed horizon

From `lean/mathlib` run `lake env lean ../../checks/SpineCompact.lean`.

Hold the channel count n, measurer H and null vector k fixed. The spine asks
for a reversible interaction on two finite registers, initial product data
and a finite registrar. Three inequalities link them. The marginal description
discards at least n bits of correlation. The registrar erases at least as many
bits as the description discards. Its heat must fit under δQ(k).

The entire block has a witness iff n kT log 2 ≤ δQ(k). Necessity holds for
every implementation. Sufficiency uses the existing shear on a uniform source
and one cell reused for n quasistatic erasures. At equality every implementation
saturates every inequality. Under balance the test is also an area bound.

`complete` supplies 14 fields of `SpinePremises` from one inequality, leaving
89 inputs including that inequality. This preserves existence for fixed
remaining data. It can replace the original microscopic interaction and run.
The inequalities do not require the registrar to receive the actual output
of the shear, or identify its heat with an independently measured flux.

When only the existence of a matching flow recorder matters, `completeFlow`
also supplies the channel count and recorder. Its 87 inputs include the
budget at the least admissible channel count. The recorder and the shear
share a count. No identification of their signals follows.

For existence, `completeOrbit` reduces 87 inputs to 75. One bounded orbit
at unit settings in the horizon bath selects the spatial dimension used
for funding. The same field and weak potential support bounded maintenance
in the Hawking bath at every positive setting. The constructor chooses
unit settings, so use `completeFlow` to retain supplied numerical values.
-/

namespace SpineCutBudget

open Unification Unification.Spine Unification.SpineWitness
open Unification.Jacobson Unification.MeasuredSpacetime
open Unification.StosszahlFromErasure Unification.ErasureIntoGeometry

noncomputable section

variable {d : ℕ} (H : Measurer d) {k : Fin d → ℝ} {n : ℕ}

def price := H.bath.kT * Real.log 2

theorem price_pos : 0 < price H :=
  mul_pos H.bath.kT_pos (Real.log_pos one_lt_two)

theorem cycle_price (n : ℕ) :
    (cycleRun H.bath n).totalHeat = price H * n := by
  refine (RecordPrice.ofSteadyRegistrar_spec (cycleRegistrar H.bath n)).1.trans ?_
  change (∑ _ : Fin (SteadyRegistrar.resets (SteadyRegistrar.cycle () n)), price H) = _
  simp [SteadyRegistrar.resets_cycle, mul_comm]

-- Existentially quantify just the cut and run. The horizon, vector and
-- number of flow channels are held fixed.
def Fits (k : Fin d → ℝ) (n : ℕ) : Prop :=
  ∃ (A B Cell : Type) (_ : Fintype A) (_ : Fintype B)
    (_ : DecidableEq Cell) (_ : Fintype Cell)
    (T : (A × B) ≃ (A × B)) (p : Landauer.ProbDist A) (q : Landauer.ProbDist B)
    (R : RecordPrice.FiniteRegistrarRun Cell H.bath),
    (n : ℝ) ≤ coarseEntropyIncreaseBits T p q ∧
    mutualInfoBits ((p.prod q).mapEquiv T) ≤ R.erasedBits ∧ R.totalHeat ≤ H.deltaQ k

theorem fixed :
    Fits H k n ↔ price H * n ≤ H.deltaQ k := by
  constructor
  · rintro ⟨A, B, C, fa, fb, dec, fc, T, p, q, R, discard, erase, exportHeat⟩
    exact (mul_le_mul_of_nonneg_left discard (price_pos H).le).trans
      ((registrar_discarded_correlation_heat_ge T p q R erase).2.trans exportHeat)
  · intro funds
    exact ⟨Fin (2 ^ n), Fin (2 ^ n), Unit, inferInstance, inferInstance, inferInstance,
      inferInstance, shear (Fin (2 ^ n)), Landauer.ProbDist.uniform,
      Landauer.ProbDist.pointMass 0, cycleRun H.bath n, (copy_coarseEntropyIncreaseBits n).ge,
      (copy_mutualInfoBits n).le.trans (cycleRun_erasedBits H.bath n).ge,
      (cycle_price H n).le.trans funds⟩

theorem area_iff (bal : LedgerBalances H) (hk : IsNull k) :
    Fits H k n ↔ 4 * Real.log 2 * measurerPlanckArea H * n ≤ H.deltaA k := by
  rw [fixed]
  refine ⟨area_ge_of_balanced_ledger_heat H bal hk, fun h => ?_⟩
  rw [← log_two_div_eta_eq_four_log_two_planckArea, div_mul_eq_mul_div,
    div_le_iff₀ H.η_pos] at h
  rw [price, bath_kT, bal k hk]
  linarith only [mul_le_mul_of_nonneg_left h (temperature_pos H).le]

theorem existing (P : SpinePremises) :
    Fits P.horMeasurer P.horNull P.flowChannels :=
  ⟨P.MargA, P.MargB, P.HorCell, inferInstance, inferInstance, inferInstance, inferInstance,
    P.marginalStep, P.pA, P.pB, P.stepRun, P.hDiscard, P.hErase, P.hExport⟩

-- Fill the named arguments of the original constructor. Lean abstracts
-- over every remaining input, so there is no duplicate premises schema.
def complete (hk : IsNull k) (funds : price H * n ≤ H.deltaQ k) :=
  @SpinePremises.mk
    (flowChannels := n)
    (MargA := Fin (2 ^ n)) (instFintypeMargA := inferInstance)
    (MargB := Fin (2 ^ n)) (instFintypeMargB := inferInstance)
    (HorCell := Unit) (instDecEqHorCell := inferInstance) (instFintypeHorCell := inferInstance)
    (marginalStep := shear (Fin (2 ^ n)))
    (pA := Landauer.ProbDist.uniform)
    (pB := Landauer.ProbDist.pointMass 0)
    (hDiscard := (copy_coarseEntropyIncreaseBits n).ge)
    (horDim := d) (horMeasurer := H) (horNull := k) (hHorNull := hk)
    (stepRun := cycleRun H.bath n)
    (hErase := (copy_mutualInfoBits n).le.trans (cycleRun_erasedBits H.bath n).ge)
    (hExport := (cycle_price H n).le.trans funds)

-- Exercise the reduced constructor on the retained fields of an arbitrary
-- model, with the budget proved from that model. This also checks the
-- full list of arguments that remain after specialization.
def repack (P : SpinePremises) : SpinePremises :=
  @complete P.horDim P.horMeasurer P.horNull P.flowChannels P.hHorNull ((fixed _).mp (existing P))
    P.pc P.M_bh P.hM_bh P.spatialDim P.hSpatialDim P.Spacetime P.spacetimeRegion P.measurerField
    P.ledgersBalance P.weakField P.orbL P.hOrbL P.orbMass P.hOrbMass P.orbDelta0 P.hOrbDelta0
    P.orbDeltaV P.hOrbDeltaV P.orbEps P.hOrbEps P.orbDt P.hOrbDt P.maintainsOrbit P.cascadeBath
    P.cascade P.selfSimilar P.hRe_gt P.flowRec P.horBalanced P.hHorEta P.flrw P.flrwBalance
    P.cosmicWebMeasure P.instCosmicWebProb P.cosmicWebNeg P.cosmicWebSing P.gwM1 P.hGwM1Lo
    P.hGwM1Hi P.gwM2 P.hGwM2Lo P.hGwM2Hi P.gwMf P.hGwMfLo P.gwChi1 P.hGwChi1Lo P.hGwChi1Hi
    P.gwChi2 P.hGwChi2Lo P.hGwChi2Hi P.gwChif P.hGwChifLo P.hGwChifHi P.gw250114M P.hGw250114M
    P.bellS P.hBellS P.opticalClockV P.hOpticalClockV P.torsionK3 P.hTorsionK3 P.torsionEps
    P.hTorsionEps P.torsionF P.hTorsionFitLo P.hTorsionFitHi P.landauerBath P.landauerProc
    P.landauerBlank P.hLandauerInit P.hLandauerFinal P.hLandauerCeil P.szilardBath P.szilardProc
    P.hSzilardJoint P.hSzilardCeil P.MalamentM₁ P.instTopM₁ P.MalamentM₂ P.instTopM₂ P.malament
    P.hMalamentDist P.omegaLower

theorem repacked_spine (P : SpinePremises) :
    let Q := repack P
    Q.horMeasurer.deltaA Q.horNull = P.horMeasurer.deltaA P.horNull ∧
    Q.flowChannels = P.flowChannels ∧
    coarseEntropyIncreaseBits Q.marginalStep Q.pA Q.pB = P.flowChannels ∧
    Q.stepRun.totalHeat = price P.horMeasurer * P.flowChannels ∧
    ((BulkClause Q ∧ FixedSectorClause ∧ MobileSectorClause ∧ RecordsClause ∧
      EmergentSpacetimeClause Q ∧ ObservationMatchClause Q ∧ PerPulseLawsClause) ∧
      RegistrationCore.Schwarzschild.EmergentTimeClause) :=
  ⟨rfl, rfl, copy_coarseEntropyIncreaseBits _, cycle_price _ _,
    emergent_spacetime_with_time (repack P)⟩

/-- The canonical choice is stable under repeated compaction. -/
theorem repack_idempotent (P : SpinePremises) : repack (repack P) = repack P := rfl

/-- For the same bath and channel count, every registrar covering the discarded
correlation pays at least the heat of the compact representative. -/
theorem repack_minimum (P : SpinePremises)
    {A B C : Type} [Fintype A] [Fintype B] [DecidableEq C] [Fintype C]
    (T : (A × B) ≃ (A × B)) (p : Landauer.ProbDist A) (q : Landauer.ProbDist B)
    (R : RecordPrice.FiniteRegistrarRun C P.horMeasurer.bath)
    (discard : (P.flowChannels : ℝ) ≤ coarseEntropyIncreaseBits T p q)
    (erase : mutualInfoBits ((p.prod q).mapEquiv T) ≤ R.erasedBits) :
    (repack P).stepRun.totalHeat ≤ R.totalHeat :=
  (cycle_price P.horMeasurer P.flowChannels).le.trans
    ((mul_le_mul_of_nonneg_left discard (price_pos P.horMeasurer).le).trans
      (registrar_discarded_correlation_heat_ge T p q R erase).2)

/-! ## Allow the recorder to vary at fixed dimension and cutoff

The minimum below is noncomputable. At dimension three the predicate requires
agreement with the resolved vertex on a nonempty open set. Elsewhere it uses
Interlock's placeholder. Every complete spine has dimension three by the
orbit theorem. Minimisation can change the flow recorder and the channel
count, so use `complete` when either has already been measured.
-/

open Interlock
open scoped Classical

theorem recorder_exists (s K : ℕ) : ∃ m, Nonempty (DimFlowRecorder s K m) := by
  by_cases e : s = 3
  · subst s
    exact ⟨_, flowRecorder_nonempty K⟩
  · refine ⟨⌈(K : ℝ) ^ s / 16⌉₊, ?_⟩
    rw [DimFlowRecorder]
    exact ⟨⟨fun _ => Nat.le_ceil _⟩⟩
    exact e

def leastChannels (s K : ℕ) := Nat.find (recorder_exists s K)

def leastRecorder (s K : ℕ) : DimFlowRecorder s K (leastChannels s K) :=
  Classical.choice (Nat.find_spec (recorder_exists s K))

theorem least_le {s K m : ℕ} (R : DimFlowRecorder s K m) : leastChannels s K ≤ m :=
  Nat.find_min' (recorder_exists s K) ⟨R⟩

theorem flow_fits (s K : ℕ) :
    (∃ m, Nonempty (DimFlowRecorder s K m) ∧ Fits H k m) ↔
      price H * leastChannels s K ≤ H.deltaQ k := by
  constructor
  · rintro ⟨m, ⟨R⟩, fit⟩
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (least_le R))
      (price_pos H).le).trans ((fixed _).mp fit)
  · exact fun h => ⟨_, ⟨leastRecorder s K⟩, (fixed _).mpr h⟩

theorem flow_area_iff (s K : ℕ) (bal : LedgerBalances H) (hk : IsNull k) :
    (∃ m, Nonempty (DimFlowRecorder s K m) ∧ Fits H k m) ↔
      4 * Real.log 2 * measurerPlanckArea H * leastChannels s K ≤ H.deltaA k := by
  rw [flow_fits, ← fixed, area_iff H bal hk]

def completeFlow (s : ℕ) {B : Landauer.ThermalBath}
    (C : BitPriceUniform.SingleBathCutoffCascade B) (hk : IsNull k)
    (funds : price H * leastChannels s ⌊C.cutoffRatio⌋₊ ≤ H.deltaQ k) :=
  @complete d H k _ hk funds (spatialDim := s) (cascadeBath := B)
    (cascade := C) (flowRec := leastRecorder s _)

def minimizeFlow (P : SpinePremises) : SpinePremises :=
  @completeFlow P.horDim P.horMeasurer P.horNull P.spatialDim P.cascadeBath P.cascade P.hHorNull
    ((flow_fits _ _ _).mp ⟨_, ⟨P.flowRec⟩, existing P⟩)
    P.pc P.M_bh P.hM_bh P.hSpatialDim P.Spacetime P.spacetimeRegion P.measurerField
    P.ledgersBalance P.weakField P.orbL P.hOrbL P.orbMass P.hOrbMass P.orbDelta0 P.hOrbDelta0
    P.orbDeltaV P.hOrbDeltaV P.orbEps P.hOrbEps P.orbDt P.hOrbDt P.maintainsOrbit
    P.selfSimilar P.hRe_gt P.horBalanced P.hHorEta P.flrw P.flrwBalance
    P.cosmicWebMeasure P.instCosmicWebProb P.cosmicWebNeg P.cosmicWebSing P.gwM1 P.hGwM1Lo
    P.hGwM1Hi P.gwM2 P.hGwM2Lo P.hGwM2Hi P.gwMf P.hGwMfLo P.gwChi1 P.hGwChi1Lo P.hGwChi1Hi
    P.gwChi2 P.hGwChi2Lo P.hGwChi2Hi P.gwChif P.hGwChifLo P.hGwChifHi P.gw250114M P.hGw250114M
    P.bellS P.hBellS P.opticalClockV P.hOpticalClockV P.torsionK3 P.hTorsionK3 P.torsionEps
    P.hTorsionEps P.torsionF P.hTorsionFitLo P.hTorsionFitHi P.landauerBath P.landauerProc
    P.landauerBlank P.hLandauerInit P.hLandauerFinal P.hLandauerCeil P.szilardBath P.szilardProc
    P.hSzilardJoint P.hSzilardCeil P.MalamentM₁ P.instTopM₁ P.MalamentM₂ P.instTopM₂ P.malament
    P.hMalamentDist P.omegaLower

theorem minimizeFlow_idempotent (P : SpinePremises) :
    minimizeFlow (minimizeFlow P) = minimizeFlow P := rfl

/-- At the dimension selected by the orbit premise, the least count is at most
the library's explicit grid recorder size. -/
theorem minimized_count (P : SpinePremises) :
    let K := ⌊P.cascade.cutoffRatio⌋₊
    (minimizeFlow P).flowChannels = leastChannels 3 K ∧
    leastChannels 3 K ≤ 6 * (3 * K + 1) ^ 3 := by
  intro K
  change leastChannels P.spatialDim K = _ ∧ _
  rw [spatialDim_eq_three_of_premises P]
  exact ⟨rfl, least_le (flowRecorder K)⟩

/-- The extra saving over fixed-count compaction is strict precisely when
the original count exceeds the minimum. The original run can have its own
additional overhead at fixed count. -/
theorem flow_saving (P : SpinePremises) :
    (minimizeFlow P).stepRun.totalHeat ≤ (repack P).stepRun.totalHeat ∧
    (repack P).stepRun.totalHeat ≤ P.stepRun.totalHeat ∧
    ((minimizeFlow P).stepRun.totalHeat < (repack P).stepRun.totalHeat ↔
      (minimizeFlow P).flowChannels < P.flowChannels) := by
  have lower : (minimizeFlow P).flowChannels ≤ P.flowChannels := least_le P.flowRec
  have fixedCost : (repack P).stepRun.totalHeat = price P.horMeasurer * P.flowChannels :=
    cycle_price _ _
  have minCost : (minimizeFlow P).stepRun.totalHeat =
      price P.horMeasurer * (minimizeFlow P).flowChannels := cycle_price _ _
  refine ⟨?_, repack_minimum P P.marginalStep P.pA P.pB P.stepRun P.hDiscard P.hErase, ?_⟩
  · rw [minCost, fixedCost]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr lower) (price_pos _).le
  · rw [minCost, fixedCost, mul_lt_mul_iff_right₀ (price_pos _), Nat.cast_lt]

section Orbit

variable {s : ℕ} {X : Type} {r : Geometry.Region X (s + 1)}
    {ms : MeasurerField r} (wf : LedgerOrbit.WeakFieldLimit s r ms)

def OrbitTest (bath : Landauer.ThermalBath) (L m δ v ε dt : ℝ) : Prop :=
  ∃ a : ℝ, 0 < a ∧ deriv (LedgerOrbit.effectivePotential L wf.potential) a = 0 ∧
    BddAbove (Set.range (RecordMaintenanceCost.maintenanceHeat bath
      (PolyaReturns.srwReturnProb s) 1 a
      (deriv (deriv (LedgerOrbit.effectivePotential L wf.potential)) a) m δ v ε dt))

variable (hs : 1 ≤ s) (bal : ∀ x, registrationLedger (ms.measurer x)
  (Chain.horizonRegistrar ms.toPencils x))

include hs bal in
theorem orbit_dimension (bath : Landauer.ThermalBath) {L m δ v ε dt : ℝ}
    (hL : 0 < L) (hm : 0 < m) (hδ : 0 < δ) (hv : 0 < v) (he : 0 < ε) (ht : 0 < dt) :
    OrbitTest wf bath L m δ v ε dt ↔ s = 3 :=
  PolyaReturns.ledger_maintenance_bounded_iff_d3_srw hs bath (canonicalCleanOverwrite bath)
    hL hm hδ hv he ht r ms (Chain.horizonRegistrar ms.toPencils)
    (fun x => by rw [Chain.horizonRegistrar_kT, Chain.horizonBath_kT,
      ms.measurer_temperature_eq_TU x]) bal wf

include hs bal in
/-- Boundedness transfers. Neither the radius nor the numerical heat bound
is asserted to be invariant under a change of bath or settings. -/
theorem orbit_transfer (bath : Landauer.ThermalBath) {L m δ v ε dt : ℝ}
    (hL : 0 < L) (hm : 0 < m) (hδ : 0 < δ) (hv : 0 < v) (he : 0 < ε) (ht : 0 < dt) :
    OrbitTest wf H.bath 1 1 1 1 1 1 ↔ OrbitTest wf bath L m δ v ε dt :=
  (orbit_dimension wf hs bal H.bath one_pos one_pos one_pos one_pos one_pos one_pos).trans
    (orbit_dimension wf hs bal bath hL hm hδ hv he ht).symm

/-- Select the dimension before testing the flow budget. This specializes
the orbit settings only for existence of a spine. -/
def completeOrbit (hs' : 1 ≤ s) (bal' : ∀ x, registrationLedger (ms.measurer x)
    (Chain.horizonRegistrar ms.toPencils x))
    (test : OrbitTest wf H.bath 1 1 1 1 1 1)
    (pc : BlackHole.PhysicalConstants) (M : ℝ) (hM : 0 < M)
    {B : Landauer.ThermalBath} (C : BitPriceUniform.SingleBathCutoffCascade B)
    (hk : IsNull k) (funds : price H * leastChannels 3 ⌊C.cutoffRatio⌋₊ ≤ H.deltaQ k) :=
  let dim := (orbit_dimension wf hs' bal' H.bath one_pos one_pos one_pos one_pos
    one_pos one_pos).mp test
  @completeFlow d H k s B C hk (by rw [dim]; exact funds)
    pc M hM hs' X r ms bal' wf 1 one_pos 1 one_pos 1 one_pos 1 one_pos 1 one_pos 1 one_pos
    ((orbit_transfer H wf hs' bal' (BlackHole.hawkingBath pc M hM)
      one_pos one_pos one_pos one_pos one_pos one_pos).mp test)

end Orbit

#print axioms orbit_dimension
#print axioms orbit_transfer
#print axioms completeOrbit

/-- A completed model supplies both reduced tests, without a new funding
or horizon-bath orbit hypothesis. -/
def normalizeOrbit (P : SpinePremises) : SpinePremises :=
  @completeOrbit P.horDim P.horMeasurer P.horNull P.spatialDim P.Spacetime P.spacetimeRegion
    P.measurerField P.weakField P.hSpatialDim P.ledgersBalance
    ((orbit_transfer P.horMeasurer P.weakField P.hSpatialDim P.ledgersBalance
      (BlackHole.hawkingBath P.pc P.M_bh P.hM_bh) P.hOrbL P.hOrbMass P.hOrbDelta0
      P.hOrbDeltaV P.hOrbEps P.hOrbDt).mpr P.maintainsOrbit)
    P.pc P.M_bh P.hM_bh P.cascadeBath P.cascade P.hHorNull
    (by rw [← spatialDim_eq_three_of_premises P]
        exact (flow_fits _ _ _).mp ⟨_, ⟨P.flowRec⟩, existing P⟩)
    P.selfSimilar P.hRe_gt P.horBalanced P.hHorEta P.flrw P.flrwBalance
    P.cosmicWebMeasure P.instCosmicWebProb P.cosmicWebNeg P.cosmicWebSing P.gwM1 P.hGwM1Lo
    P.hGwM1Hi P.gwM2 P.hGwM2Lo P.hGwM2Hi P.gwMf P.hGwMfLo P.gwChi1 P.hGwChi1Lo P.hGwChi1Hi
    P.gwChi2 P.hGwChi2Lo P.hGwChi2Hi P.gwChif P.hGwChifLo P.hGwChifHi P.gw250114M P.hGw250114M
    P.bellS P.hBellS P.opticalClockV P.hOpticalClockV P.torsionK3 P.hTorsionK3 P.torsionEps
    P.hTorsionEps P.torsionF P.hTorsionFitLo P.hTorsionFitHi P.landauerBath P.landauerProc
    P.landauerBlank P.hLandauerInit P.hLandauerFinal P.hLandauerCeil P.szilardBath P.szilardProc
    P.hSzilardJoint P.hSzilardCeil P.MalamentM₁ P.instTopM₁ P.MalamentM₂ P.instTopM₂ P.malament
    P.hMalamentDist P.omegaLower

theorem normalizeOrbit_idempotent (P : SpinePremises) :
    normalizeOrbit (normalizeOrbit P) = normalizeOrbit P := rfl

#print axioms normalizeOrbit
#print axioms normalizeOrbit_idempotent

-- Catch changes to the constructor interface and check definitional equality
-- of every projection outside the cut, including dependent fields.
open Lean Meta in
run_cmd do
  let spine := ``SpinePremises
  let fields := getStructureFields (← getEnv) spine
  let replaced := #[`MargA, `instFintypeMargA, `MargB, `instFintypeMargB, `HorCell,
    `instDecEqHorCell, `instFintypeHorCell, `marginalStep, `pA, `pB, `hDiscard,
    `stepRun, `hErase, `hExport]
  let kept := fields.filter fun name => !replaced.contains name
  unless fields.size == 102 && kept.size == 88 do
    throwError "Unexpected spine fields, check the cut boundary"
  Lean.Elab.Command.liftTermElabM do
    forallTelescope (← getConstInfo ``complete).type fun xs result => do
      let props ← xs.filterM fun x => do isProp (← inferType x)
      unless xs.size == 89 && props.size == 43 && result.isConstOf spine do
        throwError "Unexpected compact constructor signature"
    forallTelescope (← getConstInfo ``completeFlow).type fun xs result => do
      let props ← xs.filterM fun x => do isProp (← inferType x)
      unless xs.size == 87 && props.size == 43 && result.isConstOf spine do
        throwError "Unexpected flow constructor signature {xs.size}, {props.size} propositions"
    forallTelescope (← getConstInfo ``completeOrbit).type fun xs result => do
      let props ← xs.filterM fun x => do isProp (← inferType x)
      unless xs.size == 75 && props.size == 37 && result.isConstOf spine do
        throwError "Unexpected orbit constructor signature {xs.size}, {props.size} propositions"
    withLocalDeclD `P (mkConst spine) fun p => do
      let checkField (q : Expr) (name : Name) : MetaM Unit := do
        let proj := mkConst (spine ++ name)
        let a := mkApp proj p
        let b := mkApp proj q
        unless (← isDefEq (← inferType a) (← inferType b)) && (← isDefEq a b) do
          throwError "Compaction changed retained field {name}"

      for name in kept do
        checkField (mkApp (mkConst ``repack) p) name
        unless name == `flowChannels || name == `flowRec do
          checkField (mkApp (mkConst ``minimizeFlow) p) name
          unless #[`orbL, `hOrbL, `orbMass, `hOrbMass, `orbDelta0, `hOrbDelta0,
              `orbDeltaV, `hOrbDeltaV, `orbEps, `hOrbEps, `orbDt, `hOrbDt,
              `maintainsOrbit].contains name do
            checkField (mkApp (mkConst ``normalizeOrbit) p) name

#print axioms recorder_exists
#print axioms leastChannels
#print axioms leastRecorder
#print axioms least_le
#print axioms flow_fits
#print axioms flow_area_iff
#print axioms completeFlow
#print axioms minimizeFlow
#print axioms minimizeFlow_idempotent
#print axioms minimized_count
#print axioms flow_saving
#print axioms fixed
#print axioms area_iff
#print axioms complete
#print axioms existing
#print axioms repack
#print axioms repacked_spine
#print axioms repack_idempotent
#print axioms repack_minimum
#print axioms price_pos
#print axioms cycle_price

end
end SpineCutBudget
