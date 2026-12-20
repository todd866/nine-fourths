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
    withLocalDeclD `P (mkConst spine) fun p => do
      let q := mkApp (mkConst ``repack) p
      for name in kept do
        let proj := mkConst (spine ++ name)
        let a := mkApp proj p
        let b := mkApp proj q
        unless (← isDefEq (← inferType a) (← inferType b)) && (← isDefEq a b) do
          throwError "Compaction changed retained field {name}"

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
