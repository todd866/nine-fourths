import Unification.SpineWitness
import Unification.SpineEmergentTime
import Unification.AreaFromCut

/-!
# What the spine's cut and registrar require at a fixed horizon

From `lean/mathlib` run `lake env lean ../../checks/SpineCutBudget.lean`.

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

The spine places no normalization on k. A positive rescaling t multiplies
both flux and area by t² at fixed pencil weight. For n > 0, allowing that
choice reduces feasibility on a ray to strict positivity of flux. Even the
full eight clauses allow arbitrary enlargement with the same registrar.
A fixed linear receiver reading u, positive on this ray, selects k / u(k)
independently of the initial scale. Choosing the receiver is extra input.
-/

namespace SpineCutBudget

open Unification Unification.Spine Unification.SpineWitness
open Unification.Jacobson Unification.MeasuredSpacetime
open Unification.StosszahlFromErasure Unification.ErasureIntoGeometry

noncomputable section

variable {d : ℕ} (H : Measurer d) {k : Fin d → ℝ} {n : ℕ}

private def price := H.bath.kT * Real.log 2

private theorem price_pos : 0 < price H :=
  mul_pos H.bath.kT_pos (Real.log_pos one_lt_two)

private theorem cycle_price (n : ℕ) :
    (cycleRun H.bath n).totalHeat = price H * n := by
  refine (RecordPrice.ofSteadyRegistrar_spec (cycleRegistrar H.bath n)).1.trans ?_
  change (∑ _ : Fin (SteadyRegistrar.resets (SteadyRegistrar.cycle () n)), price H) = _
  simp [SteadyRegistrar.resets_cycle, mul_comm]

-- Existentially quantify just the cut and run. The horizon, vector and
-- number of flow channels are held fixed.
private def Fits (k : Fin d → ℝ) (n : ℕ) : Prop :=
  ∃ (A B Cell : Type) (_ : Fintype A) (_ : Fintype B)
    (_ : DecidableEq Cell) (_ : Fintype Cell)
    (T : (A × B) ≃ (A × B)) (p : Landauer.ProbDist A) (q : Landauer.ProbDist B)
    (R : RecordPrice.FiniteRegistrarRun Cell H.bath),
    (n : ℝ) ≤ coarseEntropyIncreaseBits T p q ∧
    mutualInfoBits ((p.prod q).mapEquiv T) ≤ R.erasedBits ∧ R.totalHeat ≤ H.deltaQ k

private theorem fixed :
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

private theorem area_iff (bal : LedgerBalances H) (hk : IsNull k) :
    Fits H k n ↔ 4 * Real.log 2 * measurerPlanckArea H * n ≤ H.deltaA k := by
  rw [fixed]
  refine ⟨area_ge_of_balanced_ledger_heat H bal hk, fun h => ?_⟩
  rw [← log_two_div_eta_eq_four_log_two_planckArea, div_mul_eq_mul_div,
    div_le_iff₀ H.η_pos] at h
  rw [price, bath_kT, bal k hk]
  linarith only [mul_le_mul_of_nonneg_left h (temperature_pos H).le]

private theorem existing (P : SpinePremises) :
    Fits P.horMeasurer P.horNull P.flowChannels :=
  ⟨P.MargA, P.MargB, P.HorCell, inferInstance, inferInstance, inferInstance, inferInstance,
    P.marginalStep, P.pA, P.pB, P.stepRun, P.hDiscard, P.hErase, P.hExport⟩

-- Fill the named arguments of the original constructor. Lean abstracts
-- over every remaining input, so there is no duplicate premises schema.
private def complete (hk : IsNull k) (funds : price H * n ≤ H.deltaQ k) :=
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
private def repack (P : SpinePremises) : SpinePremises :=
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

private theorem repacked_spine (P : SpinePremises) :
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

-- At the minimum heat budget every inequality in the original chain
-- is tight, even if the construction differs from the canonical one.
private theorem tight (P : SpinePremises)
    (eq : P.horMeasurer.deltaQ P.horNull = price P.horMeasurer * P.flowChannels) :
    coarseEntropyIncreaseBits P.marginalStep P.pA P.pB = P.flowChannels ∧
    P.stepRun.erasedBits = P.flowChannels ∧
    P.stepRun.totalHeat = P.horMeasurer.deltaQ P.horNull := by
  have pos := price_pos P.horMeasurer
  have mid := P.hErase
  rw [← coarseEntropyIncreaseBits_eq_mutualInfoBits] at mid
  have floor : price P.horMeasurer * P.stepRun.erasedBits ≤ P.stepRun.totalHeat := by
    rw [mul_comm]
    exact P.stepRun.totalHeat_ge_erasedBits
  have upper := le_of_mul_le_mul_left (floor.trans (P.hExport.trans eq.le)) pos
  exact ⟨le_antisymm (mid.trans upper) P.hDiscard, le_antisymm upper (P.hDiscard.trans mid),
    le_antisymm P.hExport (eq.le.trans
      ((mul_le_mul_of_nonneg_left (P.hDiscard.trans mid) pos.le).trans floor))⟩

private theorem channels_pos (P : SpinePremises) : 0 < (P.flowChannels : ℝ) := by
  obtain ⟨hr, hK, _⟩ := Interlock.gt_horizonInterlockThreshold_implies P.pc P.hM_bh P.hRe_gt
  let L := P.cascade.toCascadeCutoffLedger_of_uniformExcess
    (OneInterface.selfSimilarCutoff_implies_uniformExcessCutoff P.selfSimilar)
  have lower := P.flowRec.k41_channel_lower hr L.cutoffRatio_pos hK
    L.hK41_rate_derived L.hK41_visc_derived
  exact lt_of_lt_of_le (by positivity) lower

private theorem heat_pos (P : SpinePremises) : 0 < P.horMeasurer.deltaQ P.horNull :=
  (mul_pos (price_pos _) (channels_pos P)).trans_le ((fixed _).mp (existing P))

-- Only the scale of k changes. Balance relates the heat and area laws.
private theorem scale (bal : LedgerBalances H) (hk : IsNull k) {t : ℝ} (ht : 0 < t) :
    IsNull (t • k) ∧ H.deltaQ (t • k) = t ^ 2 * H.deltaQ k ∧
      H.deltaA (t • k) = t ^ 2 * H.deltaA k := by
  obtain ⟨null, area⟩ := AreaFromCut.null_area_smul H hk ht.ne'
  refine ⟨null, ?_, area⟩
  rw [bal _ null, bal _ hk, area, mul_left_comm]

private theorem on_ray (bal : LedgerBalances H) (hk : IsNull k) (hn : 0 < n) :
    (∃ t : ℝ, 0 < t ∧ Fits H (t • k) n) ↔ 0 < H.deltaQ k := by
  constructor
  · rintro ⟨t, ht, ok⟩
    have pos := (mul_pos (price_pos H) (Nat.cast_pos.mpr hn)).trans_le ((fixed H).mp ok)
    rw [(scale H bal hk ht).2.1] at pos
    exact pos_of_mul_pos_right pos (sq_nonneg t)
  · intro pos
    let x := price H * n / H.deltaQ k
    have hx : 0 < x := div_pos (mul_pos (price_pos H) (Nat.cast_pos.mpr hn)) pos
    have ht := Real.sqrt_pos.mpr hx
    refine ⟨Real.sqrt x, ht, (fixed H).mpr ?_⟩
    rw [(scale H bal hk ht).2.1, Real.sq_sqrt hx.le, div_mul_cancel₀ _ pos.ne']

-- Even allowing all replacements of the cut and run, a sufficiently
-- small positive normalization cannot support the same channel count.
private theorem too_small (P : SpinePremises) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ IsNull (t • P.horNull) ∧
      ¬ Fits P.horMeasurer (t • P.horNull) P.flowChannels := by
  let b := price P.horMeasurer * P.flowChannels
  let q := P.horMeasurer.deltaQ P.horNull
  have hb : 0 < b := mul_pos (price_pos _) (channels_pos P)
  have hq : 0 < q := heat_pos P
  have enough : b ≤ q := (fixed _).mp (existing P)
  let x := b / 2 / q
  have hx : 0 < x := by unfold x; positivity
  have small : x < 1 := (div_lt_iff₀ hq).mpr (by linarith)
  have ht := Real.sqrt_pos.mpr hx
  obtain ⟨null, heat, _⟩ := scale _ P.horBalanced P.hHorNull ht
  refine ⟨Real.sqrt x, ht, ?_, null, ?_⟩
  · nlinarith [Real.sq_sqrt hx.le]
  · rw [fixed, heat, Real.sq_sqrt hx.le]
    change ¬ b ≤ (b / 2 / q) * q
    rw [div_mul_cancel₀ _ hq.ne']
    linarith

-- Keep all data, including the original implementation, except for
-- the scale of the generator. Update its null and export proofs.
private def enlarge (P : SpinePremises) (t : ℝ) (ht : 1 ≤ t) : SpinePremises :=
  { P with
    horNull := t • P.horNull
    hHorNull := (scale _ P.horBalanced P.hHorNull (zero_lt_one.trans_le ht)).1
    hExport := by
      rw [(scale _ P.horBalanced P.hHorNull (zero_lt_one.trans_le ht)).2.1]
      exact P.hExport.trans (le_mul_of_one_le_left (heat_pos P).le (one_le_pow₀ ht)) }

private theorem enlarge_area (P : SpinePremises) {t : ℝ} (ht : 1 ≤ t) :
    let Q := enlarge P t ht
    Q.horMeasurer.deltaA Q.horNull = t ^ 2 * P.horMeasurer.deltaA P.horNull ∧
    Q.stepRun.totalHeat = P.stepRun.totalHeat ∧
    Q.flowChannels = P.flowChannels ∧
    ((BulkClause Q ∧ FixedSectorClause ∧ MobileSectorClause ∧ RecordsClause ∧
      EmergentSpacetimeClause Q ∧ ObservationMatchClause Q ∧ PerPulseLawsClause) ∧
      RegistrationCore.Schwarzschild.EmergentTimeClause) :=
  ⟨(scale _ P.horBalanced P.hHorNull (zero_lt_one.trans_le ht)).2.2, rfl, rfl,
    emergent_spacetime_with_time (enlarge P t ht)⟩

-- A possible additional input. A receiver chooses a linear reading u,
-- positive on this ray, before specifying the number of channels.
private def calibrated (u : (Fin d → ℝ) →ₗ[ℝ] ℝ) (k : Fin d → ℝ) :=
  (u k)⁻¹ • k

include H in
private theorem reading (u : (Fin d → ℝ) →ₗ[ℝ] ℝ) (hu : 0 < u k)
    (hk : IsNull k) (t : ℝ) (ht : 0 < t) :
    IsNull (calibrated u k) ∧ u (calibrated u k) = 1 ∧
    calibrated u (t • k) = calibrated u k := by
  refine ⟨(AreaFromCut.null_area_smul H hk (inv_pos.mpr hu).ne').1, ?_, ?_⟩
  · rw [calibrated, map_smul, smul_eq_mul, inv_mul_cancel₀ hu.ne']
  · rw [calibrated, map_smul, smul_eq_mul, mul_inv_rev, smul_smul, mul_assoc,
      inv_mul_cancel₀ ht.ne', mul_one, calibrated]

private theorem calibrated_iff (bal : LedgerBalances H) (hk : IsNull k)
    (u : (Fin d → ℝ) →ₗ[ℝ] ℝ) (hu : 0 < u k) :
    Fits H (calibrated u k) n ↔ price H * n * (u k) ^ 2 ≤ H.deltaQ k := by
  rw [fixed, calibrated, (scale H bal hk (inv_pos.mpr hu)).2.1, inv_pow, inv_mul_eq_div,
    le_div_iff₀ (pow_pos hu 2)]

-- A balanced horizon with exactly one bit of capacity at k = e₀ + e₁.
private def oneBit :=
  horizonMeasurer 1 one_pos (horizonScale 1 (1 / (2 * Real.pi) * Real.log 2))

private theorem oneBit_heat : oneBit.deltaQ nullVec4 = price oneBit := by
  rw [price, bath_kT, oneBit, horizonMeasurer_temperature]
  let a := 1 / (2 * Real.pi) * (1 : ℝ)
  let b := dotProduct nullVec4 nullVec4
  let v := 1 / (2 * Real.pi) * Real.log 2
  have pos : 0 < a * b := mul_pos (by unfold a; positivity) nullVec4_dot_pos
  change a * (v / (a * b)) * b = v
  rw [mul_comm a, mul_assoc, div_mul_cancel₀ _ pos.ne']

private def timeReading : (Fin 4 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 0

private theorem one_vs_four :
    Fits oneBit nullVec4 1 ∧ ¬ Fits oneBit nullVec4 2 ∧
    Fits oneBit ((2 : ℝ) • nullVec4) 4 ∧
    ¬ Fits oneBit ((2 : ℝ) • nullVec4) 5 ∧
    ¬ Fits oneBit (calibrated timeReading ((2 : ℝ) • nullVec4)) 2 := by
  have bal : LedgerBalances oneBit := horizonMeasurer_balanced _ _ _
  have unit : timeReading nullVec4 = 1 := by
    norm_num [timeReading, nullVec4, Jacobson.basisVec]
  have two : (0 : ℝ) < 2 := by norm_num
  have same := (reading oneBit timeReading (unit.symm ▸ one_pos) nullVec4_isNull 2 two).2.2
  rw [same, calibrated, unit, inv_one, one_smul, fixed, fixed, fixed, fixed,
    (scale _ bal nullVec4_isNull two).2.1, oneBit_heat]
  have hp := price_pos oneBit
  norm_num
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

#print axioms fixed
#print axioms area_iff
#print axioms complete
#print axioms existing
#print axioms repacked_spine
#print axioms tight
#print axioms on_ray
#print axioms too_small
#print axioms enlarge_area
#print axioms reading
#print axioms calibrated_iff
#print axioms one_vs_four

end
end SpineCutBudget
