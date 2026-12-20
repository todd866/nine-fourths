import Unification.SpineWitness
import Unification.SpineEmergentTime
import Unification.AreaFromCut
import Unification.NearThreshold
import Unification.RegistrationHeat.Saturation
import Unification.RegistrationHeat.QuantumBound
import Unification.WriteResetCycle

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

/-!
## The output when both registers have the minimum size

Every spine instance needs at least 2^n states on each side. At equality on
both sides, the discard inequality forces the joint output law to be uniform
on the graph of a bijection. Every choice of bijection can be realized from
a uniform source and a blank by a self-inverse interaction. This classifies
the output law. It leaves the interaction away from the support undetermined.

The actual output of any such instance can be relabelled into two identical
words. Their common law is the product of the input laws of all n resets of
the canonical registrar. This is a joint distribution identity. The spine
does not specify a mechanism for transporting a word to that registrar.

For a reset on the second register alone, the budget in `fixed` is exact.
Allowing access to a reading f of the first register changes the endpoints.
The new minimum is kT times (n log 2 minus the entropy of the reading), with
entropy in nats. The initial law is the actual joint law of reading and record.
The final law preserves the reading's marginal and blanks the record. These
are Clausius endpoint processes. They impose no trajectory or samplewise
preservation requirement, and exclude the cost of obtaining the reading.
-/

section Registers

open Landauer FeedbackBound RegistrationCore

variable {A B : Type} [Fintype A] [Fintype B] (J : ProbDist (A × B))

private theorem first [DecidableEq A] :
    pushDist Prod.fst J = fstMarginal J :=
  ProbDist.ext (pushDist_fst_prob J)

private theorem second [DecidableEq B] :
    pushDist Prod.snd J = sndMarginal J :=
  ProbDist.ext (pushDist_snd_prob J)

private theorem log_size {X : Type} [Fintype X] (h : Fintype.card X = 2 ^ n) :
    Real.log (Fintype.card X : ℝ) = n * Real.log 2 := by
  rw [h, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]

private theorem max_info (ha : Fintype.card A = 2 ^ n) (hb : Fintype.card B = 2 ^ n)
    (full : (n : ℝ) ≤ mutualInfoBits J) :
    shannonEntropy (fstMarginal J) = n * Real.log 2 ∧
    shannonEntropy (sndMarginal J) = n * Real.log 2 ∧
    shannonEntropy J = n * Real.log 2 := by
  classical
  have a := (shannonEntropy_le_log_card (fstMarginal J)).trans_eq (log_size ha)
  have b := (shannonEntropy_le_log_card (sndMarginal J)).trans_eq (log_size hb)
  have x := shannonEntropy_push_le Prod.fst J
  have y := shannonEntropy_push_le Prod.snd J
  rw [first] at x
  rw [second] at y
  rw [mutualInfoBits, le_div_iff₀ (Real.log_pos one_lt_two), FeedbackBound.mutualInfo] at full
  exact ⟨by linarith, by linarith, by linarith⟩

variable [Nonempty A] [DecidableEq B]

private theorem forced_copy (ha : Fintype.card A = 2 ^ n) (hb : Fintype.card B = 2 ^ n)
    (full : (n : ℝ) ≤ mutualInfoBits J) :
    ∃ e : A ≃ B, J = codeReadoutJoint ProbDist.uniform e := by
  classical
  obtain ⟨left, right, both⟩ := max_info J ha hb full
  have uniform := (NearThreshold.shannonEntropy_eq_log_card_iff_uniform (fstMarginal J)).mp
    (left.trans (log_size ha).symm)
  have rows := (shannonEntropy_push_eq_iff_injOn Prod.fst J).mp
    (by rw [first, left, both])
  have cols := (shannonEntropy_push_eq_iff_injOn Prod.snd J).mp
    (by rw [second, right, both])
  have fill : ∀ a : A, ∃ b : B, 0 < J.prob (a, b) := by
    intro a
    have pos : 0 < (fstMarginal J).prob a := by
      rw [uniform]
      exact inv_pos.mpr (fstMarginal J).card_pos_real
    by_contra! h
    exact pos.not_ge (Finset.sum_nonpos (fun b _ => h b))
  choose f hf using fill
  have inject : Function.Injective f := by
    intro a a' h
    exact congrArg Prod.fst (cols (hf a) (hf a') h)
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inject, ha.trans hb.symm⟩)
  have off : ∀ a b, b ≠ e a → J.prob (a, b) = 0 := by
    intro a b h
    exact le_antisymm (le_of_not_gt fun pos =>
      h (congrArg Prod.snd (rows pos (hf a) rfl))) (J.nonneg _)
  refine ⟨e, ?_⟩
  ext ⟨a, b⟩
  change J.prob (a, b) = (ProbDist.uniform : ProbDist A).prob a * (if b = e a then 1 else 0)
  split_ifs with h
  · subst b
    rw [mul_one, ← uniform]
    change J.prob (a, e a) = ∑ b, J.prob (a, b)
    exact (Finset.sum_eq_single (e a) (fun b _ h => off a b h)
      (fun h => False.elim (h (Finset.mem_univ _)))).symm
  · rw [off a b h, mul_zero]

private theorem full_iff (ha : Fintype.card A = 2 ^ n) (hb : Fintype.card B = 2 ^ n) :
    (n : ℝ) ≤ mutualInfoBits J ↔ ∃ e : A ≃ B, J = codeReadoutJoint ProbDist.uniform e := by
  refine ⟨forced_copy J ha hb, ?_⟩
  rintro ⟨e, rfl⟩
  rw [mutualInfoBits, le_div_iff₀ (Real.log_pos one_lt_two), mutualInfo_codeReadoutJoint]
  have proj := (shannonEntropy_push_eq_iff_injOn Prod.snd
    (codeReadoutJoint ProbDist.uniform e)).mpr (by
      rintro ⟨a, b⟩ ha' ⟨c, d⟩ hc' (h : b = d)
      have hit : ∀ a b, 0 < (codeReadoutJoint ProbDist.uniform e).prob (a, b) → b = e a := by
        intro a b pos
        by_contra miss
        simp [codeReadoutJoint, channelJoint, ProbDist.pointMass, miss] at pos
      exact Prod.ext (e.injective ((hit a b ha').symm.trans (h.trans (hit c d hc')))) h)
  rw [second, WriteResetCycle.shannonEntropy_codeReadoutJoint,
    shannonEntropy_uniform, log_size ha] at proj
  exact proj.ge

-- Every dictionary is attainable. The controlled swap is its own inverse.
private def encode (e : A ≃ B) (blank : B) : (A × B) ≃ (A × B) where
  toFun x := (x.1, Equiv.swap blank (e x.1) x.2)
  invFun x := (x.1, Equiv.swap blank (e x.1) x.2)
  left_inv _ := Prod.ext rfl (Equiv.swap_apply_self _ _ _)
  right_inv _ := Prod.ext rfl (Equiv.swap_apply_self _ _ _)

private theorem realized (e : A ≃ B) (blank : B) :
    (∀ a, encode e blank (a, blank) = (a, e a)) ∧
    (∀ x, encode e blank (encode e blank x) = x) ∧
    ((ProbDist.uniform : ProbDist A).prod (ProbDist.pointMass blank)).mapEquiv
      (encode e blank) = codeReadoutJoint ProbDist.uniform e := by
  refine ⟨fun a => Prod.ext rfl (Equiv.swap_apply_left _ _),
    (encode e blank).left_inv, ?_⟩
  ext ⟨a, b⟩
  have swap : Equiv.swap blank (e a) b = blank ↔ b = e a := by
    exact ⟨fun h => (Equiv.swap blank (e a)).injective
      (h.trans (Equiv.swap_apply_right _ _).symm), fun h => h ▸ Equiv.swap_apply_right _ _⟩
  simp [ProbDist.mapEquiv, ProbDist.prod, encode, ProbDist.pointMass, codeReadoutJoint,
    channelJoint, swap]

omit [Nonempty A] in
private theorem record_alone (ha : Fintype.card A = 2 ^ n) (hb : Fintype.card B = 2 ^ n)
    (full : (n : ℝ) ≤ mutualInfoBits J) (blank : B) :
    (∃ r : ThermodynamicProcess (Ω := B) H.bath, r.initial = sndMarginal J ∧
      r.final = ProbDist.pointMass blank ∧ r.heat ≤ H.deltaQ k) ↔ Fits H k n := by
  have cost : H.bath.kT * shannonEntropy (sndMarginal J) = price H * n := by
    rw [(max_info J ha hb full).2.1, price]
    ring
  rw [fixed, ← cost]
  constructor
  · rintro ⟨r, start, stop, paid⟩
    exact (WriteResetCycle.reset_costs r blank start stop).2.2.1.trans paid
  · intro budget
    obtain ⟨r, start, stop, exactHeat⟩ := WriteResetCycle.reset_cost_is_exact H.bath J blank
    exact ⟨r, start, stop, exactHeat.le.trans budget⟩

end Registers

section Access

open Landauer FeedbackBound RegistrationCore

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq B] [DecidableEq C] (J : ProbDist (A × B)) (f : A → C)

-- The retained reading comes from the same joint output as the record.
private def exposed : ProbDist (C × B) := pushDist (fun x => (f x.1, x.2)) J
private def retained : ProbDist C := pushDist (fun x => f x.1) J

private def LocalReset (blank : B) (budget : ℝ) : Prop :=
  ∃ r : ThermodynamicProcess (Ω := C × B) H.bath,
    r.initial = exposed J f ∧ r.final = (retained J f).prod (ProbDist.pointMass blank) ∧
    r.heat ≤ budget

private theorem access_cost (ha : Fintype.card A = 2 ^ n) (hb : Fintype.card B = 2 ^ n)
    (full : (n : ℝ) ≤ mutualInfoBits J) (blank : B) (budget : ℝ) :
    LocalReset H J f blank budget ↔
      H.bath.kT * (shannonEntropy J - shannonEntropy (retained J f)) ≤ budget := by
  obtain ⟨_, right, both⟩ := max_info J ha hb full
  have cols := (shannonEntropy_push_eq_iff_injOn Prod.snd J).mp
    (by rw [second, right, both])
  have start : shannonEntropy (exposed J f) = shannonEntropy J :=
    (shannonEntropy_push_eq_iff_injOn _ _).mpr
      (fun _ hx _ hy heq => cols hx hy (congrArg (Prod.snd (α := C)) heq))
  have cost : shannonEntropy (exposed J f) -
      shannonEntropy ((retained J f).prod (ProbDist.pointMass blank)) =
      shannonEntropy J - shannonEntropy (retained J f) := by
    rw [start, shannonEntropy_prod, shannonEntropy_pointMass, add_zero]
  constructor
  · rintro ⟨r, initial, final, paid⟩
    rw [← cost, ← initial, ← final]
    exact (heat_ge_of_second_law r).trans paid
  · intro paid
    rw [← cost] at paid
    exact ⟨⟨_, _, _, second_law_of_heat_ge_entropy_drop _ _ le_rfl⟩, rfl, rfl, paid⟩

private theorem zero_iff (ha : Fintype.card A = 2 ^ n) (hb : Fintype.card B = 2 ^ n)
    (full : (n : ℝ) ≤ mutualInfoBits J) (blank : B) :
    LocalReset H J f blank 0 ↔ Function.Injective f := by
  classical
  have : Nonempty A := Fintype.card_pos_iff.mp (by rw [ha]; positivity)
  have simple : LocalReset H J f blank 0 ↔
      Set.InjOn (fun x : A × B => f x.1) {x | 0 < J.prob x} := by
    rw [access_cost H J f ha hb full, ← shannonEntropy_push_eq_iff_injOn]
    change _ ↔ shannonEntropy (retained J f) = _
    constructor
    · intro h
      have le : shannonEntropy J - shannonEntropy (retained J f) ≤ 0 :=
        le_of_mul_le_mul_left (by rw [mul_zero]; exact h) H.bath.kT_pos
      exact le_antisymm (shannonEntropy_push_le _ _) (sub_nonpos.mp le)
    · intro eq
      rw [eq, sub_self, mul_zero]
  rw [simple]
  constructor
  · intro inj
    obtain ⟨e, he⟩ := forced_copy J ha hb full
    have pos : ∀ a, 0 < J.prob (a, e a) := by
      intro a
      rw [he]
      simp [codeReadoutJoint, channelJoint, ProbDist.pointMass]
      exact inv_pos.mpr (fstMarginal J).card_pos_real
    exact fun a b h => congrArg Prod.fst (inj (pos a) (pos b) h)
  · intro inj
    obtain ⟨left, _, both⟩ := max_info J ha hb full
    have rows := (shannonEntropy_push_eq_iff_injOn Prod.fst J).mp
      (by rw [first, left, both])
    exact fun _ hx _ hy h => rows hx hy (inj h)

end Access

section Wiring

open Landauer FeedbackBound

private theorem matching (n : ℕ) {A B : Type} [Fintype A] [Fintype B]
    (ha : Fintype.card A = 2 ^ n) (hb : Fintype.card B = 2 ^ n)
    (J : ProbDist (A × B)) (full : (n : ℝ) ≤ mutualInfoBits J) :
    let R := cycleRun H.bath n
    ∃ (order : Fin n ≃ Fin (SteadyRegistrar.resets R.ops))
      (left : A ≃ (Fin n → Bool)) (right : B ≃ (Fin n → Bool)),
      J.mapEquiv (left.prodCongr right) =
        ProbDist.copyDist (ProbDist.pi fun i => (R.resetProc (order i)).initial) ∧
      R.totalHeat = H.bath.kT * shannonEntropy (sndMarginal J) := by
  classical
  have : Nonempty A := Fintype.card_pos_iff.mp (by rw [ha]; positivity)
  obtain ⟨e, he⟩ := forced_copy J ha hb full
  let R := cycleRun H.bath n
  let order : Fin n ≃ Fin (SteadyRegistrar.resets R.ops) :=
    finCongr (SteadyRegistrar.resets_cycle () n).symm
  let left : A ≃ (Fin n → Bool) := Fintype.equivOfCardEq (by simp [ha])
  let right := e.symm.trans left
  refine ⟨order, left, right, ?_, ?_⟩
  · have bitLaw : (ProbDist.pi fun i => (R.resetProc (order i)).initial) =
        ProbDist.uniformBits n := rfl
    change J.mapEquiv (left.prodCongr right) =
      ProbDist.copyDist (ProbDist.pi fun i => (R.resetProc (order i)).initial)
    rw [bitLaw, ProbDist.uniformBits_eq_uniform, he]
    ext ⟨x, y⟩
    change (Fintype.card A : ℝ)⁻¹ * (if e (left.symm y) = e (left.symm x) then 1 else 0) =
      (if y = x then (Fintype.card (Fin n → Bool) : ℝ)⁻¹ else 0)
    simp [Fintype.card_congr left, mul_ite]
  · rw [cycle_price, (max_info J ha hb full).2.1, price]
    ring

end Wiring

section Spine

open Landauer FeedbackBound RegistrationCore

private def output (P : SpinePremises) : ProbDist (P.MargA × P.MargB) :=
  (P.pA.prod P.pB).mapEquiv P.marginalStep

private theorem full_output (P : SpinePremises) :
    (P.flowChannels : ℝ) ≤ mutualInfoBits (output P) := by
  rw [output, ← coarseEntropyIncreaseBits_eq_mutualInfoBits]
  exact P.hDiscard

private theorem minimum (P : SpinePremises) :
    2 ^ P.flowChannels ≤ Fintype.card P.MargA ∧
    2 ^ P.flowChannels ≤ Fintype.card P.MargB := by
  classical
  have full := full_output P
  rw [mutualInfoBits, le_div_iff₀ (Real.log_pos one_lt_two), FeedbackBound.mutualInfo] at full
  have x := shannonEntropy_push_le Prod.fst (output P)
  have y := shannonEntropy_push_le Prod.snd (output P)
  rw [first] at x
  rw [second] at y
  have lower {X : Type} [Fintype X] (q : ProbDist X)
      (hq : P.flowChannels * Real.log 2 ≤ shannonEntropy q) :
      2 ^ P.flowChannels ≤ Fintype.card X := by
    have le := hq.trans (shannonEntropy_le_log_card q)
    rw [← Real.log_pow] at le
    have h := (Real.log_le_log_iff (by positivity) q.card_pos_real).mp le
    exact_mod_cast h
  exact ⟨lower (fstMarginal (output P)) (by linarith),
    lower (sndMarginal (output P)) (by linarith)⟩

private theorem actual_word (P : SpinePremises)
    (ha : Fintype.card P.MargA = 2 ^ P.flowChannels)
    (hb : Fintype.card P.MargB = 2 ^ P.flowChannels) :
    let R := (repack P).stepRun
    ∃ (order : Fin P.flowChannels ≃ Fin (SteadyRegistrar.resets R.ops))
      (left : P.MargA ≃ (Fin P.flowChannels → Bool))
      (right : P.MargB ≃ (Fin P.flowChannels → Bool)),
      (output P).mapEquiv (left.prodCongr right) =
        ProbDist.copyDist (ProbDist.pi fun i => (R.resetProc (order i)).initial) ∧
      R.totalHeat = P.horMeasurer.bath.kT * shannonEntropy (sndMarginal (output P)) :=
  matching P.horMeasurer P.flowChannels ha hb (output P) (full_output P)

-- An independent receiver calibration and access to a retained record
-- change the test in different ways.
private theorem calibrated_reset (P : SpinePremises)
    (ha : Fintype.card P.MargA = 2 ^ P.flowChannels)
    (hb : Fintype.card P.MargB = 2 ^ P.flowChannels)
    {C : Type} [Fintype C] [DecidableEq C] [DecidableEq P.MargB]
    (f : P.MargA → C) (blank : P.MargB)
    (u : (Fin P.horDim → ℝ) →ₗ[ℝ] ℝ) (hu : 0 < u P.horNull) :
    let M := P.horMeasurer
    let v := P.horNull
    LocalReset M (output P) f blank (M.deltaQ (calibrated u v)) ↔
      (price M * P.flowChannels - M.bath.kT * shannonEntropy (retained (output P) f)) *
        (u v) ^ 2 ≤ M.deltaQ v := by
  dsimp only
  rw [access_cost _ _ _ ha hb (full_output P),
    (max_info _ ha hb (full_output P)).2.2, calibrated,
    (scale _ P.horBalanced P.hHorNull (inv_pos.mpr hu)).2.1, inv_pow, inv_mul_eq_div,
    le_div_iff₀ (pow_pos hu 2), price]
  ring_nf

end Spine

section TwoBits

open Landauer FeedbackBound RegistrationCore

private abbrev Pair := Bool × Bool
private def twoBits : ProbDist (Pair × Pair) :=
  codeReadoutJoint ProbDist.uniform (Equiv.refl Pair)

private theorem partial_access :
    let b := (false, false)
    let Q := oneBit.deltaQ nullVec4
    (¬ ∃ r : ThermodynamicProcess (Ω := Pair) oneBit.bath, r.initial = sndMarginal twoBits ∧
      r.final = ProbDist.pointMass b ∧ r.heat ≤ Q) ∧
    (∀ q, LocalReset oneBit twoBits Prod.fst b q ↔ price oneBit ≤ q) ∧
    LocalReset oneBit twoBits Prod.fst b Q ∧
    LocalReset oneBit twoBits id b 0 := by
  have card : Fintype.card Pair = 2 ^ 2 := by decide
  have full : ((2 : ℕ) : ℝ) ≤ mutualInfoBits twoBits :=
    (full_iff _ card card).mpr ⟨Equiv.refl _, rfl⟩
  have bit : retained twoBits Prod.fst = ProbDist.uniformBit := by
    ext x
    rw [retained, pushDist_prob, Finset.sum_filter, Fintype.sum_prod_type]
    cases x <;> norm_num [twoBits, codeReadoutJoint, channelJoint, ProbDist.pointMass,
      ProbDist.uniformBit, ProbDist.uniform, Pair, Fintype.sum_prod_type, Fintype.sum_bool]
  have pay : ∀ q, LocalReset oneBit twoBits Prod.fst (false, false) q ↔ price oneBit ≤ q := by
    intro q
    rw [access_cost _ _ _ card card full, (max_info _ card card full).2.2, bit,
      shannonEntropy_uniformBit, price]
    norm_num
    ring_nf
  exact ⟨fun h => one_vs_four.2.1 ((record_alone oneBit twoBits card card full _).mp h),
    pay, (pay _).mpr oneBit_heat.ge, (zero_iff _ _ _ card card full _).mpr Function.injective_id⟩

end TwoBits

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
#print axioms full_iff
#print axioms realized
#print axioms record_alone
#print axioms access_cost
#print axioms zero_iff
#print axioms minimum
#print axioms actual_word
#print axioms calibrated_reset
#print axioms partial_access

end
end SpineCutBudget
