import Mathlib.Dynamics.Ergodic.Conservative
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import SpineFlowSignal
import SpineDilation
import Unification.SpineWitnessCurved
import Unification.LedgerFromRecords
import Unification.NearThreshold
import Unification.RegistrationHeat.MergingHorizon
import Unification.RegistrationHeat.QuantumClausius
import Unification.RegistrationHeat.Saturation
import Unification.RegistrationHeat.TickAction
import Unification.RegistrationHeat.QuantumBound
import Unification.WriteResetCycle

/-!
# Consequences of the compact spine constructor

From lean/mathlib with dependencies built, use a temporary import directory.

```sh
lake env bash -eu -c '
  out=$(mktemp -d)
  trap "unlink $out/SpineFlowSignal.olean; unlink $out/SpineCompact.olean; unlink $out/SpineDilation.olean; rmdir $out" EXIT
  export LEAN_PATH="$out:$LEAN_PATH"
  lean --root=../../checks -o "$out/SpineCompact.olean" ../../checks/SpineCompact.lean
  lean --root=../../checks -o "$out/SpineFlowSignal.olean" ../../checks/SpineFlowSignal.lean
  lean --root=../../checks -o "$out/SpineDilation.olean" ../../checks/SpineDilation.lean
  lean ../../checks/SpineCutBudget.lean
'
```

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

private theorem exposed_entropy (ha : Fintype.card A = 2 ^ n) (hb : Fintype.card B = 2 ^ n)
    (full : (n : ℝ) ≤ mutualInfoBits J) : shannonEntropy (exposed J f) = shannonEntropy J := by
  obtain ⟨_, right, both⟩ := max_info J ha hb full
  have cols := (shannonEntropy_push_eq_iff_injOn Prod.snd J).mp
    (by rw [second, right, both])
  exact (shannonEntropy_push_eq_iff_injOn _ _).mpr
    (fun _ hx _ hy heq => cols hx hy (congrArg (Prod.snd (α := C)) heq))

private theorem access_cost (ha : Fintype.card A = 2 ^ n) (hb : Fintype.card B = 2 ^ n)
    (full : (n : ℝ) ≤ mutualInfoBits J) (blank : B) (budget : ℝ) :
    LocalReset H J f blank budget ↔
      H.bath.kT * (shannonEntropy J - shannonEntropy (retained J f)) ≤ budget := by
  have cost : shannonEntropy (exposed J f) -
      shannonEntropy ((retained J f).prod (ProbDist.pointMass blank)) =
      shannonEntropy J - shannonEntropy (retained J f) := by
    rw [exposed_entropy J f ha hb full, shannonEntropy_prod, shannonEntropy_pointMass, add_zero]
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

section Adaptive
open SpineFlowSignal Landauer MeasureTheory Whole
open scoped ENNReal

/-- Law of the second register in any chosen binary labelling, even when
the observation history and decision time depend on the source word. -/
theorem written_law (P : SpinePremises)
    (out : Word P × ℝ → Word P × Word P)
    (ok : ∀ᵐ i ∂source P, out i = (i.1,i.1))
    (bits : Word P ≃ (Fin P.flowChannels → Bool)) (x : Fin P.flowChannels → Bool) :
    (source P {i | bits (out i).2 = x}).toReal =
      (ProbDist.uniformBits P.flowChannels).prob x := by
  have eq : {i | bits (out i).2 = x} =ᵐ[source P] {i | i.1 = bits.symm x} := by
    filter_upwards [ok] with i hi
    rw [hi]
    exact bits.eq_symm_apply.symm
  rw [measure_congr eq, word_law, ProbDist.uniformBits_eq_uniform]
  change (Fintype.card (Word P) : ℝ)⁻¹ = (Fintype.card (Fin P.flowChannels → Bool) : ℝ)⁻¹
  rw [Fintype.card_congr bits]

/-- The extra Boolean says whether the very first pair certified the word. -/
def flagMass (P : SpinePremises) (T : Word P × ℝ → ℕ) (w : Word P) (d : Bool) :=
  (source P).real {i | i.1 = w ∧ decide (T i = 0) = d}

theorem flag_sum (P : SpinePremises) {T : Word P × ℝ → ℕ} (hm : Measurable T)
    (w : Word P) :
    flagMass P T w true + flagMass P T w false = (repack P).pA.prob w := by
  let A := {i : Word P × ℝ | i.1 = w ∧ T i = 0}
  let B := {i : Word P × ℝ | i.1 = w ∧ T i ≠ 0}
  have dis : Disjoint A B := Set.disjoint_left.mpr fun _ h g => g.2 h.2
  have mb : MeasurableSet B :=
    (measurable_fst (measurableSet_singleton w)).inter (hm (measurableSet_singleton 0)).compl
  have union : A ∪ B = {i | i.1 = w} := by ext; simp [A,B, ← and_or_left]; exact fun _ => em _
  simp only [flagMass, decide_eq_true_eq, decide_eq_false_iff_not]
  rw [← measureReal_union dis mb, union]
  exact word_law P w

theorem flag_bounds (P : SpinePremises) {T : Word P × ℝ → ℕ}
    (time : ∀ᵐ i ∂source P, Deadline i.2 (T i)) (w : Word P) :
    (repack P).pA.prob w * (1/8) ≤ flagMass P T w true ∧
    flagMass P T w true ≤ (repack P).pA.prob w * (1/2) := by
  have mass (r : ℝ) (lo : 0 < r) (hi : r ≤ 1) :
      (source P).real ({w} ×ˢ Set.Icc r 1) = (repack P).pA.prob w * (1-r) := by
    have sub : Set.Icc r 1 ⊆ Set.Ioc (0 : ℝ) 1 := fun _ h => ⟨lo.trans_le h.1,h.2⟩
    rw [Measure.real, rectangle, Measure.count_singleton, one_mul,
      Measure.restrict_apply measurableSet_Icc, Set.inter_eq_self_of_subset_left sub,
      Real.volume_Icc, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hi)]
    rfl
  constructor
  · rw [show (1:ℝ)/8 = 1 - 7/8 by norm_num, ← mass _ (by norm_num) (by norm_num)]
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [time] with i h
    intro mem
    refine ⟨mem.1, decide_eq_true ?_⟩
    by_contra ne
    have late := h.2 0 (Nat.pos_of_ne_zero ne)
    simp only [pow_zero, one_mul] at late
    exact (not_lt_of_ge mem.2.1) late
  · conv_rhs => rw [show (1:ℝ)/2 = 1 - 1/2 by norm_num, ← mass _ (by norm_num) (by norm_num)]
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [time,radius_ae P] with i h hr
    intro mem
    have sat := h.1
    rw [of_decide_eq_true mem.2] at sat
    norm_num at sat
    exact ⟨mem.1, by linarith, hr.2⟩

def flagLaw (P : SpinePremises) {T : Word P × ℝ → ℕ} (hm : Measurable T) :
    ProbDist (Word P × Bool) where
  prob x := flagMass P T x.1 x.2
  nonneg _ := ENNReal.toReal_nonneg
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, flag_sum P hm]
    exact (repack P).pA.sum_eq_one

theorem flag_entropy (P : SpinePremises) {T : Word P × ℝ → ℕ} (hm : Measurable T)
    (time : ∀ᵐ i ∂source P, Deadline i.2 (T i)) :
    P.flowChannels * Real.log 2 + Real.binEntropy (1/8) ≤ shannonEntropy (flagLaw P hm) := by
  let q : ProbDist (Word P) := (repack P).pA
  have Hq : shannonEntropy q = P.flowChannels * Real.log 2 := by
    change shannonEntropy (ProbDist.uniform : ProbDist (Fin (2 ^ P.flowChannels))) = _
    rw [shannonEntropy_uniform_fin, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  rw [← Hq, show Real.binEntropy (1/8) =
    ∑ w, q.prob w * Real.binEntropy (1/8) by rw [← Finset.sum_mul, q.sum_eq_one, one_mul],
    shannonEntropy, shannonEntropy, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [Fintype.sum_bool]
  have pos : 0 < q.prob w := inv_pos.mpr q.card_pos_real
  let p := flagMass P T w true / q.prob w
  obtain ⟨l,h⟩ := flag_bounds P time w
  have lo : 1/8 ≤ p := (le_div_iff₀ pos).mpr ((mul_comm _ _).le.trans l)
  have hi : p ≤ 1/2 := (div_le_iff₀ pos).mpr (h.trans (mul_comm _ _).le)
  have mono := Real.binEntropy_strictMonoOn.monotoneOn
    (show (1:ℝ)/8 ∈ Set.Icc 0 2⁻¹ by norm_num)
    (show p ∈ Set.Icc 0 2⁻¹ from ⟨by linarith, by simpa using hi⟩) lo
  have yes : (flagLaw P hm).prob (w,true) = q.prob w * p :=
    (mul_div_cancel₀ _ pos.ne').symm
  have no : (flagLaw P hm).prob (w,false) = q.prob w * (1-p) := by
    rw [mul_sub, mul_one, ← yes]
    exact eq_sub_of_add_eq' (flag_sum P hm w)
  refine (add_le_add_right (mul_le_mul_of_nonneg_left mono pos.le) _).trans ?_
  rw [yes, no, Real.negMulLog_mul, Real.negMulLog_mul,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  exact le_of_eq (by ring)

/-- If the record includes a first-pair flag, erasing both in isolation
requires a strictly positive increment over the compact run's heat.
The lower bound concerns this flag alone, without a full timing register. -/
theorem flag_reset (P : SpinePremises) {T : Word P × ℝ → ℕ} (hm : Measurable T)
    (time : ∀ᵐ i ∂source P, Deadline i.2 (T i))
    (stored : Word P × ℝ → Word P) (ok : ∀ᵐ i ∂source P, stored i = i.1) :
    let extra := P.horMeasurer.bath.kT * Real.binEntropy (1/8)
    0 < extra ∧
    ∀ (proc : ThermodynamicProcess (Ω := Word P × Bool) P.horMeasurer.bath)
      (blank : Word P × Bool),
      (∀ w d, proc.initial.prob (w,d) =
        (source P).real {i | stored i = w ∧ decide (T i = 0) = d}) →
      proc.final = ProbDist.pointMass blank →
      (repack P).stepRun.totalHeat + extra ≤ proc.heat := by
  refine ⟨mul_pos P.horMeasurer.bath.kT_pos (Real.binEntropy_pos (by norm_num) (by norm_num)), ?_⟩
  intro proc blank init final
  have eq : proc.initial = flagLaw P hm := by
    ext ⟨w,d⟩
    rw [init]
    unfold Measure.real
    refine congrArg ENNReal.toReal (measure_congr ?_)
    filter_upwards [ok] with i h
    simp [h]
  have low := erasure_to_pointMass_heat_ge proc blank final
  rw [eq] at low
  have heat : (repack P).stepRun.totalHeat = price P.horMeasurer * P.flowChannels :=
    cycle_price _ _
  rw [heat, price]
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left (flag_entropy P hm time)
    P.horMeasurer.bath.kT_pos.le).trans low)
  ring

/-- At the first certified pair the written register has precisely the
product of the registrar's input laws. Clearing this word in isolation
has the compact run's heat as its exact endpoint threshold. This excludes
access to the first register or stopping index and leaves the observation
and controller costs unspecified. -/
theorem adaptive_registrar (P : SpinePremises) :
    let R := (repack P).stepRun
    ∃ (a ε : ℝ) (b : Word P → ℝ) (v : ℝ × ℝ → resolvedVelocities (cutoff P))
      (readout : ℝ → Word P) (order : Fin P.flowChannels ≃ Fin (SteadyRegistrar.resets R.ops)),
      0 < ε ∧ Continuous v ∧
      ∀ y : Word P × ℝ → ℕ → resolvedVelocities (cutoff P),
        (∀ t, Measurable fun i => ‖y i t‖) →
        (∀ᵐ i ∂source P, ∀ t, dist (y i t) ((recorded P).1.eval
          (v (dilation^[t] (initialRay (P := P) b i)))) < ε) →
        ∃ T : Word P × ℝ → ℕ, Measurable T ∧
          (∀ᵐ i ∂source P, fires a ε (fun s => ‖y i s‖) (T i) ∧
            (∀ s < T i, ¬ fires a ε (fun j => ‖y i j‖) s) ∧
            Deadline i.2 (T i) ∧
            ((repack P).marginalStep (readout ‖y i (T i + 1)‖, (0 : Word P))).2 = i.1) ∧
          (∫⁻ i, ((T i + 2 : ℕ) : ℝ≥0∞) ∂source P) ∈
            Set.Icc (ENNReal.ofReal 3) (ENNReal.ofReal (15/4)) ∧
          ∀ bits : Word P ≃ (Fin P.flowChannels → Bool),
            let written := fun i => bits ((repack P).marginalStep
              (readout ‖y i (T i + 1)‖, (0 : Word P))).2
            (∀ x, (source P {i | written i = x}).toReal =
              (ProbDist.pi fun j => (R.resetProc (order j)).initial).prob x) ∧
            R.totalHeat = price P.horMeasurer * P.flowChannels ∧
            (∀ k : Fin P.horDim → ℝ, IsNull k →
              (R.totalHeat ≤ P.horMeasurer.deltaQ k ↔
                4 * Real.log 2 * measurerPlanckArea P.horMeasurer * P.flowChannels ≤
                  P.horMeasurer.deltaA k)) ∧
            ∀ (blank : Fin P.flowChannels → Bool) (Q : ℝ),
              (∃ proc : ThermodynamicProcess (Ω := Fin P.flowChannels → Bool) P.horMeasurer.bath,
                (∀ x, proc.initial.prob x = (source P {i | written i = x}).toReal) ∧
                proc.final = ProbDist.pointMass blank ∧ proc.heat ≤ Q) ↔ R.totalHeat ≤ Q := by
  intro R
  obtain ⟨a,ε,b,v,readout,he,cv,works⟩ := adaptive_mean P
  let order : Fin P.flowChannels ≃ Fin (SteadyRegistrar.resets R.ops) :=
    finCongr (SteadyRegistrar.resets_cycle () P.flowChannels).symm
  refine ⟨a,ε,b,v,readout,order,he,cv,?_⟩
  intro y hm noise
  obtain ⟨T,mt,ok,mean⟩ := works y hm noise
  refine ⟨T,mt,ok.mono (fun _ h => ⟨h.1,h.2.1,h.2.2.1,congrArg Prod.snd h.2.2.2⟩),mean,?_⟩
  intro bits written
  let out (i : Word P × ℝ) : Word P × Word P :=
    (repack P).marginalStep (readout ‖y i (T i + 1)‖, (0 : Word P))
  have law := written_law P out (ok.mono fun _ h => h.2.2.2) bits
  have heat : R.totalHeat = price P.horMeasurer * P.flowChannels := cycle_price _ _
  refine ⟨law,heat,?_,?_⟩
  · intro k hk
    rw [heat, ← fixed, area_iff _ P.horBalanced hk]
  intro blank Q
  constructor
  · rintro ⟨proc,init,final,paid⟩
    have uniform : proc.initial = ProbDist.uniformBits P.flowChannels := by
      ext x
      exact (init x).trans (law x)
    rw [heat, price, mul_comm]
    exact (landauer_m_bit_erasure _ blank proc uniform final).trans paid
  · intro paid
    refine ⟨⟨ProbDist.uniformBits P.flowChannels, ProbDist.pointMass blank, R.totalHeat,
      second_law_of_heat_ge_entropy_drop _ _ ?_⟩, fun x => (law x).symm, rfl, paid⟩
    rw [shannonEntropy_uniformBits, shannonEntropy_pointMass, heat, price]
    exact le_of_eq (by ring)

#print axioms flagMass
#print axioms flag_sum
#print axioms flag_bounds
#print axioms flagLaw
#print axioms flag_entropy
#print axioms flag_reset
#print axioms written_law
#print axioms adaptive_registrar

end Adaptive

section TwoBits

open Landauer FeedbackBound RegistrationCore

private abbrev Pair := Bool × Bool
private def twoBits : ProbDist (Pair × Pair) :=
  codeReadoutJoint ProbDist.uniform (Equiv.refl Pair)

private theorem pair_reading : retained twoBits Prod.fst = ProbDist.uniformBit := by
  ext x
  rw [retained, pushDist_prob, Finset.sum_filter, Fintype.sum_prod_type]
  cases x <;> norm_num [twoBits, codeReadoutJoint, channelJoint, ProbDist.pointMass,
    ProbDist.uniformBit, ProbDist.uniform, Pair, Fintype.sum_prod_type, Fintype.sum_bool]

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
  have pay : ∀ q, LocalReset oneBit twoBits Prod.fst (false, false) q ↔ price oneBit ≤ q := by
    intro q
    rw [access_cost _ _ _ card card full, (max_info _ card card full).2.2, pair_reading,
      shannonEntropy_uniformBit, price]
    norm_num
    ring_nf
  exact ⟨fun h => one_vs_four.2.1 ((record_alone oneBit twoBits card card full _).mp h),
    pay, (pay _).mpr oneBit_heat.ge, (zero_iff _ _ _ card card full _).mpr Function.injective_id⟩

end TwoBits

/-!
## A finite environment that exchanges energy with the record

A reading c selects a permutation of the record and environment. The
reading itself stays fixed on every sample. For a copy with dictionary e,
a set S of possible initial environment states and a given c, exact clearing
needs one environment output for each pair of a compatible source value
and a member of S. This many slots also suffice. A finite Gibbs state with
finite energies has full support, so exact clearing then requires the
reading to determine the source. This test assumes an independent
environment and excludes any other writable memory.

For an initially independent Gibbs environment, define heat as its change
in mean energy with its spectrum held fixed. The permutation gives an
identity for heat divided by kT. It equals the local entropy drop plus
the final mutual information with the environment and the relative entropy
of the final environment law to the initial Gibbs law. A positive entropy
drop gives strict excess over the endpoint price in this finite model.

Let D be the entropy of the record conditional on the reading, in nats.
A uniform environment cannot decrease D. With energy range at most W,
each Gibbs probability dominates exp(−W/kT) times its uniform value.
After the same permutation and projection this comparison still holds.
Conditional cross entropy then bounds the final D below by exp(−W/kT)
times the initial D, uniformly in the number of bath states. The bound
uses the range of the entire bath. It need not stay fixed when cells are added.

`physical_bounds` applies both tests to the actual minimum-size spine
output. Comparing heat with a horizon still requires a calibrated
receiver and an export inequality. The permutation may require external
work. No autonomous energy-conserving generator is asserted here.

In the two-bit test the receiver retains the first bit and one independent
bath bit is excited with probability 1 / 4. Success means a blank record.
Two controls attain the maximum success rate of 3 / 4. On failure the
cheaper one keeps the second source bit in the record. Its bath energy
gain is minimal among all controls attaining that success rate.
-/

section Transport

open Landauer FeedbackBound WriteFluctuation

variable {A B C E : Type} (e : A ≃ B) (f : A → C) (blank : B)

-- The reading c selects a permutation of the record and environment.
-- It remains unchanged on every input, including those outside the support.
private def joint (U : C → Equiv.Perm (B × E)) : Equiv.Perm ((C × B) × E) where
  toFun x := ((x.1.1, (U x.1.1 (x.1.2, x.2)).1), (U x.1.1 (x.1.2, x.2)).2)
  invFun x := ((x.1.1, ((U x.1.1).symm (x.1.2, x.2)).1), ((U x.1.1).symm (x.1.2, x.2)).2)
  left_inv x := by simp
  right_inv x := by simp

private def Clears (S : Finset E) (U : C → Equiv.Perm (B × E)) : Prop :=
  ∀ a z, z ∈ S → (U (f a) (e a, z)).1 = blank

variable [Fintype A] [DecidableEq C] [Fintype E]

private theorem room (S : Finset E) :
    (∃ U, Clears e f blank S U) ↔
      ∀ c, Fintype.card {a // f a = c} * S.card ≤ Fintype.card E := by
  constructor
  · rintro ⟨U, ok⟩ c
    let out (x : {a // f a = c} × ↥S) := U c (e x.1, x.2)
    have cleared (x) : (out x).1 = blank := by
      have h := ok x.1 x.2 x.2.property
      rw [x.1.property] at h
      exact h
    have inj : Function.Injective (fun x => (out x).2) := by
      intro x y heq
      have same := (U c).injective (Prod.ext ((cleared x).trans (cleared y).symm) heq)
      exact Prod.ext (Subtype.ext (e.injective (congrArg Prod.fst same)))
        (Subtype.ext (congrArg Prod.snd same))
    simpa only [Fintype.card_prod, Fintype.card_coe] using Fintype.card_le_of_injective _ inj
  · intro fit
    have build (c : C) : ∃ U : Equiv.Perm (B × E),
        ∀ a, f a = c → ∀ z ∈ S, (U (e a, z)).1 = blank := by
      obtain ⟨slot⟩ : Nonempty (({a // f a = c} × ↥S) ↪ E) :=
        Function.Embedding.nonempty_of_card_le (by simpa using fit c)
      let src (x : {a // f a = c} × ↥S) := (e x.1, x.2.val)
      let dst (x : {a // f a = c} × ↥S) := (blank, slot x)
      have hs : Function.Injective src := fun _ _ h =>
        Prod.ext (Subtype.ext (e.injective (congrArg Prod.fst h)))
          (Subtype.ext (congrArg Prod.snd h))
      have hd : Function.Injective dst := fun _ _ h => slot.injective (congrArg Prod.snd h)
      obtain ⟨U, hu⟩ := Equiv.Perm.exists_extending_pair src dst hs hd
      exact ⟨U, fun a ha z hz => congrArg Prod.fst (hu (⟨a, ha⟩, ⟨z, hz⟩))⟩
    choose U hU using build
    exact ⟨U, fun a z hz => hU _ a rfl z hz⟩

variable [Nonempty E]

private theorem full_bath (energy : E → ℝ) :
    (∃ U, Clears e f blank
      (Finset.univ.filter fun z => 0 < (gibbs H.bath energy).prob z) U) ↔
      Function.Injective f := by
  have every : (Finset.univ.filter fun z => 0 < (gibbs H.bath energy).prob z) =
      Finset.univ := Finset.filter_true_of_mem fun z _ => gibbs_prob_pos _ _ _
  rw [every, room, Finset.card_univ]
  constructor
  · intro fit a b h
    have le : Fintype.card {x // f x = f b} ≤ 1 :=
      Nat.le_of_mul_le_mul_right (by rw [one_mul]; exact fit (f b)) Fintype.card_pos
    exact congrArg Subtype.val (Fintype.card_le_one_iff.mp le ⟨a, h⟩ ⟨b, rfl⟩)
  · intro inj c
    have le : Fintype.card {x // f x = c} ≤ 1 :=
      Fintype.card_le_one_iff.mpr fun x y => Subtype.ext (inj (x.property.trans y.property.symm))
    simpa using Nat.mul_le_mul_right (Fintype.card E) le

end Transport

section Energy

open Landauer FeedbackBound WriteFluctuation GibbsClausius

variable {X E : Type} [Fintype X] [Fintype E] [Nonempty E]
  (p : ProbDist X) (energy : E → ℝ) (U : Equiv.Perm (X × E))

private def after := (p.prod (gibbs H.bath energy)).mapEquiv U

private def transferred :=
  stateEnergy (sndMarginal (after H p energy U)) energy -
    stateEnergy (gibbs H.bath energy) energy

-- The heat here is computed from the actual bath marginals.
private theorem balance :
    let q := after H p energy U
    transferred H p energy U = H.bath.kT *
      (shannonEntropy p - shannonEntropy (fstMarginal q) + mutualInfo q +
        FeedbackBound.klDiv (sndMarginal q) (gibbs H.bath energy)) := by
  let q := after H p energy U
  have keep : shannonEntropy q =
      shannonEntropy p + shannonEntropy (gibbs H.bath energy) := by
    unfold q after
    rw [shannonEntropy_mapEquiv, shannonEntropy_prod]
  have div : FeedbackBound.klDiv (sndMarginal q) (gibbs H.bath energy) =
      -shannonEntropy (sndMarginal q) + stateEnergy (sndMarginal q) energy / H.bath.kT +
        Real.log (partition H.bath energy) :=
    klDiv_gibbs _ _
  rw [shannonEntropy_gibbs] at keep
  dsimp only
  rw [transferred, mutualInfo, div, keep]
  field_simp [H.bath.kT_pos.ne']
  ring

private theorem strict (drop : shannonEntropy (fstMarginal (after H p energy U)) <
    shannonEntropy p) :
    H.bath.kT * (shannonEntropy p - shannonEntropy (fstMarginal (after H p energy U))) <
      transferred H p energy U := by
  let q := after H p energy U
  have pos : ∀ z, (gibbs H.bath energy).prob z = 0 → (sndMarginal q).prob z = 0 :=
    fun z h => ((gibbs_prob_pos _ _ z).ne' h).elim
  have excess : 0 < mutualInfo q +
      FeedbackBound.klDiv (sndMarginal q) (gibbs H.bath energy) := by
    have mi := mutualInfo_nonneg q
    have kl := FeedbackBound.klDiv_nonneg pos
    by_contra! h
    have eq := (FeedbackBound.klDiv_eq_zero_iff pos).mp (by linarith)
    have ind := (mutualInfo_eq_zero_iff q).mp (by linarith)
    have keep : shannonEntropy q =
        shannonEntropy p + shannonEntropy (gibbs H.bath energy) := by
      unfold q after
      rw [shannonEntropy_mapEquiv, shannonEntropy_prod]
    have close := congrArg shannonEntropy ind
    rw [shannonEntropy_prod, keep, eq] at close
    exact drop.ne (add_right_cancel close.symm)
  rw [balance, add_assoc]
  exact mul_lt_mul_of_pos_left (lt_add_of_pos_right _ excess) H.bath.kT_pos

end Energy

section Residual

open Landauer FeedbackBound WriteFluctuation

variable {B C E : Type} [Fintype B] [Fintype C] [Fintype E]

private def residual (p : ProbDist (C × B)) :=
  shannonEntropy p - shannonEntropy (fstMarginal p)

-- Expected conditional surprise evaluated with q, under samples from r.
private theorem cross (r q : ProbDist (C × B))
    (same : fstMarginal r = fstMarginal q)
    (ac : ∀ x, q.prob x = 0 → r.prob x = 0) :
    (∑ x, r.prob x * (Real.log ((fstMarginal q).prob x.1) - Real.log (q.prob x))) =
      residual r + klDiv r q := by
  have marg : (∑ x : C × B, r.prob x * Real.log ((fstMarginal q).prob x.1)) =
      -shannonEntropy (fstMarginal r) := by
    rw [← same, shannonEntropy_eq_neg_sum, neg_neg, Fintype.sum_prod_type]
    simp_rw [← Finset.sum_mul]
    rfl
  have term (x) : r.prob x * Real.log (r.prob x / q.prob x) =
      r.prob x * Real.log (r.prob x) - r.prob x * Real.log (q.prob x) := by
    by_cases h : r.prob x = 0
    · simp [h]
    rw [Real.log_div h (fun hz => h (ac x hz)), mul_sub]
  unfold residual klDiv
  simp_rw [term, mul_sub, Finset.sum_sub_distrib]
  rw [marg, shannonEntropy_eq_neg_sum r]
  ring

private theorem residual_lower (r q : ProbDist (C × B)) (same : fstMarginal r = fstMarginal q)
    {w : ℝ} (hw : 0 < w) (dom : ∀ x, w * r.prob x ≤ q.prob x) :
    w * residual r ≤ residual q := by
  have ac : ∀ x, q.prob x = 0 → r.prob x = 0 := by
    intro x h
    exact le_antisymm (le_of_mul_le_mul_left (by rw [mul_zero]; exact (dom x).trans h.le) hw)
      (r.nonneg x)
  have self := cross q q rfl (fun _ h => h)
  rw [(klDiv_eq_zero_iff (p := q) (q := q) (fun _ h => h)).mpr rfl, add_zero] at self
  refine le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
    (klDiv_nonneg ac)) hw.le) ?_
  rw [← cross r q same ac, ← self, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← mul_assoc]
  rcases (q.nonneg x).eq_or_lt with hz | pos
  · rw [ac x hz.symm, ← hz, mul_zero, zero_mul]
  · exact mul_le_mul_of_nonneg_right (dom x)
      (sub_nonneg.mpr (Real.log_le_log pos (prob_le_fstMarginal q x.1 x.2)))

variable [Nonempty E] (p : ProbDist (C × B)) (U : C → Equiv.Perm (B × E))

private def localOut (s : ProbDist E) :=
  fstMarginal ((p.prod s).mapEquiv (joint U))

omit [Nonempty E] in
private theorem unchanged (s : ProbDist E) :
    fstMarginal (localOut p U s) = fstMarginal p := by
  ext c
  let g (x : B × E) := p.prob (c, x.1) * s.prob x.2
  change (∑ b, ∑ z, g ((U c).symm (b, z))) = ∑ b, p.prob (c,b)
  have h := Equiv.sum_comp (U c).symm g
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  rw [h]
  simp [g, ← Finset.mul_sum, s.sum_eq_one]

private theorem uniform_env :
    residual p ≤ residual (localOut p U ProbDist.uniform) := by
  let r := (p.prod (ProbDist.uniform : ProbDist E)).mapEquiv (joint U)
  have sub := mutualInfo_nonneg r
  have upper := shannonEntropy_le_log_card (sndMarginal r)
  have keep : shannonEntropy r = shannonEntropy p + Real.log (Fintype.card E) := by
    unfold r
    rw [shannonEntropy_mapEquiv, shannonEntropy_prod, shannonEntropy_uniform]
  unfold mutualInfo at sub
  rw [residual, residual, unchanged, sub_le_sub_iff_right]
  change shannonEntropy p ≤ shannonEntropy (fstMarginal r)
  linarith

private theorem gibbs_floor (energy : E → ℝ) {width : ℝ}
    (span : ∀ i j, energy i - energy j ≤ width) (z : E) :
    Real.exp (-width / H.bath.kT) * (ProbDist.uniform : ProbDist E).prob z ≤
      (gibbs H.bath energy).prob z := by
  let w := Real.exp (-width / H.bath.kT)
  have lower : w * partition H.bath energy ≤ Fintype.card E * boltzmann H.bath energy z := by
    rw [partition, Finset.mul_sum]
    calc
      _ ≤ ∑ _ : E, boltzmann H.bath energy z := by
        apply Finset.sum_le_sum
        intro j _
        unfold w boltzmann
        rw [← Real.exp_add, Real.exp_le_exp, ← add_div, div_le_div_iff_of_pos_right H.bath.kT_pos]
        linarith [span z j]
      _ = _ := by simp
  change w * (Fintype.card E : ℝ)⁻¹ ≤ boltzmann H.bath energy z / partition H.bath energy
  rw [← div_eq_mul_inv, div_le_div_iff₀ (ProbDist.uniform (Ω := E)).card_pos_real
    (partition_pos _ _), mul_comm (boltzmann _ _ _)]
  exact lower

private theorem residual_bound (energy : E → ℝ) {width : ℝ}
    (span : ∀ i j, energy i - energy j ≤ width) :
    Real.exp (-width / H.bath.kT) * residual p ≤
      residual (localOut p U (gibbs H.bath energy)) := by
  refine (mul_le_mul_of_nonneg_left (uniform_env p U) (Real.exp_pos _).le).trans ?_
  apply residual_lower _ _ ((unchanged p U _).trans (unchanged p U _).symm) (Real.exp_pos _)
  intro x
  unfold localOut fstMarginal
  dsimp only
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  let y := (joint U).symm (x, z)
  change _ * (p.prob y.1 * (ProbDist.uniform : ProbDist E).prob y.2) ≤
    p.prob y.1 * (gibbs H.bath energy).prob y.2
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (gibbs_floor H energy span _) (p.nonneg _)

end Residual

section Measured

open Landauer FeedbackBound RegistrationCore WriteFluctuation

variable {A B C E : Type} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq B] [DecidableEq C] (J : ProbDist (A × B)) (f : A → C)

private theorem before (ha : Fintype.card A = 2 ^ n) (hb : Fintype.card B = 2 ^ n)
    (full : (n : ℝ) ≤ mutualInfoBits J) :
    residual (exposed J f) = n * Real.log 2 - shannonEntropy (retained J f) := by
  rw [residual, exposed_entropy J f ha hb full, (max_info J ha hb full).2.2, ← first,
    exposed, pushDist_pushDist]
  rfl

variable [Fintype E] [Nonempty E] (energy : E → ℝ)

omit [DecidableEq B] [DecidableEq C] in
private theorem heat_residual (p : ProbDist (C × B)) (U : C → Equiv.Perm (B × E))
    {budget : ℝ} (pos : 0 < budget)
    (paid : transferred H p energy (joint U) ≤ budget) :
    residual p - budget / H.bath.kT < residual (localOut p U (gibbs H.bath energy)) := by
  rw [residual, residual, unchanged]
  unfold localOut
  by_cases drop : shannonEntropy (fstMarginal (after H p energy (joint U))) < shannonEntropy p
  · have h := (strict H p energy (joint U) drop).trans_le paid
    have le := (lt_div_iff₀' H.bath.kT_pos).mpr h
    unfold after at le
    linarith
  · unfold after at drop
    linarith [div_pos pos H.bath.kT_pos]

private theorem physical_bounds (P : SpinePremises)
    (ha : Fintype.card P.MargA = 2 ^ P.flowChannels)
    (hb : Fintype.card P.MargB = 2 ^ P.flowChannels)
    [DecidableEq P.MargB] (read : P.MargA → C) (U : C → Equiv.Perm (P.MargB × E))
    {width : ℝ} (span : ∀ i j, energy i - energy j ≤ width)
    (u : (Fin P.horDim → ℝ) →ₗ[ℝ] ℝ) (hu : 0 < u P.horNull) :
    let M := P.horMeasurer
    let x := exposed (output P) read
    let D := P.flowChannels * Real.log 2 - shannonEntropy (retained (output P) read)
    let remaining := residual (localOut x U (gibbs M.bath energy))
    let budget := M.deltaQ (calibrated u P.horNull)
    Real.exp (-width / M.bath.kT) * D ≤ remaining ∧
      (transferred M x energy (joint U) ≤ budget → D - budget / M.bath.kT < remaining) := by
  dsimp only
  rw [← before _ _ ha hb (full_output P)]
  refine ⟨residual_bound _ _ U energy span, heat_residual _ energy _ U ?_⟩
  rw [calibrated, (scale _ P.horBalanced P.hHorNull (inv_pos.mpr hu)).2.1]
  exact mul_pos (pow_pos (inv_pos.mpr hu) _) (heat_pos P)

-- The earlier one-bit endpoint budget suffices, but every finite
-- Gibbs implementation of this form retains positive uncertainty.
private theorem two_bit_residual (U : Bool → Equiv.Perm (Pair × E))
    {width : ℝ} (span : ∀ i j, energy i - energy j ≤ width) :
    let p := exposed twoBits Prod.fst
    let r := residual (localOut p U (gibbs oneBit.bath energy))
    LocalReset oneBit twoBits Prod.fst (false, false) (oneBit.deltaQ nullVec4) ∧
      0 < r ∧ Real.exp (-width / oneBit.bath.kT) * Real.log 2 ≤ r := by
  have card : Fintype.card Pair = 2 ^ 2 := by decide
  have full : ((2 : ℕ) : ℝ) ≤ mutualInfoBits twoBits :=
    (full_iff _ card card).mpr ⟨Equiv.refl _, rfl⟩
  have bit : residual (exposed twoBits Prod.fst) = Real.log 2 := by
    rw [before _ _ card card full, pair_reading, shannonEntropy_uniformBit]
    norm_num
    ring
  have lower := residual_bound oneBit (exposed twoBits Prod.fst) U energy span
  rw [bit] at lower
  exact ⟨partial_access.2.2.1,
    (mul_pos (Real.exp_pos _) (Real.log_pos one_lt_two)).trans_le lower, lower⟩

end Measured

section Exchange

open Landauer FeedbackBound WriteFluctuation GibbsClausius

-- A two-level bath with excited population 1 / 4 at the given temperature.
private def level (z : Bool) := if z then oneBit.bath.kT * Real.log 3 else 0
private def cell := gibbs oneBit.bath level
private def incoming := exposed twoBits Prod.fst

private theorem populations : cell.prob false = 3 / 4 ∧ cell.prob true = 1 / 4 := by
  have high : boltzmann oneBit.bath level true = (3 : ℝ)⁻¹ := by
    unfold boltzmann
    simp only [level, ↓reduceIte]
    rw [neg_div, mul_div_cancel_left₀ _ oneBit.bath.kT_pos.ne', Real.exp_neg,
      Real.exp_log (by norm_num : (0 : ℝ) < 3)]
  have low : boltzmann oneBit.bath level false = 1 := by simp [boltzmann, level]
  norm_num [cell, gibbs, partition, Fintype.sum_bool, high, low]

private theorem masses (c x y : Bool) :
    incoming.prob (c, x, y) = if c = x then 1 / 4 else 0 := by
  unfold incoming exposed
  rw [RegistrationCore.pushDist_prob, Finset.sum_filter, Fintype.sum_prod_type]
  cases c <;> cases x <;> cases y <;>
    norm_num [twoBits, codeReadoutJoint, channelJoint, ProbDist.pointMass, ProbDist.uniform,
      Pair, Fintype.sum_prod_type, Fintype.sum_bool]

-- Undo the bit available from the reading and exchange the other bit
-- with the bath cell. Each controlled permutation is an involution.
private def exchange (c : Bool) : Equiv.Perm (Pair × Bool) where
  toFun x := ((xor c x.1.1, x.2), x.1.2)
  invFun x := ((xor c x.1.1, x.2), x.1.2)
  left_inv x := by simp
  right_inv x := by simp

private def success (U : Bool → Equiv.Perm (Pair × Bool)) :=
  (sndMarginal (localOut incoming U cell)).prob (false, false)

private theorem cap (U : Bool → Equiv.Perm (Pair × Bool)) (x : (Bool × Pair) × Bool) :
    ((incoming.prod cell).mapEquiv (joint U)).prob x ≤ 3 / 16 := by
  change (incoming.prod cell).prob ((joint U).symm x) ≤ 3 / 16
  generalize (joint U).symm x = y
  obtain ⟨⟨c, a, b⟩, z⟩ := y
  cases z <;> simp only [ProbDist.prod, masses, populations.1, populations.2] <;>
    split <;> norm_num

private theorem best : (∀ U, success U ≤ 3 / 4) ∧ success exchange = 3 / 4 := by
  constructor
  · intro U
    change (∑ c : Bool, ∑ z : Bool, ((incoming.prod cell).mapEquiv (joint U)).prob
      ((c, false, false), z)) ≤ 3 / 4
    refine le_trans (Finset.sum_le_sum (fun c _ => Finset.sum_le_sum
      (fun z _ => cap U ((c, false, false), z)))) ?_
    norm_num
  · norm_num [success, sndMarginal, localOut, fstMarginal, ProbDist.mapEquiv, joint,
      exchange, ProbDist.prod, masses, populations.1, populations.2, Fintype.sum_bool]

private def finalLaw (U : Bool → Equiv.Perm (Pair × Bool)) :=
  (incoming.prod cell).mapEquiv (joint U)

private theorem charge (U : Bool → Equiv.Perm (Pair × Bool)) :
    transferred oneBit incoming level (joint U) =
      ((sndMarginal (finalLaw U)).prob true - 1 / 4) * level true := by
  have low : (gibbs oneBit.bath level).prob true = 1 / 4 := populations.2
  change stateEnergy (sndMarginal (finalLaw U)) level -
    stateEnergy (gibbs oneBit.bath level) level = _
  simp [stateEnergy, low, level]
  ring

private theorem exchange_energy :
    let Q := transferred oneBit incoming level (joint exchange)
    Q = oneBit.bath.kT * Real.log 3 / 4 ∧ 0 < Q ∧ Q < oneBit.deltaQ nullVec4 := by
  have high : (sndMarginal (finalLaw exchange)).prob true =
      1 / 2 := by
    change (sndMarginal ((incoming.prod cell).mapEquiv (joint exchange))).prob true = 1 / 2
    norm_num [sndMarginal, ProbDist.mapEquiv, joint, exchange, ProbDist.prod, masses,
      populations.1, populations.2, Pair, Fintype.sum_prod_type, Fintype.sum_bool]
  have cost : transferred oneBit incoming level (joint exchange) =
      oneBit.bath.kT * Real.log 3 / 4 := by
    rw [charge, high]
    simp [level]
    ring
  have h : Real.log 3 < 4 * Real.log 2 := by
    have a := Real.log_lt_log (by norm_num : (0 : ℝ) < 3)
      (by norm_num : (3 : ℝ) < 2 ^ 4)
    rw [Real.log_pow] at a
    norm_num at a
    exact a
  dsimp only
  rw [cost, oneBit_heat, price]
  exact ⟨rfl, div_pos (mul_pos oneBit.bath.kT_pos (Real.log_pos (by norm_num))) (by norm_num),
    by linarith [mul_lt_mul_of_pos_left h oneBit.bath.kT_pos]⟩

-- On a failed exchange move the remaining source bit into the first
-- record position. The failure flag stays in the second position.
private def salvage : Equiv.Perm (Pair × Bool) where
  toFun x := if x.1.2 then ((x.2, true), x.1.1) else x
  invFun x := if x.1.2 then ((x.2, true), x.1.1) else x
  left_inv := by rintro ⟨⟨a, b⟩, z⟩; cases b <;> rfl
  right_inv := by rintro ⟨⟨a, b⟩, z⟩; cases b <;> rfl

private def efficient (c : Bool) := (exchange c).trans salvage

private theorem same_success (c b z : Bool) :
    (exchange c ((c, b), z)).1 = (false, z) ∧
    (efficient c ((c, b), z)).1 = (if z then b else false, z) := by
  cases c <;> cases z <;> exact ⟨rfl, rfl⟩

-- At most 3 / 8 of the total mass can be blank with the bath unexcited.
private theorem tradeoff (U : Bool → Equiv.Perm (Pair × Bool)) :
    (success U - 5 / 8) * level true ≤ transferred oneBit incoming level (joint U) := by
  have hot (c : Bool) :
      (finalLaw U).prob ((c, false, false), true) ≤
        ∑ b : Pair, (finalLaw U).prob ((c, b), true) :=
    Finset.single_le_sum (f := fun b : Pair => (finalLaw U).prob ((c, b), true))
      (fun _ _ => (finalLaw U).nonneg _) (Finset.mem_univ _)
  have mixture : success U ≤ 3 / 8 + (sndMarginal (finalLaw U)).prob true := by
    change (∑ c : Bool, ∑ z : Bool, (finalLaw U).prob ((c, false, false), z)) ≤
      3 / 8 + ∑ p : Bool × Pair, (finalLaw U).prob (p, true)
    rw [Fintype.sum_prod_type (f := fun p : Bool × Pair => (finalLaw U).prob (p, true))]
    simp only [Fintype.sum_bool]
    have cold (c : Bool) : (finalLaw U).prob ((c, false, false), false) ≤ 3 / 16 := cap U _
    linarith [hot true, hot false, cold true, cold false]
  have pos : 0 < level true :=
    mul_pos oneBit.bath.kT_pos (Real.log_pos (by norm_num : (1 : ℝ) < 3))
  rw [charge]
  exact mul_le_mul_of_nonneg_right (by linarith) pos.le

private theorem least_heat :
    success efficient = 3 / 4 ∧
    transferred oneBit incoming level (joint efficient) = oneBit.bath.kT * Real.log 3 / 8 ∧
    ∀ U, 3 / 4 ≤ success U →
      transferred oneBit incoming level (joint efficient) ≤
        transferred oneBit incoming level (joint U) := by
  have excited : (sndMarginal (finalLaw efficient)).prob true = 3 / 8 := by
    norm_num [finalLaw, sndMarginal, ProbDist.mapEquiv, joint, efficient, salvage, exchange,
      ProbDist.prod, masses, populations.1, populations.2, Pair, Fintype.sum_prod_type,
      Fintype.sum_bool]
  rw [charge, excited]
  refine ⟨?_, ?_, ?_⟩
  · norm_num [success, sndMarginal, localOut, fstMarginal, ProbDist.mapEquiv, joint,
      efficient, salvage, exchange, ProbDist.prod, masses, populations.1, populations.2,
      Fintype.sum_bool]
  · simp [level]
    ring
  · intro U h
    refine le_trans ?_ (tradeoff U)
    apply mul_le_mul_of_nonneg_right (by linarith)
    exact (mul_pos oneBit.bath.kT_pos (Real.log_pos (by norm_num : (1 : ℝ) < 3))).le

/-!
## What changes when the work store is included?

Hold both the retained bit and the incoming bath bit fixed. If the
output record is independent of the unknown input bit for each such
pair, reversibility forces the bath to distinguish both inputs. Its
energy gain is then fixed, including for the simple exchange. The cheaper
interaction fails this stronger test on unsuccessful attempts.

Assume the record states are energetically degenerate. A three-level
work store starts in its middle state. Every control lifts to a permutation
of record, bath and store conserving energy on every state. Starting at
the middle reproduces the given control, with each increase in bath
energy matched by a decrease in stored energy. The store can end up
correlated with the other systems. Preparing it again is a separate task.

For these controls, requiring the store to return to the middle on every
supported input reduces the best blank probability to 1/2. This condition
is stronger than zero average work. The construction gives a discrete
reversible step, without specifying a continuous Hamiltonian.
-/

-- If the record carries no dependence on the unknown bit at each
-- fixed bath input, reversibility places that entire bit in the bath.
private def Hides (U : Bool → Equiv.Perm (Pair × Bool)) :=
  ∀ c z, (U c ((c, false), z)).1 = (U c ((c, true), z)).1

private def hit (x : Bool) : ℝ := if x then 1 else 0

private theorem excited_mass (U : Bool → Equiv.Perm (Pair × Bool)) :
    (sndMarginal (finalLaw U)).prob true =
      ∑ x, (incoming.prod cell).prob x * hit ((joint U x).2) := by
  let F (x : (Bool × Pair) × Bool) := (finalLaw U).prob x * hit x.2
  calc
    _ = ∑ x, F x := by simp [F, hit, Fintype.sum_prod_type, sndMarginal]
    _ = ∑ x, F (joint U x) := (Equiv.sum_comp (joint U) F).symm
    _ = _ := by simp [F, finalLaw, ProbDist.mapEquiv]

private theorem hidden_bit_heat (U : Bool → Equiv.Perm (Pair × Bool)) (h : Hides U) :
    transferred oneBit incoming level (joint U) = oneBit.bath.kT * Real.log 3 / 4 := by
  have split (c z : Bool) :
      hit (U c ((c, false), z)).2 + hit (U c ((c, true), z)).2 = 1 := by
    have ne : (U c ((c, false), z)).2 ≠ (U c ((c, true), z)).2 := by
      intro eq
      have := (U c).injective (Prod.ext (h c z) eq)
      simp at this
    generalize (U c ((c, false), z)).2 = a at *
    generalize (U c ((c, true), z)).2 = b at *
    cases a <;> cases b <;> simp [hit] at ne ⊢
  have high : (sndMarginal (finalLaw U)).prob true = 1 / 2 := by
    rw [excited_mass]
    norm_num [Fintype.sum_prod_type, Fintype.sum_bool, Pair, ProbDist.prod, joint,
      masses, populations.1, populations.2]
    linarith [split false false, split false true, split true false, split true true]
  rw [charge, high]
  simp [level]
  ring

private theorem comparison : Hides exchange ∧ ¬ Hides efficient := by
  constructor
  · intro c z
    rw [(same_success c false z).1, (same_success c true z).1]
  · intro h
    have := h false true
    rw [(same_success false false true).2, (same_success false true true).2] at this
    contradiction

-- A finite work store with three equally spaced energy levels.
-- none is the middle level, some false the bottom and some true the top.
private abbrev State := Pair × Bool
private abbrev Store := Option Bool

private def stored : Store → ℝ
  | none => level true
  | some z => 2 * level z

-- Each of the two intermediate total energies has room for a copy
-- of the whole record and bath. The two extremes remain fixed.
private def place (shell : Bool) (x : State) : State × Store :=
  (x, if shell = x.2 then none else some shell)

private def step (V : Equiv.Perm State) (s : State × Store) : State × Store :=
  match s.2 with
  | none => place s.1.2 (V s.1)
  | some z => if z = s.1.2 then s else place z (V s.1)

private theorem on_shell (V : Equiv.Perm State) (z : Bool) (x : State) :
    step V (place z x) = place z (V x) := by
  by_cases h : z = x.2
  · simp [place, step, h]
  · simp [place, step, h]

private theorem undo (V : Equiv.Perm State) (s : State × Store) :
    step V.symm (step V s) = s := by
  rcases s with ⟨x, _ | z⟩
  · change step V.symm (place x.2 (V x)) = _
    rw [on_shell, V.symm_apply_apply]
    simp [place]
  · by_cases h : z = x.2
    · simp [step, h]
    · rw [show step V (x, some z) = place z (V x) by simp [step, h],
        on_shell, V.symm_apply_apply]
      simp [place, h]

private def powered (V : Equiv.Perm State) : Equiv.Perm (State × Store) :=
  ⟨step V, step V.symm, undo V, undo V.symm⟩

private def total (s : State × Store) := level s.1.2 + stored s.2

private theorem conservative (V : Equiv.Perm State) :
    (∀ s, total (powered V s) = total s) ∧
    ∀ x, (powered V (x, none)).1 = V x ∧
      stored none - stored (powered V (x, none)).2 = level (V x).2 - level x.2 := by
  have law (z : Bool) (x : State) : total (place z x) = level z + level true := by
    rcases x with ⟨b, w⟩
    cases z <;> cases w <;> simp [place, total, stored, level]
    ring
  have all (s) : total (powered V s) = total s := by
    change total (step V s) = _
    rcases s with ⟨x, _ | z⟩
    · exact law x.2 (V x)
    · by_cases h : z = x.2
      · simp [step, h]
      · rw [show step V (x, some z) = place z (V x) by simp [step, h], law]
        simpa [place, h] using (law z x).symm
  refine ⟨all, fun x => ⟨rfl, ?_⟩⟩
  have h := all (x, none)
  change level (V x).2 + stored (powered V (x, none)).2 = level x.2 + stored none at h
  linarith

-- If every supported input must return the store to its initial
-- charge, both unknown inputs compete for a single blank at each z.
private def Returns (U : Bool → Equiv.Perm State) :=
  ∀ c b z, (powered (U c) (((c, b), z), none)).2 = none

private theorem cyclic_bound (U : Bool → Equiv.Perm State) (h : Returns U) :
    success U ≤ 1 / 2 := by
  have preserve (c b z : Bool) : (U c ((c, b), z)).2 = z := by
    have eq := ((conservative (U c)).2 ((c, b), z)).2
    rw [h] at eq
    change _ = _ - level z at eq
    have pos : 0 < level true :=
      mul_pos oneBit.bath.kT_pos (Real.log_pos (by norm_num : (1 : ℝ) < 3))
    have low : level false = 0 := by simp [level]
    generalize (U c ((c, b), z)).2 = w at eq ⊢
    cases z <;> cases w <;> first | rfl | linarith
  have bound (c z : Bool) :
      (finalLaw U).prob ((c, false, false), z) ≤ 1 / 4 * cell.prob z := by
    let x := (U c).symm ((false, false), z)
    change incoming.prob (c, x.1) * cell.prob x.2 ≤ _
    rw [show incoming.prob (c, x.1) = _ from masses c x.1.1 x.1.2]
    split_ifs with hc
    · have eq : U c x = ((false, false), z) := Equiv.apply_symm_apply _ _
      have hz := preserve c x.1.2 x.2
      have he : x.1 = (c, x.1.2) := Prod.ext hc.symm rfl
      have : x.2 = z := hz.symm.trans (congrArg Prod.snd
        (show U c ((c, x.1.2), x.2) = ((false, false), z) from by rw [← he]; exact eq))
      rw [this]
    · rw [zero_mul]
      exact mul_nonneg (by norm_num) (cell.nonneg z)
  change (∑ c : Bool, ∑ z : Bool, (finalLaw U).prob ((c, false, false), z)) ≤ 1 / 2
  refine le_trans (Finset.sum_le_sum (fun c _ => Finset.sum_le_sum
    (fun z _ => bound c z))) ?_
  norm_num [populations.1, populations.2]

private def keepCharge (c : Bool) : Equiv.Perm State where
  toFun x := ((xor c x.1.1, x.1.2), x.2)
  invFun x := ((xor c x.1.1, x.1.2), x.2)
  left_inv x := by simp
  right_inv x := by simp

private theorem cyclic_best : Returns keepCharge ∧ success keepCharge = 1 / 2 := by
  constructor
  · intro c b z
    cases z <;> rfl
  · norm_num [success, sndMarginal, localOut, fstMarginal, ProbDist.mapEquiv, joint,
      keepCharge, ProbDist.prod, masses, populations.1, populations.2, Fintype.sum_bool]

/-!
## Returning the mean charge

In the same two-bit experiment an initially sharp store can spend
charge on some runs and recover it on others. The optimal probability
of a blank at nonpositive mean bath gain is 5/8. The control attaining
it uses only the receiver reading to choose between two permutations.

For any control improving on 1/2 at zero mean bath gain, one of the
four equally likely source words discharges the store given a cold
bath input. Three charge it given a hot input. Since the bath starts
cold with probability 3/4 independently of the source, the final
probabilities at the bottom, middle and top are 3/16, 10/16 and 3/16.
The initial sharp state would still have to be restored for reuse.
-/

-- On one reading recover a unit from the excited bath on one of
-- the two failed inputs. On the other use the minimum-heat control.
private def recover : Equiv.Perm State :=
  Equiv.swap ((false, true), true) ((true, true), false)

private def pooled (c : Bool) :=
  if c then (keepCharge c).trans recover else efficient c

private theorem mean_best :
    (∀ U, transferred oneBit incoming level (joint U) ≤ 0 → success U ≤ 5 / 8) ∧
    success pooled = 5 / 8 ∧ transferred oneBit incoming level (joint pooled) = 0 := by
  refine ⟨fun U h => ?_, ?_, ?_⟩
  · have pos : 0 < level true :=
      mul_pos oneBit.bath.kT_pos (Real.log_pos (by norm_num : (1 : ℝ) < 3))
    exact sub_nonpos.mp (le_of_mul_le_mul_right
      ((tradeoff U).trans (h.trans (zero_mul _).ge)) pos)
  · norm_num [success, sndMarginal, localOut, fstMarginal, ProbDist.mapEquiv, joint,
      pooled, keepCharge, recover, Equiv.swap_apply_def, efficient, salvage, exchange,
      ProbDist.prod, masses, populations.1, populations.2, Fintype.sum_bool]
  · have high : (sndMarginal (finalLaw pooled)).prob true = 1 / 4 := by
      norm_num [finalLaw, sndMarginal, ProbDist.mapEquiv, joint, pooled, keepCharge, recover,
        Equiv.swap_apply_def, efficient, salvage, exchange, ProbDist.prod, masses,
        populations.1, populations.2, Pair, Fintype.sum_prod_type, Fintype.sum_bool]
    rw [charge, high, sub_self, zero_mul]

private def changes (U : Bool → Equiv.Perm State) (z : Bool) :=
  Finset.univ.filter fun p : Pair => (U p.1 ((p.1, p.2), z)).2 ≠ z

private theorem crossings (U : Bool → Equiv.Perm State) :
    (sndMarginal (finalLaw U)).prob true =
      (3 * ((changes U false).card : ℝ) + 4 - (changes U true).card) / 16 := by
  have count (z : Bool) : ((changes U z).card : ℝ) =
      ∑ p : Pair, if (U p.1 ((p.1, p.2), z)).2 ≠ z then (1 : ℝ) else 0 := by
    rw [← Finset.sum_filter]
    simp [changes]
  have flip (x : Bool) : (if x ≠ true then (1 : ℝ) else 0) = 1 - hit x := by
    cases x <;> norm_num [hit]
  have cold (x : Bool) : (if x ≠ false then (1 : ℝ) else 0) = hit x := by
    cases x <;> norm_num [hit]
  rw [excited_mass, count, count]
  simp_rw [flip, cold]
  norm_num [Fintype.sum_prod_type, Fintype.sum_bool, Pair, ProbDist.prod, joint,
    masses, populations.1, populations.2]
  ring

private theorem moves_store (U : Bool → Equiv.Perm State) (c b z : Bool) :
    (powered (U c) (((c, b), z), none)).2 =
      if (c, b) ∈ changes U z then some z else none := by
  simp [powered, step, place, changes, eq_comm]

private theorem disturbance (U : Bool → Equiv.Perm State)
    (neutral : transferred oneBit incoming level (joint U) = 0)
    (gain : 1 / 2 < success U) :
    (changes U false).card = 1 ∧ (changes U true).card = 3 := by
  have pos : 0 < level true :=
    mul_pos oneBit.bath.kT_pos (Real.log_pos (by norm_num : (1 : ℝ) < 3))
  rw [charge, crossings] at neutral
  have eq := (mul_eq_zero.mp neutral).resolve_right pos.ne'
  have ratio : 3 * (changes U false).card = (changes U true).card := by
    exact_mod_cast (show 3 * ((changes U false).card : ℝ) = (changes U true).card by linarith)
  have bound : (changes U true).card ≤ 4 :=
    (Finset.card_le_univ _).trans (by decide)
  by_cases zero : (changes U false).card = 0
  · have empty (z) : changes U z = ∅ := by
      apply Finset.card_eq_zero.mp
      cases z <;> omega
    apply False.elim
    apply gain.not_ge
    apply cyclic_bound
    intro c b z
    simp [moves_store, empty]
  · omega

end Exchange

/-!
For equal-energy records, a retained reading selects a reversible operation.
The finite Gibbs bath starts independent of the reading and record. Success
requires both a blank record and exact return of the initially definite store.
A joint operation on independent copies can use the entire vector of readings.
-/
section Reuse

open Landauer FeedbackBound WriteFluctuation

variable {B C E S : Type} [Fintype B] [Fintype C] [Fintype E] [Nonempty E]
  [DecidableEq S] (p : ProbDist (C × B)) (energy : E → ℝ) (store : S → ℝ)
  (ready : S) (blank : B)

private def Conserves (U : C → Equiv.Perm (B × E × S)) : Prop :=
  ∀ c x, energy (U c x).2.1 + store (U c x).2.2 = energy x.2.1 + store x.2.2

-- Sum the input masses of the unique preimages of all successful
-- outputs. The store starts and finishes in the same definite state.
private def reusable (U : C → Equiv.Perm (B × E × S)) :=
  ∑ c, ∑ z : E,
    let x := (U c).symm (blank, z, ready)
    if x.2.2 = ready then p.prob (c, x.1) * (gibbs H.bath energy).prob x.2.1 else 0

private def Guesses (g : C → B) : Prop :=
  ∀ c b, p.prob (c, b) ≤ p.prob (c, g c)

private theorem guess_exists [Nonempty B] : ∃ g, Guesses p g := by
  have pick (c : C) : ∃ b, ∀ x, p.prob (c, x) ≤ p.prob (c, b) := by
    obtain ⟨b, _, h⟩ := Finset.exists_max_image Finset.univ
      (fun x => p.prob (c, x)) Finset.univ_nonempty
    exact ⟨b, fun x => h x (Finset.mem_univ _)⟩
  choose g h using pick
  exact ⟨g, h⟩

private theorem guess_bound {g : C → B} (hg : Guesses p g)
    (U : C → Equiv.Perm (B × E × S)) (law : Conserves energy store U) :
    reusable H p energy ready blank U ≤ ∑ c, p.prob (c, g c) := by
  refine Finset.sum_le_sum fun c _ => ?_
  calc
    _ ≤ ∑ z : E, p.prob (c, g c) * (gibbs H.bath energy).prob z := by
      refine Finset.sum_le_sum fun z _ => ?_
      let x := (U c).symm (blank, z, ready)
      dsimp only
      split_ifs with ok
      · have eq := law c x
        rw [show U c x = _ from (U c).apply_symm_apply _, show x.2.2 = ready from ok] at eq
        have same : energy z = energy x.2.1 := add_right_cancel eq
        have weight : (gibbs H.bath energy).prob x.2.1 = (gibbs H.bath energy).prob z := by
          simp [gibbs, boltzmann, same]
        exact (mul_le_mul_of_nonneg_right (hg c x.1)
          ((gibbs H.bath energy).nonneg x.2.1)).trans_eq (congrArg _ weight)
      · exact mul_nonneg (p.nonneg _) ((gibbs H.bath energy).nonneg _)
    _ = _ := by rw [← Finset.mul_sum, ProbDist.sum_eq_one, mul_one]

private def Optimum (r : ℝ) : Prop :=
  (∀ U, Conserves energy store U → reusable H p energy ready blank U ≤ r) ∧
  ∃ U, Conserves energy store U ∧ (∀ c x, (U c x).2 = x.2) ∧
    reusable H p energy ready blank U = r

private theorem sharp {g : C → B} (hg : Guesses p g) :
    Optimum H p energy store ready blank (∑ c, p.prob (c, g c)) := by
  classical
  let U : C → Equiv.Perm (B × E × S) := fun c =>
    Equiv.prodCongr (Equiv.swap (g c) blank) (Equiv.refl (E × S))
  refine ⟨guess_bound H p energy store ready blank hg, U, fun _ _ => rfl,
    fun _ _ => rfl, ?_⟩
  apply Finset.sum_congr rfl
  intro c _
  have inv (z : E) : (U c).symm (blank,z,ready) = (g c,z,ready) := by simp [U]
  simp [inv, ← Finset.mul_sum, ProbDist.sum_eq_one]

private def block (m : ℕ) [DecidableEq C] [DecidableEq B] :
    ProbDist ((Fin m → C) × (Fin m → B)) :=
  (ProbDist.pi (fun _ : Fin m => p)).mapEquiv
    (Equiv.arrowProdEquivProdArrow (Fin m) (fun _ => C) (fun _ => B))

private theorem batch [DecidableEq C] [DecidableEq B] {g : C → B}
    (hg : Guesses p g) (m : ℕ) :
    Optimum H (block p m) energy store ready (fun _ => blank)
      ((∑ c, p.prob (c, g c)) ^ m) := by
  let G := fun (c : Fin m → C) i => g (c i)
  have best : Guesses (block p m) G := by
    intro c b
    exact Finset.prod_le_prod₀ (s := Finset.univ)
      (fun i _ => p.nonneg (c i, b i)) (fun i _ => hg (c i) (b i))
  have eq : (∑ c, (block p m).prob (c, G c)) = (∑ c, p.prob (c, g c)) ^ m := by
    change (∑ c : Fin m → C, ∏ i : Fin m, p.prob (c i, g (c i))) = _
    rw [← Fintype.prod_sum (fun (_ : Fin m) (c : C) => p.prob (c, g c))]
    simp
  rw [← eq]
  exact sharp H _ energy store ready _ best

private theorem pair_guess :
    ∃ g, Guesses incoming g ∧ (∑ c, incoming.prob (c, g c)) = 1 / 2 := by
  let g := fun c : Bool => (c, false)
  have hg : Guesses incoming g := by
    rintro c ⟨x, y⟩
    simp [g, masses]
    split <;> norm_num
  have eq : (∑ c, incoming.prob (c, g c)) = 1 / 2 := by
    norm_num [g, Fintype.sum_bool, masses]
  exact ⟨g, hg, eq⟩

private theorem pair_batch (m : ℕ) :
    Optimum H (block incoming m) energy store ready (fun _ => (false, false))
      ((1 / 2 : ℝ) ^ m) := by
  obtain ⟨g, hg, eq⟩ := pair_guess
  rw [← eq]
  exact batch H incoming energy store ready _ hg m

open RegistrationCore

private theorem reading_mass {A : Type} [Fintype A] [Nonempty A] [DecidableEq B]
    [DecidableEq C] (e : A ≃ B) (f : A → C) (c : C) (b : B) :
    (exposed (codeReadoutJoint ProbDist.uniform e) f).prob (c, b) =
      if f (e.symm b) = c then 1 / (Fintype.card A : ℝ) else 0 := by
  classical
  unfold exposed
  rw [pushDist_prob, Finset.sum_filter, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (e.symm b)]
  · rw [Finset.sum_eq_single b]
    · simp [codeReadoutJoint, channelJoint, ProbDist.pointMass, ProbDist.uniform]
    · intro y _ h
      simp [h]
    · simp
  · intro a _ h
    have ne : b ≠ e a := fun eq => h (by rw [eq, e.symm_apply_apply])
    apply Finset.sum_eq_zero
    intro y _
    by_cases hy : y = b
    · simp [hy, codeReadoutJoint, channelJoint, ProbDist.pointMass, ne]
    · simp [hy]
  · simp

-- Only readings actually reached by f count. Multiple records may share
-- a reading, and unused labels contribute no guessing probability.
private theorem spine_guess (P : SpinePremises)
    (ha : Fintype.card P.MargA = 2 ^ P.flowChannels)
    (hb : Fintype.card P.MargB = 2 ^ P.flowChannels)
    [DecidableEq P.MargB] [DecidableEq C] (f : P.MargA → C)
    {g : C → P.MargB} (hg : Guesses (exposed (output P) f) g) :
    (∑ c, (exposed (output P) f).prob (c, g c)) =
      (Finset.univ.image f).card / (Fintype.card P.MargA : ℝ) := by
  classical
  have : Nonempty P.MargB := Fintype.card_pos_iff.mp (by rw [hb]; positivity)
  have : Nonempty P.MargA := Fintype.card_pos_iff.mp (by rw [ha]; positivity)
  obtain ⟨e, he⟩ := forced_copy (output P) ha hb (full_output P)
  let q := exposed (output P) f
  change Guesses q g at hg
  have row (c : C) : q.prob (c, g c) =
      if c ∈ Finset.univ.image f then 1 / (Fintype.card P.MargA : ℝ) else 0 := by
    have mass (x : P.MargB) : q.prob (c, x) =
        if f (e.symm x) = c then 1 / (Fintype.card P.MargA : ℝ) else 0 := by
      unfold q
      rw [he, reading_mass]
    split_ifs with hit
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hit
      apply le_antisymm
      · rw [mass]
        split <;> first | exact le_rfl | positivity
      · simpa only [mass, Equiv.symm_apply_apply, ite_true] using hg (f a) (e a)
    · rw [mass, ite_eq_right (fun h => hit (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, h⟩))]
  change (∑ c, q.prob (c, g c)) = _
  simp_rw [row]
  rw [← Finset.sum_filter]
  simp [div_eq_mul_inv]

private theorem spine_batch (P : SpinePremises)
    (ha : Fintype.card P.MargA = 2 ^ P.flowChannels)
    (hb : Fintype.card P.MargB = 2 ^ P.flowChannels)
    [DecidableEq P.MargB] [DecidableEq C] (f : P.MargA → C) (b : P.MargB) (m : ℕ) :
    Optimum P.horMeasurer (block (exposed (output P) f) m) energy store ready
      (fun _ => b) (((Finset.univ.image f).card / (2 : ℝ) ^ P.flowChannels) ^ m) := by
  classical
  have : Nonempty P.MargB := ⟨b⟩
  obtain ⟨g, hg⟩ := guess_exists (exposed (output P) f)
  have result := batch P.horMeasurer _ energy store ready b hg m
  rw [spine_guess P ha hb f hg, ha, Nat.cast_pow, Nat.cast_ofNat] at result
  exact result

private theorem certain_iff (P : SpinePremises)
    (ha : Fintype.card P.MargA = 2 ^ P.flowChannels)
    (hb : Fintype.card P.MargB = 2 ^ P.flowChannels)
    [DecidableEq P.MargB] [DecidableEq C] (f : P.MargA → C) (b : P.MargB) :
    (∃ U, Conserves energy store U ∧
      reusable P.horMeasurer (exposed (output P) f) energy ready b U = 1) ↔
      Function.Injective f := by
  classical
  have : Nonempty P.MargB := ⟨b⟩
  let q := exposed (output P) f
  obtain ⟨g, hg⟩ := guess_exists q
  have single := sharp P.horMeasurer q energy store ready b hg
  rw [spine_guess P ha hb f hg] at single
  have pos : 0 < (Fintype.card P.MargA : ℝ) := by rw [ha]; positivity
  have iff_card : (Finset.univ.image f).card = Fintype.card P.MargA ↔ Function.Injective f := by
    rw [← Finset.card_univ, Finset.card_image_iff, Finset.coe_univ, Set.injOn_univ]
  constructor
  · rintro ⟨w, hw, ew⟩
    have le := single.1 w hw
    unfold q at le
    rw [ew, le_div_iff₀ pos, one_mul] at le
    apply iff_card.mp
    exact le_antisymm (by simpa using Finset.card_image_le (s := Finset.univ) (f := f))
      (by exact_mod_cast le)
  · intro inj
    obtain ⟨w, hw, _, ew⟩ := single.2
    rw [iff_card.mpr inj, div_self pos.ne'] at ew
    exact ⟨w, hw, ew⟩

open MergingRecord

private theorem reading_law {A : Type} [Fintype A] [DecidableEq A] [DecidableEq C]
    (J : ProbDist (A × B)) (f : A → C) :
    retained J f = pushDist f (fstMarginal J) := by
  rw [← first, pushDist_pushDist]
  rfl

private theorem reading_capacity {A : Type} [Fintype A] [Nonempty A] [DecidableEq A]
    [DecidableEq C] (f : A → C) (q : ProbDist A) :
    shannonEntropy (pushDist f q) ≤ Real.log (registrations f : ℝ) :=
  shannonEntropy_le_log_card_of_support _ (written f) (Finset.univ_nonempty.image f)
    (fun _ hc => push_prob_eq_zero_of_not_written f q hc)

-- A saturated seed of any size. The next cut has one cell per attained reading.
private theorem heat_saturation {A R : Type} [Fintype A] [Nonempty A] [DecidableEq A]
    [Fintype R] [DecidableEq R] [DecidableEq C] [DecidableEq B]
    (J : ProbDist (A × B)) (f : A → C) (ha : Fintype.card A = 2 ^ n)
    (hb : Fintype.card B = 2 ^ n) (full : (n : ℝ) ≤ mutualInfoBits J)
    (seed : ProbDist R) (a : A) :
    let q := fstMarginal J
    let r := (registrations f : ℝ) / (2 : ℝ) ^ n
    let floor := H.bath.kT * (-Real.log r)
    let cap := shannonEntropy seed
    let record := mergeRecord H.bath f seed q (f a) a cap
      (cap + Real.log (registrations f : ℝ)) le_rfl
      (add_le_add_right (reading_capacity f q) cap)
    (∀ Q, LocalReset H J f blank Q → floor ≤ Q) ∧
      (LocalReset H J f blank floor ↔ record.Saturated 1) := by
  have pos : 0 < (registrations f : ℝ) :=
    Nat.cast_pos.mpr (Finset.univ_nonempty.image f).card_pos
  dsimp only
  simp_rw [access_cost H J f ha hb full, (max_info J ha hb full).2.2, reading_law,
    Real.log_div pos.ne' (show (2 : ℝ) ^ n ≠ 0 by positivity), Real.log_pow, neg_sub]
  have bound := reading_capacity f (fstMarginal J)
  constructor
  · intro Q paid
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_left bound _) H.bath.kT_pos.le).trans paid
  · rw [mul_le_mul_iff_right₀ H.bath.kT_pos, sub_le_sub_iff_left,
      mergeRecord_saturated_one_iff _ _ _ _ _ _ _ _ _ rfl, registrations,
      ← shannonEntropy_eq_log_card_iff _ (written f) (Finset.univ_nonempty.image f)
        (fun _ hc => push_prob_eq_zero_of_not_written f (fstMarginal J) hc)]
    exact ⟨le_antisymm bound, fun h => h.ge⟩

-- The store experiment and the endpoint heat test use the same spine
-- distribution. The endpoint test does not implement the store experiment.
private theorem spine_heat (P : SpinePremises)
    (ha : Fintype.card P.MargA = 2 ^ P.flowChannels)
    (hb : Fintype.card P.MargB = 2 ^ P.flowChannels)
    [Nonempty P.MargA] [DecidableEq P.MargA] [DecidableEq P.MargB] [DecidableEq C]
    (f : P.MargA → C) (b : P.MargB) (a : P.MargA) :
    let M := P.horMeasurer
    let J := output P
    let q := fstMarginal J
    let r := (registrations f : ℝ) / (2 : ℝ) ^ P.flowChannels
    let floor := M.bath.kT * (-Real.log r)
    let seed := P.pA
    let cap := shannonEntropy seed
    let record := mergeRecord M.bath f seed q (f a) a cap
      (cap + Real.log (registrations f : ℝ)) le_rfl
      (add_le_add_right (reading_capacity f q) cap)
    Optimum M (exposed J f) energy store ready b r ∧
      (∀ Q, LocalReset M J f b Q → floor ≤ Q) ∧
      (LocalReset M J f b floor ↔ record.Saturated 1) := by
  have : Nonempty P.MargB := ⟨b⟩
  obtain ⟨g, hg⟩ := guess_exists (exposed (output P) f)
  have opt := sharp P.horMeasurer _ energy store ready b hg
  rw [spine_guess P ha hb f hg, ha, Nat.cast_pow, Nat.cast_ofNat] at opt
  exact ⟨opt, heat_saturation P.horMeasurer b _ f ha hb (full_output P) P.pA a⟩

-- A 2+2 split and a 1+3 split have the same number of readings.
-- Only the balanced split can meet the one-bit endpoint budget.
private def rare (x : Pair) : Bool := x.1 && x.2

private theorem skew :
    registrations (Prod.fst : Pair → Bool) = registrations rare ∧
    LocalReset oneBit twoBits Prod.fst (false, false) (price oneBit) ∧
    ¬ LocalReset oneBit twoBits rare (false, false) (price oneBit) := by
  refine ⟨by decide, partial_access.2.1 _ |>.mpr le_rfl, ?_⟩
  have card : Fintype.card Pair = 2 ^ 2 := by decide
  have full : ((2 : ℕ) : ℝ) ≤ mutualInfoBits twoBits :=
    (full_iff _ card card).mpr ⟨Equiv.refl _, rfl⟩
  have frequency : (retained twoBits rare).prob true = 1 / 4 := by
    rw [retained, pushDist_prob, Finset.sum_filter, Fintype.sum_prod_type]
    norm_num [rare, twoBits, codeReadoutJoint, channelJoint, ProbDist.pointMass, ProbDist.uniform,
      Pair, Fintype.sum_prod_type, Fintype.sum_bool]
  rw [access_cost _ _ _ card card full, (max_info _ card card full).2.2, price,
    mul_le_mul_iff_right₀ oneBit.bath.kT_pos]
  intro le
  have eq : shannonEntropy (retained twoBits rare) = Real.log (Fintype.card Bool : ℝ) := by
    apply le_antisymm (shannonEntropy_le_log_card _)
    norm_num at le ⊢
    linarith
  rw [(NearThreshold.shannonEntropy_eq_log_card_iff_uniform _).mp eq] at frequency
  norm_num [ProbDist.uniform] at frequency

section Memory

variable {A D : Type} [Fintype A] [Fintype D] [DecidableEq C]
  [DecidableEq B] [DecidableEq D] (f : A → C) (fresh : D)

-- Record and auxiliary memory have constant energy. Every bath state
-- is possible. The store must return exactly. The bath may change.
private def Implements (U : C → Equiv.Perm (B × D × E × S)) : Prop :=
  (∀ c x, energy (U c x).2.2.1 + store (U c x).2.2.2 =
    energy x.2.2.1 + store x.2.2.2) ∧
  ∀ c b, 0 < p.prob (c,b) → ∀ z,
    let y := U c (b,fresh,z,ready)
    y.1 = blank ∧ y.2.2.2 = ready

private def EnoughMemory (D : Type) [Fintype D] : Prop :=
  ∀ c, Fintype.card {a // f a = c} ≤ Fintype.card D

omit [DecidableEq B] [DecidableEq D] [DecidableEq S] in
private theorem necessary (e : A ≃ B)
    (pos : ∀ a, 0 < p.prob (f a, e a))
    {U : C → Equiv.Perm (B × D × E × S)}
    (ok : Implements p energy store ready blank fresh U) : EnoughMemory f D := by
  intro c
  let src (x : {a // f a = c} × E) := (e x.1.val, fresh, x.2, ready)
  let y (x : {a // f a = c} × E) := U c (src x)
  let enc (x : {a // f a = c} × E) := ((y x).2.1, (y x).2.2.1)
  have form (x) : y x = (blank, (enc x).1, (enc x).2, ready) := by
    have h := pos x.1.val
    rw [x.1.property] at h
    obtain ⟨hb, hr⟩ := ok.2 c _ h x.2
    exact Prod.ext hb (Prod.ext rfl (Prod.ext rfl hr))
  have inj : Function.Injective enc := by
    intro x w eq
    have same : y x = y w := by rw [form x, form w, eq]
    have h := (U c).injective same
    exact Prod.ext (Subtype.ext (e.injective (congrArg Prod.fst h)))
      (congrArg (fun t => t.2.2.1) h)
  have le := Fintype.card_le_of_injective enc inj
  rw [Fintype.card_prod, Fintype.card_prod] at le
  exact Nat.le_of_mul_le_mul_right le Fintype.card_pos

omit [Fintype E] [Nonempty E] [DecidableEq S] in
private theorem sufficient (e : A ≃ B)
    (support : ∀ c b, 0 < p.prob (c,b) → f (e.symm b) = c)
    (room : EnoughMemory f D) :
    ∃ U, Implements p energy store ready blank fresh U ∧
      ∀ c x, (U c x).2.2 = x.2.2 := by
  classical
  let code (c : C) : {a // f a = c} ↪ D :=
    Classical.choice (Function.Embedding.nonempty_of_card_le (room c))
  let tag (c : C) (b : B) : D :=
    if h : f (e.symm b) = c then code c ⟨e.symm b,h⟩ else fresh
  let read (c : C) (t : D) : B :=
    if h : ∃ a, code c a = t then e h.choose.val else blank
  have recover (c b) (h : f (e.symm b) = c) : read c (tag c b) = b := by
    let a : {x // f x = c} := ⟨e.symm b,h⟩
    have hit : ∃ x, code c x = tag c b := ⟨a, by simp [tag, h, a]⟩
    have eq : hit.choose = a := (code c).injective
      (hit.choose_spec.trans (by simp [tag, h, a]))
    unfold read
    rw [dite_eq_left hit, eq]
    exact e.apply_symm_apply b
  let write (c : C) : Equiv.Perm (B × D × E × S) :=
    Equiv.prodShear (Equiv.refl B) fun b =>
      Equiv.prodCongr (Equiv.swap fresh (tag c b)) (Equiv.refl _)
  let clear (c : C) : Equiv.Perm (B × D × E × S) :=
    (Equiv.prodComm _ _).trans ((Equiv.prodShear (Equiv.refl _) fun x =>
      Equiv.swap (read c x.1) blank).trans (Equiv.prodComm _ _))
  refine ⟨fun c => (write c).trans (clear c), ⟨fun _ _ => rfl, ?_⟩, fun _ _ => rfl⟩
  intro c b pos z
  exact ⟨by
    change Equiv.swap (read c (Equiv.swap fresh (tag c b) fresh)) blank b = blank
    rw [Equiv.swap_apply_left, recover c b (support c b pos), Equiv.swap_apply_left], rfl⟩

omit [DecidableEq S] in
private theorem spine_memory (P : SpinePremises)
    (ha : Fintype.card P.MargA = 2 ^ P.flowChannels)
    (hb : Fintype.card P.MargB = 2 ^ P.flowChannels)
    [DecidableEq P.MargB] (read : P.MargA → C) (b : P.MargB) :
    let q := exposed (output P) read
    ((∃ U, Implements q energy store ready b fresh U) ↔ EnoughMemory read D) ∧
    (EnoughMemory read D → ∃ U, Implements q energy store ready b fresh U ∧
      ∀ c x, (U c x).2.2 = x.2.2) := by
  have : Nonempty P.MargA := Fintype.card_pos_iff.mp (by rw [ha]; positivity)
  obtain ⟨e, he⟩ := forced_copy (output P) ha hb (full_output P)
  let q := exposed (output P) read
  have law (c x) : 0 < q.prob (c,x) ↔ read (e.symm x) = c := by
    unfold q
    rw [he, reading_mass]
    split_ifs with h
    · exact iff_of_true (by positivity) h
    · exact iff_of_false (lt_irrefl _) h
  have build := sufficient q energy store ready b read fresh e (fun c x => (law c x).mp)
  refine ⟨⟨?_, fun room => (build room).imp fun _ h => h.1⟩, build⟩
  rintro ⟨U, ok⟩
  exact necessary q energy store ready b read fresh e
    (fun a => (law _ _).mpr (by rw [e.symm_apply_apply])) ok

private theorem pair_memory :
    ¬ EnoughMemory (Prod.fst : Pair → Bool) Unit ∧
    EnoughMemory (Prod.fst : Pair → Bool) Bool ∧
    ¬ EnoughMemory rare Bool ∧ EnoughMemory rare (Fin 3) := by
  unfold EnoughMemory
  decide

open GibbsClausius

variable [DecidableEq E] (U : C → Equiv.Perm (B × D × E × S))

-- The final reading, auxiliary memory and bath. The cleared register
-- and restored store are constant on the supported inputs.
private def projectOut (x : (C × B) × E) : (C × D) × E :=
  let y := U x.1.1 (x.1.2, fresh, x.2, ready)
  ((x.1.1, y.2.1), y.2.2.1)

private def saved :=
  pushDist (projectOut ready fresh U) (p.prod (gibbs H.bath energy))

omit [DecidableEq S] [DecidableEq B] in
private theorem memory_balance (ok : Implements p energy store ready blank fresh U) :
    let q := saved H p energy ready fresh U
    shannonEntropy (fstMarginal q) = shannonEntropy p + FeedbackBound.mutualInfo q +
      FeedbackBound.klDiv (sndMarginal q) (gibbs H.bath energy) := by
  let g := gibbs H.bath energy
  let q := saved H p energy ready fresh U
  have pos (x : (C × B) × E) (h : 0 < (p.prod g).prob x) : 0 < p.prob x.1 :=
    pos_of_mul_pos_left h (g.nonneg x.2)
  have keep : shannonEntropy q = shannonEntropy p + shannonEntropy g := by
    refine Eq.trans ((shannonEntropy_push_eq_iff_injOn _ _).mpr ?_) (shannonEntropy_prod _ _)
    rintro ⟨⟨c,b⟩,z⟩ hx ⟨⟨d,a⟩,w⟩ hy eq
    obtain rfl : c = d := congrArg (fun t => t.1.1) eq
    obtain ⟨hb,hs⟩ := ok.2 c b (pos _ hx) z
    obtain ⟨ha,ht⟩ := ok.2 c a (pos _ hy) w
    have same := (U c).injective (show U c (b,fresh,z,ready) = U c (a,fresh,w,ready) from
      Prod.ext (hb.trans ha.symm) (Prod.ext (congrArg (fun t => t.1.2) eq)
        (Prod.ext (congrArg Prod.snd eq) (hs.trans ht.symm))))
    exact Prod.ext (Prod.ext rfl (congrArg Prod.fst same)) (congrArg (fun t => t.2.2.1) same)
  have balanceE : stateEnergy (sndMarginal q) energy = stateEnergy g energy := by
    conv => rhs; rw [← sndMarginal_prod p g]
    rw [← second, ← second, stateEnergy, stateEnergy]
    unfold q saved
    rw [pushDist_pushDist, sum_pushDist_mul, sum_pushDist_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rcases ((p.prod g).nonneg x).eq_or_lt with hz | hx
    · change (p.prod g).prob x * _ = _
      rw [← hz, zero_mul, zero_mul]
    have law := ok.1 x.1.1 (x.1.2, fresh, x.2, ready)
    rw [(ok.2 x.1.1 x.1.2 (pos x hx) x.2).2] at law
    exact congrArg (fun r => (p.prod g).prob x * r) (add_right_cancel law)
  have div : FeedbackBound.klDiv (sndMarginal q) g =
      -shannonEntropy (sndMarginal q) + stateEnergy (sndMarginal q) energy / H.bath.kT +
        Real.log (partition H.bath energy) := klDiv_gibbs _ _
  rw [balanceE] at div
  unfold g at keep
  rw [shannonEntropy_gibbs] at keep
  change shannonEntropy (fstMarginal q) = shannonEntropy p + FeedbackBound.mutualInfo q +
    FeedbackBound.klDiv (sndMarginal q) g
  rw [FeedbackBound.mutualInfo, keep, div]
  unfold g
  ring

private def Restore (q : ProbDist (C × D)) (budget : ℝ) : Prop :=
  ∃ r : ThermodynamicProcess (Ω := C × D) H.bath, r.initial = q ∧
    r.final = (fstMarginal q).prod (ProbDist.pointMass fresh) ∧ r.heat ≤ budget

omit [DecidableEq C] in
private theorem restore_endpoint (q : ProbDist (C × D)) (Q : ℝ) :
    Restore H fresh q Q ↔ H.bath.kT * residual q ≤ Q := by
  have cost : shannonEntropy q -
      shannonEntropy ((fstMarginal q).prod (ProbDist.pointMass fresh)) = residual q := by
    rw [shannonEntropy_prod, shannonEntropy_pointMass, add_zero, residual]
  rw [← cost]
  constructor
  · rintro ⟨r, initial, final, paid⟩
    rw [← final, ← initial]
    exact (heat_ge_of_second_law r).trans paid
  · intro paid
    exact ⟨⟨_, _, _, second_law_of_heat_ge_entropy_drop _ _ le_rfl⟩, rfl, rfl, paid⟩

omit [DecidableEq S] [DecidableEq B] in
private theorem restore_cost (ok : Implements p energy store ready blank fresh U) (Q : ℝ) :
    let q := saved H p energy ready fresh U
    Restore H fresh (fstMarginal q) Q ↔
      H.bath.kT * (residual p + FeedbackBound.mutualInfo q +
        FeedbackBound.klDiv (sndMarginal q) (gibbs H.bath energy)) ≤ Q := by
  classical
  let q := saved H p energy ready fresh U
  have same : fstMarginal (fstMarginal q) = fstMarginal p := by
    rw [← first, ← first]
    unfold q saved
    rw [pushDist_pushDist, pushDist_pushDist]
    conv => rhs; rw [← fstMarginal_prod p (gibbs H.bath energy), ← first, ← first,
      pushDist_pushDist]
    rfl
  have h := memory_balance H p energy store ready blank fresh U ok
  dsimp only at h ⊢
  unfold q at same
  rw [restore_endpoint, residual, h, same, residual]
  ring_nf

omit [DecidableEq S] [DecidableEq B] in
private theorem restore_tight (ok : Implements p energy store ready blank fresh U) :
    let q := saved H p energy ready fresh U
    let floor := H.bath.kT * residual p
    (∀ Q, Restore H fresh (fstMarginal q) Q → floor ≤ Q) ∧
      (Restore H fresh (fstMarginal q) floor ↔
        q = (fstMarginal q).prod (gibbs H.bath energy)) := by
  let q := saved H p energy ready fresh U
  let g := gibbs H.bath energy
  have ac : ∀ z, g.prob z = 0 → (sndMarginal q).prob z = 0 :=
    fun z h => ((gibbs_prob_pos _ _ z).ne' h).elim
  have mi := FeedbackBound.mutualInfo_nonneg q
  have kl := FeedbackBound.klDiv_nonneg ac
  dsimp only
  simp_rw [restore_cost H p energy store ready blank fresh U ok]
  dsimp only [q, g] at mi kl
  constructor
  · intro Q paid
    exact (mul_le_mul_of_nonneg_left (by linarith) H.bath.kT_pos.le).trans paid
  · rw [mul_le_mul_iff_right₀ H.bath.kT_pos]
    constructor
    · intro le
      have ind := (FeedbackBound.mutualInfo_eq_zero_iff q).mp (by linarith)
      have eq := (FeedbackBound.klDiv_eq_zero_iff ac).mp (by linarith)
      exact ind.trans (by rw [eq])
    · intro ind
      change q = (fstMarginal q).prod g at ind
      have eq : sndMarginal q = g := by rw [ind, sndMarginal_prod]
      have zero := (FeedbackBound.mutualInfo_eq_zero_iff q).mpr (by rw [eq]; exact ind)
      rw [zero, (FeedbackBound.klDiv_eq_zero_iff ac).mpr eq, add_zero, add_zero]

-- With access to the retained reading but no access to the spent bath,
-- the auxiliary reset cannot lower the original endpoint heat threshold.
omit [DecidableEq S] in
private theorem spine_restore (P : SpinePremises)
    (ha : Fintype.card P.MargA = 2 ^ P.flowChannels)
    (hb : Fintype.card P.MargB = 2 ^ P.flowChannels)
    [DecidableEq P.MargB] (read : P.MargA → C) (b : P.MargB)
    (V : C → Equiv.Perm (P.MargB × D × E × S))
    (ok : Implements (exposed (output P) read) energy store ready b fresh V) :
    let M := P.horMeasurer
    let J := output P
    let q := saved M (exposed J read) energy ready fresh V
    let floor := M.bath.kT * (P.flowChannels * Real.log 2 - shannonEntropy (retained J read))
    (∀ Q, Restore M fresh (fstMarginal q) Q → LocalReset M J read b Q) ∧
      (Restore M fresh (fstMarginal q) floor ↔
        q = (fstMarginal q).prod (gibbs M.bath energy)) := by
  have tight := restore_tight P.horMeasurer _ energy store ready b fresh V ok
  dsimp only at tight ⊢
  rw [before _ _ ha hb (full_output P)] at tight
  refine ⟨fun Q paid => ?_, tight.2⟩
  rw [access_cost _ _ _ ha hb (full_output P), (max_info _ ha hb (full_output P)).2.2]
  exact tight.1 Q paid

-- A second controlled permutation may reuse the spent bath and touch
-- all registers. Only the bath can finish in a different state.
private def Recovers (V : C → Equiv.Perm (B × D × E × S)) : Prop :=
  (∀ c x, energy (V c x).2.2.1 + store (V c x).2.2.2 =
    energy x.2.2.1 + store x.2.2.2) ∧
  ∀ c b, 0 < p.prob (c,b) → ∀ z,
    ∃ w, V c (U c (b,fresh,z,ready)) = (blank,fresh,w,ready)

-- A single inhabited finite energy level suffices, even if other levels are infinite.
omit [Fintype E] [Nonempty E] [Fintype D] [DecidableEq S] [DecidableEq B] [DecidableEq D] [DecidableEq E] in
private theorem level_recovery (base : E)
    (small : Finite {z // energy z = energy base})
    (ok : Implements p energy store ready blank fresh U) :
    (∃ V, Recovers p energy store ready blank fresh U V) ↔ residual p = 0 := by
  classical
  rw [residual, sub_eq_zero, ← first, eq_comm (a := shannonEntropy p),
    shannonEntropy_push_eq_iff_injOn]
  constructor
  · rintro ⟨V, lawV, done⟩ ⟨c,b⟩ hb ⟨d,a⟩ ha (h : c = d)
    subst d
    let W := (U c).trans (V c)
    let out (x : B) (z : E) := (W (x,fresh,z,ready)).2.2.1
    have form (x) (hx : 0 < p.prob (c,x)) (z) :
        W (x,fresh,z,ready) = (blank,fresh,out x z,ready) := by
      obtain ⟨w, hw⟩ := done c x hx z
      change W (x,fresh,z,ready) = (blank,fresh,w,ready) at hw
      unfold out
      rw [hw]
    have inj : Function.Injective (out b) := by
      intro z w eq
      have same : W (b,fresh,z,ready) = W (b,fresh,w,ready) := by
        rw [form b hb z, form b hb w, eq]
      exact congrArg (fun t => t.2.2.1) (W.injective same)
    have keep (x) (hx : 0 < p.prob (c,x)) (z) : energy (out x z) = energy z := by
      have law := (lawV c (U c (x,fresh,z,ready))).trans (ok.1 c (x,fresh,z,ready))
      change energy (W (x,fresh,z,ready)).2.2.1 + store (W (x,fresh,z,ready)).2.2.2 =
        energy z + store ready at law
      rw [form x hx z] at law
      exact add_right_cancel law
    let level := {z // energy z = energy base}
    let step : level → level := fun z => ⟨out b z, (keep b hb z).trans z.property⟩
    have one : Function.Injective step := fun _ _ eq =>
      Subtype.ext (inj (congrArg Subtype.val eq))
    obtain ⟨w, hw⟩ := Finite.surjective_of_injective one ⟨out a base, keep a ha base⟩
    have eq : out b w = out a base := congrArg Subtype.val hw
    have same : W (b,fresh,w,ready) = W (a,fresh,base,ready) := by
      rw [form b hb w, form a ha base, eq]
    exact Prod.ext rfl (congrArg Prod.fst (W.injective same))
  · intro inj
    have pick (c : C) : ∃ b, ∀ x, 0 < p.prob (c,x) → b = x := by
      by_cases h : ∃ b, 0 < p.prob (c,b)
      · obtain ⟨b,hb⟩ := h
        exact ⟨b, fun x hx => congrArg Prod.snd
          (inj (x₁ := (c,b)) (x₂ := (c,x)) hb hx rfl)⟩
      · exact ⟨blank, fun x hx => (h ⟨x,hx⟩).elim⟩
    choose g hg using pick
    let V := fun c => (U c).symm.trans
      (Equiv.prodCongr (Equiv.swap (g c) blank) (Equiv.refl _))
    refine ⟨V, ?_, ?_⟩
    · intro c x
      have law := ok.1 c ((U c).symm x)
      rw [Equiv.apply_symm_apply] at law
      exact law.symm
    · intro c b hb z
      exact ⟨z, by simp [V, hg c b hb]⟩

omit [Fintype D] [DecidableEq S] [DecidableEq B] [DecidableEq D] [DecidableEq E] in
private theorem recovery_iff (ok : Implements p energy store ready blank fresh U) :
    (∃ V, Recovers p energy store ready blank fresh U V) ↔ residual p = 0 := by
  exact level_recovery p energy store ready blank fresh U (Classical.arbitrary E)
    (by infer_instance) ok

-- A discrete Gibbs law with a finite partition sum has no infinitely
-- degenerate energy level. This argument needs no countability assumption.
omit [Fintype E] [Nonempty E] [DecidableEq E] in
private theorem finite_level (bath : ThermalBath)
    (normal : Summable (boltzmann bath energy)) (base : E) :
    Finite {z // energy z = energy base} := by
  let L := {z // energy z = energy base}
  have sub : Summable (fun _ : L => boltzmann bath energy base) := by
    have eq : boltzmann bath energy ∘ (Subtype.val : L → E) =
        fun _ : L => boltzmann bath energy base := by
      funext z
      simp only [Function.comp_apply, boltzmann, z.property]
    rw [← eq]
    exact normal.comp_injective Subtype.val_injective
  by_contra h
  have : Infinite L := ⟨h⟩
  exact (Real.exp_pos _).ne' ((summable_const_iff _).mp sub)

omit [Fintype E] [Fintype D] [DecidableEq S] [DecidableEq B] [DecidableEq D]
    [DecidableEq E] in
private theorem gibbs_recovery (bath : ThermalBath)
    (normal : Summable (boltzmann bath energy))
    (ok : Implements p energy store ready blank fresh U) :
    (∃ V, Recovers p energy store ready blank fresh U V) ↔ residual p = 0 := by
  exact level_recovery p energy store ready blank fresh U (Classical.arbitrary E)
    (finite_level energy bath normal _) ok

omit [Fintype E] [Fintype D] [DecidableEq S] [DecidableEq D] [DecidableEq E] in
private theorem spine_recovery (P : SpinePremises)
    (normal : Summable (boltzmann P.horMeasurer.bath energy))
    (ha : Fintype.card P.MargA = 2 ^ P.flowChannels)
    (hb : Fintype.card P.MargB = 2 ^ P.flowChannels)
    [DecidableEq P.MargB] (read : P.MargA → C) (b : P.MargB)
    (W : C → Equiv.Perm (P.MargB × D × E × S))
    (ok : Implements (exposed (output P) read) energy store ready b fresh W) :
    let possible := ∃ V, Recovers (exposed (output P) read) energy store ready b fresh W V
    (possible ↔ Function.Injective read) ∧
      (possible ↔ LocalReset P.horMeasurer (output P) read b 0) := by
  dsimp only
  rw [gibbs_recovery _ energy store ready b fresh W _ normal ok,
    zero_iff _ _ _ ha hb (full_output P)]
  suffices h : residual (exposed (output P) read) = 0 ↔ Function.Injective read from ⟨h,h⟩
  rw [← zero_iff P.horMeasurer _ _ ha hb (full_output P) b,
    access_cost _ _ _ ha hb (full_output P), before _ _ ha hb (full_output P),
    (max_info _ ha hb (full_output P)).2.2]
  have le := shannonEntropy_push_le (fun x => read x.1) (output P)
  rw [(max_info _ ha hb (full_output P)).2.2] at le
  change shannonEntropy (retained (output P) read) ≤ _ at le
  constructor
  · intro h
    rw [h, mul_zero]
  · intro h
    exact le_antisymm (le_of_mul_le_mul_left (by rw [mul_zero]; exact h)
      P.horMeasurer.bath.kT_pos) (sub_nonneg.mpr le)

omit [DecidableEq S] [DecidableEq E] in
private theorem pair_cycle :
    LocalReset oneBit twoBits Prod.fst (false,false) (price oneBit) ∧
    (∃ W, Implements incoming energy store ready (false,false) false W) ∧
    (∀ W, Implements incoming energy store ready (false,false) false W →
      ¬ ∃ V, Recovers incoming energy store ready (false,false) false W V) := by
  refine ⟨skew.2.1, ?_, ?_⟩
  · have support : ∀ c b, 0 < incoming.prob (c,b) →
        Prod.fst ((Equiv.refl Pair).symm b) = c := by
      rintro c ⟨x,y⟩ h
      rw [masses] at h
      split_ifs at h with hc
      · exact hc.symm
      · exact (lt_irrefl _ h).elim
    obtain ⟨W, ok, _⟩ := sufficient incoming energy store ready (false,false)
      Prod.fst false (Equiv.refl Pair) support pair_memory.2.1
    exact ⟨W, ok⟩
  · intro W ok
    rw [recovery_iff _ _ _ _ _ _ _ ok, residual, sub_eq_zero, ← first, eq_comm,
      shannonEntropy_push_eq_iff_injOn]
    intro inj
    have eq := inj (x₁ := (false,false,false)) (x₂ := (false,false,true))
      (show 0 < incoming.prob (false,false,false) by norm_num [masses])
      (show 0 < incoming.prob (false,false,true) by norm_num [masses]) rfl
    simp at eq


-- Outside the Gibbs hypothesis, one flat infinite level can take a bit
-- reversibly. Exchange the two tagged copies of ℕ with the untagged copy.
private def pack : Option Bool × ℕ × Unit → Option Bool × ℕ × Unit
  | (some b, z, s) => (none, Equiv.boolProdNatEquivNat (b,z), s)
  | (none, z, s) =>
    let t := Equiv.boolProdNatEquivNat.symm z
    (some t.1, t.2, s)

private theorem flat_level (bath : ThermalBath) :
    ¬ Summable (boltzmann bath (fun _ : ℕ => 0)) ∧
    residual incoming ≠ 0 ∧
    ∃ U V, Implements incoming (fun _ : ℕ => 0) (fun _ : Unit => 0) ()
        (false,false) (none : Option Bool) U ∧
      Recovers incoming (fun _ : ℕ => 0) (fun _ : Unit => 0) ()
        (false,false) (none : Option Bool) U V := by
  have inv : Function.Involutive pack := by
    rintro ⟨_ | b,z,s⟩ <;> simp [pack]
  let write : Equiv.Perm (Pair × Option Bool × ℕ × Unit) :=
    Equiv.prodShear (Equiv.refl Pair) fun b =>
      Equiv.prodCongr (Equiv.swap none (some b.2)) (Equiv.refl _)
  let clear (c : Bool) : Equiv.Perm (Pair × Option Bool × ℕ × Unit) :=
    (Equiv.prodComm _ _).trans ((Equiv.prodShear (Equiv.refl _) fun x =>
      Equiv.swap (c,x.1.getD false) (false,false)).trans (Equiv.prodComm _ _))
  let U := fun c => write.trans (clear c)
  let V := fun _ : Bool => Equiv.prodCongr (Equiv.refl Pair) (inv.toPerm)
  have run (c b z) : U c ((c,b),none,z,()) = ((false,false),some b,z,()) := by
    change (Equiv.swap (c,(Equiv.swap none (some b) none).getD false) (false,false) (c,b),
      Equiv.swap none (some b) none,z,()) = _
    simp
  refine ⟨?_, ?_, U, V, ⟨fun _ _ => rfl, ?_⟩, fun _ _ => rfl, ?_⟩
  · intro h
    exact (Real.exp_pos _).ne' ((summable_const_iff (β := ℕ) (Real.exp (-0 / bath.kT))).mp h)
  · have card : Fintype.card Pair = 2 ^ 2 := by decide
    have full : ((2 : ℕ) : ℝ) ≤ mutualInfoBits twoBits :=
      (full_iff _ card card).mpr ⟨Equiv.refl _, rfl⟩
    rw [incoming, before _ _ card card full, pair_reading, shannonEntropy_uniformBit]
    norm_num
    linarith [Real.log_pos (show (1 : ℝ) < 2 by norm_num)]
  · rintro c ⟨x,b⟩ h z
    rw [masses] at h
    split_ifs at h with hc
    · subst x
      simp only [run, and_self]
    · exact (lt_irrefl _ h).elim
  · rintro c ⟨x,b⟩ h z
    rw [masses] at h
    split_ifs at h with hc
    · subst x
      rw [run]
      exact ⟨Equiv.boolProdNatEquivNat (b,z), rfl⟩
    · exact (lt_irrefl _ h).elim

end Memory

section MeasuredBath

open MeasureTheory

-- The ready region R includes all allowed bath states, with any
-- auxiliary registers fixed. It has unit mass in the reference measure.
-- Success returns to R with a blank record. Invariance of the product
-- measure is an explicit assumption on the whole controlled operation.
variable {Y : Type} [MeasurableSpace Y] [MeasurableSpace B] [MeasurableSingletonClass B]
  (ν : Measure Y) [SFinite ν] (R : Set Y) (T : C → Equiv.Perm (B × Y))

private def hitMass (c : C) (b : B) :=
  ((Measure.count : Measure B).prod ν).real
    (({b} ×ˢ R) ∩ (T c) ⁻¹' ({blank} ×ˢ R))

private def measuredSuccess :=
  ∑ c, ∑ b, p.prob (c,b) * hitMass blank ν R T c b

private theorem measured_bound (hR : MeasurableSet R) (unit : ν R = 1)
    (inv : ∀ c, MeasurePreserving (T c) (Measure.count.prod ν) (Measure.count.prod ν))
    {g : C → B} (hg : Guesses p g) :
    measuredSuccess p blank ν R T ≤ ∑ c, p.prob (c, g c) := by
  let μ := (Measure.count : Measure B).prod ν
  refine Finset.sum_le_sum fun c _ => ?_
  let target := (T c) ⁻¹' ({blank} ×ˢ R)
  have measurable := (measurableSet_singleton blank).prod hR
  have full : μ target = 1 := by
    rw [show μ target = _ from (inv c).measure_preimage measurable.nullMeasurableSet,
      Measure.prod_prod, Measure.count_singleton, unit, one_mul]
  let part := fun b : B => ({b} ×ˢ R) ∩ target
  have sep : (↑(Finset.univ : Finset B) : Set B).PairwiseDisjoint part := by
    intro b _ a _ ne
    exact Set.disjoint_left.mpr fun x hx hy =>
      ne ((show x.1 = b from hx.1.1).symm.trans (show x.1 = a from hy.1.1))
  have hm (b : B) (_ : b ∈ Finset.univ) : MeasurableSet (part b) :=
    ((measurableSet_singleton b).prod hR).inter ((inv c).measurable measurable)
  have small : μ target ≠ ⊤ := by simp [full]
  have bound : ∑ b, hitMass blank ν R T c b ≤ 1 := by
    change ∑ b, μ.real (part b) ≤ 1
    rw [← measureReal_biUnion_finset sep hm (fun b _ =>
      ne_top_of_le_ne_top small (measure_mono (Set.inter_subset_right)))]
    have sub : (⋃ b ∈ Finset.univ, part b) ⊆ target :=
      Set.iUnion_subset fun _ => Set.iUnion_subset fun _ => Set.inter_subset_right
    exact (measureReal_mono sub small).trans_eq (by simp [Measure.real_def, full])
  calc
    _ ≤ ∑ b, p.prob (c,g c) * hitMass blank ν R T c b :=
      Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (hg c b) measureReal_nonneg
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left bound (p.nonneg _)).trans_eq (mul_one _)

private theorem perm_count (σ : Equiv.Perm B) :
    MeasurePreserving σ Measure.count Measure.count := by
  refine ⟨measurable_of_countable _, Measure.ext_of_singleton fun b => ?_⟩
  have pre : σ ⁻¹' {b} = {σ.symm b} := by
    ext a
    exact σ.eq_symm_apply.symm
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _), pre,
    Measure.count_singleton, Measure.count_singleton]

private theorem measured_swap (unit : ν R = 1) (g : C → B) :
    ∃ W : C → Equiv.Perm (B × Y),
      (∀ (ρ : Measure Y) [SFinite ρ], ∀ c,
        MeasurePreserving (W c) (Measure.count.prod ρ) (Measure.count.prod ρ)) ∧
      (∀ c x, (W c x).2 = x.2) ∧
      measuredSuccess p blank ν R W = ∑ c, p.prob (c, g c) := by
  classical
  let swap := fun c => Equiv.swap (g c) blank
  let W := fun c => Equiv.prodCongr (swap c) (Equiv.refl Y)
  refine ⟨W, fun ρ _ c => (perm_count (swap c)).prod (MeasurePreserving.id ρ), fun _ _ => rfl, ?_⟩
  refine Finset.sum_congr rfl fun c _ => ?_
  have pre : (W c) ⁻¹' ({blank} ×ˢ R) = {g c} ×ˢ R := by
    ext x
    have eq : swap c x.1 = blank ↔ x.1 = g c := by
      rw [← Equiv.eq_symm_apply]
      simp [swap]
    exact and_congr_left' eq
  rw [Finset.sum_eq_single (g c)]
  · simp [hitMass, pre, Measure.real_def, Measure.prod_prod, unit]
  · intro b _ ne
    have disj : ({b} ×ˢ R) ∩ ({g c} ×ˢ R) = ∅ :=
      Set.eq_empty_of_forall_notMem fun x h =>
        ne ((show x.1 = b from h.1.1).symm.trans (show x.1 = g c from h.2.1))
    simp [hitMass, pre, disj]
  · simp

private theorem measured_sharp (hR : MeasurableSet R) (unit : ν R = 1)
    {g : C → B} (hg : Guesses p g) :
    IsGreatest {r | ∃ W : C → Equiv.Perm (B × Y),
      (∀ c, MeasurePreserving (W c) (Measure.count.prod ν) (Measure.count.prod ν)) ∧
      measuredSuccess p blank ν R W = r} (∑ c, p.prob (c, g c)) := by
  classical
  constructor
  · obtain ⟨W, pres, _, eq⟩ := measured_swap p blank ν R unit g
    exact ⟨W, pres ν, eq⟩
  · rintro r ⟨W, inv, rfl⟩
    exact measured_bound p blank ν R W hR unit inv hg

private theorem measured_spine (P : SpinePremises)
    (ha : Fintype.card P.MargA = 2 ^ P.flowChannels)
    (hb : Fintype.card P.MargB = 2 ^ P.flowChannels)
    [MeasurableSpace P.MargB] [MeasurableSingletonClass P.MargB]
    [DecidableEq P.MargB] [DecidableEq C] (read : P.MargA → C) (b : P.MargB)
    (hR : MeasurableSet R) (unit : ν R = 1) :
    IsGreatest {r | ∃ W : C → Equiv.Perm (P.MargB × Y),
      (∀ c, MeasurePreserving (W c) (Measure.count.prod ν) (Measure.count.prod ν)) ∧
      measuredSuccess (exposed (output P) read) b ν R W = r}
      ((registrations read : ℝ) / (2 : ℝ) ^ P.flowChannels) := by
  have : Nonempty P.MargB := ⟨b⟩
  obtain ⟨g, hg⟩ := guess_exists (exposed (output P) read)
  have opt := measured_sharp _ b ν R hR unit hg
  rw [spine_guess P ha hb read hg, ha, Nat.cast_pow, Nat.cast_ofNat] at opt
  exact opt

-- The real line has infinite volume. The ready interval has volume one.
private theorem interval_pair :
    IsGreatest {r | ∃ W : Bool → Equiv.Perm (Pair × ℝ),
      (∀ c, MeasurePreserving (W c) (Measure.count.prod volume) (Measure.count.prod volume)) ∧
      measuredSuccess incoming (false,false) volume (Set.Icc (0 : ℝ) 1) W = r}
      (1 / 2 : ℝ) := by
  obtain ⟨g, hg, eq⟩ := pair_guess
  rw [← eq]
  exact measured_sharp incoming _ volume _ measurableSet_Icc
    (by simp [Real.volume_Icc]) hg

-- The energy includes any work store in Y. The record levels are
-- degenerate, so the Boltzmann density depends only on the Y coordinate.
def weight (bath : ThermalBath) (L : Y → ℝ) (y : Y) :=
  ENNReal.ofReal (boltzmann bath L y)

def thermal (bath : ThermalBath) (L : Y → ℝ) :=
  let Z := (ν.withDensity (weight bath L)) R
  ν.withDensity (Z⁻¹ • weight bath L)

omit [SFinite ν] in
private theorem normalized (bath : ThermalBath) {L : Y → ℝ} (m : Measurable L)
    (pos : (ν.withDensity (weight bath L)) R ≠ 0)
    (fin : (ν.withDensity (weight bath L)) R ≠ ⊤) :
    thermal ν R bath L R = 1 := by
  have hw : Measurable (weight bath L) := by
    unfold weight boltzmann
    fun_prop
  unfold thermal
  rw [withDensity_smul _ hw, smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel pos fin]

omit [Fintype B] [Fintype C] [MeasurableSingletonClass B] in
private theorem thermal_invariant (bath : ThermalBath) {L : Y → ℝ} (m : Measurable L)
    (pres : ∀ c, MeasurePreserving (T c) (Measure.count.prod ν) (Measure.count.prod ν))
    (law : ∀ c x, L (T c x).2 = L x.2) (c : C) :
    MeasurePreserving (T c) (Measure.count.prod (thermal ν R bath L))
      (Measure.count.prod (thermal ν R bath L)) := by
  let Z := (ν.withDensity (weight bath L)) R
  let w := Z⁻¹ • weight bath L
  have hw : Measurable w := by
    unfold w weight boltzmann
    fun_prop
  have same : (fun x : B × Y => w (T c x).2) = fun x => w x.2 := by
    funext x
    simp [w, weight, boltzmann, law c x]
  refine ⟨(pres c).measurable, ?_⟩
  unfold thermal
  rw [prod_withDensity_right hw]
  ext s hs
  rw [Measure.map_apply (pres c).measurable hs, withDensity_apply _ ((pres c).measurable hs),
    withDensity_apply _ hs]
  have changeVars := ((pres c).restrict_preimage hs).lintegral_comp (hw.comp measurable_snd)
  simp only [Function.comp_def] at changeVars
  rw [same] at changeVars
  exact changeVars

section Recurrence

open Filter SpineFlowSignal Whole

omit [SFinite ν] in
/-- Under a constant reading, a finite visible register coupled to any
finite invariant bath measure returns to its initial symbol arbitrarily
late for almost every hidden seed. Only the visible symbol has to recur. -/
theorem blank_recurrence [IsFiniteMeasure ν] (f : B × Y → B × Y)
    (inv : MeasurePreserving f (Measure.count.prod ν) (Measure.count.prod ν)) :
    ∀ᵐ y ∂ν, ∀ N : ℕ, ∃ n ≥ N, (f^[n] (blank,y)).1 = blank := by
  let region : Set (B × Y) := {blank} ×ˢ Set.univ
  have measurable : MeasurableSet region := (measurableSet_singleton blank).prod
    MeasurableSet.univ
  have back := inv.conservative.ae_mem_imp_frequently_image_mem measurable.nullMeasurableSet
  filter_upwards [Measure.ae_count_iff.mp (Measure.ae_ae_of_ae_prod back) blank] with y hy
  intro N
  obtain ⟨n,hn,ret⟩ := frequently_atTop.mp (hy ⟨rfl,Set.mem_univ _⟩) N
  exact ⟨n,hn,ret.1⟩

omit [SFinite ν] in
/-- The constant tip reading is compatible with a positive mass of inputs.
For almost every bath seed there is positive source mass on which an
admissible stream brings the visible register back to blank arbitrarily
late. A display of that register alone cannot permanently show a different
word on these streams. The same bath evolves throughout the run. -/
theorem recurrent_source [IsFiniteMeasure ν] (P : SpinePremises) {b : Word P → ℝ}
    {v : ℝ × ℝ → resolvedVelocities (cutoff P)} (cv : Continuous v) (flat : FlatTips b v)
    {δ : ℝ} (hd : 0 < δ) (w : Word P)
    (step : resolvedVelocities (cutoff P) → B × Y → B × Y)
    (inv : MeasurePreserving (step ((recorded P).1.eval (v (ray (b w) 1))))
      (Measure.count.prod ν) (Measure.count.prod ν)) :
    ∀ᵐ y ∂ν, 0 < source P {i | i.1 = w ∧
      ∃ stream : ℕ → resolvedVelocities (cutoff P),
        (∀ t, dist (stream t) ((recorded P).1.eval
          (v (dilation^[t] (initialRay (P := P) b i)))) < δ) ∧
        ∀ N : ℕ, ∃ n ≥ N, (states step (blank,y) stream n).1 = blank} := by
  let x := (recorded P).1.eval (v (ray (b w) 1))
  filter_upwards [blank_recurrence blank ν (step x) inv] with y back
  apply (near_tip P cv flat hd w).trans_le
  apply measure_mono
  intro i hi
  refine ⟨hi.1,fun _ => x,hi.2,?_⟩
  intro N
  obtain ⟨n,hn,ret⟩ := back N
  exact ⟨n,hn,by rw [constant_states]; exact ret⟩

/-- For a degenerate finite record and a bath with finite positive partition
function, a volume- and energy-preserving update at the tip of a single ray
already rules out the permanent display guarantee for almost every Gibbs
seed, when the initial display differs from that ray's word. No assumption
of a finite hidden state space or of a uniform decision deadline is used. -/
theorem thermal_obstruction (P : SpinePremises) {b : Word P → ℝ}
    {v : ℝ × ℝ → resolvedVelocities (cutoff P)} (cv : Continuous v) (flat : FlatTips b v)
    {δ : ℝ} (hd : 0 < δ) (w : Word P)
    (display : B → Option (Word P)) (different : display blank ≠ some w)
    (step : resolvedVelocities (cutoff P) → Equiv.Perm (B × Y))
    {L : Y → ℝ} (m : Measurable L)
    (pos : (ν.withDensity (weight P.horMeasurer.bath L)) Set.univ ≠ 0)
    (fin : (ν.withDensity (weight P.horMeasurer.bath L)) Set.univ ≠ ⊤)
    (pres : MeasurePreserving (step ((recorded P).1.eval (v (ray (b w) 1))))
      (Measure.count.prod ν) (Measure.count.prod ν))
    (law : ∀ s, L (step ((recorded P).1.eval (v (ray (b w) 1))) s).2 = L s.2) :
    ∀ᵐ y ∂thermal ν Set.univ P.horMeasurer.bath L,
      ¬ ∀ᵐ i ∂source P, ∀ stream : ℕ → resolvedVelocities (cutoff P),
        (∀ t, dist (stream t) ((recorded P).1.eval
          (v (dilation^[t] (initialRay (P := P) b i)))) < δ) →
        ∃ N, ∀ n ≥ N, display (states (fun x => step x) (blank,y) stream n).1 = some i.1 := by
  let μ := thermal ν Set.univ P.horMeasurer.bath L
  let _ : IsProbabilityMeasure μ := ⟨normalized ν Set.univ P.horMeasurer.bath m pos fin⟩
  let x := (recorded P).1.eval (v (ray (b w) 1))
  have inv := thermal_invariant ν Set.univ (fun _ : Unit => step x)
    P.horMeasurer.bath m (fun _ => pres) (fun _ => law) ()
  filter_upwards [recurrent_source blank μ P cv flat hd w (fun z => step z) inv] with y back
  intro durable
  apply back.ne'
  refine measure_mono_null ?_ (ae_iff.mp durable)
  rintro i ⟨label,stream,noise,returns⟩ good
  obtain ⟨N,locked⟩ := good stream noise
  obtain ⟨n,late,reset⟩ := returns N
  have showWord := locked n late
  rw [reset,label] at showWord
  exact different showWord

/-- Starting at blank, display a symbol in D after each of the first n
applications of the same update. The hidden state is carried along. -/
def holds (f : B × Y → B × Y) (D : Finset B) (n : ℕ) : Set Y :=
  {y | ∀ k : ℕ, 0 < k → k ≤ n → (f^[k] (blank,y)).1 ∈ D}

omit [SFinite ν] in
theorem hold_mass [IsFiniteMeasure ν] {f : B × Y → B × Y}
    (inv : MeasurePreserving f (Measure.count.prod ν) (Measure.count.prod ν))
    (D : Finset B) (out : blank ∉ D) (n : ℕ) :
    ∑ j ∈ Finset.range n, ν.real (holds blank f D (j+1)) ≤ D.card * ν.real Set.univ := by
  let μ := (Measure.count : Measure B).prod ν
  let A (i : ℕ) := {blank} ×ˢ holds blank f D (n-i)
  let part (i : ℕ) := f^[i] ⁻¹' A i
  have ma (i) : MeasurableSet (A i) := by
    apply (measurableSet_singleton blank).prod
    simp only [holds, Set.ofPred_forall]
    refine MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun _ => ?_
    have h := measurable_fst.comp ((inv.iterate k).measurable.comp
      (measurable_const (a := blank) |>.prodMk measurable_id))
    exact h D.measurableSet
  have into (x : B × Y) {i : ℕ} (hx : x ∈ part i) {j : ℕ}
      (lt : i < j) (le : j ≤ n) : (f^[j] x).1 ∈ D := by
    have e : f^[i] x = (blank,(f^[i] x).2) := Prod.ext hx.1 rfl
    have step := hx.2 (j-i) (by omega) (by omega)
    rw [← e, ← Function.iterate_add_apply, Nat.sub_add_cancel lt.le] at step
    exact step
  have sep : (↑(Finset.range n) : Set ℕ).PairwiseDisjoint part := by
    intro i hi j hj ne
    have il := Finset.mem_range.mp hi
    have jl := Finset.mem_range.mp hj
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact out ((show (f^[j] x).1 = blank from hy.1) ▸ into x hx lt jl.le)
    · exact out ((show (f^[i] x).1 = blank from hx.1) ▸ into x hy gt il.le)
  have sub : (⋃ i ∈ Finset.range n, part i) ⊆
      f^[n] ⁻¹' ((D : Set B) ×ˢ (Set.univ : Set Y)) :=
    Set.iUnion_subset fun i => Set.iUnion_subset fun hi x hx =>
      ⟨into x hx (Finset.mem_range.mp hi) le_rfl,Set.mem_univ _⟩
  have size (i) : μ.real (part i) = ν.real (holds blank f D (n-i)) := by
    rw [show μ.real (part i) = μ.real (A i) from
      (inv.iterate i).measureReal_preimage (ma i).nullMeasurableSet]
    simp [A, μ, Measure.prod_prod, Measure.real_def]
  rw [← Finset.sum_range_reflect]
  calc
    _ = ∑ i ∈ Finset.range n, μ.real (part i) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [size, show n-1-i+1 = n-i by have := Finset.mem_range.mp hi; omega]
    _ ≤ _ := by
      rw [← measureReal_biUnion_finset sep (fun i _ => (inv.iterate i).measurable (ma i))]
      refine (measureReal_mono sub).trans_eq ?_
      rw [(inv.iterate n).measureReal_preimage
        (D.measurableSet.prod MeasurableSet.univ).nullMeasurableSet, measureReal_prod_prod]
      simp [Measure.real_def, Measure.count_apply_finset]

omit [SFinite ν] in
/-- The expected length of the initial uninterrupted run in D, truncated
at any horizon, is at most the number of visible states in D. The initial
blank lies outside D. This concerns a fixed update and a bath distributed
according to its reference probability law. -/
theorem hold_sum [IsProbabilityMeasure ν] {f : B × Y → B × Y}
    (inv : MeasurePreserving f (Measure.count.prod ν) (Measure.count.prod ν))
    (D : Finset B) (out : blank ∉ D) (n : ℕ) :
    ∑ j ∈ Finset.range n, ν.real (holds blank f D (j+1)) ≤ D.card := by
  simpa using hold_mass blank ν inv D out n

omit [SFinite ν] in
/-- If the display must be in D from update d through update n*d,
sample every d updates. The success probability times n cannot exceed
the number of visible states displaying the word. -/
theorem hold_window [IsProbabilityMeasure ν] {f : B × Y → B × Y}
    (inv : MeasurePreserving f (Measure.count.prod ν) (Measure.count.prod ν))
    (D : Finset B) (out : blank ∉ D) (d n : ℕ) :
    n * ν.real {y | ∀ k : ℕ, d ≤ k → k ≤ n*d → (f^[k] (blank,y)).1 ∈ D} ≤ D.card := by
  refine le_trans ?_ (hold_sum blank ν (inv.iterate d) D out n)
  rw [← nsmul_eq_mul, ← Finset.card_range n, ← Finset.sum_const, Finset.card_range]
  refine Finset.sum_le_sum fun i hi => measureReal_mono ?_
  intro y success k pos hk
  rw [← Function.iterate_mul, Nat.mul_comm d]
  exact success _ (by simpa using Nat.mul_le_mul_right d pos)
    (Nat.mul_le_mul_right d (hk.trans (Finset.mem_range.mp hi)))

/-- A reversible implementation with just one visible state for the word.
At a constant tip reading, display from the second sample through sample
2n has probability at most 1/n over the initial Gibbs bath, for n positive.
The hidden variables can have arbitrary cardinality. -/
theorem thermal_window (P : SpinePremises) (word : B) (different : blank ≠ word)
    (f : Equiv.Perm (B × Y)) {L : Y → ℝ} (m : Measurable L)
    (pos : (ν.withDensity (weight P.horMeasurer.bath L)) Set.univ ≠ 0)
    (fin : (ν.withDensity (weight P.horMeasurer.bath L)) Set.univ ≠ ⊤)
    (pres : MeasurePreserving f (Measure.count.prod ν) (Measure.count.prod ν))
    (law : ∀ s, L (f s).2 = L s.2) (n : ℕ) :
    let μ := thermal ν Set.univ P.horMeasurer.bath L
    n * μ.real {y | ∀ k : ℕ, 2 ≤ k → k ≤ n*2 → (f^[k] (blank,y)).1 = word} ≤ 1 := by
  intro μ
  let _ : IsProbabilityMeasure μ := ⟨normalized ν Set.univ P.horMeasurer.bath m pos fin⟩
  have inv := thermal_invariant ν Set.univ (fun _ : Unit => f)
    P.horMeasurer.bath m (fun _ => pres) (fun _ => law) ()
  simpa using hold_window blank μ inv {word} (by simpa) 2 n

omit [SFinite ν] in
/-- Each word may drive a different update, but they share the visible
register and blank. A uniform lower bound p on success through n blocks
of d updates imposes an aggregate visible memory requirement. -/
theorem discrete_capacity [IsProbabilityMeasure ν] (P : SpinePremises)
    (display : B → Option (Word P)) (start : display blank = none)
    (f : Word P → B × Y → B × Y)
    (inv : ∀ w, MeasurePreserving (f w) (Measure.count.prod ν) (Measure.count.prod ν))
    (d n : ℕ) {p : ℝ} (success : ∀ w, p ≤ ν.real {y | ∀ k : ℕ, d ≤ k → k ≤ n*d →
      display (((f w)^[k] (blank,y)).1) = some w}) :
    1 + 2 ^ P.flowChannels * ⌈(n : ℝ) * p⌉₊ ≤ Fintype.card B := by
  classical
  let D := fun c => Finset.univ.filter (fun b => display b = c)
  have size : Fintype.card B = ∑ c, (D c).card := by
    exact Finset.card_eq_sum_card_fiberwise (f := display)
      (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  have noneSize : 1 ≤ (D none).card := by
    exact Finset.card_pos.mpr (show (D none).Nonempty from ⟨blank,by simp [D,start]⟩)
  have bound (w : Word P) : ⌈(n : ℝ) * p⌉₊ ≤ (D (some w)).card := by
    apply Nat.ceil_le.mpr
    refine le_trans (mul_le_mul_of_nonneg_left (success w) (Nat.cast_nonneg n)) ?_
    simpa [D] using hold_window blank ν (inv w) (D (some w)) (by simp [D,start]) d n
  rw [size, Fintype.sum_option]
  refine add_le_add noneSize ?_
  simpa [Word, mul_assoc] using Finset.sum_le_sum (s := Finset.univ) (fun w _ => bound w)

omit [SFinite ν] in
/-- Each word may drive a different update, but they share the visible
register and blank. A uniform lower bound p on success through n blocks
of d updates imposes an aggregate visible memory requirement. -/
theorem display_capacity [IsProbabilityMeasure ν] (P : SpinePremises)
    (display : B → Option (Word P)) (start : display blank = none)
    (f : Word P → B × Y → B × Y)
    (inv : ∀ w, MeasurePreserving (f w) (Measure.count.prod ν) (Measure.count.prod ν))
    (d n : ℕ) {p : ℝ} (success : ∀ w, p ≤ ν.real {y | ∀ k : ℕ, d ≤ k → k ≤ n*d →
      display (((f w)^[k] (blank,y)).1) = some w}) :
    1 + (2 : ℝ) ^ P.flowChannels * n * p ≤ Fintype.card B := by
  have lower := discrete_capacity blank ν P display start f inv d n success
  have realLower := Nat.cast_le (α := ℝ) |>.mpr lower
  push_cast at realLower
  rw [mul_assoc]
  exact le_trans (add_le_add_right
    (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)) _) realLower

#print axioms discrete_capacity
#print axioms display_capacity
#print axioms holds
#print axioms hold_sum
#print axioms hold_window
#print axioms thermal_window

#print axioms weight
#print axioms thermal
#print axioms blank_recurrence
#print axioms recurrent_source
#print axioms thermal_obstruction

section CyclicDisplay

open scoped ENNReal
variable {n k m l : ℕ} (h : k ≤ l) (P : SpinePremises)
  (pack : Fin k × Fin n ↪ Fin m × Fin l)
  (e : Option (Word P × Fin m) ≃ B) (w : Word P)

/-- Each of k admitted bath seeds gets a cycle consisting of its blank
state and n successive joint positions with the same visible word. -/
def slot (h : k ≤ l) (pack : Fin k × Fin n ↪ Fin m × Fin l)
    (e : Option (Word P × Fin m) ≃ B) (w : Word P)
    (p : Fin k × Fin (n+1)) : B × Fin l :=
  match finSuccEquiv n p.2 with
  | none => (e none, Fin.castLE h p.1)
  | some j => (e (some (w,(pack (p.1,j)).1)), (pack (p.1,j)).2)

omit [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B] in
theorem slot_injective : Function.Injective (slot P h pack e w) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ eq
  induction x using Fin.cases <;> induction y using Fin.cases <;>
    simp [slot] at eq ⊢
  · exact eq
  · exact Prod.mk.inj (pack.injective (Prod.ext eq.1 eq.2))

def wheel (h : k ≤ l) (pack : Fin k × Fin n ↪ Fin m × Fin l)
    (e : Option (Word P × Fin m) ≃ B) (w : Word P) :
    Equiv.Perm (B × Fin l) := by
  classical
  exact Equiv.Perm.extendDomain ((Equiv.refl (Fin k)).prodCongr (finRotate (n+1)))
    (Equiv.ofInjective _ (slot_injective h P pack e w))

omit [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B] in
theorem wheel_step (p : Fin k × Fin (n+1)) :
    wheel P h pack e w (slot P h pack e w p) = slot P h pack e w (p.1,finRotate (n+1) p.2) := by
  classical
  exact Equiv.Perm.extendDomain_apply_image
    ((Equiv.refl (Fin k)).prodCongr (finRotate (n+1)))
    (Equiv.ofInjective _ (slot_injective h P pack e w)) p

omit [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B] in
theorem wheel_run (i : Fin k) (t : ℕ) :
    (wheel P h pack e w)^[t] (e none,Fin.castLE h i) =
      slot P h pack e w (i,(finRotate (n+1))^[t] 0) := by
  induction t with
  | zero => simp [slot]
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, wheel_step]
    simp [Function.iterate_succ_apply']

def wheelBath (n : ℕ) : Measure (Fin n) :=
  (n : ℝ≥0∞)⁻¹ • Measure.count

instance wheel_probability [NeZero n] : IsProbabilityMeasure (wheelBath n) where
  measure_univ := by
    rw [wheelBath, smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card]
    simpa using ENNReal.inv_mul_cancel (by exact_mod_cast NeZero.ne n : (n : ℝ≥0∞) ≠ 0)
      (ENNReal.natCast_ne_top _)

theorem wheel_preserves :
    MeasurePreserving (wheel P h pack e w) (Measure.count.prod (wheelBath l))
      (Measure.count.prod (wheelBath l)) := by
  have eq : (Measure.count : Measure B).prod (Measure.count : Measure (Fin l)) =
      Measure.count := by
    apply Measure.ext_of_singleton
    rintro ⟨x,y⟩
    rw [Measure.count_singleton, show ({(x,y)} : Set (B × Fin l)) = {x} ×ˢ {y} by ext; simp,
      Measure.prod_prod, Measure.count_singleton, Measure.count_singleton, one_mul]
  rw [wheelBath, Measure.prod_smul_right, eq]
  exact (perm_count _).smul_measure _

omit [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B] in
theorem wheel_visible (i : Fin k) (t : ℕ) (lo : 1 ≤ t) (hi : t ≤ n) :
    Option.map Prod.fst (e.symm (((wheel P h pack e w)^[t] (e none, Fin.castLE h i)).1)) = some w := by
  let j : Fin n := ⟨t-1, by omega⟩
  have step : (finRotate (n+1))^[t] 0 = j.succ := by
    have eq := congrFun (finCycle_eq_finRotate_iterate (k := j.succ)) 0
    rw [show j.succ.val = t by simp [j]; omega] at eq
    rw [← eq, finCycle_apply, zero_add]
  rw [wheel_run, step]
  simp [slot]

omit [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B] in
/-- The k admitted seeds succeed through n updates. All other seeds
stay at blank. The same l-state bath is used throughout. -/
theorem wheel_success [NeZero n] [NeZero l] :
    (wheelBath l).real {y | ∀ t : ℕ, 1 ≤ t → t ≤ n →
      Option.map Prod.fst (e.symm (((wheel P h pack e w)^[t] (e none,y)).1)) = some w} =
      (k : ℝ) / l := by
  let D := (Finset.univ : Finset (Fin k)).map (Fin.castLEEmb h)
  have size : (wheelBath l).real (D : Set (Fin l)) = (k : ℝ) / l := by
    rw [Measure.real, wheelBath, smul_apply, smul_eq_mul, Measure.count_apply_finset,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
    simp [D,div_eq_mul_inv,mul_comm]
  rw [← size]
  congr 1
  ext y
  constructor
  · intro ok
    by_contra outside
    have absent : (e none,y) ∉ Set.range (slot P h pack e w) := by
      rintro ⟨⟨i,j⟩,eq⟩
      induction j using Fin.cases with
      | zero =>
        simp [slot] at eq
        exact outside (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,eq⟩)
      | succ j => simp [slot] at eq
    have stay : wheel P h pack e w (e none,y) = (e none,y) := by
      classical
      exact Equiv.Perm.extendDomain_apply_not_subtype
        ((Equiv.refl (Fin k)).prodCongr (finRotate (n+1)))
        (Equiv.ofInjective _ (slot_injective h P pack e w)) absent
    have first := ok 1 le_rfl (NeZero.pos n)
    simp [stay] at first
  · intro mem
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp mem
    intro t lo hi
    change Option.map Prod.fst (e.symm (((wheel P h pack e w)^[t] (e none,Fin.castLE h i)).1)) = _
    exact wheel_visible h P pack e w i t lo hi

/-- The integer lower bound is attained for every required probability
between zero and one when the first update must already show the word. -/
theorem display_attained [NeZero n] {p : ℝ} (hp : p ≤ 1) :
    let A := Fin (1 + 2 ^ P.flowChannels * ⌈(n : ℝ) * p⌉₊)
    ∃ (seed : A) (showWord : A → Option (Word P))
      (step : Word P → Equiv.Perm (A × Fin n)), showWord seed = none ∧
      (∀ u, MeasurePreserving (step u) (Measure.count.prod (wheelBath n))
        (Measure.count.prod (wheelBath n))) ∧
      ∀ u, p ≤ (wheelBath n).real {y | ∀ t : ℕ, 1 ≤ t → t ≤ n →
        showWord (((step u)^[t] (seed,y)).1) = some u} := by
  intro A
  let m := ⌈(n : ℝ) * p⌉₊
  have le : m ≤ n := Nat.ceil_le.mpr (mul_le_of_le_one_right (Nat.cast_nonneg _) hp)
  let code : Option (Word P × Fin m) ≃ A :=
    Fintype.equivOfCardEq (by simp [A, Word, m, Nat.add_comm])
  refine ⟨code none, fun a => Option.map Prod.fst (code.symm a),
    wheel P le (Function.Embedding.refl _) code, by simp, wheel_preserves le P (Function.Embedding.refl _) code, ?_⟩
  intro u
  rw [wheel_success le P (Function.Embedding.refl _) code u]
  exact (le_div_iff₀ (by exact_mod_cast NeZero.pos n : (0:ℝ) < n)).mpr
    ((mul_comm _ _).le.trans (Nat.le_ceil _))

/-- Uniform bath of size l and room for m visible states per word on
average, plus the blank. The display is free to allocate states unevenly. -/
def FixedBathFits (P : SpinePremises) (n l m : ℕ) (p : ℝ) : Prop :=
  let A := Fin (1 + 2 ^ P.flowChannels * m)
  ∃ (seed : A) (showWord : A → Option (Word P))
    (step : Word P → Equiv.Perm (A × Fin l)), showWord seed = none ∧
    (∀ u, MeasurePreserving (step u) (Measure.count.prod (wheelBath l))
      (Measure.count.prod (wheelBath l))) ∧
    ∀ u, p ≤ (wheelBath l).real {y | ∀ t : ℕ, 1 ≤ t → t ≤ n →
      showWord (((step u)^[t] (seed,y)).1) = some u}

theorem uniform_round [NeZero l] {p : ℝ} (S : Set (Fin l))
    (hp : p ≤ (wheelBath l).real S) :
    (⌈(l : ℝ) * p⌉₊ : ℝ) / l ≤ (wheelBath l).real S := by
  classical
  have eq : (wheelBath l).real S = (S.toFinset.card : ℝ) / l := by
    conv_lhs => rw [← Set.coe_toFinset S]
    rw [Measure.real, wheelBath, smul_apply, smul_eq_mul, Measure.count_apply_finset,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
    rw [div_eq_mul_inv, mul_comm]
  rw [eq] at hp ⊢
  have pos : (0 : ℝ) < l := by exact_mod_cast NeZero.pos l
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.ceil_le.mpr ?_)) pos.le
  rw [mul_comm]
  exact (le_div_iff₀ pos).mp hp

/-- Each word must admit at least ceil(l p) initial bath states. Each of
those needs n distinct joint positions in the display fibre. Packing these
positions suffices, even with a common blank and a shared bath. -/
theorem fixed_bath_iff [NeZero n] [NeZero l] {p : ℝ} (hp : p ≤ 1) :
    FixedBathFits P n l m p ↔ ⌈(l : ℝ) * p⌉₊ * n ≤ m * l := by
  let s := ⌈(l : ℝ) * p⌉₊
  let A := Fin (1 + 2 ^ P.flowChannels * m)
  have pos : (0 : ℝ) < l := by exact_mod_cast NeZero.pos l
  constructor
  · rintro ⟨seed,showWord,step,start,inv,works⟩
    have cap := discrete_capacity seed (wheelBath l) P showWord start (fun u => step u)
      inv 1 n (p := (s : ℝ) / l) (fun u => by
        rw [Nat.mul_one]
        exact uniform_round _ (works u))
    rw [Fintype.card_fin] at cap
    have le := Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_left cap)
      (by positivity : 0 < 2 ^ P.flowChannels)
    have bound := Nat.ceil_le.mp le
    rw [← mul_div_assoc, div_le_iff₀ pos, mul_comm (n : ℝ)] at bound
    exact_mod_cast bound
  · intro space
    have le : s ≤ l := Nat.ceil_le.mpr (mul_le_of_le_one_right pos.le hp)
    obtain ⟨layout⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin s × Fin n) ≤ Fintype.card (Fin m × Fin l) by
        simpa only [Fintype.card_prod, Fintype.card_fin] using space)
    let code : Option (Word P × Fin m) ≃ A :=
      Fintype.equivOfCardEq (by simp [A, Word, Nat.add_comm])
    refine ⟨code none,fun x => Option.map Prod.fst (code.symm x),
      wheel P le layout code,by simp,wheel_preserves le P layout code,?_⟩
    intro u
    rw [wheel_success le P layout code u]
    exact (le_div_iff₀ pos).mpr ((mul_comm _ _).le.trans (Nat.le_ceil _))

/-- At success threshold m/n with exactly m visible states per word,
the only remaining obstruction is divisibility. -/
theorem tight_bath_iff [NeZero n] [NeZero l] (hm : m ≤ n) :
    FixedBathFits P n l m ((m : ℝ) / n) ↔ n ∣ m * l := by
  have pos : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hp : (m : ℝ) / n ≤ 1 := (div_le_one pos).mpr (by exact_mod_cast hm)
  rw [fixed_bath_iff P hp, ← mul_div_assoc, mul_comm (l : ℝ)]
  let q := (m : ℝ) * l / n
  constructor
  · intro le
    have low : (m : ℝ) * l ≤ (⌈q⌉₊ : ℝ) * n :=
      (div_le_iff₀ pos).mp (Nat.le_ceil q)
    have eq : ⌈q⌉₊ * n = m * l := le_antisymm le (by exact_mod_cast low)
    exact ⟨⌈q⌉₊,eq.symm.trans (Nat.mul_comm _ _)⟩
  · rintro ⟨r,eq⟩
    have prod : (m : ℝ) * l = (n : ℝ) * r := by exact_mod_cast eq
    rw [prod, mul_div_cancel_left₀ _ pos.ne', Nat.ceil_natCast, eq, Nat.mul_comm r]

theorem hundred_updates [NeZero l] :
    FixedBathFits P 100 l 99 (99/100) ↔ 100 ∣ l := by
  have fit := tight_bath_iff (l := l) P (show 99 ≤ 100 by decide)
  norm_num at fit
  rw [fit]
  omega

#print axioms tight_bath_iff
#print axioms hundred_updates
#print axioms uniform_round
#print axioms fixed_bath_iff

#print axioms slot_injective
#print axioms wheel_step
#print axioms wheel_run
#print axioms wheel_probability
#print axioms wheel_preserves
#print axioms wheel_visible
#print axioms wheel_success
#print axioms display_attained

end CyclicDisplay

section WeightedBath

variable [Fintype Y] [MeasurableSingletonClass Y] [IsProbabilityMeasure ν]
  (f : Equiv.Perm (B × Y))

omit [SFinite ν] [Fintype B] [IsProbabilityMeasure ν] in
/-- Conservation of the joint measure forces conservation of bath atom
mass, since all visible states have unit reference weight. -/
theorem atom_preserved
    (inv : MeasurePreserving f (Measure.count.prod ν) (Measure.count.prod ν))
    (x : B × Y) : ν.real {(f x).2} = ν.real {x.2} := by
  have mass (z : B × Y) : (Measure.count.prod ν).real {z} = ν.real {z.2} := by
    rw [show ({z} : Set (B × Y)) = {z.1} ×ˢ {z.2} by ext; simp [Prod.ext_iff],
      measureReal_prod_prod]
    simp [Measure.real_def]
  rw [← mass, ← mass x, ← inv.measureReal_preimage (measurableSet_singleton _).nullMeasurableSet]
  congr 1
  ext a
  exact f.injective.eq_iff

omit [SFinite ν] in
theorem restricted_hold
    (inv : MeasurePreserving f (Measure.count.prod ν) (Measure.count.prod ν))
    (D : Finset B) (out : blank ∉ D) (n : ℕ)
    (S : Set Y) (stable : ∀ x, (f x).2 ∈ S ↔ x.2 ∈ S) :
    n * ν.real (holds blank f D n ∩ S) ≤ D.card * ν.real S := by
  have invS := inv.restrict_preimage (MeasurableSet.univ.prod (Set.toFinite S).measurableSet)
  have pre : f ⁻¹' (Set.univ ×ˢ S) = Set.univ ×ˢ S := by
    ext x
    simp [stable]
  rw [pre, ← Measure.prod_restrict, Measure.restrict_univ] at invS
  have bound := hold_mass blank (ν.restrict S) invS D out n
  rw [measureReal_restrict_apply MeasurableSet.univ, Set.univ_inter] at bound
  refine le_trans ?_ bound
  rw [← nsmul_eq_mul, ← Finset.card_range n, ← Finset.sum_const, Finset.card_range]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [measureReal_restrict_apply (Set.toFinite _).measurableSet]
  exact measureReal_mono (fun y h => ⟨fun t lo ht => h.1 t lo (ht.trans (Finset.mem_range.mp hi)),h.2⟩)

omit [SFinite ν] [Fintype B] in
theorem equal_atom_mass (S : Set Y) {a : ℝ} (same : ∀ y ∈ S, ν.real {y} = a) :
    ν.real S = S.ncard * a := by
  classical
  let s := (Set.toFinite S).toFinset
  have dis : (s : Set Y).PairwiseDisjoint (fun y => ({y} : Set Y)) := by
    intro i _ j _ ne
    exact Set.disjoint_singleton.mpr ne
  have cover : (⋃ y ∈ s, ({y} : Set Y)) = S := by ext; simp [s]
  have sum := measureReal_biUnion_finset (μ := ν) dis (fun y _ => measurableSet_singleton y)
  rw [cover] at sum
  rw [sum, Finset.sum_congr rfl (g := fun _ => a) (fun y hy => same y (by simpa [s] using hy))]
  have card : S.ncard = s.card := by rw [← Set.ncard_coe_finset]; simp only [s, Set.Finite.coe_toFinset]
  rw [card, Finset.sum_const, nsmul_eq_mul]

omit [SFinite ν] in
/-- At the visible capacity limit, each positive probability class has
exactly the same fraction of successful seeds. -/
theorem tight_class {n m : ℕ} [NeZero n]
    (inv : MeasurePreserving f (Measure.count.prod ν) (Measure.count.prod ν))
    (D : Finset B) (out : blank ∉ D) (size : D.card ≤ m)
    (success : (m : ℝ) / n ≤ ν.real (holds blank f D n)) {a : ℝ} (ha : 0 < a) :
    let S := {y : Y | ν.real {y} = a}
    n * (holds blank f D n ∩ S).ncard = m * S.ncard := by
  intro S
  have stay (x : B × Y) : (f x).2 ∈ S ↔ x.2 ∈ S := by
    simp only [S, Set.mem_ofPred, atom_preserved ν f inv x]
  have bound (T : Set Y) (stable : ∀ x, (f x).2 ∈ T ↔ x.2 ∈ T) :
      n * ν.real (holds blank f D n ∩ T) ≤ m * ν.real T :=
    (restricted_hold blank ν f inv D out n T stable).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr size) measureReal_nonneg)
  have other := bound Sᶜ (fun x => not_congr (stay x))
  rw [← Set.sdiff_eq] at other
  have full := measureReal_inter_add_sdiff (μ := ν) (s := holds blank f D n)
    (Set.toFinite S).measurableSet
  have total := measureReal_add_measureReal_compl (μ := ν) (Set.toFinite S).measurableSet
  rw [probReal_univ] at total
  have low := (div_le_iff₀ (by exact_mod_cast NeZero.pos n : (0:ℝ) < n)).mp success
  have eq := le_antisymm (bound S stay) (by nlinarith)
  rw [equal_atom_mass ν (holds blank f D n ∩ S) (a := a) (fun _ h => h.2),
    equal_atom_mass ν S (a := a) (fun _ h => h), ← mul_assoc, ← mul_assoc] at eq
  exact_mod_cast mul_right_cancel₀ ha.ne' eq

omit [SFinite ν] in
theorem weighted_divisibility {n m : ℕ} [NeZero n] (P : SpinePremises)
    (budget : Fintype.card B ≤ 1 + 2 ^ P.flowChannels * m)
    (display : B → Option (Word P)) (start : display blank = none)
    (step : Word P → Equiv.Perm (B × Y))
    (inv : ∀ w, MeasurePreserving (step w) (Measure.count.prod ν) (Measure.count.prod ν))
    (success : ∀ w, (m : ℝ) / n ≤ ν.real {y | ∀ t : ℕ, 1 ≤ t → t ≤ n →
      display (((step w)^[t] (blank,y)).1) = some w}) {a : ℝ} (ha : 0 < a) :
    n ∣ m * {y : Y | ν.real {y} = a}.ncard := by
  classical
  let D := fun c => Finset.univ.filter (fun b => display b = c)
  have size : Fintype.card B = ∑ c, (D c).card :=
    Finset.card_eq_sum_card_fiberwise (f := display)
      (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  have nonempty : 1 ≤ (D none).card :=
    Finset.card_pos.mpr ⟨blank,by simp [D,start]⟩
  rw [size,Fintype.sum_option] at budget
  have small : ∑ w : Word P, (D (some w)).card ≤ ∑ _w : Word P, m := by
    simp only [Finset.sum_const,Finset.card_univ,Word,Fintype.card_fin,smul_eq_mul]
    exact Nat.le_of_add_le_add_left ((Nat.add_le_add_right nonempty _).trans budget)
  obtain ⟨w,_,le⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty small
  have ok : (m : ℝ) / n ≤ ν.real (holds blank (step w) (D (some w)) n) := by
    simpa [holds,D,Nat.one_le_iff_ne_zero,Nat.pos_iff_ne_zero] using success w
  have eq := tight_class blank ν (step w) (inv w) (D (some w)) (by simp [D,start]) le ok ha
  exact ⟨_,eq.symm⟩

omit [SFinite ν] in
/-- In the 99% example, every positive-mass state has at least 99 peers
of the same mass, including for a nonuniform finite bath. -/
theorem weighted_hundred (P : SpinePremises)
    (budget : Fintype.card B ≤ 1 + 2 ^ P.flowChannels * 99)
    (display : B → Option (Word P)) (start : display blank = none)
    (step : Word P → Equiv.Perm (B × Y))
    (inv : ∀ w, MeasurePreserving (step w) (Measure.count.prod ν) (Measure.count.prod ν))
    (success : ∀ w, 99 / 100 ≤ ν.real {y | ∀ t : ℕ, 1 ≤ t → t ≤ 100 →
      display (((step w)^[t] (blank,y)).1) = some w}) :
    100 ≤ Fintype.card Y ∧
    ∀ y, 0 < ν.real {y} → 100 ∣ {z : Y | ν.real {z} = ν.real {y}}.ncard := by
  have div (y : Y) (hy : 0 < ν.real {y}) :
      100 ∣ {z : Y | ν.real {z} = ν.real {y}}.ncard := by
    have d := weighted_divisibility blank ν (n := 100) P budget display start step inv
      (by norm_num; exact success) hy
    omega
  refine ⟨?_,div⟩
  obtain ⟨y,hy⟩ : ∃ y, 0 < ν.real {y} := by
    by_contra! h
    have zero := equal_atom_mass ν Set.univ (a := 0)
      (fun z _ => le_antisymm (h z) measureReal_nonneg)
    simp at zero
  have pos : 0 < {z : Y | ν.real {z} = ν.real {y}}.ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨y,rfl⟩
  rw [← Nat.card_eq_fintype_card]
  exact (Nat.le_of_dvd pos (div y hy)).trans (Set.ncard_le_card _)

#print axioms weighted_hundred
#print axioms hold_mass
#print axioms atom_preserved
#print axioms restricted_hold
#print axioms equal_atom_mass
#print axioms tight_class
#print axioms weighted_divisibility


variable {n m : ℕ} [NeZero n] (P : SpinePremises)
  (e : Option (Word P × Fin m) ≃ B) (w : Word P)

omit [SFinite ν] [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B] in
private theorem class_cycle (hm : m ≤ n)
    (div : ∀ a : ℝ, 0 < a → n ∣ m * {y : Y | ν.real {y} = a}.ncard) (a : ℝ) :
    ∃ g : Equiv.Perm (B × Y), (∀ x, ν.real {x.2} = a → ν.real {(g x).2} = a) ∧
      (m : ℝ) / n * ν.real {y : Y | ν.real {y} = a} ≤
        ν.real ({y | ∀ t : ℕ, 1 ≤ t → t ≤ n →
          Option.map Prod.fst (e.symm ((g^[t] (e none,y)).1)) = some w} ∩
          {y : Y | ν.real {y} = a}) := by
  classical
  let S := {y : Y | ν.real {y} = a}
  have mass := equal_atom_mass ν S (a := a) (fun _ h => h)
  by_cases ha : 0 < a
  · let l := Fintype.card S
    have card : S.ncard = l := (Set.ncard_ofPred _).trans Nat.card_eq_fintype_card
    have dvd : n ∣ m * S.ncard := div a ha
    rw [card] at dvd
    obtain ⟨k,hk⟩ := dvd
    have le : k ≤ l := Nat.le_of_mul_le_mul_left
      (by rw [← hk]; exact Nat.mul_le_mul_right l hm) (NeZero.pos n)
    obtain ⟨layout⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin k × Fin n) ≤ Fintype.card (Fin m × Fin l) by
        simp only [Fintype.card_prod,Fintype.card_fin,hk,Nat.mul_comm k n,le_refl])
    let enc : Fin l ≃ S := (Fintype.equivFin S).symm
    let lift : B × Fin l → B × Y := fun z => (z.1,(enc z.2).val)
    have inj : Function.Injective lift := fun _ _ h =>
      Prod.ext (congrArg (@Prod.fst B Y) h) (enc.injective (Subtype.ext (congrArg Prod.snd h)))
    let g := Equiv.Perm.extendDomain (wheel P le layout e w) (Equiv.ofInjective lift inj)
    have maps : Function.Semiconj lift (wheel P le layout e w) g :=
      fun z => (Equiv.Perm.extendDomain_apply_image _ (Equiv.ofInjective lift inj) z).symm
    refine ⟨g,?_,?_⟩
    · intro x h
      let z := (x.1,enc.symm ⟨x.2,h⟩)
      have eq : lift z = x := by simp [z,lift]
      rw [← eq, ← maps z]
      exact (enc _).property
    let seed := fun i : Fin k => (enc (Fin.castLE le i)).val
    have uniq : Function.Injective seed := fun _ _ h =>
      Fin.ext (congrArg (@Fin.val l) (enc.injective (Subtype.ext h)))
    refine le_trans (b := ν.real (Set.range seed)) ?_ (measureReal_mono ?_)
    · have same : ∀ y ∈ Set.range seed, ν.real {y} = a := by
        rintro _ ⟨i,rfl⟩
        exact (enc _).property
      have eq : (m : ℝ) * l = (n : ℝ) * k := by exact_mod_cast hk
      rw [mass,card,equal_atom_mass ν _ same,Set.ncard_range_of_injective uniq,
        Nat.card_eq_fintype_card,Fintype.card_fin,← mul_assoc,div_mul_eq_mul_div,eq,
        mul_div_cancel_left₀ _ (by exact_mod_cast NeZero.ne n)]
    · rintro _ ⟨i,rfl⟩
      refine ⟨fun t lo hi => ?_,(enc _).property⟩
      rw [show (e none,seed i) = lift (e none,Fin.castLE le i) from rfl,
        ← maps.iterate_right t _]
      exact wheel_visible le P layout e w i t lo hi
  · refine ⟨Equiv.refl _,fun _ h => h,?_⟩
    rw [mass]
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_gt ha))) measureReal_nonneg


omit [SFinite ν] [Fintype B] in
private theorem class_sum (U : Set Y) :
    ∑ a ∈ Finset.univ.image (fun y : Y => ν.real {y}),
      ν.real (U ∩ {y : Y | ν.real {y} = a}) = ν.real U := by
  classical
  let s := Finset.univ.image (fun y : Y => ν.real {y})
  let part := fun a => U ∩ {y : Y | ν.real {y} = a}
  have dis : (s : Set ℝ).PairwiseDisjoint part := by
    intro i _ j _ ne
    exact Set.disjoint_left.mpr fun _ h h' => ne (h.2.symm.trans h'.2)
  have cover : (⋃ a ∈ s, part a) = U := by
    ext y
    simp only [Set.mem_iUnion,exists_prop]
    exact ⟨fun ⟨_,_,h⟩ => h.1,fun h => ⟨_,Finset.mem_image_of_mem _ (Finset.mem_univ y),h,rfl⟩⟩
  exact (measureReal_biUnion_finset (μ := ν) dis
    (fun _ _ => (Set.toFinite _).measurableSet)).symm.trans (congrArg ν.real cover)

omit [SFinite ν] in
private theorem preserves_atoms (G : Equiv.Perm (B × Y))
    (keep : ∀ x, ν.real {(G x).2} = ν.real {x.2}) :
    MeasurePreserving G (Measure.count.prod ν) (Measure.count.prod ν) := by
  refine ⟨measurable_of_countable _,Measure.ext_of_singleton fun x => ?_⟩
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
    show G ⁻¹' {x} = {G.symm x} by ext a; exact G.eq_symm_apply.symm]
  have mass (z : B × Y) : Measure.count.prod ν {z} = ν {z.2} := by
    rw [show ({z} : Set (B × Y)) = {z.1} ×ˢ {z.2} by ext; simp [Prod.ext_iff],
      Measure.prod_prod,Measure.count_singleton,one_mul]
  rw [mass,mass]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  exact (keep (G.symm x)).symm.trans (congrArg (fun z : B × Y => ν.real {z.2}) (G.apply_symm_apply x))

omit [SFinite ν] in
private theorem weighted_cycle (hm : m ≤ n)
    (div : ∀ a : ℝ, 0 < a → n ∣ m * {y : Y | ν.real {y} = a}.ncard) :
    ∃ G : Equiv.Perm (B × Y), MeasurePreserving G (Measure.count.prod ν) (Measure.count.prod ν) ∧
      (m : ℝ) / n ≤ ν.real {y | ∀ t : ℕ, 1 ≤ t → t ≤ n →
        Option.map Prod.fst (e.symm ((G^[t] (e none,y)).1)) = some w} := by
  classical
  choose g stable prob using class_cycle ν P e w hm div
  let wt := fun x : B × Y => ν.real {x.2}
  let F := fun x => g (wt x) x
  have keep (x) : wt (F x) = wt x := stable _ x rfl
  have inj : Function.Injective F := by
    intro x y h
    have eq := (keep x).symm.trans ((congrArg wt h).trans (keep y))
    unfold F at h
    rw [eq] at h
    exact (g _).injective h
  let G := Equiv.ofBijective F ⟨inj,Finite.surjective_of_injective inj⟩
  refine ⟨G,?_,?_⟩
  · exact preserves_atoms ν G keep
  · have run (a : ℝ) (x : B × Y) (h : wt x = a) (t : ℕ) :
        G^[t] x = (g a)^[t] x := by
      induction t generalizing x with
      | zero => rfl
      | succ t ih =>
        rw [Function.iterate_succ_apply,Function.iterate_succ_apply,ih (G x) ((keep x).trans h)]
        have eq : G x = g a x := congrArg (fun b => g b x) h
        rw [eq]
    rw [← class_sum ν]
    have total := class_sum ν Set.univ
    simp only [Set.univ_inter,probReal_univ] at total
    conv_lhs => rw [← mul_one ((m : ℝ) / n),← total,Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => (prob a).trans (measureReal_mono ?_)
    intro y h
    refine ⟨fun t lo hi => ?_,h.2⟩
    rw [run a _ h.2]
    exact h.1 t lo hi


omit [SFinite ν] [Fintype B] in
/-- At the tight display budget a prescribed finite bath works precisely
when every positive atom-weight class can admit an m/n fraction of seeds.
The repeated permutation may depend on the word. -/
theorem weighted_iff (hm : m ≤ n) :
    (let A := Fin (1 + 2 ^ P.flowChannels * m)
     ∃ (seed : A) (display : A → Option (Word P))
       (step : Word P → Equiv.Perm (A × Y)), display seed = none ∧
       (∀ u, MeasurePreserving (step u) (Measure.count.prod ν) (Measure.count.prod ν)) ∧
       ∀ u, (m : ℝ) / n ≤ ν.real {y | ∀ t : ℕ, 1 ≤ t → t ≤ n →
         display (((step u)^[t] (seed,y)).1) = some u}) ↔
    ∀ a : ℝ, 0 < a → n ∣ m * {y : Y | ν.real {y} = a}.ncard := by
  constructor
  · rintro ⟨seed,display,step,start,inv,success⟩ a ha
    exact weighted_divisibility seed ν P (by simp) display start step inv success ha
  · intro div
    let A := Fin (1 + 2 ^ P.flowChannels * m)
    let code : Option (Word P × Fin m) ≃ A :=
      Fintype.equivOfCardEq (by simp [A, Word, Nat.add_comm])
    choose step inv success using fun u => weighted_cycle ν P code u hm div
    exact ⟨code none,fun b => Option.map Prod.fst (code.symm b),step,by simp,inv,success⟩

#print axioms weighted_iff


/-- A single permutation reads the retained control register. Only the
second register is visible. The control is outside the visible budget. -/
def RetainedDisplay (P : SpinePremises) (n m : ℕ) (ν : Measure Y) : Prop :=
  let A := Fin (1 + 2 ^ P.flowChannels * m)
  ∃ (seed : A) (display : A → Option (Word P))
    (G : Equiv.Perm ((Word P × A) × Y)), display seed = none ∧
    (∀ x, (G x).1.1 = x.1.1) ∧
    MeasurePreserving G (Measure.count.prod ν) (Measure.count.prod ν) ∧
    ∀ u, (m : ℝ) / n ≤ ν.real {y | ∀ t : ℕ, 1 ≤ t → t ≤ n →
      display (((G^[t] ((u,seed),y)).1).2) = some u}

omit [SFinite ν] [Fintype B] in
theorem retained_iff (hm : m ≤ n) :
    RetainedDisplay P n m ν ↔
      ∀ a : ℝ, 0 < a → n ∣ m * {y : Y | ν.real {y} = a}.ncard := by
  let A := Fin (1 + 2 ^ P.flowChannels * m)
  let put := fun (u : Word P) (x : A × Y) => ((u,x.1),x.2)
  rw [← weighted_iff ν P hm]
  constructor
  · rintro ⟨seed,display,G,start,fix,inv,good⟩
    let F := fun (u : Word P) (x : A × Y) => ((G (put u x)).1.2,(G (put u x)).2)
    have run (u : Word P) : Function.Semiconj (put u) (F u) G :=
      fun x => Prod.ext (Prod.ext (fix (put u x)).symm rfl) rfl
    have inj (u : Word P) : Function.Injective (F u) := by
      intro x y h
      have eq := G.injective ((run u x).symm.trans ((congrArg (put u) h).trans (run u y)))
      exact congrArg (fun z : (Word P × A) × Y => (z.1.2,z.2)) eq
    let step := fun u => Equiv.ofBijective (F u) ⟨inj u,Finite.surjective_of_injective (inj u)⟩
    refine ⟨seed,display,step,start,fun u => preserves_atoms ν _ (fun x =>
      atom_preserved ν G inv (put u x)),fun u => (good u).trans (measureReal_mono ?_)⟩
    intro y h t lo hi
    have eq := (run u).iterate_right t (seed,y)
    have ok := h t lo hi
    rw [show ((u,seed),y) = put u (seed,y) from rfl,← eq] at ok
    exact ok
  · rintro ⟨seed,display,step,start,inv,good⟩
    refine ⟨seed,display,joint step,start,fun _ => rfl,preserves_atoms ν _ ?_,
      fun u => (good u).trans (measureReal_mono ?_)⟩
    · exact fun x => atom_preserved ν _ (inv x.1.1) (x.1.2,x.2)
    intro y h t lo hi
    have run : Function.Semiconj (put u) (step u) (joint step) := fun _ => rfl
    rw [show ((u,seed),y) = put u (seed,y) from rfl,← run.iterate_right t _]
    exact h t lo hi

#print axioms retained_iff

open scoped ENNReal

omit [SFinite ν] [Fintype B] in
/-- Fix the display before the noisy observations arrive. At the first
certified pair the second marginal register supplies the retained input.
The hold window starts after that write. Bath seeds use the same law for
each source state. The proof does not reset or charge the control. -/
theorem adaptive_display (hm : m ≤ n)
    (div : ∀ a : ℝ, 0 < a → n ∣ m * {y : Y | ν.real {y} = a}.ncard) :
    let A := Fin (1 + 2 ^ P.flowChannels * m)
    ∃ (seed : A) (display : A → Option (Word P))
      (G : Equiv.Perm ((Word P × A) × Y))
      (a ε : ℝ) (b : Word P → ℝ) (v : ℝ × ℝ → resolvedVelocities (cutoff P))
      (readout : ℝ → Word P),
      display seed = none ∧ (∀ x, (G x).1.1 = x.1.1) ∧
      MeasurePreserving G (Measure.count.prod ν) (Measure.count.prod ν) ∧
      (∀ [Nonempty Y] (internal : Y → ℝ),
        (∀ y, ν.real {y} = (gibbs P.horMeasurer.bath internal).prob y) →
        ∀ x, internal (G x).2 = internal x.2) ∧
      0 < ε ∧ Continuous v ∧
      ∀ y : Word P × ℝ → ℕ → resolvedVelocities (cutoff P),
        (∀ t, Measurable fun i => ‖y i t‖) →
        (∀ᵐ i ∂source P, ∀ t, dist (y i t) ((recorded P).1.eval
          (v (dilation^[t] (initialRay (P := P) b i)))) < ε) →
        ∃ T : Word P × ℝ → ℕ, Measurable T ∧
          (∫⁻ i, ((T i + 2 : ℕ) : ℝ≥0∞) ∂source P) ∈
            Set.Icc (ENNReal.ofReal 3) (ENNReal.ofReal (15/4)) ∧
          let write := fun i => (repack P).marginalStep
            (readout ‖y i (T i + 1)‖, (0 : Word P))
          (∀ w : Word P, (source P {i | (write i).2 = w}).toReal = (repack P).pA.prob w) ∧
          ∀ᵐ i ∂source P, fires a ε (fun s => ‖y i s‖) (T i) ∧
            (∀ s < T i, ¬ fires a ε (fun j => ‖y i j‖) s) ∧
            Deadline i.2 (T i) ∧
            write i = (i.1,i.1) ∧ (m : ℝ) / n ≤ ν.real {z | ∀ t : ℕ, 1 ≤ t → t ≤ n →
              display (G^[t] (((write i).2,seed),z)).1.2 = some i.1} := by
  obtain ⟨seed,display,G,start,fix,inv,good⟩ := (retained_iff ν P hm).mpr div
  obtain ⟨a,ε,b,v,readout,he,cv,works⟩ := adaptive_mean P
  refine ⟨seed,display,G,a,ε,b,v,readout,start,fix,inv,?_,he,cv,?_⟩
  · intro nonempty internal law x
    have eq := atom_preserved ν G inv x
    rw [law,law] at eq
    let bath := P.horMeasurer.bath
    change Real.exp (-internal (G x).2 / bath.kT) / partition bath internal =
      Real.exp (-internal x.2 / bath.kT) / partition bath internal at eq
    rw [div_left_inj₀ (partition_pos _ _).ne',Real.exp_eq_exp,
      div_left_inj₀ bath.kT_pos.ne',neg_inj] at eq
    exact eq
  intro y meas noise
  obtain ⟨T,mt,ok,mean⟩ := works y meas noise
  refine ⟨T,mt,mean,?_⟩
  intro write
  constructor
  · intro w
    have eq : {i | (write i).2 = w} =ᵐ[source P] {i | i.1 = w} := by
      filter_upwards [ok] with i hi
      have hw : write i = (i.1,i.1) := hi.2.2.2
      rw [hw]
      rfl
    rw [measure_congr eq]
    exact word_law P w
  filter_upwards [ok] with i hi
  refine ⟨hi.1,hi.2.1,hi.2.2.1,?_⟩
  rw [show write i = (i.1,i.1) from hi.2.2.2]
  exact ⟨rfl,good i.1⟩

#print axioms adaptive_display

open RegistrationCore

omit [SFinite ν] [Fintype B] in
def bathLaw : ProbDist Y where
  prob y := ν.real {y}
  nonneg _ := measureReal_nonneg
  sum_eq_one := by rw [sum_measureReal_singleton,Finset.coe_univ,probReal_univ]

variable [DecidableEq B] [DecidableEq C] [DecidableEq Y]

omit [SFinite ν] [MeasurableSpace B] [MeasurableSingletonClass B] in
/-- Restore the control and visible register to blank and return the
finite bath to its original law, independent of the retained reading.
The thermodynamic process uses the horizon bath as an external reservoir.
The source and initial finite bath are sampled independently. -/
theorem recovery_budget (seed : B) (G : Equiv.Perm ((Word P × B) × Y))
    (t : ℕ) (read : Word P → C) (Q : ℝ) :
    let q : ProbDist (Word P) := (repack P).pA
    let record := pushDist read q
    let start := pushDist (fun x : Word P × Y =>
      (read x.1,G^[t] ((x.1,seed),x.2))) (q.prod (bathLaw ν))
    let finish := record.prod ((ProbDist.pointMass ((0 : Word P),seed)).prod (bathLaw ν))
    (∃ proc : ThermodynamicProcess (Ω := C × (Word P × B) × Y) P.horMeasurer.bath,
      proc.initial = start ∧ proc.final = finish ∧ proc.heat ≤ Q) ↔
      (repack P).stepRun.totalHeat - P.horMeasurer.bath.kT * shannonEntropy record ≤ Q := by
  intro q record start finish
  have inj : Function.Injective (fun x : Word P × Y =>
      (read x.1,G^[t] ((x.1,seed),x.2))) := by
    intro x y h
    have eq := (G.injective.iterate t) (congrArg Prod.snd h)
    exact congrArg (fun z : (Word P × B) × Y => (z.1.1,z.2)) eq
  have run : shannonEntropy start = shannonEntropy (q.prod (bathLaw ν)) :=
    (shannonEntropy_push_eq_iff_injOn _ _).mpr inj.injOn
  have hq : shannonEntropy q = P.flowChannels * Real.log 2 := by
    change shannonEntropy (ProbDist.uniform : ProbDist (Fin (2 ^ P.flowChannels))) = _
    rw [shannonEntropy_uniform_fin, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have cost : P.horMeasurer.bath.kT * (shannonEntropy start - shannonEntropy finish) =
      (repack P).stepRun.totalHeat - P.horMeasurer.bath.kT * shannonEntropy record := by
    rw [run,shannonEntropy_prod,hq,show (repack P).stepRun.totalHeat =
      price P.horMeasurer * P.flowChannels from cycle_price _ _,price]
    unfold finish
    rw [shannonEntropy_prod,shannonEntropy_prod,shannonEntropy_pointMass]
    ring
  rw [← cost]
  constructor
  · rintro ⟨proc,h₁,h₂,paid⟩
    rw [← h₁,← h₂]
    exact (heat_ge_of_second_law proc).trans paid
  · intro paid
    exact ⟨⟨_,_,_,second_law_of_heat_ge_entropy_drop _ _ le_rfl⟩,rfl,rfl,paid⟩

#print axioms recovery_budget

omit [SFinite ν] [Fintype C] [DecidableEq B] [DecidableEq C] [DecidableEq Y] in
/-- Returning each bath seed exactly by reversible operations requires
enough side information to distinguish every word. With that information,
first undo the display and then clear the known control by a swap. -/
theorem reversible_recovery_iff (seed : B) (G : Equiv.Perm ((Word P × B) × Y))
    (inv : MeasurePreserving G (Measure.count.prod ν) (Measure.count.prod ν))
    (t : ℕ) (read : Word P → C) :
    (∃ R : C → Equiv.Perm ((Word P × B) × Y),
      (∀ c, MeasurePreserving (R c) (Measure.count.prod ν) (Measure.count.prod ν)) ∧
      ∀ w y, R (read w) (G^[t] ((w,seed),y)) = (((0 : Word P),seed),y)) ↔
      Function.Injective read := by
  classical
  constructor
  · rintro ⟨R,_,ok⟩ u v eq
    obtain ⟨y,_⟩ := (Filter.Eventually.of_forall (f := ae ν) (fun _ => trivial)).exists
    have hu := ok u y
    rw [eq] at hu
    have h := (G.injective.iterate t) ((R _).injective (hu.trans (ok v y).symm))
    exact congrArg (fun z : (Word P × B) × Y => z.1.1) h
  · intro inj
    let U := (G ^ t).symm
    let swap := fun c => Equiv.swap (Function.invFun read c,seed) ((0 : Word P),seed)
    refine ⟨fun c => U.trans ((swap c).prodCongr (Equiv.refl Y)),?_,?_⟩
    · have h : MeasurePreserving (G ^ t) (Measure.count.prod ν) (Measure.count.prod ν) := by
        rw [Equiv.Perm.coe_pow]
        exact inv.iterate t
      have back : MeasurePreserving U (Measure.count.prod ν) (Measure.count.prod ν) := by
        apply preserves_atoms
        intro x
        have eq := atom_preserved ν _ h (U x)
        rw [show (G ^ t) (U x) = x from (G ^ t).apply_symm_apply x] at eq
        exact eq.symm
      exact fun c => ((perm_count (swap c)).prod (MeasurePreserving.id ν)).comp back
    intro w y
    rw [← Equiv.Perm.coe_pow]
    simp [U,swap,Function.leftInverse_invFun inj w]

#print axioms reversible_recovery_iff

section FiniteReservoir

/-- Assign distinct outputs subject to a separate energy ceiling for
each input. The admissible sets are nested, so counting suffices. -/
private theorem fit_levels {I Z : Type} [Fintype Z] [Nonempty Z]
    (limit : I → ℝ) (level : Z → ℝ) (s : Finset I) :
    (∃ g : I → Z, Set.InjOn g ↑s ∧ ∀ i ∈ s, level (g i) ≤ limit i) ↔
      ∀ a : ℝ, (s.filter fun i => limit i ≤ a).card ≤
        (Finset.univ.filter fun z => level z ≤ a).card := by
  classical
  constructor
  · rintro ⟨g,inj,ok⟩ a
    refine Finset.card_le_card_of_injOn g ?_ (inj.mono (Finset.filter_subset _ _))
    intro i hi
    obtain ⟨mem,le⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(ok i mem).trans le⟩
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro bound
    rcases s.eq_empty_or_nonempty with h|h
    · subst s
      exact ⟨fun _ => Classical.arbitrary Z,by simp,by simp⟩
    obtain ⟨i,hi,top⟩ := Finset.exists_max_image s limit h
    obtain ⟨g,inj,ok⟩ := ih (s.erase i) (Finset.erase_ssubset hi) (fun a =>
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _))).trans
        (bound a))
    have cap := bound (limit i)
    rw [Finset.filter_true_of_mem top] at cap
    obtain ⟨z,hz,free⟩ := Finset.exists_mem_notMem_of_card_lt_card
      ((Finset.card_image_le (f := g)).trans_lt ((Finset.card_erase_lt_of_mem hi).trans_le cap))
    have away (x : I) (hx : x ∈ s) (ne : x ≠ i) : g x ≠ z :=
      fun eq => free (Finset.mem_image.mpr ⟨x,Finset.mem_erase.mpr ⟨ne,hx⟩,eq⟩)
    refine ⟨Function.update g i z,?_,?_⟩
    · intro x hx y hy eq
      by_cases xi : x = i
      · subst x
        by_contra ne
        exact away y hy (Ne.symm ne) (by simpa [Function.update,Ne.symm ne] using eq.symm)
      by_cases yi : y = i
      · subst y
        exact (away x hx xi (by simpa [Function.update,xi] using eq)).elim
      exact inj (Finset.mem_erase.mpr ⟨xi,hx⟩) (Finset.mem_erase.mpr ⟨yi,hy⟩)
        (by simpa [Function.update,xi,yi] using eq)
    · intro x hx
      by_cases xi : x = i
      · subst x
        simpa using (Finset.mem_filter.mp hz).2
      rw [Function.update_of_ne xi]
      exact ok _ (Finset.mem_erase.mpr ⟨xi,hx⟩)


variable {D L K Z : Type} [Fintype L] [Nonempty L] [Fintype Z] [Nonempty Z]

/-- An extra finite reservoir can change on recovery. For each reading,
S specifies the word and reservoir inputs on which recovery is required
for every original display seed. W bounds reservoir energy gain on these
inputs only. External work is allowed and failure outputs are unrestricted. -/
theorem reservoir_recovery_iff (seed : D) (G : Equiv.Perm ((Word P × D) × L))
    (t : ℕ) (read : Word P → K) (S : K → Finset (Word P × Z))
    (valid : ∀ c, ∀ x ∈ S c, read x.1 = c) (level : Z → ℝ) (W : ℝ) :
    (∃ R : K → Equiv.Perm (((Word P × D) × L) × Z),
      ∀ c, ∀ x ∈ S c, ∀ y : L,
        let out := R (read x.1) (G^[t] ((x.1,seed),y),x.2)
        out.1 = (((0 : Word P),seed),y) ∧ level out.2 ≤ level x.2 + W) ↔
      ∀ c, ∀ a : ℝ, ((S c).filter fun x => level x.2 + W ≤ a).card ≤
        (Finset.univ.filter fun z => level z ≤ a).card := by
  classical
  let limit := fun x : Word P × Z => level x.2 + W
  let src := fun (x : Word P × Z) (y : L) => (G^[t] ((x.1,seed),y),x.2)
  have unique {x x' : Word P × Z} {y y' : L} (h : src x y = src x' y') :
      x = x' ∧ y = y' := by
    have eq := (G.injective.iterate t) (congrArg Prod.fst h)
    exact ⟨Prod.ext (congrArg (fun z : (Word P × D) × L => z.1.1) eq)
      (congrArg (@Prod.snd ((Word P × D) × L) Z) h),congrArg Prod.snd eq⟩
  constructor
  · rintro ⟨R,ok⟩ c
    let y := Classical.arbitrary L
    have success (x) (hx : x ∈ S c) :
        (R c (src x y)).1 = (((0 : Word P),seed),y) ∧
        level (R c (src x y)).2 ≤ limit x := by
      have h := ok c x hx y
      rw [valid c x hx] at h
      exact h
    refine (fit_levels limit level (S c)).mp ⟨fun x => (R c (src x y)).2,?_,
      fun x hx => (success x hx).2⟩
    intro x hx z hz eq
    exact (unique ((R c).injective (Prod.ext
      ((success x hx).1.trans (success z hz).1.symm) eq))).1
  · intro bound
    have build (c : K) : ∃ U : Equiv.Perm (((Word P × D) × L) × Z),
        ∀ x ∈ S c, ∀ y, (U (src x y)).1 = (((0 : Word P),seed),y) ∧
          level (U (src x y)).2 ≤ limit x := by
      obtain ⟨g,inj,le⟩ := (fit_levels limit level (S c)).mpr (bound c)
      let input := fun p : ↥(S c) × L => src p.1.val p.2
      let target := fun p : ↥(S c) × L => ((((0 : Word P),seed),p.2),g p.1.val)
      have hi : Function.Injective input := fun _ _ h =>
        Prod.ext (Subtype.ext (unique h).1) (unique h).2
      have ht : Function.Injective target := by
        intro p q h
        exact Prod.ext (Subtype.ext (inj p.1.property q.1.property (congrArg Prod.snd h)))
          (congrArg (fun z : ((Word P × D) × L) × Z => z.1.2) h)
      obtain ⟨U,hu⟩ := Equiv.Perm.exists_extending_pair input target hi ht
      refine ⟨U,fun x hx y => ?_⟩
      rw [show U (src x y) = target (⟨x,hx⟩,y) from hu (⟨x,hx⟩,y)]
      exact ⟨rfl,le x hx⟩
    choose R ok using build
    refine ⟨R,fun c x hx y => ?_⟩
    rw [valid c x hx]
    exact ok c x hx y

#print axioms reservoir_recovery_iff


/-- For a uniform word and an independent Gibbs reservoir, the probability
of the certified inputs is bounded by the fraction of retained readings
times the Boltzmann factor for the allowed gain. S need not be maximal. -/
theorem reservoir_success_bound [DecidableEq K]
    (seed : D) (G : Equiv.Perm ((Word P × D) × L))
    (t : ℕ) (read : Word P → K) (S : K → Finset (Word P × Z))
    (valid : ∀ c, ∀ x ∈ S c, read x.1 = c) (level : Z → ℝ) (W : ℝ)
    (R : K → Equiv.Perm (((Word P × D) × L) × Z))
    (ok : ∀ c, ∀ x ∈ S c, ∀ y : L,
        let out := R (read x.1) (G^[t] ((x.1,seed),y),x.2)
        out.1 = (((0 : Word P),seed),y) ∧ level out.2 ≤ level x.2 + W) :
    let M := P.horMeasurer.bath
    (∑ c ∈ written read, ∑ x ∈ S c, (gibbs M level).prob x.2) / (2 : ℝ) ^ P.flowChannels ≤
      registrations read * Real.exp (W / M.kT) / (2 : ℝ) ^ P.flowChannels := by
  classical
  intro M
  have bound := (reservoir_recovery_iff P seed G t read S valid level W).mp ⟨R,ok⟩
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [registrations,← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun c _ => ?_
  obtain ⟨g,inj,le⟩ := (fit_levels (fun x : Word P × Z => level x.2 + W)
    level (S c)).mpr (bound c)
  have mass : ∑ x ∈ S c, (gibbs M level).prob (g x) ≤ 1 := by
    rw [← Finset.sum_image inj, ← (gibbs M level).sum_eq_one]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun z _ _ => (gibbs M level).nonneg z)
  refine le_trans ?_ (mul_le_of_le_one_right (Real.exp_pos (W / M.kT)).le mass)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx => ?_
  change boltzmann M level x.2 / partition M level ≤
    Real.exp (W / M.kT) * (boltzmann M level (g x) / partition M level)
  rw [← mul_div_assoc,div_le_div_iff_of_pos_right (partition_pos _ _)]
  unfold boltzmann
  rw [← Real.exp_add,Real.exp_le_exp,← add_div,div_le_div_iff_of_pos_right M.kT_pos]
  linarith [le x hx]

#print axioms reservoir_success_bound

private theorem extend_energy {I X : Type} [Finite I]
    (H : X → ℝ) (src dst : I → X) (hi : Function.Injective src)
    (ho : Function.Injective dst) (same : ∀ i, H (dst i) = H (src i)) :
    ∃ U : Equiv.Perm X, (∀ x, H (U x) = H x) ∧ ∀ i, U (src i) = dst i := by
  classical
  have build (a : ℝ) : ∃ U : Equiv.Perm {x // H x = a},
      ∀ i (h : H (src i) = a), U ⟨src i,h⟩ = ⟨dst i,(same i).trans h⟩ := by
    let s : {i // H (src i) = a} → {x // H x = a} := fun i => ⟨src i.val,i.property⟩
    let d : {i // H (src i) = a} → {x // H x = a} :=
      fun i => ⟨dst i.val,(same i.val).trans i.property⟩
    obtain ⟨U,h⟩ := Equiv.Perm.exists_extending_pair s d
      (fun _ _ eq => Subtype.ext (hi (congrArg Subtype.val eq)))
      (fun _ _ eq => Subtype.ext (ho (congrArg Subtype.val eq)))
    exact ⟨U,fun i hi' => h ⟨i,hi'⟩⟩
  choose U ok using build
  let e := Equiv.sigmaFiberEquiv H
  exact ⟨e.symm.trans ((Equiv.sigmaCongrRight U).trans e),
    fun x => (U (H x) ⟨x,rfl⟩).property,fun i => congrArg Subtype.val (ok _ i rfl)⟩

private theorem level_embedding {I J : Type} [Finite I] [Finite J]
    (f : I → ℝ) (g : J → ℝ)
    (room : ∀ a, Nat.card {i // f i = a} ≤ Nat.card {j // g j = a}) :
    ∃ h : I → J, Function.Injective h ∧ ∀ i, g (h i) = f i := by
  classical
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  let enc (a : ℝ) : {i // f i = a} ↪ {j // g j = a} :=
    Classical.choice (Function.Embedding.nonempty_of_card_le
      (by simpa only [Nat.card_eq_fintype_card] using room a))
  let h := fun i => (enc (f i) ⟨i,rfl⟩).val
  have law (i) : g (h i) = f i := (enc _ _).property
  refine ⟨h,?_,law⟩
  intro i j eq
  have same := (law i).symm.trans ((congrArg g eq).trans (law j))
  have changeLevel (a : ℝ) (ha : f i = a) : h i = (enc a ⟨i,ha⟩).val := by
    subst a
    rfl
  rw [changeLevel _ same] at eq
  exact congrArg Subtype.val ((enc (f j)).injective
    (show enc (f j) ⟨i,same⟩ = enc (f j) ⟨j,rfl⟩ from Subtype.ext eq))


variable {M : Type}

omit [Nonempty Z] in
/-- The store starts ready and must finish in A on successful inputs.
Both the display and recovery conserve energy. The control and visible
states have equal energy, while the original hidden seed can carry energy.
Counting outputs at each total energy includes distinct store states
even if their charges coincide. A singleton A enforces exact return
when its only member is ready. -/
theorem stored_recovery_iff (seed : D) (G : Equiv.Perm ((Word P × D) × L))
    (internal : L → ℝ) (keep : ∀ x, internal (G x).2 = internal x.2)
    (t : ℕ) (read : Word P → K) (S : K → Finset (Word P × Z))
    (valid : ∀ c, ∀ x ∈ S c, read x.1 = c)
    (level : Z → ℝ) (charge : M → ℝ) (ready : M) (A : Finset M) :
    let H := fun x : ((Word P × D) × L) × Z × M =>
      internal x.1.2 + (level x.2.1 + charge x.2.2)
    (∃ R : K → Equiv.Perm (((Word P × D) × L) × Z × M),
      (∀ c x, H (R c x) = H x) ∧
      ∀ c, ∀ x ∈ S c, ∀ y : L,
        let out := R (read x.1) (G^[t] ((x.1,seed),y),x.2,ready)
        out.1 = (((0 : Word P),seed),y) ∧ out.2.2 ∈ A) ↔
      ∀ c, ∀ a : ℝ,
        Nat.card {x : ↥(S c) // level x.val.2 + charge ready = a} ≤
        Nat.card {z : Z × ↥A // level z.1 + charge z.2.val = a} := by
  classical
  intro H
  let src := fun (x : Word P × Z) (y : L) => (G^[t] ((x.1,seed),y),x.2,ready)
  have unique {x x' : Word P × Z} {y y' : L} (h : src x y = src x' y') :
      x = x' ∧ y = y' := by
    have eq := (G.injective.iterate t) (congrArg Prod.fst h)
    exact ⟨Prod.ext (congrArg (fun z : (Word P × D) × L => z.1.1) eq)
      (congrArg (fun z : ((Word P × D) × L) × Z × M => z.2.1) h),congrArg Prod.snd eq⟩
  have stable (x) : internal (G^[t] x).2 = internal x.2 := by
    clear unique src
    induction t with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',keep,ih]
  have cost (x y) : H (src x y) = internal y + (level x.2 + charge ready) := by
    simp only [H,src,stable]
  constructor
  · rintro ⟨R,law,ok⟩ c a
    let y := Classical.arbitrary L
    let out := fun x : ↥(S c) => R c (src x.val y)
    have hit (x : ↥(S c)) : (out x).1 = (((0 : Word P),seed),y) ∧ (out x).2.2 ∈ A := by
      have h := ok c x.val x.property y
      rw [valid c x.val x.property] at h
      exact h
    have eq (x : ↥(S c)) :
        level (out x).2.1 + charge (out x).2.2 = level x.val.2 + charge ready := by
      have h : H (out x) = internal y + (level x.val.2 + charge ready) :=
        (law c _).trans (cost x.val y)
      unfold H at h
      rw [(hit x).1] at h
      exact add_left_cancel h
    let send : {x : ↥(S c) // level x.val.2 + charge ready = a} →
        {z : Z × ↥A // level z.1 + charge z.2.val = a} :=
      fun x => ⟨((out x.val).2.1,⟨(out x.val).2.2,(hit x.val).2⟩),
        (eq x.val).trans x.property⟩
    apply Nat.card_le_card_of_injective send
    intro x w h
    have same : out x.val = out w.val :=
      Prod.ext ((hit x.val).1.trans (hit w.val).1.symm)
        (congrArg (fun z => (z.val.1,z.val.2.val)) h)
    exact Subtype.ext (Subtype.ext (unique ((R c).injective same)).1)
  · intro room
    have build (c : K) : ∃ U : Equiv.Perm (((Word P × D) × L) × Z × M),
        (∀ x, H (U x) = H x) ∧ ∀ x ∈ S c, ∀ y,
          (U (src x y)).1 = (((0 : Word P),seed),y) ∧ (U (src x y)).2.2 ∈ A := by
      obtain ⟨g,inj,le⟩ := level_embedding (fun x : ↥(S c) => level x.val.2 + charge ready)
        (fun z : Z × ↥A => level z.1 + charge z.2.val) (room c)
      let input := fun p : ↥(S c) × L => src p.1.val p.2
      let target := fun p : ↥(S c) × L =>
        ((((0 : Word P),seed),p.2),(g p.1).1,(g p.1).2.val)
      have hi : Function.Injective input := fun _ _ h =>
        Prod.ext (Subtype.ext (unique h).1) (unique h).2
      have ht : Function.Injective target := by
        intro p q h
        have pair := congrArg Prod.snd h
        exact Prod.ext (inj (Prod.ext (congrArg (@Prod.fst Z M) pair)
          (Subtype.ext (congrArg (@Prod.snd Z M) pair))))
          (congrArg (fun z : ((Word P × D) × L) × Z × M => z.1.2) h)
      have same (p) : H (target p) = H (input p) := by
        unfold input
        rw [cost]
        exact congrArg (internal p.2 + ·) (le p.1)
      obtain ⟨U,law,hu⟩ := extend_energy H input target hi ht same
      refine ⟨U,law,fun x hx y => ?_⟩
      rw [show U (src x y) = target (⟨x,hx⟩,y) from hu (⟨x,hx⟩,y)]
      exact ⟨rfl,(g _).2.property⟩
    choose R law ok using build
    refine ⟨R,law,fun c x hx y => ?_⟩
    rw [valid c x hx]
    exact ok c x hx y

#print axioms stored_recovery_iff
end FiniteReservoir

section AverageRecovery

open GibbsClausius

variable {X J Z M : Type} [Fintype X] [Fintype Z] [Nonempty Z] [Fintype M] [DecidableEq M]

/-- Arrange the retained reading, device and store on one side of the
cut, with the extra reservoir on the other. -/
def recoveryStep (R : J → Equiv.Perm (X × Z × M)) :
    Equiv.Perm (((J × X) × M) × Z) where
  toFun x :=
    let y := R x.1.1.1 (x.1.1.2,x.2,x.1.2)
    (((x.1.1.1,y.1),y.2.2),y.2.1)
  invFun x :=
    let y := (R x.1.1.1).symm (x.1.1.2,x.2,x.1.2)
    (((x.1.1.1,y.1),y.2.2),y.2.1)
  left_inv x := by simp
  right_inv x := by simp

def reservoirLoss (bath : ThermalBath) (level : Z → ℝ) (q : ProbDist (X × Z)) :=
  bath.kT * (FeedbackBound.mutualInfo q +
    FeedbackBound.klDiv (sndMarginal q) (gibbs bath level))

theorem reservoir_loss (bath : ThermalBath) (level : Z → ℝ) (q : ProbDist (X × Z)) :
    0 ≤ reservoirLoss bath level q ∧
    (reservoirLoss bath level q = 0 ↔ q = (fstMarginal q).prod (gibbs bath level)) := by
  let g := gibbs bath level
  have ac : ∀ z, g.prob z = 0 → (sndMarginal q).prob z = 0 :=
    fun z h => ((gibbs_prob_pos _ _ z).ne' h).elim
  have mi := FeedbackBound.mutualInfo_nonneg q
  have kl := FeedbackBound.klDiv_nonneg ac
  unfold reservoirLoss
  refine ⟨mul_nonneg bath.kT_pos.le (add_nonneg mi kl),?_⟩
  rw [mul_eq_zero,or_iff_right bath.kT_pos.ne']
  change FeedbackBound.mutualInfo q + FeedbackBound.klDiv (sndMarginal q) g = 0 ↔
    q = (fstMarginal q).prod g
  constructor
  · intro zero
    have ind := (FeedbackBound.mutualInfo_eq_zero_iff q).mp (by linarith)
    have eq := (FeedbackBound.klDiv_eq_zero_iff ac).mp (by linarith)
    exact ind.trans (by rw [eq])
  · intro ind
    have eq : sndMarginal q = g := by rw [ind,sndMarginal_prod]
    have zero := (FeedbackBound.mutualInfo_eq_zero_iff q).mpr (by rw [eq]; exact ind)
    rw [zero,(FeedbackBound.klDiv_eq_zero_iff ac).mpr eq,add_zero]

private theorem finish_cost (bath : ThermalBath) (p q : ProbDist X) (gain Q : ℝ) :
    (∃ proc : ThermodynamicProcess (Ω := X) bath,
      proc.initial = p ∧ proc.final = q ∧ gain + proc.heat ≤ Q) ↔
    gain + bath.kT * (shannonEntropy p - shannonEntropy q) ≤ Q := by
  constructor
  · rintro ⟨proc,rfl,rfl,paid⟩
    exact (add_le_add_right (heat_ge_of_second_law proc) _).trans paid
  · intro paid
    exact ⟨⟨_,_,_,second_law_of_heat_ge_entropy_drop _ _ le_rfl⟩,rfl,rfl,paid⟩

private theorem completion_cost (p target : ProbDist X) (ready : M)
    (level : Z → ℝ) (U : Equiv.Perm ((X × M) × Z)) (Q : ℝ) :
    let start := p.prod (ProbDist.pointMass ready)
    let q := (start.prod (gibbs H.bath level)).mapEquiv U
    let gain := stateEnergy (sndMarginal q) level - stateEnergy (gibbs H.bath level) level
    (∃ proc : ThermodynamicProcess (Ω := X × M) H.bath,
      proc.initial = fstMarginal q ∧ proc.final = target.prod (ProbDist.pointMass ready) ∧
      gain + proc.heat ≤ Q) ↔
    (∃ proc : ThermodynamicProcess (Ω := X) H.bath, proc.initial = p ∧ proc.final = target ∧
      proc.heat ≤ Q - reservoirLoss H.bath level q) := by
  intro start q gain
  have eq : gain = H.bath.kT * (shannonEntropy start - shannonEntropy (fstMarginal q)) +
      reservoirLoss H.bath level q := by
    change transferred H start level U = _
    rw [balance]
    change H.bath.kT * (shannonEntropy start - shannonEntropy (fstMarginal q) +
      FeedbackBound.mutualInfo q + FeedbackBound.klDiv (sndMarginal q) (gibbs H.bath level)) = _
    unfold reservoirLoss
    ring
  have bare := finish_cost H.bath p target 0 (Q - reservoirLoss H.bath level q)
  simp only [zero_add] at bare
  rw [finish_cost,bare,eq,le_sub_iff_add_le]
  unfold start
  rw [shannonEntropy_prod,shannonEntropy_prod,shannonEntropy_pointMass]
  ring_nf


omit [SFinite ν] [MeasurableSpace B] [MeasurableSingletonClass B] in
/-- Average over every attempt, including failures. After the reversible
step the extra reservoir is inaccessible. The final process restores the
control, display, original seed law and store in the second-law model.
The retained reading has its original law at the endpoint. -/
theorem average_recovery (seed : B) (G : Equiv.Perm ((Word P × B) × Y))
    (t : ℕ) (read : Word P → C) (ready : M) (level : Z → ℝ)
    (R : C → Equiv.Perm (((Word P × B) × Y) × Z × M)) (Q : ℝ) :
    let bath := P.horMeasurer.bath
    let words : ProbDist (Word P) := (repack P).pA
    let record := pushDist read words
    let start := pushDist (fun x : Word P × Y =>
      (read x.1,G^[t] ((x.1,seed),x.2))) (words.prod (bathLaw ν))
    let finish := record.prod ((ProbDist.pointMass ((0 : Word P),seed)).prod (bathLaw ν))
    let q := ((start.prod (ProbDist.pointMass ready)).prod (gibbs bath level)).mapEquiv
      (recoveryStep R)
    let gain := stateEnergy (sndMarginal q) level - stateEnergy (gibbs bath level) level
    (∃ proc : ThermodynamicProcess (Ω := (C × (Word P × B) × Y) × M) bath,
      proc.initial = fstMarginal q ∧ proc.final = finish.prod (ProbDist.pointMass ready) ∧
      gain + proc.heat ≤ Q) ↔
      (repack P).stepRun.totalHeat - bath.kT * shannonEntropy record +
        reservoirLoss bath level q ≤ Q := by
  intro bath words record start finish q gain
  refine (completion_cost P.horMeasurer start finish ready level (recoveryStep R) Q).trans ?_
  exact (recovery_budget ν P seed G t read (Q - reservoirLoss bath level q)).trans
    le_sub_iff_add_le

#print axioms average_recovery
#print axioms reservoir_loss

omit [Nonempty Z] in
private theorem mean_split (q : ProbDist (X × Z)) (localE : X → ℝ) (level : Z → ℝ) :
    stateEnergy q (fun x => localE x.1 + level x.2) =
      stateEnergy (fstMarginal q) localE + stateEnergy (sndMarginal q) level := by
  simp only [stateEnergy,fstMarginal,sndMarginal,Finset.sum_mul,Fintype.sum_prod_type,
    mul_add,Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := Finset.univ (α := Z)) (t := Finset.univ (α := X))]

omit [DecidableEq M] [Nonempty Z] in
/-- Check the mean reservoir gain from the other side of the cut.
The internal seed energy can change on failures, so it must be counted
along with the store. No conditioning on a successful reset is used. -/
theorem recovery_energy [Fintype J] (p : ProbDist ((J × X) × M)) (g : ProbDist Z)
    (internal : X → ℝ) (level : Z → ℝ) (charge : M → ℝ)
    (R : J → Equiv.Perm (X × Z × M))
    (law : ∀ c x, internal (R c x).1 + (level (R c x).2.1 + charge (R c x).2.2) =
      internal x.1 + (level x.2.1 + charge x.2.2)) :
    let q := (p.prod g).mapEquiv (recoveryStep R)
    let localE := fun x : (J × X) × M => internal x.1.2 + charge x.2
    stateEnergy (sndMarginal q) level - stateEnergy g level =
      stateEnergy p localE - stateEnergy (fstMarginal q) localE := by
  intro q localE
  let total := fun x : ((J × X) × M) × Z => localE x.1 + level x.2
  have stable (x) : total (recoveryStep R x) = total x := by
    rcases x with ⟨⟨⟨c,b⟩,s⟩,z⟩
    simp only [total,localE,recoveryStep,Equiv.coe_fn_mk]
    simpa only [add_assoc,add_comm,add_left_comm] using law c (b,z,s)
  have eq : stateEnergy q total = stateEnergy (p.prod g) total := by
    unfold stateEnergy
    rw [← Equiv.sum_comp (recoveryStep R) (fun x => q.prob x * total x)]
    exact Finset.sum_congr rfl fun x _ => by simp [q,ProbDist.mapEquiv,stable]
  unfold total at eq
  rw [mean_split,mean_split,fstMarginal_prod,sndMarginal_prod] at eq
  linarith

#print axioms recovery_energy

omit [SFinite ν] [MeasurableSpace B] [MeasurableSingletonClass B] in
/-- Use the balanced horizon flux as the combined heat budget. The
correlation and distribution terms count against the same area change.
Identifying this budget with exported heat remains a physical assumption. -/
theorem recovery_area (seed : B) (G : Equiv.Perm ((Word P × B) × Y))
    (t : ℕ) (read : Word P → C) (ready : M) (level : Z → ℝ)
    (R : C → Equiv.Perm (((Word P × B) × Y) × Z × M)) (k : Fin P.horDim → ℝ) (hk : IsNull k) :
    let bath := P.horMeasurer.bath
    let words : ProbDist (Word P) := (repack P).pA
    let record := pushDist read words
    let start := pushDist (fun x : Word P × Y =>
      (read x.1,G^[t] ((x.1,seed),x.2))) (words.prod (bathLaw ν))
    let finish := record.prod ((ProbDist.pointMass ((0 : Word P),seed)).prod (bathLaw ν))
    let q := ((start.prod (ProbDist.pointMass ready)).prod (gibbs bath level)).mapEquiv
      (recoveryStep R)
    let gain := stateEnergy (sndMarginal q) level - stateEnergy (gibbs bath level) level
    (∃ proc : ThermodynamicProcess (Ω := (C × (Word P × B) × Y) × M) bath,
      proc.initial = fstMarginal q ∧ proc.final = finish.prod (ProbDist.pointMass ready) ∧
      gain + proc.heat ≤ P.horMeasurer.deltaQ k) ↔
      P.flowChannels * Real.log 2 - shannonEntropy record +
        (FeedbackBound.mutualInfo q + FeedbackBound.klDiv (sndMarginal q) (gibbs bath level)) ≤
        P.horMeasurer.η * P.horMeasurer.deltaA k := by
  intro bath words record start finish q gain
  refine (average_recovery ν P seed G t read ready level R (P.horMeasurer.deltaQ k)).trans ?_
  rw [show (repack P).stepRun.totalHeat = price P.horMeasurer * P.flowChannels
    from cycle_price _ _,price,reservoirLoss,bath_kT,P.horBalanced k hk]
  conv_rhs => rw [← mul_le_mul_iff_right₀ (temperature_pos P.horMeasurer)]
  ring_nf
  rfl

#print axioms recovery_area

section BoundaryTransport
open Matrix
variable {I : Type} [Fintype I] (out : I → ℝ) (u : I → Fin d → ℝ)

/-- Integrated boundary stress for signed energy packets with prescribed
covectors. The boost and pencil factor is on the measurer side. -/
def packetStress : Matrix (Fin d) (Fin d) ℝ :=
  ∑ i, out i • vecMulVec (u i) (u i)

private theorem packet_eval (k : Fin d → ℝ) :
    k ⬝ᵥ (packetStress out u *ᵥ k) = ∑ i, out i * (u i ⬝ᵥ k) ^ 2 := by
  rw [packetStress,Matrix.sum_mulVec,dotProduct_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have eq : vecMulVec (u i) (u i) *ᵥ k = (u i ⬝ᵥ k) • u i := by
    rw [vecMulVec_mulVec]
    ext j
    change u i j * (u i ⬝ᵥ k) = (u i ⬝ᵥ k) * u i j
    exact mul_comm _ _
  rw [Matrix.smul_mulVec,eq,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    dotProduct_comm k (u i),sq]

/-- Matching the independently specified boundary packets on all null
directions determines integrated stress up to a single metric term. -/
theorem packet_stress_iff (hd : 3 ≤ d) :
    (∀ k, IsNull k → H.deltaQ k = ∑ i, out i * (u i ⬝ᵥ k) ^ 2) ↔
      ∃! r : ℝ, ((H.c / H.ℓ) * H.pencil) • H.T - packetStress out u =
        r • minkowskiMatrix d := by
  have eval (k) (hk : IsNull k) :
      k ⬝ᵥ ((((H.c / H.ℓ) * H.pencil) • H.T - packetStress out u) *ᵥ k) =
        H.deltaQ k - ∑ i, out i * (u i ⬝ᵥ k) ^ 2 := by
    rw [Matrix.sub_mulVec,dotProduct_sub,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,
      packet_eval,H.heat_flux k hk]
  constructor
  · intro h
    have sym : (packetStress out u).IsSymm := by
      ext i j
      simp only [transpose_apply,packetStress,Matrix.sum_apply,Matrix.smul_apply,vecMulVec_apply]
      exact Finset.sum_congr rfl fun a _ => congrArg (out a • ·) (mul_comm _ _)
    apply symm_eq_smul_minkowski_of_null_vanish hd _ ((H.T_symm.smul _).sub sym)
    intro k hk
    rw [eval k hk,h k hk,sub_self]
  · rintro ⟨r,eq,_⟩ k hk
    apply sub_eq_zero.mp
    rw [← eval k hk,eq,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,
      show k ⬝ᵥ (minkowskiMatrix d *ᵥ k) = 0 from hk.1,mul_zero]


variable [DecidableEq I]

/-- Local signed energy balance. Internal transfers are counted at both
endpoints. The two sources may coincide. The residual includes storage
in the network and energy leaving by other routes. -/
def Routes (wire : I → I → ℝ) (residual : I → ℝ) (a b : I) (gain heat : ℝ) : Prop :=
  ∀ i, out i + residual i + ∑ j, wire i j =
    (if i = a then gain else 0) + (if i = b then heat else 0) + ∑ j, wire j i

theorem Routes.total {wire : I → I → ℝ} {residual : I → ℝ} {a b : I} {gain heat : ℝ}
    (h : Routes out wire residual a b gain heat) :
    (∑ i, out i) + (∑ i, residual i) = gain + heat := by
  have eq := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => h i)
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at eq
  exact add_right_cancel (eq.trans (congrArg (gain + heat + ·) Finset.sum_comm))

/-- The measured flux differs from injected heat by the signed residual
and the receiver's directional weighting of the outgoing packets. -/
theorem routed_flux (hd : 3 ≤ d) (k : Fin d → ℝ) (hk : IsNull k)
    (stress : ∃! r : ℝ, ((H.c / H.ℓ) * H.pencil) • H.T - packetStress out u =
      r • minkowskiMatrix d)
    {wire : I → I → ℝ} {residual : I → ℝ} {a b : I} {gain heat : ℝ}
    (h : Routes out wire residual a b gain heat) :
    H.deltaQ k + (∑ i, residual i) + (∑ i, out i * (1 - (u i ⬝ᵥ k) ^ 2)) =
      gain + heat := by
  rw [(packet_stress_iff H out u hd).mpr stress k hk,← Routes.total out h]
  simp only [mul_sub,mul_one,Finset.sum_sub_distrib]
  ring

#print axioms packet_stress_iff
#print axioms routed_flux

omit [SFinite ν] [MeasurableSpace B] [MeasurableSingletonClass B] in
theorem recovery_cost (seed : B) (G : Equiv.Perm ((Word P × B) × Y))
    (t : ℕ) (read : Word P → C) (ready : M) (level : Z → ℝ)
    (R : C → Equiv.Perm (((Word P × B) × Y) × Z × M)) :
    let bath := P.horMeasurer.bath
    let words : ProbDist (Word P) := (repack P).pA
    let record := pushDist read words
    let start := pushDist (fun x : Word P × Y =>
      (read x.1,G^[t] ((x.1,seed),x.2))) (words.prod (bathLaw ν))
    let finish := record.prod ((ProbDist.pointMass ((0 : Word P),seed)).prod (bathLaw ν))
    let q := ((start.prod (ProbDist.pointMass ready)).prod (gibbs bath level)).mapEquiv
      (recoveryStep R)
    let gain := stateEnergy (sndMarginal q) level - stateEnergy (gibbs bath level) level
    ∀ proc : ThermodynamicProcess (Ω := (C × (Word P × B) × Y) × M) bath,
      proc.initial = fstMarginal q → proc.final = finish.prod (ProbDist.pointMass ready) →
      let excess := proc.heat - bath.kT * (shannonEntropy proc.initial - shannonEntropy proc.final)
      0 ≤ excess ∧
        gain + proc.heat =
        (repack P).stepRun.totalHeat - bath.kT * shannonEntropy record +
          reservoirLoss bath level q + excess := by
  intro bath words record start finish q gain proc init final excess
  refine ⟨sub_nonneg.mpr (heat_ge_of_second_law proc),?_⟩
  let floor := (repack P).stepRun.totalHeat - bath.kT * shannonEntropy record +
    reservoirLoss bath level q
  have same (Q : ℝ) : floor ≤ Q ↔ gain + bath.kT *
      (shannonEntropy proc.initial - shannonEntropy proc.final) ≤ Q := by
    rw [init,final]
    exact (average_recovery ν P seed G t read ready level R Q).symm.trans
      (finish_cost bath _ _ gain Q)
  have eq := le_antisymm ((same _).mpr le_rfl) ((same _).mp le_rfl)
  change gain + proc.heat = floor + excess
  rw [eq]
  unfold excess
  ring

#print axioms recovery_cost

omit [SFinite ν] [MeasurableSpace B] [MeasurableSingletonClass B] in
/-- Use local balances for the actual reversible attempt and the actual
completion process. The geometric term alone equals the minimum heat
when the network has zero net residual, all active packet weights are
one and completion saturates the entropy bound. The stress match is a
separate physical input. -/
theorem routed_recovery (seed : B) (G : Equiv.Perm ((Word P × B) × Y))
    (t : ℕ) (read : Word P → C) (ready : M) (level : Z → ℝ)
    (R : C → Equiv.Perm (((Word P × B) × Y) × Z × M))
    (hd : 3 ≤ P.horDim) (k : Fin P.horDim → ℝ) (hk : IsNull k)
    (direction : I → Fin P.horDim → ℝ) (wire : I → I → ℝ) (residual : I → ℝ) (a b : I)
    (stress : ∃! r : ℝ,
      ((P.horMeasurer.c / P.horMeasurer.ℓ) * P.horMeasurer.pencil) • P.horMeasurer.T -
        packetStress out direction = r • minkowskiMatrix P.horDim) :
    let bath := P.horMeasurer.bath
    let words : ProbDist (Word P) := (repack P).pA
    let record := pushDist read words
    let start := pushDist (fun x : Word P × Y =>
      (read x.1,G^[t] ((x.1,seed),x.2))) (words.prod (bathLaw ν))
    let finish := record.prod ((ProbDist.pointMass ((0 : Word P),seed)).prod (bathLaw ν))
    let q := ((start.prod (ProbDist.pointMass ready)).prod (gibbs bath level)).mapEquiv
      (recoveryStep R)
    let gain := stateEnergy (sndMarginal q) level - stateEnergy (gibbs bath level) level
    ∀ proc : ThermodynamicProcess (Ω := (C × (Word P × B) × Y) × M) bath,
      proc.initial = fstMarginal q → proc.final = finish.prod (ProbDist.pointMass ready) →
      Routes out wire residual a b gain proc.heat →
      let excess := proc.heat - bath.kT * (shannonEntropy proc.initial - shannonEntropy proc.final)
      0 ≤ excess ∧
        P.horMeasurer.temperature * P.horMeasurer.η * P.horMeasurer.deltaA k +
          (∑ i, residual i) + (∑ i, out i * (1 - (direction i ⬝ᵥ k) ^ 2)) =
        (repack P).stepRun.totalHeat - bath.kT * shannonEntropy record +
          reservoirLoss bath level q + excess := by
  intro bath words record start finish q gain proc init final routes excess
  rw [← P.horBalanced k hk,routed_flux P.horMeasurer out direction hd k hk stress routes]
  exact recovery_cost ν P seed G t read ready level R proc init final

#print axioms routed_recovery


section Calibration

open LedgerFromRecords

/-- Use both signs on each axis and just one orientation of each
spatial pair. The scale of each probe is part of the test. -/
inductive Probe (hd : 3 ≤ d) : (Fin d → ℝ) → Prop
  | plus (i : Fin d) (hi : i.val ≠ 0) :
      Probe hd ((1 : ℝ) • basisVec ⟨0, by omega⟩ + (1 : ℝ) • basisVec i)
  | minus (i : Fin d) (hi : i.val ≠ 0) :
      Probe hd ((1 : ℝ) • basisVec ⟨0, by omega⟩ + (-1 : ℝ) • basisVec i)
  | pair (i j : Fin d) (hi : i.val ≠ 0) (lt : i < j) :
      Probe hd ((5 : ℝ) • basisVec ⟨0, by omega⟩ + (3 : ℝ) • basisVec i + (4 : ℝ) • basisVec j)

theorem Probe.inFan {hd : 3 ≤ d} {k} (h : Probe hd k) : InFan hd k := by
  cases h with
  | plus i hi => exact .plus i hi
  | minus i hi => exact .minus i hi
  | pair i j hi lt => exact .pyth i j hi (by omega) lt.ne

theorem finite_probes (hd : 3 ≤ d) : {k | Probe hd k}.Finite :=
  (fan_finite hd).subset fun _ h => Probe.inFan h

/-- Absolute error on the probes controls every entry after removing
the unobservable metric term. The factor 3/2 uses the 5,3,4 scale. -/
theorem probe_error (hd : 3 ≤ d) (A : Matrix (Fin d) (Fin d) ℝ) (sym : A.IsSymm)
    {ε : ℝ} (pos : 0 ≤ ε) (test : ∀ k, Probe hd k → |k ⬝ᵥ (A *ᵥ k)| ≤ ε) :
    ∃ r : ℝ, ∀ i j, |(A - r • minkowskiMatrix d) i j| ≤ 3 * ε / 2 := by
  let z : Fin d := ⟨0,by omega⟩
  have axis (i : Fin d) (hi : i.val ≠ 0) :
      |A z z + 2 * A z i + A i i| ≤ ε ∧ |A z z - 2 * A z i + A i i| ≤ ε := by
    have p := test _ (.plus i hi)
    have m := test _ (.minus i hi)
    rw [symm_quad_two sym 1 1 z i] at p
    rw [symm_quad_two sym 1 (-1) z i] at m
    constructor
    · convert p using 2; ring
    · convert m using 2; ring
  have off (i j : Fin d) (hi : i.val ≠ 0) (lt : i < j) : |A i j| ≤ 3 * ε / 2 := by
    have p := test _ (.pair i j hi lt)
    rw [symm_quad_three sym 5 3 4 z i j] at p
    obtain ⟨ip,im⟩ := axis i hi
    obtain ⟨jp,jm⟩ := axis j (by omega)
    rw [abs_le] at ip im jp jm p ⊢
    constructor <;> linarith
  have time (i : Fin d) (hi : i.val ≠ 0) : |A z i| ≤ 3 * ε / 2 := by
    obtain ⟨p,m⟩ := axis i hi
    rw [abs_le] at p m ⊢
    constructor <;> linarith
  refine ⟨-A z z,fun i j => ?_⟩
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,minkowskiMatrix]
  by_cases eq : i = j
  · subst j
    rw [diagonal_apply_eq]
    by_cases hi : i.val = 0
    · have h : i = z := Fin.ext hi
      rw [ite_eq_left hi,h]
      simp
      positivity
    rw [ite_eq_right hi]
    obtain ⟨p,m⟩ := axis i hi
    rw [abs_le] at p m ⊢
    constructor <;> linarith
  rw [diagonal_apply_ne _ eq,mul_zero,sub_zero]
  by_cases hi : i.val = 0
  · rw [show i = z from Fin.ext hi]
    exact time j (by omega)
  by_cases hj : j.val = 0
  · rw [show j = z from Fin.ext hj,sym.apply z i]
    exact time i hi
  rcases lt_or_gt_of_ne eq with lt | lt
  · exact off i j hi lt
  rw [sym.apply j i]
  exact off j i hj lt

#print axioms finite_probes
#print axioms probe_error


theorem null_error (hd : 3 ≤ d) (A : Matrix (Fin d) (Fin d) ℝ) (sym : A.IsSymm)
    {ε : ℝ} (pos : 0 ≤ ε) (test : ∀ v, Probe hd v → |v ⬝ᵥ (A *ᵥ v)| ≤ ε)
    (k : Fin d → ℝ) (hk : IsNull k) :
    |k ⬝ᵥ (A *ᵥ k)| ≤ 3 * ε / 2 * (∑ i, |k i|) ^ 2 := by
  obtain ⟨r,bound⟩ := probe_error hd A sym pos test
  let B := A - r • minkowskiMatrix d
  have same : k ⬝ᵥ (B *ᵥ k) = k ⬝ᵥ (A *ᵥ k) := by
    unfold B
    rw [Matrix.sub_mulVec,dotProduct_sub,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,
      show k ⬝ᵥ (minkowskiMatrix d *ᵥ k) = 0 from hk.1,mul_zero,sub_zero]
  rw [← same,sq,← mul_assoc,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul,mul_comm |k i|]
  have row : |(B *ᵥ k) i| ≤ 3 * ε / 2 * ∑ j, |k j| := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs (fun j => B i j * k j) Finset.univ).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (bound i j) (abs_nonneg _)
  exact mul_le_mul_of_nonneg_right row (abs_nonneg _)

def gap (v : Fin d → ℝ) := H.deltaQ v - H.temperature * H.η * H.deltaA v

/-- Only the measured directions require a one-sided heat bound. -/
theorem ledger_error (hd : 3 ≤ d) {ε : ℝ}
    (floor : ∀ v, Probe hd v → 0 ≤ gap H v)
    (total : ∑ v ∈ (finite_probes hd).toFinset, gap H v ≤ ε)
    (k : Fin d → ℝ) (hk : IsNull k) :
    |gap H k| ≤ 3 * ε / 2 * (∑ i, |k i|) ^ 2 := by
  have nn : ∀ v ∈ (finite_probes hd).toFinset, 0 ≤ gap H v :=
    fun v hv => floor v ((finite_probes hd).mem_toFinset.mp hv)
  let A := (H.c / H.ℓ * H.pencil) • H.T - (H.temperature * H.η * H.pencil) • H.R
  have eval (v) (hv : IsNull v) : v ⬝ᵥ (A *ᵥ v) = gap H v := by
    unfold A gap
    rw [Matrix.sub_mulVec,dotProduct_sub,Matrix.smul_mulVec,Matrix.smul_mulVec,
      dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,H.heat_flux v hv,
      H.raychaudhuri_area v hv]
    ring
  rw [← eval k hk]
  refine null_error hd A ((H.T_symm.smul _).sub (H.R_symm.smul _))
    ((Finset.sum_nonneg nn).trans total) ?_ k hk
  intro v hv
  rw [eval v (inFan_isNull hd hv.inFan),abs_of_nonneg (floor v hv)]
  exact (Finset.single_le_sum nn ((finite_probes hd).mem_toFinset.mpr hv)).trans total

theorem finite_balance (hd : 3 ≤ d) :
    LedgerBalances H ↔ (∀ v, Probe hd v → 0 ≤ gap H v) ∧
      ∑ v ∈ (finite_probes hd).toFinset, gap H v ≤ 0 := by
  constructor
  · intro bal
    have zero (v) (hv : Probe hd v) : gap H v = 0 :=
      sub_eq_zero.mpr (bal v (inFan_isNull hd hv.inFan))
    exact ⟨fun v hv => (zero v hv).ge, (Finset.sum_eq_zero fun v hv =>
      zero v ((finite_probes hd).mem_toFinset.mp hv)).le⟩
  · rintro ⟨floor,total⟩ v hv
    simpa [gap,sub_eq_zero] using ledger_error H hd floor total v hv

/-- Supply the local horizon balance and flow budget before assembling
the remaining spine fields. No completed spine is an input. -/
def completeProbes (hd : 3 ≤ d) (s : ℕ) {B : Landauer.ThermalBath}
    (C : BitPriceUniform.SingleBathCutoffCascade B) (hk : IsNull k)
    (floor : ∀ v, Probe hd v → 0 ≤ gap H v)
    (total : ∑ v ∈ (finite_probes hd).toFinset, gap H v ≤ 0)
    (area : 4 * Real.log 2 * measurerPlanckArea H * leastChannels s ⌊C.cutoffRatio⌋₊ ≤ H.deltaA k) :=
  let bal := (finite_balance H hd).mpr ⟨floor,total⟩
  @completeFlow d H k s B C hk ((flow_fits H s _).mp
    ((flow_area_iff H s _ bal hk).mpr area)) (horBalanced := bal)

#print axioms null_error
#print axioms ledger_error
#print axioms finite_balance
#print axioms completeProbes

section Field

variable {X : Type} {region : Geometry.Region X d} (F : MeasurerField region)

/-- Finite in direction at each point. The region may be infinite. -/
def FieldTest (hd : 3 ≤ d) : Prop :=
  ∀ x, (∀ v, Probe hd v → 0 ≤ gap (F.measurer x) v) ∧
    ∑ v ∈ (finite_probes hd).toFinset, gap (F.measurer x) v ≤ 0

theorem field_registration (hd : 3 ≤ d) :
    FieldTest F hd ↔ ∀ x, registrationLedger (F.measurer x)
      (Chain.horizonRegistrar F.toPencils x) := by
  apply forall_congr'
  intro x
  rw [registrationLedger_iff_ledger _ _ (by
    rw [Chain.horizonRegistrar_kT, Chain.horizonBath_kT, F.measurer_temperature_eq_TU x])]
  exact (finite_balance _ hd).symm

theorem field_equation (hd : 3 ≤ d) :
    FieldTest F hd ↔ ∃ Λ : ℝ, ∀ x : X,
      region.R x - ((1 / 2 : ℝ) * minkowskiTrace (region.R x)) • minkowskiMatrix d +
        Λ • minkowskiMatrix d = (8 * Real.pi * newtonG F.ħ F.η) • region.T x :=
  (field_registration F hd).trans
    (einstein_iff_canonical_landauer_ledgers_balance hd region F)

/-- A stronger constructor identifies the thermodynamic horizon with
a specified point of the very field used for the orbital sector. -/
def completeField {s : ℕ} (hd : 3 ≤ s + 1) {r : Geometry.Region X (s + 1)}
    (ms : MeasurerField r) (test : FieldTest ms hd) (x : X)
    {B : Landauer.ThermalBath} (C : BitPriceUniform.SingleBathCutoffCascade B)
    {v : Fin (s + 1) → ℝ} (hv : IsNull v)
    (area : 4 * Real.log 2 * measurerPlanckArea (ms.measurer x) *
      leastChannels s ⌊C.cutoffRatio⌋₊ ≤ (ms.measurer x).deltaA v) :=
  @completeProbes (s + 1) (ms.measurer x) v hd s B C hv (test x).1 (test x).2 area
    (hSpatialDim := by omega) (Spacetime := X) (spacetimeRegion := r)
    (measurerField := ms) (ledgersBalance := (field_registration ms hd).mp test)

/-- A symmetric fit to the finite area readings, with the target ray
fixed in advance. No off-probe area measurement enters this test. -/
def ProbeBudget (hd : 3 ≤ d) (k : Fin d → ℝ) (cost : ℝ) : Prop :=
  ∃ A : Matrix (Fin d) (Fin d) ℝ, A.IsSymm ∧
    (∀ v, Probe hd v → v ⬝ᵥ (A *ᵥ v) = H.deltaA v) ∧ cost ≤ k ⬝ᵥ (A *ᵥ k)

theorem area_fit (hd : 3 ≤ d) (A : Matrix (Fin d) (Fin d) ℝ) (sym : A.IsSymm)
    {ε : ℝ} (pos : 0 ≤ ε) (samples : ∀ v, Probe hd v → |v ⬝ᵥ (A *ᵥ v) - H.deltaA v| ≤ ε)
    (hk : IsNull k) :
    |k ⬝ᵥ (A *ᵥ k) - H.deltaA k| ≤ 3 * ε / 2 * (∑ i, |k i|) ^ 2 := by
  let B := A - H.pencil • H.R
  have eval (v) (hv : IsNull v) : v ⬝ᵥ (B *ᵥ v) = v ⬝ᵥ (A *ᵥ v) - H.deltaA v := by
    unfold B
    rw [Matrix.sub_mulVec,dotProduct_sub,Matrix.smul_mulVec,dotProduct_smul,
      smul_eq_mul,H.raychaudhuri_area v hv]
  rw [← eval k hk]
  refine null_error hd B (sym.sub (H.R_symm.smul _)) pos ?_ k hk
  intro v hv
  rw [eval v (inFan_isNull hd hv.inFan)]
  exact samples v hv

theorem probe_budget_iff (hd : 3 ≤ d) (hk : IsNull k) (cost : ℝ) :
    ProbeBudget H hd k cost ↔ cost ≤ H.deltaA k := by
  constructor
  · rintro ⟨A,sym,samples,le⟩
    have e := area_fit H hd A sym (le_refl 0)
      (fun v hv => by rw [samples v hv,sub_self,abs_zero]) hk
    have eq : k ⬝ᵥ (A *ᵥ k) = H.deltaA k := by simpa [sub_eq_zero] using e
    exact le.trans_eq eq
  · intro le
    have eval (v) (hv : IsNull v) : v ⬝ᵥ ((H.pencil • H.R) *ᵥ v) = H.deltaA v := by
      rw [Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,H.raychaudhuri_area v hv]
    exact ⟨_,H.R_symm.smul H.pencil,fun v hv => eval v (inFan_isNull hd hv.inFan),
      le.trans_eq (eval k hk).symm⟩

theorem probe_flow_iff (hd : 3 ≤ d) (hk : IsNull k) (bal : LedgerBalances H) (K : ℕ) :
    ProbeBudget H hd k (4 * Real.log 2 * measurerPlanckArea H * leastChannels 3 K) ↔
      ∃ m, Nonempty (Interlock.DimFlowRecorder 3 K m) ∧ Fits H k m :=
  (probe_budget_iff H hd hk _).trans (flow_area_iff H 3 K bal hk).symm

/-- The orbit and flow tests now use the same local bath. Both balance and
funding use only the probe directions at each point. -/
def completeOrbitField {s : ℕ} (hd : 3 ≤ s + 1) {r : Geometry.Region X (s + 1)}
    (ms : MeasurerField r) (test : FieldTest ms hd) (x : X)
    (wf : LedgerOrbit.WeakFieldLimit s r ms)
    (orbit : OrbitTest wf (ms.measurer x).bath 1 1 1 1 1 1)
    (pc : BlackHole.PhysicalConstants) (M : ℝ) (hM : 0 < M)
    {bath : Landauer.ThermalBath} (C : BitPriceUniform.SingleBathCutoffCascade bath)
    {v : Fin (s + 1) → ℝ} (hv : IsNull v)
    (budget : ProbeBudget (ms.measurer x) hd v
      (4 * Real.log 2 * measurerPlanckArea (ms.measurer x) * leastChannels 3 ⌊C.cutoffRatio⌋₊)) :=
  let bal := (finite_balance (ms.measurer x) hd).mpr (test x)
  @completeOrbit (s+1) (ms.measurer x) v s X r ms wf (by omega)
    ((field_registration ms hd).mp test) orbit pc M hM bath C hv
    ((flow_fits _ _ _).mp ((probe_flow_iff _ hd hv bal _).mp budget)) (horBalanced := bal)

#print axioms area_fit
#print axioms probe_budget_iff
#print axioms probe_flow_iff
#print axioms completeOrbitField

/-- A noisy fit decides feasibility outside its error interval. -/
theorem noisy_probe_flow (hd : 3 ≤ d) (hk : IsNull k) (bal : LedgerBalances H)
    (K : ℕ) (A : Matrix (Fin d) (Fin d) ℝ) (sym : A.IsSymm)
    {ε : ℝ} (pos : 0 ≤ ε) (samples : ∀ v, Probe hd v → |v ⬝ᵥ (A *ᵥ v) - H.deltaA v| ≤ ε) :
    let margin := 3 * ε / 2 * (∑ i, |k i|) ^ 2
    let cost := 4 * Real.log 2 * measurerPlanckArea H * leastChannels 3 K
    let ok := ∃ m, Nonempty (Interlock.DimFlowRecorder 3 K m) ∧ Fits H k m
    (cost ≤ k ⬝ᵥ (A *ᵥ k) - margin → ok) ∧ (k ⬝ᵥ (A *ᵥ k) + margin < cost → ¬ ok) := by
  intro margin cost ok
  have bound := abs_le.mp (area_fit H hd A sym pos samples hk)
  have iffFit : ok ↔ cost ≤ H.deltaA k := flow_area_iff H 3 K bal hk
  rw [iffFit]
  unfold margin
  constructor <;> intro h <;> linarith

#print axioms noisy_probe_flow

open Lean Meta in
run_cmd do
  Lean.Elab.Command.liftTermElabM do
    forallTelescope (← getConstInfo ``completeOrbitField).type fun xs result => do
      let props ← xs.filterM fun x => do isProp (← inferType x)
      unless xs.size == 73 && props.size == 36 && result.isConstOf ``SpinePremises do
        throwError "Unexpected shared field signature {xs.size}, {props.size} propositions"

theorem funded_stress {channels : ℕ} (x : X) (hk : IsNull k) (hn : 0 < channels)
    (fit : Fits (F.measurer x) k channels) : 0 < k ⬝ᵥ (region.T x *ᵥ k) := by
  have pos := (mul_pos (price_pos _) (Nat.cast_pos.mpr hn)).trans_le ((fixed _).mp fit)
  change 0 < F.deltaQ x k at pos
  rw [F.heat_flux x k hk] at pos
  exact pos_of_mul_pos_right pos
    (mul_pos (div_pos F.c_pos (F.ℓ_pos x)) F.pencil_pos).le

/-- The example's separate funded horizon cannot be replaced by any
point of its vacuum field at its original channel count. -/
theorem vacuum_obstruction (x : Geometry.Vec (3 + 1)) (v : Fin 4 → ℝ) (hv : IsNull v) :
    ¬ Fits ((vacuumMeasurerField wEta wEta_pos).measurer x) v wM := by
  intro fit
  have pos := funded_stress (vacuumMeasurerField wEta wEta_pos) x hv
    (show 0 < wM by unfold wM; positivity) fit
  rw [flatVacuum_T] at pos
  simp at pos

#print axioms field_registration
#print axioms field_equation
#print axioms completeField
#print axioms funded_stress
#print axioms vacuum_obstruction

end Field

omit [DecidableEq I] in
/-- A finite calibration certificate with a direction-dependent
extrapolation bound. No normalization of the target ray is implicit. -/
theorem packet_error (hd : 3 ≤ d) {ε : ℝ} (pos : 0 ≤ ε)
    (test : ∀ k, Probe hd k → |H.deltaQ k - ∑ i, out i * (u i ⬝ᵥ k) ^ 2| ≤ ε)
    (k : Fin d → ℝ) (hk : IsNull k) :
    |H.deltaQ k - ∑ i, out i * (u i ⬝ᵥ k) ^ 2| ≤ 3 * ε / 2 * (∑ i, |k i|) ^ 2 := by
  let A := ((H.c / H.ℓ) * H.pencil) • H.T - packetStress out u
  have sym : (packetStress out u).IsSymm := by
    ext i j
    simp only [transpose_apply,packetStress,Matrix.sum_apply,Matrix.smul_apply,vecMulVec_apply]
    exact Finset.sum_congr rfl fun a _ => congrArg (out a • ·) (mul_comm _ _)
  have eval (v) (hv : IsNull v) :
      v ⬝ᵥ (A *ᵥ v) = H.deltaQ v - ∑ i, out i * (u i ⬝ᵥ v) ^ 2 := by
    unfold A
    rw [Matrix.sub_mulVec,dotProduct_sub,Matrix.smul_mulVec,
      dotProduct_smul,smul_eq_mul,packet_eval,H.heat_flux v hv]
  rw [← eval k hk]
  refine null_error hd A ((H.T_symm.smul _).sub sym) pos ?_ k hk
  intro v hv
  rw [eval v (inFan_isNull hd hv.inFan)]
  exact test v hv

#print axioms packet_error
end Calibration
namespace Scattering

variable {V : Type}

/-- Directed internal channels and a two-sided boundary stream. At each
update index zero supplies fresh inputs, negative indices keep outputs. -/
abbrev Network (I V : Type) := (I → I → V) × (ℤ → I → V)

def ports (x : Network I V) (i : I) : Option I → V
  | none => x.2 0 i
  | some j => x.1 i j

private def scatter (f : I → (Option I → V) → Option I → V) (x : Network I V) :
    Network I V :=
  (fun i j => f i (ports x i) (some j),
    Function.update x.2 0 (fun i => f i (ports x i) none))

omit [Fintype I] [DecidableEq I] in
private theorem scatter_cancel (f g : I → (Option I → V) → Option I → V)
    (inv : ∀ i p, g i (f i p) = p) (x : Network I V) :
    scatter g (scatter f x) = x := by
  have eq (i) : ports (scatter f x) i = f i (ports x i) := by
    funext j
    cases j <;> simp [ports,scatter]
  apply Prod.ext
  · funext i j
    change g i (ports (scatter f x) i) (some j) = _
    rw [eq,inv]
    rfl
  · funext t i
    by_cases h : t = 0
    · subst t
      simp only [scatter,Function.update_self]
      change g i (ports (scatter f x) i) none = _
      rw [eq,inv]
      rfl
    simp [scatter,h]

variable (σ : I → Equiv.Perm (Option I → V))

/-- The same update is used throughout. It scatters each bundle, swaps
the ends of internal channels and shifts the boundary stream. -/
def networkStep : Equiv.Perm (Network I V) :=
  let localStep : Equiv.Perm (Network I V) :=
    ⟨scatter (fun i => σ i),scatter (fun i => (σ i).symm),
      scatter_cancel _ _ (fun i => (σ i).left_inv),
      scatter_cancel _ _ (fun i => (σ i).right_inv)⟩
  let move : Equiv.Perm (Network I V) :=
    ⟨fun x => (fun i j => x.1 j i,fun t => x.2 (t+1)),
      fun x => (fun i j => x.1 j i,fun t => x.2 (t-1)),
      fun x => by simp,fun x => by simp⟩
  localStep.trans move

def netRun (x : Network I V) (r : ℕ) := (networkStep σ)^[r] x

omit [Fintype I] [DecidableEq I] in
private theorem next_stream (x : Network I V) (r : ℕ) (t : ℤ) :
    (netRun σ x (r+1)).2 t =
      Function.update (netRun σ x r).2 0 (fun i => σ i (ports (netRun σ x r) i) none) (t+1) := by
  unfold netRun
  rw [Function.iterate_succ_apply']
  rfl

omit [Fintype I] [DecidableEq I] in
theorem fresh_input (x : Network I V) (r : ℕ) (t : ℤ) (ht : 0 ≤ t) :
    (netRun σ x r).2 t = x.2 (t+r) := by
  induction r generalizing t with
  | zero => simp [netRun]
  | succ r ih =>
    rw [next_stream,Function.update_of_ne (by omega),ih _ (by omega)]
    rw [show t + 1 + (r : ℤ) = t + ((r + 1 : ℕ) : ℤ) by omega]


variable (E : V → ℝ) (x : Network I V)

def received (n : ℕ) (i : I) := ∑ r ∈ Finset.range n, E (x.2 r i)

def emitted (n : ℕ) (i : I) :=
  ∑ r ∈ Finset.range n, E ((netRun σ x n).2 (-1 - (r : ℤ)) i)

def traffic (n : ℕ) (i j : I) :=
  ∑ r ∈ Finset.range n, E ((netRun σ x (r+1)).1 j i)

def stock (n : ℕ) (i : I) := ∑ j, E ((netRun σ x n).1 i j)

omit [Fintype I] [DecidableEq I] in
private theorem emitted_succ (n : ℕ) (i : I) :
    emitted σ E x (n+1) i = emitted σ E x n i + E (σ i (ports (netRun σ x n) i) none) := by
  unfold emitted
  rw [Finset.sum_range_succ']
  congr 1
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [next_stream,Function.update_of_ne (by omega),
      show -1 - ((r + 1 : ℕ) : ℤ) + 1 = -1 - (r : ℤ) by omega]
  · rw [next_stream]
    simp

omit [DecidableEq I] in
theorem node_balance (conserve : ∀ i p, ∑ j, E (σ i p j) = ∑ j, E (p j))
    (n : ℕ) (i : I) :
    emitted σ E x n i + (stock σ E x n i - stock σ E x 0 i) +
      ∑ j, traffic σ E x n i j =
      received E x n i + ∑ j, traffic σ E x n j i := by
  induction n with
  | zero => simp [emitted,traffic,received]
  | succ n ih =>
    have step := conserve i (ports (netRun σ x n) i)
    rw [Fintype.sum_option,Fintype.sum_option] at step
    have link (j : I) : (netRun σ x (n+1)).1 j i =
        σ i (ports (netRun σ x n) i) (some j) := by
      unfold netRun
      rw [Function.iterate_succ_apply']
      rfl
    have feed : ports (netRun σ x n) i none = x.2 n i := by
      simp only [ports,fresh_input σ x n 0 le_rfl,zero_add]
    simp_rw [← link,feed] at step
    change E (σ i (ports (netRun σ x n) i) none) +
      (∑ j, E ((netRun σ x (n+1)).1 j i)) = E (x.2 n i) + stock σ E x n i at step
    have add (a b : I) : traffic σ E x (n+1) a b =
        traffic σ E x n a b + E ((netRun σ x (n+1)).1 b a) := Finset.sum_range_succ _ _
    rw [emitted_succ,show received E x (n+1) i = received E x n i + E (x.2 n i)
      from Finset.sum_range_succ _ _]
    simp only [add,Finset.sum_add_distrib]
    unfold stock at *
    linarith

/-- Only the integrated source readings are supplied. Transfers, the
change in stored energy and the outgoing record come from the orbit. -/
theorem network_routes (conserve : ∀ i p, ∑ j, E (σ i p j) = ∑ j, E (p j))
    (n : ℕ) (a b : I) (gain heat : ℝ)
    (supply : ∀ i, received E x n i =
      (if i = a then gain else 0) + (if i = b then heat else 0)) :
    Routes (emitted σ E x n) (traffic σ E x n) (fun i => stock σ E x n i - stock σ E x 0 i)
      a b gain heat := by
  intro i
  rw [← supply]
  exact node_balance σ E x conserve n i

#print axioms networkStep
#print axioms network_routes

def pulse (a b : I) (gain heat : ℝ) : Network I ℝ :=
  (0,fun r i => if r = 0 then (if i = a then gain else 0) + (if i = b then heat else 0) else 0)

omit [SFinite ν] [MeasurableSpace B] [MeasurableSingletonClass B] in
/-- Inject the two signed mean heat contributions into an initially empty
network. The update acts on signed currents. No positivity or microscopic
realization of these currents is assumed. The independent physical test
is the stress match for the emitted packets. -/
theorem scattered_recovery (seed : B) (G : Equiv.Perm ((Word P × B) × Y))
    (t : ℕ) (read : Word P → C) (ready : M) (level : Z → ℝ)
    (R : C → Equiv.Perm (((Word P × B) × Y) × Z × M))
    (hd : 3 ≤ P.horDim) (k : Fin P.horDim → ℝ) (hk : IsNull k)
    (direction : I → Fin P.horDim → ℝ) (a b : I)
    (scatterer : I → Equiv.Perm (Option I → ℝ))
    (conserve : ∀ i p, ∑ j, scatterer i p j = ∑ j, p j) (steps : ℕ) :
    let bath := P.horMeasurer.bath
    let words : ProbDist (Word P) := (repack P).pA
    let record := pushDist read words
    let start := pushDist (fun x : Word P × Y =>
      (read x.1,G^[t] ((x.1,seed),x.2))) (words.prod (bathLaw ν))
    let finish := record.prod ((ProbDist.pointMass ((0 : Word P),seed)).prod (bathLaw ν))
    let q := ((start.prod (ProbDist.pointMass ready)).prod (gibbs bath level)).mapEquiv
      (recoveryStep R)
    let gain := stateEnergy (sndMarginal q) level - stateEnergy (gibbs bath level) level
    ∀ proc : ThermodynamicProcess (Ω := (C × (Word P × B) × Y) × M) bath,
      proc.initial = fstMarginal q → proc.final = finish.prod (ProbDist.pointMass ready) →
      let initial := pulse a b gain proc.heat
      let out := emitted scatterer id initial (steps+1)
      let residual := fun i => stock scatterer id initial (steps+1) i - stock scatterer id initial 0 i
      (∃! r : ℝ, ((P.horMeasurer.c / P.horMeasurer.ℓ) * P.horMeasurer.pencil) •
        P.horMeasurer.T - packetStress out direction = r • minkowskiMatrix P.horDim) →
      let excess := proc.heat - bath.kT * (shannonEntropy proc.initial - shannonEntropy proc.final)
      0 ≤ excess ∧
        P.horMeasurer.temperature * P.horMeasurer.η * P.horMeasurer.deltaA k +
          (∑ i, residual i) + (∑ i, out i * (1 - (direction i ⬝ᵥ k) ^ 2)) =
        (repack P).stepRun.totalHeat - bath.kT * shannonEntropy record +
          reservoirLoss bath level q + excess := by
  intro bath words record start finish q gain proc init final initial packets residual stress
  have supply (i : I) : received id initial (steps+1) i =
      (if i = a then gain else 0) + (if i = b then proc.heat else 0) := by
    simp [received,initial,pulse]
  have routes := network_routes scatterer id initial conserve (steps+1) a b gain proc.heat supply
  exact routed_recovery ν P packets seed G t read ready level R hd k hk direction
    (traffic scatterer id initial (steps+1)) residual a b stress proc init final routes

#print axioms scattered_recovery

section Amplitudes

open Complex

/-- Can the next channel energies be predicted from present energies
alone, with phases discarded? -/
def EnergyClosed (U : (I → ℂ) ≃ₗ[ℂ] (I → ℂ)) : Prop :=
  ∀ x y, (∀ i, normSq (x i) = normSq (y i)) → ∀ j, normSq (U x j) = normSq (U y j)

/-- A lossless complex linear node admits this reduction precisely when
its energy update just permutes channels. The phases may still change. -/
theorem energy_closed_iff (U : (I → ℂ) ≃ₗ[ℂ] (I → ℂ))
    (conserve : ∀ x, ∑ j, normSq (U x j) = ∑ j, normSq (x j)) :
    EnergyClosed U ↔ ∃ e : Equiv.Perm I, ∀ x j, normSq (U x j) = normSq (x (e j)) := by
  classical
  constructor
  · intro closed
    let basis := fun i : I => (Pi.single i (1 : ℂ) : I → ℂ)
    have pick (j : I) : ∃ i, U (basis i) j ≠ 0 := by
      by_contra! h
      obtain ⟨x,hx⟩ := U.surjective (basis j)
      have expand : ∑ i, x i • basis i = x := by
        ext k
        simp [Finset.sum_apply,basis,Pi.single_apply]
      have eq := congrFun hx j
      rw [← expand,map_sum,Finset.sum_apply] at eq
      simp [h,basis] at eq
    choose p nz using pick
    have row (j : I) (y : I → ℂ) (zero : y (p j) = 0) : U y j = 0 := by
      let v := (U y j / U (basis (p j)) j) • basis (p j)
      have eq : U v j = U y j := by
        simp only [v,map_smul,Pi.smul_apply,smul_eq_mul,div_mul_cancel₀ _ (nz j)]
      have same (i) : normSq ((y + v) i) = normSq ((y - v) i) := by
        by_cases hi : i = p j
        · subst i
          simp [zero]
        · simp [v,basis,hi]
      have h := closed _ _ same j
      rw [map_add,map_sub,Pi.add_apply,Pi.sub_apply,eq,sub_self,map_zero,
        normSq_eq_zero] at h
      linear_combination h / 2
    have inj : Function.Injective p := by
      intro j k eq
      obtain ⟨x,hx⟩ := U.surjective (basis j)
      have form (i : I) (y : I → ℂ) : U y i = y (p i) * U (basis (p i)) i := by
        have h := row i (y - y (p i) • basis (p i)) (by simp [basis])
        simpa [map_sub,map_smul,sub_eq_zero] using h
      by_contra ne
      have z := form k x
      rw [hx,show basis j k = 0 from Pi.single_eq_of_ne (Ne.symm ne) _] at z
      have hx0 := (mul_eq_zero.mp z.symm).resolve_right (nz k)
      have bad := row j x (eq.symm ▸ hx0)
      rw [hx] at bad
      simp [basis] at bad
    let e := Equiv.ofBijective p ⟨inj,Finite.surjective_of_injective inj⟩
    refine ⟨e,fun x j => ?_⟩
    let y : I → ℂ := Pi.single (p j) (x (p j))
    have same := row j (x-y) (by simp [y])
    rw [map_sub,Pi.sub_apply,sub_eq_zero] at same
    have h := conserve y
    rw [Finset.sum_eq_single j] at h
    · rw [same,h]
      simp [y,Pi.single_apply,e,apply_ite normSq]
      rfl
    · intro k _ ne
      rw [row k y (by simp [y,inj.ne ne]),map_zero]
    · simp
  · rintro ⟨e,he⟩ x y eq j
    rw [he,he,eq]

#print axioms energy_closed_iff


/-- A signed input is encoded by two runs, with nonnegative energies
in both. The phases are free wherever the input has positive energy. -/
def wave (a b : I) (gain heat : ℝ) (phase : I → ℂ) : Network I ℂ :=
  (0,fun r i => if r = 0 then
    phase i * (Real.sqrt (max ((if i = a then gain else 0) +
      (if i = b then heat else 0)) 0) : ℂ) else 0)

omit [Fintype I] in
theorem wave_input (a b : I) (gain heat : ℝ) (phase : I → ℂ)
    (unit : ∀ i, normSq (phase i) = 1) (steps : ℕ) (i : I) :
    received normSq (wave a b gain heat phase) (steps+1) i =
      max ((if i = a then gain else 0) + (if i = b then heat else 0)) 0 := by
  rw [received,Finset.sum_range_succ']
  simp [wave,unit,normSq_ofReal,← sq,Real.sq_sqrt]
  exact Finset.sum_eq_zero fun x _ => by simp [show (x : ℤ) + 1 ≠ 0 by omega]

variable (U : I → (Option I → ℂ) ≃ₗ[ℂ] (Option I → ℂ))

def scatteringMap (i : I) : Equiv.Perm (Option I → ℂ) := (U i).toEquiv

/-- Subtract boundary records after propagating the two inputs through
the same reversible linear nodes. No linearity of energy transport is
required. Each node preserves the squared norm in each run. -/
theorem wave_routes
    (conserve : ∀ i x, ∑ j, normSq (U i x j) = ∑ j, normSq (x j))
    (a b : I) (gain heat : ℝ) (phase : I → ℂ) (unit : ∀ i, normSq (phase i) = 1)
    (steps : ℕ) :
    let pos := wave a b gain heat phase
    let neg := wave a b (-gain) (-heat) phase
    let f := scatteringMap U
    Routes (emitted f normSq pos (steps+1) - emitted f normSq neg (steps+1))
      (traffic f normSq pos (steps+1) - traffic f normSq neg (steps+1))
      (stock f normSq pos (steps+1) - stock f normSq neg (steps+1)) a b gain heat := by
  intro pos neg f i
  have hp := node_balance f normSq pos conserve (steps+1) i
  have hn := node_balance f normSq neg conserve (steps+1) i
  have input : received normSq pos (steps+1) i - received normSq neg (steps+1) i =
      (if i = a then gain else 0) + (if i = b then heat else 0) := by
    rw [wave_input a b gain heat phase unit,wave_input a b (-gain) (-heat) phase unit]
    split_ifs <;> simp only [max_def] <;> split_ifs <;> linarith
  have empty : stock f normSq pos 0 i = stock f normSq neg 0 i := rfl
  simp only [Pi.sub_apply,Finset.sum_sub_distrib]
  linarith

#print axioms wave_routes

/-- A directional receiver scales each outgoing complex amplitude before
measuring its squared magnitude. Sum over the terminal boundary trace. -/
def waveReading (x : Network I ℂ) (n : ℕ) (u : I → Fin d → ℝ) (k : Fin d → ℝ) :=
  ∑ i, ∑ r ∈ Finset.range n, normSq (((u i ⬝ᵥ k : ℝ) : ℂ) *
    (netRun (scatteringMap U) x n).2 (-1 - (r : ℤ)) i)

omit [DecidableEq I] in
theorem wave_reading_eq (x : Network I ℂ) (n : ℕ) (u : I → Fin d → ℝ) (k : Fin d → ℝ) :
    waveReading U x n u k = ∑ i, emitted (scatteringMap U) normSq x n i * (u i ⬝ᵥ k) ^ 2 := by
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [emitted,Finset.sum_mul,normSq_mul,normSq_ofReal,sq]
  exact Finset.sum_congr rfl fun r _ => mul_comm _ _

omit [DecidableEq I] in
theorem wave_stress_iff (hd : 3 ≤ d) (x y : Network I ℂ) (n : ℕ) (u : I → Fin d → ℝ) :
    (∀ k, IsNull k → H.deltaQ k = waveReading U x n u k - waveReading U y n u k) ↔
      ∃! r : ℝ, ((H.c / H.ℓ) * H.pencil) • H.T -
        packetStress (emitted (scatteringMap U) normSq x n -
          emitted (scatteringMap U) normSq y n) u = r • minkowskiMatrix d := by
  rw [← packet_stress_iff H _ u hd]
  simp only [wave_reading_eq,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]

#print axioms wave_stress_iff

omit [DecidableEq I] in
theorem wave_probe_error (hd : 3 ≤ d) (x y : Network I ℂ) (n : ℕ)
    (u : I → Fin d → ℝ) {ε : ℝ} (pos : 0 ≤ ε)
    (test : ∀ v, Probe hd v →
      |H.deltaQ v - (waveReading U x n u v - waveReading U y n u v)| ≤ ε)
    (k : Fin d → ℝ) (hk : IsNull k) :
    |H.deltaQ k - (waveReading U x n u k - waveReading U y n u k)| ≤
      3 * ε / 2 * (∑ i, |k i|) ^ 2 := by
  let packets := emitted (scatteringMap U) normSq x n - emitted (scatteringMap U) normSq y n
  have eq (v) : waveReading U x n u v - waveReading U y n u v =
      ∑ i, packets i * (u i ⬝ᵥ v) ^ 2 := by
    simp only [wave_reading_eq,packets,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
  simp_rw [eq] at test ⊢
  exact packet_error H packets u hd pos test k hk

omit [DecidableEq I] in
theorem wave_probe_iff (hd : 3 ≤ d) (x y : Network I ℂ) (n : ℕ) (u : I → Fin d → ℝ) :
    (∀ v, Probe hd v → H.deltaQ v = waveReading U x n u v - waveReading U y n u v) ↔
      ∃! r : ℝ, ((H.c / H.ℓ) * H.pencil) • H.T -
        packetStress (emitted (scatteringMap U) normSq x n -
          emitted (scatteringMap U) normSq y n) u = r • minkowskiMatrix d := by
  rw [← wave_stress_iff H U hd x y n u]
  constructor
  · intro test k hk
    have le := wave_probe_error H U hd x y n u (le_refl 0)
      (fun v hv => by rw [test v hv,sub_self,abs_zero]) k hk
    simpa [sub_eq_zero] using le
  · exact fun h k hk => h k (LedgerFromRecords.inFan_isNull hd hk.inFan)

#print axioms wave_probe_error
#print axioms wave_probe_iff

omit [SFinite ν] [MeasurableSpace B] [MeasurableSingletonClass B] in
/-- Encode the mean heat contributions as a difference of two wave
experiments. Comparing the physical flux to these directional readings
is an explicit calibration hypothesis. -/
theorem wave_recovery (seed : B) (G : Equiv.Perm ((Word P × B) × Y))
    (t : ℕ) (read : Word P → C) (ready : M) (level : Z → ℝ)
    (R : C → Equiv.Perm (((Word P × B) × Y) × Z × M))
    (hd : 3 ≤ P.horDim) (k : Fin P.horDim → ℝ) (hk : IsNull k)
    (direction : I → Fin P.horDim → ℝ) (a b : I)
    (conserve : ∀ i x, ∑ j, normSq (U i x j) = ∑ j, normSq (x j))
    (phase : I → ℂ) (unit : ∀ i, normSq (phase i) = 1) (steps : ℕ) :
    let bath := P.horMeasurer.bath
    let words : ProbDist (Word P) := (repack P).pA
    let record := pushDist read words
    let start := pushDist (fun x : Word P × Y =>
      (read x.1,G^[t] ((x.1,seed),x.2))) (words.prod (bathLaw ν))
    let finish := record.prod ((ProbDist.pointMass ((0 : Word P),seed)).prod (bathLaw ν))
    let q := ((start.prod (ProbDist.pointMass ready)).prod (gibbs bath level)).mapEquiv
      (recoveryStep R)
    let gain := stateEnergy (sndMarginal q) level - stateEnergy (gibbs bath level) level
    ∀ proc : ThermodynamicProcess (Ω := (C × (Word P × B) × Y) × M) bath,
      proc.initial = fstMarginal q → proc.final = finish.prod (ProbDist.pointMass ready) →
      let pos := wave a b gain proc.heat phase
      let neg := wave a b (-gain) (-proc.heat) phase
      let f := scatteringMap U
      let out := emitted f normSq pos (steps+1) - emitted f normSq neg (steps+1)
      let residual := stock f normSq pos (steps+1) - stock f normSq neg (steps+1)
      (∀ v, Probe hd v → P.horMeasurer.deltaQ v =
        waveReading U pos (steps+1) direction v - waveReading U neg (steps+1) direction v) →
      let excess := proc.heat - bath.kT * (shannonEntropy proc.initial - shannonEntropy proc.final)
      0 ≤ excess ∧
        P.horMeasurer.temperature * P.horMeasurer.η * P.horMeasurer.deltaA k +
          (∑ i, residual i) + (∑ i, out i * (1 - (direction i ⬝ᵥ k) ^ 2)) =
        (repack P).stepRun.totalHeat - bath.kT * shannonEntropy record +
          reservoirLoss bath level q + excess := by
  intro bath words record start finish q gain proc init final pos neg f packets residual matchFlux
  have stress := (wave_probe_iff P.horMeasurer U hd pos neg (steps+1) direction).mp matchFlux
  have routes := wave_routes U conserve a b gain proc.heat phase unit steps
  exact routed_recovery ν P packets seed G t read ready level R hd k hk direction
    (traffic f normSq pos (steps+1) - traffic f normSq neg (steps+1))
    residual a b stress proc init final routes

#print axioms wave_recovery

open scoped ComplexConjugate

/-- Two inputs give the same energy readings and the same complex
cross terms on a specified set of ordered pairs. -/
def SameRecord (pairs : I → I → Prop) (x y : I → ℂ) : Prop :=
  (∀ i, normSq (x i) = normSq (y i)) ∧
  ∀ i j, pairs i j → x i * conj (x j) = y i * conj (y j)

omit [Fintype I] [DecidableEq I] in
theorem SameRecord.cross {pairs : I → I → Prop} {x y : I → ℂ}
    (h : SameRecord pairs x y) (i j : I) (obs : i = j ∨ pairs i j ∨ pairs j i) :
    x i * conj (x j) = y i * conj (y j) := by
  rcases obs with rfl|forward|back
  · rw [mul_conj,mul_conj,h.1]
  · exact h.2 _ _ forward
  · have eq := congrArg (starRingEnd ℂ) (h.2 _ _ back)
    simpa only [map_mul,conj_conj,mul_comm] using eq

def response (F : (I → ℂ) ≃ₗ[ℂ] (I → ℂ)) (j i : I) :=
  F (Pi.single i 1) j

private theorem expand_response (F : (I → ℂ) ≃ₗ[ℂ] (I → ℂ)) (x : I → ℂ) (j : I) :
    F x j = ∑ i, x i * response F j i := by
  have eq : ∑ i, x i • (Pi.single i (1 : ℂ) : I → ℂ) = x := by
    ext k
    simp [Finset.sum_apply,Pi.single_apply]
  conv_lhs => rw [← eq,map_sum,Finset.sum_apply]
  simp [map_smul,response]

/-- Exact dependency of one output cross term on a fixed input record.
The two tests with relative phases 1 and i isolate both quadratures. -/
theorem predict_cross_iff (F : (I → ℂ) ≃ₗ[ℂ] (I → ℂ)) (pairs : I → I → Prop) (j l : I) :
    (∀ x y, SameRecord pairs x y → F x j * conj (F x l) = F y j * conj (F y l)) ↔
      ∀ i k, response F j i ≠ 0 → response F l k ≠ 0 →
        i = k ∨ pairs i k ∨ pairs k i := by
  constructor
  · intro predict i k hi hk
    by_contra! h
    obtain ⟨ne,missing,rev⟩ := h
    have test (t : ℂ) :
        (response F j i + t * response F j k) * conj (response F l i + t * response F l k) =
        (response F j i - t * response F j k) * conj (response F l i - t * response F l k) := by
      let a : I → ℂ := Pi.single i 1
      let b : I → ℂ := t • (Pi.single k (1 : ℂ) : I → ℂ)
      have same : SameRecord pairs (a+b) (a-b) := by
        constructor
        · intro l
          by_cases hit : l = i
          · subst l
            simp [b,ne]
          · simp [a,hit]
        · intro l m seen
          have left : a l * conj (b m) = 0 := by
            by_cases li : l = i
            · subst l
              have mk : m ≠ k := fun eq => missing (eq ▸ seen)
              simp [b,mk]
            · simp [a,li]
          have right : b l * conj (a m) = 0 := by
            by_cases lk : l = k
            · subst l
              have mi : m ≠ i := fun eq => rev (eq ▸ seen)
              simp [a,mi]
            · simp [b,lk]
          simp only [Pi.add_apply,Pi.sub_apply,map_add,map_sub,mul_add,mul_sub,
            add_mul,sub_mul,left,right,add_zero,zero_add,sub_zero,zero_sub,sub_neg_eq_add]
      simpa [a,b,response] using predict _ _ same
    have realTest := test 1
    have imagTest := test Complex.I
    simp only [map_add,map_sub,map_mul,one_mul,Complex.conj_I] at realTest imagTest
    have diff : Complex.I * (response F j k * conj (response F l i) -
        response F j i * conj (response F l k)) = 0 := by
      linear_combination imagTest / 2
    have equal := (mul_eq_zero.mp diff).resolve_left Complex.I_ne_zero
    have zero : response F j i * conj (response F l k) = 0 := by
      linear_combination realTest / 4 - equal / 2
    exact mul_ne_zero hi (by simpa using hk : conj (response F l k) ≠ 0) zero
  · intro cover x y same
    rw [expand_response F x j,expand_response F x l,expand_response F y j,expand_response F y l,map_sum,map_sum,
      Finset.sum_mul,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hi : response F j i = 0
    · simp [hi]
    by_cases hk : response F l k = 0
    · simp [hk]
    rw [map_mul,map_mul]
    linear_combination response F j i * conj (response F l k) *
      same.cross i k (cover i k hi hk)

/-- With fixed comparisons and arbitrary inputs, including zeros,
every pair that contributes to a common output must be compared.
Either orientation suffices. -/
theorem predict_energy_iff (F : (I → ℂ) ≃ₗ[ℂ] (I → ℂ)) (pairs : I → I → Prop) :
    (∀ x y, SameRecord pairs x y → ∀ j, normSq (F x j) = normSq (F y j)) ↔
      ∀ j i k, response F j i ≠ 0 → response F j k ≠ 0 →
        i = k ∨ pairs i k ∨ pairs k i := by
  constructor
  · intro predict j
    apply (predict_cross_iff F pairs j j).mp
    intro x y same
    rw [mul_conj,mul_conj,predict x y same j]
  · intro cover x y same j
    have eq := (predict_cross_iff F pairs j j).mpr (cover j) x y same
    rwa [mul_conj,mul_conj,Complex.ofReal_inj] at eq

#print axioms predict_cross_iff
#print axioms predict_energy_iff

/-- A fixed record predicts its own evolution through any number of
interactions exactly when it covers the inputs to every recorded pair,
including the diagonal energy readings. -/
theorem predict_iterates_iff (F : (I → ℂ) ≃ₗ[ℂ] (I → ℂ)) (pairs : I → I → Prop) :
    (∀ x y, SameRecord pairs x y → ∀ n : ℕ, SameRecord pairs (F^[n] x) (F^[n] y)) ↔
      ∀ j l, j = l ∨ pairs j l → ∀ i k, response F j i ≠ 0 → response F l k ≠ 0 →
        i = k ∨ pairs i k ∨ pairs k i := by
  constructor
  · intro run j l obs
    apply (predict_cross_iff F pairs j l).mp
    intro x y h
    exact (run x y h 1).cross j l (obs.imp_right Or.inl)
  · intro cover x y same n
    induction n with
    | zero => exact same
    | succ n ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      exact ⟨(predict_energy_iff F pairs).mpr (fun j => cover j j (Or.inl rfl)) _ _ ih,
        fun j l pair => (predict_cross_iff F pairs j l).mpr (cover j l (Or.inr pair)) _ _ ih⟩

omit [Fintype I] [DecidableEq I] in
/-- If the record chooses a live reference after reading the energies,
one comparison to that reference per other channel suffices for every
linear interaction. This statement needs no preselected mixing matrix. -/
theorem live_reference (x y : I → ℂ) (r : I) (live : x r ≠ 0)
    (same : SameRecord (fun i j => i = r ∧ j ≠ r) x y) :
    (∃ z : ℂ, normSq z = 1 ∧ y = z • x) ∧
    ∀ F : (I → ℂ) →ₗ[ℂ] (I → ℂ), ∀ i j,
      F x i * conj (F x j) = F y i * conj (F y j) := by
  let z := conj (x r) / conj (y r)
  have nz : normSq (y r) ≠ 0 := by rw [← same.1 r]; simpa using live
  have unit : normSq z = 1 := by
    rw [normSq_div,normSq_conj,normSq_conj,same.1 r,div_self nz]
  have eq : y = z • x := by
    funext i
    have cross := same.cross i r (by
      by_cases h : i = r
      · exact Or.inl h
      · exact Or.inr (Or.inr ⟨rfl,h⟩))
    have ne : conj (y r) ≠ 0 := by simpa using nz
    change y i = (conj (x r) / conj (y r)) * x i
    rw [div_mul_eq_mul_div,eq_div_iff ne,mul_comm (conj (x r))]
    exact cross.symm
  refine ⟨⟨z,unit,eq⟩,fun F i j => ?_⟩
  have h : z * conj z = 1 := by rw [mul_conj,unit,ofReal_one]
  conv_rhs => rw [eq,map_smul,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,map_mul]
  linear_combination -F x i * conj (F x j) * h

#print axioms predict_iterates_iff
#print axioms live_reference

omit [DecidableEq I] in
private theorem normalized_error (a b : I → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (ua : ∑ i, a i ^ 2 = 1) (ub : ∑ i, b i ^ 2 = 1)
    {t s δ : ℝ} (ht : 0 < t) (hd : 0 ≤ δ)
    (err : ∑ i, (s * b i - t * a i) ^ 2 ≤ δ ^ 2 * t ^ 2) :
    ∑ i, |b i ^ 2 - a i ^ 2| ≤ 2 * δ := by
  let f := ∑ i, b i * a i
  have expansion (u v : ℝ) :
      ∑ i, (u * b i - v * a i) ^ 2 = u ^ 2 + v ^ 2 - 2 * u * v * f := by
    simp_rw [show ∀ i, (u * b i - v * a i) ^ 2 =
      u ^ 2 * b i ^ 2 + v ^ 2 * a i ^ 2 - 2 * u * v * (b i * a i) from fun i => by ring]
    rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
      ← Finset.mul_sum,ua,ub,mul_one,mul_one]
  rw [expansion] at err
  have gap : 1 - f ^ 2 ≤ δ ^ 2 := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos ht)
    nlinarith only [err,sq_nonneg (s - t * f)]
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => |b i - a i|) (fun i => b i + a i)
  have diff (i) : |b i - a i| * (b i + a i) = |b i ^ 2 - a i ^ 2| := by
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (hb i) (ha i)),mul_comm]
  have low := expansion 1 1
  have high := expansion 1 (-1)
  simp only [one_mul,neg_one_mul,sub_neg_eq_add] at low high
  simp only [diff,sq_abs,low,high] at cs
  nlinarith only [cs,gap,hd]

/-- The diagonal entry is the measured reference energy. Each other
entry is one complex comparison with the same reference. -/
def comparisons (x : I → ℂ) (r : I) := conj (x r) • x

omit [DecidableEq I] in
private theorem comparison_energy (x : I → ℂ) (r : I)
    (unit : ∑ i, normSq (x i) = 1) :
    ∑ i, normSq (comparisons x r i) = normSq (x r) := by
  simp only [comparisons,Pi.smul_apply,smul_eq_mul,normSq_mul,normSq_conj,
    ← Finset.mul_sum,unit,mul_one]


omit [DecidableEq I] in
private theorem stable_observation
    (x c : I → ℂ) (r : I) (unit : ∑ i, normSq (x i) = 1) (live : x r ≠ 0)
    {δ : ℝ} (hd : 0 ≤ δ) (small : δ < 1)
    (noise : ∑ i, normSq (c i - comparisons x r i) ≤ δ ^ 2 * normSq (x r)) :
    let mass := ∑ i, normSq (c i)
    0 < mass ∧ ∀ {O : Type} [Fintype O] (T : (I → ℂ) → (O → ℂ)),
      (∀ v, ∑ i, normSq (T v i) = ∑ i, normSq (v i)) →
      T (c - comparisons x r) = T c - conj (x r) • T x →
      ∑ i, |normSq (T c i) / mass - normSq (T x i)| ≤ 2 * δ := by
  intro mass
  have pos : 0 < normSq (x r) := by rw [normSq_eq_norm_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr live)
  have nonzero : 0 < mass := by
    by_contra! h
    have zero (i) : c i = 0 := by
      apply normSq_eq_zero.mp
      exact le_antisymm ((Finset.single_le_sum (f := fun j => normSq (c j))
        (fun j _ => normSq_nonneg _) (Finset.mem_univ i)).trans h) (normSq_nonneg _)
    simp only [zero,zero_sub,normSq_neg,comparison_energy x r unit] at noise
    exact (not_lt.mpr noise) (mul_lt_of_lt_one_left pos (by nlinarith))
  refine ⟨nonzero,?_⟩
  intro O inst T keep linear
  let s := Real.sqrt mass
  have hs : 0 < s := Real.sqrt_pos.mpr nonzero
  have ss : s ^ 2 = mass := Real.sq_sqrt nonzero.le
  let a := fun i => ‖T x i‖
  let b := fun i => ‖T c i‖ / s
  have ua : ∑ i, a i ^ 2 = 1 := by simp only [a,← normSq_eq_norm_sq,keep,unit]
  have power (i) : b i ^ 2 = normSq (T c i) / mass := by
    unfold b
    rw [div_pow,ss,normSq_eq_norm_sq]
  have ub : ∑ i, b i ^ 2 = 1 := by
    simp only [power,← Finset.sum_div,keep]
    exact div_self nonzero.ne'
  have err : ∑ i, (s * b i - ‖x r‖ * a i) ^ 2 ≤ δ ^ 2 * ‖x r‖ ^ 2 := by
    have h := keep (c - comparisons x r)
    rw [linear] at h
    rw [← normSq_eq_norm_sq]
    refine le_trans (Finset.sum_le_sum ?_) (h.le.trans noise)
    intro i _
    simp only [b,a,mul_div_cancel₀ _ hs.ne',Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
      normSq_eq_norm_sq]
    have bound := abs_norm_sub_norm_le (T c i) (conj (x r) * T x i)
    rw [norm_mul,norm_conj] at bound
    exact sq_le_sq.mpr (bound.trans (le_abs_self _))
  have tv := normalized_error a b (fun _ => norm_nonneg _)
    (fun _ => div_nonneg (norm_nonneg _) hs.le) ua ub (norm_pos_iff.mpr live) hd err
  simpa only [power,a,← normSq_eq_norm_sq] using tv

omit [DecidableEq I] in
/-- Normalize the measured comparison vector by its own energy. For any
number of exact lossless updates, total variation in output energies is
at most the relative Euclidean error of the initial comparisons. -/
theorem stable_prediction (F : (I → ℂ) ≃ₗ[ℂ] (I → ℂ))
    (conserve : ∀ x, ∑ i, normSq (F x i) = ∑ i, normSq (x i))
    (x c : I → ℂ) (r : I) (unit : ∑ i, normSq (x i) = 1) (live : x r ≠ 0)
    {δ : ℝ} (hd : 0 ≤ δ) (small : δ < 1)
    (noise : ∑ i, normSq (c i - comparisons x r i) ≤ δ ^ 2 * normSq (x r)) :
    let mass := ∑ i, normSq (c i)
    0 < mass ∧ ∀ n : ℕ, ∑ i, |normSq (F^[n] c i) / mass - normSq (F^[n] x i)| ≤ 2 * δ := by
  have stable := stable_observation x c r unit live hd small noise
  refine ⟨stable.1,fun n => ?_⟩
  have keep (v : I → ℂ) : ∑ i, normSq (F^[n] v i) = ∑ i, normSq (v i) := by
    induction n with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply',conserve,ih]
  have linear : F^[n] (c - comparisons x r) = F^[n] c - conj (x r) • F^[n] x := by
    clear keep
    induction n with
    | zero => rfl
    | succ k ih => simp only [Function.iterate_succ_apply',ih,map_sub,map_smul]
  exact stable.2 (F^[n]) keep linear

#print axioms stable_prediction

variable [Nonempty I]

/-- Selection uses the measured energies only. -/
def reference (reading : I → ℝ) : I :=
  (Finset.exists_max_image Finset.univ reading Finset.univ_nonempty).choose

omit [DecidableEq I] in
theorem reference_bound (x : I → ℂ) (reading : I → ℝ)
    (unit : ∑ i, normSq (x i) = 1) {ε : ℝ}
    (accuracy : ∀ i, |reading i - normSq (x i)| ≤ ε) :
    1 / (Fintype.card I : ℝ) - 2 * ε ≤ normSq (x (reference reading)) := by
  let r := reference reading
  have top : ∀ i, reading i ≤ reading r := fun i =>
    (Finset.exists_max_image Finset.univ reading Finset.univ_nonempty).choose_spec.2
      i (Finset.mem_univ _)
  have bound : ∑ i, normSq (x i) ≤ ∑ _i : I, (normSq (x r) + 2 * ε) := by
    refine Finset.sum_le_sum fun i _ => ?_
    linarith [(abs_sub_le_iff.mp (accuracy i)).2,(abs_sub_le_iff.mp (accuracy r)).1,top i]
  rw [unit,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm] at bound
  exact sub_le_iff_le_add.mpr ((div_le_iff₀ (by exact_mod_cast Fintype.card_pos (α := I))).mpr bound)

omit [DecidableEq I] in
/-- Uniform guarantee for the strongest measured channel. Only the
initial readings are noisy. Every subsequent update uses the same
specified lossless linear map. -/
theorem adaptive_prediction (x : I → ℂ) (reading : I → ℝ)
    (unit : ∑ i, normSq (x i) = 1) {ε δ : ℝ}
    (accuracy : ∀ i, |reading i - normSq (x i)| ≤ ε)
    (margin : 2 * ε < 1 / (Fintype.card I : ℝ)) (hd : 0 ≤ δ) (small : δ < 1)
    (c : I → ℂ) (noise : ∑ i, normSq (c i - comparisons x (reference reading) i) ≤
      δ ^ 2 * (1 / (Fintype.card I : ℝ) - 2 * ε)) :
    let mass := ∑ i, normSq (c i)
    0 < mass ∧ ∀ F : (I → ℂ) ≃ₗ[ℂ] (I → ℂ),
      (∀ y, ∑ i, normSq (F y i) = ∑ i, normSq (y i)) →
      ∀ n : ℕ, ∑ i, |normSq (F^[n] c i) / mass - normSq (F^[n] x i)| ≤ 2 * δ := by
  have bound := reference_bound x reading unit accuracy
  have live := mt normSq_eq_zero.mpr ((sub_pos.mpr margin).trans_le bound).ne'
  have err := noise.trans (mul_le_mul_of_nonneg_left bound (sq_nonneg δ))
  exact ⟨(stable_prediction (LinearEquiv.refl ℂ _) (fun _ => rfl) x c _ unit live hd small err).1,
    fun F keep => (stable_prediction F keep x c _ unit live hd small err).2⟩

#print axioms reference_bound
#print axioms adaptive_prediction

def launch (v : I → ℂ) : Network I ℂ :=
  (0,fun r => if r = 0 then v else 0)

/-- Include every emitted sample and every internal channel still
carrying amplitude. The finite output space grows with the horizon. -/
def snapshot (n : ℕ) (v : I → ℂ) :
    (I × Fin (n+1)) ⊕ (I × I) → ℂ :=
  let y := netRun (scatteringMap U) (launch v) (n+1)
  Sum.elim (fun p => y.2 (-1 - (p.2.val : ℤ)) p.1) (fun p => y.1 p.1 p.2)

omit [DecidableEq I] [Nonempty I] [Fintype I] in
private theorem net_linear (x y : Network I ℂ) (z : ℂ) (n : ℕ) :
    netRun (scatteringMap U) (x - z • y) n =
      netRun (scatteringMap U) x n - z • netRun (scatteringMap U) y n := by
  let f := scatteringMap U
  have step (p q : Network I ℂ) :
      networkStep f (p - z • q) = networkStep f p - z • networkStep f q := by
    have act (i) : U i (ports (p - z • q) i) = U i (ports p i) - z • U i (ports q i) := by
      rw [← map_smul,← map_sub]
      congr 1
      funext j
      cases j <;> rfl
    apply Prod.ext
    · funext i j
      exact congrFun (act j) (some i)
    · funext t i
      by_cases h : t+1 = 0
      · simp only [networkStep,Equiv.trans_apply,Equiv.coe_fn_mk,scatter,h,Function.update_self,
          Prod.snd_sub,Prod.smul_snd,Pi.sub_apply,Pi.smul_apply]
        exact congrFun (act i) none
      simp [networkStep,scatter,h]
  unfold netRun
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',
      Function.iterate_succ_apply',ih,step]

omit [DecidableEq I] [Nonempty I] in
theorem snapshot_energy (conserve : ∀ i p, ∑ j, normSq (U i p j) = ∑ j, normSq (p j))
    (n : ℕ) (v : I → ℂ) :
    ∑ i, normSq (snapshot U n v i) = ∑ i, normSq (v i) := by
  let f := scatteringMap U
  let x := launch v
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun i _ => node_balance f normSq x conserve (n+1) i)
  simp only [Finset.sum_add_distrib] at h
  have cancel := add_right_cancel (h.trans
    (congrArg ((∑ i, received normSq x (n+1) i) + ·) Finset.sum_comm))
  have start (i) : stock f normSq x 0 i = 0 := by simp [stock,netRun,x,launch]
  have entry (i) : received normSq x (n+1) i = normSq (v i) := by
    rw [received,Finset.sum_range_succ']
    simp [x,launch]
    exact Finset.sum_eq_zero fun j _ => by simp [show (j : ℤ) + 1 ≠ 0 by omega]
  simp only [start,sub_zero,entry] at cancel
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type,← cancel]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => Fin.sum_univ_eq_sum_range
      (fun r => normSq ((netRun f x (n+1)).2 (-1 - (r : ℤ)) i)) _

#print axioms snapshot_energy

omit [DecidableEq I] [Nonempty I] in
private theorem weighted_error (p q w : I → ℝ) (hp : ∑ i, p i = 1) (hq : ∑ i, q i = 1)
    {δ W : ℝ} (pos : 0 ≤ W) (hw : ∀ i, w i ∈ Set.Icc 0 W)
    (tv : ∑ i, |p i - q i| ≤ 2 * δ) :
    |(∑ i, p i * w i) - ∑ i, q i * w i| ≤ W * δ := by
  have eq : ∑ i, (p i - q i) * (2 * w i - W) =
      2 * ((∑ i, p i * w i) - ∑ i, q i * w i) := by
    simp_rw [show ∀ i, (p i - q i) * (2 * w i - W) =
        2 * (p i * w i - q i * w i) - W * (p i - q i) from fun i => by ring]
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,
      Finset.sum_sub_distrib,Finset.sum_sub_distrib,hp,hq,sub_self,mul_zero,sub_zero]
  have h : |∑ i, (p i - q i) * (2 * w i - W)| ≤ 2 * (W * δ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [mul_left_comm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left tv pos)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [abs_mul,mul_comm W]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    obtain ⟨lo,hi⟩ := hw i
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  rw [eq,abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
  linarith

omit [DecidableEq I] [Nonempty I] in
private theorem weighted_snapshot (v : I → ℂ) (n : ℕ) (u : I → Fin d → ℝ) (k : Fin d → ℝ) :
    ∑ i, normSq (snapshot U n v i) *
      Sum.elim (fun p : I × Fin (n+1) => (u p.1 ⬝ᵥ k) ^ 2) (fun _ => 0) i =
        waveReading U (launch v) (n+1) u k := by
  rw [wave_reading_eq,Fintype.sum_sum_type]
  simp only [Sum.elim_inr,mul_zero,Finset.sum_const_zero,add_zero]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [emitted,Finset.sum_mul]
  exact Fin.sum_univ_eq_sum_range
    (fun r => normSq ((netRun (scatteringMap U) (launch v) (n+1)).2 (-1 - (r : ℤ)) i) *
      (u i ⬝ᵥ k) ^ 2) _


omit [DecidableEq I] in
/-- Uniform error for the directional boundary receiver at any positive
observation horizon. Normalize by initial comparison energy, including
energy that has yet to exit. There is no lower bound on emitted energy. -/
theorem stable_wave_reading
    (conserve : ∀ i p, ∑ j, normSq (U i p j) = ∑ j, normSq (p j))
    (x : I → ℂ) (reading : I → ℝ) (unit : ∑ i, normSq (x i) = 1) {ε δ : ℝ}
    (accuracy : ∀ i, |reading i - normSq (x i)| ≤ ε)
    (margin : 2 * ε < 1 / (Fintype.card I : ℝ)) (hd : 0 ≤ δ) (small : δ < 1)
    (c : I → ℂ) (noise : ∑ i, normSq (c i - comparisons x (reference reading) i) ≤
      δ ^ 2 * (1 / (Fintype.card I : ℝ) - 2 * ε))
    (u : I → Fin d → ℝ) (k : Fin d → ℝ) {W : ℝ}
    (weights : ∀ i, (u i ⬝ᵥ k) ^ 2 ≤ W) :
    let mass := ∑ i, normSq (c i)
    0 < mass ∧ ∀ n : ℕ, |waveReading U (launch c) (n+1) u k / mass -
      waveReading U (launch x) (n+1) u k| ≤ W * δ := by
  intro mass
  have bound := reference_bound x reading unit accuracy
  have live := mt normSq_eq_zero.mpr ((sub_pos.mpr margin).trans_le bound).ne'
  have err := noise.trans (mul_le_mul_of_nonneg_left bound (sq_nonneg δ))
  have stable := stable_observation x c _ unit live hd small err
  refine ⟨stable.1,fun n => ?_⟩
  let z := conj (x (reference reading))
  have lin : snapshot U n (c - comparisons x (reference reading)) =
      snapshot U n c - z • snapshot U n x := by
    have eq : launch (c - comparisons x (reference reading)) = launch c - z • launch x := by
      apply Prod.ext
      · simp [launch]
      · funext t
        by_cases h : t = 0 <;> simp [launch,h,comparisons,z]
    funext j
    simp only [snapshot,eq,net_linear]
    cases j <;> rfl
  have keep := snapshot_energy U conserve n
  have tv := stable.2 (snapshot U n) keep lin
  let w : (I × Fin (n+1)) ⊕ (I × I) → ℝ :=
    Sum.elim (fun p => (u p.1 ⬝ᵥ k) ^ 2) (fun _ => 0)
  have pos := (sq_nonneg _).trans (weights (reference reading))
  have hw (j) : w j ∈ Set.Icc 0 W := by
    cases j with
    | inl p => exact ⟨sq_nonneg _,weights p.1⟩
    | inr p => exact ⟨le_rfl,pos⟩
  have h := weighted_error (fun j => normSq (snapshot U n c j) / mass)
    (fun j => normSq (snapshot U n x j)) w
    (by rw [← Finset.sum_div,keep]; exact div_self stable.1.ne')
    ((keep x).trans unit) pos hw tv
  unfold w at h
  simp only [div_mul_eq_mul_div,← Finset.sum_div,weighted_snapshot] at h
  exact h

#print axioms stable_wave_reading

section Escape

private def delayed (v : I → ℂ) (r : ℕ) : Network I ℂ :=
  (0,fun t => if t = (r : ℤ) then v else 0)

omit [Fintype I] [DecidableEq I] [Nonempty I] in
private theorem delay_run (v : I → ℂ) (r : ℕ) :
    netRun (scatteringMap U) (delayed v r) r = launch v := by
  induction r with
  | zero => simp [netRun,delayed,launch]
  | succ r ih =>
    have port (i) : ports (delayed v (r+1)) i = 0 := by
      funext j
      cases j <;> simp [ports,delayed,show (0 : ℤ) ≠ (r : ℤ) + 1 by omega]
    have step : networkStep (scatteringMap U) (delayed v (r+1)) = delayed v r := by
      apply Prod.ext
      · funext i j
        change U j (ports _ j) (some i) = 0
        rw [port,map_zero]
        rfl
      · funext t i
        change (netRun (scatteringMap U) (delayed v (r+1)) (0+1)).2 t i = _
        rw [next_stream]
        by_cases h : t + 1 = 0
        · rw [h,Function.update_self]
          change U i (ports (delayed v (r+1)) i) none = _
          rw [port,map_zero]
          simp [delayed,show t ≠ (r : ℤ) by omega]
        rw [Function.update_of_ne h]
        simp [netRun,delayed]
    unfold netRun at *
    rw [Function.iterate_succ_apply,step,ih]

omit [Fintype I] [DecidableEq I] [Nonempty I] in
private def propagation (n : ℕ) : Network I ℂ →ₗ[ℂ] Network I ℂ where
  toFun := fun x => netRun (scatteringMap U) x n
  map_add' x y := by simpa using net_linear U x y (-1) n
  map_smul' z y := by
    have zero := net_linear U 0 0 1 n
    simp only [one_smul,sub_self] at zero
    simpa [zero] using net_linear U 0 y (-z) n

private def train (v : I → ℂ) (n : ℕ) (c : ℕ → ℂ) : Network I ℂ :=
  ∑ r ∈ Finset.range n, c r • delayed v r

omit [Fintype I] [DecidableEq I] [Nonempty I] in
private theorem train_output (v : I → ℂ) (n : ℕ) (c : ℕ → ℂ) (i j : I) :
    (netRun (scatteringMap U) (train v n c) n).1 i j =
      ∑ r ∈ Finset.range n, c r * (netRun (scatteringMap U) (launch v) (n-r)).1 i j := by
  change (propagation U n (train v n c)).1 i j = _
  rw [train,map_sum]
  simp only [map_smul,Prod.fst_sum,Prod.smul_fst,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  refine Finset.sum_congr rfl fun r hr => ?_
  have eq : propagation U n (delayed v r) = netRun (scatteringMap U) (launch v) (n-r) := by
    change netRun _ _ _ = _
    have h := delay_run U v r
    unfold netRun at *
    conv_lhs => rw [← Nat.sub_add_cancel (Finset.mem_range.mp hr).le,Function.iterate_add_apply,h]
  rw [eq]

omit [DecidableEq I] [Nonempty I] in
private theorem train_input (v : I → ℂ)
    (n : ℕ) (c : ℕ → ℂ) :
    ∑ i, received normSq (train v n c) n i = (∑ r ∈ Finset.range n, normSq (c r)) * ∑ i, normSq (v i) := by
  unfold received
  rw [Finset.sum_comm,Finset.sum_mul]
  refine Finset.sum_congr rfl fun r hr => ?_
  have eq : (train v n c).2 r = c r • v := by
    simp only [train,Prod.snd_sum,Prod.smul_snd,Finset.sum_apply,Pi.smul_apply,delayed,
      Int.natCast_inj,smul_ite,smul_zero,Finset.sum_ite_eq,hr,ite_true]
  simp only [eq,Pi.smul_apply,smul_eq_mul,normSq_mul,← Finset.mul_sum]


omit [DecidableEq I] [Nonempty I] in
private theorem empty_balance (conserve : ∀ i p, ∑ j, normSq (U i p j) = ∑ j, normSq (p j))
    (x : Network I ℂ) (empty : x.1 = 0) (n : ℕ) :
    (∑ i, emitted (scatteringMap U) normSq x n i) +
      (∑ i, stock (scatteringMap U) normSq x n i) = ∑ i, received normSq x n i := by
  let f := scatteringMap U
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun i _ => node_balance f normSq x conserve n i)
  have start (i) : stock f normSq x 0 i = 0 := by simp [stock,netRun,empty]
  simp only [start,sub_zero,Finset.sum_add_distrib] at h
  exact add_right_cancel (h.trans
    (congrArg ((∑ i, received normSq x n i) + ·) Finset.sum_comm))

omit [DecidableEq I] [Nonempty I] in
/-- Send delayed copies with coefficients conjugate to the response
of one channel. Its final amplitude is the sum of the impulse energies.
Its energy cannot exceed that of the entire input train. -/
theorem channel_residence (conserve : ∀ i p, ∑ j, normSq (U i p j) = ∑ j, normSq (p j))
    (v : I → ℂ) (n : ℕ) (i j : I) :
    ∑ r ∈ Finset.range n, normSq ((netRun (scatteringMap U) (launch v) (r+1)).1 i j) ≤ ∑ l, normSq (v l) := by
  let f := scatteringMap U
  let h := fun r => (netRun f (launch v) r).1 i j
  let c := fun r => conj (h (n-r))
  let x := train v n c
  let e := ∑ r ∈ Finset.range n, normSq (h (n-r))
  have balance := empty_balance U conserve x (by simp [x,train,Prod.fst_sum,delayed]) n
  have inp : ∑ k, received normSq x n k = e * ∑ l, normSq (v l) := by
    rw [train_input v]
    simp only [e,c,normSq_conj]
  have final : (netRun f x n).1 i j = (e : ℂ) := by
    rw [train_output U v n c,ofReal_sum]
    exact Finset.sum_congr rfl fun r _ =>
      (mul_comm _ _).trans (mul_conj (h (n-r)))
  have cap : e * e ≤ e * ∑ l, normSq (v l) := by
    rw [← normSq_ofReal,← final]
    have one : normSq ((netRun f x n).1 i j) ≤ stock f normSq x n i :=
      Finset.single_le_sum (f := fun l => normSq ((netRun f x n).1 i l))
        (fun _ _ => normSq_nonneg _) (Finset.mem_univ _)
    have all : stock f normSq x n i ≤ ∑ l, stock f normSq x n l :=
      Finset.single_le_sum (f := stock f normSq x n)
        (fun _ _ => Finset.sum_nonneg fun _ _ => normSq_nonneg _) (Finset.mem_univ _)
    refine (one.trans all).trans ?_
    exact (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => normSq_nonneg _)).trans_eq (balance.trans inp)
  rw [← Finset.sum_range_reflect]
  refine le_trans (b := e) ?_ (by
    have pos : 0 ≤ ∑ l, normSq (v l) := Finset.sum_nonneg fun _ _ => normSq_nonneg _
    by_contra! h
    exact (not_lt.mpr cap) (mul_lt_mul_of_pos_left h (pos.trans_lt h)))
  exact le_of_eq (Finset.sum_congr rfl fun r hr => by
    rw [show n - 1 - r + 1 = n - r by have := Finset.mem_range.mp hr; omega])

#print axioms channel_residence

def remaining (v : I → ℂ) (n : ℕ) :=
  ∑ i, stock (scatteringMap U) normSq (launch v) n i

def escaped (v : I → ℂ) (n : ℕ) :=
  ∑ i, emitted (scatteringMap U) normSq (launch v) n i

omit [DecidableEq I] [Nonempty I] in
theorem pulse_balance (conserve : ∀ i p, ∑ j, normSq (U i p j) = ∑ j, normSq (p j))
    (v : I → ℂ) (n : ℕ) :
    escaped U v (n+1) + remaining U v (n+1) = ∑ i, normSq (v i) := by
  refine (empty_balance U conserve (launch v) rfl (n+1)).trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [received,Finset.sum_range_succ']
  simp [launch]
  exact Finset.sum_eq_zero fun j _ => by simp [show (j : ℤ) + 1 ≠ 0 by omega]

omit [DecidableEq I] [Nonempty I] in
theorem residence_bound (conserve : ∀ i p, ∑ j, normSq (U i p j) = ∑ j, normSq (p j))
    (v : I → ℂ) (n : ℕ) :
    ∑ r ∈ Finset.range n, remaining U v (r+1) ≤ (Fintype.card I : ℝ) ^ 2 * ∑ l, normSq (v l) := by
  unfold remaining stock
  rw [Finset.sum_comm]
  refine le_trans (b := ∑ _i : I, ∑ _j : I, ∑ l, normSq (v l)) ?_ (by simp [sq,mul_assoc])
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun j _ => channel_residence U conserve v n i j

omit [DecidableEq I] [Nonempty I] in
/-- Uniform in the scattering matrices. Only a single externally
launched pulse is considered, with no energy initially inside. -/
theorem escape_bound (conserve : ∀ i p, ∑ j, normSq (U i p j) = ∑ j, normSq (p j))
    (v : I → ℂ) (n : ℕ) :
    (n : ℝ) * ((∑ l, normSq (v l)) - escaped U v n) ≤ (Fintype.card I : ℝ) ^ 2 * ∑ l, normSq (v l) := by
  have mono : Monotone (escaped U v) := by
    apply monotone_nat_of_le_succ
    intro m
    refine Finset.sum_le_sum fun i _ => ?_
    rw [emitted_succ]
    exact le_add_of_nonneg_right (normSq_nonneg _)
  rw [← nsmul_eq_mul,← Finset.card_range n,← Finset.sum_const,Finset.card_range]
  refine le_trans (Finset.sum_le_sum ?_) (residence_bound U conserve v n)
  intro r hr
  have eq := pulse_balance U conserve v r
  linarith [mono (show r+1 ≤ n from Finset.mem_range.mp hr)]

omit [DecidableEq I] [Nonempty I] in
theorem complete_escape (conserve : ∀ i p, ∑ j, normSq (U i p j) = ∑ j, normSq (p j))
    (v : I → ℂ) :
    Filter.Tendsto (escaped U v) Filter.atTop (nhds (∑ l, normSq (v l))) := by
  have summable : Summable (fun r => remaining U v (r+1)) :=
    summable_of_sum_range_le (fun _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => normSq_nonneg _) (residence_bound U conserve v)
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  have h := (tendsto_const_nhds (x := (∑ l, normSq (v l)))).sub summable.tendsto_atTop_zero
  rw [sub_zero] at h
  refine h.congr' (Filter.Eventually.of_forall fun n => ?_)
  change (∑ l, normSq (v l)) - remaining U v (n+1) = escaped U v (n+1)
  linarith [pulse_balance U conserve v n]

#print axioms residence_bound
#print axioms escape_bound
#print axioms complete_escape

omit [Nonempty I] in
/-- The two wave experiments used for recovery. With unit directional
weights the boundary reading difference tends to the entire signed
injection. This does not assume either contribution is positive. -/
theorem wave_escape (conserve : ∀ i p, ∑ j, normSq (U i p j) = ∑ j, normSq (p j))
    (a b : I) (gain heat : ℝ) (phase : I → ℂ) (unit : ∀ i, normSq (phase i) = 1)
    (u : I → Fin d → ℝ) (k : Fin d → ℝ) (cal : ∀ i, (u i ⬝ᵥ k) ^ 2 = 1) :
    Filter.Tendsto (fun n => waveReading U (wave a b gain heat phase) n u k -
      waveReading U (wave a b (-gain) (-heat) phase) n u k)
      Filter.atTop (nhds (gain + heat)) := by
  let v := fun g h => (wave a b g h phase).2 0
  have eq (g h : ℝ) : wave a b g h phase = launch (v g h) := by
    ext t i <;> simp [v,wave,launch]
    split <;> rfl
  have mass (g h : ℝ) (i : I) :
      normSq (v g h i) = max ((if i = a then g else 0) + (if i = b then h else 0)) 0 := by
    simpa only [received,Nat.zero_add,Finset.range_one,Finset.sum_singleton,Nat.cast_zero,v] using
      wave_input a b g h phase unit 0 i
  have total : (∑ i, normSq (v gain heat i)) - ∑ i, normSq (v (-gain) (-heat) i) =
      gain + heat := by
    rw [← Finset.sum_sub_distrib]
    refine Eq.trans (b := ∑ i, ((if i = a then gain else 0) + (if i = b then heat else 0)))
      (Finset.sum_congr rfl ?_) (by simp [Finset.sum_add_distrib])
    intro i _
    rw [mass,mass]
    split_ifs <;> simp only [max_def] <;> split_ifs <;> linarith
  have limit := (complete_escape U conserve (v gain heat)).sub
    (complete_escape U conserve (v (-gain) (-heat)))
  rw [total] at limit
  simp only [eq,wave_reading_eq,cal,mul_one]
  exact limit

#print axioms wave_escape

omit [DecidableEq I] [Nonempty I] in
/-- Opposite phases cancel the interference term in every directional
trace, even with a continuing input stream. The entire background must
be the same in both runs. -/
theorem opposite_readings (b v : Network I ℂ) (n : ℕ) (u : I → Fin d → ℝ)
    (k : Fin d → ℝ) :
    waveReading U (b+v) n u k + waveReading U (b-v) n u k =
      2 * (waveReading U b n u k + waveReading U v n u k) := by
  have plus : netRun (scatteringMap U) (b+v) n =
      netRun (scatteringMap U) b n + netRun (scatteringMap U) v n :=
    map_add (propagation U n) b v
  have minus : netRun (scatteringMap U) (b-v) n =
      netRun (scatteringMap U) b n - netRun (scatteringMap U) v n :=
    map_sub (propagation U n) b v
  unfold waveReading
  simp only [plus,minus,Prod.snd_add,Prod.snd_sub,Pi.add_apply,Pi.sub_apply,
    ← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => ?_
  rw [mul_add,mul_sub,normSq_add,normSq_sub]
  ring

/-- Two phase pairs compare signed inputs without measuring the
background separately. -/
def contrast (b v w : Network I ℂ) (n : ℕ) (u : I → Fin d → ℝ) (k : Fin d → ℝ) :=
  ((waveReading U (b+v) n u k + waveReading U (b-v) n u k) -
   (waveReading U (b+w) n u k + waveReading U (b-w) n u k)) / 2

omit [DecidableEq I] [Nonempty I] in
theorem contrast_eq (b v w : Network I ℂ) (n : ℕ) (u : I → Fin d → ℝ)
    (k : Fin d → ℝ) :
    contrast U b v w n u k = waveReading U v n u k - waveReading U w n u k := by
  rw [contrast,opposite_readings,opposite_readings]
  ring

omit [Nonempty I] in
theorem contrast_escape (conserve : ∀ i p, ∑ j, normSq (U i p j) = ∑ j, normSq (p j))
    (background : Network I ℂ) (a b : I) (gain heat : ℝ)
    (phase : I → ℂ) (unit : ∀ i, normSq (phase i) = 1)
    (u : I → Fin d → ℝ) (k : Fin d → ℝ) (cal : ∀ i, (u i ⬝ᵥ k) ^ 2 = 1) :
    Filter.Tendsto (fun n => contrast U background (wave a b gain heat phase)
      (wave a b (-gain) (-heat) phase) n u k) Filter.atTop (nhds (gain + heat)) := by
  simp only [contrast_eq]
  exact wave_escape U conserve a b gain heat phase unit u k cal

#print axioms contrast_eq
#print axioms contrast_escape

def held (b : Network I ℂ) (n : ℕ) := ∑ i, stock (scatteringMap U) normSq b n i
def released (b : Network I ℂ) (n : ℕ) := ∑ i, emitted (scatteringMap U) normSq b n i

omit [DecidableEq I] [Nonempty I] in
private theorem interference (b v : Network I ℂ) (n : ℕ) :
    (held U (b+v) n - held U b n - held U v n) ^ 2 ≤ 4 * (held U b n * held U v n) := by
  let amp (x : Network I ℂ) (p : I × I) := (propagation U n x).1 p.1 p.2
  have total (x) : held U x n = ∑ p, normSq (amp x p) := by
    rw [Fintype.sum_prod_type]
    rfl
  have mix : held U (b+v) n - held U b n - held U v n =
      2 * ∑ p, (amp b p * conj (amp v p)).re := by
    rw [total,total,total,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    have eq : amp (b+v) p = amp b p + amp v p := by simp [amp]
    rw [eq,normSq_add]
    ring
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun p => ‖amp b p‖) (fun p => ‖amp v p‖)
  rw [mix,mul_pow,total,total]
  simp only [normSq_eq_norm_sq]
  rw [show (2 : ℝ) ^ 2 = 4 by norm_num]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine le_trans (sq_le_sq.mpr ?_) cs
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_trans (Finset.sum_le_sum ?_) (le_abs_self _))
  intro p _
  simpa only [norm_mul,norm_conj] using abs_re_le_norm (amp b p * conj (amp v p))

omit [DecidableEq I] [Nonempty I] in
private theorem loaded_balance (conserve : ∀ i p, ∑ j, normSq (U i p j) = ∑ j, normSq (p j))
    (x : Network I ℂ) (n : ℕ) :
    released U x n + held U x n = held U x 0 + ∑ i, received normSq x n i := by
  let f := scatteringMap U
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun i _ => node_balance f normSq x conserve n i)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib] at h
  have eq := add_right_cancel (h.trans
    (congrArg ((∑ i, received normSq x n i) + ·) Finset.sum_comm))
  unfold released held
  unfold f at eq
  linarith

omit [DecidableEq I] [Nonempty I] in
theorem preload_bound (conserve : ∀ i p, ∑ j, normSq (U i p j) = ∑ j, normSq (p j))
    (b : Network I ℂ) (quiet : ∀ r : ℕ, b.2 r = 0) (v : I → ℂ) (n : ℕ) :
    (released U (b + launch v) n - released U b n - escaped U v n) ^ 2 ≤
      4 * (held U b 0 * remaining U v n) := by
  have rb := loaded_balance U conserve b n
  have rx := loaded_balance U conserve (b+launch v) n
  have rv := loaded_balance U conserve (launch v) n
  have empty : held U (launch v) 0 = 0 := by simp [held,stock,netRun,launch]
  have same : held U (b+launch v) 0 = held U b 0 := by simp [held,stock,netRun,launch]
  have quiet₀ (i) : received normSq b n i = 0 := by simp [received,quiet]
  have fresh (i) : received normSq (b+launch v) n i = received normSq (launch v) n i := by
    simp [received,quiet]
  simp only [quiet₀,Finset.sum_const_zero,add_zero] at rb
  simp only [fresh,same] at rx
  have cap : held U b n ≤ held U b 0 :=
    (le_add_of_nonneg_left (show 0 ≤ released U b n from Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => normSq_nonneg _)).trans_eq rb
  have eq : released U (b+launch v) n - released U b n - released U (launch v) n =
      -(held U (b+launch v) n - held U b n - held U (launch v) n) := by linarith
  change (_ - _ - released U (launch v) n) ^ 2 ≤ _
  rw [eq,neg_sq]
  exact (interference U b (launch v) n).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right cap (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => normSq_nonneg _)) (by norm_num))

#print axioms preload_bound

omit [DecidableEq I] [Nonempty I] in
/-- With no ongoing input, one baseline subtraction suffices in the
limit. The energy already present need never leave the network. -/
theorem preload_escape (conserve : ∀ i p, ∑ j, normSq (U i p j) = ∑ j, normSq (p j))
    (b : Network I ℂ) (quiet : ∀ r : ℕ, b.2 r = 0) (v : I → ℂ) :
    Filter.Tendsto (fun n => released U (b+launch v) n - released U b n)
      Filter.atTop (nhds (∑ i, normSq (v i))) := by
  have summable : Summable (fun r => remaining U v (r+1)) :=
    summable_of_sum_range_le (fun _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => normSq_nonneg _) (residence_bound U conserve v)
  have tail : Filter.Tendsto (remaining U v) Filter.atTop (nhds 0) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mp summable.tendsto_atTop_zero
  have bound := ((tail.const_mul (held U b 0)).const_mul 4).sqrt
  simp only [mul_zero,Real.sqrt_zero] at bound
  let err := fun n => released U (b+launch v) n - released U b n - escaped U v n
  have vanish : Filter.Tendsto err Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm (fun n => ?_) bound
    rw [Real.norm_eq_abs,← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (preload_bound U conserve b quiet v n)
  have total := vanish.add (complete_escape U conserve v)
  rw [zero_add] at total
  simpa only [err,sub_add_cancel] using total

#print axioms preload_escape
end Escape
omit [SFinite ν] [MeasurableSpace B] [MeasurableSingletonClass B] [Nonempty I] in
/-- A common repeatable background cancels. The remaining probe discrepancy
bounds the corrected area in heat units at any finite readout depth. -/
theorem contrast_recovery_error (seed : B) (G : Equiv.Perm ((Word P × B) × Y))
    (t : ℕ) (read : Word P → C) (ready : M) (level : Z → ℝ)
    (R : C → Equiv.Perm (((Word P × B) × Y) × Z × M))
    (hd : 3 ≤ P.horDim) (k : Fin P.horDim → ℝ) (hk : IsNull k)
    (direction : I → Fin P.horDim → ℝ) (a b : I)
    (conserve : ∀ i x, ∑ j, normSq (U i x j) = ∑ j, normSq (x j))
    (phase : I → ℂ) (unit : ∀ i, normSq (phase i) = 1) (steps : ℕ)
    (bg : Network I ℂ) {ε : ℝ} (nonneg : 0 ≤ ε) :
    let bath := P.horMeasurer.bath
    let words : ProbDist (Word P) := (repack P).pA
    let record := pushDist read words
    let start := pushDist (fun x : Word P × Y =>
      (read x.1,G^[t] ((x.1,seed),x.2))) (words.prod (bathLaw ν))
    let finish := record.prod ((ProbDist.pointMass ((0 : Word P),seed)).prod (bathLaw ν))
    let q := ((start.prod (ProbDist.pointMass ready)).prod (gibbs bath level)).mapEquiv
      (recoveryStep R)
    let gain := stateEnergy (sndMarginal q) level - stateEnergy (gibbs bath level) level
    ∀ proc : ThermodynamicProcess (Ω := (C × (Word P × B) × Y) × M) bath,
      proc.initial = fstMarginal q → proc.final = finish.prod (ProbDist.pointMass ready) →
      let pos := wave a b gain proc.heat phase
      let neg := wave a b (-gain) (-proc.heat) phase
      let f := scatteringMap U
      let out := emitted f normSq pos (steps+1) - emitted f normSq neg (steps+1)
      let residual := stock f normSq pos (steps+1) - stock f normSq neg (steps+1)
      (∀ v, Probe hd v → |P.horMeasurer.deltaQ v -
        contrast U bg pos neg (steps+1) direction v| ≤ ε) →
      let excess := proc.heat - bath.kT * (shannonEntropy proc.initial - shannonEntropy proc.final)
      0 ≤ excess ∧
        |P.horMeasurer.temperature * P.horMeasurer.η * P.horMeasurer.deltaA k +
          (∑ i, residual i) + (∑ i, out i * (1 - (direction i ⬝ᵥ k) ^ 2)) - (
        (repack P).stepRun.totalHeat - bath.kT * shannonEntropy record +
          reservoirLoss bath level q + excess)| ≤ 3 * ε / 2 * (∑ i, |k i|) ^ 2 := by
  intro bath words record start finish q gain proc init final pos neg f packets residual matchFlux
  obtain ⟨low,cost⟩ := recovery_cost ν P seed G t read ready level R proc init final
  refine ⟨low,?_⟩
  simp only [contrast_eq] at matchFlux
  have bound := wave_probe_error P.horMeasurer U hd pos neg (steps+1) direction
    nonneg matchFlux k hk
  have total : (∑ i, packets i) + (∑ i, residual i) = gain + proc.heat :=
    Routes.total packets (wave_routes U conserve a b gain proc.heat phase unit steps)
  have flux : waveReading U pos (steps+1) direction k - waveReading U neg (steps+1) direction k =
      ∑ i, packets i * (direction i ⬝ᵥ k) ^ 2 := by
    simp only [wave_reading_eq,packets,f,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
  rw [flux] at bound
  rw [← P.horBalanced k hk,← cost,← total]
  simp only [mul_sub,mul_one,Finset.sum_sub_distrib]
  convert bound using 2
  ring

#print axioms contrast_recovery_error

end Amplitudes
end Scattering
end BoundaryTransport
end AverageRecovery
end WeightedBath

end Recurrence

private theorem thermal_spine (P : SpinePremises)
    (ha : Fintype.card P.MargA = 2 ^ P.flowChannels)
    (hb : Fintype.card P.MargB = 2 ^ P.flowChannels)
    [MeasurableSpace P.MargB] [MeasurableSingletonClass P.MargB]
    [DecidableEq P.MargB] [DecidableEq C] (read : P.MargA → C) (b : P.MargB)
    (hR : MeasurableSet R) {L : Y → ℝ} (m : Measurable L)
    (pos : (ν.withDensity (weight P.horMeasurer.bath L)) R ≠ 0)
    (fin : (ν.withDensity (weight P.horMeasurer.bath L)) R ≠ ⊤) :
    let μ := thermal ν R P.horMeasurer.bath L
    IsGreatest {r | ∃ W : C → Equiv.Perm (P.MargB × Y),
      (∀ c, MeasurePreserving (W c) (Measure.count.prod ν) (Measure.count.prod ν)) ∧
      (∀ c x, L (W c x).2 = L x.2) ∧
      measuredSuccess (exposed (output P) read) b μ R W = r}
      ((registrations read : ℝ) / (2 : ℝ) ^ P.flowChannels) := by
  let μ := thermal ν R P.horMeasurer.bath L
  have unit := normalized ν R P.horMeasurer.bath m pos fin
  have : Nonempty P.MargB := ⟨b⟩
  have : SFinite μ := by unfold μ thermal; infer_instance
  constructor
  · obtain ⟨g, hg⟩ := guess_exists (exposed (output P) read)
    obtain ⟨W, pres, same, eq⟩ := measured_swap (exposed (output P) read) b μ R unit g
    rw [spine_guess P ha hb read hg, ha, Nat.cast_pow, Nat.cast_ofNat] at eq
    exact ⟨W, pres ν, fun c x => congrArg L (same c x), eq⟩
  · rintro r ⟨W, pres, law, eq⟩
    exact (measured_spine μ R P ha hb read b hR unit).2
      ⟨W, thermal_invariant ν R W _ m pres law, eq⟩

-- Partition the outputs by the branch used. Global bijectivity ensures
-- that the preimages of distinct output pieces never overlap.
private theorem branch_volume {X I : Type} [MeasurableSpace X] [Countable I]
    (μ : Measure X) (W : Equiv.Perm X) (step : I → Equiv.Perm X) (pick : X → I)
    (visible : ∀ i, MeasurableSet {y | pick (W.symm y) = i})
    (run : ∀ x, W x = step (pick x) x)
    (keep : ∀ i, MeasurePreserving (step i) μ μ) :
    MeasurePreserving W μ μ := by
  let piece (s : Set X) (i : I) := s ∩ {y | pick (W.symm y) = i}
  have split (s : Set X) : (⋃ i, piece s i) = s := by
    ext y
    exact ⟨fun h => (Set.mem_iUnion.mp h).choose_spec.1,
      fun h => Set.mem_iUnion.mpr ⟨_, h, rfl⟩⟩
  have disj (s : Set X) : Pairwise (Function.onFun Disjoint (piece s)) := by
    intro i j ne
    exact Set.disjoint_left.mpr fun _ hi hj => ne (hi.2.symm.trans hj.2)
  have pre (s : Set X) (i : I) :
      W ⁻¹' piece s i = (step i) ⁻¹' piece s i := by
    have same (y : X) (hy : y ∈ piece s i) : W.symm y = (step i).symm y := by
      have h := run (W.symm y)
      rw [W.apply_symm_apply, show pick (W.symm y) = i from hy.2] at h
      exact (step i).eq_symm_apply.mpr h.symm
    ext x
    constructor
    · intro h
      have eq := congrArg (step i) (same (W x) h)
      simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply] at eq
      exact Set.mem_preimage.mpr (eq.symm ▸ (show W x ∈ piece s i from h))
    · intro h
      have eq := congrArg W (same (step i x) h)
      simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply] at eq
      exact Set.mem_preimage.mpr (eq ▸ (show step i x ∈ piece s i from h))
  have m : Measurable W := by
    intro s hs
    rw [← split s, Set.preimage_iUnion]
    exact MeasurableSet.iUnion fun i => by
      rw [pre]
      exact (keep i).measurable (hs.inter (visible i))
  refine ⟨m, ?_⟩
  ext s hs
  have hm (i : I) : MeasurableSet (piece s i) := hs.inter (visible i)
  have dp : Pairwise (Function.onFun Disjoint (fun i => W ⁻¹' piece s i)) :=
    fun _ _ h => (disj s h).preimage W
  rw [Measure.map_apply m hs, ← split s, Set.preimage_iUnion,
    measure_iUnion dp (fun i => m (hm i)), measure_iUnion (disj s) hm]
  exact tsum_congr fun i => by
    rw [pre, (keep i).measure_preimage (hm i).nullMeasurableSet]

variable [AddGroup Y] [MeasurableAdd₂ Y] [ν.IsAddLeftInvariant]

-- Each instruction acts on one register using the other as control.
-- The phase space may itself be a product of oscillator groups.
private inductive PhaseProgram (L : Y → ℝ) : Equiv.Perm (B × Y) → Prop
  | shift (δ : B → Y) (stable : ∀ b y, L (δ b + y) = L y) :
      PhaseProgram L (Equiv.prodShear (Equiv.refl B) fun b => Equiv.addLeft (δ b))
  | update (σ : Y → Equiv.Perm B) (m : Measurable (fun x : Y × B => σ x.1 x.2)) :
      PhaseProgram L ((Equiv.prodComm B Y).trans
        ((Equiv.prodShear (Equiv.refl Y) σ).trans (Equiv.prodComm Y B)))
  | seq {u v} (first : PhaseProgram L u) (next : PhaseProgram L v) :
      PhaseProgram L (u.trans v)
  | branch {W : Equiv.Perm (B × Y)} (step : ℕ → Equiv.Perm (B × Y))
      (pick : B × Y → ℕ)
      (visible : ∀ i, MeasurableSet {y | pick (W.symm y) = i})
      (run : ∀ x, W x = step (pick x) x)
      (programs : ∀ i, PhaseProgram L (step i)) : PhaseProgram L W

private theorem phase_laws {L : Y → ℝ} {W : Equiv.Perm (B × Y)}
    (prog : PhaseProgram L W) :
    MeasurePreserving W (Measure.count.prod ν) (Measure.count.prod ν) ∧
      ∀ x, L (W x).2 = L x.2 := by
  induction prog with
  | shift δ stable =>
    have m : Measurable (fun x : B × Y => δ x.1 + x.2) :=
      ((measurable_of_countable δ).comp measurable_fst).add measurable_snd
    exact ⟨(MeasurePreserving.id Measure.count).skew_product (g := fun b y => δ b + y)
      m (Filter.Eventually.of_forall fun b => map_add_left_eq_self ν (δ b)), fun x =>
        stable x.1 x.2⟩
  | update σ m =>
    have mid := (MeasurePreserving.id ν).skew_product (g := fun y b => σ y b)
      m (Filter.Eventually.of_forall fun y => (perm_count (σ y)).map_eq)
    exact ⟨Measure.measurePreserving_swap.comp (mid.comp Measure.measurePreserving_swap),
      fun _ => rfl⟩
  | seq _ _ h k =>
    exact ⟨k.1.comp h.1, fun x => (k.2 _).trans (h.2 x)⟩
  | branch step pick visible run _ ih =>
    refine ⟨branch_volume _ _ step pick visible run (fun i => (ih i).1), ?_⟩
    intro x
    rw [run x]
    exact (ih (pick x)).2 x

-- There need be no common bound on the number of steps. A variable
-- stopping rule must still give a permutation, with measurable output
-- classes for each depth. The depth need not be a retained reading.
omit [MeasurableAdd₂ Y] [MeasurableSingletonClass B] [Fintype B] in
private theorem phase_depth {L : Y → ℝ} {u W : Equiv.Perm (B × Y)}
    (prog : PhaseProgram L u) (depth : B × Y → ℕ)
    (visible : ∀ n, MeasurableSet {y | depth (W.symm y) = n})
    (run : ∀ x, W x = (u^[depth x]) x) : PhaseProgram L W := by
  apply PhaseProgram.branch (fun n => u ^ n) depth visible
  · intro x
    rw [Equiv.Perm.coe_pow, run x]
  · intro n
    induction n with
    | zero =>
      rw [pow_zero]
      exact PhaseProgram.update (fun _ => Equiv.refl B) measurable_snd
    | succ n ih =>
      rw [pow_succ]
      exact PhaseProgram.seq prog ih

-- If the phase is fixed pointwise, reversibility on the finite record
-- gives a permutation at each phase. This includes the optimal swap.
omit [MeasurableAdd₂ Y] [MeasurableSingletonClass B] in
private theorem phase_fixed (L : Y → ℝ) (W : Equiv.Perm (B × Y))
    (m : Measurable W) (same : ∀ x, (W x).2 = x.2) : PhaseProgram L W := by
  let row := fun y (b : B) => (W (b,y)).1
  have inj (y : Y) : Function.Injective (row y) := by
    intro b a h
    exact congrArg Prod.fst (W.injective (show W (b,y) = W (a,y) from
      Prod.ext h ((same (b,y)).trans (same (a,y)).symm)))
  let σ := fun y => Equiv.ofBijective (row y)
    ⟨inj y, Finite.surjective_of_injective (inj y)⟩
  have eq : W = (Equiv.prodComm B Y).trans
      ((Equiv.prodShear (Equiv.refl Y) σ).trans (Equiv.prodComm Y B)) := by
    apply Equiv.ext
    intro x
    exact Prod.ext rfl (same x)
  rw [eq]
  exact PhaseProgram.update σ (measurable_fst.comp (m.comp measurable_swap))

private theorem phase_spine (P : SpinePremises)
    (ha : Fintype.card P.MargA = 2 ^ P.flowChannels)
    (hb : Fintype.card P.MargB = 2 ^ P.flowChannels)
    [MeasurableSpace P.MargB] [MeasurableSingletonClass P.MargB]
    [DecidableEq P.MargB] [DecidableEq C] (read : P.MargA → C) (b : P.MargB)
    (hR : MeasurableSet R) {L : Y → ℝ} (m : Measurable L)
    (pos : (ν.withDensity (weight P.horMeasurer.bath L)) R ≠ 0)
    (fin : (ν.withDensity (weight P.horMeasurer.bath L)) R ≠ ⊤) :
    let μ := thermal ν R P.horMeasurer.bath L
    IsGreatest {r | ∃ W : C → Equiv.Perm (P.MargB × Y),
      (∀ c, PhaseProgram L (W c)) ∧
      measuredSuccess (exposed (output P) read) b μ R W = r}
      ((registrations read : ℝ) / (2 : ℝ) ^ P.flowChannels) := by
  let μ := thermal ν R P.horMeasurer.bath L
  have unit := normalized ν R P.horMeasurer.bath m pos fin
  have : Nonempty P.MargB := ⟨b⟩
  have : SFinite μ := by unfold μ thermal; infer_instance
  constructor
  · obtain ⟨g, hg⟩ := guess_exists (exposed (output P) read)
    obtain ⟨W, pres, same, eq⟩ := measured_swap (exposed (output P) read) b μ R unit g
    rw [spine_guess P ha hb read hg, ha, Nat.cast_pow, Nat.cast_ofNat] at eq
    exact ⟨W, fun c => phase_fixed L (W c) (pres ν c).measurable (same c), eq⟩
  · rintro r ⟨W, prog, eq⟩
    exact (thermal_spine ν R P ha hb read b hR m pos fin).2
      ⟨W, fun c => (phase_laws ν (prog c)).1, fun c => (phase_laws ν (prog c)).2, eq⟩

-- Stop on the first blank bit. Each tick is reversible, but forgetting
-- whether zero or one tick fired merges the two inputs at every phase.
private theorem stop_collision :
    let tick := Equiv.prodCongr (Equiv.swap false true) (Equiv.refl ℝ)
    let depth := fun x : Bool × ℝ => if x.1 then 1 else 0
    PhaseProgram (fun _ => 0) tick ∧
      (∀ x, (tick^[depth x]) x = (false, x.2)) ∧
      ¬ ∃ W : Equiv.Perm (Bool × ℝ), ∀ x, W x = (tick^[depth x]) x := by
  intro tick depth
  have stop (x : Bool × ℝ) : (tick^[depth x]) x = (false, x.2) := by
    rcases x with ⟨_ | _, y⟩ <;> simp [depth, tick]
  refine ⟨PhaseProgram.update (fun _ => Equiv.swap false true)
    ((measurable_of_countable _).comp measurable_snd), stop, ?_⟩
  rintro ⟨W, run⟩
  have eq : W (true,0) = W (false,0) := by rw [run, run, stop, stop]
  have h : true = false := congrArg Prod.fst (W.injective eq)
  cases h

-- A fresh counter makes any stopping rule reversible on the enlarged
-- state. The original state is recovered by undoing exactly that many
-- steps. There is no assumption that the counter is free to reuse.
private theorem keep_code {X K : Type} [DecidableEq K] (u : Equiv.Perm X)
    (code : X → K) (ticks : K → ℕ) (zero : K) :
    ∃ W : Equiv.Perm (X × K), ∀ x,
      W (x,zero) = ((u^[ticks (code x)]) x, code x) := by
  let save := Equiv.prodShear (Equiv.refl X) fun x => Equiv.swap zero (code x)
  let run := Equiv.prodShear (Equiv.refl K) fun n => u ^ ticks n
  refine ⟨save.trans ((Equiv.prodComm _ _).trans (run.trans (Equiv.prodComm _ _))), ?_⟩
  intro x
  change ((u ^ ticks (Equiv.swap zero (code x) zero)) x, Equiv.swap zero (code x) zero) = _
  rw [Equiv.swap_apply_left, Equiv.Perm.coe_pow]

private theorem keep_depth {X : Type} (u : Equiv.Perm X) (depth : X → ℕ) :
    ∃ W : Equiv.Perm (X × ℕ), ∀ x,
      W (x,0) = ((u^[depth x]) x, depth x) :=
  keep_code u depth id 0

end MeasuredBath

section Clock

variable {A D : Type} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]
  (q : ProbDist A) (u : Equiv.Perm A) (count : A → D) (ticks : D → ℕ) (zero : D)

private def stopped (a : A) := (u^[ticks (count a)]) a

private def clockLaw :=
  pushDist (fun a => (stopped u count ticks a, count a)) q

-- The cost depends on the information lost at stopping, regardless
-- of the choice of finite code for the elapsed number of ticks.
private theorem clock_cost (Q : ℝ) :
    Restore H zero (clockLaw q u count ticks) Q ↔
      H.bath.kT * (shannonEntropy q -
        shannonEntropy (pushDist (stopped u count ticks) q)) ≤ Q := by
  have keep : shannonEntropy (clockLaw q u count ticks) = shannonEntropy q := by
    apply (shannonEntropy_push_eq_iff_injOn _ _).mpr
    intro x _ y _ eq
    obtain ⟨W, run⟩ := keep_code u count ticks zero
    exact congrArg Prod.fst (W.injective ((run x).trans (eq.trans (run y).symm)))
  have out : fstMarginal (clockLaw q u count ticks) = pushDist (stopped u count ticks) q := by
    rw [← first, clockLaw, pushDist_pushDist]
    rfl
  rw [restore_endpoint, residual, keep, out]

private theorem clock_free :
    Restore H zero (clockLaw q u count ticks) 0 ↔
      Set.InjOn (stopped u count ticks) {a | 0 < q.prob a} := by
  rw [clock_cost, ← shannonEntropy_push_eq_iff_injOn]
  constructor
  · intro h
    exact le_antisymm (shannonEntropy_push_le _ _) (sub_nonpos.mp
      (le_of_mul_le_mul_left (by rw [mul_zero]; exact h) H.bath.kT_pos))
  · intro h
    rw [h, sub_self, mul_zero]

open Fin.NatCast

-- The tick is fixed by the enumeration of states, independently of
-- the reading. Stop at a chosen representative of the reading class.
private def tick (A : Type) [Fintype A] : Equiv.Perm A :=
  (Fintype.equivFin A).trans ((finRotate _).trans (Fintype.equivFin A).symm)

variable [Nonempty A] [DecidableEq C] (f : A → C)

private def distance (a : A) : Fin (Fintype.card A) :=
  Fintype.equivFin A (Function.invFun f (f a)) - Fintype.equivFin A a

omit [DecidableEq A] in
private theorem clock_reaches (a b : A) :
    ((tick A)^[(Fintype.equivFin A b - Fintype.equivFin A a).val]) a = b := by
  have : NeZero (Fintype.card A) := ⟨Fintype.card_pos.ne'⟩
  let e := Fintype.equivFin A
  have move (k : ℕ) : e (((tick A)^[k]) a) = e a + (Nat.cast k : Fin (Fintype.card A)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', show ∀ x, e (tick A x) = finRotate _ (e x) from
        fun x => e.apply_symm_apply _, finRotate_apply, ih, Nat.cast_succ, add_assoc]
  apply e.injective
  rw [move, Fin.cast_val_eq_self]
  exact add_sub_cancel _ _

omit [DecidableEq A] [DecidableEq C] [Fintype C] in
private theorem clock_target (a : A) :
    stopped (tick A) (distance f) Fin.val a = Function.invFun f (f a) :=
  clock_reaches a _

private theorem reading_entropy :
    shannonEntropy (pushDist (stopped (tick A) (distance f) Fin.val) q) =
      shannonEntropy (pushDist f q) := by
  have repr : stopped (tick A) (distance f) Fin.val = Function.invFun f ∘ f :=
    funext (clock_target f)
  have read : f ∘ stopped (tick A) (distance f) Fin.val = f := by
    funext a
    rw [Function.comp_apply, clock_target]
    exact Function.invFun_eq ⟨a, rfl⟩
  apply le_antisymm
  · rw [repr, ← pushDist_pushDist]
    exact shannonEntropy_push_le _ _
  · have le := shannonEntropy_push_le f
      (pushDist (stopped (tick A) (distance f) Fin.val) q)
    rw [pushDist_pushDist, read] at le
    exact le

private theorem spine_clock (P : SpinePremises)
    (ha : Fintype.card P.MargA = 2 ^ P.flowChannels)
    (hb : Fintype.card P.MargB = 2 ^ P.flowChannels)
    [Nonempty P.MargA] [DecidableEq P.MargA] [DecidableEq P.MargB]
    (read : P.MargA → C) (b : P.MargB) (Q : ℝ) :
    let J := output P
    let r := clockLaw (fstMarginal J) (tick P.MargA) (distance read) Fin.val
    Restore P.horMeasurer (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card P.MargA)) r Q ↔
      LocalReset P.horMeasurer J read b Q := by
  dsimp only
  obtain ⟨left, _, both⟩ := max_info _ ha hb (full_output P)
  rw [clock_cost, reading_entropy, access_cost _ _ _ ha hb (full_output P),
    reading_law, left, both]

-- The stopping test uses just the present reading and its successor.
-- The last state of each constant run is the retained state.
private def edge (a : A) := f a ≠ f (u a)

private def FirstExit (k : A → Fin (Fintype.card A)) : Prop :=
  ∀ a, edge u f ((u^[(k a).val]) a) ∧
    ∀ m < (k a).val, ¬ edge u f ((u^[m]) a)

omit [DecidableEq A] [DecidableEq C] [Fintype C] [Nonempty A] in
private theorem first_exit
    (cross : ∀ a, ∃ n < Fintype.card A, f ((u^[n]) a) ≠ f a) :
    ∃ k, FirstExit u f k := by
  classical
  have hit (a : A) : ∃ n : ℕ, n < Fintype.card A ∧ edge u f ((u^[n]) a) := by
    by_contra! h
    obtain ⟨n, hn, diff⟩ := cross a
    apply diff
    clear diff
    induction n with
    | zero => rfl
    | succ n ih =>
      have same := not_not.mp (show ¬ f ((u^[n]) a) ≠ f (u ((u^[n]) a)) from h n (by omega))
      rw [Function.iterate_succ_apply', ← same, ih (by omega)]
  refine ⟨fun a => ⟨Nat.find (hit a), (Nat.find_spec (hit a)).1⟩,
    fun a => ⟨(Nat.find_spec (hit a)).2, ?_⟩⟩
  intro m hm he
  exact Nat.find_min (hit a) hm ⟨hm.trans (Nat.find_spec (hit a)).1, he⟩

omit [DecidableEq A] [DecidableEq C] [Fintype C] [Nonempty A] in
private theorem exit_reading {k : A → Fin (Fintype.card A)} (h : FirstExit u f k) :
    f ∘ stopped u k Fin.val = f ∧
      ∀ a, edge u f a → stopped u k Fin.val a = a := by
  constructor
  · funext a
    have same (n : ℕ) (hn : n ≤ (k a).val) : f ((u^[n]) a) = f a := by
      induction n with
      | zero => rfl
      | succ n ih =>
        have prev := not_not.mp (show ¬ f ((u^[n]) a) ≠ f (u ((u^[n]) a)) from
          (h a).2 n hn)
        rw [Function.iterate_succ_apply', ← prev, ih (by omega)]
    exact same _ le_rfl
  · intro a ha
    have zero : (k a).val = 0 := Nat.eq_zero_of_not_pos fun pos => (h a).2 0 pos ha
    rw [stopped, zero, Function.iterate_zero_apply]

omit [Nonempty A] in
private theorem exit_entropy {k : A → Fin (Fintype.card A)}
    (h : FirstExit u f k) (full : ∀ a, 0 < q.prob a) :
    let r := pushDist (stopped u k Fin.val) q
    shannonEntropy (pushDist f q) ≤ shannonEntropy r ∧
      (shannonEntropy r = shannonEntropy (pushDist f q) ↔ Set.InjOn f {a | edge u f a}) := by
  let r := pushDist (stopped u k Fin.val) q
  obtain ⟨read, fixed⟩ := exit_reading u f h
  have law : pushDist f r = pushDist f q := by
    unfold r
    rw [pushDist_pushDist, read]
  have support : {a | 0 < r.prob a} = {a | edge u f a} := by
    ext a
    change 0 < r.prob a ↔ edge u f a
    unfold r
    rw [pushDist_prob]
    constructor
    · intro pos
      by_contra miss
      have empty : Finset.univ.filter (fun x => stopped u k Fin.val x = a) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro x hx
        have eq := (Finset.mem_filter.mp hx).2
        exact miss (eq ▸ (show edge u f (stopped u k Fin.val x) from (h x).1))
      rw [empty, Finset.sum_empty] at pos
      exact lt_irrefl _ pos
    · intro ha
      exact Finset.sum_pos' (fun x _ => q.nonneg x)
        ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fixed a ha⟩, full a⟩
  have eq := shannonEntropy_push_eq_iff_injOn f r
  rw [law, support, eq_comm] at eq
  exact ⟨law ▸ shannonEntropy_push_le f r, eq⟩

omit [DecidableEq A] [DecidableEq C] [Fintype C] in
private theorem cyclic_exit (varies : ∃ a b, f a ≠ f b) :
    ∃ k, FirstExit (tick A) f k := by
  apply first_exit
  intro x
  obtain ⟨a, b, hab⟩ := varies
  have diff : ∃ y, f y ≠ f x := by
    by_cases h : f a = f x
    · exact ⟨b, fun h' => hab (h.trans h'.symm)⟩
    · exact ⟨a, h⟩
  obtain ⟨y, hy⟩ := diff
  exact ⟨_, (Fintype.equivFin A y - Fintype.equivFin A x).isLt, by rw [clock_reaches]; exact hy⟩

private theorem spine_exit (P : SpinePremises)
    (ha : Fintype.card P.MargA = 2 ^ P.flowChannels)
    (hb : Fintype.card P.MargB = 2 ^ P.flowChannels)
    [Nonempty P.MargA] [DecidableEq P.MargA] [DecidableEq P.MargB]
    (step : Equiv.Perm P.MargA) (read : P.MargA → C) (b : P.MargB)
    (k : P.MargA → Fin (Fintype.card P.MargA)) (h : FirstExit step read k) :
    let q := fstMarginal (output P)
    let reset := Restore P.horMeasurer (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card P.MargA))
      (clockLaw q step k Fin.val)
    (∀ Q, LocalReset P.horMeasurer (output P) read b Q → reset Q) ∧
      ((∀ Q, reset Q ↔ LocalReset P.horMeasurer (output P) read b Q) ↔
        Set.InjOn read {x | edge step read x}) := by
  let q := fstMarginal (output P)
  obtain ⟨left, _, both⟩ := max_info _ ha hb (full_output P)
  have uniform := (NearThreshold.shannonEntropy_eq_log_card_iff_uniform q).mp
    (left.trans (log_size ha).symm)
  have pos (x : P.MargA) : 0 < q.prob x := by
    rw [uniform]
    simp only [ProbDist.uniform]
    positivity
  obtain ⟨le, eq⟩ := exit_entropy q step read h pos
  dsimp only at le eq ⊢
  simp_rw [clock_cost, access_cost _ _ _ ha hb (full_output P), reading_law, both, left]
  constructor
  · intro Q paid
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_left le _) P.horMeasurer.bath.kT_pos.le).trans paid
  · rw [← eq]
    constructor
    · intro same
      have back := (same _).mp le_rfl
      rw [mul_le_mul_iff_right₀ P.horMeasurer.bath.kT_pos, sub_le_sub_iff_left] at back
      exact le_antisymm back le
    · intro same
      unfold q at same
      rw [same]
      simp

-- Same four-state tick and equal label frequencies. Grouping by the
-- first bit gives one exit per label. The second bit alternates.
private def fourTick : Equiv.Perm Pair where
  toFun x := (xor x.1 x.2, !x.2)
  invFun x := (xor x.1 (!x.2), !x.2)
  left_inv := by decide
  right_inv := by decide

private theorem four_exit :
    let q := fstMarginal twoBits
    let grouped := fun x : Pair => if x.2 then (0 : Fin 4) else 1
    let alternating := fun _ : Pair => (0 : Fin 4)
    FirstExit fourTick Prod.fst grouped ∧ FirstExit fourTick Prod.snd alternating ∧
    (∀ Q, Restore oneBit 0 (clockLaw q fourTick grouped Fin.val) Q ↔ price oneBit ≤ Q) ∧
    Restore oneBit 0 (clockLaw q fourTick alternating Fin.val) 0 := by
  intro q grouped alternating
  have g : FirstExit fourTick Prod.fst grouped := by
    rintro ⟨_ | _, _ | _⟩ <;> constructor
    all_goals unfold edge; decide
  have a : FirstExit fourTick Prod.snd alternating := by
    rintro ⟨_ | _, _ | _⟩ <;> constructor
    all_goals unfold edge; decide
  refine ⟨g, a, ?_, ?_⟩
  · have card : Fintype.card Pair = 2 ^ 2 := by decide
    have full : ((2 : ℕ) : ℝ) ≤ mutualInfoBits twoBits :=
      (full_iff _ card card).mpr ⟨Equiv.refl _, rfl⟩
    have left := (max_info _ card card full).1
    have uniform := (NearThreshold.shannonEntropy_eq_log_card_iff_uniform q).mp
      (left.trans (log_size card).symm)
    have pos (x : Pair) : 0 < q.prob x := by rw [uniform]; norm_num [ProbDist.uniform, Pair]
    have inj : Set.InjOn Prod.fst {x | edge fourTick Prod.fst x} := by
      intro x hx y hy eq
      have last (z : Pair) (h : edge fourTick Prod.fst z) : z.2 = true := by
        rcases z with ⟨i, _ | _⟩
        · exact (h (by simp [fourTick])).elim
        · rfl
      exact Prod.ext eq ((last x hx).trans (last y hy).symm)
    have eq := (exit_entropy q fourTick Prod.fst g pos).2.mpr inj
    have bit : pushDist Prod.fst q = ProbDist.uniformBit := by
      unfold q
      rw [← reading_law, pair_reading]
    intro Q
    erw [clock_cost, eq, bit, shannonEntropy_uniformBit, price]
    unfold q
    rw [left]
    norm_num
    ring_nf
  · rw [clock_free]
    exact fun _ _ _ _ eq => eq

end Clock

section Sources

variable (P : SpinePremises) [DecidableEq P.MargA] [DecidableEq P.MargB]

-- The output on the first wire determines both *input* states on
-- support. Full occupation of that wire leaves no free decoder entries.
private def Decodes (read : P.MargA → P.MargA × P.MargB) : Prop :=
  ∀ x, 0 < (output P).prob x → read x.1 = P.marginalStep.symm x

omit [DecidableEq P.MargA] in
private theorem source_unique
    (ha : Fintype.card P.MargA = 2 ^ P.flowChannels)
    (hb : Fintype.card P.MargB = 2 ^ P.flowChannels) :
    ∃! read, Decodes P read := by
  have : Nonempty P.MargA := Fintype.card_pos_iff.mp (by rw [ha]; positivity)
  obtain ⟨e, he⟩ := forced_copy (output P) ha hb (full_output P)
  refine ⟨fun a => P.marginalStep.symm (a,e a), ?_, ?_⟩
  · rintro ⟨a,b⟩ pos
    have same : b = e a := by
      by_contra miss
      rw [he] at pos
      simp [codeReadoutJoint, channelJoint, ProbDist.pointMass, miss] at pos
    subst b
    rfl
  · intro read h
    funext a
    apply h (a,e a)
    rw [he]
    simp [codeReadoutJoint, channelJoint, ProbDist.pointMass, ProbDist.uniform]
    positivity

private theorem source_law (read : P.MargA → P.MargA × P.MargB) (h : Decodes P read) :
    retained (output P) read = P.pA.prod P.pB := by
  ext y
  rw [retained, pushDist_prob, Finset.sum_filter]
  rw [Finset.sum_eq_single (P.marginalStep y)]
  · have eq : (output P).prob (P.marginalStep y) = (P.pA.prod P.pB).prob y := by
      simp [output, ProbDist.mapEquiv]
    rcases ((output P).nonneg (P.marginalStep y)).eq_or_lt with hz | pos
    · simp [← eq, ← hz]
    · rw [h _ pos, Equiv.symm_apply_apply, ite_eq_left rfl, eq]
  · intro x _ ne
    rcases ((output P).nonneg x).eq_or_lt with hz | pos
    · simp [← hz]
    · rw [h _ pos, ite_eq_right (fun eq => ne (P.marginalStep.symm_apply_eq.mp eq))]
  · simp

private theorem source_cost (read : P.MargA → P.MargA × P.MargB) (h : Decodes P read)
    (ha : Fintype.card P.MargA = 2 ^ P.flowChannels)
    (hb : Fintype.card P.MargB = 2 ^ P.flowChannels) (b : P.MargB) (Q : ℝ) :
    let M := P.horMeasurer
    let J := output P
    (LocalReset M J (Prod.fst ∘ read) b Q ↔ M.bath.kT * shannonEntropy P.pB ≤ Q) ∧
    (LocalReset M J (Prod.snd ∘ read) b Q ↔ M.bath.kT * shannonEntropy P.pA ≤ Q) ∧
    LocalReset M J read b 0 := by
  have law := source_law P read h
  have left : retained (output P) (Prod.fst ∘ read) = P.pA := by
    rw [← fstMarginal_prod P.pA P.pB, ← law, ← first, retained, retained, pushDist_pushDist]
    rfl
  have right : retained (output P) (Prod.snd ∘ read) = P.pB := by
    rw [← sndMarginal_prod P.pA P.pB, ← law, ← second, retained, retained, pushDist_pushDist]
    rfl
  have joint : shannonEntropy (output P) = shannonEntropy (P.pA.prod P.pB) :=
    shannonEntropy_mapEquiv _ _
  dsimp only
  simp_rw [access_cost _ _ _ ha hb (full_output P), left, right, law, joint,
    shannonEntropy_prod]
  simp

private theorem source_distinct (read : P.MargA → P.MargA × P.MargB) (h : Decodes P read)
    (ha : Fintype.card P.MargA = 2 ^ P.flowChannels)
    (hb : Fintype.card P.MargB = 2 ^ P.flowChannels) : Function.Injective read := by
  have : Nonempty P.MargB := Fintype.card_pos_iff.mp (by rw [hb]; positivity)
  let b := Classical.arbitrary P.MargB
  exact (zero_iff _ _ _ ha hb (full_output P) b).mp (source_cost P read h ha hb b 0).2.2

-- If each reading is represented by a single run per label, every
-- moving tick must consume an exit of at least one of the two readings.
private theorem exit_count (read : P.MargA → P.MargA × P.MargB) (h : Decodes P read)
    (ha : Fintype.card P.MargA = 2 ^ P.flowChannels)
    (hb : Fintype.card P.MargB = 2 ^ P.flowChannels)
    (step : Equiv.Perm P.MargA) (moves : ∀ x, step x ≠ x)
    (left : Set.InjOn (Prod.fst ∘ read) {a | edge step (Prod.fst ∘ read) a})
    (right : Set.InjOn (Prod.snd ∘ read) {a | edge step (Prod.snd ∘ read) a}) :
    2 ^ P.flowChannels ≤ registrations (Prod.fst ∘ read) + registrations (Prod.snd ∘ read) := by
  classical
  let l := Prod.fst ∘ read
  let r := Prod.snd ∘ read
  let mark (x : P.MargA) : (↥(written l)) ⊕ (↥(written r)) :=
    if edge step l x then Sum.inl ⟨l x, Finset.mem_image_of_mem l (Finset.mem_univ _)⟩
    else Sum.inr ⟨r x, Finset.mem_image_of_mem r (Finset.mem_univ _)⟩
  have other (x) (no : ¬ edge step l x) : edge step r x := by
    intro eq
    exact moves x ((source_distinct P read h ha hb
      (Prod.ext (not_not.mp no) eq)).symm)
  have inj : Function.Injective mark := by
    intro x y eq
    unfold mark at eq
    split_ifs at eq with hx hy hy
    · exact left hx hy (congrArg Subtype.val (Sum.inl.inj eq))
    · exact right (other x hx) (other y hy) (congrArg Subtype.val (Sum.inr.inj eq))
  have le := Fintype.card_le_of_injective mark inj
  rw [ha, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe] at le
  exact le

private theorem source_sizes (read : P.MargA → P.MargA × P.MargB) (h : Decodes P read)
    (ha : Fintype.card P.MargA = 2 ^ P.flowChannels)
    (hb : Fintype.card P.MargB = 2 ^ P.flowChannels) :
    registrations (Prod.fst ∘ read) * registrations (Prod.snd ∘ read) =
      2 ^ P.flowChannels := by
  classical
  have : Nonempty P.MargA := Fintype.card_pos_iff.mp (by rw [ha]; positivity)
  have law := source_law P read h
  rw [reading_law] at law
  have uni := (NearThreshold.shannonEntropy_eq_log_card_iff_uniform
    (fstMarginal (output P))).mp ((max_info _ ha hb (full_output P)).1.trans (log_size ha).symm)
  rw [uni] at law
  have pos (x : P.MargA) : 0 < (P.pA.prod P.pB).prob (read x) := by
    rw [← law, pushDist_prob]
    exact Finset.sum_pos' (fun y _ => ProbDist.nonneg _ y)
      ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩,
        by simp only [ProbDist.uniform]; positivity⟩
  have rect : written read = written (Prod.fst ∘ read) ×ˢ written (Prod.snd ∘ read) := by
    ext ⟨a,b⟩
    simp only [written, Finset.mem_product, Finset.mem_image, Finset.mem_univ,
      true_and, Function.comp_apply]
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨⟨x, congrArg Prod.fst hx⟩, ⟨x, congrArg Prod.snd hx⟩⟩
    · rintro ⟨⟨x,rfl⟩,⟨y,rfl⟩⟩
      let z := ((read x).1, (read y).2)
      have good : 0 < (P.pA.prod P.pB).prob z :=
        mul_pos (pos_of_mul_pos_left (pos x) (P.pB.nonneg (read x).2))
          (pos_of_mul_pos_right (pos y) (P.pA.nonneg (read y).1))
      have seen : 0 < (output P).prob (P.marginalStep z) := by
        simpa [output, ProbDist.mapEquiv] using good
      exact ⟨_, (h _ seen).trans (P.marginalStep.symm_apply_apply z)⟩
  have card := congrArg Finset.card rect
  rw [Finset.card_product] at card
  unfold registrations
  rw [← card, written, Finset.card_image_of_injective _ (source_distinct P read h ha hb),
    Finset.card_univ, ha]

-- If both nonconstant sources have a first-exit clock matching their
-- respective endpoint budgets on the same moving step, each has two labels.
private theorem shared_exit [Nonempty P.MargA]
    (read : P.MargA → P.MargA × P.MargB) (h : Decodes P read)
    (ha : Fintype.card P.MargA = 2 ^ P.flowChannels)
    (hb : Fintype.card P.MargB = 2 ^ P.flowChannels)
    (step : Equiv.Perm P.MargA) (moves : ∀ x, step x ≠ x) (b : P.MargB)
    (kl kr : P.MargA → Fin (Fintype.card P.MargA))
    (hl : FirstExit step (Prod.fst ∘ read) kl)
    (hr : FirstExit step (Prod.snd ∘ read) kr)
    (nl : 2 ≤ registrations (Prod.fst ∘ read))
    (nr : 2 ≤ registrations (Prod.snd ∘ read)) :
    let reset := fun k => Restore P.horMeasurer (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card P.MargA))
      (clockLaw (fstMarginal (output P)) step k Fin.val)
    (∀ Q, reset kl Q ↔ P.horMeasurer.bath.kT * shannonEntropy P.pB ≤ Q) →
    (∀ Q, reset kr Q ↔ P.horMeasurer.bath.kT * shannonEntropy P.pA ≤ Q) →
    registrations (Prod.fst ∘ read) = 2 ∧ registrations (Prod.snd ∘ read) = 2 := by
  intro reset l r
  have left := (spine_exit P ha hb step _ b kl hl).2.mp
    (fun Q => (l Q).trans (source_cost P read h ha hb b Q).1.symm)
  have right := (spine_exit P ha hb step _ b kr hr).2.mp
    (fun Q => (r Q).trans (source_cost P read h ha hb b Q).2.1.symm)
  have le := exit_count P read h ha hb step moves left right
  rw [← source_sizes P read h ha hb] at le
  have arith (x y : ℕ) (hx : 2 ≤ x) (hy : 2 ≤ y) (bound : x*y ≤ x+y) :
      x = 2 ∧ y = 2 := by
    have low := Nat.mul_le_mul hx hy
    constructor <;> nlinarith
  exact arith _ _ nl nr le

-- Label the two attained values of each source by bits. Both choices
-- of orientation are arbitrary, but the four corners are all occupied.
omit [DecidableEq P.MargA] [DecidableEq P.MargB] in
private theorem binary_label {X Z : Type} [Fintype X] [DecidableEq Z] (l : X → Z)
    (two : registrations l = 2) :
    ∃ bit : X → Bool, ∀ x y, bit x = bit y ↔ l x = l y := by
  let e : ↥(written l) ≃ Bool := Fintype.equivOfCardEq (by
    rw [Fintype.card_coe, Fintype.card_bool]
    exact two)
  refine ⟨fun x => e ⟨l x, Finset.mem_image_of_mem l (Finset.mem_univ _)⟩, ?_⟩
  intro x y
  rw [e.injective.eq_iff]
  exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

private theorem corners (read : P.MargA → P.MargA × P.MargB) (h : Decodes P read)
    (ha : Fintype.card P.MargA = 2 ^ P.flowChannels)
    (hb : Fintype.card P.MargB = 2 ^ P.flowChannels)
    (nl : registrations (Prod.fst ∘ read) = 2)
    (nr : registrations (Prod.snd ∘ read) = 2) :
    ∃ e : P.MargA ≃ Pair,
      (∀ x y, (e x).1 = (e y).1 ↔ (read x).1 = (read y).1) ∧
      (∀ x y, (e x).2 = (e y).2 ↔ (read x).2 = (read y).2) := by
  obtain ⟨l, hl⟩ := binary_label _ nl
  obtain ⟨r, hr⟩ := binary_label _ nr
  let coords := fun x => (l x, r x)
  have inj : Function.Injective coords := by
    intro x y eq
    exact source_distinct P read h ha hb
      (Prod.ext ((hl x y).mp (congrArg Prod.fst eq)) ((hr x y).mp (congrArg Prod.snd eq)))
  have card : Fintype.card P.MargA = Fintype.card Pair := by
    rw [ha, ← source_sizes P read h ha hb, nl, nr]
    decide
  exact ⟨Equiv.ofBijective coords
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,card⟩), hl, hr⟩

private def quarter : Equiv.Perm Pair where
  toFun x := (x.2, !x.1)
  invFun x := (!x.2, x.1)
  left_inv := by decide
  right_inv := by decide

-- After two steps both bits have flipped. Among the states about to
-- change a given bit, its current value identifies the entire corner.
omit [DecidableEq P.MargA] [DecidableEq P.MargB] in
private theorem turn_exit {X Z : Type} [Fintype X] (e : X ≃ Pair) (l : X → Z)
    (bit : Pair → Bool)
    (label : ∀ x y, bit (e x) = bit (e y) ↔ l x = l y)
    (flip : ∀ p, bit (quarter (quarter p)) ≠ bit p)
    (unique : ∀ p q, bit p ≠ bit (quarter p) → bit q ≠ bit (quarter q) →
      bit p = bit q → p = q) :
    let step := (e.trans quarter).trans e.symm
    (∃ k, FirstExit step l k) ∧ Set.InjOn l {x | edge step l x} := by
  intro step
  have move (x) : e (step x) = quarter (e x) := e.apply_symm_apply _
  have changeBit (x) (hx : edge step l x) : bit (e x) ≠ bit (quarter (e x)) := by
    rw [← move, ne_eq, label]
    exact hx
  constructor
  · apply first_exit
    intro x
    refine ⟨2, by rw [Fintype.card_congr e]; decide, ?_⟩
    change l (step (step x)) ≠ l x
    rw [ne_eq, ← label, move, move]
    exact flip _
  · intro x hx y hy eq
    exact e.injective (unique _ _ (changeBit x hx) (changeBit y hy) ((label x y).mpr eq))

private def Shared [Nonempty P.MargA] (read : P.MargA → P.MargA × P.MargB)
    (step : Equiv.Perm P.MargA) : Prop :=
  let reset := fun k => Restore P.horMeasurer (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card P.MargA))
    (clockLaw (fstMarginal (output P)) step k Fin.val)
  (∀ x, step x ≠ x) ∧
  ∃ kl kr, FirstExit step (Prod.fst ∘ read) kl ∧ FirstExit step (Prod.snd ∘ read) kr ∧
    (∀ Q, reset kl Q ↔ P.horMeasurer.bath.kT * shannonEntropy P.pB ≤ Q) ∧
    (∀ Q, reset kr Q ↔ P.horMeasurer.bath.kT * shannonEntropy P.pA ≤ Q)

private theorem shared_iff [Nonempty P.MargA]
    (read : P.MargA → P.MargA × P.MargB) (h : Decodes P read)
    (ha : Fintype.card P.MargA = 2 ^ P.flowChannels)
    (hb : Fintype.card P.MargB = 2 ^ P.flowChannels)
    (nl : 2 ≤ registrations (Prod.fst ∘ read))
    (nr : 2 ≤ registrations (Prod.snd ∘ read)) :
    (∃ step, Shared P read step) ↔
      registrations (Prod.fst ∘ read) = 2 ∧ registrations (Prod.snd ∘ read) = 2 := by
  have : Nonempty P.MargB := Fintype.card_pos_iff.mp (by rw [hb]; positivity)
  let b := Classical.arbitrary P.MargB
  constructor
  · rintro ⟨step, moves, kl, kr, hl, hr, l, r⟩
    exact shared_exit P read h ha hb step moves b kl kr hl hr nl nr l r
  · rintro ⟨l,r⟩
    obtain ⟨e, left, right⟩ := corners P read h ha hb l r
    let step := (e.trans quarter).trans e.symm
    obtain ⟨⟨kl,hl⟩, il⟩ := turn_exit e (Prod.fst ∘ read) Prod.fst left (by decide) (by decide)
    obtain ⟨⟨kr,hr⟩, ir⟩ := turn_exit e (Prod.snd ∘ read) Prod.snd right (by decide) (by decide)
    refine ⟨step, ?_, kl, kr, hl, hr, ?_, ?_⟩
    · intro x eq
      have move : e (step x) = quarter (e x) := e.apply_symm_apply _
      exact (by decide : ∀ p : Pair, quarter p ≠ p) _ (move.symm.trans (congrArg e eq))
    · intro Q
      exact ((spine_exit P ha hb step _ b kl hl).2.mpr il Q).trans
        (source_cost P read h ha hb b Q).1
    · intro Q
      exact ((spine_exit P ha hb step _ b kr hr).2.mpr ir Q).trans
        (source_cost P read h ha hb b Q).2.1

-- Enumerate the four images, without relying on a choice of ordering
-- for the permutation group. A stationary corner is forbidden and two
-- distinct exits of the same coordinate cannot have the same label.
private def allowed (w : Pair → Pair) : Prop :=
  (∀ x, w x ≠ x) ∧
  (∀ x y, x.1 ≠ (w x).1 → y.1 ≠ (w y).1 → x.1 = y.1 → x = y) ∧
  (∀ x y, x.2 ≠ (w x).2 → y.2 ≠ (w y).2 → x.2 = y.2 → x = y)

private instance (w : Pair → Pair) : Decidable (allowed w) := by
  unfold allowed
  infer_instance

private theorem only_turn (w : Equiv.Perm Pair) (ok : allowed w) :
    (∀ x, w x = quarter x) ∨ (∀ x, w x = quarter.symm x) := by
  let table (a b c d : Pair) : Pair → Pair := fun x =>
    if x.1 then (if x.2 then d else c) else (if x.2 then b else a)
  have classify : ∀ a b c d : Pair, allowed (table a b c d) →
      (∀ x y, table a b c d x = table a b c d y → x = y) →
      (∀ x, table a b c d x = quarter x) ∨ (∀ x, table a b c d x = quarter.symm x) := by
    decide
  have eq : table (w (false,false)) (w (false,true)) (w (true,false)) (w (true,true)) = w := by
    funext x
    rcases x with ⟨_ | _, _ | _⟩ <;> rfl
  have result := classify (w (false,false)) (w (false,true)) (w (true,false)) (w (true,true))
  rw [eq] at result
  exact result ok (fun _ _ h => w.injective h)

private theorem shared_order [Nonempty P.MargA]
    (read : P.MargA → P.MargA × P.MargB) (h : Decodes P read)
    (ha : Fintype.card P.MargA = 2 ^ P.flowChannels)
    (hb : Fintype.card P.MargB = 2 ^ P.flowChannels)
    (step : Equiv.Perm P.MargA) (ok : Shared P read step)
    (e : P.MargA ≃ Pair)
    (left : ∀ x y, (e x).1 = (e y).1 ↔ (read x).1 = (read y).1)
    (right : ∀ x y, (e x).2 = (e y).2 ↔ (read x).2 = (read y).2) :
    (∀ x, e (step x) = quarter (e x)) ∨ (∀ x, e (step x) = quarter.symm (e x)) := by
  obtain ⟨moves, kl, kr, hl, hr, l, r⟩ := ok
  have : Nonempty P.MargB := Fintype.card_pos_iff.mp (by rw [hb]; positivity)
  let b := Classical.arbitrary P.MargB
  have il := (spine_exit P ha hb step _ b kl hl).2.mp
    (fun Q => (l Q).trans (source_cost P read h ha hb b Q).1.symm)
  have ir := (spine_exit P ha hb step _ b kr hr).2.mp
    (fun Q => (r Q).trans (source_cost P read h ha hb b Q).2.1.symm)
  let w := (e.symm.trans step).trans e
  have move (x) : w (e x) = e (step x) := by simp [w]
  have legal : allowed w := by
    refine ⟨?_, ?_, ?_⟩
    · intro p
      obtain ⟨x,rfl⟩ := e.surjective p
      rw [move, ne_eq, e.injective.eq_iff]
      exact moves x
    · intro p q
      obtain ⟨x,rfl⟩ := e.surjective p
      obtain ⟨y,rfl⟩ := e.surjective q
      simp only [move, ne_eq, left, e.injective.eq_iff]
      exact fun hx hy eq => il hx hy eq
    · intro p q
      obtain ⟨x,rfl⟩ := e.surjective p
      obtain ⟨y,rfl⟩ := e.surjective q
      simp only [move, ne_eq, right, e.injective.eq_iff]
      exact fun hx hy eq => ir hx hy eq
  exact (only_turn w legal).imp (fun t x => (move x).symm.trans (t _))
    (fun t x => (move x).symm.trans (t _))

end Sources

section TurnLink

open TickAction TimeFromReversibleWhole

variable {X M : Type} [Fintype M]

private def observe (f : X → M) : FiniteCut X M M := ⟨f, fun _ o => o⟩

-- A surjective phase coordinate intertwining the two steps preserves
-- the compatible memories and hence the overwrite clock.
private theorem pull_count (step : Equiv.Perm X) (φ : X → Fin 4)
    (onto : Function.Surjective φ) (turn : ∀ x, φ (step x) = Turn.whole.T (φ x))
    (cut : FiniteCut (Fin 4) M M) (overwrite : ∀ m o, cut.u m o = o) (m : M) (t : ℕ) :
    (cutCount ⟨step⟩ (observe (cut.obs ∘ φ)) m).count (t+1) =
      (cutCount Turn.whole cut m).count (t+1) := by
  let W : ForwardWhole X := ⟨step⟩
  let L := observe (cut.obs ∘ φ)
  have update : ∀ i o, L.u i o = o := fun _ _ => rfl
  have same (o : M) : compatibleMem W L m 1 o = compatibleMem Turn.whole cut m 1 o := by
    ext a
    rw [mem_compatibleMem, mem_compatibleMem]
    simp only [LightSubstrate.recordAtF_overwrite L update,
      LightSubstrate.recordAtF_overwrite cut overwrite, Function.iterate_one,
      Function.iterate_zero, id_eq]
    constructor
    · rintro ⟨x,h,g⟩
      exact ⟨φ x,h, by rw [← turn]; exact g⟩
    · rintro ⟨v,h,g⟩
      obtain ⟨x,rfl⟩ := onto v
      rw [← turn] at g
      exact ⟨x,h,g⟩
  have obs : realizedObs W L 1 = realizedObs Turn.whole cut 1 := by
    ext a
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨φ x, by simp only [Function.iterate_one, ← turn]; rfl⟩
    · rintro ⟨v,rfl⟩
      obtain ⟨x,rfl⟩ := onto v
      exact ⟨x, by simp only [Function.iterate_one, ← turn]; rfl⟩
  rw [overwrite_count_eq W step.surjective L update, overwrite_count_eq Turn.whole
    Turn.whole_surjective cut overwrite]
  simp only [stepMergedBits, stepMergedBitsAt, postUpdateMem, same, obs, update, overwrite]

private def angle : Pair ≃ Fin 4 where
  toFun p := if p.1 then (if p.2 then 0 else 1) else (if p.2 then 3 else 2)
  invFun v := (decide (v.val < 2), decide (v.val = 0 ∨ v.val = 3))
  left_inv := by decide
  right_inv := by decide

private def mirror : Equiv.Perm Pair where
  toFun p := (p.1, !p.2)
  invFun p := (p.1, !p.2)
  left_inv := by decide
  right_inv := by decide

-- The two source partitions are half-turn observations in quadrature.
-- Reversing the square only complements the second binary label.
private theorem source_phase (P : SpinePremises)
    [DecidableEq P.MargA] [DecidableEq P.MargB] [Nonempty P.MargA]
    (read : P.MargA → P.MargA × P.MargB) (h : Decodes P read)
    (ha : Fintype.card P.MargA = 2 ^ P.flowChannels)
    (hb : Fintype.card P.MargB = 2 ^ P.flowChannels)
    (nl : 2 ≤ registrations (Prod.fst ∘ read))
    (nr : 2 ≤ registrations (Prod.snd ∘ read))
    (step : Equiv.Perm P.MargA) (ok : Shared P read step) :
    ∃ φ : P.MargA ≃ Fin 4, (∀ x, φ (step x) = Turn.whole.T (φ x)) ∧
      (∀ x y, Turn.half.obs (φ x) = Turn.half.obs (φ y) ↔ (read x).1 = (read y).1) ∧
      (∀ x y, Turn.half.obs (φ (step x)) = Turn.half.obs (φ (step y)) ↔
        (read x).2 = (read y).2) := by
  obtain ⟨l,r⟩ := (shared_iff P read h ha hb nl nr).mp ⟨step,ok⟩
  obtain ⟨e,hl,hr⟩ := corners P read h ha hb l r
  have half : ∀ p : Pair, Turn.half.obs (angle p) = p.1 := by decide
  rcases shared_order P read h ha hb step ok e hl hr with forward | backward
  · refine ⟨e.trans angle, ?_, ?_, ?_⟩
    · intro x
      simp only [Equiv.trans_apply, forward]
      exact (by decide : ∀ p, angle (quarter p) = Turn.whole.T (angle p)) _
    · simp only [Equiv.trans_apply, half, hl, implies_true]
    · intro x y
      simp only [Equiv.trans_apply, half, forward]
      exact hr x y
  · refine ⟨(e.trans mirror).trans angle, ?_, ?_, ?_⟩
    · intro x
      simp only [Equiv.trans_apply, backward]
      exact (by decide : ∀ p, angle (mirror (quarter.symm p)) =
        Turn.whole.T (angle (mirror p))) _
    · intro x y
      simp only [Equiv.trans_apply, half]
      exact hl x y
    · intro x y
      simp only [Equiv.trans_apply, half, backward]
      change (!(e x).2) = (!(e y).2) ↔ _
      simp [hr]

-- One sample cannot predict the next. Two consecutive samples identify
-- the whole phase, so the following sample is then determined.
omit [Fintype M] in
private theorem two_samples (step : Equiv.Perm X) (φ : X ≃ Fin 4)
    (turn : ∀ x, φ (step x) = Turn.whole.T (φ x))
    (f : X → M) (label : ∀ x y, Turn.half.obs (φ x) = Turn.half.obs (φ y) ↔ f x = f y) :
    (¬ ∃ g : M → M, ∀ x, f (step x) = g (f x)) ∧
      Function.Injective (fun x => (f x, f (step x))) := by
  constructor
  · rintro ⟨g, law⟩
    have same : f (φ.symm 0) = f (φ.symm 1) := by
      rw [← label, φ.apply_symm_apply, φ.apply_symm_apply]
      decide
    have eq := (label (step (φ.symm 0)) (step (φ.symm 1))).mpr (by rw [law, law, same])
    rw [turn, turn, φ.apply_symm_apply, φ.apply_symm_apply] at eq
    exact (by decide : Turn.half.obs (Turn.whole.T 0) ≠ Turn.half.obs (Turn.whole.T 1)) eq
  · intro x y eq
    have a := (label x y).mpr (congrArg Prod.fst eq)
    have b := (label (step x) (step y)).mpr (congrArg Prod.snd eq)
    rw [turn, turn] at b
    exact φ.injective ((by decide : ∀ i j, Turn.half.obs i = Turn.half.obs j →
      Turn.half.obs (Turn.whole.T i) = Turn.half.obs (Turn.whole.T j) → i = j) _ _ a b)

private theorem phase_counts (step : Equiv.Perm X) (φ : X ≃ Fin 4)
    (turn : ∀ x, φ (step x) = Turn.whole.T (φ x)) (t : ℕ) :
    let W : ForwardWhole X := ⟨step⟩
    (cutCount W (observe φ) 0).count (t+1) = 0 ∧
    (cutCount W (observe (Turn.half.obs ∘ φ)) false).count (t+1) = t ∧
    (cutCount W (observe (Turn.half.obs ∘ φ ∘ step)) false).count (t+1) = t := by
  have full := pull_count step φ φ.surjective turn Turn.exact (fun _ _ => rfl) 0 t
  rw [Turn.exact_count] at full
  have l := pull_count step φ φ.surjective turn Turn.half (fun _ _ => rfl) false t
  have r := pull_count step (φ ∘ step) (φ.surjective.comp step.surjective)
    (fun x => turn (step x)) Turn.half (fun _ _ => rfl) false t
  rw [Turn.half_count] at l r
  exact ⟨full,l,r⟩

private theorem shared_observations (P : SpinePremises)
    [DecidableEq P.MargA] [DecidableEq P.MargB] [Nonempty P.MargA]
    (read : P.MargA → P.MargA × P.MargB) (h : Decodes P read)
    (ha : Fintype.card P.MargA = 2 ^ P.flowChannels)
    (hb : Fintype.card P.MargB = 2 ^ P.flowChannels)
    (nl : 2 ≤ registrations (Prod.fst ∘ read))
    (nr : 2 ≤ registrations (Prod.snd ∘ read))
    (step : Equiv.Perm P.MargA) (ok : Shared P read step) :
    (¬ ∃ g : P.MargA → P.MargA, ∀ x, (read (step x)).1 = g (read x).1) ∧
    (¬ ∃ g : P.MargB → P.MargB, ∀ x, (read (step x)).2 = g (read x).2) ∧
    Function.Injective (fun x => ((read x).1, (read (step x)).1)) ∧
    Function.Injective (fun x => ((read x).2, (read (step x)).2)) := by
  obtain ⟨φ,turn,l,r⟩ := source_phase P read h ha hb nl nr step ok
  have a := two_samples step φ turn (Prod.fst ∘ read) l
  have b := two_samples step (step.trans φ) (fun x => turn (step x)) (Prod.snd ∘ read) r
  exact ⟨a.1,b.1,a.2,b.2⟩

section Window

variable {O : Type} (step : Equiv.Perm X) (cut : FiniteCut X O M) (seed : M)

-- The decoder always sees the most recent sample, including the first.
private def Faithful : Prop :=
  ∃ decode : M → O, ∀ t x,
    decode (recordAtF ⟨step⟩ cut seed (t+1) x) = cut.obs ((step^[t]) x)

private theorem memory_min [Fintype X]
    (separate : Function.Injective (fun x => (cut.obs x, cut.obs (step x))))
    (faith : Faithful step cut seed)
    (zero : stepMergedBits ⟨step⟩ cut seed 1 = 0) :
    Fintype.card X ≤ Fintype.card M := by
  let W : ForwardWhole X := ⟨step⟩
  obtain ⟨decode, last⟩ := faith
  apply Fintype.card_le_of_injective (recordAtF W cut seed 2)
  intro x y eq
  have next : cut.obs (step x) = cut.obs (step y) :=
    (last 1 x).symm.trans ((congrArg decode eq).trans (last 1 y))
  have same := (stepMergedBits_eq_zero_iff W cut seed 1).mp zero (cut.obs (step x)) ⟨x,rfl⟩
  have mem (z : X) (h : cut.obs (step z) = cut.obs (step x)) :
      recordAtF W cut seed 1 z ∈ compatibleMem W cut seed 1 (cut.obs (step x)) :=
    (mem_compatibleMem _ _ _ _ _ _).mpr ⟨z,rfl,h⟩
  rw [recordAtF_succ, recordAtF_succ] at eq
  change cut.u _ (cut.obs (step x)) = cut.u _ (cut.obs (step y)) at eq
  rw [← next] at eq
  have prev := same (mem x rfl) (mem y next.symm) eq
  exact separate (Prod.ext ((last 0 x).symm.trans ((congrArg decode prev).trans (last 0 y))) next)

variable [Fintype O] (f : X → O) (start : O × O)

private def window : FiniteCut X O (O × O) := ⟨f, fun m o => (m.2, o)⟩

private theorem window_zero (separate : Function.Injective (fun x => (f x, f (step x)))) :
    Faithful step (window f) start ∧
    ∀ t, stepMergedBits ⟨step⟩ (window f) start t = 0 := by
  let W : ForwardWhole X := ⟨step⟩
  have last (t x) : (recordAtF W (window f) start (t+1) x).2 = f ((step^[t]) x) := by
    rw [recordAtF_succ]
    rfl
  refine ⟨⟨Prod.snd,last⟩, ?_⟩
  rintro (_ | t)
  · exact stepMergedBits_zero _ _ _
  apply (stepMergedBits_eq_zero_iff W _ _ _).mpr
  intro o _ a ha b hb eq
  obtain ⟨x,rfl,hx⟩ := (mem_compatibleMem _ _ _ _ _ _).mp ha
  obtain ⟨y,rfl,hy⟩ := (mem_compatibleMem _ _ _ _ _ _).mp hb
  have prev : f ((step^[t]) x) = f ((step^[t]) y) := by
    rw [← last, ← last]
    exact congrArg Prod.fst eq
  have next : f ((step^[t+1]) x) = f ((step^[t+1]) y) := hx.trans hy.symm
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at next
  have same := step.injective.iterate t (separate (Prod.ext prev next))
  rw [same]

-- Compatibility is tested at one time at a time. Global injectivity
-- would force every initial memory to recur simultaneously. A fixed
-- decoder could then report only one value at that positive time.
omit [Fintype O] in
private theorem finite_return [Fintype X] (faith : Faithful step cut seed)
    (varies : ∃ x y, cut.obs x ≠ cut.obs y) :
    ¬ Function.Injective (jointStepF ⟨step⟩ cut) := by
  intro inj
  let W : ForwardWhole X := ⟨step⟩
  let U := Equiv.ofBijective (jointStepF W cut) ⟨inj, Finite.surjective_of_injective inj⟩
  obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (orderOf_pos U).ne'
  have back (x : X) : recordAtF W cut seed (t+1) x = seed := by
    have eq : (jointStepF W cut)^[t+1] (x,seed) = (x,seed) := by
      change U^[t+1] (x,seed) = _
      rw [← Equiv.Perm.coe_pow, ← show orderOf U = t + 1 from ht, pow_orderOf_eq_one]
      rfl
    rw [jointStepF_iterate_eq] at eq
    exact congrArg Prod.snd eq
  obtain ⟨decode, last⟩ := faith
  have constant (x : X) : cut.obs x = decode seed := by
    obtain ⟨y,rfl⟩ := step.surjective.iterate t x
    exact (last t y).symm.trans (congrArg decode (back y))
  obtain ⟨x,y,diff⟩ := varies
  exact diff ((constant x).trans (constant y).symm)

-- Compare two receivers of the very same half-turn bit.
private theorem half_window [Fintype X] (φ : X ≃ Fin 4)
    (turn : ∀ x, φ (step x) = Turn.whole.T (φ x)) :
    let bit := Turn.half.obs ∘ φ
    let W : ForwardWhole X := ⟨step⟩
    (∀ t, (cutCount W (observe bit) false).count (t+1) = t) ∧
    Faithful step (window bit) (false,false) ∧
    (∀ t, (cutCount W (window bit) (false,false)).count t = 0) ∧
    (∀ (receiver : FiniteCut X Bool M) (m : M), receiver.obs = bit →
      Faithful step receiver m →
      (stepMergedBits W receiver m 1 = 0 → 4 ≤ Fintype.card M) ∧
      ¬ Function.Injective (jointStepF W receiver)) := by
  intro bit W
  have separate := (two_samples step φ turn bit (fun _ _ => Iff.rfl)).2
  obtain ⟨faith,zero⟩ := window_zero step bit (false,false) separate
  refine ⟨fun t => (phase_counts step φ turn t).2.1, faith, ?_, ?_⟩
  · intro t
    change ∑ k ∈ Finset.range t, stepMergedBits ⟨step⟩ (window bit) (false,false) k = 0
    exact Finset.sum_eq_zero fun k _ => zero k
  · intro receiver m obs accurate
    constructor
    · intro noMerge
      have sep : Function.Injective (fun x => (receiver.obs x, receiver.obs (step x))) := by
        rw [obs]
        exact separate
      have bound := memory_min step receiver m sep accurate noMerge
      rw [Fintype.card_congr φ, Fintype.card_fin] at bound
      exact bound
    · apply finite_return step receiver m accurate
      refine ⟨φ.symm 0, φ.symm 2, ?_⟩
      rw [obs]
      unfold bit
      simp only [Function.comp_apply, Equiv.apply_symm_apply]
      decide

-- Once both cells have been filled, the reachable memory follows the
-- same reversible square as the phase, including on repeated runs.
private theorem window_turn (φ : X ≃ Fin 4)
    (turn : ∀ x, φ (step x) = Turn.whole.T (φ x)) (t : ℕ) (x : X) :
    let cut := window (Turn.half.obs ∘ φ)
    let memory := fun k => recordAtF ⟨step⟩ cut (false,false) k x
    memory (t+3) = quarter (memory (t+2)) := by
  intro cut memory
  have flip : ∀ v, Turn.half.obs (Turn.whole.T (Turn.whole.T v)) = !Turn.half.obs v :=
    by decide
  unfold memory
  rw [recordAtF_succ, recordAtF_succ, recordAtF_succ]
  change (Turn.half.obs (φ ((step^[t+1]) x)), Turn.half.obs (φ ((step^[t+2]) x))) =
    (Turn.half.obs (φ ((step^[t+1]) x)), !Turn.half.obs (φ ((step^[t]) x)))
  rw [Function.iterate_succ_apply' _ (t+1), Function.iterate_succ_apply' _ t,
    turn, turn, turn, flip]

section Duration

variable [Fintype X] (sensor : FiniteCut X Bool M)
  (decode : M → Bool) (n : ℕ)

-- A ready memory can coincide with a running memory only at phases
-- whose preceding bit equals its fixed decoded value.
private def Tracks : Prop :=
  ∀ t < n, ∀ x, decode (recordAtF ⟨step⟩ sensor seed (t+1) x) = sensor.obs ((step^[t]) x)

private def live : Set (X × M) :=
  {z | ∃ t ≤ n, ∃ x, (jointStepF ⟨step⟩ sensor)^[t] (x,seed) = z}

omit [Fintype X] in
private theorem live_next (ok : Tracks step seed sensor decode (n+1)) (z)
    (hz : z ∈ live step seed sensor n) :
    decode (sensor.u z.2 (sensor.obs z.1)) = sensor.obs z.1 := by
  obtain ⟨t,ht,x,rfl⟩ := hz
  have h := ok t (by omega) x
  rw [jointStepF_iterate_eq]
  rw [recordAtF_succ] at h
  exact h

omit [Fintype X] in
private theorem live_prev (ok : Tracks step seed sensor decode n) (z)
    (hz : z ∈ live step seed sensor n) (used : z.2 ≠ seed) :
    decode z.2 = sensor.obs (step.symm z.1) := by
  obtain ⟨t,ht,x,rfl⟩ := hz
  cases t with
  | zero => exact (used rfl).elim
  | succ t =>
    rw [jointStepF_iterate_eq]
    change decode (recordAtF _ _ _ _ _) = sensor.obs (step.symm ((step^[t+1]) x))
    rw [Function.iterate_succ_apply', Equiv.symm_apply_apply]
    exact ok t ht x

private theorem live_size
    (rev : Function.Injective (jointStepF ⟨step⟩ sensor))
    (pair : Function.Bijective (fun x => (sensor.obs (step.symm x), sensor.obs x)))
    (ok : Tracks step seed sensor decode n) :
    2 * (n + 1) + 2 ≤ Nat.card (live step seed sensor n) := by
  classical
  let J := jointStepF (show ForwardWhole X from ⟨step⟩) sensor
  let e := Equiv.ofBijective _ pair
  let bad := fun i : Bool => e.symm (!decode seed, i)
  have last (i) : sensor.obs (step.symm (bad i)) = !decode seed :=
    congrArg Prod.fst (e.apply_symm_apply (!decode seed,i))
  let start : (Bool × Fin n) ⊕ X → X := Sum.elim (fun p => bad p.1) id
  let age : (Bool × Fin n) ⊕ X → ℕ := Sum.elim (fun p => p.2.val) (fun _ => n)
  have bound (p) : age p ≤ n := by
    cases p with
    | inl p => exact p.2.isLt.le
    | inr _ => exact le_rfl
  let path := fun p => J^[age p] (start p, seed)
  have inside (p) : path p ∈ live step seed sensor n := ⟨_, bound p, _, rfl⟩
  have separate (p q) (lt : age p < age q) : path p ≠ path q := by
    intro eq
    have le := bound q
    have prev : sensor.obs (step.symm (start p)) = !decode seed := by
      cases p with
      | inl p => exact last p.1
      | inr x => exact (lt.not_ge le).elim
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le lt
    have split : age q = age p + (k+1) := by omega
    unfold path at eq
    rw [split, Function.iterate_add_apply] at eq
    have hit := rev.iterate (age p) eq
    have h := ok k (by omega) (start q)
    rw [jointStepF_iterate_eq, Prod.mk.injEq] at hit
    rw [hit.1] at prev
    change sensor.obs (step.symm ((step^[k+1]) (start q))) = _ at prev
    rw [Function.iterate_succ_apply', Equiv.symm_apply_apply] at prev
    have impossible := (congrArg decode hit.2).trans (h.trans prev)
    cases hs : decode seed <;> simp [hs] at impossible
  have inject : Function.Injective path := by
    intro p q eq
    have same := le_antisymm (le_of_not_gt (fun h => separate _ _ h eq.symm))
      (le_of_not_gt (fun h => separate _ _ h eq))
    unfold path at eq
    rw [same] at eq
    have h : start p = start q := congrArg Prod.fst (rev.iterate (age q) eq)
    cases p <;> cases q
    · exact congrArg Sum.inl (Prod.ext (congrArg Prod.snd (e.symm.injective h)) (Fin.ext same))
    · exact (Fin.isLt _ |>.ne same).elim
    · exact (Fin.isLt _ |>.ne same.symm).elim
    · exact congrArg Sum.inr h
  have size := Fintype.card_le_of_injective (fun p => (⟨path p,inside p⟩ : ↥(live step seed sensor n)))
    (fun _ _ h => inject (congrArg Subtype.val h))
  have card : Fintype.card X = 4 := (Fintype.card_congr e).trans (by decide)
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, card] at size
  rw [Nat.card_eq_fintype_card]
  omega

-- At most two reachable joint states need an extra label beyond the
-- next memory value. They are the two initial phases whose previous
-- bit disagrees with the fixed seed decoder.
private theorem duration_bound
    (rev : Function.Injective (jointStepF ⟨step⟩ sensor))
    (pair : Function.Bijective (fun x => (sensor.obs (step.symm x), sensor.obs x)))
    (ok : Tracks step seed sensor decode (n+1)) :
    2 * (n + 1) ≤ Fintype.card M := by
  classical
  have short : Tracks step seed sensor decode n :=
    fun t ht => ok t (by omega)
  let L := ↥(live step seed sensor n)
  let prior (z : L) := sensor.obs (step.symm z.val.1)
  let bit (z : L) := sensor.obs z.val.1
  let next (z : L) := sensor.u z.val.2 (bit z)
  have last (z : L) : decode (next z) = bit z :=
    live_next step seed sensor decode n ok _ z.property
  have old (z : L) (h : decode z.val.2 ≠ prior z) :
      z.val.2 = seed ∧ prior z = !decode seed := by
    have eq : z.val.2 = seed := by
      by_contra used
      exact h (live_prev step seed sensor decode n short _ z.property used)
    rw [eq] at h
    exact ⟨eq, by cases h1 : prior z <;> cases h2 : decode seed <;> simp_all only
      [Bool.not_true, Bool.not_false, ne_eq, not_true_eq_false]⟩
  let code := fun z : L => if decode z.val.2 = prior z then
    (Sum.inl (next z) : M ⊕ Bool) else Sum.inr (bit z)
  have inj : Function.Injective code := by
    intro x y eq
    unfold code at eq
    split_ifs at eq with hx hy hy
    · have h := Sum.inl.inj eq
      have same := (last x).symm.trans ((congrArg decode h).trans (last y))
      have equal : (x.val.1, x.val.2) = (x.val.1, y.val.2) := by
        apply rev
        refine Prod.ext rfl ?_
        change sensor.u _ (bit x) = sensor.u _ (bit x)
        change sensor.u x.val.2 (bit x) = sensor.u y.val.2 (bit y) at h
        rw [← same] at h
        exact h
      have mem : x.val.2 = y.val.2 := (congrArg Prod.snd equal : (x.val.1,x.val.2).2 = (x.val.1,y.val.2).2)
      exact Subtype.ext (Prod.ext (pair.1 (Prod.ext (hx.symm.trans
        ((congrArg decode mem).trans hy)) same)) mem)
    · obtain ⟨a,b⟩ := old x hx
      obtain ⟨c,d⟩ := old y hy
      exact Subtype.ext (Prod.ext (pair.1 (Prod.ext (b.trans d.symm) (Sum.inr.inj eq)))
        (a.trans c.symm))
  have hi := Fintype.card_le_of_injective code inj
  rw [Fintype.card_sum, Fintype.card_bool] at hi
  have lo := live_size step seed sensor decode n rev pair short
  rw [Nat.card_eq_fintype_card] at lo
  exact Nat.le_of_add_le_add_right (lo.trans hi)

private theorem half_duration (φ : X ≃ Fin 4)
    (turn : ∀ x, φ (step x) = Turn.whole.T (φ x))
    (obs : sensor.obs = Turn.half.obs ∘ φ)
    (rev : Function.Injective (jointStepF ⟨step⟩ sensor))
    (ok : Tracks step seed sensor decode n) :
    2 * n ≤ Fintype.card M := by
  cases n with
  | zero => simp
  | succ k =>
    apply duration_bound step seed sensor decode k rev _ ok
    have sep := (two_samples step φ turn sensor.obs (by rw [obs]; exact fun _ _ => Iff.rfl)).2
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
    · intro x y eq
      apply step.symm.injective
      apply sep
      simpa only [step.apply_symm_apply] using eq
    · rw [Fintype.card_congr φ]
      decide

-- Index i represents i+2 samples, so every run has two observations.
private def atTime (i : Fin (n+1)) :=
  recordAtF ⟨step⟩ sensor seed (i.val+2)

omit [Fintype X] in
private theorem same_phase
    (sep : Function.Injective (fun x => (sensor.obs x, sensor.obs (step x))))
    (rev : Function.Injective (jointStepF ⟨step⟩ sensor))
    (ok : Tracks step seed sensor decode (n+2)) (i j : Fin (n+1)) (x y : X)
    (eq : atTime step seed sensor n i x = atTime step seed sensor n j y) :
    (step^[i.val+2]) x = (step^[j.val+2]) y := by
  let mem := fun t => recordAtF ⟨step⟩ sensor seed t
  have newBit : sensor.obs ((step^[i.val+1]) x) = sensor.obs ((step^[j.val+1]) y) :=
    (ok (i.val+1) (by omega) x).symm.trans
      ((congrArg decode eq).trans (ok (j.val+1) (by omega) y))
  have same : mem (i.val+1) x = mem (j.val+1) y := by
    have pair : ((step^[i.val+1]) x, mem (i.val+1) x) =
        ((step^[i.val+1]) x, mem (j.val+1) y) := by
      apply rev
      refine Prod.ext rfl ?_
      unfold atTime at eq
      rw [recordAtF_succ, recordAtF_succ] at eq
      change sensor.u (mem (i.val+1) x) (sensor.obs ((step^[i.val+1]) x)) =
        sensor.u (mem (j.val+1) y) (sensor.obs ((step^[j.val+1]) y)) at eq
      rw [← newBit] at eq
      exact eq
    exact congrArg Prod.snd pair
  have oldBit := (ok i.val (by omega) x).symm.trans
    ((congrArg decode same).trans (ok j.val (by omega) y))
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply' _ j.val] at newBit
  have a : (step^[i.val]) x = (step^[j.val]) y := sep (Prod.ext oldBit newBit)
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply' _ (j.val+1),
    Function.iterate_succ_apply' _ i.val, Function.iterate_succ_apply' _ j.val, a]

-- At any fixed time from the second sample on, the memory separates
-- all phases. The latest bit selects the update to undo, revealing
-- the preceding memory and therefore the preceding bit.
omit [Fintype X] in
private theorem record_injective
    (sep : Function.Injective (fun x => (sensor.obs x, sensor.obs (step x))))
    (rev : Function.Injective (jointStepF ⟨step⟩ sensor))
    (ok : Tracks step seed sensor decode (n+2)) :
    Function.Injective (recordAtF ⟨step⟩ sensor seed (n+2)) := by
  intro x y eq
  let i : Fin (n+1) := ⟨n, Nat.lt_succ_self _⟩
  exact step.injective.iterate (n+2) (same_phase step seed sensor decode n
    sep rev ok i i x y eq)

variable [DecidableEq M] [DecidableEq C]

private def snapshot (q : ProbDist X) (side : X → C) :=
  pushDist (fun x => (side x, recordAtF ⟨step⟩ sensor seed n x)) q

private theorem snapshot_cost (q : ProbDist X) (side : X → C)
    (inj : Function.Injective (recordAtF ⟨step⟩ sensor seed n)) (Q : ℝ) :
    Restore H seed (snapshot step seed sensor n q side) Q ↔
      H.bath.kT * (shannonEntropy q - shannonEntropy (pushDist side q)) ≤ Q := by
  have keep : shannonEntropy (snapshot step seed sensor n q side) = shannonEntropy q := by
    apply (shannonEntropy_push_eq_iff_injOn _ _).mpr
    exact fun _ _ _ _ eq => inj (congrArg Prod.snd eq)
  have out : fstMarginal (snapshot step seed sensor n q side) = pushDist side q := by
    rw [← first, snapshot, pushDist_pushDist]
    rfl
  rw [restore_endpoint, residual, keep, out]

private theorem half_uniform [Nonempty X] (φ : X ≃ Fin 4) :
    pushDist (Turn.half.obs ∘ φ) ProbDist.uniform = ProbDist.uniformBit := by
  ext b
  rw [pushDist_prob, Finset.sum_filter]
  let w := fun i : Fin 4 => if Turn.half.obs i = b then (Fintype.card X : ℝ)⁻¹ else 0
  change (∑ x, w (φ x)) = _
  rw [Equiv.sum_comp]
  cases b <;> norm_num [w, Turn.half, Fin.sum_univ_succ, Fintype.card_congr φ,
    ProbDist.uniformBit, ProbDist.uniform]

private theorem half_prices [Nonempty X] (φ : X ≃ Fin 4)
    (turn : ∀ x, φ (step x) = Turn.whole.T (φ x))
    (obs : sensor.obs = Turn.half.obs ∘ φ)
    (rev : Function.Injective (jointStepF ⟨step⟩ sensor))
    (ok : Tracks step seed sensor decode (n+2)) (Q : ℝ) :
    let q := (ProbDist.uniform : ProbDist X)
    let latest := fun x => sensor.obs ((step^[n+1]) x)
    let phase := fun x => φ ((step^[n+2]) x)
    let mem := recordAtF ⟨step⟩ sensor seed (n+2)
    2 * (n+2) ≤ Fintype.card M ∧
    shannonEntropy (pushDist mem q) = 2 * Real.log 2 ∧
    (Restore H seed (snapshot step seed sensor (n+2) q (fun _ => ())) Q ↔ 2 * price H ≤ Q) ∧
    (Restore H seed (snapshot step seed sensor (n+2) q latest) Q ↔ price H ≤ Q) ∧
    (Restore H seed (snapshot step seed sensor (n+2) q phase) Q ↔ 0 ≤ Q) := by
  intro q latest phase mem
  have sep := (two_samples step φ turn sensor.obs (by rw [obs]; exact fun _ _ => Iff.rfl)).2
  have inj := record_injective step seed sensor decode n sep rev ok
  have full : shannonEntropy q = 2 * Real.log 2 := by
    rw [shannonEntropy_uniform, log_size (n := 2) (by rw [Fintype.card_congr φ]; decide)]
    norm_num
  have last : pushDist latest q = ProbDist.uniformBit := by
    unfold latest
    rw [obs, ← Equiv.Perm.coe_pow]
    exact half_uniform ((step ^ (n+1)).trans φ)
  have keep : shannonEntropy (pushDist phase q) = shannonEntropy q :=
    (shannonEntropy_push_eq_iff_injOn _ _).mpr (φ.injective.comp (step.injective.iterate _)).injOn
  refine ⟨half_duration step seed sensor decode _ φ turn obs rev ok,
    ((shannonEntropy_push_eq_iff_injOn _ _).mpr inj.injOn).trans full, ?_⟩
  simp_rw [snapshot_cost _ _ _ _ _ _ _ inj, pushDist_const, shannonEntropy_pointMass,
    last, shannonEntropy_uniformBit, keep, full, price]
  ring_nf
  simp

-- The external phase and a known stopping time also suffice for an
-- explicit reversible clearing operation on the supported pairs.
omit [Fintype X] in
private theorem phase_clear (φ : X ≃ Fin 4) :
    ∃ W : Equiv.Perm (Fin 4 × M), (∀ x, W (W x) = x) ∧
      ∀ x, W (φ ((step^[n]) x), recordAtF ⟨step⟩ sensor seed n x) =
        (φ ((step^[n]) x), seed) := by
  let phase := (step ^ n).trans φ
  let mem := recordAtF ⟨step⟩ sensor seed n
  let W := Equiv.prodShear (Equiv.refl (Fin 4)) fun i => Equiv.swap (mem (phase.symm i)) seed
  refine ⟨W, ?_, ?_⟩
  · intro x
    exact Prod.ext rfl (Equiv.swap_apply_self _ _ _)
  · intro x
    rw [← Equiv.Perm.coe_pow]
    change (phase x, Equiv.swap (mem (phase.symm (phase x))) seed (mem x)) = (phase x, seed)
    rw [phase.symm_apply_apply, Equiv.swap_apply_left]

private theorem spine_snapshot (P : SpinePremises)
    [DecidableEq P.MargA] [DecidableEq P.MargB]
    (ha : Fintype.card P.MargA = 2 ^ P.flowChannels)
    (hb : Fintype.card P.MargB = 2 ^ P.flowChannels)
    (s : Equiv.Perm P.MargA) (cut : FiniteCut P.MargA Bool M)
    (sep : Function.Injective (fun x => (cut.obs x, cut.obs (s x))))
    (rev : Function.Injective (jointStepF ⟨s⟩ cut))
    (ok : Tracks s seed cut decode (n+2)) (side : P.MargA → C) (b : P.MargB) (Q : ℝ) :
    let q := fstMarginal (output P)
    Restore P.horMeasurer seed (snapshot s seed cut (n+2) q side) Q ↔
      LocalReset P.horMeasurer (output P) side b Q := by
  dsimp only
  have inj := record_injective s seed cut decode n sep rev ok
  obtain ⟨left, _, both⟩ := max_info _ ha hb (full_output P)
  rw [snapshot_cost _ _ _ _ _ _ _ inj, access_cost _ _ _ ha hb (full_output P),
    reading_law, left, both]

section UnknownTime

variable (times : ProbDist (Fin (n+1))) (initial : ProbDist X)

-- The joint law may correlate the duration with the initial state.
-- The duration is the number of observations minus two.
private def sampled (law : ProbDist (Fin (n+1) × X)) :=
  pushDist (fun p => (p.1, atTime step seed sensor n p.1 p.2)) law

private theorem sampled_time (law : ProbDist (Fin (n+1) × X)) :
    fstMarginal (sampled step seed sensor n law) = fstMarginal law := by
  rw [← first, sampled, pushDist_pushDist]
  exact first law

private theorem timing_balance (law : ProbDist (Fin (n+1) × X))
    (sep : Function.Injective (fun x => (sensor.obs x, sensor.obs (step x))))
    (rev : Function.Injective (jointStepF ⟨step⟩ sensor))
    (ok : Tracks step seed sensor decode (n+2)) :
    let q := sampled step seed sensor n law
    shannonEntropy q = shannonEntropy law ∧
    shannonEntropy (sndMarginal q) = shannonEntropy (sndMarginal law) +
      FeedbackBound.mutualInfo q - FeedbackBound.mutualInfo law := by
  let q := sampled step seed sensor n law
  have keep : shannonEntropy q = shannonEntropy law := by
    apply (shannonEntropy_push_eq_iff_injOn _ _).mpr
    rintro ⟨i,x⟩ _ ⟨j,y⟩ _ eq
    obtain rfl : i = j := congrArg Prod.fst eq
    exact Prod.ext rfl (step.injective.iterate _ (same_phase step seed sensor decode n
      sep rev ok i i x y (congrArg Prod.snd eq)))
  refine ⟨keep, ?_⟩
  unfold q at keep
  rw [FeedbackBound.mutualInfo, FeedbackBound.mutualInfo, keep, sampled_time]
  ring

private def timed := sampled step seed sensor n (times.prod initial)

private theorem time_marginal :
    fstMarginal (timed step seed sensor n times initial) = times := by
  rw [timed, sampled_time, fstMarginal_prod]

private theorem time_entropy
    (sep : Function.Injective (fun x => (sensor.obs x, sensor.obs (step x))))
    (rev : Function.Injective (jointStepF ⟨step⟩ sensor))
    (ok : Tracks step seed sensor decode (n+2)) :
    let q := timed step seed sensor n times initial
    shannonEntropy (sndMarginal q) = shannonEntropy initial + FeedbackBound.mutualInfo q := by
  have eq := (timing_balance step seed sensor decode n (times.prod initial) sep rev ok).2
  have zero : FeedbackBound.mutualInfo (times.prod initial) = 0 := by
    rw [FeedbackBound.mutualInfo_eq_zero_iff, fstMarginal_prod, sndMarginal_prod]
  rw [sndMarginal_prod, zero, sub_zero] at eq
  exact eq

private theorem time_positive
    (sep : Function.Injective (fun x => (sensor.obs x, sensor.obs (step x))))
    (rev : Function.Injective (jointStepF ⟨step⟩ sensor))
    (ok : Tracks step seed sensor decode (n+2))
    (full : ∀ x, 0 < initial.prob x) (varies : ∃ a b, sensor.obs a ≠ sensor.obs b)
    (i j : Fin (n+1)) (lt : i < j) (hi : 0 < times.prob i) (hj : 0 < times.prob j) :
    0 < FeedbackBound.mutualInfo (timed step seed sensor n times initial) := by
  let q := timed step seed sensor n times initial
  by_contra! le
  have ind := (FeedbackBound.mutualInfo_eq_zero_iff q).mp
    (le_antisymm le (FeedbackBound.mutualInfo_nonneg q))
  -- Independence would make every later memory available at the earlier time.
  have earlier (x : X) : ∃ y, atTime step seed sensor n i y = atTime step seed sensor n j x := by
    let m := atTime step seed sensor n j x
    have later : 0 < q.prob (j,m) := by
      unfold q timed sampled
      rw [pushDist_prob]
      exact Finset.sum_pos' (fun z _ => (times.prod initial).nonneg z)
        ⟨(j,x), Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩, mul_pos hj (full x)⟩
    have pos : 0 < q.prob (i,m) := by
      have fst : fstMarginal q = times := time_marginal _ _ _ _ _ _
      have snd := later.trans_le (prob_le_sndMarginal q j m)
      rw [ind, ProbDist.prod, fst]
      exact mul_pos hi snd
    by_contra! miss
    unfold q timed sampled at pos
    rw [pushDist_prob, Finset.sum_filter] at pos
    apply pos.not_ge
    refine Finset.sum_nonpos fun z _ => ?_
    split_ifs with h
    · obtain ⟨a,y⟩ := z
      obtain rfl : a = i := congrArg Prod.fst h
      exact (miss y (congrArg Prod.snd h)).elim
    · exact le_rfl
  -- Cancel the common suffix. The receiver would return to the seed
  -- at the time difference for every input phase.
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show i.val+1 ≤ j.val from lt)
  have reset (x : X) : recordAtF ⟨step⟩ sensor seed (d+1) x = seed := by
    obtain ⟨y,eq⟩ := earlier x
    let J := jointStepF (show ForwardWhole X from ⟨step⟩) sensor
    have joint : J^[i.val+2] (y,seed) = J^[j.val+2] (x,seed) := by
      unfold J
      rw [jointStepF_iterate_eq, jointStepF_iterate_eq]
      exact Prod.ext (same_phase step seed sensor decode n sep rev ok i j y x eq) eq
    rw [show j.val+2 = i.val+2+(d+1) by omega, Function.iterate_add_apply J (i.val+2) (d+1)] at joint
    have same := rev.iterate (i.val+2) joint
    rw [jointStepF_iterate_eq] at same
    exact (congrArg Prod.snd same).symm
  have constant (x : X) : sensor.obs x = decode seed := by
    obtain ⟨y,rfl⟩ := step.surjective.iterate d x
    exact (ok d (by omega) y).symm.trans (congrArg decode (reset y))
  obtain ⟨a,b,diff⟩ := varies
  exact diff ((constant a).trans (constant b).symm)

-- If the external time label is available, restoring the memory has
-- the fixed-time price. Otherwise the extra price is exactly kT I(T;M).
private theorem time_prices [Nonempty X] (φ : X ≃ Fin 4)
    (turn : ∀ x, φ (step x) = Turn.whole.T (φ x))
    (obs : sensor.obs = Turn.half.obs ∘ φ)
    (rev : Function.Injective (jointStepF ⟨step⟩ sensor))
    (ok : Tracks step seed sensor decode (n+2))
    (i j : Fin (n+1)) (lt : i < j) (hi : 0 < times.prob i) (hj : 0 < times.prob j) :
    let q := timed step seed sensor n times ProbDist.uniform
    let extra := H.bath.kT * FeedbackBound.mutualInfo q
    0 < extra ∧
    (∀ Q, Restore H seed q Q ↔ 2 * price H ≤ Q) ∧
    (∀ Q, (∃ r : ThermodynamicProcess (Ω := M) H.bath,
      r.initial = sndMarginal q ∧ r.final = ProbDist.pointMass seed ∧ r.heat ≤ Q) ↔
      2 * price H + extra ≤ Q) := by
  intro q extra
  have sep := (two_samples step φ turn sensor.obs (by rw [obs]; exact fun _ _ => Iff.rfl)).2
  have full (x : X) : 0 < (ProbDist.uniform : ProbDist X).prob x := by
    simp only [ProbDist.uniform]
    positivity
  have varies : ∃ a b, sensor.obs a ≠ sensor.obs b := by
    refine ⟨φ.symm 0, φ.symm 2, ?_⟩
    rw [obs]
    simp only [Function.comp_apply, φ.apply_symm_apply]
    decide
  have mass : shannonEntropy (sndMarginal q) =
      2 * Real.log 2 + FeedbackBound.mutualInfo q := by
    have e := time_entropy step seed sensor decode n times ProbDist.uniform sep rev ok
    dsimp only at e
    rw [shannonEntropy_uniform, log_size (n := 2) (by rw [Fintype.card_congr φ]; decide)] at e
    norm_num at e
    exact e
  refine ⟨mul_pos H.bath.kT_pos (time_positive step seed sensor decode n times _
    sep rev ok full varies i j lt hi hj), ?_, ?_⟩
  · intro Q
    have diff : residual q = 2 * Real.log 2 := by
      unfold FeedbackBound.mutualInfo at mass
      unfold residual
      linarith
    rw [restore_endpoint, diff, price]
    ring_nf
  · intro Q
    have cost : H.bath.kT * (shannonEntropy (sndMarginal q) -
        shannonEntropy (ProbDist.pointMass seed)) = 2 * price H + extra := by
      rw [shannonEntropy_pointMass, mass, price]
      unfold extra
      ring
    rw [← cost]
    constructor
    · rintro ⟨r,initial,final,paid⟩
      rw [← initial, ← final]
      exact (heat_ge_of_second_law r).trans paid
    · intro paid
      exact ⟨⟨_, _, _, second_law_of_heat_ge_entropy_drop _ _ le_rfl⟩, rfl, rfl, paid⟩

end UnknownTime

end Duration

section Timer

-- Age zero and false is the ready state. A true sample starts the
-- timer. The next sample distinguishes the two possible starting phases.
-- The permutation also specifies the unused wraparound transitions.
variable (k : ℕ)

private abbrev Cell (k : ℕ) := Fin (k+1) × Bool

private def advance (o : Bool) : Equiv.Perm (Cell k) :=
  let base : Equiv.Perm (Cell k) := Equiv.prodShear (finRotate (k+1)) fun i =>
    if i = 0 then Equiv.swap true o else Equiv.refl Bool
  base.trans (Equiv.swap (base (0,false)) (0,o))

private theorem advance_start (o : Bool) : advance k o (0,false) = (0,o) := by
  simp [advance]

private theorem advance_run (o : Bool) (x : Cell k) (used : x ≠ (0,false))
    (space : x.1.val < k) :
    advance k o x = (⟨x.1.val + 1, by omega⟩, if x.1 = 0 then o else x.2) := by
  let base : Equiv.Perm (Cell k) := Equiv.prodShear (finRotate (k+1)) fun i =>
    if i = 0 then Equiv.swap true o else Equiv.refl Bool
  have age : (base x).1 = (⟨x.1.val + 1, by omega⟩ : Fin (k+1)) := by
    change finRotate _ x.1 = _
    apply Fin.ext
    rw [finRotate_apply, Fin.val_add_one]
    simp [show x.1 ≠ Fin.last k from fun h => by rw [h, Fin.val_last] at space; omega]
  have ne : base x ≠ (0,o) := by
    intro eq
    have h := congrArg Fin.val (age.symm.trans (congrArg Prod.fst eq))
    simp at h
  change Equiv.swap (base (0,false)) (0,o) (base x) = _
  rw [Equiv.swap_apply_of_ne_of_ne (fun eq => used (base.injective eq)) ne]
  refine Prod.ext age ?_
  rcases x with ⟨i,b⟩
  by_cases h : i = 0
  · subst i
    cases b
    · exact (used rfl).elim
    · simp [base, Equiv.prodShear]
  · simp [base, Equiv.prodShear, h]

private def display (x : Cell k) : Bool :=
  if x.1 = 0 then x.2 else (quarter^[x.1.val - 1] (true,x.2)).2

private def timer (bit : X → Bool) : FiniteCut X Bool (Cell k) :=
  ⟨bit, fun x o => advance k o x⟩

omit [Fintype O] in
private theorem timer_tracks (bit : X → Bool)
    (flip : ∀ x, bit (step (step x)) = !bit x) :
    Tracks step (0,false) (timer k bit) (display k) (k+1) := by
  intro t ht x
  let seq := fun i : ℕ => bit ((step^[i]) x)
  let state := fun i => recordAtF ⟨step⟩ (timer k bit) (0,false) (i+1) x
  have move (i) : state (i+1) = advance k (seq (i+1)) (state i) := by
    unfold state
    rw [recordAtF_succ]
    rfl
  have inv (i : ℕ) (hi : i ≤ k) :
      (state i).1.val ≤ i ∧
      ((state i).1 = 0 → (state i).2 = seq i) ∧
      ((state i).1 ≠ 0 → (quarter^[(state i).1.val - 1]) (true,(state i).2) =
        (seq (i-1), seq i)) := by
    induction i with
    | zero =>
      have init : state 0 = (0,seq 0) := advance_start k _
      simp [init]
    | succ i ih =>
      obtain ⟨age,first,run⟩ := ih (by omega)
      rw [move]
      by_cases unused : state i = (0,false)
      · rw [unused, advance_start]
        simp
      rw [advance_run k _ _ unused (by omega)]
      have pos : (⟨(state i).1.val + 1, by omega⟩ : Fin (k+1)) ≠ 0 := by
        intro eq
        simpa using congrArg Fin.val eq
      refine ⟨Nat.succ_le_succ age, fun eq => (pos eq).elim, fun _ => ?_⟩
      simp only [Nat.add_sub_cancel]
      split_ifs with h
      · have val : (state i).2 = true := by
          cases eq : (state i).2
          · exact (unused (Prod.ext h eq)).elim
          · rfl
        rw [h, Fin.val_zero, Function.iterate_zero_apply, ← first h, val]
      · have a : 0 < (state i).1.val := Nat.pos_of_ne_zero (fun eq => h (Fin.ext eq))
        have prev : seq (i+1) = !seq (i-1) := by
          have eq : i+1 = (i-1)+1+1 := by omega
          unfold seq
          rw [eq, Function.iterate_succ_apply', Function.iterate_succ_apply', flip]
        have succ : (state i).1.val = ((state i).1.val - 1) + 1 := by omega
        rw [succ, Function.iterate_succ_apply', run h, prev]
        rfl
  obtain ⟨_,first,run⟩ := inv t (by omega)
  change display k (state t) = seq t
  unfold display
  split_ifs with h
  · exact first h
  · rw [run h]

omit [Fintype O] in
private theorem timer_reversible (bit : X → Bool) :
    Function.Bijective (jointStepF ⟨step⟩ (timer k bit)) :=
  (Equiv.prodShear step fun x => advance k (bit x)).bijective

omit [Fintype O] in
private theorem exact_duration [Fintype X] (φ : X ≃ Fin 4)
    (turn : ∀ x, φ (step x) = Turn.whole.T (φ x)) :
    let bit := Turn.half.obs ∘ φ
    IsLeast {size : ℕ | ∃ (R : Type) (_ : Fintype R) (sensor : FiniteCut X Bool R)
        (seed : R) (decode : R → Bool), Fintype.card R = size ∧ sensor.obs = bit ∧
        Function.Bijective (jointStepF ⟨step⟩ sensor) ∧ Tracks step seed sensor decode (k+1)}
      (2 * (k+1)) ∧
    ¬ Tracks step (0,false) (timer k bit) (display k) (k+2) := by
  intro bit
  have flip (x) : bit (step (step x)) = !bit x := by
    unfold bit
    simp only [Function.comp_apply, turn]
    exact (by decide : ∀ v, Turn.half.obs (Turn.whole.T (Turn.whole.T v)) =
      !Turn.half.obs v) _
  have card : Fintype.card (Cell k) = 2 * (k+1) := by
    simp [Cell, Nat.mul_comm]
  have rev := timer_reversible step k bit
  refine ⟨⟨⟨Cell k, inferInstance, timer k bit, (0,false), display k, card, rfl, rev,
    timer_tracks step k bit flip⟩, ?_⟩, ?_⟩
  · rintro size ⟨R,inst,sensor,init,decode,rfl,obs,joint,ok⟩
    exact half_duration step init sensor decode _ φ turn obs joint.1 ok
  · intro more
    have le := half_duration step (0,false) (timer k bit) (display k) _ φ turn rfl rev.1 more
    rw [card] at le
    omega

-- Stop one sample after the first true bit. On the quarter-turn cycle
-- the first true bit occurs within three samples, so four suffice.
private def triggered (v : Fin 4) : Fin 3 :=
  if Turn.half.obs v then 0 else if Turn.half.obs (Turn.whole.T v) then 1 else 2

private def received (v : Fin 4) :=
  atTime (finRotate 4) (0,false) (timer 3 Turn.half.obs) 2 (triggered v) v

private theorem trigger_table :
    (∀ v, Turn.half.obs ((Turn.whole.T^[(triggered v).val]) v) = true ∧
      ∀ j < (triggered v).val, Turn.half.obs ((Turn.whole.T^[j]) v) = false) ∧
    (∀ v, received v = (1,decide (v ≠ 1))) := by
  decide

private def triggerLaw :=
  pushDist (fun x => (triggered x, received x)) ProbDist.uniform

private theorem trigger_joint :
    shannonEntropy triggerLaw = 2 * Real.log 2 ∧
    shannonEntropy (fstMarginal triggerLaw) = 3 / 2 * Real.log 2 ∧
    shannonEntropy (sndMarginal triggerLaw) = 2 * Real.log 2 - 3 / 4 * Real.log 3 := by
  have total : shannonEntropy triggerLaw = 2 * Real.log 2 := by
    have inj : Function.Injective (fun x => (triggered x, received x)) := by
      exact fun x y => (by decide : ∀ a b, (triggered a, received a) =
        (triggered b, received b) → a = b) x y
    rw [triggerLaw, (shannonEntropy_push_eq_iff_injOn _ _).mpr inj.injOn,
      shannonEntropy_uniform, log_size (n := 2) (by decide)]
    norm_num
  have four : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  refine ⟨total, ?_, ?_⟩
  · have law : fstMarginal triggerLaw = pushDist triggered ProbDist.uniform := by
      rw [← first, triggerLaw, pushDist_pushDist]
      rfl
    have table : ∀ v, triggered v = if v.val < 2 then 0 else if v.val = 2 then 2 else 1 :=
      by decide
    rw [law]
    simp only [shannonEntropy, pushDist_prob, Finset.sum_filter]
    norm_num [ table, ProbDist.uniform,
      Fin.sum_univ_succ, Real.negMulLog_def, Real.log_div, four]
    ring
  · let bit := fun v : Fin 4 => decide (v ≠ 1)
    let encode := fun b : Bool => ((1 : Fin 4),b)
    have law : sndMarginal triggerLaw = pushDist encode (pushDist bit ProbDist.uniform) := by
      rw [← second, triggerLaw, pushDist_pushDist, pushDist_pushDist]
      congr 1
      exact funext trigger_table.2
    have inj : Function.Injective encode := fun _ _ h => congrArg Prod.snd h
    rw [law, (shannonEntropy_push_eq_iff_injOn _ _).mpr inj.injOn]
    simp only [shannonEntropy, pushDist_prob, Finset.sum_filter]
    norm_num [ bit, ProbDist.uniform,
      Fintype.sum_bool, Fin.sum_univ_succ, Real.negMulLog_def, Real.log_div, four]
    ring

-- The stopping time remains a separate record. Keeping it, losing
-- access to it and clearing both registers are three distinct tests.
private theorem trigger_prices (Q : ℝ) :
    let clear := fun {A : Type} [Fintype A] [DecidableEq A] (q : ProbDist A) (a : A) =>
      ∃ r : ThermodynamicProcess (Ω := A) H.bath, r.initial = q ∧
        r.final = ProbDist.pointMass a ∧ r.heat ≤ Q
    Tracks (finRotate 4) (0,false) (timer 3 Turn.half.obs) (display 3) 4 ∧
    Function.Bijective (jointStepF Turn.whole (timer 3 Turn.half.obs)) ∧
    (Restore H (0,false) triggerLaw Q ↔ price H / 2 ≤ Q) ∧
    (clear (sndMarginal triggerLaw) (0,false) ↔
      H.bath.kT * (2 * Real.log 2 - 3 / 4 * Real.log 3) ≤ Q) ∧
    (clear triggerLaw (0,0,false) ↔ 2 * price H ≤ Q) := by
  intro clear
  have eq {A : Type} [Fintype A] [DecidableEq A] (q : ProbDist A) (a : A) :
      clear q a ↔ H.bath.kT * shannonEntropy q ≤ Q := by
    have cost : shannonEntropy q - shannonEntropy (ProbDist.pointMass a) =
        shannonEntropy q := by rw [shannonEntropy_pointMass, sub_zero]
    rw [← cost]
    constructor
    · rintro ⟨r,initial,final,paid⟩
      rw [← initial, ← final]
      exact (heat_ge_of_second_law r).trans paid
    · intro paid
      exact ⟨⟨_, _, _, second_law_of_heat_ge_entropy_drop _ _ le_rfl⟩, rfl, rfl, paid⟩
  have move : (⇑(finRotate 4)) = Turn.whole.T := by funext x; rw [finRotate_apply]; rfl
  have joint : (⟨finRotate 4⟩ : ForwardWhole (Fin 4)) = Turn.whole := by
    rw [move]
  obtain ⟨allH,t,m⟩ := trigger_joint
  refine ⟨timer_tracks _ _ _ (by decide), ?_, ?_, ?_, ?_⟩
  · rw [← joint]
    exact timer_reversible _ _ _
  · rw [restore_endpoint, residual, allH, t, price]
    ring_nf
  · rw [eq, m]
  · rw [eq, allH, price]
    ring_nf

end Timer

end Window

end TurnLink

end Reuse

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
#print axioms room
#print axioms full_bath
#print axioms balance
#print axioms strict
#print axioms unchanged
#print axioms residual_bound
#print axioms physical_bounds
#print axioms two_bit_residual
#print axioms best
#print axioms exchange_energy
#print axioms same_success
#print axioms tradeoff
#print axioms least_heat
#print axioms hidden_bit_heat
#print axioms comparison
#print axioms conservative
#print axioms cyclic_bound
#print axioms cyclic_best
#print axioms mean_best
#print axioms crossings
#print axioms moves_store
#print axioms disturbance
#print axioms guess_exists
#print axioms guess_bound
#print axioms sharp
#print axioms batch
#print axioms pair_batch
#print axioms reading_mass
#print axioms spine_guess
#print axioms spine_batch
#print axioms certain_iff
#print axioms reading_law
#print axioms reading_capacity
#print axioms heat_saturation
#print axioms spine_heat
#print axioms skew
#print axioms necessary
#print axioms sufficient
#print axioms spine_memory
#print axioms pair_memory
#print axioms memory_balance
#print axioms restore_cost
#print axioms restore_tight
#print axioms spine_restore
#print axioms recovery_iff
#print axioms level_recovery
#print axioms finite_level
#print axioms gibbs_recovery
#print axioms flat_level
#print axioms spine_recovery
#print axioms pair_cycle
#print axioms measured_bound
#print axioms measured_sharp
#print axioms measured_spine
#print axioms interval_pair
#print axioms measured_swap
#print axioms normalized
#print axioms thermal_invariant
#print axioms thermal_spine
#print axioms perm_count
#print axioms phase_laws
#print axioms phase_fixed
#print axioms phase_spine
#print axioms branch_volume
#print axioms phase_depth
#print axioms stop_collision
#print axioms keep_depth
#print axioms keep_code
#print axioms restore_endpoint
#print axioms clock_cost
#print axioms clock_free
#print axioms clock_target
#print axioms reading_entropy
#print axioms spine_clock
#print axioms clock_reaches
#print axioms first_exit
#print axioms exit_reading
#print axioms exit_entropy
#print axioms cyclic_exit
#print axioms spine_exit
#print axioms four_exit
#print axioms source_unique
#print axioms source_law
#print axioms source_cost
#print axioms source_distinct
#print axioms exit_count
#print axioms source_sizes
#print axioms shared_exit
#print axioms binary_label
#print axioms corners
#print axioms turn_exit
#print axioms shared_iff
#print axioms only_turn
#print axioms shared_order
#print axioms pull_count
#print axioms source_phase
#print axioms two_samples
#print axioms phase_counts
#print axioms shared_observations
#print axioms memory_min
#print axioms window_zero
#print axioms finite_return
#print axioms half_window
#print axioms window_turn
#print axioms live_next
#print axioms live_prev
#print axioms live_size
#print axioms duration_bound
#print axioms half_duration
#print axioms advance_start
#print axioms advance_run
#print axioms timer_tracks
#print axioms timer_reversible
#print axioms exact_duration
#print axioms record_injective
#print axioms snapshot_cost
#print axioms half_uniform
#print axioms half_prices
#print axioms phase_clear
#print axioms spine_snapshot
#print axioms same_phase
#print axioms time_marginal
#print axioms time_entropy
#print axioms time_positive
#print axioms time_prices
#print axioms sampled_time
#print axioms timing_balance
#print axioms trigger_table
#print axioms trigger_joint
#print axioms trigger_prices

namespace SharedHorizon

open SpineWitnessCurved SpineWitnessMatter Matrix

/-- The null generator in SpinePremises has no prescribed normalization. -/
theorem rescale (hk : IsNull k) {a : ℝ} (ha : 0 < a) :
    IsNull (a • k) ∧ H.deltaQ (a • k) = a ^ 2 * H.deltaQ k := by
  have quad (A : Matrix (Fin d) (Fin d) ℝ) :
      (a • k) ⬝ᵥ (A *ᵥ (a • k)) = a ^ 2 * (k ⬝ᵥ (A *ᵥ k)) := by
    rw [Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
    ring
  have hn : IsNull (a • k) := by
    refine ⟨?_,smul_ne_zero ha.ne' hk.2⟩
    unfold minkowskiForm
    rw [quad,show k ⬝ᵥ (minkowskiMatrix d *ᵥ k) = 0 from hk.1,mul_zero]
  refine ⟨hn,?_⟩
  rw [H.heat_flux _ hn,H.heat_flux _ hk,quad]
  ring

abbrev center := field.measurer 0

def factor := Real.sqrt (price center * mM / center.deltaQ nullVec4)

theorem exact_export :
    IsNull (factor • nullVec4) ∧
    (cycleRun center.bath mM).totalHeat = center.deltaQ (factor • nullVec4) := by
  have pos : 0 < center.deltaQ nullVec4 := (interior_positive 0 (by norm_num)).2.1
  have count : 0 < mM := by unfold mM; positivity
  have ratio := div_pos (mul_pos (price_pos center) (Nat.cast_pos.mpr count)) pos
  obtain ⟨hn,eq⟩ := rescale center nullVec4_isNull (Real.sqrt_pos.mpr ratio)
  refine ⟨hn,?_⟩
  rw [cycle_price center, factor, eq, Real.sq_sqrt ratio.le, div_mul_cancel₀ _ pos.ne']

/-- On this ray any smaller positive scale fails even if the microscopic
implementation of the registrar and the reversible interaction can vary. -/
theorem threshold {a : ℝ} (ha : 0 < a) :
    Fits center (a • nullVec4) mM ↔ factor ≤ a := by
  have pos : 0 < center.deltaQ nullVec4 := (interior_positive 0 (by norm_num)).2.1
  rw [fixed, (rescale center nullVec4_isNull ha).2, ← div_le_iff₀ pos, factor,
    Real.sqrt_le_iff]
  exact ⟨fun h => ⟨ha.le,h⟩,fun h => h.2⟩

#print axioms threshold

open MeasureTheory

theorem directional (x : Geometry.Vec 2) (v : Fin 4 → ℝ) :
    field.deltaQ x v = (v 0 ^ 2 + v 1 ^ 2) * disk x / SpineWitnessCurved.total := by
  have eq : frames.R x = Matrix.diagonal ![2 * (SpineWitnessCurved.scale * disk x), 2 * (SpineWitnessCurved.scale * disk x), 0, 0] :=
    chart_ricci x
  change ((1 : ℝ) / 1 * 1) * (v ⬝ᵥ ((stressScale wEta • frames.R x) *ᵥ v)) = _
  rw [eq,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]
  have hp : 0 < stressScale wEta := by unfold stressScale; have := wEta_pos; positivity
  simp [mulVec, dotProduct, Fin.sum_univ_succ, SpineWitnessCurved.scale, _root_.mul_inv_rev, div_eq_mul_inv]
  field_simp

section Profile

variable {Y : Type} {r : Geometry.Region Y d} (F : MeasurerField r)
  (o : Y) (u : Fin d → ℝ) (w : Y → (Fin d → ℝ) → ℝ)

/-- The two amplitudes are independent. The shape is shared, including
the conversion of local area to heat units. -/
def CommonProfile : Prop :=
  ∀ x v, IsNull v →
    (F.measurer x).deltaQ v = w x v * (F.measurer o).deltaQ u ∧
    (F.measurer x).temperature * (F.measurer x).η * (F.measurer x).deltaA v =
      w x v * ((F.measurer o).temperature * (F.measurer o).η * (F.measurer o).deltaA u)

theorem one_reading (hd : 3 ≤ d) (hu : IsNull u) (profile : CommonProfile F o u w) :
    FieldTest F hd ↔ gap (F.measurer o) u = 0 := by
  constructor
  · intro test
    exact sub_eq_zero.mpr (((finite_balance _ hd).mpr (test o)) u hu)
  · intro eq x
    apply (finite_balance _ hd).mp
    intro v hv
    obtain ⟨heat,area⟩ := profile x v hv
    rw [heat,area,sub_eq_zero.mp eq]

end Profile

def shape (x : Geometry.Vec 2) (v : Fin 4 → ℝ) :=
  (v 0 ^ 2 + v 1 ^ 2) * disk x / 2

/-- Obtain the area profile directly from the chart, independently of
the ledger balance to be tested. -/
theorem chart_area (x : Geometry.Vec 2) (v : Fin 4 → ℝ) (hv : IsNull v) :
    (field.measurer x).deltaA v =
      (v 0 ^ 2 + v 1 ^ 2) * (2 * (SpineWitnessCurved.scale * disk x)) := by
  rw [(field.measurer x).raychaudhuri_area v hv]
  change 1 * (v ⬝ᵥ (frames.R x *ᵥ v)) = _
  have eq : frames.R x = Matrix.diagonal ![2 * (SpineWitnessCurved.scale * disk x),
    2 * (SpineWitnessCurved.scale * disk x), 0, 0] := chart_ricci x
  rw [eq]
  simp [mulVec, dotProduct, Fin.sum_univ_succ]
  ring

private theorem same_temp (x : Geometry.Vec 2) :
    (field.measurer x).temperature = (field.measurer 0).temperature := by
  rw [measurer_temperature,measurer_temperature]
  rw [show (field.measurer x).ħ = (field.measurer 0).ħ from rfl,
    show (field.measurer x).c = (field.measurer 0).c from rfl,
    show (field.measurer x).ℓ = (field.measurer 0).ℓ from rfl]

theorem chart_profile : CommonProfile field 0 nullVec4 shape := by
  intro x v hv
  constructor
  · change field.deltaQ x v = shape x v * field.deltaQ 0 nullVec4
    rw [directional,directional]
    unfold shape
    norm_num [show disk 0 = 1 by norm_num [disk],nullVec4,basisVec]
    ring
  · rw [chart_area x v hv,chart_area 0 nullVec4 nullVec4_isNull]
    rw [same_temp x]
    have same : (field.measurer x).η = (field.measurer 0).η := rfl
    rw [same]
    unfold shape
    norm_num [show disk 0 = 1 by norm_num [disk],nullVec4,basisVec]
    ring

theorem chart_test : FieldTest field (by decide : 3 ≤ 4) ↔ gap center nullVec4 = 0 :=
  one_reading field 0 nullVec4 shape _ nullVec4_isNull chart_profile

#print axioms one_reading
#print axioms chart_area
#print axioms chart_profile
#print axioms chart_test


theorem chart_joint (x : Geometry.Vec 2) (v : Fin 4 → ℝ) (hv : IsNull v) (K : ℕ) :
    ((∃ Λ : ℝ, ∀ y : Geometry.Vec 2,
      SpineWitnessCurved.region.R y -
        ((1 / 2 : ℝ) * minkowskiTrace (SpineWitnessCurved.region.R y)) • minkowskiMatrix 4 +
        Λ • minkowskiMatrix 4 = (8 * Real.pi * newtonG field.ħ field.η) • SpineWitnessCurved.region.T y) ∧
      ∃ m, Nonempty (Interlock.DimFlowRecorder 3 K m) ∧ Fits (field.measurer x) v m) ↔
    gap center nullVec4 = 0 ∧ price center * leastChannels 3 K ≤
      shape x v * center.deltaQ nullVec4 := by
  rw [← field_equation field (by decide : 3 ≤ 4),chart_test,flow_fits,
    (chart_profile x v hv).1]
  have same : price (field.measurer x) = price center := by
    rw [price,price,bath_kT,bath_kT,same_temp x]
  rw [same]

#print axioms chart_joint

private theorem disk_integrable : Integrable disk := by
  by_contra h
  have pos := (interior_positive 0 (by norm_num)).2.1
  rw [directional, SpineWitnessCurved.total, integral_undef h] at pos
  simp at pos

theorem disk_lower : 1 / 8 ≤ SpineWitnessCurved.total := by
  have hi := disk_integrable
  let a : Geometry.Vec 2 := fun _ => -1/4
  let b : Geometry.Vec 2 := fun _ => 1/4
  have hab : a ≤ b := by intro i; norm_num [a,b]
  have mid : Real.smoothTransition (1/2) = 1/2 := by
    have h := Real.smoothTransition.pos_denom (1/2)
    unfold Real.smoothTransition
    rw [div_eq_iff h.ne']
    norm_num
    ring
  calc
    1 / 8 = ∫ _ : Geometry.Vec 2 in Set.Icc a b, (1/2 : ℝ) := by
      rw [setIntegral_const, Measure.real, Real.volume_Icc_pi_toReal hab]
      norm_num [a,b,Fin.prod_univ_succ]
    _ ≤ ∫ x in Set.Icc a b, disk x := by
      refine setIntegral_mono_on (integrableOn_const measure_Icc_lt_top.ne)
        hi.integrableOn measurableSet_Icc ?_
      intro x hx
      have sq (i) : x i ^ 2 ≤ 1/16 := by
        have lo : -1/4 ≤ x i := hx.1 i
        have up : x i ≤ 1/4 := hx.2 i
        nlinarith
      exact mid.ge.trans (Real.smoothTransition.monotone (by linarith [sq 0,sq 1]))
    _ ≤ SpineWitnessCurved.total := setIntegral_le_integral hi (Filter.Eventually.of_forall fun x =>
      Real.smoothTransition.nonneg _)

/-- The factor includes the spatial contribution to the null contraction.
Derive it before integrating, without substituting the unit source mass. -/
theorem heat_density (x : Geometry.Vec 2) (v : Fin 4 → ℝ) :
    field.deltaQ x v = (v 0 ^ 2 + v 1 ^ 2) * SpineWitnessCurved.region.T x 0 0 := by
  have eq : frames.R x = Matrix.diagonal ![2 * (SpineWitnessCurved.scale * disk x),
    2 * (SpineWitnessCurved.scale * disk x), 0, 0] := chart_ricci x
  change ((1 : ℝ) / 1 * 1) * (v ⬝ᵥ ((stressScale wEta • frames.R x) *ᵥ v)) =
    _ * (stressScale wEta • frames.R x) 0 0
  rw [eq,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]
  simp [mulVec, dotProduct, Fin.sum_univ_succ]
  ring

theorem heat_mass (v : Fin 4 → ℝ) :
    (∫ x : Geometry.Vec 2, field.deltaQ x v) = (v 0 ^ 2 + v 1 ^ 2) * weak.sourceMass := by
  simp_rw [heat_density]
  rw [integral_const_mul,source_mass]

/-- Recover a local reading from its plane integral using the known disk
profile. The integral alone would leave the spatial distribution free. -/
theorem local_from_total (x : Geometry.Vec 2) (v : Fin 4 → ℝ) :
    field.deltaQ x v = disk x / SpineWitnessCurved.total *
      (∫ y : Geometry.Vec 2, field.deltaQ y v) := by
  simp_rw [directional]
  rw [integral_div,integral_const_mul]
  change _ = _ * (_ * SpineWitnessCurved.total / SpineWitnessCurved.total)
  have ht : 0 < SpineWitnessCurved.total := by linarith [disk_lower]
  field_simp

theorem exterior_mass (r : ℝ) (hr : 1 / 2 ≤ r) :
    weak.sourceMass = -r * weak.potential r := by
  have pot := (exterior_law r hr ![r,0] (by simp)).2.1
  rw [source_mass] at pot
  have pos : 0 < r := by linarith
  rw [pot]
  field_simp

def inferredHeat (r Φ : ℝ) (x : Geometry.Vec 2) (v : Fin 4 → ℝ) :=
  disk x / SpineWitnessCurved.total * ((v 0 ^ 2 + v 1 ^ 2) * (-r * Φ))

theorem exterior_heat (r : ℝ) (hr : 1 / 2 ≤ r) (x : Geometry.Vec 2) (v : Fin 4 → ℝ) :
    (field.measurer x).deltaQ v = inferredHeat r (weak.potential r) x v := by
  change field.deltaQ x v = _
  rw [local_from_total,heat_mass,exterior_mass r hr]
  rfl

theorem exterior_flow (r : ℝ) (hr : 1 / 2 ≤ r) (x : Geometry.Vec 2)
    (v : Fin 4 → ℝ) (K : ℕ) :
    (∃ m, Nonempty (Interlock.DimFlowRecorder 3 K m) ∧ Fits (field.measurer x) v m) ↔
      price (field.measurer x) * leastChannels 3 K ≤ inferredHeat r (weak.potential r) x v := by
  rw [flow_fits,exterior_heat r hr]

#print axioms heat_density
#print axioms heat_mass
#print axioms local_from_total
#print axioms exterior_mass
#print axioms exterior_heat
#print axioms exterior_flow
/-- The absolute sensitivity is exact. Farther exterior readings at the
same absolute precision have proportionally larger uncertainty. -/
theorem exterior_error (r : ℝ) (hr : 1 / 2 ≤ r) (x : Geometry.Vec 2)
    (v : Fin 4 → ℝ) (Φ : ℝ) :
    |inferredHeat r Φ x v - (field.measurer x).deltaQ v| =
      disk x / SpineWitnessCurved.total * (v 0 ^ 2 + v 1 ^ 2) * r * |Φ - weak.potential r| := by
  rw [exterior_heat r hr]
  have ht : 0 < SpineWitnessCurved.total := by linarith [disk_lower]
  have hp : 0 < r := by linarith
  have hd : 0 ≤ disk x := Real.smoothTransition.nonneg _
  let a := disk x / SpineWitnessCurved.total * (v 0 ^ 2 + v 1 ^ 2) * r
  have ha : 0 ≤ a := by unfold a; positivity
  have diff : inferredHeat r Φ x v - inferredHeat r (weak.potential r) x v =
      -(a * (Φ - weak.potential r)) := by unfold inferredHeat a; ring
  rw [diff,abs_neg,abs_mul,abs_of_nonneg ha]

theorem exterior_decision (r : ℝ) (hr : 1 / 2 ≤ r) (x : Geometry.Vec 2)
    (v : Fin 4 → ℝ) (K : ℕ) {Φ ε : ℝ} (err : |Φ - weak.potential r| ≤ ε) :
    let margin := disk x / SpineWitnessCurved.total * (v 0 ^ 2 + v 1 ^ 2) * r * ε
    let cost := price (field.measurer x) * leastChannels 3 K
    let ok := ∃ m, Nonempty (Interlock.DimFlowRecorder 3 K m) ∧ Fits (field.measurer x) v m
    (cost ≤ inferredHeat r Φ x v - margin → ok) ∧
    (inferredHeat r Φ x v + margin < cost → ¬ ok) := by
  intro margin cost ok
  have ht : 0 < SpineWitnessCurved.total := by linarith [disk_lower]
  have hp : 0 < r := by linarith
  have hd : 0 ≤ disk x := Real.smoothTransition.nonneg _
  have bound : |inferredHeat r Φ x v - (field.measurer x).deltaQ v| ≤ margin := by
    rw [exterior_error r hr]
    exact mul_le_mul_of_nonneg_left err (by positivity)
  have iffFit : ok ↔ cost ≤ (field.measurer x).deltaQ v := flow_fits _ _ _
  rw [iffFit]
  rw [abs_le] at bound
  constructor <;> intro h <;> linarith

#print axioms exterior_error
#print axioms exterior_decision

/-- Under balance the same integral is obtained from the area ledger. -/
theorem area_mass (v : Fin 4 → ℝ) (hv : IsNull v) :
    (∫ x : Geometry.Vec 2, (field.measurer x).temperature * (field.measurer x).η *
      (field.measurer x).deltaA v) = (v 0 ^ 2 + v 1 ^ 2) * weak.sourceMass := by
  have test := (field_registration field (by decide : 3 ≤ 4)).mpr SpineWitnessCurved.balance
  have eq (x : Geometry.Vec 2) : (field.measurer x).temperature * (field.measurer x).η *
      (field.measurer x).deltaA v = field.deltaQ x v :=
    (((finite_balance _ (by decide : 3 ≤ 4)).mpr (test x)) v hv).symm
  simp_rw [eq]
  exact heat_mass v

#print axioms area_mass

theorem normalized_bound (x : Geometry.Vec 2) (v : Fin 4 → ℝ) (hv : IsNull v)
    (time : |v 0| ≤ 1) : field.deltaQ x v ≤ 16 := by
  have eq := hv.1
  simp [minkowskiForm,minkowskiMatrix,mulVec,dotProduct,Fin.sum_univ_succ] at eq
  have h0 : v 0 ^ 2 ≤ 1 := by nlinarith [abs_le.mp time |>.1, abs_le.mp time |>.2]
  have h1 : v 1 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (v 2),sq_nonneg (v 3)]
  rw [directional,div_le_iff₀ (by linarith [disk_lower] : 0 < SpineWitnessCurved.total)]
  have h := mul_le_mul_of_nonneg_left (show disk x ≤ 1 from Real.smoothTransition.le_one _)
    (show 0 ≤ v 0 ^ 2 + v 1 ^ 2 by positivity)
  linarith [disk_lower]

theorem cutoff_exact : mK = 33 := by
  let b := 128 * (BlackHole.bhBits BlackHole.naturalUnits 1 + 1)
  have bounds : 2440 ≤ b ∧ b ≤ 2460 := by
    unfold b
    rw [BlackHole.bhBits_natural]
    have pos := Real.log_pos (by norm_num : (1:ℝ) < 2)
    constructor <;> field_simp <;>
      linarith [Real.pi_gt_d2,Real.pi_lt_d2,Real.log_two_lt_d9,Real.log_two_gt_d9]
  have bp : 0 < b := by linarith
  have pow : (b ^ ((4:ℝ)/9)) ^ (9:ℕ) = b ^ (4:ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul bp.le]
    norm_num
  have lo : 32 ≤ b ^ ((4:ℝ)/9) := by
    by_contra! h
    have le := pow_le_pow_left₀ (Real.rpow_nonneg bp.le _) h.le 9
    rw [pow] at le
    linarith [pow_le_pow_left₀ (by norm_num) bounds.1 4]
  have hi : b ^ ((4:ℝ)/9) < 33 := by
    by_contra! h
    have le := pow_le_pow_left₀ (by norm_num) h 9
    rw [pow] at le
    linarith [pow_le_pow_left₀ bp.le bounds.2 4]
  have small : (2:ℝ) ^ ((4:ℝ)/3) ≤ 32 := by
    calc
      _ ≤ (2:ℝ) ^ (5:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 32 := by norm_num
  unfold mK mCascade
  rw [lossyCascade_cutoffRatio,wThreshold,Interlock.horizonInterlockThreshold,
    max_eq_right (small.trans lo)]
  apply (Nat.floor_eq_iff (by positivity)).mpr
  push_cast
  constructor <;> linarith

theorem recorder_floor {count : ℕ} (R : Interlock.DimFlowRecorder 3 mK count) :
    8976 ≤ count := by
  change (Σ' (recorder : Whole.SelfUpdateRecorder mK count)
    (U : Set (Whole.resolvedVelocities mK)), IsOpen U ∧ U.Nonempty ∧
      ∀ v ∈ U, recorder.eval v = Whole.resolvedVertex mK v v) at R
  obtain ⟨recorder,U,op,ne,ok⟩ := R
  have h := Whole.self_update_recorder_lower recorder op ne ok
  rw [cutoff_exact] at h
  norm_num [Whole.retainedCount] at h
  omega

theorem price_bound (x : Geometry.Vec 2) : 11 / 100 < price (field.measurer x) := by
  rw [price,bath_kT,measurer_temperature]
  change 11 / 100 < 1 * 1 / (2 * Real.pi * 1) * Real.log 2
  rw [div_mul_eq_mul_div,lt_div_iff₀ (by positivity)]
  linarith [Real.pi_lt_d2,Real.log_two_gt_d9]
/-- A conservative upper bound for this chart at fixed time normalization. -/
theorem normalized_capacity (x : Geometry.Vec 2) (v : Fin 4 → ℝ) (hv : IsNull v)
    (time : |v 0| ≤ 1) {count : ℕ} (fit : Fits (field.measurer x) v count) :
    count < 146 := by
  have p := price_bound x
  have budget := ((fixed _).mp fit).trans (normalized_bound x v hv time)
  by_contra! h
  have lo : (146 : ℝ) ≤ count := by exact_mod_cast h
  linarith [mul_le_mul_of_nonneg_left lo (price_pos (field.measurer x)).le]

/-- Even the least admissible channel count fails at unit normalization. -/
theorem compact_obstruction (x : Geometry.Vec 2) (v : Fin 4 → ℝ) (hv : IsNull v)
    (time : |v 0| ≤ 1) {count : ℕ} (R : Interlock.DimFlowRecorder 3 mK count) :
    ¬ Fits (field.measurer x) v count := by
  intro fit
  have := normalized_capacity x v hv time fit
  have := recorder_floor R
  omega

/-! A reduced inverse problem on plane densities. The original
density comes with a shared chart. We retain the mass potential law
and the central directional heat law as observables. -/
namespace Density

abbrev Plane := Geometry.Vec 2

def concentrated (a : ℝ) (x : Plane) :=
  a ^ 2 * SpineWitnessCurved.region.T (a • x) 0 0

def potential (ρ : Plane → ℝ) (r : ℝ) := -(∫ x, ρ x) / r

def signal (ρ : Plane → ℝ) := 2 * ρ 0

theorem mass {a : ℝ} (ha : 1 ≤ a) :
    (∫ x, concentrated a x) = weak.sourceMass := by
  have pos : 0 < a := by linarith
  unfold concentrated
  rw [integral_const_mul,Measure.integral_comp_smul_of_nonneg volume
    (fun x : Plane => SpineWitnessCurved.region.T x 0 0) a (hR := pos.le)]
  have dim : Module.finrank ℝ Plane = 2 := by simp [Plane,Geometry.Vec]
  rw [dim,smul_eq_mul,source_mass]
  field_simp

theorem outside {a : ℝ} (ha : 1 ≤ a) (x : Plane)
    (hx : 1 ≤ 4 * (x 0 ^ 2 + x 1 ^ 2)) : concentrated a x = 0 := by
  have h : 1 ≤ 4 * ((a • x) 0 ^ 2 + (a • x) 1 ^ 2) := by
    simp only [Pi.smul_apply,smul_eq_mul,mul_pow]
    nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ a ^ 2 by nlinarith)
      (show 0 ≤ x 0 ^ 2 + x 1 ^ 2 by positivity)]
  rw [concentrated,(exterior_vacuum _ h).2]
  simp

theorem same_exterior {a : ℝ} (ha : 1 ≤ a) (r : ℝ) (hr : 1 / 2 ≤ r) :
    potential (concentrated a) r = weak.potential r := by
  rw [potential,mass ha,exterior_mass r hr]
  have pos : 0 < r := by linarith
  field_simp

theorem center_signal (a : ℝ) :
    signal (concentrated a) = a ^ 2 * center.deltaQ nullVec4 := by
  change 2 * (a ^ 2 * SpineWitnessCurved.region.T (a • (0 : Plane)) 0 0) =
    a ^ 2 * field.deltaQ 0 nullVec4
  rw [smul_zero,heat_density]
  norm_num [nullVec4,basisVec]
  ring

theorem nonnegative (a : ℝ) (x : Plane) : 0 ≤ concentrated a x := by
  apply mul_nonneg (sq_nonneg _)
  have h := (heat_density (a • x) nullVec4).symm.trans (directional _ _)
  norm_num [nullVec4,basisVec] at h
  have ht : 0 < SpineWitnessCurved.total := by linarith [disk_lower]
  have hd : 0 ≤ disk (a • x) := Real.smoothTransition.nonneg _
  nlinarith [div_nonneg (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) hd) ht.le]

theorem center_identifies {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    signal (concentrated a) = signal (concentrated b) ↔ a = b := by
  have pos : 0 < center.deltaQ nullVec4 := (interior_positive 0 (by norm_num)).2.1
  rw [center_signal,center_signal,mul_left_inj' pos.ne']
  constructor
  · intro h
    nlinarith
  · rintro rfl
    rfl


abbrev Exterior := {r : ℝ // 1 / 2 ≤ r} → ℝ

def readings (ρ : Plane → ℝ) : Exterior := fun r => potential ρ r.val

/-- Even the entire exterior function cannot classify the central
budget for a cost above the original central signal. -/
theorem no_classifier {cost : ℝ} (high : center.deltaQ nullVec4 < cost) :
    ¬ ∃ predict : Exterior → Prop, ∀ a : ℝ, 1 ≤ a →
      (predict (readings (concentrated a)) ↔ cost ≤ signal (concentrated a)) := by
  rintro ⟨predict,correct⟩
  have pos : 0 < center.deltaQ nullVec4 := (interior_positive 0 (by norm_num)).2.1
  let a := Real.sqrt (cost / center.deltaQ nullVec4)
  have above := (one_lt_div pos).mpr high
  have ha : 1 ≤ a := by
    unfold a
    exact Real.one_le_sqrt.mpr above.le
  have eq : readings (concentrated a) = readings (concentrated 1) := by
    funext r
    exact (same_exterior ha r.val r.property).trans (same_exterior le_rfl r.val r.property).symm
  have enough : predict (readings (concentrated a)) := by
    apply (correct a ha).mpr
    rw [center_signal,show a ^ 2 = cost / center.deltaQ nullVec4 from
      Real.sq_sqrt (by linarith),div_mul_cancel₀ _ pos.ne']
  rw [eq] at enough
  have low := (correct 1 le_rfl).mp enough
  rw [center_signal,one_pow,one_mul] at low
  exact high.not_ge low

theorem classifier_iff (cost : ℝ) :
    (∃ predict : Exterior → Prop, ∀ a : ℝ, 1 ≤ a →
      (predict (readings (concentrated a)) ↔ cost ≤ signal (concentrated a))) ↔
    cost ≤ center.deltaQ nullVec4 := by
  constructor
  · intro h
    exact le_of_not_gt (fun high => no_classifier high h)
  · intro low
    refine ⟨fun _ => True,fun a ha => iff_of_true trivial ?_⟩
    rw [center_signal]
    have pos : 0 < center.deltaQ nullVec4 := (interior_positive 0 (by norm_num)).2.1
    exact low.trans (le_mul_of_one_le_left pos.le (by nlinarith))

theorem cutoff_not_identified :
    ¬ ∃ predict : Exterior → Prop, ∀ a : ℝ, 1 ≤ a →
      (predict (readings (concentrated a)) ↔
        price center * leastChannels 3 mK ≤ signal (concentrated a)) := by
  apply no_classifier
  apply lt_of_not_ge
  intro funded
  exact compact_obstruction 0 nullVec4 nullVec4_isNull
    (by norm_num [nullVec4,basisVec]) (leastRecorder 3 mK) ((fixed _).mpr funded)

#print axioms mass
#print axioms outside
#print axioms same_exterior
#print axioms center_signal
#print axioms nonnegative
#print axioms center_identifies
#print axioms no_classifier
#print axioms classifier_iff
#print axioms cutoff_not_identified

section LocalCharts
open Geometry

/-- Each plane point carries its own normal chart. The region uses
the original plane's difference operators. No transition maps between
the normal charts are assumed. -/
def amplitude (a : ℝ) (x : Plane) := concentrated a x / (2 * stressScale wEta)

def localFrames (a : ℝ) : Frames Plane 4 where
  metric x := curvedMetric (amplitude a x)
  origin _ := 0
  normal _ := curved_normal _

theorem local_trace (a : ℝ) (x : Plane) :
    minkowskiTrace ((localFrames a).R x) = 0 := curved_trace _

private theorem trace_divergence (a : ℝ) :
    SpineWitnessCurved.region.div (localFrames a).R = 0 := by
  change SpineWitnessCurved.region.extDeriv
    (fun x => minkowskiTrace ((localFrames a).R x) / 4) = 0
  simp only [local_trace,zero_div]
  exact map_zero _

private theorem local_ds (a : ℝ) (x : Plane) (b : Fin 4) :
    ev ((localFrames a).origin x) (D b (scalarCurvature ((localFrames a).metric x))) = 0 :=
  curved_dscalar (amplitude a x) b

private def assemble (F : Frames Plane 4)
    (hz : SpineWitnessCurved.region.div F.R = 0)
    (ht : ∀ x, minkowskiTrace (F.R x) = 0)
    (ds : ∀ x b, ev (F.origin x) (D b (scalarCurvature (F.metric x))) = 0) : Region Plane 4 where
  toFrames := F
  T x := stressScale wEta • F.R x
  div := SpineWitnessCurved.region.div
  extDeriv := SpineWitnessCurved.region.extDeriv
  div_in_frame x b := by
    rw [hz, contracted_bianchi_normal (F.normal x)]
    rw [ds,mul_zero]
    rfl
  dtrace_in_frame x b := by
    simp only [ht]
    rw [ds]
    exact sub_self (0 : ℝ)
  conserved := by
    change SpineWitnessCurved.region.div (stressScale wEta • F.R) = 0
    rw [map_smul,hz,smul_zero]
  div_scalar_metric := SpineWitnessCurved.region.div_scalar_metric
  connected_const := SpineWitnessCurved.region.connected_const

def localRegion (a : ℝ) := assemble (localFrames a) (trace_divergence a) (local_trace a) (local_ds a)

def localField (a : ℝ) : MeasurerField (localRegion a) where
  ℓ _ := 1
  ℓ_pos _ := one_pos
  c := 1
  c_pos := one_pos
  η := wEta
  η_pos := wEta_pos
  ħ := 1
  ħ_pos := one_pos
  pencil := 1
  pencil_pos := one_pos
  deltaQ x := (matterMeasurerField (amplitude a x) wEta wEta_pos).deltaQ true
  T_symm x := (matterMeasurerField (amplitude a x) wEta wEta_pos).T_symm true
  generators _ u hu := curvedGenerator _ u hu
  heat_flux _ _ _ := rfl

theorem local_balance (a : ℝ) (x : Plane) :
    registrationLedger ((localField a).measurer x)
      (Chain.horizonRegistrar (localField a).toPencils x) :=
  matter_ledgersBalance (amplitude a x) wEta wEta_pos true

theorem local_density (a : ℝ) (x : Plane) :
    (localRegion a).T x 0 0 = concentrated a x := by
  change (stressScale wEta • (mixedFrames (amplitude a x)).R true) 0 0 = _
  rw [mixedFrames_R_true]
  have hp : 0 < stressScale wEta := by unfold stressScale; have := wEta_pos; positivity
  simp [amplitude]
  field_simp

theorem local_mass {a : ℝ} (ha : 1 ≤ a) :
    (∫ x, (localRegion a).T x 0 0) = weak.sourceMass := by
  simp_rw [local_density]
  exact mass ha

theorem vacuum {a : ℝ} (ha : 1 ≤ a) (r : ℝ) (hr : 0 < r) :
    (localRegion a).R (ray r) = 0 ∧ (localRegion a).T (ray r) = 0 := by
  have hx : 1 ≤ 4 * (ray r 0 ^ 2 + ray r 1 ^ 2) := by
    change 1 ≤ 4 * (max r ((1+r)/2) ^ 2 + (0:ℝ) ^ 2)
    have h : 1 / 2 < max r ((1+r)/2) := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    nlinarith
  have zero : (localRegion a).R (ray r) = 0 := by
    change (mixedFrames (amplitude a (ray r))).R true = 0
    rw [mixedFrames_R_true,amplitude,outside ha _ hx]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  refine ⟨zero,?_⟩
  change stressScale wEta • (localRegion a).R (ray r) = 0
  rw [zero,smul_zero]

private def extendWeak {R : Region Plane 4} (F : MeasurerField R)
    (vac : ∀ r : ℝ, 0 < r → R.R (ray r) = 0 ∧ R.T (ray r) = 0)
    (hh : F.ħ = field.ħ) (he : F.η = field.η) : LedgerOrbit.WeakFieldLimit 3 R F where
  unitSphereArea := weak.unitSphereArea
  unitSphereArea_pos := weak.unitSphereArea_pos
  sourceMass := weak.sourceMass
  sourceMass_pos := weak.sourceMass_pos
  radialPoint := ray
  potential := weak.potential
  potential_differentiable := weak.potential_differentiable
  lambda_zero Λ h := by
    have e := congrFun (congrFun (h (ray 1)) 0) 0
    rw [(vac 1 one_pos).1,(vac 1 one_pos).2] at e
    simpa [minkowskiTrace,minkowskiMatrix] using e
  exterior_static_vacuum r hr i := by rw [(vac r hr).2]; rfl
  linearised_ricci00_eq_laplacian r hr := by
    have eq := weak.linearised_ricci00_eq_laplacian r hr
    have old : SpineWitnessCurved.region.R (weak.radialPoint r) = 0 := (ray_exterior r hr).1
    rw [old] at eq
    rw [(vac r hr).1]
    exact eq
  inner_gauss_flux := by rw [hh,he]; exact weak.inner_gauss_flux
  potential_tendsto_zero := weak.potential_tendsto_zero

def localWeak {a : ℝ} (ha : 1 ≤ a) :=
  extendWeak (localField a) (vacuum ha) rfl rfl

theorem local_signal (a : ℝ) :
    ((localField a).measurer 0).deltaQ nullVec4 = signal (concentrated a) := by
  change ((1:ℝ) / 1 * 1) * (nullVec4 ⬝ᵥ ((stressScale wEta •
    (mixedFrames (amplitude a 0)).R true) *ᵥ nullVec4)) = _
  rw [mixedFrames_R_true,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]
  have hp : 0 < stressScale wEta := by unfold stressScale; have := wEta_pos; positivity
  simp [signal,amplitude,nullVec4,basisVec,mulVec,dotProduct,Fin.sum_univ_succ]
  field_simp
  ring

theorem local_equation (a : ℝ) :
    ∃ Λ : ℝ, ∀ x : Plane,
      (localRegion a).R x -
        ((1 / 2 : ℝ) * minkowskiTrace ((localRegion a).R x)) • minkowskiMatrix 4 +
        Λ • minkowskiMatrix 4 = (8 * Real.pi * newtonG (localField a).ħ (localField a).η) •
          (localRegion a).T x :=
  (field_equation (localField a) (by decide : 3 ≤ 4)).mp
    ((field_registration (localField a) (by decide : 3 ≤ 4)).mpr (local_balance a))

theorem local_potential {a : ℝ} (ha : 1 ≤ a) :
    (fun r : {r : ℝ // 1 / 2 ≤ r} => (localWeak ha).potential r.val) =
      readings (concentrated a) := by
  funext r
  exact (same_exterior ha r.val r.property).symm

/-- At the same unit null direction and fixed apparatus, even the full
potential function cannot decide existence of a funded recorder. -/
theorem local_obstruction :
    ¬ ∃ predict : (ℝ → ℝ) → Prop, ∀ (a : ℝ) (ha : 1 ≤ a),
      predict (localWeak ha).potential ↔
        ∃ m, Nonempty (Interlock.DimFlowRecorder 3 mK m) ∧
          Fits ((localField a).measurer 0) nullVec4 m := by
  rintro ⟨predict,correct⟩
  apply cutoff_not_identified
  refine ⟨fun _ => predict weak.potential,fun a ha => ?_⟩
  have cost : price ((localField a).measurer 0) = price center := by
    rw [price,price,bath_kT,bath_kT,measurer_temperature,measurer_temperature]
    exact Eq.trans (b := (1:ℝ) * 1 / (2 * Real.pi * 1) * Real.log 2) rfl rfl
  have h := correct a ha
  rw [flow_fits,cost,local_signal] at h
  exact h

#print axioms local_trace
#print axioms localRegion
#print axioms local_balance
#print axioms local_density
#print axioms local_mass
#print axioms vacuum
#print axioms localWeak
#print axioms local_signal
#print axioms local_equation
#print axioms local_potential
#print axioms local_obstruction

namespace Single

private theorem embed_scale (a : ℝ) (x : Plane) : a • embed x = embed (a • x) := by
  ext i
  fin_cases i <;> simp [embed]

def family (a : ℝ) : Frames Plane 4 where
  metric _ := Dilation.metric a chartMetric
  origin := embed
  normal x := Dilation.normal a chartMetric (by
    rw [embed_scale]
    exact frames.normal (a • x))

theorem same_R (a : ℝ) (x : Plane) : (family a).R x = (localFrames a).R x := by
  have scaled : (family a).R x = a ^ 2 • frames.R (a • x) := by
    ext i j
    change ev (embed x) (ricci (Dilation.metric a chartMetric) i j) = _
    rw [Dilation.curvature,map_mul,map_pow,ev_C]
    change _ * ev (a • embed x) (ricci chartMetric i j) = _
    rw [embed_scale]
    rfl
  have base : frames.R (a • x) = (mixedFrames
      (SpineWitnessCurved.scale * disk (a • x))).R true :=
    (chart_ricci _).trans (mixedFrames_R_true _).symm
  have hp : 0 < stressScale wEta := by unfold stressScale; have := wEta_pos; positivity
  have amp : amplitude a x = a ^ 2 * (SpineWitnessCurved.scale * disk (a • x)) := by
    change a ^ 2 * (stressScale wEta • frames.R (a • x)) 0 0 / _ = _
    rw [base,mixedFrames_R_true]
    simp
    field_simp
  rw [scaled,base,mixedFrames_R_true]
  change _ = (mixedFrames (amplitude a x)).R true
  rw [mixedFrames_R_true,amp]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

private theorem base_ds (x : Plane) (b : Fin 4) :
    ev (embed x) (D b (scalarCurvature chartMetric)) = 0 := by
  have tr (y : Plane) : minkowskiTrace (SpineWitnessCurved.region.R y) = 0 := by
    have eq : SpineWitnessCurved.region.R y =
        (mixedFrames (SpineWitnessCurved.scale * disk y)).R true :=
      (chart_ricci y).trans (mixedFrames_R_true _).symm
    rw [eq,mixedFrames_trace]
  have h := SpineWitnessCurved.region.dtrace_in_frame x b
  simp only [tr] at h
  exact h.symm.trans (sub_self (0:ℝ))

theorem ds (a : ℝ) (x : Plane) (b : Fin 4) :
    ev (embed x) (D b (scalarCurvature (Dilation.metric a chartMetric))) = 0 := by
  rw [Dilation.scalar,map_mul]
  change _ * ev (a • embed x) (D b (scalarCurvature chartMetric)) = 0
  rw [embed_scale,base_ds,mul_zero]

def chart (a : ℝ) : Region Plane 4 :=
  assemble (family a) (by rw [show (family a).R = (localFrames a).R from funext (same_R a)]
                          exact trace_divergence a)
    (fun x => by rw [same_R]; exact local_trace a x) (ds a)

theorem same_T (a : ℝ) (x : Plane) : (chart a).T x = (localRegion a).T x :=
  congrArg (fun M => stressScale wEta • M) (same_R a x)

def measurements (a : ℝ) : MeasurerField (chart a) where
  ℓ _ := 1
  ℓ_pos _ := one_pos
  c := 1
  c_pos := one_pos
  η := wEta
  η_pos := wEta_pos
  ħ := 1
  ħ_pos := one_pos
  pencil := 1
  pencil_pos := one_pos
  deltaQ := (localField a).deltaQ
  T_symm x := by rw [same_T]; exact (localField a).T_symm x
  generators x u hu := Dilation.generator a chartMetric (p := embed x) (by
    rw [embed_scale]
    exact field.generators (a • x) u hu)
  heat_flux x u hu := by rw [same_T]; exact (localField a).heat_flux x u hu

theorem ledger (a : ℝ) (x : Plane) : LedgerBalances ((measurements a).measurer x) := by
  intro k hk
  rw [((measurements a).measurer x).heat_flux k hk,
    ((measurements a).measurer x).raychaudhuri_area k hk,measurer_temperature]
  change ((1 : ℝ) / 1 * 1) * (k ⬝ᵥ ((stressScale wEta • (family a).R x) *ᵥ k)) =
    (1 : ℝ) * 1 / (2 * Real.pi * 1) * wEta * (1 * (k ⬝ᵥ ((family a).R x *ᵥ k)))
  rw [Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]
  unfold stressScale
  ring

def exterior {a : ℝ} (ha : 1 ≤ a) :=
  extendWeak (measurements a) (fun r hr => by
    have eq : (chart a).R (ray r) = (localRegion a).R (ray r) := same_R a _
    rw [eq,same_T]
    exact vacuum ha r hr) rfl rfl

theorem integrated {a : ℝ} (ha : 1 ≤ a) :
    (∫ x, (chart a).T x 0 0) = (exterior ha).sourceMass := by
  simp_rw [same_T]
  exact local_mass ha

def ambient (a : ℝ) : Tensor 4 :=
  (C (stressScale wEta) : Scalar 4) • einsteinTensor (Dilation.metric a chartMetric)

theorem restriction (a : ℝ) (x : Plane) :
    atPoint (embed x) (ambient a) = (chart a).T x := by
  have n : NormalAt (Dilation.metric a chartMetric) (embed x) := (family a).normal x
  have eq : atPoint (embed x) (einsteinTensor (Dilation.metric a chartMetric)) =
      (family a).R x := by
    rw [einsteinTensor_atPoint_eq n]
    change (family a).R x - ((1 / 2 : ℝ) * minkowskiTrace ((family a).R x)) • _ = _
    rw [same_R,local_trace,mul_zero,zero_smul,sub_zero]
  change _ = stressScale wEta • (family a).R x
  rw [← eq]
  ext i j
  simp only [ambient,atPoint,Matrix.smul_apply,smul_eq_mul,map_mul,ev_C]

theorem conserved (a : ℝ) (b : Fin 4) :
    divTensor (Dilation.metric a chartMetric) (ambient a) b = 0 := by
  have linear (m : Geometry.Metric 4) (A : Tensor 4) (c : ℝ) :
      divTensor m ((C c : Scalar 4) • A) b = C c * divTensor m A b := by
    unfold divTensor
    simp only [Matrix.smul_apply,smul_eq_mul,D_mul,D_const,zero_mul,zero_add,
      Finset.mul_sum,mul_sub,mul_add]
    simp only [mul_left_comm,mul_comm]
  rw [ambient,linear,einstein_divergence_zero_chart,mul_zero]

theorem equation (a : ℝ) :
    ∃ Λ : ℝ, ∀ x : Plane,
      (chart a).R x -
        ((1 / 2 : ℝ) * minkowskiTrace ((chart a).R x)) • minkowskiMatrix 4 +
        Λ • minkowskiMatrix 4 = (8 * Real.pi * newtonG (measurements a).ħ (measurements a).η) •
          (chart a).T x :=
  (field_equation (measurements a) (by decide : 3 ≤ 4)).mp
    (fun x => (finite_balance _ _).mp (ledger a x))

/-- The same decision obstruction holds with one smooth metric for all
points of each model. The exterior potential and apparatus stay fixed. -/
theorem obstruction :
    ¬ ∃ predict : (ℝ → ℝ) → Prop, ∀ (a : ℝ) (ha : 1 ≤ a),
      predict (exterior ha).potential ↔
        ∃ m, Nonempty (Interlock.DimFlowRecorder 3 mK m) ∧
          Fits ((measurements a).measurer 0) nullVec4 m := by
  rintro ⟨predict,correct⟩
  apply cutoff_not_identified
  refine ⟨fun _ => predict weak.potential,fun a ha => ?_⟩
  have cost : price ((measurements a).measurer 0) = price center := by
    rw [price,price,bath_kT,bath_kT,measurer_temperature,measurer_temperature]
    exact Eq.trans (b := (1:ℝ) * 1 / (2 * Real.pi * 1) * Real.log 2) rfl rfl
  have heat : ((measurements a).measurer 0).deltaQ nullVec4 = signal (concentrated a) :=
    local_signal a
  have h := correct a ha
  rw [flow_fits,cost,heat] at h
  exact h

#print axioms family
#print axioms same_R
#print axioms ds
#print axioms chart
#print axioms same_T
#print axioms measurements
#print axioms ledger
#print axioms exterior
#print axioms integrated
#print axioms restriction
#print axioms conserved
#print axioms equation
#print axioms obstruction

section ExteriorData

open Filter
open scoped Topology ContDiff

abbrev Outside := {p : Vec 4 // 1 < 4 * ev p radiusSq}

def partials : List (Fin 4) → Scalar 4 → Scalar 4
  | [], f => f
  | i :: rest, f => D i (partials rest f)

theorem exterior_metric {a : ℝ} (ha : 1 ≤ a) (p : Vec 4) (hp : 1 ≤ 4 * ev p radiusSq)
    (i j : Fin 4) :
    ev p ((Dilation.metric a chartMetric).g i j) = minkowskiMatrix 4 i j := by
  have sq : ev (a • p) radiusSq = a ^ 2 * ev p radiusSq := by
    simp [radiusSq,ev_coordS]
    ring
  have out : 1 ≤ 4 * ev (a • p) radiusSq := by
    rw [sq]
    nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ a ^ 2 by nlinarith)
      (show 0 ≤ ev p radiusSq by linarith)]
  change ev (a • p) (expS SpineWitnessCurved.exponent * C (minkowskiMatrix 4 i j)) = _
  rw [map_mul,exterior_factor _ out,ev_C,one_mul]

/-- Every finite sequence of coordinate derivatives is available at every
point strictly outside the original source ball. -/
def jets (a : ℝ) (p : Outside) (l : List (Fin 4)) (i j : Fin 4) :=
  ev p.val (partials l ((Dilation.metric a chartMetric).g i j))

theorem same_jets {a : ℝ} (ha : 1 ≤ a) : jets a = jets 1 := by
  funext p l i j
  induction l generalizing p with
  | nil =>
    exact (exterior_metric ha p.val p.property.le i j).trans
      (exterior_metric le_rfl p.val p.property.le i j).symm
  | cons k l ih =>
    have hc : Continuous (fun q => 4 * ev q radiusSq) :=
      continuous_const.mul (show ContDiff ℝ ∞ radiusSq.val from radiusSq.property).continuous
    have eq : (partials l ((Dilation.metric a chartMetric).g i j)).val =ᶠ[𝓝 p.val]
        (partials l ((Dilation.metric 1 chartMetric).g i j)).val := by
      filter_upwards [hc.continuousAt.eventually (lt_mem_nhds p.property)] with q hq
      exact ih ⟨q,hq⟩
    exact congrArg (fun L : Vec 4 →L[ℝ] ℝ => L (Pi.single k 1)) eq.fderiv_eq

def planeData (a : ℝ) (x : Plane) (i j : Fin 4) :=
  (ev (embed x) ((Dilation.metric a chartMetric).g i j),
    fun k => ev (embed x) (D k ((Dilation.metric a chartMetric).g i j)))

theorem same_plane (a : ℝ) : planeData a = planeData 1 := by
  funext x i j
  have n (b : ℝ) : NormalAt (Dilation.metric b chartMetric) (embed x) := (family b).normal x
  exact Prod.ext (((n a).metric_at i j).trans ((n 1).metric_at i j).symm)
    (funext fun k => ((n a).dg_zero k i j).trans ((n 1).dg_zero k i j).symm)

abbrev ExteriorJets := Outside → List (Fin 4) → Fin 4 → Fin 4 → ℝ
abbrev PlaneData := Plane → Fin 4 → Fin 4 → ℝ × (Fin 4 → ℝ)

def funded (a : ℝ) :=
  ∃ m, Nonempty (Interlock.DimFlowRecorder 3 mK m) ∧ Fits ((measurements a).measurer 0) nullVec4 m

/-- Even the joint data cannot classify the central budget. -/
theorem joint_obstruction :
    ¬ ∃ predict : (ℝ → ℝ) → ExteriorJets → PlaneData → Prop, ∀ (a : ℝ) (ha : 1 ≤ a),
      predict (exterior ha).potential (jets a) (planeData a) ↔ funded a := by
  rintro ⟨predict,h⟩
  apply obstruction
  refine ⟨fun V => predict V (jets 1) (planeData 1),fun a ha => ?_⟩
  have eq := h a ha
  rw [same_jets ha,same_plane a] at eq
  exact eq

/-- The time-time Ricci component at the common origin. -/
def centralRicci (a : ℝ) := ev (embed 0) (ricci (Dilation.metric a chartMetric) 0 0)

theorem ricci_signal (a : ℝ) :
    2 * stressScale wEta * centralRicci a = signal (concentrated a) := by
  have h : stressScale wEta * centralRicci a = concentrated a 0 :=
    (congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 0 0) (same_T a 0)).trans
      (local_density a 0)
  rw [mul_assoc,h]
  rfl

theorem ricci_identifies {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    centralRicci a = centralRicci b ↔ a = b := by
  refine ⟨fun eq => (center_identifies ha hb).mp ?_,fun eq => congrArg centralRicci eq⟩
  rw [← ricci_signal,← ricci_signal,eq]

theorem ricci_decision (a : ℝ) :
    funded a ↔ price center * leastChannels 3 mK ≤ 2 * stressScale wEta * centralRicci a := by
  have cost : price ((measurements a).measurer 0) = price center := by
    rw [price,price,bath_kT,bath_kT,measurer_temperature,measurer_temperature]
    exact Eq.trans (b := (1:ℝ) * 1 / (2 * Real.pi * 1) * Real.log 2) rfl rfl
  have heat : ((measurements a).measurer 0).deltaQ nullVec4 = signal (concentrated a) :=
    local_signal a
  rw [funded,flow_fits,cost,heat,ricci_signal]

#print axioms exterior_metric
#print axioms same_jets
#print axioms same_plane
#print axioms joint_obstruction
#print axioms ricci_signal
#print axioms ricci_identifies
#print axioms ricci_decision

section Invariants
open scoped Matrix

abbrev Mat := Matrix (Fin 4) (Fin 4) ℝ

/-- Raise one index after changing basis. G is the inverse metric,
R the covariant Ricci tensor and U carries new coordinates to old. -/
def raised (G R : Mat) (U : Matˣ) : Mat :=
  ((↑U⁻¹ : Mat) * G * (↑U⁻¹ : Mat)ᵀ) * ((↑U : Mat)ᵀ * R * (↑U : Mat))

theorem raised_conj (G R : Mat) (U : Matˣ) :
    raised G R U = (↑U⁻¹ : Mat) * (G * R) * (↑U : Mat) := by
  have inv : (↑U⁻¹ : Mat)ᵀ * (↑U : Mat)ᵀ = 1 := by
    rw [← transpose_mul,Units.mul_inv,transpose_one]
  unfold raised
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ (↑U⁻¹ : Mat)ᵀ,inv,Matrix.mul_one]

theorem square_trace (G R : Mat) (U : Matˣ) :
    Matrix.trace (raised G R U ^ 2) = Matrix.trace ((G * R) ^ 2) := by
  rw [raised_conj,sq,sq,← Matrix.trace_units_conj' U ((G * R) * (G * R))]
  congr 1
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ (↑U : Mat) (↑U⁻¹ : Mat),Units.mul_inv,Matrix.mul_one]

def curvatureData (a : ℝ) (x : Plane) (U : Matˣ) :=
  raised (atPoint (embed x) (Dilation.metric a chartMetric).inv) ((family a).R x) U

theorem inverse_at (a : ℝ) (x : Plane) :
    atPoint (embed x) (Dilation.metric a chartMetric).inv = minkowskiMatrix 4 := by
  have n : NormalAt (Dilation.metric a chartMetric) (embed x) := (family a).normal x
  ext i j
  rw [atPoint,n.inverse_at]
  by_cases h : i = j <;> simp [h,Ne.symm,minkowskiMatrix,sign]

theorem contractions (a : ℝ) (x : Plane) (U : Matˣ) :
    Matrix.trace (curvatureData a x U) = 0 ∧
    Matrix.trace (curvatureData a x U ^ 2) = 2 * (2 * amplitude a x) ^ 2 := by
  have shape : (family a).R x = Matrix.diagonal
      ![2 * amplitude a x,2 * amplitude a x,0,0] :=
    (same_R a x).trans (mixedFrames_R_true _)
  unfold curvatureData
  rw [inverse_at,shape,square_trace,raised_conj,Matrix.trace_units_conj']
  generalize amplitude a x = c
  simp [sq,minkowskiMatrix,Matrix.trace,Fin.sum_univ_four]
  ring

def ricciSquare (a : ℝ) (x : Plane) (U : Matˣ) :=
  Matrix.trace (curvatureData a x U ^ 2)

/-- The positive density fixes the square-root branch in this family. -/
theorem density_from_square (a : ℝ) (x : Plane) (U : Matˣ) :
    stressScale wEta * Real.sqrt (ricciSquare a x U / 2) = concentrated a x := by
  have hp : 0 < stressScale wEta := by unfold stressScale; have := wEta_pos; positivity
  have nn : 0 ≤ amplitude a x :=
    div_nonneg (nonnegative a x) (by positivity)
  rw [ricciSquare,(contractions a x U).2,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
    Real.sqrt_sq (by positivity),amplitude]
  field_simp

theorem square_identifies {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (U V : Matˣ) :
    ricciSquare a 0 U = ricciSquare b 0 V ↔ a = b := by
  constructor
  · intro eq
    apply (center_identifies ha hb).mp
    unfold signal
    rw [← density_from_square a 0 U,← density_from_square b 0 V,eq]
  · rintro rfl
    exact (contractions a 0 U).2.trans (contractions a 0 V).2.symm

/-- The basis used for the curvature reading is arbitrary. The target
recorder and its physical null generator are still fixed. -/
theorem square_decision (a : ℝ) (U : Matˣ) :
    funded a ↔ price center * leastChannels 3 mK ≤
      2 * (stressScale wEta * Real.sqrt (ricciSquare a 0 U / 2)) := by
  rw [ricci_decision,ricci_signal,density_from_square]
  rfl

theorem scalar_obstruction :
    ¬ ∃ predict : (ℝ → ℝ) → ExteriorJets → PlaneData → (Plane → ℝ) → Prop,
      ∀ (a : ℝ) (ha : 1 ≤ a) (U : Plane → Matˣ),
      predict (exterior ha).potential (jets a) (planeData a)
        (fun x => Matrix.trace (curvatureData a x (U x))) ↔ funded a := by
  rintro ⟨predict,h⟩
  apply joint_obstruction
  refine ⟨fun V j p => predict V j p (fun _ => 0),fun a ha => ?_⟩
  have eq := h a ha (fun _ => 1)
  rw [show (fun x => Matrix.trace (curvatureData a x 1)) = (fun _ => 0) from
    funext fun x => (contractions a x 1).1] at eq
  exact eq

#print axioms raised_conj
#print axioms square_trace
#print axioms inverse_at
#print axioms contractions
#print axioms density_from_square
#print axioms square_identifies
#print axioms square_decision
#print axioms scalar_obstruction

end Invariants

end ExteriorData

end Single

end LocalCharts

end Density

theorem normalized_obstruction (x : Geometry.Vec 2) (v : Fin 4 → ℝ) (hv : IsNull v)
    (time : |v 0| ≤ 1) : ¬ Fits (field.measurer x) v mM :=
  compact_obstruction x v hv time (flowRecorder mK)

/-- Conditional on additive pooling of the individual fluxes. The
directions and locations may vary. No pooling mechanism is assumed
by the single-generator spine. -/
theorem pooling_floor {count pulses : ℕ} (R : Interlock.DimFlowRecorder 3 mK count)
    (x : Fin pulses → Geometry.Vec 2) (v : Fin pulses → Fin 4 → ℝ)
    (hv : ∀ i, IsNull (v i)) (time : ∀ i, |v i 0| ≤ 1)
    (budget : price center * count ≤ ∑ i, field.deltaQ (x i) (v i)) :
    62 ≤ pulses := by
  have cap : (∑ i, field.deltaQ (x i) (v i)) ≤ (pulses : ℝ) * 16 := by
    simpa using Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => normalized_bound (x i) (v i) (hv i) (time i))
  have floor : (8976 : ℝ) ≤ count := by exact_mod_cast recorder_floor R
  have cost := mul_le_mul_of_nonneg_left floor (price_pos center).le
  have rate : 11 / 100 < price center := price_bound 0
  by_contra! h
  have hi : (pulses : ℝ) ≤ 61 := by exact_mod_cast (show pulses ≤ 61 by omega)
  linarith

#print axioms cutoff_exact
#print axioms recorder_floor
#print axioms price_bound
#print axioms compact_obstruction
#print axioms pooling_floor

theorem disk_upper : SpineWitnessCurved.total ≤ 1 := by
  let a : Geometry.Vec 2 := fun _ => -1/2
  let b : Geometry.Vec 2 := fun _ => 1/2
  have hab : a ≤ b := by intro i; norm_num [a,b]
  have hi := disk_integrable
  have supp : Function.support disk ⊆ Set.Icc a b := by
    intro x hx
    have lt : 4 * (x 0 ^ 2 + x 1 ^ 2) < 1 := by
      by_contra! h
      exact hx (Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h))
    constructor <;> intro i <;> fin_cases i <;> norm_num [a,b] <;>
      nlinarith [sq_nonneg (x 0),sq_nonneg (x 1)]
  unfold SpineWitnessCurved.total
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc a b)
    (fun x hx => not_not.mp fun ne => hx (supp ne))]
  calc
    _ ≤ ∫ _ : Geometry.Vec 2 in Set.Icc a b, (1 : ℝ) :=
      setIntegral_mono_on hi.integrableOn (integrableOn_const measure_Icc_lt_top.ne)
        measurableSet_Icc (fun _ _ => Real.smoothTransition.le_one _)
    _ = 1 := by
      rw [setIntegral_const, Measure.real, Real.volume_Icc_pi_toReal hab]
      norm_num [a,b,Fin.prod_univ_succ]

theorem peak : center.deltaQ nullVec4 = 2 / SpineWitnessCurved.total := by
  change field.deltaQ 0 nullVec4 = _
  rw [directional]
  norm_num [disk,nullVec4,basisVec]

def slots := ⌊center.deltaQ nullVec4 / price center⌋₊

theorem slots_lower : 18 ≤ slots := by
  apply Nat.le_floor
  rw [le_div_iff₀ (price_pos center),peak]
  have low : 2 ≤ 2 / SpineWitnessCurved.total := by
    rw [le_div_iff₀ (by linarith [disk_lower] : 0 < SpineWitnessCurved.total)]
    linarith [disk_upper]
  refine le_trans ?_ low
  rw [price,bath_kT,measurer_temperature]
  change (18:ℕ) * (1 * 1 / (2 * Real.pi * 1) * Real.log 2) ≤ (2:ℝ)
  field_simp
  norm_num
  linarith [Real.pi_gt_d2,Real.log_two_lt_d9]

theorem batch_fits (n : ℕ) :
    (cycleRun center.bath n).totalHeat ≤ center.deltaQ nullVec4 ↔ n ≤ slots := by
  have pos : 0 < center.deltaQ nullVec4 := (interior_positive 0 (by norm_num)).2.1
  rw [cycle_price center,slots,Nat.le_floor_iff (div_pos pos (price_pos center)).le,
      le_div_iff₀ (price_pos center),mul_comm]

/-- Repeated central readings at fixed normalization, with a fresh
budget each time. Idle pulses are allowed. Unused heat does not carry. -/
def Schedule (count pulses : ℕ) : Prop :=
  ∃ batches : List ℕ, batches.length = pulses ∧ batches.sum = count ∧
    ∀ n ∈ batches, (cycleRun center.bath n).totalHeat ≤ center.deltaQ nullVec4

theorem schedule_iff (count pulses : ℕ) : Schedule count pulses ↔ count ≤ pulses * slots := by
  simp only [Schedule,batch_fits]
  constructor
  · rintro ⟨l,rfl,rfl,h⟩
    induction l with
    | nil => simp
    | cons a l ih =>
      have le := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
      have ha := h a (by simp)
      rw [List.sum_cons,List.length_cons,Nat.succ_mul]
      omega
  · induction pulses generalizing count with
    | zero =>
      intro h
      rw [Nat.zero_mul] at h
      exact ⟨[],rfl,(Nat.eq_zero_of_le_zero h).symm,by simp⟩
    | succ p ih =>
      rw [Nat.succ_mul]
      intro h
      obtain ⟨l,len,sum,ok⟩ := ih (count - slots) (by omega)
      refine ⟨min count slots :: l, by simp [len], ?_, ?_⟩
      · rw [List.sum_cons,sum]
        omega
      · intro n hn
        rcases List.mem_cons.mp hn with rfl | hl
        · exact min_le_right _ _
        · exact ok n hl

theorem batch_trace (l : List ℕ) :
    l.flatMap (fun n => (cycleRun center.bath n).ops) = (cycleRun center.bath l.sum).ops ∧
    (l.map (fun n => (cycleRun center.bath n).totalHeat)).sum =
      (cycleRun center.bath l.sum).totalHeat ∧
    (l.map (fun n => (cycleRun center.bath n).erasedBits)).sum =
      (cycleRun center.bath l.sum).erasedBits := by
  have append (a b : ℕ) : SteadyRegistrar.cycle () a ++ SteadyRegistrar.cycle () b =
      SteadyRegistrar.cycle () (a + b) := by
    induction a with
    | zero => simp [SteadyRegistrar.cycle]
    | succ a ih => simp [Nat.succ_add,SteadyRegistrar.cycle,ih]
  induction l with
  | nil => exact ⟨rfl, by simp [cycle_price center], by simp [cycleRun_erasedBits]⟩
  | cons n l ih =>
    simp only [List.flatMap_cons,List.map_cons,List.sum_cons,ih.1,ih.2.1,ih.2.2]
    exact ⟨append n l.sum,by simp [cycle_price center,mul_add],by simp [cycleRun_erasedBits]⟩

theorem original_schedule : Schedule mM 333334 := by
  apply (schedule_iff _ _).mpr
  unfold mM
  rw [cutoff_exact]
  exact le_trans (by decide : 6 * (3 * 33 + 1) ^ 3 ≤ 333334 * 18)
    (Nat.mul_le_mul_left _ slots_lower)

theorem minimum_pulses {count pulses : ℕ} (R : Interlock.DimFlowRecorder 3 mK count)
    (h : Schedule count pulses) : 62 ≤ pulses := by
  have cap := normalized_capacity 0 nullVec4 nullVec4_isNull
    (by norm_num [nullVec4,basisVec])
    ((fixed center).mpr (by
      rw [← cycle_price center]
      exact (batch_fits slots).mpr le_rfl))
  have floor := recorder_floor R
  have le := ((schedule_iff _ _).mp h).trans (Nat.mul_le_mul_left pulses cap.le)
  omega

#print axioms disk_upper
#print axioms peak
#print axioms slots_lower
#print axioms batch_fits
#print axioms schedule_iff
#print axioms batch_trace
#print axioms original_schedule
#print axioms minimum_pulses

section Train
open Scattering Complex

/-- Each port exchanges the next boundary sample with its own internal loop. -/
def relay (i : Fin 2) : (Option (Fin 2) → ℂ) ≃ₗ[ℂ] (Option (Fin 2) → ℂ) :=
  let e := Equiv.swap none (some i)
  { toFun := fun f j => f (e j)
    invFun := fun f j => f (e j)
    left_inv := fun f => by ext j; simp [e]
    right_inv := fun f => by ext j; simp [e]
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

theorem relay_energy (i : Fin 2) (f : Option (Fin 2) → ℂ) :
    ∑ j, normSq (relay i f j) = ∑ j, normSq (f j) :=
  Equiv.sum_comp (Equiv.swap none (some i)) (fun j => normSq (f j))

def sample (p n : ℕ) : ℂ :=
  if n < p then (Real.sqrt (SpineWitnessCurved.total⁻¹) : ℂ) else 0

def train (p : ℕ) : Network (Fin 2) ℂ :=
  (fun i j => if i = j then sample p 0 else 0,
    fun t _ => if 0 ≤ t then sample p (t.toNat + 1) else 0)

def axes (i : Fin 2) : Fin 4 → ℝ := basisVec i.castSucc.castSucc

theorem loop_sample (p n : ℕ) (i : Fin 2) :
    (netRun (scatteringMap relay) (train p) n).1 i i = sample p n := by
  cases n with
  | zero => simp [netRun,train]
  | succ n =>
    have step : (netRun (scatteringMap relay) (train p) (n+1)).1 i i =
        relay i (ports (netRun (scatteringMap relay) (train p) n) i) (some i) := by
      unfold netRun
      rw [Function.iterate_succ_apply']
      rfl
    rw [step]
    simp [relay,ports,fresh_input _ _ n 0 le_rfl,train]

theorem train_emitted (p n : ℕ) (i : Fin 2) :
    emitted (scatteringMap relay) normSq (train p) n i =
      (min n p : ℕ) * SpineWitnessCurved.total⁻¹ := by
  induction n with
  | zero => simp [emitted]
  | succ n ih =>
    rw [Scattering.emitted_succ,ih]
    have eq : scatteringMap relay i (ports (netRun (scatteringMap relay) (train p) n) i) none =
        sample p n := by
      simp [scatteringMap,relay,ports,loop_sample]
    rw [eq]
    by_cases h : n < p
    · have hp : 0 < SpineWitnessCurved.total := by linarith [disk_lower]
      rw [min_eq_left h.le,min_eq_left h]
      simp [sample,h,normSq_ofReal,← sq,Real.sq_sqrt hp.le,add_mul]
    · rw [min_eq_right (by omega : p ≤ n),min_eq_right (by omega : p ≤ n+1)]
      simp [sample,h]

theorem train_reading (p n : ℕ) (k : Fin 4 → ℝ) :
    waveReading relay (train p) n axes k = (min n p : ℕ) * center.deltaQ k := by
  change _ = _ * field.deltaQ 0 k
  rw [wave_reading_eq,directional]
  simp [train_emitted,Fin.sum_univ_succ,axes,basisVec,disk,dotProduct]
  ring

#print axioms relay_energy
#print axioms train_emitted
#print axioms train_reading
/-- The immediate loop and the pending input stream are both read
from the current state. Negative indices already hold past outputs. -/
def queued (z : Network (Fin 2) ℂ) (i : Fin 2) : ℕ → ℂ
  | 0 => z.1 i i
  | r+1 => z.2 r i

theorem queue_eq (p n : ℕ) (i : Fin 2) (r : ℕ) :
    queued (netRun (scatteringMap relay) (train p) n) i r = sample p (n+r) := by
  cases r with
  | zero => exact loop_sample p n i
  | succ r =>
    rw [queued,fresh_input _ _ n r (by omega)]
    rw [show (r : ℤ) + n = ((n + r : ℕ) : ℤ) by omega]
    simp only [train,Int.natCast_nonneg,↓reduceIte,Int.toNat_natCast,add_assoc]

theorem train_budget (p n : ℕ) :
    let z := netRun (scatteringMap relay) (train p) n
    (∀ i r, p - n ≤ r → queued z i r = 0) ∧
    released relay (train p) n +
      (∑ i, ∑ r ∈ Finset.range (p-n), normSq (queued z i r)) =
      p * center.deltaQ nullVec4 := by
  intro z
  constructor
  · intro i r hr
    rw [show queued z i r = _ from queue_eq p n i r]
    simp [sample,show ¬ n + r < p by omega]
  have cost (i : Fin 2) :
      ∑ r ∈ Finset.range (p-n), normSq (queued z i r) =
        ((p-n : ℕ) : ℝ) * SpineWitnessCurved.total⁻¹ := by
    have hp : 0 < SpineWitnessCurved.total := by linarith [disk_lower]
    refine (Finset.sum_congr rfl (g := fun _ => SpineWitnessCurved.total⁻¹) ?_).trans (by simp)
    intro r hr
    rw [Finset.mem_range] at hr
    simp [z,queue_eq,sample,show n + r < p by omega,normSq_ofReal,← sq,Real.sq_sqrt hp.le]
  have count : ((min n p : ℕ) : ℝ) + ((p-n : ℕ) : ℝ) = p := by
    exact_mod_cast (show min n p + (p-n) = p by omega)
  simp only [released,train_emitted,cost,Fin.sum_univ_two,peak]
  linear_combination 2 * SpineWitnessCurved.total⁻¹ * count

theorem train_schedule {count pulses : ℕ} (h : Schedule count pulses) :
    ∃ batches : List ℕ, batches.length = pulses ∧ batches.sum = count ∧
      ∀ i : Fin batches.length,
        (cycleRun center.bath batches[i]).totalHeat ≤
          waveReading relay (train pulses) (i.val+1) axes nullVec4 -
          waveReading relay (train pulses) i.val axes nullVec4 := by
  obtain ⟨l,len,sum,ok⟩ := h
  refine ⟨l,len,sum,?_⟩
  intro i
  have lt : i.val < pulses := len ▸ i.isLt
  rw [train_reading,train_reading,min_eq_left lt,min_eq_left lt.le,Nat.cast_succ]
  convert ok l[i] (List.getElem_mem i.isLt) using 1
  ring

#print axioms queue_eq
#print axioms train_budget
#print axioms train_schedule

/-- A real orthogonal reflection on two complex ports. -/
def reflectPorts (a b : ℝ) (z : ℂ × ℂ) : ℂ × ℂ :=
  (a * z.1 + b * z.2, b * z.1 - a * z.2)

theorem reflect_twice {a b : ℝ} (unit : a^2 + b^2 = 1) :
    Function.Involutive (reflectPorts a b) := by
  have eq : (a : ℂ)^2 + (b : ℂ)^2 = 1 := by exact_mod_cast unit
  intro z
  apply Prod.ext <;> simp only [reflectPorts]
  · linear_combination z.1 * eq
  · linear_combination z.2 * eq

theorem reflect_power {a b : ℝ} (unit : a^2 + b^2 = 1) (z : ℂ × ℂ) :
    normSq (reflectPorts a b z).1 + normSq (reflectPorts a b z).2 =
    normSq z.1 + normSq z.2 := by
  simp [reflectPorts,normSq_apply]
  linear_combination (z.1.re^2 + z.1.im^2 + z.2.re^2 + z.2.im^2) * unit

def portion (m : ℕ) := (cycleRun center.bath m).totalHeat / center.deltaQ nullVec4

theorem portion_bounds {m : ℕ} (ok : (cycleRun center.bath m).totalHeat ≤ center.deltaQ nullVec4) :
    0 ≤ portion m ∧ portion m ≤ 1 := by
  have pos : 0 < center.deltaQ nullVec4 := (interior_positive 0 (by norm_num)).2.1
  refine ⟨div_nonneg ?_ pos.le,(div_le_one pos).mpr ok⟩
  rw [cycle_price center]
  exact mul_nonneg (price_pos _).le (Nat.cast_nonneg _)

def splitBatch (m : ℕ) := reflectPorts (Real.sqrt (portion m)) (Real.sqrt (1 - portion m))

theorem split_unit {m : ℕ} (ok : (cycleRun center.bath m).totalHeat ≤ center.deltaQ nullVec4) :
    Real.sqrt (portion m) ^ 2 + Real.sqrt (1 - portion m) ^ 2 = 1 := by
  obtain ⟨lo,hi⟩ := portion_bounds ok
  rw [Real.sq_sqrt lo,Real.sq_sqrt (sub_nonneg.mpr hi)]
  ring

abbrev Control := {m : ℕ // (cycleRun center.bath m).totalHeat ≤ center.deltaQ nullVec4}
abbrev Ports := Fin 2 → ℂ × ℂ

/-- Keep the control and both outputs. A second pass recovers the inputs. -/
def receiver : Equiv.Perm (Control × Ports) :=
  let step := fun z : Control × Ports => (z.1,fun i => splitBatch z.1.val (z.2 i))
  have inv : Function.Involutive step := by
    intro z
    refine Prod.ext rfl ?_
    funext i
    exact reflect_twice (split_unit z.1.property) (z.2 i)
  ⟨step,step,inv,inv⟩

def pickup (z : Fin 2 → ℂ) (k : Fin 4 → ℝ) :=
  ∑ i, normSq (z i) * (axes i ⬝ᵥ k)^2

theorem receiver_balance (c : Control) (z : Ports) (k : Fin 4 → ℝ) :
    let out := (receiver (c,z)).2
    pickup (fun i => (out i).1) k + pickup (fun i => (out i).2) k =
      pickup (fun i => (z i).1) k + pickup (fun i => (z i).2) k := by
  intro out
  rw [pickup,pickup,pickup,pickup,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← add_mul,← add_mul]
  exact congrArg (· * (axes i ⬝ᵥ k)^2) (reflect_power (split_unit c.property) (z i))

def tap (p n : ℕ) : Ports :=
  fun i => ((netRun (scatteringMap relay) (train p) (n+1)).2 (-1) i,0)

theorem tap_reading {p n : ℕ} (lt : n < p) (k : Fin 4 → ℝ) :
    pickup (fun i => (tap p n i).1) k = center.deltaQ k := by
  have eq (i : Fin 2) : (tap p n i).1 = sample p n := by
    unfold tap
    rw [Scattering.next_stream]
    simp [scatteringMap,relay,ports,loop_sample]
  have hp : 0 < SpineWitnessCurved.total := by linarith [disk_lower]
  change _ = field.deltaQ 0 k
  rw [directional]
  simp [pickup,eq,sample,lt,normSq_ofReal,← sq,Real.sq_sqrt hp.le,
    axes,basisVec,Fin.sum_univ_succ,dotProduct,disk]
  ring

theorem exact_split (c : Control) {p n : ℕ} (lt : n < p) :
    let out := (receiver (c,tap p n)).2
    pickup (fun i => (out i).1) nullVec4 = (cycleRun center.bath c.val).totalHeat ∧
    ∀ k, pickup (fun i => (out i).1) k + pickup (fun i => (out i).2) k =
      center.deltaQ k := by
  intro out
  constructor
  · have eq (i : Fin 2) : normSq (out i).1 = portion c.val * normSq (tap p n i).1 := by
      change normSq (Real.sqrt (portion c.val) * (tap p n i).1 +
        (Real.sqrt (1 - portion c.val) : ℂ) * 0) = _
      rw [mul_zero,add_zero,normSq_mul,normSq_ofReal,← sq,Real.sq_sqrt (portion_bounds c.property).1]
    simp only [pickup,eq,mul_assoc,← Finset.mul_sum]
    change portion c.val * pickup (fun i => (tap p n i).1) nullVec4 = _
    rw [tap_reading lt,portion,div_mul_cancel₀ _ (show 0 < center.deltaQ nullVec4 from
      (interior_positive 0 (by norm_num)).2.1).ne']
  · intro k
    refine (receiver_balance c (tap p n) k).trans ?_
    rw [tap_reading lt]
    simp [pickup,tap]

#print axioms receiver
#print axioms receiver_balance
#print axioms tap_reading
#print axioms exact_split
/-- Select whole resets locally, without consulting the pulse index or
the length of the train. Only calibrated full pulses and silence occur. -/
def readCount (z : Ports) := ⌊pickup (fun i => (z i).1) nullVec4 / price center⌋₊

def selectBatch (r : ℕ) (z : Ports) : Control :=
  ⟨min r (min (readCount z) slots), (batch_fits _).mpr
    ((min_le_right _ _).trans (min_le_right _ _))⟩

def serve (r : ℕ) (z : Ports) : ℕ × Ports :=
  let c := selectBatch r z
  (r - c.val,(receiver (c,z)).2)

/-- The first output carries the batch count at the known bit price.
Both outputs must still be available to invert the reflection. -/
def undoServe (y : ℕ × Ports) : ℕ × Ports :=
  let c := selectBatch (readCount y.2) y.2
  (y.1 + c.val,(receiver.symm (c,y.2)).2)

theorem silent {p n : ℕ} (h : p ≤ n) : tap p n = 0 := by
  funext i
  unfold tap
  rw [Scattering.next_stream]
  simp [scatteringMap,relay,ports,loop_sample,sample,not_lt.mpr h]

theorem selected (r p n : ℕ) :
    (selectBatch r (tap p n)).val = if n < p then min r slots else 0 := by
  by_cases lt : n < p
  · simp [selectBatch,readCount,tap_reading lt,lt,slots]
  · simp [selectBatch,readCount,silent (le_of_not_gt lt),pickup,lt]

theorem service_heat (r p n : ℕ) :
    pickup (fun i => ((serve r (tap p n)).2 i).1) nullVec4 =
      (cycleRun center.bath (selectBatch r (tap p n)).val).totalHeat := by
  by_cases lt : n < p
  · exact (exact_split _ lt).1
  · rw [selected,ite_eq_right lt,cycle_price center,silent (le_of_not_gt lt)]
    simp [serve,receiver,splitBatch,reflectPorts,pickup]

theorem service_inverse (r p n : ℕ) : undoServe (serve r (tap p n)) = (r,tap p n) := by
  let c := selectBatch r (tap p n)
  let y := serve r (tap p n)
  have read : readCount y.2 = c.val := by
    unfold readCount y
    rw [service_heat,cycle_price center,mul_comm,mul_div_cancel_right₀ _ (price_pos center).ne',
      Nat.floor_natCast]
  have dec : selectBatch (readCount y.2) y.2 = c := by
    apply Subtype.ext
    have le := (batch_fits _).mp c.property
    simp [selectBatch,read,min_eq_left le]
  change undoServe y = _
  unfold undoServe
  rw [dec]
  refine Prod.ext (Nat.sub_add_cancel (show c.val ≤ r from min_le_left _ _)) ?_
  have inv := congrArg Prod.snd (receiver.symm_apply_apply (c,tap p n))
  exact inv

def pending (count p : ℕ) : ℕ → ℕ
  | 0 => count
  | n+1 => (serve (pending count p n) (tap p n)).1

theorem pending_eq (count p n : ℕ) :
    pending count p n = count - min n p * slots := by
  induction n with
  | zero => simp [pending]
  | succ n ih =>
    rw [pending,serve]
    simp only [selected,ih]
    by_cases h : n < p
    · rw [ite_eq_left h,min_eq_left h.le,show min (n+1) p = n+1 from min_eq_left h,Nat.succ_mul]
      omega
    · rw [ite_eq_right h,min_eq_right (by omega : p ≤ n),min_eq_right (by omega : p ≤ n+1),
        Nat.sub_zero]

theorem completion (count p n : ℕ) :
    pending count p n = 0 ↔ Schedule count (min n p) := by
  rw [pending_eq,schedule_iff,Nat.sub_eq_zero_iff_le]

#print axioms selected
#print axioms service_heat
#print axioms service_inverse
#print axioms pending_eq
#print axioms completion

/-- The measured first output up to any stopping point accounts for
exactly the operations completed, including after the train ends. -/
theorem prefix_cost (count p n : ℕ) :
    (∑ j ∈ Finset.range n, pickup
      (fun i => ((serve (pending count p j) (tap p j)).2 i).1) nullVec4) =
      (cycleRun center.bath (count - pending count p n)).totalHeat := by
  induction n with
  | zero => simp [pending,cycle_price center]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,service_heat]
    simp only [cycle_price center,← mul_add,← Nat.cast_add]
    have le : pending count p n ≤ count := by rw [pending_eq]; omega
    have cap : (selectBatch (pending count p n) (tap p n)).val ≤ pending count p n :=
      min_le_left _ _
    have eq : count - pending count p (n+1) = count - pending count p n +
        (selectBatch (pending count p n) (tap p n)).val := by
      simp only [pending,serve]
      omega
    rw [eq]

theorem original_completion :
    pending mM 333334 333334 = 0 ∧
    (∑ j ∈ Finset.range 333334, pickup
      (fun i => ((serve (pending mM 333334 j) (tap 333334 j)).2 i).1) nullVec4) =
      (cycleRun center.bath mM).totalHeat := by
  have done := (completion mM 333334 333334).mpr (by rw [min_self]; exact original_schedule)
  exact ⟨done,by rw [prefix_cost,done,Nat.sub_zero]⟩

#print axioms prefix_cost
#print axioms original_completion

section Readout

def firstEnergy (z : Ports) := pickup (fun i => (z i).1) nullVec4
def secondEnergy (z : Ports) := pickup (fun i => (z i).2) nullVec4

def capped (m : ℕ) : Control := ⟨min m slots,(batch_fits _).mpr (min_le_right _ _)⟩

/-- Distinguish the two possible arrivals with one threshold comparison. -/
def sensed (r : ℕ) (e : ℝ) (z : Ports) : ℕ × Ports :=
  let c := capped (if center.deltaQ nullVec4 / 2 < e then r else 0)
  (r - c.val,(receiver (c,z)).2)

theorem sensed_eq (r p n : ℕ) {e : ℝ}
    (err : |e - firstEnergy (tap p n)| < center.deltaQ nullVec4 / 2) :
    sensed r e (tap p n) = serve r (tap p n) := by
  have eq : capped (if center.deltaQ nullVec4 / 2 < e then r else 0) =
      selectBatch r (tap p n) := by
    apply Subtype.ext
    rw [selected]
    unfold firstEnergy at err
    by_cases h : n < p
    · rw [tap_reading h] at err
      have gt : center.deltaQ nullVec4 / 2 < e := by linarith [(abs_lt.mp err).1]
      simp [capped,gt,h]
    · rw [silent (le_of_not_gt h)] at err
      simp [pickup] at err
      have le : ¬ center.deltaQ nullVec4 / 2 < e := by linarith [(abs_lt.mp err).2]
      simp [capped,le,h]
  unfold sensed serve
  rw [eq]

def sensedPending (count p : ℕ) (e : ℕ → ℝ) : ℕ → ℕ
  | 0 => count
  | n+1 => (sensed (sensedPending count p e n) (e n) (tap p n)).1

theorem sensed_path (count p : ℕ) (e : ℕ → ℝ)
    (err : ∀ n, |e n - firstEnergy (tap p n)| < center.deltaQ nullVec4 / 2) (n : ℕ) :
    sensedPending count p e n = count - min n p * slots := by
  rw [← pending_eq]
  induction n with
  | zero => rfl
  | succ n ih => rw [sensedPending,ih,sensed_eq _ _ _ (err n),pending]

def nearestBatch (e : ℝ) := ⌊e / price center + 1/2⌋₊

theorem decode_paid (r p n : ℕ) {e : ℝ}
    (err : |e - firstEnergy (serve r (tap p n)).2| < price center / 2) :
    nearestBatch e = (selectBatch r (tap p n)).val := by
  unfold firstEnergy at err
  rw [service_heat,cycle_price center] at err
  obtain ⟨lo,hi⟩ := abs_lt.mp err
  have pos := price_pos center
  have low : ((selectBatch r (tap p n)).val : ℝ) - 1/2 < e / price center :=
    (lt_div_iff₀ pos).mpr (by linarith)
  have high : e / price center < ((selectBatch r (tap p n)).val : ℝ) + 1/2 :=
    (div_lt_iff₀ pos).mpr (by linarith)
  unfold nearestBatch
  have nn : (0 : ℝ) ≤ (selectBatch r (tap p n)).val := Nat.cast_nonneg _
  apply (Nat.floor_eq_iff (by linarith)).mpr
  constructor <;> linarith

def undoSensed (e : ℝ) (y : ℕ × Ports) : ℕ × Ports :=
  let c := capped (nearestBatch e)
  (y.1 + c.val,(receiver.symm (c,y.2)).2)

theorem undo_sensed (r p n : ℕ) {e : ℝ}
    (err : |e - firstEnergy (serve r (tap p n)).2| < price center / 2) :
    undoSensed e (serve r (tap p n)) = (r,tap p n) := by
  let c := selectBatch r (tap p n)
  have dec : capped (nearestBatch e) = c := by
    rw [decode_paid r p n err]
    exact Subtype.ext (min_eq_left ((batch_fits _).mp c.property))
  unfold undoSensed
  rw [dec]
  refine Prod.ext (Nat.sub_add_cancel (show c.val ≤ r from min_le_left _ _)) ?_
  have inv := congrArg Prod.snd (receiver.symm_apply_apply (c,tap p n))
  exact inv

#print axioms sensed_eq
#print axioms sensed_path
#print axioms decode_paid
#print axioms undo_sensed

/-- The decoder has access to the residual demand and both scalar
energies. Each sensor may independently err by up to ε. -/
def CanRead (ε : ℝ) : Prop :=
  ∃ D : ℕ → ℝ → ℝ → ℕ, ∀ r p n a b,
    let y := serve r (tap p n)
    |a - firstEnergy y.2| ≤ ε → |b - secondEnergy y.2| ≤ ε →
      D y.1 a b = r

theorem sharp_readout (ε : ℝ) : CanRead ε ↔ ε < price center / 2 := by
  constructor
  · rintro ⟨D,ok⟩
    by_contra! h
    let a := price center / 2
    let b := center.deltaQ nullVec4 - a
    have amb (r : ℕ) (small : r ≤ 1) : D 0 a b = r := by
      have count : (selectBatch r (tap 1 0)).val = r := by
        rw [selected,ite_eq_left (by decide : 0 < 1),min_eq_left (by have := slots_lower; omega)]
      have paid : firstEnergy (serve r (tap 1 0)).2 = price center * r := by
        rw [firstEnergy,service_heat,count,cycle_price center]
      have both : firstEnergy (serve r (tap 1 0)).2 +
          secondEnergy (serve r (tap 1 0)).2 = center.deltaQ nullVec4 :=
        (exact_split (selectBatch r (tap 1 0)) (by decide : 0 < 1)).2 nullVec4
      have rem : (serve r (tap 1 0)).1 = 0 := Nat.sub_eq_zero_of_le count.ge
      rw [← rem]
      have pos := price_pos center
      apply ok r 1 0 a b <;> rw [abs_le] <;> simp only [b,a] <;>
        interval_cases r <;> norm_num at paid both ⊢ <;> constructor <;> linarith
    have zero := amb 0 (by decide)
    have one := amb 1 le_rfl
    omega
  · intro h
    refine ⟨fun rem a _ => rem + nearestBatch a,?_⟩
    intro r p n a b y ha _
    change y.1 + nearestBatch a = r
    rw [decode_paid r p n (ha.trans_lt h)]
    exact Nat.sub_add_cancel (show (selectBatch r (tap p n)).val ≤ r from min_le_left _ _)

#print axioms sharp_readout
end Readout

section LostHistory
open Landauer RegistrationCore

/-- All future port amplitudes and the current counter are still
available after the first n outputs have left the receiver. -/
def futureView (p n r : ℕ) : ℕ × (ℕ → Ports) :=
  (pending r p n,fun j => (serve (pending r p (n+j)) (tap p (n+j))).2)

def limitCount (p n : ℕ) := min n p * slots

theorem same_future (p n r s : ℕ) :
    futureView p n r = futureView p n s ↔
      r = s ∨ (r ≤ limitCount p n ∧ s ≤ limitCount p n) := by
  constructor
  · intro h
    have eq := congrArg Prod.fst h
    change pending r p n = pending s p n at eq
    rw [pending_eq,pending_eq] at eq
    unfold limitCount
    omega
  · rintro (rfl | ⟨hr,hs⟩)
    · rfl
    have eq (j : ℕ) (hj : n ≤ j) : pending r p j = pending s p j := by
      have le : limitCount p n ≤ min j p * slots :=
        Nat.mul_le_mul_right _ (min_le_min_right p hj)
      rw [pending_eq,pending_eq,Nat.sub_eq_zero_of_le (hr.trans le),
        Nat.sub_eq_zero_of_le (hs.trans le)]
    refine Prod.ext (eq n le_rfl) ?_
    funext j
    simp only [futureView,eq (n+j) (by omega)]

/-- Read the count from the energy already sent to the first output,
before losing access to it. -/
def recorded (p n r : ℕ) : Fin (limitCount p n + 1) :=
  let energy := ∑ j ∈ Finset.range n,
    firstEnergy (serve (pending r p j) (tap p j)).2
  ⟨min (nearestBatch energy) (limitCount p n),Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem recorded_eq (p n r : ℕ) :
    (recorded p n r).val = min r (limitCount p n) := by
  simp only [recorded,firstEnergy,prefix_cost,cycle_price center]
  have round (m : ℕ) : nearestBatch (price center * m) = m := by
    unfold nearestBatch
    rw [mul_comm,mul_div_cancel_right₀ _ (price_pos center).ne']
    apply (Nat.floor_eq_iff (by positivity)).mpr
    constructor <;> linarith
  rw [round,pending_eq]
  unfold limitCount
  omega

theorem record_recovers (p n r : ℕ) :
    (futureView p n r).1 + (recorded p n r).val = r := by
  change pending r p n + _ = _
  rw [pending_eq,recorded_eq,limitCount]
  omega

variable {M : Type} [Fintype M]

omit [Fintype M] in
private theorem finished_injective (p n : ℕ) (save : ℕ → M)
    (ok : Function.Injective fun r => (futureView p n r,save r)) :
    Function.Injective (fun r : Fin (limitCount p n + 1) => save r.val) := by
  intro a b h
  exact Fin.ext (ok (Prod.ext ((same_future _ _ _ _).mpr
    (.inr ⟨Nat.le_of_lt_succ a.isLt,Nat.le_of_lt_succ b.isLt⟩)) h))

theorem record_injective (p n : ℕ) :
    Function.Injective fun r => (futureView p n r,recorded p n r) := by
  intro a b eq
  have h := congrArg (fun z => z.1.1 + z.2.val) eq
  exact (record_recovers p n a).symm.trans (h.trans (record_recovers p n b))

theorem history_floor (p n : ℕ) (save : ℕ → M)
    (ok : Function.Injective fun r => (futureView p n r,save r)) :
    limitCount p n + 1 ≤ Fintype.card M := by
  have inj := finished_injective p n save ok
  simpa using Fintype.card_le_of_injective _ inj

/-- Isolated clearing in the entropy-drop process model. The distribution
is over requests that have completed. Every future view is identical
on this set, so a sufficient record carries the full request entropy. -/
theorem history_cost [DecidableEq M] (p n : ℕ) (save : ℕ → M)
    (ok : Function.Injective fun r => (futureView p n r,save r))
    (law : ProbDist (Fin (limitCount p n + 1))) (blank : M) (Q : ℝ) :
    (∃ proc : ThermodynamicProcess (Ω := M) center.bath,
      proc.initial = pushDist (fun r => save r.val) law ∧
      proc.final = ProbDist.pointMass blank ∧ proc.heat ≤ Q) ↔
    center.bath.kT * shannonEntropy law ≤ Q := by
  have inj := finished_injective p n save ok
  have eq := (shannonEntropy_push_eq_iff_injOn _ law).mpr inj.injOn
  have cost : shannonEntropy (pushDist (fun r => save r.val) law) -
      shannonEntropy (ProbDist.pointMass blank) = shannonEntropy law := by
    rw [eq,shannonEntropy_pointMass,sub_zero]
  rw [← cost]
  constructor
  · rintro ⟨proc,h₁,h₂,paid⟩
    rw [← h₁,← h₂]
    exact (heat_ge_of_second_law proc).trans paid
  · intro paid
    exact ⟨⟨_,_,_,second_law_of_heat_ge_entropy_drop _ _ le_rfl⟩,rfl,rfl,paid⟩

/-- The worst-case memory bound is independent of the prior.
The logarithmic heat formula here assumes uniform completed demand. -/
theorem uniform_history [DecidableEq M] (p n : ℕ) (save : ℕ → M)
    (ok : Function.Injective fun r => (futureView p n r,save r))
    (blank : M) (Q : ℝ) :
    (∃ proc : ThermodynamicProcess (Ω := M) center.bath,
      proc.initial = pushDist (fun r : Fin (limitCount p n + 1) => save r.val) ProbDist.uniform ∧
      proc.final = ProbDist.pointMass blank ∧ proc.heat ≤ Q) ↔
    center.bath.kT * Real.log (↑(limitCount p n + 1 : ℕ)) ≤ Q := by
  rw [history_cost p n save ok,shannonEntropy_uniform_fin]

theorem original_history (save : ℕ → M)
    (ok : Function.Injective fun r => (futureView 333334 333334 r,save r)) :
    6000001 ≤ Fintype.card M ∧
    22 * price center < center.bath.kT * Real.log (↑(limitCount 333334 333334 + 1 : ℕ)) := by
  have low : 6000001 ≤ limitCount 333334 333334 + 1 := by
    have le := (schedule_iff _ _).mp original_schedule
    unfold mM at le
    rw [cutoff_exact] at le
    unfold limitCount
    rw [min_self]
    omega
  refine ⟨low.trans (history_floor _ _ save ok),?_⟩
  have lt : (2:ℝ) ^ 22 < (↑(limitCount 333334 333334 + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 2^22 < limitCount 333334 333334 + 1 by omega)
  have bound := mul_lt_mul_of_pos_left (Real.log_lt_log (by positivity) lt) center.bath.kT_pos
  rw [Real.log_pow] at bound
  norm_num at bound ⊢
  unfold price
  linarith

#print axioms record_injective
#print axioms uniform_history
#print axioms original_history
#print axioms same_future
#print axioms recorded_eq
#print axioms record_recovers
#print axioms history_floor
#print axioms history_cost

section ControllerLedger
variable {N : ℕ} (p : ℕ) (law : ProbDist (Fin (N+1)))

def counter (j : ℕ) (r : Fin (N+1)) : Fin (N+1) :=
  ⟨pending r.val p j,by rw [pending_eq]; exact lt_of_le_of_lt (Nat.sub_le _ _) r.isLt⟩

def command (j : ℕ) (r : Fin (N+1)) : Fin (slots+1) :=
  let c := selectBatch r.val (tap p j)
  ⟨c.val,Nat.lt_succ_of_le ((batch_fits _).mp c.property)⟩

def decrement (z : Fin (N+1) × Fin (slots+1)) : Fin (N+1) :=
  ⟨z.1.val - z.2.val,lt_of_le_of_lt (Nat.sub_le _ _) z.1.isLt⟩

def controlLaw (j : ℕ) := pushDist (counter p j) law
def pairedLaw (j : ℕ) :=
  pushDist (fun r => (r,command p j r)) (controlLaw p law j)

theorem control_entropy (j : ℕ) :
    shannonEntropy (pairedLaw p law j) = shannonEntropy (controlLaw p law j) :=
  (shannonEntropy_push_eq_iff_injOn _ _).mpr
    (fun _ _ _ _ eq => congrArg Prod.fst eq)

theorem counter_marginal (j : ℕ) : fstDist (pairedLaw p law j) = controlLaw p law j := by
  unfold fstDist pairedLaw controlLaw
  rw [pushDist_pushDist,pushDist_pushDist]
  rfl

/-- A second-law process at equality models the isolated counter
update. The wave outputs have left the accessible system. -/
def ledger : HorizonRecord center.bath (Fin (N+1)) (Fin (slots+1)) :=
  HorizonRecord.ofStates {
    joint := pairedLaw p law
    absorb := fun _ => decrement
    slot := 0
    proc := fun j => ⟨pairedLaw p law j,
      (controlLaw p law (j+1)).prod (ProbDist.pointMass 0),_,
      second_law_of_heat_ge_entropy_drop _ _ le_rfl⟩
    initial_eq := fun _ => rfl
    final_eq := fun j => by rw [counter_marginal]
    rec_succ := fun j => by
      rw [counter_marginal]
      unfold pairedLaw controlLaw
      rw [pushDist_pushDist,pushDist_pushDist]
      rfl
  } (fun _ => Finset.univ) (fun _ => Finset.univ_nonempty)
    (fun _ _ h => (h (Finset.mem_univ _)).elim)

theorem ledger_record (j : ℕ) : (ledger p law).record j = controlLaw p law j :=
  counter_marginal p law j

theorem control_loss (j : ℕ) : (ledger p law).merged j =
    shannonEntropy (controlLaw p law j) - shannonEntropy (controlLaw p law (j+1)) := by
  rw [HorizonRecord.merged,ledger_record,← control_entropy p law j]
  rfl

theorem lost_entropy (n : ℕ) :
    (ledger p law).mergedInfo 0 n = shannonEntropy law - shannonEntropy (controlLaw p law n) := by
  have start : shannonEntropy (controlLaw p law 0) = shannonEntropy law :=
    (shannonEntropy_push_eq_iff_injOn _ _).mpr
      (fun _ _ _ _ eq => Fin.ext (congrArg Fin.val eq))
  induction n with
  | zero => simp [HorizonRecord.mergedInfo,start]
  | succ n ih =>
    unfold HorizonRecord.mergedInfo at ih ⊢
    rw [Finset.sum_Ico_succ_top (Nat.zero_le _),ih,control_loss]
    ring

theorem ledger_heat (n : ℕ) : (ledger p law).heat 0 n =
    center.bath.kT * (ledger p law).mergedInfo 0 n := by
  unfold CorrRecordHistory.heat HorizonRecord.mergedInfo
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [control_loss]
  change center.bath.kT * (shannonEntropy (pairedLaw p law j) -
    shannonEntropy ((controlLaw p law (j+1)).prod (ProbDist.pointMass (0 : Fin (slots+1))))) = _
  rw [shannonEntropy_prod,shannonEntropy_pointMass,add_zero,control_entropy]

#print axioms ledger
#print axioms control_loss
#print axioms lost_entropy
#print axioms ledger_heat

/-- Keep the remaining demand while clearing the saved cumulative
reading. The least joint process heat equals the sum of step costs. -/
theorem clear_history (n : ℕ) (Q : ℝ) :
    (∃ proc : ThermodynamicProcess (Ω := Fin (N+1) × Fin (limitCount p n + 1)) center.bath,
      proc.initial = pushDist (fun r => (counter p n r,recorded p n r.val)) law ∧
      proc.final = (controlLaw p law n).prod (ProbDist.pointMass 0) ∧ proc.heat ≤ Q) ↔
      (ledger p law).heat 0 n ≤ Q := by
  have inj : Function.Injective (fun r : Fin (N+1) => (counter p n r,recorded p n r.val)) := by
    intro a b eq
    have h := congrArg (fun z => z.1.val + z.2.val) eq
    exact Fin.ext ((record_recovers p n a.val).symm.trans
      (h.trans (record_recovers p n b.val)))
  have cost : (ledger p law).heat 0 n = center.bath.kT *
      (shannonEntropy (pushDist (fun r => (counter p n r,recorded p n r.val)) law) -
       shannonEntropy ((controlLaw p law n).prod (ProbDist.pointMass (0 : Fin (limitCount p n + 1))))) := by
    rw [ledger_heat,lost_entropy,(shannonEntropy_push_eq_iff_injOn _ _).mpr inj.injOn,
      shannonEntropy_prod,shannonEntropy_pointMass,add_zero]
  rw [cost]
  constructor
  · rintro ⟨proc,h₁,h₂,paid⟩
    rw [← h₁,← h₂]
    exact (heat_ge_of_second_law proc).trans paid
  · intro paid
    exact ⟨⟨_,_,_,second_law_of_heat_ge_entropy_drop _ _ le_rfl⟩,rfl,rfl,paid⟩

/-- No charge until two possible requests have both completed. -/
theorem free_iff (n : ℕ) :
    (ledger p law).heat 0 n = 0 ↔
    Set.Subsingleton {r : Fin (N+1) | 0 < law.prob r ∧ r.val ≤ limitCount p n} := by
  rw [ledger_heat,lost_entropy,mul_eq_zero,or_iff_right center.bath.kT_pos.ne',
    sub_eq_zero,eq_comm,controlLaw,shannonEntropy_push_eq_iff_injOn]
  constructor
  · intro inj a ha b hb
    apply inj ha.1 hb.1
    apply Fin.ext
    change pending a.val p n = pending b.val p n
    exact congrArg Prod.fst ((same_future p n _ _).mpr (.inr ⟨ha.2,hb.2⟩))
  · intro sub a ha b hb eq
    have e : pending a.val p n = pending b.val p n := congrArg Fin.val eq
    rw [pending_eq,pending_eq] at e
    by_cases h : a.val = b.val
    · exact Fin.ext h
    · exact sub (x := a) (y := b) ⟨ha,by unfold limitCount; omega⟩
        ⟨hb,by unfold limitCount; omega⟩

#print axioms clear_history
#print axioms free_iff

theorem heat_monotone : Monotone (fun n => (ledger p law).heat 0 n) := by
  intro i j le
  simp only [ledger_heat,HorizonRecord.mergedInfo]
  apply mul_le_mul_of_nonneg_left _ center.bath.kT_pos.le
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Ico_subset_Ico le_rfl le) (fun k _ _ => (ledger p law).merged_nonneg k)

/-- Once a pair in the support has merged, every later clearing
requires positive heat, even with access to the pending counter. -/
theorem persistent_cost {a b : Fin (N+1)} (ha : 0 < law.prob a) (hb : 0 < law.prob b)
    (diff : a ≠ b) {n : ℕ} (done : max a.val b.val ≤ limitCount p n) :
    ∀ j ≥ n, 0 < (ledger p law).heat 0 j := by
  have pos : 0 < (ledger p law).heat 0 n := by
    refine lt_of_le_of_ne ?_ ?_
    · rw [ledger_heat]
      exact mul_nonneg center.bath.kT_pos.le ((ledger p law).mergedInfo_nonneg 0 n)
    · intro h
      exact diff (((free_iff p law n).mp h.symm)
        ⟨ha,(max_le_iff.mp done).1⟩ ⟨hb,(max_le_iff.mp done).2⟩)
  exact fun _ le => pos.trans_le (heat_monotone p law le)

#print axioms heat_monotone
#print axioms persistent_cost

open WriteFluctuation GibbsClausius

/-- Average unused energy assuming distinct clearing and registration
costs and pooling across trials. Only the mean is kept, with no access
to the individual output histories during clearing. -/
def spare (p : ℕ) (q : ProbDist (Fin (N+1))) :=
  ∑ r, q.prob r * ∑ j ∈ Finset.range p,
    secondEnergy (serve (pending r.val p j) (tap p j)).2
/-- Auxiliary energy for the variational bound. The Gibbs weights
double with each additional requested reset. -/
def tilt (r : Fin (N+1)) := -(price center * r.val)

theorem weight (r : Fin (N+1)) : boltzmann center.bath (tilt) r = 2 ^ r.val := by
  unfold boltzmann tilt price
  rw [neg_neg,show center.bath.kT * Real.log 2 * r.val / center.bath.kT =
    r.val * Real.log 2 by have := center.bath.kT_pos; field_simp,
    Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ) < 2)]

theorem normalizer (N : ℕ) :
    partition center.bath (tilt (N := N)) = 2^(N+1) - 1 := by
  simp only [partition,weight]
  rw [Fin.sum_univ_eq_sum_range (fun i => (2:ℝ)^i)]
  simpa [show (2:ℝ) - 1 = 1 by norm_num] using geom_sum_mul (2:ℝ) (N+1)

theorem all_laws (Q : ℝ) :
    (∀ q : ProbDist (Fin (N+1)), center.bath.kT * shannonEntropy q -
      stateEnergy q (tilt) ≤ Q) ↔
      center.bath.kT * Real.log (2^(N+1) - 1) ≤ Q := by
  rw [← normalizer]
  have pos := center.bath.kT_pos
  constructor
  · intro h
    specialize h (gibbs center.bath (tilt))
    rw [shannonEntropy_gibbs,mul_add,mul_div_cancel₀ _ pos.ne'] at h
    linarith
  · intro h q
    have le := mul_nonneg pos.le (kl_gibbs_nonneg (bath := center.bath) q (tilt))
    rw [klDiv_gibbs,mul_add,mul_add,mul_div_cancel₀ _ pos.ne'] at le
    linarith

theorem reserve_bounds (hN : 0 < N) :
    price center * N < center.bath.kT * Real.log (2^(N+1)-1) ∧
    center.bath.kT * Real.log (2^(N+1)-1) < price center * (N+1 : ℕ) := by
  have gt : (1:ℝ) < 2^N := one_lt_pow₀ (by norm_num) hN.ne'
  have lo : (2:ℝ)^N < 2^(N+1)-1 := by rw [pow_succ]; linarith
  have pos : 0 < (2:ℝ)^N := by positivity
  have hi : (2:ℝ)^(N+1)-1 < 2^(N+1) := by linarith
  have cost (m : ℕ) : price center * m = center.bath.kT * Real.log (2^m) := by
    rw [price,Real.log_pow]; ring
  rw [cost,cost]
  exact ⟨mul_lt_mul_of_pos_left (Real.log_lt_log pos lo) center.bath.kT_pos,
    mul_lt_mul_of_pos_left (Real.log_lt_log (pos.trans lo) hi) center.bath.kT_pos⟩

theorem spare_eq (fit : N ≤ p * slots) : spare p law =
    p * center.deltaQ nullVec4 + stateEnergy law tilt := by
  have eq (r : Fin (N+1)) :
      (∑ j ∈ Finset.range p, secondEnergy (serve (pending r.val p j) (tap p j)).2) =
        p * center.deltaQ nullVec4 + tilt r := by
    have done : pending r.val p p = 0 := by
      rw [pending_eq,min_self,Nat.sub_eq_zero_of_le ((Nat.le_of_lt_succ r.isLt).trans fit)]
    have paid := prefix_cost r.val p p
    rw [done,Nat.sub_zero,cycle_price center] at paid
    unfold tilt
    rw [← paid,← sub_eq_add_neg,eq_sub_iff_add_eq,add_comm,← Finset.sum_add_distrib]
    refine (Finset.sum_congr rfl (g := fun _ => center.deltaQ nullVec4) ?_).trans (by simp)
    intro j hj
    exact (exact_split (selectBatch (pending r.val p j) (tap p j))
      (Finset.mem_range.mp hj)).2 nullVec4
  simp only [spare,eq,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,law.sum_eq_one,
    one_mul,stateEnergy]

theorem spare_iff (fit : N ≤ p * slots) :
    (∀ q : ProbDist (Fin (N+1)), (ledger p q).heat 0 p ≤ spare p q) ↔
      center.bath.kT * Real.log (2^(N+1) - 1) ≤ p * center.deltaQ nullVec4 := by
  rw [← all_laws]
  apply forall_congr'
  intro q
  have done : counter (N := N) p p = fun _ => 0 := by
    funext r
    apply Fin.ext
    change pending r.val p p = 0
    rw [pending_eq,min_self,Nat.sub_eq_zero_of_le ((Nat.le_of_lt_succ r.isLt).trans fit)]
  rw [spare_eq p q fit,ledger_heat,lost_entropy,controlLaw,done,pushDist_const,
    shannonEntropy_pointMass,sub_zero,sub_le_iff_le_add]

theorem one_spare_slot (hN : 0 < N) (room : N+1 ≤ p * slots) :
    (ledger p law).heat 0 p ≤ spare p law := by
  apply (spare_iff p (Nat.le_of_succ_le room)).mpr _ law
  have cap := (batch_fits slots).mpr le_rfl
  rw [cycle_price center] at cap
  have bound := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr room) (price_pos center).le
  rw [Nat.cast_mul] at bound
  refine (reserve_bounds hN).2.le.trans (bound.trans ?_)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg _)

theorem original_spare (q : ProbDist (Fin (mM+1))) :
    (ledger 333334 q).heat 0 333334 ≤ spare 333334 q := by
  apply one_spare_slot
  · unfold mM; positivity
  · unfold mM
    rw [cutoff_exact]
    exact le_trans (by decide : 6 * (3 * 33 + 1) ^ 3 + 1 ≤ 333334 * 18)
      (Nat.mul_le_mul_left _ slots_lower)

#print axioms normalizer
#print axioms all_laws
#print axioms reserve_bounds
#print axioms spare_eq
#print axioms spare_iff
#print axioms one_spare_slot
#print axioms original_spare
end ControllerLedger
section JointTape
open FeedbackBound
variable {N : ℕ}

abbrev Packet (N : ℕ) := Σ r : Fin (N+1), Fin r.val → Bool
abbrev Tape (w : ℕ) := Fin w → Bool

/-- The last true bit marks the payload length. -/
def pack (z : Packet N) : Tape (N+1) := fun i =>
  if h : i.val < z.1.val then z.2 ⟨i.val,h⟩ else decide (i = z.1)

theorem pack_injective : Function.Injective (pack (N := N)) := by
  rintro ⟨r,x⟩ ⟨s,y⟩ eq
  have le (r s : Fin (N+1)) (x : Tape r.val) (y : Tape s.val)
      (e : pack ⟨r,x⟩ = pack ⟨s,y⟩) : r ≤ s := by
    by_contra! h
    have := congrFun e r
    simp [pack,not_lt.mpr h.le,h.ne'] at this
  obtain rfl := le_antisymm (le r s x y eq) (le s r y x eq.symm)
  have ex : x = y := by
    funext i
    have h := congrFun eq ⟨i.val,by omega⟩
    simpa [pack,i.isLt] using h
  rw [ex]

theorem packet_size (N : ℕ) : Fintype.card (Packet N) + 1 = 2^(N+1) := by
  simp only [Packet,Fintype.card_sigma,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => (2:ℕ)^i)]
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,pow_succ _ (n+1)]
    omega

theorem width_floor (pos : 0 < N) {w : ℕ} (e : Packet N ↪ Tape w) : N+1 ≤ w := by
  have h := Fintype.card_le_of_embedding e
  simp only [Tape,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at h
  by_contra! low
  have le := h.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (show w ≤ N by omega))
  have gt := one_lt_pow₀ (by decide : (1:ℕ) < 2) pos.ne'
  have eq := packet_size N
  rw [pow_succ] at eq
  omega

def keep (m : ℕ) (x : Tape N) : Tape N := fun i => if i.val < m then x i else false

def strip (a b : ℕ) (x : Tape N) : Tape b := fun i =>
  if h : a + i.val < N then x ⟨a + i.val,h⟩ else false

theorem tape_drop (q : ProbDist (Tape N)) (a b : ℕ) :
    shannonEntropy (pushDist (keep (a+b)) q) - shannonEntropy (pushDist (keep a) q)
      ≤ b * Real.log 2 := by
  let J := pushDist (fun x => (keep a x,strip a b x)) q
  let join := fun z : Tape N × Tape b => fun i : Fin N =>
    if i.val < a then z.1 i else
    if g : i.val - a < b then z.2 ⟨i.val-a,g⟩ else false
  have eq : pushDist join J = pushDist (keep (a+b)) q := by
    unfold J
    rw [pushDist_pushDist]
    congr 1
    funext x i
    simp only [Function.comp_apply,join,keep,strip]
    by_cases h : i.val < a
    · simp [h,show i.val < a+b by omega]
    have ee : a + (i.val-a) = i.val := by omega
    by_cases g : i.val - a < b
    · simp [h,g,ee,i.isLt,show i.val < a+b by omega]
    · simp [h,g,show ¬ i.val < a+b by omega]
  have fst : pushDist Prod.fst J = pushDist (keep a) q := by
    unfold J
    rw [pushDist_pushDist]
    rfl
  have lo := shannonEntropy_push_le join J
  rw [eq] at lo
  have mi := FeedbackBound.mutualInfo_nonneg J
  unfold FeedbackBound.mutualInfo at mi
  have fe : pushDist Prod.fst J = fstMarginal J := first J
  rw [← fe,fst] at mi
  have cap := shannonEntropy_le_log_card (sndMarginal J)
  simp only [Tape,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,
    Nat.cast_ofNat,Real.log_pow] at cap
  linarith

/-- The length marker is part of the stored data. The receiver
always sees the same initial demand, independent of the payload. -/
def tapeLaw (p : ℕ) (q : ProbDist (Packet N)) (j : ℕ) :=
  pushDist (keep (pending (N+1) p j)) (pushDist pack q)

theorem tape_step (p : ℕ) (q : ProbDist (Packet N)) (j : ℕ) :
    let y := serve (pending (N+1) p j) (tap p j)
    ∃ proc : ThermodynamicProcess (Ω := Tape (N+1)) center.bath,
      proc.initial = tapeLaw p q j ∧ proc.final = tapeLaw p q (j+1) ∧
      proc.heat = firstEnergy y.2 := by
  intro y
  refine ⟨⟨_,_,_,second_law_of_heat_ge_entropy_drop _ _ ?_⟩,rfl,rfl,rfl⟩
  let m := (selectBatch (pending (N+1) p j) (tap p j)).val
  have cap : m ≤ pending (N+1) p j := min_le_left _ _
  have split : pending (N+1) p (j+1) + m = pending (N+1) p j :=
    Nat.sub_add_cancel cap
  have drop := tape_drop (pushDist pack q) (pending (N+1) p (j+1)) m
  rw [split] at drop
  change center.bath.kT * (shannonEntropy (tapeLaw p q j) -
    shannonEntropy (tapeLaw p q (j+1))) ≤ firstEnergy y.2
  unfold firstEnergy y
  rw [service_heat,cycle_price center]
  refine (mul_le_mul_of_nonneg_left drop center.bath.kT_pos.le).trans ?_
  unfold price m
  exact le_of_eq (by ring)

theorem tape_run (p : ℕ) (q : ProbDist (Packet N)) (room : N+1 ≤ p * slots) :
    tapeLaw p q 0 = pushDist pack q ∧
    tapeLaw p q p = ProbDist.pointMass (fun _ => false) ∧
    (∑ j ∈ Finset.range p, firstEnergy (serve (pending (N+1) p j) (tap p j)).2) =
      price center * (N+1 : ℕ) := by
  have done : pending (N+1) p p = 0 := by
    rw [pending_eq,min_self,Nat.sub_eq_zero_of_le room]
  refine ⟨?_,?_,?_⟩
  · unfold tapeLaw
    rw [pushDist_pushDist]
    congr 1
    funext x i
    simp [keep,pending,i.isLt]
  · unfold tapeLaw
    rw [done,show keep (N := N+1) 0 = fun _ _ => false by funext x i; simp [keep],
      pushDist_const]
  · unfold firstEnergy
    rw [prefix_cost,done,Nat.sub_zero,cycle_price center]

theorem original_tape : Schedule (mM+1) 333334 := by
  rw [schedule_iff,mM,cutoff_exact]
  exact le_trans (by decide : 6 * (3 * 33 + 1) ^ 3 + 1 ≤ 333334 * 18)
    (Nat.mul_le_mul_left _ slots_lower)

#print axioms pack_injective
#print axioms packet_size
#print axioms width_floor
#print axioms tape_drop
#print axioms tape_step
#print axioms tape_run
#print axioms original_tape

/-- The extra symbol denotes an empty tape. No additional codeword
is needed for it. -/
def encode : Option (Packet N) → Tape (N+1)
  | none => fun _ => false
  | some z => pack z

def codec (N : ℕ) : Option (Packet N) ≃ Tape (N+1) := by
  refine Equiv.ofBijective encode ((Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,?_⟩)
  · have ne (z : Packet N) : pack z ≠ fun _ => false := by
      intro h
      simpa [pack] using congrFun h z.1
    rintro (_|a) (_|b) h
    · rfl
    · exact (ne b h.symm).elim
    · exact (ne a h).elim
    · exact congrArg some (pack_injective h)
  · simp only [Fintype.card_option,Tape,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
      packet_size]

theorem pack_entropy (q : ProbDist (Packet N)) :
    shannonEntropy (pushDist pack q) = shannonEntropy q :=
  (shannonEntropy_push_eq_iff_injOn _ _).mpr pack_injective.injOn

abbrev Banks (w : ℕ) := Tape w × Tape w

/-- Exchange just the cells cleared in this batch with a second bank. -/
def exchange (a b : ℕ) (z : Banks N) : Banks N :=
  (fun i => if a ≤ i.val ∧ i.val < b then z.2 i else z.1 i,
   fun i => if a ≤ i.val ∧ i.val < b then z.1 i else z.2 i)

theorem exchange_twice (a b : ℕ) : Function.Involutive (exchange (N := N) a b) := by
  intro z
  apply Prod.ext <;> funext i <;> by_cases h : a ≤ i.val ∧ i.val < b <;> simp [exchange,h]

def banksAt (m : ℕ) (x : Tape N) : Banks N :=
  (keep m x,fun i => if i.val < m then false else x i)

theorem exchange_step {a b : ℕ} (le : a ≤ b) (x : Tape N) :
    exchange a b (banksAt b x) = banksAt a x := by
  apply Prod.ext <;> funext i <;> simp only [exchange,banksAt,keep] <;> split_ifs <;>
    first | rfl | omega

abbrev Feed := (Fin 2 → ℂ) × Bool

open scoped Classical in
/-- Calibrated exchange between a pulse and an initially unexcited
two-level store. The bank swap is enabled only on the two matched
states. Both directions use the same gate. -/
def gate (a b : ℕ) (v : Fin 2 → ℂ) (z : Banks N × Feed) : Banks N × Feed :=
  if z.2 = (v,false) then (exchange a b z.1,(0,true))
  else if z.2 = (0,true) then (exchange a b z.1,(v,false)) else z

theorem gate_twice (a b : ℕ) (v : Fin 2 → ℂ) :
    Function.Involutive (gate (N := N) a b v) := by
  rintro ⟨z,f⟩
  by_cases h : f = (v,false)
  · subst f
    simp [gate,exchange_twice a b z]
  by_cases g : f = (0,true)
  · subst f
    simp [gate,exchange_twice a b z]
  simp [gate,h,g]

def feedEnergy (q : ℝ) (f : Feed) :=
  pickup f.1 nullVec4 + if f.2 then q else 0

theorem gate_energy (a b : ℕ) (v : Fin 2 → ℂ) (q : ℝ)
    (matchQ : pickup v nullVec4 = q) (z : Banks N × Feed) :
    feedEnergy q (gate a b v z).2 = feedEnergy q z.2 := by
  have zero : pickup 0 nullVec4 = 0 := by simp [pickup]
  unfold gate
  split_ifs with h g
  · rw [h]; simp [feedEnergy,zero,matchQ]
  · rw [g]; simp [feedEnergy,zero,matchQ]
  · rfl

#print axioms codec
#print axioms pack_entropy
#print axioms exchange_step
#print axioms gate_twice
#print axioms gate_energy

def drive (w p j : ℕ) : Fin 2 → ℂ :=
  fun i => ((serve (pending w p j) (tap p j)).2 i).1

def gapEnergy (w p j : ℕ) :=
  (cycleRun center.bath (selectBatch (pending w p j) (tap p j)).val).totalHeat

def transfer (p j : ℕ) : Equiv.Perm (Banks N × Feed) :=
  let step := gate (N := N) (pending N p (j+1)) (pending N p j) (drive N p j)
  have inv : Function.Involutive step := gate_twice _ _ _
  ⟨step,step,inv,inv⟩

theorem transfer_energy (p j : ℕ) (z : Banks N × Feed) :
    feedEnergy (gapEnergy N p j) (transfer p j z).2 = feedEnergy (gapEnergy N p j) z.2 :=
  gate_energy _ _ (drive N p j) _ (service_heat _ _ _) z

/-- Each interaction has its own initially unexcited store. -/
def runBanks (p : ℕ) (x : Tape N) : ℕ → Banks N
  | 0 => (x,fun _ => false)
  | j+1 => (transfer p j (runBanks p x j,drive N p j,false)).1

@[simp] theorem transfer_apply (p j : ℕ) (z : Banks N × Feed) :
    transfer p j z = gate (pending N p (j+1)) (pending N p j) (drive N p j) z := rfl

theorem runBanks_eq (p : ℕ) (x : Tape N) (j : ℕ) :
    runBanks p x j = banksAt (pending N p j) x := by
  induction j with
  | zero =>
    apply Prod.ext <;> funext i <;> simp [runBanks,banksAt,pending,keep,i.isLt]
  | succ j ih =>
    rw [runBanks,ih]
    have le : pending N p (j+1) ≤ pending N p j := by
      rw [pending]
      exact Nat.sub_le _ _
    simp [gate,exchange_step le]

theorem transfer_step (p j : ℕ) (x : Tape N) :
    transfer p j (runBanks p x j,drive N p j,false) =
      (runBanks p x (j+1),0,true) := by
  rw [runBanks]
  simp [gate]

theorem visible_law (p j : ℕ) (q : ProbDist (Packet N)) :
    pushDist (fun z => (runBanks p (pack z) j).1) q = tapeLaw p q j := by
  unfold tapeLaw
  rw [pushDist_pushDist]
  simp only [runBanks_eq,banksAt,Function.comp_def]

theorem transfer_complete (p : ℕ) (room : N+1 ≤ p * slots) (z : Packet N) :
    runBanks p (pack z) p = ((fun _ => false),pack z) ∧
    (∑ j ∈ Finset.range p, gapEnergy (N+1) p j) = price center * (N+1 : ℕ) := by
  have done : pending (N+1) p p = 0 := by
    rw [pending_eq,min_self,Nat.sub_eq_zero_of_le room]
  constructor
  · rw [runBanks_eq,done]
    apply Prod.ext <;> funext i <;> simp [banksAt,keep]
  · have eq (j : ℕ) : gapEnergy (N+1) p j =
        firstEnergy (serve (pending (N+1) p j) (tap p j)).2 :=
      (service_heat _ _ _).symm
    simp only [eq,firstEnergy]
    rw [prefix_cost,done,Nat.sub_zero,cycle_price center]

#print axioms transfer_energy
#print axioms runBanks_eq
#print axioms transfer_step
#print axioms visible_law
#print axioms transfer_complete
namespace Recycling
open WriteFluctuation
variable {w p L : ℕ}

/-- A level j stores j tapes. There are L+1 levels, numbered 0 to L. -/
abbrev Bath (w L : ℕ) := Σ j : Fin (L+1), Fin j.val → Tape w
abbrev State (w p L : ℕ) := Tape w × Tape p × Bath w L
abbrev PairIndex (w L : ℕ) := Σ j : Fin L, Tape w × (Fin j.val → Tape w)

def level (b : Bath w L) := price center * w * b.1.val

def pair (p : ℕ) (u : PairIndex w L × Bool) : State w p L :=
  let j := u.1.1
  let x := u.1.2.1
  let y := u.1.2.2
  if u.2 then (fun _ => false,fun _ => false,⟨j.succ,Fin.cons x y⟩)
  else (x,fun _ => true,⟨j.castSucc,y⟩)

theorem pair_inj (hp : 0 < p) : Function.Injective (pair (w := w) (L := L) p) := by
  rintro ⟨⟨i,x,y⟩,a⟩ ⟨⟨j,z,t⟩,b⟩ eq
  have ab := congrFun (congrArg (fun u => u.2.1) eq) ⟨0,hp⟩
  have ij := congrArg (fun u => u.2.2.1.val) eq
  cases a <;> cases b <;> simp [pair] at ab ij
  · have e : i = j := Fin.ext ij
    subst j
    simp [pair] at eq
    obtain ⟨rfl,rfl⟩ := eq
    rfl
  · have e : i = j := Fin.ext ij
    subst j
    simp [pair] at eq
    obtain ⟨rfl,rfl⟩ := eq
    rfl

def flipSide (w L : ℕ) : Equiv.Perm (PairIndex w L × Bool) :=
  (Equiv.refl _).prodCongr (Equiv.swap false true)

open scoped Classical in
def recycle (hp : 0 < p) : Equiv.Perm (State w p L) :=
  (flipSide w L).extendDomain (Equiv.ofInjective _ (pair_inj hp))

theorem recycle_pair (hp : 0 < p) (u : PairIndex w L × Bool) :
    recycle hp (pair p u) = pair p (flipSide w L u) := by
  classical
  exact Equiv.Perm.extendDomain_apply_image (flipSide w L)
    (Equiv.ofInjective _ (pair_inj hp)) u


theorem recycle_else (hp : 0 < p) (x : State w p L) (h : x ∉ Set.range (pair p)) :
    recycle hp x = x := by
  classical
  exact Equiv.Perm.extendDomain_apply_not_subtype (flipSide w L)
    (Equiv.ofInjective _ (pair_inj hp)) h

def energy (g : Fin p → ℝ) (x : State w p L) :=
  (∑ i, if x.2.1 i then g i else 0) + level x.2.2

theorem conserve (hp : 0 < p) (g : Fin p → ℝ) (budget : ∑ i, g i = price center * w)
    (x : State w p L) : energy g (recycle hp x) = energy g x := by
  by_cases h : x ∈ Set.range (pair p)
  · obtain ⟨⟨⟨j,u,v⟩,b⟩,rfl⟩ := h
    rw [recycle_pair]
    cases b <;> simp [flipSide,pair,energy,level,budget] <;> ring
  · rw [recycle_else hp x h]

def start (p : ℕ) (x : Tape w) (b : Bath w L) : State w p L := (x,fun _ => true,b)

theorem succeeds (hp : 0 < p) (x : Tape w) (b : Bath w L) (h : b.1.val < L) :
    let y := recycle hp (start p x b)
    y.1 = (fun _ => false) ∧ y.2.1 = (fun _ => false) ∧
      level y.2.2 = level b + price center * w := by
  obtain ⟨⟨j,hj⟩,v⟩ := b
  let a : PairIndex w L := ⟨⟨j,h⟩,x,v⟩
  have eq : start p x (L := L) ⟨⟨j,hj⟩,v⟩ = pair p (a,false) := rfl
  rw [eq,recycle_pair]
  simp [a,flipSide,pair,level]
  ring

theorem top (hp : 0 < p) (x : Tape w) (b : Bath w L) (h : b.1.val = L) :
    recycle hp (start p x b) = start p x b := by
  apply recycle_else
  rintro ⟨⟨⟨j,u,v⟩,a⟩,eq⟩
  have f := congrFun (congrArg (fun z => z.2.1) eq) ⟨0,hp⟩
  have e := congrArg (fun z => z.2.2.1.val) eq
  cases a <;> simp [start,pair] at f e
  omega

instance : Nonempty (Bath w L) := ⟨⟨0,fun _ _ => false⟩⟩

theorem mass (j : Fin (L+1)) :
    ∑ y : Fin j.val → Tape w, boltzmann center.bath level (⟨j,y⟩ : Bath w L) = 1 := by
  have e : -(price center * w * j.val) / center.bath.kT =
      -(j.val * (w * Real.log 2)) := by
    unfold price
    have := center.bath.kT_pos
    field_simp
  simp [boltzmann,level,e,Real.exp_neg,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ) < 2),Tape]

theorem partition_size (w L : ℕ) :
    partition center.bath (level (w := w) (L := L)) = (L+1 : ℕ) := by
  rw [partition,Fintype.sum_sigma]
  simp only [mass,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]

theorem failure_mass (hp : 0 < p) (x : Tape w) (L : ℕ) :
    (∑ b : Bath w L, if (recycle hp (start p x b)).2.1 = (fun _ => false)
      then 0 else (gibbs center.bath level).prob b) = 1 / (L+1 : ℕ) := by
  classical
  rw [Fintype.sum_sigma]
  rw [Finset.sum_eq_single (Fin.last L)]
  · have ne : (fun _ : Fin p => true) ≠ (fun _ => false) :=
      fun h => by simpa using congrFun h ⟨0,hp⟩
    have fail (v : Fin (Fin.last L).val → Tape w) :
        (recycle hp (start p x (⟨Fin.last L,v⟩ : Bath w L))).2.1 ≠ (fun _ => false) := by
      rw [top hp x _ rfl]; exact ne
    simp only [fail,↓reduceIte,gibbs,partition_size,← Finset.sum_div,mass]
  · intro j _ hj
    have lt : j.val < L := by
      by_contra! h
      exact hj (Fin.ext (by simp; omega))
    apply Finset.sum_eq_zero
    intro v _
    rw [(succeeds hp x (⟨j,v⟩ : Bath w L) lt).2.1]
    simp
  · simp

/-- The gate uses precisely the array of energy gaps from the pulse
receiver. On successful recycling its visible bank stays blank, its
second bank and stores return to blank, and the bath gains the deposit.
The bath itself is consumed as a resource. -/
theorem receiver_recycling (hp : 0 < p) (room : N+1 ≤ p * slots)
    (z : Packet N) (b : Bath (N+1) L) :
    let banks := runBanks p (pack z) p
    let g : Fin p → ℝ := fun i => gapEnergy (N+1) p i.val
    let y := recycle hp (start p banks.2 b)
    banks.1 = (fun _ => false) ∧
    (∀ x : State (N+1) p L, energy g (recycle hp x) = energy g x) ∧
    (b.1.val < L → y.1 = (fun _ => false) ∧ y.2.1 = (fun _ => false) ∧
      level y.2.2 = level b + ∑ i, g i) ∧
    (b.1.val = L → y = start p (pack z) b) := by
  intro banks g y
  obtain ⟨eq,paid⟩ := transfer_complete p room z
  have total : ∑ i, g i = price center * (N+1 : ℕ) :=
    (Fin.sum_univ_eq_sum_range (gapEnergy (N+1) p) p).trans paid
  refine ⟨congrArg Prod.fst eq,conserve hp g total,?_,?_⟩
  · rw [total]
    exact succeeds hp banks.2 b
  · intro h
    unfold y banks
    rw [eq]
    exact top hp (pack z) b h

#print axioms recycle_pair
#print axioms conserve
#print axioms succeeds
#print axioms top
#print axioms mass
#print axioms partition_size
#print axioms failure_mass
#print axioms receiver_recycling
section Reuse

/-- Each new request brings a charged store array. Only the reservoir
persists. Stop at the first failed return of either bank or stores. -/
def reuse (U : Equiv.Perm (State w p L)) : List (Tape w) → Bath w L → Option (Bath w L)
  | [], b => some b
  | x :: xs, b =>
    let y := U (start p x b)
    if y.1 = (fun _ => false) ∧ y.2.1 = (fun _ => false) then reuse U xs y.2.2 else none

theorem advance (hp : 0 < p) (x : Tape w) (b : Bath w L) (h : b.1.val < L) :
    (recycle hp (start p x b)).2.2.1.val = b.1.val + 1 := by
  obtain ⟨⟨j,hj⟩,v⟩ := b
  let a : PairIndex w L := ⟨⟨j,h⟩,x,v⟩
  have eq : start p x (L := L) ⟨⟨j,hj⟩,v⟩ = pair p (a,false) := rfl
  rw [eq,recycle_pair]
  simp [a,flipSide,pair]

theorem reuse_iff (hp : 0 < p) (xs : List (Tape w)) (b : Bath w L) :
    (reuse (recycle hp) xs b).isSome = true ↔ b.1.val + xs.length ≤ L := by
  induction xs generalizing b with
  | nil => simp [reuse,Nat.le_of_lt_succ b.1.isLt]
  | cons x xs ih =>
    by_cases h : b.1.val < L
    · obtain ⟨a,c,_⟩ := succeeds hp x b h
      simp only [reuse,a,c,and_self,↓reduceIte,ih,advance hp x b h,List.length_cons]
      omega
    · have eq : b.1.val = L := by omega
      have ne : (fun _ : Fin p => true) ≠ (fun _ => false) :=
        fun e => by simpa using congrFun e ⟨0,hp⟩
      rw [reuse,top hp x b eq]
      simp [start,ne,eq]

theorem necessary (hw : 0 < w) (g : Fin p → ℝ) (budget : ∑ i, g i = price center * w)
    (U : Equiv.Perm (State w p L)) (conserves : ∀ s, energy g (U s) = energy g s)
    (xs : List (Tape w)) (b : Bath w L) (ok : (reuse U xs b).isSome = true) :
    b.1.val + xs.length ≤ L := by
  induction xs generalizing b with
  | nil => simpa using Nat.le_of_lt_succ b.1.isLt
  | cons x xs ih =>
    simp only [reuse] at ok
    split at ok
    next h =>
      have eq := conserves (start p x b)
      unfold energy at eq
      rw [h.2] at eq
      simp [start,budget] at eq
      have step : (U (start p x b)).2.2.1.val = b.1.val + 1 := by
        have pos := mul_pos (price_pos center) (Nat.cast_pos.mpr hw)
        apply Nat.cast_injective (R := ℝ)
        apply mul_left_cancel₀ pos.ne'
        rw [Nat.cast_add,Nat.cast_one,mul_add,mul_one,add_comm (G := ℝ)]
        exact eq
      specialize ih _ ok
      rw [step] at ih
      rw [List.length_cons]
      omega
    next => contradiction

def chance (U : Equiv.Perm (State w p L)) (xs : List (Tape w)) :=
  ∑ b : Bath w L, if (reuse U xs b).isSome then (gibbs center.bath level).prob b else 0

theorem survival (hp : 0 < p) (xs : List (Tape w)) (L : ℕ) :
    chance (L := L) (recycle hp) xs = ((L+1-xs.length : ℕ) : ℝ) / (L+1 : ℕ) := by
  rw [chance,Fintype.sum_sigma]
  have term (j : Fin (L+1)) :
      (∑ y : Fin j.val → Tape w, if (reuse (recycle hp) xs (⟨j,y⟩ : Bath w L)).isSome
        then (gibbs center.bath level).prob (⟨j,y⟩ : Bath w L) else 0) =
      if j.val < L+1-xs.length then (1:ℝ) / (L+1 : ℕ) else 0 := by
    simp only [reuse_iff,gibbs,partition_size]
    by_cases h : j.val + xs.length ≤ L
    · simp [h,show j.val < L+1-xs.length by omega,← Finset.sum_div,mass]
    · simp [h,show ¬ j.val < L+1-xs.length by omega]
  simp_rw [term]
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < L+1-xs.length then 1 / ((L+1:ℕ):ℝ) else 0)]
  have cut : (Finset.range (L+1)).filter (fun j => j < L+1-xs.length) = Finset.range (L+1-xs.length) := by
    ext; simp; omega
  rw [← Finset.sum_filter,cut,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one_div]

theorem optimal (hp : 0 < p) (hw : 0 < w) (g : Fin p → ℝ)
    (budget : ∑ i, g i = price center * w) (U : Equiv.Perm (State w p L))
    (conserves : ∀ s, energy g (U s) = energy g s) (xs : List (Tape w)) :
    chance U xs ≤ chance (L := L) (recycle hp) xs := by
  apply Finset.sum_le_sum
  intro b _
  by_cases h : (reuse U xs b).isSome = true
  · have ok := (reuse_iff hp xs b).mpr (necessary hw g budget U conserves xs b h)
    simp [h,ok]
  · rw [ite_eq_right h]
    apply ite_nonneg
    · exact (gibbs center.bath level).nonneg b
    · exact le_rfl

/-- At fixed run length the final reservoir determines every prior
payload and its own initial state on successful trajectories. -/
theorem history (U : Equiv.Perm (State w p L)) (xs ys : List (Tape w))
    (same : xs.length = ys.length) (b c final : Bath w L)
    (hx : reuse U xs b = some final) (hy : reuse U ys c = some final) :
    xs = ys ∧ b = c := by
  induction xs generalizing ys b c with
  | nil =>
    cases ys with
    | nil => simp [reuse] at hx hy; exact ⟨rfl,hx.trans hy.symm⟩
    | cons => simp at same
  | cons x xs ih =>
    cases ys with
    | nil => simp at same
    | cons y ys =>
      simp only [reuse] at hx hy
      split at hx
      next a =>
        split at hy
        next d =>
          obtain ⟨tail,last⟩ := ih ys (by simpa using same) _ _ hx hy
          have eq := U.injective (Prod.ext (a.1.trans d.1.symm)
            (Prod.ext (a.2.trans d.2.symm) last))
          exact ⟨congrArg₂ List.cons (congrArg Prod.fst eq) tail,
            congrArg (fun z => z.2.2) eq⟩
        next => contradiction
      next => contradiction

/-- The gap array here comes from the actual receiver. The bound
allows any fixed conserving permutation on these same states. -/
theorem receiver_survival (hp : 0 < p) (room : N+1 ≤ p * slots)
    (requests : List (Packet N)) (L : ℕ) :
    let xs := requests.map (fun z => (runBanks p (pack z) p).2)
    let g : Fin p → ℝ := fun i => gapEnergy (N+1) p i.val
    let best := ((L+1-requests.length : ℕ) : ℝ) / (L+1 : ℕ)
    chance (L := L) (recycle hp) xs = best ∧
    ∀ U : Equiv.Perm (State (N+1) p L), (∀ s, energy g (U s) = energy g s) →
      chance U xs ≤ best := by
  intro xs g best
  have eq : chance (L := L) (recycle hp) xs = best := by
    rw [survival]
    simp [xs,best]
  have budget : ∑ i, g i = price center * (N+1 : ℕ) :=
    (Fin.sum_univ_eq_sum_range (gapEnergy (N+1) p) p).trans
      (transfer_complete p room (⟨0,fun _ => false⟩ : Packet N)).2
  exact ⟨eq,fun U h => (optimal hp (Nat.succ_pos N) g budget U h xs).trans_eq eq⟩

#print axioms advance
#print axioms reuse_iff
#print axioms necessary
#print axioms survival
#print axioms optimal
#print axioms history
#print axioms receiver_survival
section Delimiter

def marked (xs : List (Packet N)) : List (Tape (N+1)) :=
  (codec N) none :: xs.map pack

/-- Apply the inverse to the blank bank and discharged store array.
The inverse must restore the charged array before a step is accepted.
Fuel is bounded by the bath depth, independent of the run length. -/
def rewind (U : Equiv.Perm (State (N+1) p L)) :
    ℕ → Bath (N+1) L → Option (List (Packet N) × Bath (N+1) L)
  | 0, _ => none
  | fuel+1, b =>
    let y := U.symm ((fun _ => false),(fun _ => false),b)
    if y.2.1 = (fun _ => true) then
      match (codec N).symm y.1 with
      | none => some ([],y.2.2)
      | some x => (rewind U fuel y.2.2).map (fun r => (r.1 ++ [x],r.2))
    else none

theorem undo_last (U : Equiv.Perm (State w p L)) (xs : List (Tape w))
    (x : Tape w) (b f : Bath w L) (ok : reuse U (xs ++ [x]) b = some f) :
    ∃ c, reuse U xs b = some c ∧
      U.symm ((fun _ => false),(fun _ => false),f) = start p x c := by
  induction xs generalizing b with
  | nil =>
    simp only [List.nil_append,reuse] at ok
    split at ok
    next h =>
      refine ⟨b,rfl,?_⟩
      apply U.injective
      rw [U.apply_symm_apply]
      exact Prod.ext h.1.symm (Prod.ext h.2.symm (Option.some.inj ok).symm)
    next => contradiction
  | cons a xs ih =>
    simp only [List.cons_append,reuse] at ok ⊢
    split at ok
    next h =>
      rw [ite_eq_left h]
      exact ih _ ok
    next => contradiction

theorem restore (U : Equiv.Perm (State (N+1) p L)) (xs : List (Packet N))
    (b f : Bath (N+1) L) (ok : reuse U (marked xs) b = some f)
    (fuel : ℕ) (room : xs.length < fuel) :
    rewind U fuel f = some (xs,b) := by
  induction xs using List.reverseRecOn generalizing f fuel with
  | nil =>
    obtain ⟨c,hc,back⟩ := undo_last U [] (codec N none) b f ok
    change some b = some c at hc
    obtain rfl := Option.some.inj hc
    cases fuel with
    | zero => omega
    | succ k => simp [rewind,back,start]
  | append_singleton xs x ih =>
    have eq : marked (xs ++ [x]) = marked xs ++ [codec N (some x)] := by
      simp only [marked,List.map_append,List.map_cons,List.map_nil,List.cons_append]
      rfl
    rw [eq] at ok
    obtain ⟨c,hc,back⟩ := undo_last U _ _ _ _ ok
    cases fuel with
    | zero => omega
    | succ k =>
      have lt : xs.length < k := by simp at room; omega
      simp [rewind,back,start,ih c hc k lt]

theorem restore_unknown (hp : 0 < p) (xs : List (Packet N))
    (b f : Bath (N+1) L) (ok : reuse (recycle hp) (marked xs) b = some f) :
    rewind (recycle hp) L f = some (xs,b) := by
  have room := (reuse_iff hp (marked xs) b).mp (by rw [ok]; rfl)
  simp [marked] at room
  exact restore _ xs b f ok L (by omega)

theorem marked_chance (hp : 0 < p) (xs : List (Packet N)) (L : ℕ) :
    chance (L := L) (recycle hp) (marked xs) = ((L-xs.length : ℕ) : ℝ) / (L+1 : ℕ) := by
  rw [survival]
  simp [marked]

/-- Without framing, an arbitrary final bath is itself a possible
initial bath for the empty run. -/
theorem unmarked_ambiguous (hp : 0 < p) (hL : 0 < L) (x : Packet N) :
    ¬ ∃ decode : Bath (N+1) L → List (Packet N),
      ∀ xs b f, reuse (recycle hp) (xs.map pack) b = some f → decode f = xs := by
  rintro ⟨decode,ok⟩
  let b : Bath (N+1) L := ⟨0,fun _ _ => false⟩
  have fits := (reuse_iff hp [pack x] b).mpr (by simp [b]; omega)
  obtain ⟨f,h⟩ := Option.isSome_iff_exists.mp fits
  have empty := ok [] f f rfl
  have one := ok [x] b f h
  simp [empty] at one

theorem deposit (hp : 0 < p) (xs : List (Tape w)) (b f : Bath w L)
    (ok : reuse (recycle hp) xs b = some f) :
    level f = level b + xs.length * (price center * w) := by
  induction xs generalizing b with
  | nil =>
    simp [reuse] at ok
    simp [ok]
  | cons x xs ih =>
    have fits := (reuse_iff hp (x :: xs) b).mp (by rw [ok]; rfl)
    rw [List.length_cons] at fits
    obtain ⟨a,c,gain⟩ := succeeds hp x b (by omega)
    simp only [reuse,a,c,and_self,↓reduceIte] at ok
    rw [ih _ ok,gain,List.length_cons,Nat.cast_add,Nat.cast_one]
    ring

theorem marked_cost (hp : 0 < p) (xs : List (Packet N)) (b f : Bath (N+1) L)
    (ok : reuse (recycle hp) (marked xs) b = some f) :
    level f - level b = (xs.length + 1 : ℕ) * price center * (N+1 : ℕ) := by
  rw [deposit hp _ _ _ ok]
  simp [marked,mul_assoc]

/-- The marker passes through exactly the same receiver as a payload.
Restoration requires the stored information to be returned to the
outside along with the recharged store arrays. -/
theorem framed_receiver (hp : 0 < p) (room : N+1 ≤ p * slots)
    (xs : List (Packet N)) (b f : Bath (N+1) L)
    (ok : reuse (recycle hp)
      ((none :: xs.map some).map fun z => (runBanks p (codec N z) p).2) b = some f) :
    rewind (recycle hp) L f = some (xs,b) ∧
    level f - level b = (xs.length + 1 : ℕ) * ∑ i ∈ Finset.range p, gapEnergy (N+1) p i := by
  have done : pending (N+1) p p = 0 := by
    rw [pending_eq,min_self,Nat.sub_eq_zero_of_le room]
  have send (z : Option (Packet N)) : (runBanks p (codec N z) p).2 = codec N z := by
    rw [runBanks_eq,done]
    funext i
    simp [banksAt]
  have eq : ((none :: xs.map some).map fun z => (runBanks p (codec N z) p).2) = marked xs := by
    simp only [send,List.map_cons,List.map_map]
    rfl
  rw [eq] at ok
  refine ⟨restore_unknown hp xs b f ok,?_⟩
  rw [marked_cost hp xs b f ok,
    (transfer_complete p room (⟨0,fun _ => false⟩ : Packet N)).2,mul_assoc]

#print axioms undo_last
#print axioms restore
#print axioms restore_unknown
#print axioms marked_chance
#print axioms unmarked_ambiguous
#print axioms deposit
#print axioms marked_cost
#print axioms framed_receiver
section TwoBaths
variable {D : ℕ}

abbrev Coupled (N L D : ℕ) := Bath (N+1) L × Bath (N+1) D

def combined (z : Coupled N L D) := level z.1 + level z.2

/-- Move a whole marked history. The left input and right output
each encode both the history and the corresponding prior bath. -/
def Moves (hp : 0 < p) (a b : Coupled N L D) : Prop :=
  ∃ xs : List (Packet N),
    reuse (recycle hp) (marked xs) b.1 = some a.1 ∧
    reuse (recycle hp) (marked xs) a.2 = some b.2

theorem moves_right {hp : 0 < p} {a b c : Coupled N L D}
    (h : Moves hp a b) (k : Moves hp a c) : b = c := by
  obtain ⟨xs,src,dst⟩ := h
  obtain ⟨ys,src',dst'⟩ := k
  have eq := Option.some.inj ((restore_unknown hp xs _ _ src).symm.trans
    (restore_unknown hp ys _ _ src'))
  obtain rfl := congrArg Prod.fst eq
  exact Prod.ext (congrArg Prod.snd eq) (Option.some.inj (dst.symm.trans dst'))

theorem moves_left {hp : 0 < p} {a b c : Coupled N L D}
    (h : Moves hp b a) (k : Moves hp c a) : b = c := by
  have rev {x y : Coupled N L D} : Moves hp x y → Moves hp y.swap x.swap := by
    rintro ⟨xs,src,dst⟩
    exact ⟨xs,dst,src⟩
  exact Prod.swap_injective (moves_right (rev h) (rev k))

theorem moves_energy {hp : 0 < p} {a b : Coupled N L D} (h : Moves hp a b) :
    combined b = combined a := by
  obtain ⟨xs,src,dst⟩ := h
  unfold combined
  linarith [marked_cost hp xs _ _ src,marked_cost hp xs _ _ dst]

/-- One permutation for all histories, all lengths and all admissible
seeds. Its unconstrained transitions only need to conserve energy. -/
theorem transport_exists (hp : 0 < p) (N L D : ℕ) :
    ∃ U : Equiv.Perm (Coupled N L D), (∀ z, combined (U z) = combined z) ∧
      ∀ a b, Moves hp a b → U a = b := by
  let I := {z : Coupled N L D × Coupled N L D // Moves hp z.1 z.2}
  let src : I → Coupled N L D := fun z => z.val.1
  let dst : I → Coupled N L D := fun z => z.val.2
  have hi : Function.Injective src := by
    rintro ⟨⟨a,b⟩,h⟩ ⟨⟨c,d⟩,k⟩ eq
    change a = c at eq
    subst c
    exact Subtype.ext (Prod.ext rfl (moves_right h k))
  have ho : Function.Injective dst := by
    rintro ⟨⟨a,b⟩,h⟩ ⟨⟨c,d⟩,k⟩ eq
    change b = d at eq
    subst d
    exact Subtype.ext (Prod.ext (moves_left h k) rfl)
  obtain ⟨U,cons,ok⟩ := extend_energy combined src dst hi ho (fun i => moves_energy i.property)
  exact ⟨U,cons,fun a b h => ok ⟨(a,b),h⟩⟩

theorem sink_required (hp : 0 < p) (xs : List (Packet N))
    {b f : Bath (N+1) L} (ok : reuse (recycle hp) (marked xs) b = some f)
    (U : Equiv.Perm (Coupled N L D)) (cons : ∀ z, combined (U z) = combined z)
    (s : Bath (N+1) D) (back : (U (f,s)).1 = b) :
    s.1.val + (marked xs).length ≤ D := by
  let t := (U (f,s)).2
  have bal : level b + level t = level f + level s := by
    have e := cons (f,s)
    unfold combined at e
    rw [back] at e
    exact e
  rw [deposit hp _ _ _ ok] at bal
  have pos := mul_pos (price_pos center) (Nat.cast_pos.mpr (Nat.succ_pos N))
  have eq : s.1.val + (marked xs).length = t.1.val := by
    apply Nat.cast_injective (R := ℝ)
    apply mul_left_cancel₀ pos.ne'
    rw [Nat.cast_add,mul_add]
    unfold level at bal
    linarith
  rw [eq]
  exact Nat.le_of_lt_succ t.1.isLt

def restorationChance (U : Equiv.Perm (Coupled N L D)) (f b : Bath (N+1) L) :=
  ∑ s : Bath (N+1) D, if (U (f,s)).1 = b then (gibbs center.bath level).prob s else 0

theorem sink_bound (hp : 0 < p) (xs : List (Packet N))
    {b f : Bath (N+1) L} (ok : reuse (recycle hp) (marked xs) b = some f)
    (U : Equiv.Perm (Coupled N L D)) (cons : ∀ z, combined (U z) = combined z) :
    restorationChance U f b ≤ ((D-xs.length : ℕ) : ℝ) / (D+1 : ℕ) := by
  rw [← marked_chance hp xs D]
  apply Finset.sum_le_sum
  intro s _
  by_cases h : (U (f,s)).1 = b
  · have fits := (reuse_iff hp (marked xs) s).mpr (sink_required hp xs ok U cons s h)
    simp [h,fits]
  · rw [ite_eq_right h]
    apply ite_nonneg
    · exact (gibbs center.bath level).nonneg s
    · exact le_rfl

theorem exact_restoration (hp : 0 < p) (N L D : ℕ) :
    ∃ U : Equiv.Perm (Coupled N L D), (∀ z, combined (U z) = combined z) ∧
      ∀ (xs : List (Packet N)) (b f : Bath (N+1) L),
      reuse (recycle hp) (marked xs) b = some f →
      (∀ s : Bath (N+1) D, (U (f,s)).1 = b ↔ s.1.val + (marked xs).length ≤ D) ∧
      (∀ s : Bath (N+1) D, (U (f,s)).1 = b →
        rewind (recycle hp) D (U (f,s)).2 = some (xs,s)) ∧
      restorationChance U f b = ((D-xs.length : ℕ) : ℝ) / (D+1 : ℕ) := by
  obtain ⟨U,cons,move⟩ := transport_exists hp N L D
  refine ⟨U,cons,?_⟩
  intro xs b f ok
  have send (s : Bath (N+1) D) (h : s.1.val + (marked xs).length ≤ D) :
      ∃ t, U (f,s) = (b,t) ∧ reuse (recycle hp) (marked xs) s = some t := by
    obtain ⟨t,ht⟩ := Option.isSome_iff_exists.mp ((reuse_iff hp _ _).mpr h)
    exact ⟨t,move (f,s) (b,t) ⟨xs,ok,ht⟩,ht⟩
  have iffBack (s : Bath (N+1) D) :
      (U (f,s)).1 = b ↔ s.1.val + (marked xs).length ≤ D := by
    refine ⟨sink_required hp xs ok U cons s,?_⟩
    intro h
    obtain ⟨t,e,_⟩ := send s h
    exact congrArg Prod.fst e
  refine ⟨iffBack,?_,?_⟩
  · intro s h
    obtain ⟨t,e,ht⟩ := send s ((iffBack s).mp h)
    rw [e]
    exact restore_unknown hp xs _ _ ht
  · rw [← marked_chance hp xs D]
    simp only [restorationChance,chance,iffBack,reuse_iff]

#print axioms moves_right
#print axioms moves_left
#print axioms moves_energy
#print axioms transport_exists
#print axioms sink_required
#print axioms sink_bound
#print axioms exact_restoration
end TwoBaths
section Accounting
open GibbsClausius

/-- At most L payloads, with one additional marker. -/
abbrev Logs (N L : ℕ) := Σ j : Fin (L+1), Fin j.val → Packet N

def charge (z : Logs N L) := (z.1.val + 1 : ℕ) * price center * (N+1 : ℕ)

theorem log_partition (N L : ℕ) :
    partition center.bath (charge (N := N) (L := L)) < 1 := by
  let d : ℝ := 2^(N+1)
  have dp : 0 < d := by unfold d; positivity
  have large : 1 < d := one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero _)
  let a := (d-1)/d
  have ap : 0 < a := div_pos (by linarith) dp
  have card : (Fintype.card (Packet N) : ℝ) = d-1 := by
    apply eq_sub_of_add_eq
    unfold d
    exact_mod_cast packet_size N
  have term (j : Fin (L+1)) :
      (∑ y : Fin j.val → Packet N, boltzmann center.bath charge (⟨j,y⟩ : Logs N L)) =
      a ^ j.val * (1-a) := by
    have e : -((↑(j.val+1 : ℕ) : ℝ) * price center * (↑(N+1 : ℕ) : ℝ)) / center.bath.kT =
        -((↑(j.val+1 : ℕ) : ℝ) * ((↑(N+1 : ℕ) : ℝ) * Real.log 2)) := by
      unfold price
      have := center.bath.kT_pos
      field_simp
    simp only [boltzmann,charge,e,Real.exp_neg,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ) < 2),
      Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,card]
    change (d-1)^j.val * (d^(j.val+1))⁻¹ = _
    unfold a
    rw [pow_succ,div_pow]
    field_simp
    ring
  rw [partition,Fintype.sum_sigma]
  simp_rw [term]
  rw [Fin.sum_univ_eq_sum_range (fun j => a^j * (1-a)),← Finset.sum_mul]
  nlinarith [geom_sum_mul a (L+1),pow_pos ap (L+1)]

theorem charge_bound (q : ProbDist (Logs N L)) :
    center.bath.kT * shannonEntropy q < stateEnergy q charge := by
  let : Nonempty (Logs N L) := ⟨⟨0,fun _ => ⟨0,fun _ => false⟩⟩⟩
  have le := kl_gibbs_nonneg (bath := center.bath) q charge
  rw [klDiv_gibbs] at le
  have neg := Real.log_neg (partition_pos center.bath _) (log_partition N L)
  rw [mul_comm,← lt_div_iff₀ center.bath.kT_pos]
  linarith

abbrev Trial (N L : ℕ) := Logs N L × Bath (N+1) L

def ending (hp : 0 < p) (x : Trial N L) :=
  reuse (recycle hp) (marked (List.ofFn x.1.2)) x.2

def filled (hp : 0 < p) (x : Trial N L) := (ending hp x).getD x.2

variable (hp : 0 < p) (q : ProbDist (Trial N L))
    (ok : ∀ x, 0 < q.prob x → (ending hp x).isSome = true)

include ok in
theorem filled_entropy : shannonEntropy (pushDist (filled hp) q) = shannonEntropy q := by
  apply (shannonEntropy_push_eq_iff_injOn _ _).mpr
  have inv (x : Trial N L) (hx : 0 < q.prob x) :
      rewind (recycle hp) L (filled hp x) = some (List.ofFn x.1.2,x.2) := by
    obtain ⟨f,h⟩ := Option.isSome_iff_exists.mp (ok x hx)
    unfold filled
    rw [h]
    exact restore_unknown hp _ _ _ h
  rintro ⟨⟨j,u⟩,b⟩ hx ⟨⟨k,v⟩,c⟩ hy eq
  have e := (inv _ hx).symm.trans ((congrArg (rewind (recycle hp) L) eq).trans (inv _ hy))
  have same : List.ofFn u = List.ofFn v := congrArg Prod.fst (Option.some.inj e)
  have last : b = c := congrArg Prod.snd (Option.some.inj e)
  have jk : j = k := Fin.ext (by simpa using congrArg List.length same)
  subst k
  obtain rfl := List.ofFn_injective same
  rw [last]

include ok in
theorem mean_deposit :
    stateEnergy (pushDist (filled hp) q) level - stateEnergy (pushDist Prod.snd q) level =
      stateEnergy (pushDist Prod.fst q) charge := by
  unfold stateEnergy
  rw [sum_pushDist_mul,sum_pushDist_mul,sum_pushDist_mul,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rcases (q.nonneg x).eq_or_lt with h|h
  · simp [← h]
  obtain ⟨f,hf⟩ := Option.isSome_iff_exists.mp (ok x h)
  rw [← mul_sub]
  congr 1
  unfold filled
  rw [hf]
  simpa [charge] using (marked_cost hp (List.ofFn x.1.2) x.2 f hf)

variable {C : Type} [Fintype C] [DecidableEq C] (read : Logs N L → C)

def retainedLaw := pushDist (fun x : Trial N L => (read x.1,x.2)) q

def loss := center.bath.kT * (shannonEntropy q - shannonEntropy (retainedLaw q read))

theorem below_deposit : loss q read < stateEnergy (pushDist Prod.fst q) charge := by
  have le := shannonEntropy_push_le Prod.snd (retainedLaw q read)
  unfold retainedLaw at le
  rw [pushDist_pushDist] at le
  change shannonEntropy (pushDist Prod.snd q) ≤ _ at le
  have mi := FeedbackBound.mutualInfo_nonneg q
  unfold FeedbackBound.mutualInfo at mi
  have fst : pushDist Prod.fst q = fstMarginal q := ProbDist.ext (pushDist_fst_prob q)
  have snd : pushDist Prod.snd q = sndMarginal q := ProbDist.ext (pushDist_snd_prob q)
  rw [← fst,← snd] at mi
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ center.bath.kT_pos.le)
    (charge_bound (pushDist Prod.fst q))
  unfold retainedLaw
  linarith

include ok in
/-- Restore the initial bath law and keep only a summary of the
requests, including its correlations with that bath. The summary
register starts blank. The heat sink is a separate external bath. -/
theorem restore_budget (blank : C) (Q : ℝ) :
    (∃ proc : ThermodynamicProcess (Ω := C × Bath (N+1) L) center.bath,
      proc.initial = (ProbDist.pointMass blank).prod (pushDist (filled hp) q) ∧
      proc.final = retainedLaw q read ∧ proc.heat ≤ Q) ↔ loss q read ≤ Q := by
  have eq : loss q read = center.bath.kT *
      (shannonEntropy ((ProbDist.pointMass blank).prod (pushDist (filled hp) q)) -
        shannonEntropy (retainedLaw q read)) := by
    rw [shannonEntropy_prod,shannonEntropy_pointMass,zero_add,filled_entropy hp q ok]
    rfl
  rw [eq]
  constructor
  · rintro ⟨proc,h₁,h₂,paid⟩
    rw [← h₁,← h₂]
    exact (heat_ge_of_second_law proc).trans paid
  · intro paid
    exact ⟨⟨_,_,_,second_law_of_heat_ge_entropy_drop _ _ le_rfl⟩,rfl,rfl,paid⟩

theorem loss_zero :
    loss q read = 0 ↔ Set.InjOn (fun x : Trial N L => (read x.1,x.2)) {x | 0 < q.prob x} := by
  rw [loss,mul_eq_zero,or_iff_right center.bath.kT_pos.ne',sub_eq_zero,eq_comm,
    retainedLaw,shannonEntropy_push_eq_iff_injOn]

include ok in
/-- With degenerate summary energies the drop in mean reservoir energy
suffices to pay the external sink, even without extracting work. -/
theorem heat_only (blank : C) :
    ∃ proc : ThermodynamicProcess (Ω := C × Bath (N+1) L) center.bath,
      proc.initial = (ProbDist.pointMass blank).prod (pushDist (filled hp) q) ∧
      proc.final = retainedLaw q read ∧
      proc.heat = stateEnergy proc.initial (fun x => level x.2) -
        stateEnergy proc.final (fun x => level x.2) ∧ loss q read < proc.heat := by
  let src := (ProbDist.pointMass blank).prod (pushDist (filled hp) q)
  let dst := retainedLaw q read
  let Q := stateEnergy (pushDist Prod.fst q) charge
  have bound : loss q read < Q := below_deposit q read
  have enough : center.bath.kT * (shannonEntropy src - shannonEntropy dst) ≤ Q := by
    unfold src dst
    rw [shannonEntropy_prod,shannonEntropy_pointMass,zero_add,filled_entropy hp q ok]
    exact bound.le
  refine ⟨⟨src,dst,Q,second_law_of_heat_ge_entropy_drop _ _ enough⟩,rfl,rfl,?_,bound⟩
  have snd (r : ProbDist (C × Bath (N+1) L)) :
      stateEnergy r (fun x => level x.2) = stateEnergy (pushDist Prod.snd r) level :=
    (sum_pushDist_mul _ _ _).symm
  change Q = stateEnergy src _ - stateEnergy dst _
  rw [snd,snd]
  have source : pushDist Prod.snd src = pushDist (filled hp) q := by
    rw [second,sndMarginal_prod]
  have target : pushDist Prod.snd dst = pushDist Prod.snd q := by
    unfold dst retainedLaw
    rw [pushDist_pushDist]
    rfl
  rw [source,target,mean_deposit hp q ok]

#print axioms log_partition
#print axioms charge_bound
#print axioms filled_entropy
#print axioms mean_deposit
#print axioms below_deposit
#print axioms restore_budget
#print axioms loss_zero
#print axioms heat_only
end Accounting
end Delimiter
end Reuse
end Recycling
end JointTape
end LostHistory



/-- Allocate the entire schedule from measured samples. The second
output accounts for all unused energy at the central generator. -/
theorem receiver_schedule {count pulses : ℕ} (h : Schedule count pulses) :
    ∃ c : Fin pulses → Control,
      (∑ i, (c i).val) = count ∧
      let out := fun i : Fin pulses => (receiver (c i,tap pulses i.val)).2
      (∑ i, pickup (fun j => (out i j).1) nullVec4) =
        (cycleRun center.bath count).totalHeat ∧
      (∑ i, pickup (fun j => (out i j).2) nullVec4) =
        pulses * center.deltaQ nullVec4 - (cycleRun center.bath count).totalHeat := by
  obtain ⟨l,rfl,rfl,ok⟩ := h
  let c : Fin l.length → Control := fun i => ⟨l[i],ok _ (List.getElem_mem i.isLt)⟩
  have size : (∑ i, (c i).val) = l.sum := by
    change (∑ i, l.get i) = _
    rw [← List.sum_ofFn,List.ofFn_get]
  refine ⟨c,size,?_⟩
  intro out
  have paid : (∑ i, pickup (fun j => (out i j).1) nullVec4) =
      (cycleRun center.bath l.sum).totalHeat := by
    calc
      _ = ∑ i, (cycleRun center.bath (c i).val).totalHeat :=
        Finset.sum_congr rfl fun i _ => (exact_split (c i) i.isLt).1
      _ = _ := by simp only [cycle_price center,← Finset.mul_sum,← Nat.cast_sum,size]
  refine ⟨paid,?_⟩
  rw [eq_sub_iff_add_eq,add_comm,← paid,← Finset.sum_add_distrib]
  simpa using Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun (i : Fin l.length) _ => (exact_split (c i) i.isLt).2 nullVec4)

#print axioms receiver_schedule
end Train

theorem scale_required : 1 < factor := by
  by_contra! h
  have fit := (threshold (a := 1) one_pos).mpr h
  rw [one_smul] at fit
  exact normalized_obstruction 0 nullVec4 nullVec4_isNull (by norm_num [nullVec4,basisVec]) fit

#print axioms directional
#print axioms disk_lower
#print axioms normalized_bound
#print axioms normalized_capacity
#print axioms normalized_obstruction
#print axioms scale_required

theorem tests : FieldTest field (by decide) :=
  (field_registration field _).mpr SpineWitnessCurved.balance

set_option maxHeartbeats 1600000 in
/-- Use the same curved field for the exterior orbit and the central
horizon. The scale is selected to fit the original registrar. -/
def shared (ω : RootNineFourths.ExternalOmegaNineFourths) : SpinePremises :=
  { curvedWitness ω with
    horMeasurer := center
    horBalanced := (finite_balance center (by decide)).mpr (tests 0)
    horNull := factor • nullVec4
    hHorNull := exact_export.1
    hHorEta := rfl
    stepRun := cycleRun center.bath mM
    hErase := (copy_mutualInfoBits mM).le.trans (cycleRun_erasedBits center.bath mM).ge
    hExport := exact_export.2.le }

set_option maxHeartbeats 1600000 in
theorem shared_spec (ω : RootNineFourths.ExternalOmegaNineFourths) :
    (shared ω).horMeasurer = (shared ω).measurerField.measurer (0 : Geometry.Vec 2) ∧
    (shared ω).flowChannels = (curvedWitness ω).flowChannels ∧
    (shared ω).stepRun.totalHeat = (shared ω).horMeasurer.deltaQ (shared ω).horNull :=
  ⟨rfl,rfl,exact_export.2⟩

#print axioms rescale
#print axioms exact_export
#print axioms tests
#print axioms shared
#print axioms shared_spec

end SharedHorizon

end
end SpineCutBudget
