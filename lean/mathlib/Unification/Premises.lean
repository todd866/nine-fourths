import Unification.Hinge
import Unification.InfiniteWhole

/-!
# Capacity-forced registration

A write here is the loss of a distinction in the retained record. The thermal
claim uses the uniform history ensemble and the second-law field of
`Coherence.EncodingProcess`. The model keeps the output register in the carrier.

The rank comparison uses a restriction of the even Zeitlin family and a
separate calibration from algebraic counts to uniform input alphabets.
-/

namespace Unification.Premises

open Coherence Landauer InfiniteWhole
open Filter Topology

namespace P'

/-- A finite interior with a fixed tolerance class on its shadow. A stream
over the class is modelled by `Coherence.History`, with all words admitted. -/
structure Carrier (A B C : Type*) [Fintype A] [Fintype B] where
  partition : TolerancePartition A C
  shadowClass : C
  initial : B

/-- The perturbations allowed by the tolerance partition. -/
abbrev Carrier.Alphabet {A B C : Type*} [Fintype A] [Fintype B]
    (carrier : Carrier A B C) :=
  ToleranceClass carrier.partition carrier.shadowClass

/-- Every step policy with only the interior available for retaining distinctions
has a collision at overflow. Its final interior map can be arbitrary. In the
tolerance model this applies after the shadow returns to its class representative. -/
theorem forced {K B : Type*} [Fintype K] [Fintype B] {T : ℕ}
    (encode : History K T → B) (overflow : Fintype.card B < Fintype.card K ^ T) :
    ∃ x y, encode x = encode y ∧ x ≠ y := by
  have h := (coherence_overflow (result := fun h => ((), encode h))
    (fun _ => rfl) overflow).1
  obtain ⟨x, y, hxy, hne⟩ := Function.not_injective_iff.mp h
  exact ⟨x, y, congrArg Prod.snd hxy, hne⟩

/-- `Coherence.coherence_overflow_heat` with the Shannon bound on retained
entropy, expressed as a lower bound on the entropy deficit in bits. -/
theorem rate {K B : Type*} [Fintype K] [Fintype B] [Nonempty K]
    [DecidableEq K] [DecidableEq B] {T : ℕ} {bath : ThermalBath}
    {encode : History K T → B} (run : EncodingProcess bath encode)
    (overflow : Fintype.card B < Fintype.card K ^ T) :
    let fullBits := (T : ℝ) * Real.logb 2 (Fintype.card K : ℝ)
    let capacity := Real.logb 2 (Fintype.card B : ℝ)
    let erasedBits := fullBits - shannonEntropy (outputDistribution encode) / Real.log 2
    fullBits - capacity ≤ erasedBits ∧
      0 < bath.kT * Real.log 2 * (fullBits - capacity) ∧
      bath.kT * Real.log 2 * (fullBits - capacity) ≤ run.process.heat := by
  refine ⟨?_, coherence_overflow_heat run overflow⟩
  exact sub_le_sub_left (div_le_div_of_nonneg_right
    (shannonEntropy_le_log_card _) (Real.log_pos one_lt_two).le) _

/-- Limiting heat floor per step for a uniform alphabet of cardinality `k`. -/
noncomputable def heatRate (bath : ThermalBath) (k : ℕ) : ℝ :=
  bath.kT * Real.log 2 * Real.logb 2 (k : ℝ)

/-- The finite-window heat floor per step tends to the fixed-capacity-independent
rate. This limit concerns the lower bound on dissipated heat. -/
theorem rate_tendsto (bath : ThermalBath) (k b : ℕ) :
    Tendsto (fun T : ℕ => bath.kT * Real.log 2 *
      ((T : ℝ) * Real.logb 2 (k : ℝ) - Real.logb 2 (b : ℝ)) / T)
      atTop (𝓝 (heatRate bath k)) := by
  have h := (tendsto_const_nhds (x := heatRate bath k)).sub
    (tendsto_const_div_atTop_nhds_zero_nat (bath.kT * Real.log 2 * Real.logb 2 (b : ℝ)))
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with T hT
  have hn : (T : ℝ) ≠ 0 := by positivity
  unfold heatRate
  field_simp

/-- For every positive slack, each sufficiently long uniform-history run
dissipates more heat per step than the limiting floor minus that slack.
The alphabet has at least two symbols and the interior is fixed across windows. -/
theorem eventually_rate {K B : Type*} [Fintype K] [Fintype B] [Nonempty K]
    [DecidableEq K] [DecidableEq B] (bath : ThermalBath)
    (nontrivial : 1 < Fintype.card K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, ∀ (encode : History K T → B) (run : EncodingProcess bath encode),
      heatRate bath (Fintype.card K) - ε < run.process.heat / T := by
  have h := (rate_tendsto bath (Fintype.card K) (Fintype.card B)).eventually
    (lt_mem_nhds (sub_lt_self _ hε))
  filter_upwards [h, eventually_ge_atTop (Fintype.card B), eventually_gt_atTop (0 : ℕ)]
    with T hfloor hcap hT encode run
  have hoverflow : Fintype.card B < Fintype.card K ^ T :=
    hcap.trans_lt (Nat.lt_pow_self nontrivial)
  exact hfloor.trans_le (div_le_div_of_nonneg_right (rate run hoverflow).2.2 (by positivity))

end P'

section WholeLaw

variable {U V W : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W] {law : TrilinearLaw U V W}
  {Cell : Type*} {flow : Hinge.Flow Cell} {m : ℕ}

namespace H1'

/-- The embedded matrix product supplies the whole's border-rank lower bound.
`Hinge.H1_zeitlin` supplies `m ≥ 2`. The hinge's restriction concerns a real
commutator. The skew-Hermitian Zeitlin restriction into the ambient trilinear
law is a separate premise. -/
theorem borderRank_ge (whole : Hinge.H1_zeitlin m flow)
    (contains : IsRestriction (zeitlinLaw (2 * m)) law) :
    ((m ^ 2 + 1 : ℕ) : ℕ∞) ≤ borderRank law :=
  (zeitlinLaw_borderRank_ge whole.side_ge_two).trans (borderRank_mono_of_restriction contains)

private theorem cut_lt_budget (whole : Hinge.H1_zeitlin m flow)
    (contains : IsRestriction (zeitlinLaw (2 * m)) law)
    {budget cut : ℕ} (faithful : HasBorderRankLe budget law) (hcut : cut ≤ m ^ 2) :
    cut < budget := by
  have hbound : ((m ^ 2 + 1 : ℕ) : ℕ∞) ≤ (budget : ℕ∞) :=
    (borderRank_ge whole contains).trans (borderRank_le_of_hasBorderRankLe faithful)
  have hbudget : m ^ 2 + 1 ≤ budget := by exact_mod_cast hbound
  exact hcut.trans_lt (Nat.lt_of_succ_le hbudget)

/-- One separated product per record cell, allowing a pointwise limit, suffices
to transfer the rank lower bound to the record. The record exceeds every cut
of the embedded matrix product, whose three cut ranks are `m²` by
`Whole.matrix_mul_flattening_ranks`. For a cut of the ambient whole the same
conclusion requires that cut's size to be at most `m²`. -/
theorem record_gt_cut (whole : Hinge.H1_zeitlin m flow)
    (contains : IsRestriction (zeitlinLaw (2 * m)) law)
    (faithful : HasBorderRankLe flow.record.card law) {cut : ℕ} (hcut : cut ≤ m ^ 2) :
    cut < flow.record.card :=
  cut_lt_budget whole contains faithful hcut

end H1'

/-- A rank-calibrated uniform inflow can force a strictly larger limiting heat
floor for the whole than for a cut. The whole alphabet count bounds separated
border rank, and the cut alphabet count is at most the embedded product's
flattening ranks. For an ambient cut this cap is an explicit premise.
The comparison uses the same bath and step unit for both streams. -/
theorem P'.excess (whole : Hinge.H1_zeitlin m flow)
    (contains : IsRestriction (zeitlinLaw (2 * m)) law) {KWhole KCut : Type*}
    [Fintype KWhole] [Fintype KCut] [Nonempty KCut] (bath : ThermalBath)
    (wholeInflow : HasBorderRankLe (Fintype.card KWhole) law)
    (cutInflow : Fintype.card KCut ≤ m ^ 2) :
    P'.heatRate bath (Fintype.card KCut) < P'.heatRate bath (Fintype.card KWhole) := by
  have hgap := H1'.cut_lt_budget whole contains wholeInflow cutInflow
  unfold P'.heatRate
  exact mul_lt_mul_of_pos_left
    (Real.logb_lt_logb one_lt_two (Nat.cast_pos.mpr Fintype.card_pos) (by exact_mod_cast hgap))
    (mul_pos bath.kT_pos (Real.log_pos one_lt_two))

end WholeLaw

open scoped BigOperators

section Encoding

variable {K B : Type*} [Fintype K] [Nonempty K] [DecidableEq K]
  [Fintype B] [Nonempty B] [DecidableEq B] {T : ℕ}

/-- The entropy-drop charge for a uniform history encoding. -/
noncomputable def encodingCharge (bath : ThermalBath) (encode : History K T → B) : ℝ :=
  bath.kT * (Real.log (Fintype.card (History K T) : ℝ) -
    shannonEntropy (outputDistribution encode))

/-- The entropy-drop charge for resetting the uniform history and keeping zero bits. -/
noncomputable def erasureCharge (bath : ThermalBath) (K : Type*) [Fintype K] (T : ℕ) : ℝ :=
  bath.kT * Real.log (Fintype.card (History K T) : ℝ)

/-- Equality is admissible in the abstract second-law model. This construction
specifies endpoint ensembles and heat. Physical attainability is a separate question. -/
noncomputable def idealEncoding (bath : ThermalBath) (encode : History K T → B) :
    EncodingProcess bath encode :=
  CodeOrigin.idealEncodingProcess bath (fun _ => Classical.choice ‹Nonempty K›)
    (Classical.choice ‹Nonempty B›) encode

/-- The run minimizes heat among the model's thermal encodings into the same register. -/
def IsMinimum {bath : ThermalBath} {encode : History K T → B}
    (run : EncodingProcess bath encode) : Prop :=
  ∀ (other : History K T → B) (candidate : EncodingProcess bath other),
    run.process.heat ≤ candidate.process.heat

private theorem idealEncoding_heat (bath : ThermalBath) (encode : History K T → B) :
    (idealEncoding bath encode).process.heat = encodingCharge bath encode := by
  simp [idealEncoding, CodeOrigin.idealEncodingProcess, encodingCharge, shannonEntropy_prod,
    shannonEntropy_pointMass, shannonEntropy_uniform]

omit [DecidableEq K] [Nonempty B] in
private theorem output_prob_pos (f : History K T → B) (x : History K T) :
    0 < (outputDistribution f).prob (f x) := by
  have h : 0 < (Fintype.card (History K T) : ℝ) := by exact_mod_cast Fintype.card_pos
  refine (inv_pos.mpr h).trans_le ?_
  unfold outputDistribution
  dsimp only
  simpa using
    (Finset.single_le_sum (f := fun y : History K T =>
      if f y = f x then (Fintype.card (History K T) : ℝ)⁻¹ else 0)
      (fun y (_ : y ∈ Finset.univ) => by split_ifs <;> positivity) (Finset.mem_univ x))

omit [DecidableEq K] [Nonempty B] in
private theorem output_entropy_pos (f : History K T → B) {x y : History K T}
    (hne : f x ≠ f y) : 0 < shannonEntropy (outputDistribution f) := by
  let p := outputDistribution f
  have hsum : p.prob (f x) + p.prob (f y) ≤ 1 := by
    rw [← p.sum_eq_one, ← Finset.sum_pair hne]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun b _ _ => p.nonneg b)
  have hp : p.prob (f x) < 1 :=
    (lt_add_of_pos_right _ (output_prob_pos f y)).trans_le hsum
  apply lt_of_lt_of_le _ (Finset.single_le_sum
    (f := fun b => Real.negMulLog (p.prob b))
    (fun b _ => Real.negMulLog_nonneg (p.nonneg b) (p.prob_le_one b)) (Finset.mem_univ (f x)))
  rw [Real.negMulLog_eq_neg]
  exact neg_pos.mpr (Real.mul_log_neg (output_prob_pos f x) hp)

omit [DecidableEq K] [Nonempty B] in
private theorem output_entropy_zero_of_constant (f : History K T → B) (b : B)
    (fixed : ∀ x, f x = b) : shannonEntropy (outputDistribution f) = 0 := by
  have hp : outputDistribution f = ProbDist.pointMass b := by
    apply ProbDist.ext
    intro a
    by_cases ha : a = b
    · subst a
      simp [outputDistribution, ProbDist.pointMass, fixed, nsmul_eq_mul]
    · simp [outputDistribution, ProbDist.pointMass, fixed, ha, Ne.symm ha]
  rw [hp, shannonEntropy_pointMass]

namespace H2'

/-- Every fitting encoding merges histories at overflow. With at least two
interior states, some minimum in the abstract thermal model retains positive
entropy and beats full erasure. The model ranges over all maps and admits
the second-law equality processes. A linear shadow of dimension at most two
remains a modelling choice in `Hinge.H2`. -/
theorem minimum (bath : ThermalBath) (capacity : 1 < Fintype.card B)
    (overflow : Fintype.card B < Fintype.card K ^ T) :
    ∃ (encode : History K T → B) (run : EncodingProcess bath encode),
      IsMinimum run ∧ ¬ Function.Injective encode ∧
      0 < shannonEntropy (outputDistribution encode) ∧
      run.process.heat < erasureCharge bath K T := by
  classical
  have : Nontrivial B := Fintype.one_lt_card_iff_nontrivial.mp capacity
  have : Nontrivial (History K T) := Fintype.one_lt_card_iff_nontrivial.mp
    (by simpa [Fintype.card_fun] using capacity.trans overflow)
  obtain ⟨x, y, hxy⟩ := exists_pair_ne (History K T)
  obtain ⟨a, b, hab⟩ := exists_pair_ne B
  let probe : History K T → B := fun z => if z = x then a else b
  have hprobe : 0 < shannonEntropy (outputDistribution probe) :=
    output_entropy_pos probe (by simpa [probe, hxy.symm] using hab : probe x ≠ probe y)
  obtain ⟨encode, _, hbest⟩ := Finset.exists_max_image Finset.univ
    (fun f : History K T → B => shannonEntropy (outputDistribution f)) Finset.univ_nonempty
  have hpos := hprobe.trans_le (hbest probe (Finset.mem_univ _))
  refine ⟨encode, idealEncoding bath encode, ?_, ?_, hpos, ?_⟩
  · intro other run
    rw [idealEncoding_heat]
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_left (hbest other (Finset.mem_univ _)) _)
      bath.kT_pos.le).trans (encoding_heat_ge run)
  · exact Function.not_injective_iff.mpr (P'.forced encode overflow)
  · rw [idealEncoding_heat]
    exact mul_lt_mul_of_pos_left (sub_lt_self _ hpos) bath.kT_pos

/-- For a nonempty binary register below history capacity, a minimum-heat
encoding is compressing, and `Coherence.compress_cheaper` gives a positive
capacity-deficit floor. The optimum retains entropy and beats full erasure. -/
theorem code_forced (bath : ThermalBath) {bits : ℕ} (hbits : 0 < bits)
    (overflow : 2 ^ bits < Fintype.card K ^ T) :
    ∃ (encode : History K T → (Fin bits → Bool)) (run : EncodingProcess bath encode),
      IsMinimum run ∧ ¬ Function.Injective encode ∧
      (0 < bath.kT * Real.log 2 * ((T : ℝ) * Real.logb 2 (Fintype.card K : ℝ) - bits)) ∧
      run.process.heat < erasureCharge bath K T ∧
      (bits : ℝ) < (T : ℝ) * Real.logb 2 (Fintype.card K : ℝ) ∧
      0 < shannonEntropy (outputDistribution encode) := by
  have hcard : Fintype.card (Fin bits → Bool) = 2 ^ bits := by simp
  have hcapacity : 1 < Fintype.card (Fin bits → Bool) := by
    rw [hcard]
    exact one_lt_pow₀ (by decide) hbits.ne'
  have ho : Fintype.card (Fin bits → Bool) < Fintype.card K ^ T := by
    simpa only [hcard] using overflow
  have hshort : (bits : ℝ) < (T : ℝ) * Real.logb 2 (Fintype.card K : ℝ) := by
    have h := Real.logb_lt_logb (b := 2) one_lt_two
      (show 0 < (2 : ℝ) ^ bits by positivity)
      (show (2 : ℝ) ^ bits < (Fintype.card K : ℝ) ^ T by exact_mod_cast overflow)
    simpa [Real.logb_pow, Real.logb_self_eq_one one_lt_two] using h
  obtain ⟨encode, run, hmin, hni, hpos, hcheap⟩ := minimum (K := K) (B := Fin bits → Bool)
    bath hcapacity ho
  exact ⟨encode, run, hmin, hni, (compress_cheaper run hshort hpos).1, hcheap, hshort, hpos⟩

omit [Nonempty B] [DecidableEq B] in
/-- Supplies `Hinge.H2Coherent`'s encoding family, overflow run, shorter code,
and retained entropy at `CodeOrigin.overflowStep`. The binary register must
have positive bit length and fewer states than the history space at that step.
These witnesses also satisfy `CodeOrigin.CodePays`. The feedback field of
`Hinge.H2Coherent` separately requires whole and code transition functions
with shadow preservation and closed-loop injectivity. -/
theorem code_at_first_overflow {Shadow : Type*} (shadowRep : Shadow) (bath : ThermalBath)
    (hk : 1 < Fintype.card K) {bits : ℕ} (hbits : 0 < bits)
    (short : 2 ^ bits < Fintype.card K ^
      CodeOrigin.overflowStep (Fintype.card K) (Fintype.card B)) :
    let first := CodeOrigin.overflowStep (Fintype.card K) (Fintype.card B)
    ∃ (encode : (n : ℕ) → History K n → (Fin bits → Bool)),
      ∃ run : EncodingProcess bath (encode first),
        IsMinimum run ∧
        (bits : ℝ) < (first : ℝ) * Real.logb 2 (Fintype.card K : ℝ) ∧
        0 < shannonEntropy (outputDistribution (encode first)) ∧
        CodeOrigin.CodePays (B := B) shadowRep bath (encode first) := by
  let first := CodeOrigin.overflowStep (Fintype.card K) (Fintype.card B)
  have overflow : Fintype.card B < Fintype.card K ^ first :=
    Nat.lt_pow_succ_log_self hk _
  obtain ⟨encode, run, hmin, _, _, _, hshort, hretains⟩ :=
    code_forced (K := K) (T := first) bath hbits short
  let family (n : ℕ) (history : History K n) : Fin bits → Bool :=
    if h : n = first then encode (cast (congrArg (History K) h) history) else fun _ => false
  have hfirst : family first = encode := by
    funext history
    simp [family]
  refine ⟨family, ?_⟩
  change ∃ run : EncodingProcess bath (family first), _
  rw [hfirst]
  exact ⟨run, hmin, hshort, hretains,
    (CodeOrigin.code_pays_at_overflow (B := B) shadowRep run hshort hretains).2 overflow⟩

end H2'

namespace FW

/-- One continuation of an already registered past. The encoding acts on the
possible unregistered histories in that context. -/
structure Choice (Past K B : Type*) (T : ℕ) where
  past : Past
  next : History K T → B

omit [DecidableEq K] [Nonempty B] in
private theorem outputDistribution_perm (f : History K T → B)
    (e : Equiv.Perm (History K T)) : outputDistribution (f ∘ e) = outputDistribution f := by
  apply ProbDist.ext
  intro b
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

/-- At overflow, at least two interior states allow equal-heat optima that
preserve the same registered past and disagree on which histories merge.
Across these choices the selection is not a function of the registered record.
The admissible policies are the encodings of the uniform-history model. -/
theorem not_which {Past : Type*} (past : Past) (bath : ThermalBath)
    (capacity : 1 < Fintype.card B) (overflow : Fintype.card B < Fintype.card K ^ T) :
    ∃ a b : Choice Past K B T, a.past = past ∧ b.past = past ∧
      ∃ (runA : EncodingProcess bath a.next) (runB : EncodingProcess bath b.next),
        IsMinimum runA ∧ IsMinimum runB ∧ runA.process.heat = runB.process.heat ∧
        ∃ x y, a.next x = a.next y ∧ b.next x ≠ b.next y := by
  classical
  obtain ⟨f, run, hmin, hni, hpos, _⟩ := H2'.minimum bath capacity overflow
  obtain ⟨x, y, hxy, hne⟩ := Function.not_injective_iff.mp hni
  have hz : ∃ z, f z ≠ f x := by
    by_contra! h
    exact hpos.ne' (output_entropy_zero_of_constant f (f x) h)
  obtain ⟨z, hz⟩ := hz
  have hxz : x ≠ z := fun he => hz (congrArg f he.symm)
  have hyz : y ≠ z := fun he => hz ((congrArg f he.symm).trans hxy.symm)
  let e := Equiv.swap y z
  let g := f ∘ e
  have hequal : (idealEncoding bath g).process.heat = run.process.heat := by
    rw [idealEncoding_heat, encodingCharge, outputDistribution_perm]
    refine le_antisymm (encoding_heat_ge run) ?_
    simpa only [idealEncoding_heat, encodingCharge] using hmin f (idealEncoding bath f)
  refine ⟨⟨past, f⟩, ⟨past, g⟩, rfl, rfl, run, idealEncoding bath g, hmin,
    fun other candidate => hequal.trans_le (hmin other candidate), hequal.symm, x, y, hxy, ?_⟩
  simpa [g, e, Equiv.swap_apply_of_ne_of_ne hne hxz, hyz] using hz.symm

/-- A single function of the registered past cannot give the merge relation
of every admissible minimum-heat continuation. -/
theorem no_selection_from_record {Past : Type*} (past : Past) (bath : ThermalBath)
    (capacity : 1 < Fintype.card B) (overflow : Fintype.card B < Fintype.card K ^ T) :
    ¬ ∃ merge : Past → History K T → History K T → Prop,
      ∀ (choice : Choice Past K B T) (run : EncodingProcess bath choice.next),
        IsMinimum run → ∀ x y, merge choice.past x y ↔ choice.next x = choice.next y := by
  rintro ⟨merge, agrees⟩
  obtain ⟨a, b, ha, hb, runA, runB, hA, hB, _, x, y, hxy, hne⟩ :=
    not_which (K := K) (T := T) past bath capacity overflow
  apply hne
  apply (agrees b runB hB x y).1
  rw [hb, ← ha]
  exact (agrees a runA hA x y).2 hxy

omit [Nonempty K] [DecidableEq K] [DecidableEq B] in
/-- Internal storage cannot resolve the full joint record of its own interior
and its history when every interior can accompany every history and there is
more than one history. The complete record cannot exist under this premise.
This precludes using a complete internal record of the selecting interior
and its history as the registered input to a selection rule.
Compare the silent-change field of `Metatime.metatime_necessary`, which obtains
`Metatime.SilentChange` from a continuous state arc and a registered clock. -/
theorem no_self_record (nontrivial : 1 < Fintype.card K ^ T)
    (record : B × History K T → B) :
    ¬ Function.Injective record := by
  intro injective
  have h := Fintype.card_le_of_injective record injective
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] at h
  exact (not_lt_of_ge h) (by simpa using
    Nat.mul_lt_mul_of_pos_left nontrivial (Fintype.card_pos (α := B)))

end FW

end Encoding

end Unification.Premises

#print axioms Unification.Premises.P'.forced
#print axioms Unification.Premises.P'.rate
#print axioms Unification.Premises.P'.rate_tendsto
#print axioms Unification.Premises.P'.eventually_rate
#print axioms Unification.Premises.H1'.borderRank_ge
#print axioms Unification.Premises.H1'.cut_lt_budget
#print axioms Unification.Premises.H1'.record_gt_cut
#print axioms Unification.Premises.P'.excess
#print axioms Unification.Premises.idealEncoding_heat
#print axioms Unification.Premises.output_prob_pos
#print axioms Unification.Premises.output_entropy_pos
#print axioms Unification.Premises.output_entropy_zero_of_constant
#print axioms Unification.Premises.H2'.minimum
#print axioms Unification.Premises.H2'.code_forced
#print axioms Unification.Premises.H2'.code_at_first_overflow
#print axioms Unification.Premises.FW.outputDistribution_perm
#print axioms Unification.Premises.FW.not_which
#print axioms Unification.Premises.FW.no_selection_from_record
#print axioms Unification.Premises.FW.no_self_record
