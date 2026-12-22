import Unification.RegistrationHeat.Balance
import Unification.RegistrationHeat.CutRecord

/-!
# The horizon as a record: the balance is saturation minus merging

The horizon balance of `RegistrationHeat/Balance.lean` (`RegistrationBalance`: the registrations
lost with crossing matter equal the registrars the cross-section gains) is the one physical input
on the gravitational side. This module models the cross-section as a **record** that absorbs the
lost registrations, in the sense of `CorrRecordHistory` (`RegistrationHeat/CutRecord.lean`), and
asks exactly what the balance needs.

**The record** (`HorizonRecord`). A `CorrRecordHistory` together with a real capacity `cap k` at
each step and the field `entropy_le`: the record's entropy at step `k` is at most `cap k`. For the
record of a finite set of states this field is a theorem with `cap k = ln |states k|`
(`HorizonRecord.ofStates`; for a finite cut, `CutRegistrar.horizonRecord`). With a real capacity
that is not the logarithm of a state count, `entropy_le` is a **NAMED HYPOTHESIS** (an entropy
bound of Bekenstein's form).

**Three quantities over an interval `[p, q)` of steps**, each defined without the others:
* the capacity growth `cap q − cap p`;
* the information absorbed, `condInfo p q = Σₖ H(labelₖ | recordₖ)`;
* the information merged, `mergedInfo p q = Σₖ (H(record, label)ₖ − H(record)ₖ₊₁)`, never
  negative; zero at a step exactly when the absorbing update is injective on the support of
  (record, label) (`merged_eq_zero_iff_injOn`, from `shannonEntropy_push_eq_iff_injOn`).
The deficit `deficit k = cap k − H(recordₖ) ≥ 0`; `Saturated k` is `deficit k = 0`.

**THEOREMS.**
* `entropy_gain_eq`: `H(record_q) − H(record_p) = condInfo − mergedInfo`. Exact.
* `growth_sub_info_eq`: `(cap q − cap p) − condInfo = deficit q − deficit p − mergedInfo`.
* `heat_ge_merged`: the record's heat is at least `k_B T · mergedInfo`.
* (i) `growth_eq_info_of_saturated_mergeFree`: saturated at both ends and merge-free ⇒ capacity
  growth = information absorbed.
* (ii) `merges_of_growth_lt`: saturated at the start and growth < information ⇒ the record
  merges and exports at least `k_B T (information − growth) > 0`.
  `unsaturated_of_growth_gt`: saturated at the start and growth > information ⇒ the record is
  not saturated at the end, merging or not.
* The exact iff: `growth_eq_info_iff`: saturated at the start, growth = information exactly when
  the end deficit equals the merged information. `growth_eq_info_iff_saturated`: given no
  merging, exactly when the record is saturated at the end. `growth_eq_info_iff_mergeFree`:
  given saturation at the end, exactly when nothing is merged.
* `balance_without_saturation` (counterexample): growth = information with merging and an
  unsaturated end. So "growth = information ⇔ saturated and merge-free" is false; the true
  statement is `growth_eq_info_iff`.

**The horizon cut** (`HorizonCut L C`). For every null generator a `HorizonRecord` over an
interval, with two **NAMED HYPOTHESES**: `capacity_start`, `capacity_stop` (one bit per
registrar: the capacity is `ln 2 ×` the registrars the cross-section holds at each end), and
`labels_are_lost` (the information the record absorbs is `ln 2 ×` the matter's lost bits).
* `HorizonCut.balance_iff`: with the record saturated at the start of every pencil, the balance
  holds exactly when on every null generator the end deficit equals the merged information.
* `HorizonCut.balance_of_saturated_mergeFree`: saturated at both ends and merge-free on every
  null generator ⇒ the balance.
* `HorizonCut.heat_ge`: saturated at the start ⇒ the record exports at least
  `k_B T ln 2 (bits − σ δA)`.
* (shrinking) `HorizonCut.heat_ge_of_shrinking`: saturated at the start and `δA < 0` ⇒ at least
  `k_B T ln 2 (bits + σ |δA|) > 0`, and the record merges.
* (obstruction) `HorizonCut.deltaA_eq_zero_of_finite`: if every pencil's record has capacities
  that are logarithms of state counts (a finite record), then `δA = 0` on the whole null cone.
  The capacity growth `ln (b/a)` takes countably many values and `δA` scales as `t²` under
  `k ↦ t k`. `balance_finite_trivial`: with finite records the balance holds only with zero bits
  and `δA = 0` on every null generator.
* (capstone) `einstein_iff_deficit_eq_merged`, `einstein_of_saturated_mergeFree`,
  `einstein_of_horizonSaturated_mergeFree`, `einstein_iff_saturated_of_mergeFree`,
  `einstein_iff_mergeFree_of_saturated`: composed with `balance_iff_einstein`. The named forms of
  the two inputs are `HorizonCut.HorizonSaturated` and `HorizonCut.HorizonMergeFree`.
* (σ) `couplingConstant_density`, `couplingConstant_rescale`: `σ` enters the field equation only
  through `ħ σ`; rescaling `ħ ↦ λ ħ`, `σ ↦ σ / λ` changes nothing.

**NOT SHOWN.** That the horizon record is saturated, or merge-free: both are inputs
(`HorizonSaturated`, `HorizonMergeFree`). That a capacity which is not `ln` of a state count
(`entropy_le` as a hypothesis) is the capacity of a physical record; by
`deltaA_eq_zero_of_finite` the capstone needs one wherever `δA ≠ 0`. A value of `σ`. (That the
hypotheses of the capstone can hold together with nonzero bits is shown in
`RegistrationHeat/Witness.lean`, `capstone_inhabited`.)
-/

namespace Unification.RegistrationCore

open Landauer Finset

noncomputable section

/-! ## A merge-free update leaves the entropy unchanged, and only then -/

section Push

variable {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] [DecidableEq Ω']

/-- **THEOREM** (entropy is kept exactly when nothing is merged). `H(f₊ p) = H(p)` exactly when
`f` is injective on the support of `p`. -/
theorem shannonEntropy_push_eq_iff_injOn (f : Ω → Ω') (p : ProbDist Ω) :
    shannonEntropy (pushDist f p) = shannonEntropy p ↔ Set.InjOn f {x | 0 < p.prob x} := by
  set g : Ω → ℝ := fun x => p.prob x * (Real.log ((pushDist f p).prob (f x)) - Real.log (p.prob x))
  have hdiff : shannonEntropy p - shannonEntropy (pushDist f p) = ∑ x, g x := by
    rw [shannonEntropy_push_eq]
    unfold shannonEntropy
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [g, Real.negMulLog]
    ring
  have hg : ∀ x, 0 ≤ g x := by
    intro x
    rcases (p.nonneg x).eq_or_lt with h0 | hpos
    · simp [g, ← h0]
    · exact mul_nonneg hpos.le
        (sub_nonneg.2 (Real.log_le_log hpos (le_pushDist_prob f p x)))
  constructor
  · intro heq x hx y hy hxy
    classical
    by_contra hne
    have hx' : 0 < p.prob x := hx
    have hy' : 0 < p.prob y := hy
    have hsub : ({x, y} : Finset Ω) ⊆ univ.filter (fun z => f z = f x) := by
      intro z hz
      rcases Finset.mem_insert.1 hz with rfl | hz
      · simp
      · rw [Finset.mem_singleton.1 hz]; simp [hxy]
    have hge : p.prob x + p.prob y ≤ (pushDist f p).prob (f x) := by
      rw [pushDist_prob, ← Finset.sum_pair hne]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ => p.nonneg z
    have hgx : 0 < g x := by
      refine mul_pos hx' (sub_pos.2 (Real.log_lt_log hx' ?_))
      linarith
    have : 0 < ∑ z, g z := Finset.sum_pos' (fun z _ => hg z) ⟨x, Finset.mem_univ _, hgx⟩
    linarith
  · intro hinj
    have hzero : ∀ x, g x = 0 := by
      intro x
      rcases (p.nonneg x).eq_or_lt with h0 | hpos
      · simp [g, ← h0]
      · have : (pushDist f p).prob (f x) = p.prob x := by
          rw [pushDist_prob]
          refine Finset.sum_eq_single x (fun y hy hyx => ?_) (fun h => absurd (by simp) h)
          rcases (p.nonneg y).eq_or_lt with h0' | hpos'
          · exact h0'.symm
          · exact absurd (hinj hpos' hpos (Finset.mem_filter.1 hy).2) hyx
        simp [g, this]
    have : ∑ x, g x = 0 := Finset.sum_eq_zero fun x _ => hzero x
    linarith

end Push

/-! ## The horizon record -/

section Record

variable {R β : Type*} [Fintype R] [DecidableEq R] [Fintype β] [DecidableEq β]

/-- **A horizon record.** A record history with correlated labels (`CorrRecordHistory`) and a
capacity `cap k` at each step that bounds the record's entropy (`entropy_le`). For a record on a
finite set of states `entropy_le` is a theorem (`HorizonRecord.ofStates`); for a capacity that is
not the logarithm of a state count it is a **NAMED HYPOTHESIS** (an entropy bound). -/
structure HorizonRecord (bath : ThermalBath) (R β : Type*) [Fintype R] [DecidableEq R]
    [Fintype β] [DecidableEq β] extends CorrRecordHistory bath R β where
  /-- The record's capacity at step `k`, in nats. -/
  cap : ℕ → ℝ
  /-- The record's entropy at step `k` is at most its capacity. -/
  entropy_le : ∀ k, shannonEntropy (fstDist (joint k)) ≤ cap k

namespace HorizonRecord

variable {bath : ThermalBath} (Hr : HorizonRecord bath R β)

/-- **CONSTRUCTION** (a finite record). A record whose content at step `k` lies in a nonempty set
`states k` of states has capacity `ln |states k|`; `entropy_le` is then a theorem
(`shannonEntropy_le_log_card_of_support`). -/
def ofStates (Hs : CorrRecordHistory bath R β) (states : ℕ → Finset R)
    (hne : ∀ k, (states k).Nonempty) (hsupp : ∀ k, ∀ r ∉ states k, (Hs.record k).prob r = 0) :
    HorizonRecord bath R β where
  toCorrRecordHistory := Hs
  cap k := Real.log ((states k).card : ℝ)
  entropy_le k := shannonEntropy_le_log_card_of_support _ _ (hne k) (hsupp k)

theorem ofStates_cap (Hs : CorrRecordHistory bath R β) (states : ℕ → Finset R) (hne) (hsupp)
    (k : ℕ) : (ofStates Hs states hne hsupp).cap k = Real.log ((states k).card : ℝ) := rfl

/-- How far the record is below its capacity at step `k`. -/
def deficit (k : ℕ) : ℝ := Hr.cap k - shannonEntropy (Hr.record k)

theorem deficit_nonneg (k : ℕ) : 0 ≤ Hr.deficit k := sub_nonneg.2 (Hr.entropy_le k)

/-- The record holds as much as its capacity allows at step `k`. -/
def Saturated (k : ℕ) : Prop := shannonEntropy (Hr.record k) = Hr.cap k

theorem saturated_iff (k : ℕ) : Hr.Saturated k ↔ Hr.deficit k = 0 := by
  unfold Saturated deficit; constructor <;> intro h <;> linarith

/-- The information the update at step `k` merges: `H(record, label) − H(record after)`. -/
def merged (k : ℕ) : ℝ := shannonEntropy (Hr.joint k) - shannonEntropy (Hr.record (k + 1))

theorem record_succ (k : ℕ) : Hr.record (k + 1) = pushDist (Hr.absorb k) (Hr.joint k) :=
  Hr.rec_succ k

theorem merged_nonneg (k : ℕ) : 0 ≤ Hr.merged k := by
  unfold merged; rw [Hr.record_succ]; exact sub_nonneg.2 (shannonEntropy_push_le _ _)

/-- **THEOREM** (merging is non-injectivity). The update at step `k` merges nothing exactly when it
is injective on the support of (record, label). -/
theorem merged_eq_zero_iff_injOn (k : ℕ) :
    Hr.merged k = 0 ↔ Set.InjOn (Hr.absorb k) {x | 0 < (Hr.joint k).prob x} := by
  rw [← shannonEntropy_push_eq_iff_injOn, merged, Hr.record_succ, sub_eq_zero, eq_comm]

/-- Information merged from step `p` up to step `q`. -/
def mergedInfo (p q : ℕ) : ℝ := ∑ k ∈ Finset.Ico p q, Hr.merged k

theorem mergedInfo_nonneg (p q : ℕ) : 0 ≤ Hr.mergedInfo p q :=
  Finset.sum_nonneg fun k _ => Hr.merged_nonneg k

/-- No step of `[p, q)` merges. -/
def MergeFree (p q : ℕ) : Prop := ∀ k ∈ Finset.Ico p q, Hr.merged k = 0

theorem mergeFree_iff (p q : ℕ) : Hr.MergeFree p q ↔ Hr.mergedInfo p q = 0 :=
  (Finset.sum_eq_zero_iff_of_nonneg fun k _ => Hr.merged_nonneg k).symm

/-- **THEOREM**. No step of `[p, q)` merges exactly when every update is injective on the support
of (record, label). -/
theorem mergeFree_iff_injOn (p q : ℕ) :
    Hr.MergeFree p q ↔ ∀ k ∈ Finset.Ico p q,
      Set.InjOn (Hr.absorb k) {x | 0 < (Hr.joint k).prob x} :=
  forall₂_congr fun k _ => Hr.merged_eq_zero_iff_injOn k

/-- One step: `H(record after) = H(record) + H(label | record) − merged`. -/
theorem entropy_succ (k : ℕ) :
    shannonEntropy (Hr.record (k + 1)) =
      shannonEntropy (Hr.record k) + condEntropy (Hr.joint k) - Hr.merged k := by
  have h := shannonEntropy_eq_add_condEntropy (Hr.joint k)
  simp only [merged, CorrRecordHistory.record] at h ⊢
  linarith

/-- **THEOREM** (the record's entropy ledger, exact). Between steps `p ≤ q` the record's entropy
gains the information absorbed less the information merged. -/
theorem entropy_gain_eq {p q : ℕ} (hpq : p ≤ q) :
    shannonEntropy (Hr.record q) - shannonEntropy (Hr.record p) =
      Hr.condInfo p q - Hr.mergedInfo p q := by
  induction q, hpq using Nat.le_induction with
  | base => simp [CorrRecordHistory.condInfo, mergedInfo]
  | succ q hpq ih =>
    have hs := Hr.entropy_succ q
    simp only [CorrRecordHistory.condInfo, mergedInfo, Finset.sum_Ico_succ_top hpq] at ih ⊢
    linarith

/-- **THEOREM** (capacity against information, exact). Between steps `p ≤ q`,
`(cap q − cap p) − condInfo = deficit q − deficit p − mergedInfo`. -/
theorem growth_sub_info_eq {p q : ℕ} (hpq : p ≤ q) :
    (Hr.cap q - Hr.cap p) - Hr.condInfo p q =
      Hr.deficit q - Hr.deficit p - Hr.mergedInfo p q := by
  have h := Hr.entropy_gain_eq hpq
  unfold deficit
  linarith

/-- **THEOREM** (each merged nat is paid). Between steps `p ≤ q` the record exports at least
`k_B T` times the information merged. -/
theorem heat_ge_merged (p q : ℕ) : bath.kT * Hr.mergedInfo p q ≤ Hr.heat p q := by
  unfold mergedInfo CorrRecordHistory.heat
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have h := heat_ge_of_second_law (Hr.proc k)
  rw [Hr.initial_eq, Hr.final_eq, shannonEntropy_prod, shannonEntropy_pointMass, add_zero] at h
  exact h

/-- **THEOREM** (i). A record saturated at both ends of `[p, q)` that merges nothing there grows
its capacity by exactly the information it absorbs. -/
theorem growth_eq_info_of_saturated_mergeFree {p q : ℕ} (hpq : p ≤ q) (hp : Hr.Saturated p)
    (hq : Hr.Saturated q) (hm : Hr.MergeFree p q) :
    Hr.cap q - Hr.cap p = Hr.condInfo p q := by
  have h := Hr.growth_sub_info_eq hpq
  rw [(Hr.saturated_iff p).1 hp, (Hr.saturated_iff q).1 hq, (Hr.mergeFree_iff p q).1 hm] at h
  linarith

/-- **THEOREM** (the exact condition). If the record is saturated at the start, its capacity grows
by exactly the information absorbed if and only if its deficit at the end equals the information
it merged. -/
theorem growth_eq_info_iff {p q : ℕ} (hpq : p ≤ q) (hp : Hr.Saturated p) :
    Hr.cap q - Hr.cap p = Hr.condInfo p q ↔ Hr.deficit q = Hr.mergedInfo p q := by
  have h := Hr.growth_sub_info_eq hpq
  rw [(Hr.saturated_iff p).1 hp] at h
  constructor <;> intro h' <;> linarith

/-- **THEOREM**. Saturated at the start and merging nothing: the capacity grows by the information
absorbed exactly when the record is saturated at the end. -/
theorem growth_eq_info_iff_saturated {p q : ℕ} (hpq : p ≤ q) (hp : Hr.Saturated p)
    (hm : Hr.MergeFree p q) :
    Hr.cap q - Hr.cap p = Hr.condInfo p q ↔ Hr.Saturated q := by
  rw [Hr.growth_eq_info_iff hpq hp, (Hr.mergeFree_iff p q).1 hm, Hr.saturated_iff]

/-- **THEOREM**. Saturated at both ends: the capacity grows by the information absorbed exactly
when nothing is merged. -/
theorem growth_eq_info_iff_mergeFree {p q : ℕ} (hpq : p ≤ q) (hp : Hr.Saturated p)
    (hq : Hr.Saturated q) :
    Hr.cap q - Hr.cap p = Hr.condInfo p q ↔ Hr.MergeFree p q := by
  rw [Hr.growth_eq_info_iff hpq hp, (Hr.saturated_iff q).1 hq, Hr.mergeFree_iff, eq_comm]

/-- **THEOREM** (the record's heat against capacity). Saturated at the start, the record exports at
least `k_B T` times (information absorbed − capacity growth). -/
theorem heat_ge_info_sub_growth {p q : ℕ} (hpq : p ≤ q) (hp : Hr.Saturated p) :
    bath.kT * (Hr.condInfo p q - (Hr.cap q - Hr.cap p)) ≤ Hr.heat p q := by
  have h := Hr.growth_sub_info_eq hpq
  rw [(Hr.saturated_iff p).1 hp] at h
  have hd := Hr.deficit_nonneg q
  have hh := Hr.heat_ge_merged p q
  have hk := bath.kT_pos
  have : Hr.condInfo p q - (Hr.cap q - Hr.cap p) ≤ Hr.mergedInfo p q := by linarith
  nlinarith

/-- **THEOREM** (ii, too little capacity). Saturated at the start, if the capacity grows by less
than the information absorbed, the record merges (some step of `[p, q)` is not injective on its
support) and exports at least `k_B T (information − growth) > 0`. -/
theorem merges_of_growth_lt {p q : ℕ} (hpq : p ≤ q) (hp : Hr.Saturated p)
    (hlt : Hr.cap q - Hr.cap p < Hr.condInfo p q) :
    ¬ Hr.MergeFree p q ∧ 0 < Hr.mergedInfo p q ∧
      bath.kT * (Hr.condInfo p q - (Hr.cap q - Hr.cap p)) ≤ Hr.heat p q ∧ 0 < Hr.heat p q := by
  have h := Hr.growth_sub_info_eq hpq
  rw [(Hr.saturated_iff p).1 hp] at h
  have hd := Hr.deficit_nonneg q
  have hpos : 0 < Hr.mergedInfo p q := by linarith
  have hheat := Hr.heat_ge_info_sub_growth hpq hp
  have hk := bath.kT_pos
  refine ⟨fun hm => by rw [(Hr.mergeFree_iff p q).1 hm] at hpos; exact lt_irrefl _ hpos,
    hpos, hheat, ?_⟩
  have : 0 < bath.kT * (Hr.condInfo p q - (Hr.cap q - Hr.cap p)) := mul_pos hk (by linarith)
  linarith

/-- **THEOREM** (ii, too much capacity). Saturated at the start, if the capacity grows by more than
the information absorbed, the record is not saturated at the end, whether or not it merges. -/
theorem unsaturated_of_growth_gt {p q : ℕ} (hpq : p ≤ q) (hp : Hr.Saturated p)
    (hgt : Hr.condInfo p q < Hr.cap q - Hr.cap p) :
    ¬ Hr.Saturated q ∧ Hr.cap q - Hr.cap p - Hr.condInfo p q ≤ Hr.deficit q := by
  have h := Hr.growth_sub_info_eq hpq
  rw [(Hr.saturated_iff p).1 hp] at h
  have hm := Hr.mergedInfo_nonneg p q
  refine ⟨fun hq => ?_, by linarith⟩
  rw [(Hr.saturated_iff q).1 hq] at h
  linarith

end HorizonRecord

end Record

/-! ## The exact iff is not "saturated and merge-free": a counterexample -/

section Counterexample

/-- A second-law process that exports exactly `k_B T (H(initial) − H(final))`. -/
def tightProcess {Ω : Type*} [Fintype Ω] (bath : ThermalBath) (i f : ProbDist Ω) :
    ThermodynamicProcess (Ω := Ω) bath where
  initial := i
  final := f
  heat := bath.kT * (shannonEntropy i - shannonEntropy f)
  second_law := by
    have hT := bath.hT.ne'
    unfold ThermalBath.entropyChange ThermalBath.kT gibbsEntropy
    have hcancel (r : ℝ) : bath.k * bath.T * r / bath.T = bath.k * r := by
      apply (div_eq_iff hT).2
      ring
    rw [hcancel]
    linarith

theorem pushDist_const {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] [DecidableEq Ω'] (c : Ω')
    (p : ProbDist Ω) : pushDist (fun _ => c) p = ProbDist.pointMass c := by
  ext y
  rw [pushDist_prob]
  simp only [ProbDist.pointMass, Finset.filter_const]
  by_cases h : c = y
  · subst h; simp [p.sum_eq_one]
  · simp [h, Ne.symm h]

/-- The joint law of the counterexample: an empty record and a fair label. -/
def fairJoint : ProbDist (Bool × Bool) :=
  (ProbDist.pointMass false).prod (ProbDist.uniformOn Finset.univ Finset.univ_nonempty)

/-- The counterexample record: an empty record of capacity `0` meets a fair bit; the update
writes `false` whatever arrives; from step `1` on the capacity is `ln 2`. -/
def mergingRecord (bath : ThermalBath) : HorizonRecord bath Bool Bool where
  joint _ := fairJoint
  absorb _ _ := false
  slot := false
  proc _ := tightProcess bath fairJoint ((ProbDist.pointMass false).prod (ProbDist.pointMass false))
  initial_eq _ := rfl
  final_eq _ := by simp only [fairJoint, fstDist_prod]; rfl
  rec_succ _ := by rw [pushDist_const]; simp only [fairJoint, fstDist_prod]
  cap k := if k = 0 then 0 else Real.log 2
  entropy_le k := by
    simp only [fairJoint, fstDist_prod, shannonEntropy_pointMass]
    split_ifs
    · exact le_rfl
    · exact (Real.log_pos one_lt_two).le

/-- **THEOREM** (the lead's iff is false as stated). There is a horizon record, saturated at the
start, whose capacity grows by exactly the information it absorbs over `[0, 1)`, and which is
neither saturated at the end nor merge-free. Capacity growth equal to information is
`deficit = merged` (`growth_eq_info_iff`), not `deficit = 0 = merged`. -/
theorem balance_without_saturation (bath : ThermalBath) :
    ∃ Hr : HorizonRecord bath Bool Bool, Hr.Saturated 0 ∧ Hr.cap 1 - Hr.cap 0 = Hr.condInfo 0 1 ∧
      ¬ Hr.Saturated 1 ∧ ¬ Hr.MergeFree 0 1 := by
  have hrec : ∀ k, (mergingRecord bath).record k = ProbDist.pointMass false := fun k => by
    simp only [CorrRecordHistory.record, mergingRecord, fairJoint, fstDist_prod]
  have hl := Real.log_pos one_lt_two
  have hcond : (mergingRecord bath).condInfo 0 1 = Real.log 2 := by
    simp only [CorrRecordHistory.condInfo, Nat.Ico_zero_eq_range,
      Finset.range_one, Finset.sum_singleton]
    simp only [mergingRecord, fairJoint, condEntropy_prod, shannonEntropy_uniformOn,
      Finset.card_univ, Fintype.card_bool]
    norm_num
  have hj : shannonEntropy ((mergingRecord bath).joint 0) = Real.log 2 := by
    show shannonEntropy fairJoint = _
    simp only [fairJoint, shannonEntropy_prod, shannonEntropy_pointMass, shannonEntropy_uniformOn,
      Finset.card_univ, Fintype.card_bool]
    norm_num
  refine ⟨mergingRecord bath, ?_, ?_, ?_, ?_⟩
  · show shannonEntropy ((mergingRecord bath).record 0) = (mergingRecord bath).cap 0
    rw [hrec, shannonEntropy_pointMass]; simp [mergingRecord]
  · rw [hcond]; simp [mergingRecord]
  · show ¬ shannonEntropy ((mergingRecord bath).record 1) = (mergingRecord bath).cap 1
    rw [hrec, shannonEntropy_pointMass]
    simp only [mergingRecord, one_ne_zero, ite_false]
    exact hl.ne
  · intro hm
    have h0 := hm 0 (by simp)
    unfold HorizonRecord.merged at h0
    rw [hrec, shannonEntropy_pointMass, hj] at h0
    linarith

end Counterexample

/-! ## The record of a finite cut is a horizon record -/

section Cut

open TimeFromReversibleWhole

variable {Omega O M Ξ : Type*} [Fintype M] [DecidableEq M] [Fintype O] [DecidableEq O]
  [Fintype Ξ] {W : Metatime.ForwardWhole Omega} {C : FiniteCut Omega O M} {m₀ : M}
  {μ : ProbDist Ξ} {x : Ξ → Omega} {bath : ThermalBath}

/-- **CONSTRUCTION**. A finite cut's registrations (`CutRegistrar`) whose memory at step `k` lies
in `states k` form a horizon record of capacity `ln |states k|`. The cut's memory is the record,
as in `CutRegistrar.toHistory`. -/
def CutRegistrar.horizonRecord (G : CutRegistrar W C m₀ μ x bath) (states : ℕ → Finset M)
    (hne : ∀ k, (states k).Nonempty)
    (hsupp : ∀ k, ∀ r ∉ states k, (cutMem W C m₀ μ x k).prob r = 0) : HorizonRecord bath M O :=
  HorizonRecord.ofStates G.toHistory states hne fun k r hr => by
    rw [G.toHistory_record]; exact hsupp k r hr

end Cut

end

end Unification.RegistrationCore

/-! ## The horizon cut -/

namespace Unification.RegistrationCore.HorizonPencil

open Landauer Jacobson Matrix

variable {d : ℕ}

/-- One pencil's record, with its own state types, bath and interval of steps `[p, q)`. -/
structure PencilRecord where
  R : Type
  β : Type
  [instFR : Fintype R]
  [instDR : DecidableEq R]
  [instFβ : Fintype β]
  [instDβ : DecidableEq β]
  bath : ThermalBath
  hist : HorizonRecord bath R β
  p : ℕ
  q : ℕ
  hpq : p ≤ q

attribute [instance] PencilRecord.instFR PencilRecord.instDR PencilRecord.instFβ
  PencilRecord.instDβ

/-- **The horizon as a record of what crosses.** For every null generator `k`, the outside's
record of the pencil of `k` is a `HorizonRecord` over an interval of steps. Two fields are
**NAMED HYPOTHESES**:
* `capacity_start`, `capacity_stop` (one bit per registrar): the record's capacity at each end is
  `ln 2 ×` the registrars the cross-section `C` holds there;
* `labels_are_lost`: the information the record absorbs, `Σ H(label | record)`, is `ln 2 ×` the
  bits the crossing matter loses, `L.bits k`.
Saturation and merge-freedom are not fields; they enter theorems as stated hypotheses. -/
structure HorizonCut {H : HorizonGeometry d} {ι : Type*} (L : LostRegistrars H ι)
    (C : CrossSection H) where
  pencil : (Fin d → ℝ) → PencilRecord
  capacity_start : ∀ k, IsNull k →
    (pencil k).hist.cap (pencil k).p = Real.log 2 * C.held k (C.start k)
  capacity_stop : ∀ k, IsNull k →
    (pencil k).hist.cap (pencil k).q = Real.log 2 * C.held k (C.stop k)
  labels_are_lost : ∀ k, IsNull k →
    (pencil k).hist.condInfo (pencil k).p (pencil k).q = Real.log 2 * L.bits k

namespace HorizonCut

variable {H : HorizonGeometry d} {ι : Type*} {L : LostRegistrars H ι} {C : CrossSection H}
  (Hc : HorizonCut L C)

/-- **NAMED HYPOTHESIS** form (`HorizonSaturated` at the start of the pencil of `k`): the record
holds as much as the cross-section's area allows, entropy `= ln 2 × σ × area`. -/
def SaturatedStart (k : Fin d → ℝ) : Prop := (Hc.pencil k).hist.Saturated (Hc.pencil k).p

/-- **NAMED HYPOTHESIS** form (`HorizonSaturated` at the end of the pencil of `k`). -/
def SaturatedStop (k : Fin d → ℝ) : Prop := (Hc.pencil k).hist.Saturated (Hc.pencil k).q

/-- **NAMED HYPOTHESIS** form (`HorizonMergeFree` on the pencil of `k`): no absorbing step merges;
each is injective on the support of (record, label). -/
def MergeFree (k : Fin d → ℝ) : Prop := (Hc.pencil k).hist.MergeFree (Hc.pencil k).p (Hc.pencil k).q

/-- **NAMED HYPOTHESIS** `HorizonSaturated`: on every null generator the record is saturated at
both ends of its pencil. A Bekenstein bound saturated: the horizon holds as much as its area
allows, `ln 2` per registrar. -/
def HorizonSaturated : Prop := ∀ k, IsNull k → Hc.SaturatedStart k ∧ Hc.SaturatedStop k

/-- **NAMED HYPOTHESIS** `HorizonMergeFree`: on every null generator the record absorbs what
crosses without merging. -/
def HorizonMergeFree : Prop := ∀ k, IsNull k → Hc.MergeFree k

/-- The record's deficit at the end of the pencil of `k`. -/
noncomputable def deficitStop (k : Fin d → ℝ) : ℝ := (Hc.pencil k).hist.deficit (Hc.pencil k).q

/-- The information merged on the pencil of `k`. -/
noncomputable def merged (k : Fin d → ℝ) : ℝ := (Hc.pencil k).hist.mergedInfo (Hc.pencil k).p (Hc.pencil k).q

/-- The heat the record of the pencil of `k` exports. -/
noncomputable def heat (k : Fin d → ℝ) : ℝ := (Hc.pencil k).hist.heat (Hc.pencil k).p (Hc.pencil k).q

/-- **THEOREM**. The record's capacity grows by `ln 2 × σ δA` on every null generator. -/
theorem growth_eq {k : Fin d → ℝ} (hk : IsNull k) :
    (Hc.pencil k).hist.cap (Hc.pencil k).q - (Hc.pencil k).hist.cap (Hc.pencil k).p =
      Real.log 2 * (C.σ * H.deltaA k) := by
  rw [Hc.capacity_start k hk, Hc.capacity_stop k hk, ← C.gained_eq hk, CrossSection.gained]
  ring

/-- **THEOREM**. On a null generator the balance is the statement that the record's capacity grows
by exactly the information it absorbs. -/
theorem balance_at_iff {k : Fin d → ℝ} (hk : IsNull k) :
    L.bits k = C.gained k ↔
      (Hc.pencil k).hist.cap (Hc.pencil k).q - (Hc.pencil k).hist.cap (Hc.pencil k).p =
        (Hc.pencil k).hist.condInfo (Hc.pencil k).p (Hc.pencil k).q := by
  rw [Hc.growth_eq hk, Hc.labels_are_lost k hk, C.gained_eq hk]
  have hl := (Real.log_pos one_lt_two).ne'
  constructor
  · intro h; rw [h]
  · intro h; exact (mul_left_cancel₀ hl h).symm

/-- **THEOREM** (the balance, exactly). If the record is saturated at the start of every null
pencil, the balance holds exactly when on every null generator the record's deficit at the end
equals the information it merged. -/
theorem balance_iff (hs : ∀ k, IsNull k → Hc.SaturatedStart k) :
    RegistrationBalance L C ↔ ∀ k, IsNull k → Hc.deficitStop k = Hc.merged k :=
  forall_congr' fun k => forall_congr' fun hk =>
    (Hc.balance_at_iff hk).trans ((Hc.pencil k).hist.growth_eq_info_iff (Hc.pencil k).hpq (hs k hk))

/-- **THEOREM** (i, the balance derived). If on every null generator the horizon record is
saturated at both ends and merges nothing, the balance holds. -/
theorem balance_of_saturated_mergeFree
    (h : ∀ k, IsNull k → Hc.SaturatedStart k ∧ Hc.SaturatedStop k ∧ Hc.MergeFree k) :
    RegistrationBalance L C := fun k hk =>
  (Hc.balance_at_iff hk).2 <| (Hc.pencil k).hist.growth_eq_info_of_saturated_mergeFree
    (Hc.pencil k).hpq (h k hk).1 (h k hk).2.1 (h k hk).2.2

/-- **THEOREM**. Saturated at the start and merge-free on every null pencil: the balance holds
exactly when the record is saturated at the end of every null pencil. -/
theorem balance_iff_saturated_of_mergeFree (hs : ∀ k, IsNull k → Hc.SaturatedStart k)
    (hm : ∀ k, IsNull k → Hc.MergeFree k) :
    RegistrationBalance L C ↔ ∀ k, IsNull k → Hc.SaturatedStop k :=
  forall_congr' fun k => forall_congr' fun hk => (Hc.balance_at_iff hk).trans
    ((Hc.pencil k).hist.growth_eq_info_iff_saturated (Hc.pencil k).hpq (hs k hk) (hm k hk))

/-- **THEOREM**. Saturated at both ends of every null pencil: the balance holds exactly when no
null pencil's record merges. -/
theorem balance_iff_mergeFree_of_saturated (hs : ∀ k, IsNull k → Hc.SaturatedStart k)
    (hq : ∀ k, IsNull k → Hc.SaturatedStop k) :
    RegistrationBalance L C ↔ ∀ k, IsNull k → Hc.MergeFree k :=
  forall_congr' fun k => forall_congr' fun hk => (Hc.balance_at_iff hk).trans
    ((Hc.pencil k).hist.growth_eq_info_iff_mergeFree (Hc.pencil k).hpq (hs k hk) (hq k hk))

/-- **THEOREM** (the record's heat). Saturated at the start of the pencil of a null `k`, the record
exports at least `k_B T ln 2 (bits − σ δA)`. -/
theorem heat_ge {k : Fin d → ℝ} (hk : IsNull k) (hs : Hc.SaturatedStart k) :
    (Hc.pencil k).bath.kT * (Real.log 2 * (L.bits k - C.σ * H.deltaA k)) ≤ Hc.heat k := by
  have h := (Hc.pencil k).hist.heat_ge_info_sub_growth (Hc.pencil k).hpq hs
  rw [Hc.growth_eq hk, Hc.labels_are_lost k hk] at h
  unfold heat
  linarith [h, show Real.log 2 * L.bits k - Real.log 2 * (C.σ * H.deltaA k) =
    Real.log 2 * (L.bits k - C.σ * H.deltaA k) by ring]

/-- **THEOREM** (where the area shrinks). Saturated at the start of the pencil of a null `k` with
`δA < 0`: the record merges and exports at least `k_B T ln 2 (bits + σ |δA|) > 0`. -/
theorem heat_ge_of_shrinking {k : Fin d → ℝ} (hk : IsNull k) (hs : Hc.SaturatedStart k)
    (hA : H.deltaA k < 0) :
    ¬ Hc.MergeFree k ∧
      (Hc.pencil k).bath.kT * (Real.log 2 * (L.bits k + C.σ * |H.deltaA k|)) ≤ Hc.heat k ∧
      0 < Hc.heat k := by
  have hl := Real.log_pos one_lt_two
  have hb := L.bits_nonneg k
  have hlt : (Hc.pencil k).hist.cap (Hc.pencil k).q - (Hc.pencil k).hist.cap (Hc.pencil k).p <
      (Hc.pencil k).hist.condInfo (Hc.pencil k).p (Hc.pencil k).q := by
    rw [Hc.growth_eq hk, Hc.labels_are_lost k hk]
    have : C.σ * H.deltaA k < 0 := mul_neg_of_pos_of_neg C.σ_pos hA
    nlinarith
  obtain ⟨hm, -, -, hpos⟩ := (Hc.pencil k).hist.merges_of_growth_lt (Hc.pencil k).hpq hs hlt
  refine ⟨hm, ?_, hpos⟩
  have h := Hc.heat_ge hk hs
  rw [abs_of_neg hA]
  linarith [h, show L.bits k - C.σ * H.deltaA k = L.bits k + C.σ * -H.deltaA k by ring]

/-- **THEOREM** (obstruction: a finite record cannot carry the area on the whole null cone). If on
every null generator the record's capacities at both ends are logarithms of natural numbers (the
record has finitely many states), then `δA = 0` on every null generator. The capacity growth
`ln b − ln a` takes countably many values, while `δA (t k) = t² δA k` takes uncountably many. -/
theorem deltaA_eq_zero_of_finite
    (hfin : ∀ k, IsNull k → ∃ a b : ℕ, (Hc.pencil k).hist.cap (Hc.pencil k).p = Real.log a ∧
      (Hc.pencil k).hist.cap (Hc.pencil k).q = Real.log b) :
    ∀ k, IsNull k → H.deltaA k = 0 := by
  intro k hk
  by_contra hA
  set S : Set ℝ := Set.range (fun ab : ℕ × ℕ => Real.log ab.2 - Real.log ab.1)
  have hS : S.Countable := Set.countable_range _
  set g : ℝ → ℝ := fun s => Real.log 2 * (C.σ * (Real.exp (2 * s) * H.deltaA k))
  have hmaps : Set.MapsTo g Set.univ S := by
    intro s _
    have ht : Real.exp s ≠ 0 := (Real.exp_pos s).ne'
    obtain ⟨htk, hδ⟩ := deltaA_smul H hk ht
    obtain ⟨a, b, ha, hb⟩ := hfin _ htk
    have hg := Hc.growth_eq htk
    rw [ha, hb, hδ] at hg
    refine ⟨(a, b), ?_⟩
    simp only [g]
    rw [hg, show Real.exp (2 * s) = Real.exp s ^ 2 by
      rw [← Real.exp_nat_mul]; norm_num]
  have hinj : Set.InjOn g Set.univ := by
    intro s₁ _ s₂ _ h
    have hc : Real.log 2 * C.σ * H.deltaA k ≠ 0 :=
      mul_ne_zero (mul_ne_zero (Real.log_pos one_lt_two).ne' C.σ_pos.ne') hA
    have : Real.exp (2 * s₁) = Real.exp (2 * s₂) := by
      have h' : (Real.log 2 * C.σ * H.deltaA k) * Real.exp (2 * s₁) =
          (Real.log 2 * C.σ * H.deltaA k) * Real.exp (2 * s₂) := by
        simp only [g] at h; linarith
      exact mul_left_cancel₀ hc h'
    have := Real.exp_injective this
    linarith
  exact Cardinal.not_countable_real (hmaps.countable_of_injOn hinj hS)

/-- **THEOREM** (what the finite case leaves). With finite records on every null pencil, the
balance holds only where nothing is lost and the area does not change on any null generator. -/
theorem balance_finite_trivial
    (hfin : ∀ k, IsNull k → ∃ a b : ℕ, (Hc.pencil k).hist.cap (Hc.pencil k).p = Real.log a ∧
      (Hc.pencil k).hist.cap (Hc.pencil k).q = Real.log b)
    (hB : RegistrationBalance L C) : ∀ k, IsNull k → L.bits k = 0 ∧ H.deltaA k = 0 := by
  intro k hk
  have hA := Hc.deltaA_eq_zero_of_finite hfin k hk
  refine ⟨?_, hA⟩
  rw [hB k hk, C.gained_eq hk, hA, mul_zero]

end HorizonCut

/-! ## Einstein's equation and the horizon record -/

section Capstone

variable {ι : Type*}

/-- **THEOREM** (capstone: Einstein's equation as the horizon record's ledger). On a connected
region `M` of dimension `d ≥ 3` with `SpacetimeHorizonField` (Jacobson's geometric fields,
conservation, the contracted Bianchi identity, metric compatibility, connectedness), suppose at
every point `x`:
1. `L x : LostRegistrars`, with the named flux identification, emitters at `T_U` (`k_B = 1`),
   reversible;
2. `C x : CrossSection`, with the named density and area change, one `σ > 0` for all points;
3. `Hc x : HorizonCut (L x) (C x)`, with the named one-bit-per-registrar capacity and
   lost-label identification;
4. the record of every null pencil is saturated at its start (`SaturatedStart`, named).
Then Einstein's equation `R − ½ (tr R) G + Λ G = (2π / ħ σ ln 2) T` holds at every point for some
`Λ` exactly when, at every point and on every null generator, the record's deficit at the end of
the pencil equals the information it merged. -/
theorem einstein_iff_deficit_eq_merged {M : Type*} (hd : 3 ≤ d) (F : SpacetimeHorizonField M d)
    (L : ∀ x, LostRegistrars (F.horizon x) ι) (C : ∀ x, CrossSection (F.horizon x)) {σ : ℝ}
    (hσ : 0 < σ) (hCσ : ∀ x, (C x).σ = σ) (hR : ∀ x, (L x).Reversible)
    (Hc : ∀ x, HorizonCut (L x) (C x))
    (hs : ∀ x k, IsNull k → (Hc x).SaturatedStart k) :
    (∃ Λ : ℝ, ∀ x : M,
        F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d +
          Λ • minkowskiMatrix d = couplingConstant F.ħ (σ * Real.log 2) • F.T x) ↔
      ∀ x k, IsNull k → (Hc x).deficitStop k = (Hc x).merged k :=
  (balance_iff_einstein hd F L C hσ hCσ hR).symm.trans
    (forall_congr' fun x => (Hc x).balance_iff (hs x))

/-- **THEOREM** (capstone, the sufficient condition). Hypotheses 1–3 of
`einstein_iff_deficit_eq_merged`, and at every point and on every null generator the horizon
record saturated at both ends of the pencil and merge-free: then Einstein's equation with some
`Λ` and coupling `2π / (ħ σ ln 2)` holds at every point. -/
theorem einstein_of_saturated_mergeFree {M : Type*} (hd : 3 ≤ d) (F : SpacetimeHorizonField M d)
    (L : ∀ x, LostRegistrars (F.horizon x) ι) (C : ∀ x, CrossSection (F.horizon x)) {σ : ℝ}
    (hσ : 0 < σ) (hCσ : ∀ x, (C x).σ = σ) (hR : ∀ x, (L x).Reversible)
    (Hc : ∀ x, HorizonCut (L x) (C x))
    (h : ∀ x k, IsNull k →
      (Hc x).SaturatedStart k ∧ (Hc x).SaturatedStop k ∧ (Hc x).MergeFree k) :
    ∃ Λ : ℝ, ∀ x : M,
        F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d +
          Λ • minkowskiMatrix d = couplingConstant F.ħ (σ * Real.log 2) • F.T x :=
  (balance_iff_einstein hd F L C hσ hCσ hR).1 fun x =>
    (Hc x).balance_of_saturated_mergeFree (h x)

/-- **THEOREM** (capstone, merge-free horizon). Hypotheses 1–4 of
`einstein_iff_deficit_eq_merged`, and every null pencil's record merge-free (named): Einstein's
equation holds exactly when every null pencil's record is saturated at its end. -/
theorem einstein_iff_saturated_of_mergeFree {M : Type*} (hd : 3 ≤ d)
    (F : SpacetimeHorizonField M d)
    (L : ∀ x, LostRegistrars (F.horizon x) ι) (C : ∀ x, CrossSection (F.horizon x)) {σ : ℝ}
    (hσ : 0 < σ) (hCσ : ∀ x, (C x).σ = σ) (hR : ∀ x, (L x).Reversible)
    (Hc : ∀ x, HorizonCut (L x) (C x))
    (hs : ∀ x k, IsNull k → (Hc x).SaturatedStart k)
    (hm : ∀ x k, IsNull k → (Hc x).MergeFree k) :
    (∃ Λ : ℝ, ∀ x : M,
        F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d +
          Λ • minkowskiMatrix d = couplingConstant F.ħ (σ * Real.log 2) • F.T x) ↔
      ∀ x k, IsNull k → (Hc x).SaturatedStop k :=
  (balance_iff_einstein hd F L C hσ hCσ hR).symm.trans
    (forall_congr' fun x => (Hc x).balance_iff_saturated_of_mergeFree (hs x) (hm x))

/-- **THEOREM** (capstone, saturated horizon). Hypotheses 1–4 of
`einstein_iff_deficit_eq_merged`, and every null pencil's record saturated at its end (named):
Einstein's equation holds exactly when no null pencil's record merges. -/
theorem einstein_iff_mergeFree_of_saturated {M : Type*} (hd : 3 ≤ d)
    (F : SpacetimeHorizonField M d)
    (L : ∀ x, LostRegistrars (F.horizon x) ι) (C : ∀ x, CrossSection (F.horizon x)) {σ : ℝ}
    (hσ : 0 < σ) (hCσ : ∀ x, (C x).σ = σ) (hR : ∀ x, (L x).Reversible)
    (Hc : ∀ x, HorizonCut (L x) (C x))
    (hs : ∀ x k, IsNull k → (Hc x).SaturatedStart k)
    (hq : ∀ x k, IsNull k → (Hc x).SaturatedStop k) :
    (∃ Λ : ℝ, ∀ x : M,
        F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d +
          Λ • minkowskiMatrix d = couplingConstant F.ħ (σ * Real.log 2) • F.T x) ↔
      ∀ x k, IsNull k → (Hc x).MergeFree k :=
  (balance_iff_einstein hd F L C hσ hCσ hR).symm.trans
    (forall_congr' fun x => (Hc x).balance_iff_mergeFree_of_saturated (hs x) (hq x))

/-- **THEOREM** (capstone in the named hypotheses). Hypotheses 1–3 of
`einstein_iff_deficit_eq_merged`, `HorizonSaturated` and `HorizonMergeFree` at every point:
Einstein's equation with some `Λ` and coupling `2π / (ħ σ ln 2)` holds at every point. -/
theorem einstein_of_horizonSaturated_mergeFree {M : Type*} (hd : 3 ≤ d)
    (F : SpacetimeHorizonField M d)
    (L : ∀ x, LostRegistrars (F.horizon x) ι) (C : ∀ x, CrossSection (F.horizon x)) {σ : ℝ}
    (hσ : 0 < σ) (hCσ : ∀ x, (C x).σ = σ) (hR : ∀ x, (L x).Reversible)
    (Hc : ∀ x, HorizonCut (L x) (C x)) (hS : ∀ x, (Hc x).HorizonSaturated)
    (hM : ∀ x, (Hc x).HorizonMergeFree) :
    ∃ Λ : ℝ, ∀ x : M,
        F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d +
          Λ • minkowskiMatrix d = couplingConstant F.ħ (σ * Real.log 2) • F.T x :=
  einstein_of_saturated_mergeFree hd F L C hσ hCσ hR Hc fun x k hk =>
    ⟨(hS x k hk).1, (hS x k hk).2, hM x k hk⟩

end Capstone

/-! ## What fixes σ -/

/-- **THEOREM** (σ enters only with ħ). The coupling of the field equation at `η = σ ln 2` is
`2π / ((ħ σ) ln 2)`. -/
theorem couplingConstant_density (ħ σ : ℝ) :
    couplingConstant ħ (σ * Real.log 2) = 2 * Real.pi / ((ħ * σ) * Real.log 2) := by
  unfold couplingConstant; ring_nf

/-- **THEOREM** (no scale for σ from ħ alone). Rescaling `ħ ↦ λ ħ` and `σ ↦ σ / λ` leaves the
coupling unchanged: the field equations of this module fix `ħ σ`, not `σ`. -/
theorem couplingConstant_rescale (ħ σ : ℝ) {l : ℝ} (hl : l ≠ 0) :
    couplingConstant (l * ħ) (σ / l * Real.log 2) = couplingConstant ħ (σ * Real.log 2) := by
  unfold couplingConstant
  rw [show l * ħ * (σ / l * Real.log 2) = ħ * (σ * Real.log 2) by field_simp]

end Unification.RegistrationCore.HorizonPencil

#print axioms Unification.RegistrationCore.shannonEntropy_push_eq_iff_injOn
#print axioms Unification.RegistrationCore.HorizonRecord.ofStates_cap
#print axioms Unification.RegistrationCore.HorizonRecord.deficit_nonneg
#print axioms Unification.RegistrationCore.HorizonRecord.saturated_iff
#print axioms Unification.RegistrationCore.HorizonRecord.record_succ
#print axioms Unification.RegistrationCore.HorizonRecord.merged_nonneg
#print axioms Unification.RegistrationCore.HorizonRecord.merged_eq_zero_iff_injOn
#print axioms Unification.RegistrationCore.HorizonRecord.mergedInfo_nonneg
#print axioms Unification.RegistrationCore.HorizonRecord.mergeFree_iff
#print axioms Unification.RegistrationCore.HorizonRecord.mergeFree_iff_injOn
#print axioms Unification.RegistrationCore.HorizonRecord.entropy_succ
#print axioms Unification.RegistrationCore.HorizonRecord.entropy_gain_eq
#print axioms Unification.RegistrationCore.HorizonRecord.growth_sub_info_eq
#print axioms Unification.RegistrationCore.HorizonRecord.heat_ge_merged
#print axioms Unification.RegistrationCore.HorizonRecord.growth_eq_info_of_saturated_mergeFree
#print axioms Unification.RegistrationCore.HorizonRecord.growth_eq_info_iff
#print axioms Unification.RegistrationCore.HorizonRecord.growth_eq_info_iff_saturated
#print axioms Unification.RegistrationCore.HorizonRecord.growth_eq_info_iff_mergeFree
#print axioms Unification.RegistrationCore.HorizonRecord.heat_ge_info_sub_growth
#print axioms Unification.RegistrationCore.HorizonRecord.merges_of_growth_lt
#print axioms Unification.RegistrationCore.HorizonRecord.unsaturated_of_growth_gt
#print axioms Unification.RegistrationCore.pushDist_const
#print axioms Unification.RegistrationCore.balance_without_saturation
#print axioms Unification.RegistrationCore.HorizonPencil.HorizonCut.growth_eq
#print axioms Unification.RegistrationCore.HorizonPencil.HorizonCut.balance_at_iff
#print axioms Unification.RegistrationCore.HorizonPencil.HorizonCut.balance_iff
#print axioms Unification.RegistrationCore.HorizonPencil.HorizonCut.balance_of_saturated_mergeFree
#print axioms Unification.RegistrationCore.HorizonPencil.HorizonCut.balance_iff_saturated_of_mergeFree
#print axioms Unification.RegistrationCore.HorizonPencil.HorizonCut.balance_iff_mergeFree_of_saturated
#print axioms Unification.RegistrationCore.HorizonPencil.HorizonCut.heat_ge
#print axioms Unification.RegistrationCore.HorizonPencil.HorizonCut.heat_ge_of_shrinking
#print axioms Unification.RegistrationCore.HorizonPencil.HorizonCut.deltaA_eq_zero_of_finite
#print axioms Unification.RegistrationCore.HorizonPencil.HorizonCut.balance_finite_trivial
#print axioms Unification.RegistrationCore.HorizonPencil.einstein_iff_deficit_eq_merged
#print axioms Unification.RegistrationCore.HorizonPencil.einstein_of_saturated_mergeFree
#print axioms Unification.RegistrationCore.HorizonPencil.einstein_iff_saturated_of_mergeFree
#print axioms Unification.RegistrationCore.HorizonPencil.einstein_iff_mergeFree_of_saturated
#print axioms Unification.RegistrationCore.HorizonPencil.einstein_of_horizonSaturated_mergeFree
#print axioms Unification.RegistrationCore.HorizonPencil.couplingConstant_density
#print axioms Unification.RegistrationCore.HorizonPencil.couplingConstant_rescale
