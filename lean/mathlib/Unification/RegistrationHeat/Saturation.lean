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
  `k ↦ t k`.
* (capstone) `einstein_iff_deficit_eq_merged`, `einstein_of_saturated_mergeFree`,
  `einstein_iff_saturated_of_mergeFree`, `einstein_iff_mergeFree_of_saturated`: composed with
  `balance_iff_einstein`.
* (σ) `couplingConstant_density`: `σ` enters the field equation only through `ħ σ`.

**NOT SHOWN.** That the horizon record is saturated, or merge-free: both are inputs, named
`Saturated` and `MergeFree`. That a real-valued capacity (`entropy_le` for a capacity that is not
`ln` of a state count) is the capacity of a physical record. That the hypotheses of the capstone
can hold together with nonzero bits. A value of `σ`.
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

end

end Unification.RegistrationCore
