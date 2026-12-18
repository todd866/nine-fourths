import Unification.RegistrationHeat.Collapse
import Unification.MergingRecord

/-!
# A record of finite capacity: label information in, merges forced, heat paid

The information a collapse adds is a label (which block, which collision class). The record that
receives it is low-dimensional: it has finitely many states. This module counts what follows from
that alone, with the second law (`Landauer.ThermodynamicProcess`) as the only physical input.

**Entropy bookkeeping** (Shannon, finite).
* `shannonEntropy_push_le`: coarse-graining never raises entropy, `H(f₊ p) ≤ H(p)`.
* `shannonEntropy_le_add_marginals`: subadditivity, `H(J) ≤ H(J₁) + H(J₂)` for a joint
  distribution and its two marginals.

**A label enters a record** (`absorb_heat_ge`, `absorb_heat_ge_label`). A step takes the joint
distribution `J` of (record content, arriving label) to the record after absorbing the label, a
distribution on the record's `|R|` states, with the label's carrier left at a fixed state. Every
second-law process that does this exports at least `k_B T (H(J) − H(record after))`, hence at
least `k_B T (H(label) − ln |R|)`. Nothing about resetting a pointer to a standard state is
assumed: the bound is what the record's capacity forces.

**Pigeonhole** (`not_injective_of_card_lt`). A record with fewer states than labels cannot absorb
the labels injectively: some distinct labels are merged.

**The bilinear whole** (`unregisteredBits_ge_of_card_le`, `readout_heat_ge_exponent`). For the
`n³` index triples of the `n × n × n` whole read into a record of at most `n ^ w` cells, the
readout leaves at least `(3 − w) log₂ n` bits unregistered; the readout cut's count advances by at
least that much (`readout_elapsed_ge_exponent`) and every process that implements the readout pays
at least `k_B T ln 2 · (3 − w) log₂ n` (`collapse_heat_ge`). At `w = 9/4`, `(3/4) log₂ n`.

**A history that keeps dephasing** (`RecordHistory`, `RecordHistory.heat_ge`). At every step a
fresh label enters the same record. With the label independent of what the record holds
(`fresh`, the named hypothesis: new information comes from upstream), the heat exported between
two moments is at least `k_B T` times the label information added minus the change in the record's
entropy; since the record's entropy lies between `0` and `ln |R|`, the deficit against the label
information is at most `k_B T ln |R|` over the whole history, however long it runs
(`heat_ge_sub_capacity`). For uniform labels on the `n³` triples and `|R| ≤ n ^ w`, `t` steps
export at least `k_B T (3t − w) ln n` (`heat_ge_triples`).
-/

namespace Unification.RegistrationCore

open Landauer Finset

/-! ## Entropy of a coarse-graining and subadditivity -/

section Entropy

variable {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] [DecidableEq Ω']

theorem pushDist_prob (f : Ω → Ω') (p : ProbDist Ω) (y : Ω') :
    (pushDist f p).prob y = ∑ x ∈ univ.filter (fun x => f x = y), p.prob x := rfl

theorem le_pushDist_prob (f : Ω → Ω') (p : ProbDist Ω) (x : Ω) :
    p.prob x ≤ (pushDist f p).prob (f x) := by
  rw [pushDist_prob]
  exact Finset.single_le_sum (f := p.prob) (fun z _ => p.nonneg z)
    (Finset.mem_filter.2 ⟨Finset.mem_univ x, rfl⟩)

/-- `H(f₊ p) = −Σₓ p(x) ln (f₊ p)(f x)`. -/
theorem shannonEntropy_push_eq (f : Ω → Ω') (p : ProbDist Ω) :
    shannonEntropy (pushDist f p) =
      ∑ x, -(p.prob x * Real.log ((pushDist f p).prob (f x))) := by
  unfold shannonEntropy
  have : ∀ y, Real.negMulLog ((pushDist f p).prob y) =
      ∑ x ∈ univ.filter (fun x => f x = y),
        -(p.prob x * Real.log ((pushDist f p).prob (f x))) := by
    intro y
    rw [Real.negMulLog, neg_mul, pushDist_prob, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [(Finset.mem_filter.1 hx).2]
    rfl
  simp_rw [this]
  exact Finset.sum_fiberwise univ f (fun x => -(p.prob x * Real.log ((pushDist f p).prob (f x))))

/-- **THEOREM** (coarse-graining loses entropy). `H(f₊ p) ≤ H(p)`. -/
theorem shannonEntropy_push_le (f : Ω → Ω') (p : ProbDist Ω) :
    shannonEntropy (pushDist f p) ≤ shannonEntropy p := by
  rw [shannonEntropy_push_eq]
  unfold shannonEntropy
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Real.negMulLog]
  rcases (p.nonneg x).eq_or_lt with h0 | hpos
  · rw [← h0]; simp
  · have hle := le_pushDist_prob f p x
    have := Real.log_le_log hpos hle
    nlinarith

/-- The first marginal of a joint distribution. -/
noncomputable def fstDist {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (J : ProbDist (α × β)) : ProbDist α := pushDist Prod.fst J

/-- The second marginal of a joint distribution. -/
noncomputable def sndDist {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (J : ProbDist (α × β)) : ProbDist β := pushDist Prod.snd J

/-- **THEOREM** (subadditivity). `H(J) ≤ H(J₁) + H(J₂)`. -/
theorem shannonEntropy_le_add_marginals {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (J : ProbDist (α × β)) :
    shannonEntropy J ≤ shannonEntropy (fstDist J) + shannonEntropy (sndDist J) := by
  set P := fstDist J
  set Q := sndDist J
  have hP : shannonEntropy P = ∑ x, -(J.prob x * Real.log (P.prob x.1)) :=
    shannonEntropy_push_eq Prod.fst J
  have hQ : shannonEntropy Q = ∑ x, -(J.prob x * Real.log (Q.prob x.2)) :=
    shannonEntropy_push_eq Prod.snd J
  -- Gibbs: termwise `J ln (P Q / J) ≤ P Q − J`.
  have hterm : ∀ x : α × β,
      Real.negMulLog (J.prob x) - (-(J.prob x * Real.log (P.prob x.1)) +
        -(J.prob x * Real.log (Q.prob x.2))) ≤ P.prob x.1 * Q.prob x.2 - J.prob x := by
    intro x
    have hPx : J.prob x ≤ P.prob x.1 := le_pushDist_prob Prod.fst J x
    have hQx : J.prob x ≤ Q.prob x.2 := le_pushDist_prob Prod.snd J x
    rcases (J.nonneg x).eq_or_lt with h0 | hpos
    · rw [← h0]
      simp only [Real.negMulLog_zero, zero_mul, neg_zero, add_zero, sub_zero]
      exact mul_nonneg (P.nonneg _) (Q.nonneg _)
    · have hPp : 0 < P.prob x.1 := hpos.trans_le hPx
      have hQp : 0 < Q.prob x.2 := hpos.trans_le hQx
      have hr : 0 < P.prob x.1 * Q.prob x.2 / J.prob x := by positivity
      have hlog := Real.log_le_sub_one_of_pos hr
      rw [Real.log_div (by positivity) hpos.ne', Real.log_mul hPp.ne' hQp.ne'] at hlog
      have h2 : J.prob x * (Real.log (P.prob x.1) + Real.log (Q.prob x.2) - Real.log (J.prob x))
          ≤ J.prob x * (P.prob x.1 * Q.prob x.2 / J.prob x - 1) :=
        mul_le_mul_of_nonneg_left hlog hpos.le
      have h3 : J.prob x * (P.prob x.1 * Q.prob x.2 / J.prob x - 1) =
          P.prob x.1 * Q.prob x.2 - J.prob x := by field_simp
      rw [Real.negMulLog]
      nlinarith
  have hsum := Finset.sum_le_sum fun x (_ : x ∈ (univ : Finset (α × β))) => hterm x
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← hP, ← hQ] at hsum
  have hPQ : ∑ x : α × β, P.prob x.1 * Q.prob x.2 = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, Q.sum_eq_one, mul_one, P.sum_eq_one]
  rw [hPQ, J.sum_eq_one] at hsum
  unfold shannonEntropy at hsum ⊢
  linarith

end Entropy

/-! ## A label enters a record of finite capacity -/

section Absorb

variable {R β : Type*} [Fintype R] [DecidableEq R] [Fintype β] [DecidableEq β]

/-- **THEOREM** (the record step's heat). A second-law process that takes the joint distribution
`J` of (record content, arriving label) to the record after absorbing the label, `absorb₊ J`, with
the label's carrier at `slot`, exports at least `k_B T (H(J) − H(absorb₊ J))`. -/
theorem absorb_heat_ge {bath : ThermalBath} (J : ProbDist (R × β)) (absorb : R × β → R)
    (slot : β) (proc : ThermodynamicProcess (Ω := R × β) bath) (hinit : proc.initial = J)
    (hfinal : proc.final = (pushDist absorb J).prod (ProbDist.pointMass slot)) :
    bath.kT * (shannonEntropy J - shannonEntropy (pushDist absorb J)) ≤ proc.heat := by
  have h := heat_ge_of_second_law proc
  rwa [hinit, hfinal, shannonEntropy_prod, shannonEntropy_pointMass, add_zero] at h

/-- **THEOREM** (capacity forces heat). The same process exports at least
`k_B T (H(label) − ln |R|)`: label information beyond the record's capacity is merged, and each
merged nat costs `k_B T`. -/
theorem absorb_heat_ge_label {bath : ThermalBath} (J : ProbDist (R × β)) (absorb : R × β → R)
    (slot : β) (proc : ThermodynamicProcess (Ω := R × β) bath) (hinit : proc.initial = J)
    (hfinal : proc.final = (pushDist absorb J).prod (ProbDist.pointMass slot)) :
    bath.kT * (shannonEntropy (sndDist J) - Real.log (Fintype.card R : ℝ)) ≤ proc.heat := by
  have h := absorb_heat_ge J absorb slot proc hinit hfinal
  have h1 : shannonEntropy (sndDist J) ≤ shannonEntropy J := shannonEntropy_push_le Prod.snd J
  have h2 : shannonEntropy (pushDist absorb J) ≤ Real.log (Fintype.card R : ℝ) :=
    shannonEntropy_le_log_card _
  have := bath.kT_pos
  nlinarith

omit [DecidableEq R] [DecidableEq β] in
/-- **THEOREM** (pigeonhole). A record with fewer states than labels cannot hold the labels apart:
from any record state, two distinct labels are absorbed into the same state. -/
theorem not_injective_of_card_lt (absorb : R × β → R) (hcard : Fintype.card R < Fintype.card β)
    (r : R) : ¬ Function.Injective (fun b => absorb (r, b)) := fun hinj =>
  absurd (Fintype.card_le_of_injective _ hinj) (not_le.2 hcard)

end Absorb

/-! ## The `n × n × n` whole read into `n ^ w` cells -/

section Exponent

open MergingRecord NineFourthsTime TimeFromReversibleWhole

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem logb_two_rpow_natCast {n : ℕ} (hn : 0 < n) (w : ℝ) :
    Real.logb 2 ((n : ℝ) ^ w) = w * Real.logb 2 (n : ℝ) :=
  Real.logb_rpow_eq_mul_logb_of_pos (Nat.cast_pos.2 hn)

/-- **THEOREM** (cubic in, `w` registered). A readout of the `n³` triples into a record of at most
`n ^ w` cells leaves at least `(3 − w) log₂ n` bits unregistered. -/
theorem unregisteredBits_ge_of_card_le {n : ℕ} (hn : 0 < n) {w : ℝ} (f : Triple n → κ)
    (hcap : (Fintype.card κ : ℝ) ≤ (n : ℝ) ^ w) :
    (3 - w) * Real.logb 2 (n : ℝ) ≤ unregisteredBits f := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hreg : (registrations f : ℝ) ≤ (n : ℝ) ^ w :=
    le_trans (by exact_mod_cast Finset.card_le_univ (written f)) hcap
  have hpos : (0 : ℝ) < registrations f := by exact_mod_cast registrations_pos f
  have hlog : Real.logb 2 (registrations f : ℝ) ≤ w * Real.logb 2 (n : ℝ) := by
    rw [← logb_two_rpow_natCast hn w]
    exact Real.logb_le_logb_of_le one_lt_two hpos hreg
  unfold unregisteredBits
  rw [NineFourthsTime.card_triple n, Nat.cast_pow, Real.logb_pow]
  push_cast
  linarith

/-- **THEOREM** (a merge is forced). For `n ≥ 2` and `w < 3`, no readout of the `n³` triples into
at most `n ^ w` cells is injective. -/
theorem not_injective_of_exponent_lt {n : ℕ} (hn : 2 ≤ n) {w : ℝ} (hw : w < 3) (f : Triple n → κ)
    (hcap : (Fintype.card κ : ℝ) ≤ (n : ℝ) ^ w) : ¬ Function.Injective f := by
  intro hinj
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have h := unregisteredBits_ge_of_card_le (by omega) f hcap
  rw [(unregisteredBits_eq_zero_iff f).2 hinj] at h
  have hl : 0 < Real.logb 2 (n : ℝ) :=
    Real.logb_pos one_lt_two (by exact_mod_cast (show 1 < n by omega))
  nlinarith

/-- **THEOREM** (the readout cut ticks at least `(3 − w) log₂ n`). -/
theorem readout_elapsed_ge_exponent {n : ℕ} (hn : 0 < n) {w : ℝ} (f : Triple n → κ)
    (hcap : (Fintype.card κ : ℝ) ≤ (n : ℝ) ^ w) :
    (3 - w) * Real.logb 2 (n : ℝ) ≤ (readoutCount f).elapsed 1 2 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [readout_elapsed_eq]
  exact unregisteredBits_ge_of_card_le hn f hcap

/-- **THEOREM** (Landauer for the forced merge). Every process that carries out the readout step
of the readout cut exports at least `k_B T ln 2 · (3 − w) log₂ n`. -/
theorem readout_heat_ge_exponent {bath : ThermalBath} {n : ℕ} (hn : 0 < n) {w : ℝ}
    (f : Triple n → κ) (hcap : (Fintype.card κ : ℝ) ≤ (n : ℝ) ^ w)
    (proc : ThermodynamicProcess (Ω := MergingRecord.Mem (Triple n) κ) bath)
    (himp : Implements ⟨(phaseWhole (Triple n)).T⟩ (readoutCut f) none 1 none proc) :
    bath.kT * Real.log 2 * ((3 - w) * Real.logb 2 (n : ℝ)) ≤ proc.heat := by
  have h := collapse_heat_ge _ _ _ _ _ proc himp
  rw [readout_mergedBits_eq] at h
  have h2 := unregisteredBits_ge_of_card_le hn f hcap
  have : 0 < bath.kT * Real.log 2 := mul_pos bath.kT_pos (Real.log_pos one_lt_two)
  nlinarith

end Exponent

/-! ## A history that keeps dephasing -/

section History

variable {R β : Type*} [Fintype R] [DecidableEq R] [Fintype β] [DecidableEq β]

/-- A record of states `R` that receives a label from `β` at every step. At step `k` the record
holds `record k`, the label `label k` arrives, a second-law process `proc k` absorbs it
(`absorb k`), and the label's carrier is left at `slot`.

**NAMED HYPOTHESIS** (`fresh`): the arriving label is independent of the record's content; the
process starts from the product distribution. This is premise 7 in the form used here: what
injects new information is upstream of what is registered. -/
structure RecordHistory (bath : ThermalBath) (R β : Type*) [Fintype R] [DecidableEq R]
    [Fintype β] [DecidableEq β] where
  /-- The record's content before step `k`. -/
  record : ℕ → ProbDist R
  /-- The label arriving at step `k`. -/
  label : ℕ → ProbDist β
  /-- The record after absorbing the label. -/
  absorb : ℕ → R × β → R
  /-- Where the label's carrier is left once the label has entered the record. -/
  slot : β
  /-- The process carrying out step `k`. -/
  proc : ℕ → ThermodynamicProcess (Ω := R × β) bath
  /-- **Fresh labels.** -/
  fresh : ∀ k, (proc k).initial = (record k).prod (label k)
  final_eq : ∀ k, (proc k).final = (record (k + 1)).prod (ProbDist.pointMass slot)
  rec_succ : ∀ k, record (k + 1) = pushDist (absorb k) ((record k).prod (label k))

namespace RecordHistory

variable {bath : ThermalBath} (Hs : RecordHistory bath R β)

/-- Heat exported from step `p` up to step `q`. -/
noncomputable def heat (p q : ℕ) : ℝ := ∑ k ∈ Finset.Ico p q, (Hs.proc k).heat

/-- Label information that arrives from step `p` up to step `q`, in nats. -/
noncomputable def labelInfo (p q : ℕ) : ℝ := ∑ k ∈ Finset.Ico p q, shannonEntropy (Hs.label k)

theorem step_heat_ge (k : ℕ) :
    bath.kT * (shannonEntropy (Hs.label k) + shannonEntropy (Hs.record k) -
      shannonEntropy (Hs.record (k + 1))) ≤ (Hs.proc k).heat := by
  have h := heat_ge_of_second_law (Hs.proc k)
  simp only [Hs.fresh, Hs.final_eq, shannonEntropy_prod, shannonEntropy_pointMass, add_zero] at h
  linarith

/-- **THEOREM** (the heat of a dephasing history). Between steps `p ≤ q`, heat exported plus
`k_B T` times the record's entropy gain is at least `k_B T` times the label information that
arrived. -/
theorem heat_ge {p q : ℕ} (hpq : p ≤ q) :
    bath.kT * (Hs.labelInfo p q - (shannonEntropy (Hs.record q) - shannonEntropy (Hs.record p))) ≤
      Hs.heat p q := by
  induction q, hpq using Nat.le_induction with
  | base => simp [heat, labelInfo]
  | succ q hpq ih =>
    have hs := Hs.step_heat_ge q
    simp only [heat, labelInfo, Finset.sum_Ico_succ_top hpq] at ih ⊢
    nlinarith

/-- **THEOREM** (the deficit is bounded by the capacity). Over any stretch of the history the heat
falls short of `k_B T ×` the label information by at most `k_B T ln |R|`. -/
theorem heat_ge_sub_capacity {p q : ℕ} (hpq : p ≤ q) :
    bath.kT * (Hs.labelInfo p q - Real.log (Fintype.card R : ℝ)) ≤ Hs.heat p q := by
  have h := Hs.heat_ge hpq
  have h1 := shannonEntropy_le_log_card (Hs.record q)
  have h2 := shannonEntropy_nonneg (Hs.record p)
  have := bath.kT_pos
  nlinarith

/-- **THEOREM** (a full record pays in full). If the record is already at its capacity at step
`p` (entropy `ln |R|`), every later stretch exports at least `k_B T ×` the label information. -/
theorem heat_ge_of_full {p q : ℕ} (hpq : p ≤ q)
    (hfull : shannonEntropy (Hs.record p) = Real.log (Fintype.card R : ℝ)) :
    bath.kT * Hs.labelInfo p q ≤ Hs.heat p q := by
  have h := Hs.heat_ge hpq
  have h1 := shannonEntropy_le_log_card (Hs.record q)
  have := bath.kT_pos
  nlinarith

/-- **THEOREM** (cubic information in, `n ^ w` cells). If every label is uniform on the `n³`
triples and the record has at most `n ^ w` states, `t` steps export at least
`k_B T (3t − w) ln n`. -/
theorem heat_ge_triples {n : ℕ} [NeZero n] {w : ℝ}
    (Ht : RecordHistory bath R (NineFourthsTime.Triple n))
    (huni : ∀ k, Ht.label k = ProbDist.uniformOn Finset.univ Finset.univ_nonempty)
    (hcap : (Fintype.card R : ℝ) ≤ (n : ℝ) ^ w) (t : ℕ) :
    bath.kT * ((3 * t - w) * Real.log (n : ℝ)) ≤ Ht.heat 0 t := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have h := Ht.heat_ge_sub_capacity (Nat.zero_le t)
  have hk : ∀ k, shannonEntropy (Ht.label k) = 3 * Real.log (n : ℝ) := by
    intro k
    rw [huni, shannonEntropy_uniformOn, Finset.card_univ, NineFourthsTime.card_triple,
      Nat.cast_pow, Real.log_pow]
    push_cast; ring
  have hinfo : Ht.labelInfo 0 t = t * (3 * Real.log (n : ℝ)) := by
    simp only [labelInfo, hk, Finset.sum_const, Nat.card_Ico, Nat.sub_zero, nsmul_eq_mul]
  have hRpos : (0 : ℝ) < Fintype.card R := by
    have := (Ht.record 0).card_pos
    exact_mod_cast this
  have hlogR : Real.log (Fintype.card R : ℝ) ≤ w * Real.log (n : ℝ) := by
    rw [← Real.log_rpow (Nat.cast_pos.2 hn)]
    exact Real.log_le_log hRpos hcap
  rw [hinfo] at h
  have hkT := bath.kT_pos
  nlinarith

end RecordHistory

end History

end Unification.RegistrationCore

#print axioms Unification.RegistrationCore.shannonEntropy_push_le
#print axioms Unification.RegistrationCore.shannonEntropy_le_add_marginals
#print axioms Unification.RegistrationCore.absorb_heat_ge
#print axioms Unification.RegistrationCore.absorb_heat_ge_label
#print axioms Unification.RegistrationCore.not_injective_of_card_lt
#print axioms Unification.RegistrationCore.unregisteredBits_ge_of_card_le
#print axioms Unification.RegistrationCore.not_injective_of_exponent_lt
#print axioms Unification.RegistrationCore.readout_elapsed_ge_exponent
#print axioms Unification.RegistrationCore.readout_heat_ge_exponent
#print axioms Unification.RegistrationCore.RecordHistory.heat_ge
#print axioms Unification.RegistrationCore.RecordHistory.heat_ge_sub_capacity
#print axioms Unification.RegistrationCore.RecordHistory.heat_ge_of_full
#print axioms Unification.RegistrationCore.RecordHistory.heat_ge_triples
