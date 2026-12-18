import Unification.RegistrationHeat.Oscillator

/-!
# The record is the memory of a finite cut; correlated labels

`RegistrationHeat/Capacity.lean` proved the heat of a history of labels entering a record with
`|R|` states, with the record type `R` given and each label independent of the record's content
(`RecordHistory.fresh`). This module removes both inputs.

**Conditional entropy** (Shannon, finite). For a joint distribution `J` of (record content,
label), `condEntropy J = −Σ J(r, b) ln (J(r, b) / J₁(r))`, the standard `H(label | record)`.
* `shannonEntropy_eq_add_condEntropy` (chain rule): `H(J) = H(J₁) + H(label | record)`.
* `condEntropy_nonneg`, `condEntropy_le`: `0 ≤ H(label | record) ≤ H(label)`.
* `condEntropy_eq_iff_indep`: `H(label | record) = H(label)` exactly when `J` is the product of
  its marginals. Independence of the label from the record (`fresh`) is the case of equality.

**A history with correlated labels** (`CorrRecordHistory`). At step `k` the pair (record content,
arriving label) has an arbitrary joint distribution `joint k`; a second-law process takes it to the
record after absorbing the label, with the label's carrier left at `slot`. No independence is
assumed.
* `CorrRecordHistory.heat_ge`: between steps `p ≤ q`, heat `+ k_B T ×` (record's entropy gain)
  `≥ k_B T × Σₖ H(labelₖ | recordₖ)`.
* `heat_ge_sub_capacity`, `heat_ge_of_full`: the deficit is at most `k_B T ln |R|`; none once the
  record is full.
* `RecordHistory.toCorr`, `RecordHistory.toCorr_condInfo`: a `RecordHistory` is the case in
  which every joint is a product, and then `Σ H(label | record) = Σ H(label)`; its `heat_ge` is
  this one.

**The record of a finite cut** (`cutJoint`, `CutRegistrar`). Let `W` be a `ForwardWhole`, `C` a
`FiniteCut` with finite memory `M` and finite observations `O`, `m₀` the initial memory, and let
the whole's state be drawn from a finitely supported law (`μ` on `Ξ`, placed in the whole by
`x : Ξ → Omega`). At step `k` the pair (cut memory, observation) has the law `cutJoint k`, and the
memory after the step is its image under the cut's own update `C.u` (`cutMem_succ`, a theorem
about `TimeFromReversibleWhole.recordAtF`). So the record is the cut's memory and its capacity is
`|M|`, by the definition of a cut.

**NAMED HYPOTHESIS** `CutRegistrar`: at every step a `Landauer.ThermodynamicProcess` (whose one
physical field is the second law) on (memory, observation carrier) carries `cutJoint k` to the
updated memory with the carrier at `slot`. That is all that is assumed about the physical process.
* `CutRegistrar.heat_ge_sub_capacity`: between steps `p ≤ q`, the heat is at least
  `k_B T (Σₖ H(obsₖ | memₖ) − ln |M|)`.
* `CutRegistrar.heat_unbounded`: a cut whose observations keep adding at least `ε > 0` nats
  beyond what its memory holds exports unbounded heat.
* `CutRegistrar.step_heat_ge_merged`: each step exports at least `k_B T` times the entropy the
  update removes from (memory, observation), which is never negative.

**Collapse labels** (`labelCut`). A cut of a system coupled to the prime whole through `κ`, whose
observation is the label `labelBlock s κ` of the mode the whole presents (`mode`). Its observation
at step `k` has the law `labelDist s κ` of the mode's law (`labelCut_label_eq`): the labels are
those of `collapse_coupledModes`. For the triple-coupled whole with uniform, fresh modes,
`t` steps export at least `k_B T (3t ln n − ln |M|)` (`labelCut_triple_heat_ge`).
-/

namespace Unification.RegistrationCore

open Landauer Finset TimeFromReversibleWhole

noncomputable section

/-! ## Pushforward along a composite; marginals of a product -/

section Push

variable {Ω Ω' Ω'' : Type*} [Fintype Ω] [Fintype Ω'] [Fintype Ω''] [DecidableEq Ω']
  [DecidableEq Ω'']

theorem pushDist_pushDist (f : Ω → Ω') (g : Ω' → Ω'') (p : ProbDist Ω) :
    pushDist g (pushDist f p) = pushDist (g ∘ f) p := by
  ext y
  simp only [pushDist_prob, Finset.sum_filter, Function.comp]
  have h : ∀ a, (if g a = y then ∑ b, (if f b = a then p.prob b else 0) else 0) =
      ∑ b, if f b = a then (if g (f b) = y then p.prob b else 0) else 0 := by
    intro a
    split_ifs with h
    · refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs with h1 h2 <;> simp_all
    · symm
      refine Finset.sum_eq_zero fun b _ => ?_
      split_ifs with h1 h2 <;> simp_all
  simp_rw [h]
  rw [Finset.sum_comm]
  simp [Finset.sum_ite_eq]

omit [DecidableEq Ω'] in
theorem pushDist_congr {f g : Ω → Ω''} (h : f = g) (p : ProbDist Ω) :
    pushDist f p = pushDist g p := by rw [h]

theorem fstDist_prod {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] (p : ProbDist α)
    (q : ProbDist β) : fstDist (p.prod q) = p := by
  ext a
  simp only [fstDist, pushDist_prob, ProbDist.prod]
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  have h : ∀ x : α, (∑ y : β, if x = a then p.prob x * q.prob y else 0) =
      if x = a then p.prob x else 0 := by
    intro x
    split_ifs
    · rw [← Finset.mul_sum, q.sum_eq_one, mul_one]
    · simp
  simp_rw [h]
  simp

theorem sndDist_prod {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (p : ProbDist α)
    (q : ProbDist β) : sndDist (p.prod q) = q := by
  ext b
  simp only [sndDist, pushDist_prob, ProbDist.prod]
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← Finset.sum_mul, p.sum_eq_one, one_mul]

end Push

/-! ## Conditional entropy -/

section Cond

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- The conditional entropy `H(b | a) = −Σ J(a, b) ln (J(a, b) / J₁(a))` of the second
coordinate given the first, in nats. -/
def condEntropy (J : ProbDist (α × β)) : ℝ :=
  ∑ x, -(J.prob x * Real.log (J.prob x / (fstDist J).prob x.1))

/-- The mutual information `I(a; b) = H(b) − H(b | a)`. -/
def mutualInfo (J : ProbDist (α × β)) : ℝ := shannonEntropy (sndDist J) - condEntropy J

omit [DecidableEq β] in
theorem le_fstDist_prob (J : ProbDist (α × β)) (x : α × β) : J.prob x ≤ (fstDist J).prob x.1 :=
  le_pushDist_prob Prod.fst J x

omit [DecidableEq β] in
/-- **THEOREM** (chain rule). `H(a, b) = H(a) + H(b | a)`. -/
theorem shannonEntropy_eq_add_condEntropy (J : ProbDist (α × β)) :
    shannonEntropy J = shannonEntropy (fstDist J) + condEntropy J := by
  rw [show shannonEntropy (fstDist J) = _ from shannonEntropy_push_eq Prod.fst J]
  unfold condEntropy shannonEntropy
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Real.negMulLog]
  rcases (J.nonneg x).eq_or_lt with h0 | hpos
  · rw [← h0]; simp
  · have hP : 0 < (fstDist J).prob x.1 := hpos.trans_le (le_fstDist_prob J x)
    rw [Real.log_div hpos.ne' hP.ne']
    change -J.prob x * Real.log (J.prob x) = _
    simp only [fstDist]
    ring

omit [DecidableEq β] in
/-- **THEOREM**. `H(b | a) ≥ 0`. -/
theorem condEntropy_nonneg (J : ProbDist (α × β)) : 0 ≤ condEntropy J := by
  unfold condEntropy
  refine Finset.sum_nonneg fun x _ => ?_
  rcases (J.nonneg x).eq_or_lt with h0 | hpos
  · rw [← h0]; simp
  · have hP : 0 < (fstDist J).prob x.1 := hpos.trans_le (le_fstDist_prob J x)
    have hle : J.prob x / (fstDist J).prob x.1 ≤ 1 :=
      (div_le_one hP).2 (le_fstDist_prob J x)
    have hlog : Real.log (J.prob x / (fstDist J).prob x.1) ≤ 0 :=
      Real.log_nonpos (div_nonneg hpos.le hP.le) hle
    nlinarith

/-- **THEOREM** (conditioning never raises entropy). `H(b | a) ≤ H(b)`. -/
theorem condEntropy_le (J : ProbDist (α × β)) : condEntropy J ≤ shannonEntropy (sndDist J) := by
  have h1 := shannonEntropy_eq_add_condEntropy J
  have h2 := shannonEntropy_le_add_marginals J
  linarith

theorem mutualInfo_nonneg (J : ProbDist (α × β)) : 0 ≤ mutualInfo J := by
  unfold mutualInfo; linarith [condEntropy_le J]

/-- **THEOREM** (independence gives equality). If `J` is the product of its marginals,
`H(b | a) = H(b)`. -/
theorem condEntropy_eq_of_indep {J : ProbDist (α × β)}
    (h : J = (fstDist J).prod (sndDist J)) : condEntropy J = shannonEntropy (sndDist J) := by
  have h1 := shannonEntropy_eq_add_condEntropy J
  have h2 : shannonEntropy J = shannonEntropy (fstDist J) + shannonEntropy (sndDist J) := by
    conv_lhs => rw [h]
    exact shannonEntropy_prod _ _
  linarith

/-- **THEOREM** (equality forces independence). If `H(b | a) = H(b)`, then `J` is the product of
its marginals. -/
theorem indep_of_condEntropy_eq {J : ProbDist (α × β)}
    (hEq : condEntropy J = shannonEntropy (sndDist J)) : J = (fstDist J).prod (sndDist J) := by
  set P := fstDist J
  set Q := sndDist J
  have hH : shannonEntropy J = shannonEntropy P + shannonEntropy Q := by
    have := shannonEntropy_eq_add_condEntropy J; rw [this, hEq]
  have hP : shannonEntropy P = ∑ x, -(J.prob x * Real.log (P.prob x.1)) :=
    shannonEntropy_push_eq Prod.fst J
  have hQ : shannonEntropy Q = ∑ x, -(J.prob x * Real.log (Q.prob x.2)) :=
    shannonEntropy_push_eq Prod.snd J
  -- The Gibbs gap at each point: `g x = P Q − J − (negMulLog J + J ln P + J ln Q) ≥ 0`.
  set g : α × β → ℝ := fun x => P.prob x.1 * Q.prob x.2 - J.prob x -
    (Real.negMulLog (J.prob x) - (-(J.prob x * Real.log (P.prob x.1)) +
      -(J.prob x * Real.log (Q.prob x.2)))) with hg
  have hPx : ∀ x, J.prob x ≤ P.prob x.1 := fun x => le_pushDist_prob Prod.fst J x
  have hQx : ∀ x, J.prob x ≤ Q.prob x.2 := fun x => le_pushDist_prob Prod.snd J x
  have hgnn : ∀ x, 0 ≤ g x := by
    intro x
    simp only [hg]
    rcases (J.nonneg x).eq_or_lt with h0 | hpos
    · rw [← h0]
      simp only [Real.negMulLog_zero, zero_mul, neg_zero, add_zero, sub_zero]
      exact mul_nonneg (P.nonneg _) (Q.nonneg _)
    · have hPp : 0 < P.prob x.1 := hpos.trans_le (hPx x)
      have hQp : 0 < Q.prob x.2 := hpos.trans_le (hQx x)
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
  have hPQ : ∑ x : α × β, P.prob x.1 * Q.prob x.2 = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, Q.sum_eq_one, mul_one, P.sum_eq_one]
  have hsum : ∑ x, g x = 0 := by
    simp only [hg]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← hP, ← hQ, hPQ, J.sum_eq_one]
    unfold shannonEntropy at hH ⊢
    linarith
  have hzero : ∀ x, g x = 0 := fun x =>
    (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hgnn y)).1 hsum x (Finset.mem_univ x)
  ext x
  change J.prob x = P.prob x.1 * Q.prob x.2
  have hx := hzero x
  simp only [hg] at hx
  rcases (J.nonneg x).eq_or_lt with h0 | hpos
  · rw [← h0] at hx ⊢
    simp only [Real.negMulLog_zero, zero_mul, neg_zero, add_zero, sub_zero] at hx
    linarith
  · have hPp : 0 < P.prob x.1 := hpos.trans_le (hPx x)
    have hQp : 0 < Q.prob x.2 := hpos.trans_le (hQx x)
    set r := P.prob x.1 * Q.prob x.2 / J.prob x with hrdef
    have hr : 0 < r := by positivity
    by_contra hne
    have hr1 : r ≠ 1 := by
      intro h1
      apply hne
      rw [hrdef, div_eq_one_iff_eq hpos.ne'] at h1
      exact h1.symm
    have hlt := Real.log_lt_sub_one_of_pos hr hr1
    rw [hrdef, Real.log_div (by positivity) hpos.ne', Real.log_mul hPp.ne' hQp.ne'] at hlt
    have h2 : J.prob x * (Real.log (P.prob x.1) + Real.log (Q.prob x.2) - Real.log (J.prob x))
        < J.prob x * (P.prob x.1 * Q.prob x.2 / J.prob x - 1) :=
      mul_lt_mul_of_pos_left hlt hpos
    have h3 : J.prob x * (P.prob x.1 * Q.prob x.2 / J.prob x - 1) =
        P.prob x.1 * Q.prob x.2 - J.prob x := by field_simp
    rw [Real.negMulLog] at hx
    nlinarith

/-- **THEOREM** (fresh is the case of equality). `H(b | a) = H(b)` exactly when `J` is the
product of its marginals. -/
theorem condEntropy_eq_iff_indep (J : ProbDist (α × β)) :
    condEntropy J = shannonEntropy (sndDist J) ↔ J = (fstDist J).prod (sndDist J) :=
  ⟨indep_of_condEntropy_eq, condEntropy_eq_of_indep⟩

theorem condEntropy_prod (p : ProbDist α) (q : ProbDist β) :
    condEntropy (p.prod q) = shannonEntropy q := by
  have h := condEntropy_eq_of_indep (J := p.prod q) (by rw [fstDist_prod, sndDist_prod])
  rwa [sndDist_prod] at h

end Cond

/-! ## A history with correlated labels -/

section Corr

variable {R β : Type*} [Fintype R] [DecidableEq R] [Fintype β] [DecidableEq β]

/-- A record of states `R` that receives a label from `β` at every step, with no independence
assumed. At step `k`, (record content, arriving label) has the joint distribution `joint k`; a
second-law process `proc k` absorbs the label (`absorb k`), leaving the label's carrier at `slot`;
the record's content at step `k + 1` is the first marginal of `joint (k + 1)`. -/
structure CorrRecordHistory (bath : ThermalBath) (R β : Type*) [Fintype R] [DecidableEq R]
    [Fintype β] [DecidableEq β] where
  /-- The joint distribution of (record content, arriving label) at step `k`. -/
  joint : ℕ → ProbDist (R × β)
  /-- The record after absorbing the label. -/
  absorb : ℕ → R × β → R
  /-- Where the label's carrier is left once the label has entered the record. -/
  slot : β
  /-- The process carrying out step `k`. -/
  proc : ℕ → ThermodynamicProcess (Ω := R × β) bath
  initial_eq : ∀ k, (proc k).initial = joint k
  final_eq : ∀ k, (proc k).final = (fstDist (joint (k + 1))).prod (ProbDist.pointMass slot)
  rec_succ : ∀ k, fstDist (joint (k + 1)) = pushDist (absorb k) (joint k)

namespace CorrRecordHistory

variable {bath : ThermalBath} (Hs : CorrRecordHistory bath R β)

/-- The record's content before step `k`. -/
def record (k : ℕ) : ProbDist R := fstDist (Hs.joint k)

/-- The label arriving at step `k`. -/
def label (k : ℕ) : ProbDist β := sndDist (Hs.joint k)

/-- Heat exported from step `p` up to step `q`. -/
def heat (p q : ℕ) : ℝ := ∑ k ∈ Finset.Ico p q, (Hs.proc k).heat

/-- Label information beyond what the record holds, from step `p` up to step `q`:
`Σₖ H(labelₖ | recordₖ)`, in nats. -/
def condInfo (p q : ℕ) : ℝ := ∑ k ∈ Finset.Ico p q, condEntropy (Hs.joint k)

/-- Label information from step `p` up to step `q`: `Σₖ H(labelₖ)`. -/
def labelInfo (p q : ℕ) : ℝ := ∑ k ∈ Finset.Ico p q, shannonEntropy (Hs.label k)

/-- What the record already knew about the arriving labels: `Σₖ I(labelₖ; recordₖ)`. -/
def sharedInfo (p q : ℕ) : ℝ := ∑ k ∈ Finset.Ico p q, mutualInfo (Hs.joint k)

theorem labelInfo_eq (p q : ℕ) : Hs.labelInfo p q = Hs.condInfo p q + Hs.sharedInfo p q := by
  simp only [labelInfo, condInfo, sharedInfo, mutualInfo, label, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem condInfo_le_labelInfo (p q : ℕ) : Hs.condInfo p q ≤ Hs.labelInfo p q :=
  Finset.sum_le_sum fun _ _ => condEntropy_le _

/-- **THEOREM** (one step). Heat `≥ k_B T (H(label | record) + H(record) − H(record after))`. -/
theorem step_heat_ge (k : ℕ) :
    bath.kT * (condEntropy (Hs.joint k) + shannonEntropy (Hs.record k) -
      shannonEntropy (Hs.record (k + 1))) ≤ (Hs.proc k).heat := by
  have h := heat_ge_of_second_law (Hs.proc k)
  rw [Hs.initial_eq, Hs.final_eq, shannonEntropy_prod, shannonEntropy_pointMass, add_zero,
    shannonEntropy_eq_add_condEntropy] at h
  simp only [record]
  linarith

/-- **THEOREM** (the heat of a history with correlated labels). Between steps `p ≤ q`, heat
exported plus `k_B T` times the record's entropy gain is at least `k_B T Σₖ H(labelₖ | recordₖ)`.
-/
theorem heat_ge {p q : ℕ} (hpq : p ≤ q) :
    bath.kT * (Hs.condInfo p q - (shannonEntropy (Hs.record q) - shannonEntropy (Hs.record p))) ≤
      Hs.heat p q := by
  induction q, hpq using Nat.le_induction with
  | base => simp [heat, condInfo]
  | succ q hpq ih =>
    have hs := Hs.step_heat_ge q
    simp only [heat, condInfo, Finset.sum_Ico_succ_top hpq] at ih ⊢
    nlinarith

/-- **THEOREM**. Over any stretch the heat falls short of `k_B T Σ H(label | record)` by at most
`k_B T ln |R|`. -/
theorem heat_ge_sub_capacity {p q : ℕ} (hpq : p ≤ q) :
    bath.kT * (Hs.condInfo p q - Real.log (Fintype.card R : ℝ)) ≤ Hs.heat p q := by
  have h := Hs.heat_ge hpq
  have h1 := shannonEntropy_le_log_card (Hs.record q)
  have h2 := shannonEntropy_nonneg (Hs.record p)
  have := bath.kT_pos
  nlinarith

/-- **THEOREM**. Once the record is full at step `p`, every later stretch exports at least
`k_B T Σ H(label | record)`. -/
theorem heat_ge_of_full {p q : ℕ} (hpq : p ≤ q)
    (hfull : shannonEntropy (Hs.record p) = Real.log (Fintype.card R : ℝ)) :
    bath.kT * Hs.condInfo p q ≤ Hs.heat p q := by
  have h := Hs.heat_ge hpq
  have h1 := shannonEntropy_le_log_card (Hs.record q)
  have := bath.kT_pos
  nlinarith

/-- **THEOREM** (unbounded heat). If every label carries at least `ε > 0` nats beyond what the
record holds, the heat exported over `t` steps exceeds every bound. -/
theorem heat_unbounded {ε : ℝ} (hε : 0 < ε) (hcond : ∀ k, ε ≤ condEntropy (Hs.joint k))
    (B : ℝ) : ∃ t, B ≤ Hs.heat 0 t := by
  obtain ⟨t, ht⟩ := exists_nat_gt ((B / bath.kT + Real.log (Fintype.card R : ℝ)) / ε)
  refine ⟨t, ?_⟩
  have h := Hs.heat_ge_sub_capacity (Nat.zero_le t)
  have hc : (t : ℝ) * ε ≤ Hs.condInfo 0 t := by
    have : ∑ _j ∈ Finset.Ico 0 t, ε ≤ Hs.condInfo 0 t :=
      Finset.sum_le_sum fun k _ => hcond k
    simpa [mul_comm] using this
  have hk := bath.kT_pos
  have h1 : B / bath.kT + Real.log (Fintype.card R : ℝ) < t * ε := by
    rwa [div_lt_iff₀ hε] at ht
  have h2 : B < bath.kT * (Hs.condInfo 0 t - Real.log (Fintype.card R : ℝ)) := by
    have : B / bath.kT < Hs.condInfo 0 t - Real.log (Fintype.card R : ℝ) := by linarith
    rwa [div_lt_iff₀ hk, mul_comm] at this
  linarith

end CorrRecordHistory

/-- A `RecordHistory` (fresh labels) as a history with correlated labels: every joint is the
product of the record's content and the label. -/
def RecordHistory.toCorr {bath : ThermalBath} (Hs : RecordHistory bath R β) :
    CorrRecordHistory bath R β where
  joint k := (Hs.record k).prod (Hs.label k)
  absorb := Hs.absorb
  slot := Hs.slot
  proc := Hs.proc
  initial_eq := Hs.fresh
  final_eq k := by rw [fstDist_prod]; exact Hs.final_eq k
  rec_succ k := by rw [fstDist_prod]; exact Hs.rec_succ k

/-- **THEOREM** (fresh labels are the case of equality). For a `RecordHistory`,
`H(label | record) = H(label)` at every step, so `Σ H(label | record)` is the label information
and `CorrRecordHistory.heat_ge` is `RecordHistory.heat_ge`. -/
theorem RecordHistory.toCorr_condInfo {bath : ThermalBath} (Hs : RecordHistory bath R β)
    (p q : ℕ) : Hs.toCorr.condInfo p q = Hs.labelInfo p q ∧ Hs.toCorr.sharedInfo p q = 0 ∧
      ∀ k, Hs.toCorr.record k = Hs.record k := by
  refine ⟨Finset.sum_congr rfl fun k _ => condEntropy_prod _ _, ?_, fun k => fstDist_prod _ _⟩
  refine Finset.sum_eq_zero fun k _ => ?_
  simp only [mutualInfo, RecordHistory.toCorr, condEntropy_prod, sndDist_prod, sub_self]

/-- **THEOREM** (a step is fresh exactly when the label tells the record nothing new to merge
against). In a history with correlated labels, `H(labelₖ | recordₖ) = H(labelₖ)` exactly when the
joint at step `k` is the product of the record's content and the label. -/
theorem CorrRecordHistory.condEntropy_eq_iff_fresh {bath : ThermalBath}
    (Hs : CorrRecordHistory bath R β) (k : ℕ) :
    condEntropy (Hs.joint k) = shannonEntropy (Hs.label k) ↔
      Hs.joint k = (Hs.record k).prod (Hs.label k) :=
  condEntropy_eq_iff_indep _

end Corr

/-! ## The record of a finite cut -/

section Cut

variable {Omega O M Ξ : Type*} [Fintype M] [DecidableEq M] [Fintype O] [DecidableEq O]
  [Fintype Ξ]

/-- The law of (cut memory, observation) at step `k`, when the whole's state is drawn from `μ`
on `Ξ` and placed in the whole by `x`. -/
def cutJoint (W : Metatime.ForwardWhole Omega) (C : FiniteCut Omega O M) (m₀ : M)
    (μ : ProbDist Ξ) (x : Ξ → Omega) (k : ℕ) : ProbDist (M × O) :=
  pushDist (fun ξ => (recordAtF W C m₀ k (x ξ), C.obs (W.T^[k] (x ξ)))) μ

/-- The law of the cut's memory at step `k`. -/
def cutMem (W : Metatime.ForwardWhole Omega) (C : FiniteCut Omega O M) (m₀ : M)
    (μ : ProbDist Ξ) (x : Ξ → Omega) (k : ℕ) : ProbDist M :=
  pushDist (fun ξ => recordAtF W C m₀ k (x ξ)) μ

variable (W : Metatime.ForwardWhole Omega) (C : FiniteCut Omega O M) (m₀ : M) (μ : ProbDist Ξ)
  (x : Ξ → Omega)

omit [DecidableEq M] [Fintype O] [DecidableEq O] [Fintype Ξ] in
theorem recordAtF_succ (k : ℕ) (w : Omega) :
    recordAtF W C m₀ (k + 1) w = C.u (recordAtF W C m₀ k w) (C.obs (W.T^[k] w)) := by
  simp [recordAtF, foldHistory, prefixHistory_historyF, historyF]

theorem fstDist_cutJoint (k : ℕ) : fstDist (cutJoint W C m₀ μ x k) = cutMem W C m₀ μ x k := by
  unfold fstDist cutJoint cutMem
  rw [pushDist_pushDist]; rfl

/-- **THEOREM** (the record step is the cut's update). The memory's law at step `k + 1` is the
image of the step-`k` law of (memory, observation) under the cut's update `C.u`. -/
theorem cutMem_succ (k : ℕ) :
    cutMem W C m₀ μ x (k + 1) =
      pushDist (fun p : M × O => C.u p.1 p.2) (cutJoint W C m₀ μ x k) := by
  unfold cutMem cutJoint
  rw [pushDist_pushDist]
  exact pushDist_congr (funext fun ξ => recordAtF_succ W C m₀ k (x ξ)) μ

/-- **NAMED HYPOTHESIS: the physical process of a cut's registration.** At every step a
second-law process on (memory, observation carrier) takes the law of (memory, observation) to the
updated memory, with the observation's carrier left at `slot`. Nothing else is assumed: the
record and its capacity are the cut's memory `M`. -/
structure CutRegistrar (bath : ThermalBath) where
  /-- Where the observation's carrier is left once the observation is in the memory. -/
  slot : O
  /-- The process carrying out step `k`. -/
  proc : ℕ → ThermodynamicProcess (Ω := M × O) bath
  initial_eq : ∀ k, (proc k).initial = cutJoint W C m₀ μ x k
  final_eq : ∀ k, (proc k).final =
    (cutMem W C m₀ μ x (k + 1)).prod (ProbDist.pointMass slot)

namespace CutRegistrar

variable {W C m₀ μ x} {bath : ThermalBath} (G : CutRegistrar W C m₀ μ x bath)

/-- The history of the cut's registrations, as a record history whose record is the cut's
memory. -/
def toHistory : CorrRecordHistory bath M O where
  joint := cutJoint W C m₀ μ x
  absorb _ p := C.u p.1 p.2
  slot := G.slot
  proc := G.proc
  initial_eq := G.initial_eq
  final_eq k := by rw [fstDist_cutJoint]; exact G.final_eq k
  rec_succ k := by rw [fstDist_cutJoint]; exact cutMem_succ W C m₀ μ x k

theorem toHistory_record (k : ℕ) : G.toHistory.record k = cutMem W C m₀ μ x k :=
  fstDist_cutJoint W C m₀ μ x k

/-- **THEOREM** (the heat of a finite cut that keeps registering). Between steps `p ≤ q`, the heat
exported is at least `k_B T (Σₖ H(obsₖ | memₖ) − ln |M|)`. The capacity is the cut's memory. -/
theorem heat_ge_sub_capacity {p q : ℕ} (hpq : p ≤ q) :
    bath.kT * (G.toHistory.condInfo p q - Real.log (Fintype.card M : ℝ)) ≤ G.toHistory.heat p q :=
  G.toHistory.heat_ge_sub_capacity hpq

/-- **THEOREM** (with the memory's entropy kept). Heat `+ k_B T ΔH(mem) ≥ k_B T Σ H(obs | mem)`. -/
theorem heat_ge {p q : ℕ} (hpq : p ≤ q) :
    bath.kT * (G.toHistory.condInfo p q -
      (shannonEntropy (cutMem W C m₀ μ x q) - shannonEntropy (cutMem W C m₀ μ x p))) ≤
      G.toHistory.heat p q := by
  have h := G.toHistory.heat_ge hpq
  rwa [G.toHistory_record, G.toHistory_record] at h

/-- **THEOREM** (a cut that keeps collapsing pays without bound). If at every step the
observation carries at least `ε > 0` nats beyond what the memory holds, the heat exceeds every
bound. -/
theorem heat_unbounded {ε : ℝ} (hε : 0 < ε)
    (hcond : ∀ k, ε ≤ condEntropy (cutJoint W C m₀ μ x k)) (B : ℝ) :
    ∃ t, B ≤ G.toHistory.heat 0 t :=
  G.toHistory.heat_unbounded hε hcond B

/-- **THEOREM** (each step pays for what the update merges). Step `k` exports at least `k_B T`
times the entropy the update `C.u` removes from (memory, observation), which is never negative. -/
theorem step_heat_ge_merged (k : ℕ) :
    bath.kT * (shannonEntropy (cutJoint W C m₀ μ x k) -
        shannonEntropy (pushDist (fun p : M × O => C.u p.1 p.2) (cutJoint W C m₀ μ x k))) ≤
        (G.proc k).heat ∧
      0 ≤ shannonEntropy (cutJoint W C m₀ μ x k) -
        shannonEntropy (pushDist (fun p : M × O => C.u p.1 p.2) (cutJoint W C m₀ μ x k)) := by
  refine ⟨?_, sub_nonneg.2 (shannonEntropy_push_le _ _)⟩
  have h := heat_ge_of_second_law (G.proc k)
  rwa [G.initial_eq, G.final_eq, shannonEntropy_prod, shannonEntropy_pointMass, add_zero,
    cutMem_succ] at h

end CutRegistrar

end Cut

/-! ## A cut that registers collapse labels -/

section Labels

variable {Omega ι M Ξ : Type*} [Fintype ι] [DecidableEq ι] [Fintype M] [DecidableEq M]
  [Fintype Ξ]

/-- A cut of a system coupled to the prime whole through `κ`, observing the collapse label
`labelBlock s κ` of the mode the whole's state presents (`mode`), with memory update `u`. -/
def labelCut (s : Finset Nat.Primes) (κ : ι → Nat.Primes →₀ ℤ) (mode : Omega → ι)
    (u : M → Set.range (modeLabel s κ) → M) : FiniteCut Omega (Set.range (modeLabel s κ)) M :=
  ⟨fun w => labelBlock s κ (mode w), u⟩

/-- **THEOREM** (the cut's observations are the collapse labels). The observation of `labelCut`
at step `k` has the law `labelDist s κ` of the law of the mode presented at step `k`. -/
theorem labelCut_label_eq (W : Metatime.ForwardWhole Omega) (s : Finset Nat.Primes)
    (κ : ι → Nat.Primes →₀ ℤ) (mode : Omega → ι) (u : M → Set.range (modeLabel s κ) → M) (m₀ : M)
    (μ : ProbDist Ξ) (x : Ξ → Omega) (k : ℕ) :
    sndDist (cutJoint W (labelCut s κ mode u) m₀ μ x k) =
      labelDist s κ (pushDist (fun ξ => mode (W.T^[k] (x ξ))) μ) := by
  unfold sndDist cutJoint labelDist
  rw [pushDist_pushDist, pushDist_pushDist]
  rfl

open NineFourthsTime in
/-- **THEOREM** (the triple-coupled whole read by a finite cut). Let a finite cut with memory `M`
observe the collapse labels of the `n × n × n` whole (`TripleCoupling`). If at every step the mode
presented is uniform on the `n³` triples and the observed label is independent of the memory, then over `t` steps every
registrar exports at least `k_B T (3t ln n − ln |M|)`; with `|M| ≤ n ^ w`, at least
`k_B T (3t − w) ln n`. -/
theorem labelCut_triple_heat_ge {n : ℕ} [NeZero n] {s : Finset Nat.Primes}
    (T : TripleCoupling n s) (W : Metatime.ForwardWhole Omega) (mode : Omega → Triple n)
    (u : M → Set.range (modeLabel s T.mode) → M) (m₀ : M) (μ : ProbDist Ξ) (x : Ξ → Omega)
    {bath : ThermalBath} (G : CutRegistrar W (labelCut s T.mode mode u) m₀ μ x bath)
    (huni : ∀ k, pushDist (fun ξ => mode (W.T^[k] (x ξ))) μ =
      ProbDist.uniformOn Finset.univ Finset.univ_nonempty)
    (hfresh : ∀ k, cutJoint W (labelCut s T.mode mode u) m₀ μ x k =
      (fstDist (cutJoint W (labelCut s T.mode mode u) m₀ μ x k)).prod
        (sndDist (cutJoint W (labelCut s T.mode mode u) m₀ μ x k)))
    (t : ℕ) :
    bath.kT * (3 * t * Real.log (n : ℝ) - Real.log (Fintype.card M : ℝ)) ≤
        G.toHistory.heat 0 t ∧
      ∀ {w : ℝ}, (Fintype.card M : ℝ) ≤ (n : ℝ) ^ w →
        bath.kT * ((3 * t - w) * Real.log (n : ℝ)) ≤ G.toHistory.heat 0 t := by
  have hk : ∀ k, condEntropy (cutJoint W (labelCut s T.mode mode u) m₀ μ x k) =
      3 * Real.log (n : ℝ) := by
    intro k
    rw [condEntropy_eq_of_indep (hfresh k), labelCut_label_eq, huni]
    exact T.labelInfo_uniform
  have hinfo : G.toHistory.condInfo 0 t = 3 * t * Real.log (n : ℝ) := by
    simp only [CorrRecordHistory.condInfo, CutRegistrar.toHistory, hk, Finset.sum_const,
      Nat.card_Ico, Nat.sub_zero, nsmul_eq_mul]
    ring
  have h := G.heat_ge_sub_capacity (Nat.zero_le t)
  rw [hinfo] at h
  refine ⟨h, fun {w} hcap => ?_⟩
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hRpos : (0 : ℝ) < Fintype.card M := by
    have := (cutMem W (labelCut s T.mode mode u) m₀ μ x 0).card_pos; exact_mod_cast this
  have hlogR : Real.log (Fintype.card M : ℝ) ≤ w * Real.log (n : ℝ) := by
    rw [← Real.log_rpow (Nat.cast_pos.2 hn)]
    exact Real.log_le_log hRpos hcap
  have := bath.kT_pos
  nlinarith

end Labels

end

end Unification.RegistrationCore

#print axioms Unification.RegistrationCore.pushDist_pushDist
#print axioms Unification.RegistrationCore.shannonEntropy_eq_add_condEntropy
#print axioms Unification.RegistrationCore.condEntropy_nonneg
#print axioms Unification.RegistrationCore.condEntropy_le
#print axioms Unification.RegistrationCore.condEntropy_eq_iff_indep
#print axioms Unification.RegistrationCore.CorrRecordHistory.heat_ge
#print axioms Unification.RegistrationCore.CorrRecordHistory.heat_ge_sub_capacity
#print axioms Unification.RegistrationCore.CorrRecordHistory.heat_ge_of_full
#print axioms Unification.RegistrationCore.CorrRecordHistory.heat_unbounded
#print axioms Unification.RegistrationCore.RecordHistory.toCorr_condInfo
#print axioms Unification.RegistrationCore.CorrRecordHistory.condEntropy_eq_iff_fresh
#print axioms Unification.RegistrationCore.cutMem_succ
#print axioms Unification.RegistrationCore.CutRegistrar.heat_ge_sub_capacity
#print axioms Unification.RegistrationCore.CutRegistrar.heat_ge
#print axioms Unification.RegistrationCore.CutRegistrar.heat_unbounded
#print axioms Unification.RegistrationCore.CutRegistrar.step_heat_ge_merged
#print axioms Unification.RegistrationCore.labelCut_label_eq
#print axioms Unification.RegistrationCore.labelCut_triple_heat_ge
