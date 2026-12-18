import Unification.RegistrationHeat.Witness
import Unification.RegistrationHeat.WholeRecord

/-!
# The merging record on the horizon

DOCSTRING PLACEHOLDER
-/

namespace Unification.RegistrationCore

open Landauer Finset Filter
open scoped Topology

noncomputable section

/-! ## 1. A record that writes the class of what arrives -/

section MergeAppend

variable {R₀ H κ : Type} [Fintype R₀] [DecidableEq R₀] [Fintype H] [DecidableEq H]
  [Fintype κ] [DecidableEq κ]

/-- The joint law of (record, label) at each step of the merging record: at step `0` the record
holds `μ₀` with an empty cell `c₀` and a history with law `ν` arrives; from step `1` on the record
holds `μ₀ × f₊ν` and the arriving label is the blank `h₀`. -/
def mergeJoint (f : H → κ) (μ₀ : ProbDist R₀) (ν : ProbDist H) (c₀ : κ) (h₀ : H) :
    ℕ → ProbDist ((R₀ × κ) × H)
  | 0 => (μ₀.prod (ProbDist.pointMass c₀)).prod ν
  | _ + 1 => (μ₀.prod (pushDist f ν)).prod (ProbDist.pointMass h₀)

/-- The update of the merging record: at step `0` the cell `f x` of the arriving history `x` is
written (the registration; it merges the fibre of `f x`); from step `1` on the record is kept. -/
def mergeAbsorb (f : H → κ) : ℕ → (R₀ × κ) × H → R₀ × κ
  | 0 => fun x => (x.1.1, f x.2)
  | _ + 1 => Prod.fst

omit [DecidableEq H] in
/-- **THEOREM**. Writing the cell of the arriving history gives the record `μ₀ × f₊ν`. -/
theorem push_merge (f : H → κ) (μ₀ : ProbDist R₀) (ν : ProbDist H) (c₀ : κ) :
    pushDist (fun x : (R₀ × κ) × H => (x.1.1, f x.2))
        ((μ₀.prod (ProbDist.pointMass c₀)).prod ν) = μ₀.prod (pushDist f ν) := by
  ext ⟨r, c⟩
  simp only [pushDist_prob, ProbDist.prod, ProbDist.pointMass, Finset.sum_filter,
    Fintype.sum_prod_type, Prod.mk.injEq, ite_and]
  simp only [Finset.mul_sum]
  rw [Finset.sum_eq_single r (fun b _ hb => by simp [hb]) (by simp)]
  rw [Finset.sum_eq_single c₀ (fun b _ hb => by simp [hb]) (by simp)]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : f y = c <;> simp [hy]

/-- The record history of the merging record. -/
def mergeHistory (bath : ThermalBath) (f : H → κ) (μ₀ : ProbDist R₀) (ν : ProbDist H) (c₀ : κ)
    (h₀ : H) : CorrRecordHistory bath (R₀ × κ) H where
  joint := mergeJoint f μ₀ ν c₀ h₀
  absorb := mergeAbsorb f
  slot := h₀
  proc k := tightProcess bath (mergeJoint f μ₀ ν c₀ h₀ k)
    ((fstDist (mergeJoint f μ₀ ν c₀ h₀ (k + 1))).prod (ProbDist.pointMass h₀))
  initial_eq _ := rfl
  final_eq _ := rfl
  rec_succ k := by
    cases k with
    | zero =>
      change fstDist ((μ₀.prod (pushDist f ν)).prod (ProbDist.pointMass h₀)) =
        pushDist (fun x : (R₀ × κ) × H => (x.1.1, f x.2))
          ((μ₀.prod (ProbDist.pointMass c₀)).prod ν)
      rw [fstDist_prod, push_merge]
    | succ k =>
      change fstDist ((μ₀.prod (pushDist f ν)).prod (ProbDist.pointMass h₀)) =
        fstDist ((μ₀.prod (pushDist f ν)).prod (ProbDist.pointMass h₀))
      rfl

theorem mergeHistory_record_zero (bath : ThermalBath) (f : H → κ) (μ₀ : ProbDist R₀)
    (ν : ProbDist H) (c₀ : κ) (h₀ : H) :
    (mergeHistory bath f μ₀ ν c₀ h₀).record 0 = μ₀.prod (ProbDist.pointMass c₀) :=
  fstDist_prod _ _

theorem mergeHistory_record_succ (bath : ThermalBath) (f : H → κ) (μ₀ : ProbDist R₀)
    (ν : ProbDist H) (c₀ : κ) (h₀ : H) (k : ℕ) :
    (mergeHistory bath f μ₀ ν c₀ h₀).record (k + 1) = μ₀.prod (pushDist f ν) :=
  fstDist_prod _ _

/-- **The merging record**, with capacity `cap₀` before the registration and `cap₁` after;
`entropy_le` is proved from `H(μ₀) ≤ cap₀` and `H(μ₀) + H(f₊ν) ≤ cap₁`. -/
def mergeRecord (bath : ThermalBath) (f : H → κ) (μ₀ : ProbDist R₀) (ν : ProbDist H) (c₀ : κ)
    (h₀ : H) (cap₀ cap₁ : ℝ) (hc₀ : shannonEntropy μ₀ ≤ cap₀)
    (hc₁ : shannonEntropy μ₀ + shannonEntropy (pushDist f ν) ≤ cap₁) :
    HorizonRecord bath (R₀ × κ) H where
  toCorrRecordHistory := mergeHistory bath f μ₀ ν c₀ h₀
  cap k := if k = 0 then cap₀ else cap₁
  entropy_le k := by
    cases k with
    | zero =>
      change shannonEntropy ((mergeHistory bath f μ₀ ν c₀ h₀).record 0) ≤ _
      rw [mergeHistory_record_zero, shannonEntropy_prod, shannonEntropy_pointMass, add_zero]
      simpa using hc₀
    | succ k =>
      change shannonEntropy ((mergeHistory bath f μ₀ ν c₀ h₀).record (k + 1)) ≤ _
      rw [mergeHistory_record_succ, shannonEntropy_prod]
      simpa using hc₁

section Facts

variable (bath : ThermalBath) (f : H → κ) (μ₀ : ProbDist R₀) (ν : ProbDist H) (c₀ : κ) (h₀ : H)
  (cap₀ cap₁ : ℝ) (hc₀ : shannonEntropy μ₀ ≤ cap₀)
  (hc₁ : shannonEntropy μ₀ + shannonEntropy (pushDist f ν) ≤ cap₁)

theorem mergeRecord_cap_zero : (mergeRecord bath f μ₀ ν c₀ h₀ cap₀ cap₁ hc₀ hc₁).cap 0 = cap₀ :=
  rfl

theorem mergeRecord_cap_one : (mergeRecord bath f μ₀ ν c₀ h₀ cap₀ cap₁ hc₀ hc₁).cap 1 = cap₁ :=
  rfl

theorem mergeRecord_entropy_zero :
    shannonEntropy ((mergeRecord bath f μ₀ ν c₀ h₀ cap₀ cap₁ hc₀ hc₁).record 0) =
      shannonEntropy μ₀ := by
  change shannonEntropy ((mergeHistory bath f μ₀ ν c₀ h₀).record 0) = _
  rw [mergeHistory_record_zero, shannonEntropy_prod, shannonEntropy_pointMass, add_zero]

theorem mergeRecord_entropy_one :
    shannonEntropy ((mergeRecord bath f μ₀ ν c₀ h₀ cap₀ cap₁ hc₀ hc₁).record 1) =
      shannonEntropy μ₀ + shannonEntropy (pushDist f ν) := by
  change shannonEntropy ((mergeHistory bath f μ₀ ν c₀ h₀).record (0 + 1)) = _
  rw [mergeHistory_record_succ, shannonEntropy_prod]

/-- **THEOREM**. The merging record absorbs `H(ν)` over `[0, 1)`: the whole history's
information, since the arriving history is independent of the record. -/
theorem mergeRecord_condInfo :
    (mergeRecord bath f μ₀ ν c₀ h₀ cap₀ cap₁ hc₀ hc₁).condInfo 0 1 = shannonEntropy ν := by
  simp only [CorrRecordHistory.condInfo, Nat.Ico_zero_eq_range, Finset.range_one,
    Finset.sum_singleton]
  exact condEntropy_prod _ _

/-- **THEOREM** (what one registration merges). Over `[0, 1)` the merging record merges exactly
`H(ν) − H(f₊ν)`: the information about the history that its cell does not hold. -/
theorem mergeRecord_mergedInfo :
    (mergeRecord bath f μ₀ ν c₀ h₀ cap₀ cap₁ hc₀ hc₁).mergedInfo 0 1 =
      shannonEntropy ν - shannonEntropy (pushDist f ν) := by
  simp only [HorizonRecord.mergedInfo, Nat.Ico_zero_eq_range, Finset.range_one,
    Finset.sum_singleton, HorizonRecord.merged]
  rw [mergeRecord_entropy_one]
  change shannonEntropy ((μ₀.prod (ProbDist.pointMass c₀)).prod ν) - _ = _
  rw [shannonEntropy_prod, shannonEntropy_prod, shannonEntropy_pointMass]
  ring

/-- **THEOREM**. The merging record merges nothing exactly when `H(f₊ν) = H(ν)`, that is, when
`f` is injective on the histories of positive weight. -/
theorem mergeRecord_mergeFree_iff :
    (mergeRecord bath f μ₀ ν c₀ h₀ cap₀ cap₁ hc₀ hc₁).MergeFree 0 1 ↔
      Set.InjOn f {x | 0 < ν.prob x} := by
  rw [HorizonRecord.mergeFree_iff, mergeRecord_mergedInfo, sub_eq_zero, eq_comm,
    shannonEntropy_push_eq_iff_injOn]

end Facts

end MergeAppend

/-! ## 2. The general partition statement: what a readout of equally weighted histories merges -/

section Partition

open MergingRecord

variable {H κ : Type} [Fintype H] [DecidableEq H] [Fintype κ] [DecidableEq κ] [Nonempty H]

/-- Equally weighted histories. -/
def uniformHist (H : Type) [Fintype H] [DecidableEq H] [Nonempty H] : ProbDist H :=
  ProbDist.uniformOn Finset.univ Finset.univ_nonempty

theorem uniformHist_entropy : shannonEntropy (uniformHist H) = Real.log (Fintype.card H : ℝ) := by
  rw [uniformHist, shannonEntropy_uniformOn, Finset.card_univ]

/-- **THEOREM**. Under equally weighted histories the cell `c` has weight `|fibre c| / |H|`. -/
theorem push_uniformHist_prob (f : H → κ) (c : κ) :
    (pushDist f (uniformHist H)).prob c =
      ((fibre f c).card : ℝ) * (Fintype.card H : ℝ)⁻¹ := by
  rw [uniformHist, pushDist_uniformOn_prob, Finset.card_univ]
  rfl

theorem negMulLog_mul_inv {a N : ℝ} (ha : 0 ≤ a) (hN : 0 < N) :
    Real.negMulLog (a * N⁻¹) = a * N⁻¹ * (Real.log N - Real.log a) := by
  rcases ha.eq_or_lt with h0 | hpos
  · rw [← h0]; simp
  · rw [Real.negMulLog, Real.log_mul hpos.ne' (inv_ne_zero hN.ne'), Real.log_inv]
    ring

/-- **THEOREM** (the cells' entropy, exact). With equally weighted histories,
`H(f₊ν) = ln |H| − (1/|H|) Σ_c |fibre c| ln |fibre c|`. -/
theorem shannonEntropy_push_uniformHist (f : H → κ) :
    shannonEntropy (pushDist f (uniformHist H)) =
      Real.log (Fintype.card H : ℝ) -
        (Fintype.card H : ℝ)⁻¹ * ∑ c, ((fibre f c).card : ℝ) * Real.log ((fibre f c).card : ℝ) := by
  have hN : (0 : ℝ) < Fintype.card H := by exact_mod_cast Fintype.card_pos
  unfold shannonEntropy
  simp_rw [push_uniformHist_prob, negMulLog_mul_inv (Nat.cast_nonneg _) hN]
  have hsum : ∑ c, ((fibre f c).card : ℝ) = Fintype.card H := by exact_mod_cast sum_fibre_card f
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul, ← Finset.sum_mul, hsum, Finset.mul_sum]
  field_simp

/-- **THEOREM** (what is merged, exact: the general partition statement). A registration of an
equally weighted history into the cell of its class merges `(1/|H|) Σ_c |fibre c| ln |fibre c|`
nats: the mean, over histories, of the logarithm of the size of the class it is merged into. -/
theorem merged_uniformHist (f : H → κ) :
    shannonEntropy (uniformHist H) - shannonEntropy (pushDist f (uniformHist H)) =
      (Fintype.card H : ℝ)⁻¹ * ∑ c, ((fibre f c).card : ℝ) * Real.log ((fibre f c).card : ℝ) := by
  rw [uniformHist_entropy, shannonEntropy_push_uniformHist]; ring

/-- **THEOREM**. The cells hold at most `ln (registrations)`: the registration merges at least
`ln 2 ·` `unregisteredBits f` nats. -/
theorem push_uniformHist_le (f : H → κ) :
    shannonEntropy (pushDist f (uniformHist H)) ≤ Real.log (registrations f : ℝ) := by
  refine shannonEntropy_le_log_card_of_support _ (written f) (Finset.univ_nonempty.image f) ?_
  intro c hc
  rw [push_uniformHist_prob, fibre_eq_empty_of_not_mem hc, Finset.card_empty, Nat.cast_zero,
    zero_mul]

theorem merged_uniformHist_ge (f : H → κ) :
    Real.log 2 * unregisteredBits f ≤
      shannonEntropy (uniformHist H) - shannonEntropy (pushDist f (uniformHist H)) := by
  have h := push_uniformHist_le f
  have hN : (0 : ℝ) < Fintype.card H := by exact_mod_cast Fintype.card_pos
  have hr : (0 : ℝ) < registrations f := by exact_mod_cast registrations_pos f
  rw [uniformHist_entropy, unregisteredBits, Real.logb, Real.logb, ← sub_div,
    mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne']
  linarith

/-- **THEOREM** (uniform classes). If every written cell merges `T` histories, the cells hold
exactly `ln r` nats (`r` the registrations) and the registration merges exactly `ln T`. -/
theorem push_uniformHist_uniform {f : H → κ} {T : ℕ}
    (hT : ∀ c ∈ written f, (fibre f c).card = T) :
    shannonEntropy (pushDist f (uniformHist H)) = Real.log (registrations f : ℝ) ∧
      shannonEntropy (uniformHist H) - shannonEntropy (pushDist f (uniformHist H)) =
        Real.log (T : ℝ) := by
  have hcard := card_eq_registrations_mul hT
  have hN : (0 : ℝ) < Fintype.card H := by exact_mod_cast Fintype.card_pos
  have hr : (0 : ℝ) < registrations f := by exact_mod_cast registrations_pos f
  have hTpos : (0 : ℝ) < T := by
    have : (Fintype.card H : ℝ) = registrations f * T := by exact_mod_cast hcard
    rw [this] at hN
    exact pos_of_mul_pos_right hN hr.le
  have hsum : ∑ c, ((fibre f c).card : ℝ) * Real.log ((fibre f c).card : ℝ) =
      (registrations f : ℝ) * (T * Real.log T) := by
    rw [← Finset.sum_subset (Finset.subset_univ (written f)) (fun c _ hc => by
      rw [fibre_eq_empty_of_not_mem hc]; simp)]
    rw [Finset.sum_congr rfl (fun c hc => by rw [hT c hc]), Finset.sum_const, nsmul_eq_mul]
    rfl
  have hm := merged_uniformHist f
  rw [hsum] at hm
  have hNe : (Fintype.card H : ℝ) = registrations f * T := by exact_mod_cast hcard
  rw [hNe] at hm
  have hm' : shannonEntropy (uniformHist H) - shannonEntropy (pushDist f (uniformHist H)) =
      Real.log T := by
    rw [hm]; field_simp
  refine ⟨?_, hm'⟩
  have he := uniformHist_entropy (H := H)
  rw [hNe, Real.log_mul hr.ne' hTpos.ne'] at he
  linarith

end Partition

/-! ## 3. The stored fraction -/

section Fraction

variable {bath : ThermalBath} {R β : Type*} [Fintype R] [DecidableEq R] [Fintype β]
  [DecidableEq β]

/-- **NAMED HYPOTHESIS** form (a merging law with stored fraction `θ`): over `[p, q)` the record
merges the fraction `1 − θ` of the information it absorbs, and so keeps the fraction `θ`. It is a
theorem for the merging record with uniform classes (`mergeRecord_fraction_uniform`). -/
def HorizonRecord.MergesFraction (Hr : HorizonRecord bath R β) (θ : ℝ) (p q : ℕ) : Prop :=
  Hr.mergedInfo p q = (1 - θ) * Hr.condInfo p q

/-- **THEOREM**. A record that merges the fraction `1 − θ` of what it absorbs gains `θ` times the
information absorbed. -/
theorem HorizonRecord.entropy_gain_of_fraction (Hr : HorizonRecord bath R β) {θ : ℝ} {p q : ℕ}
    (hpq : p ≤ q) (h : Hr.MergesFraction θ p q) :
    shannonEntropy (Hr.record q) - shannonEntropy (Hr.record p) = θ * Hr.condInfo p q := by
  rw [Hr.entropy_gain_eq hpq, h]; ring

/-- The stored fraction of a registration of uniform classes: `ln r / ln (r T)`, with `r` cells
written and `T` histories per class. -/
def storedFraction (r T : ℕ) : ℝ := Real.log (r : ℝ) / Real.log ((r : ℝ) * T)

open MergingRecord in
/-- **THEOREM** (the merging law, exact, for uniform classes). The merging record of equally
weighted histories into cells that each merge `T` of them keeps the fraction
`ln r / ln (r T)` of what it absorbs and merges the rest: `mergedInfo = ln T`,
`condInfo = ln (r T)`. -/
theorem mergeRecord_fraction_uniform {R₀ H κ : Type} [Fintype R₀] [DecidableEq R₀] [Fintype H]
    [DecidableEq H] [Fintype κ] [DecidableEq κ] [Nonempty H] {f : H → κ} {T : ℕ}
    (hT : ∀ c ∈ written f, (fibre f c).card = T) (μ₀ : ProbDist R₀) (c₀ : κ) (h₀ : H)
    (cap₀ cap₁ : ℝ) (hc₀ : shannonEntropy μ₀ ≤ cap₀)
    (hc₁ : shannonEntropy μ₀ + shannonEntropy (pushDist f (uniformHist H)) ≤ cap₁) :
    (mergeRecord bath f μ₀ (uniformHist H) c₀ h₀ cap₀ cap₁ hc₀ hc₁).MergesFraction
      (storedFraction (registrations f) T) 0 1 := by
  obtain ⟨-, hm⟩ := push_uniformHist_uniform hT
  have hcard := card_eq_registrations_mul hT
  unfold HorizonRecord.MergesFraction storedFraction
  rw [mergeRecord_mergedInfo, mergeRecord_condInfo, hm, uniformHist_entropy]
  have hNe : (Fintype.card H : ℝ) = registrations f * T := by exact_mod_cast hcard
  rw [hNe]
  have hr : (0 : ℝ) < registrations f := by exact_mod_cast registrations_pos f
  have hN : (0 : ℝ) < Fintype.card H := by exact_mod_cast Fintype.card_pos
  have hTpos : (0 : ℝ) < T := by
    rw [hNe] at hN; exact pos_of_mul_pos_right hN hr.le
  rw [Real.log_mul hr.ne' hTpos.ne']
  by_cases h0 : Real.log (registrations f : ℝ) + Real.log T = 0
  · have h1 := Real.log_nonneg (show (1 : ℝ) ≤ registrations f by exact_mod_cast registrations_pos f)
    have h2 := Real.log_nonneg (show (1 : ℝ) ≤ T by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (by rintro rfl; simp at hTpos))
    have hT0 : Real.log (T : ℝ) = 0 := by linarith
    rw [h0, hT0]; ring
  · field_simp; ring

/-- **THEOREM** (the merging law at a power law). With `N^w` cells of `N^{3−w}` histories each
(`MergingRecord.cellsAt`, `classAt`), `N > 1`, the stored fraction is exactly `w / 3`, for every
`N`. -/
theorem fraction_power {N : ℝ} (hN : 1 < N) (w : ℝ) :
    Real.log (MergingRecord.cellsAt N w) /
        Real.log (MergingRecord.cellsAt N w * MergingRecord.classAt N w) = w / 3 := by
  have hN0 : 0 < N := by linarith
  rw [MergingRecord.cellsAt_mul_classAt hN0, MergingRecord.cellsAt, Real.log_rpow hN0,
    Real.log_rpow hN0]
  have hl := (Real.log_pos hN).ne'
  field_simp

/-- **THEOREM**. At the programme's exponent `w = 9/4` the stored fraction is `3/4` and the merged
fraction `1/4`. -/
theorem fraction_nine_fourths {N : ℝ} (hN : 1 < N) :
    Real.log (MergingRecord.cellsAt N (9 / 4)) /
        Real.log (MergingRecord.cellsAt N (9 / 4) * MergingRecord.classAt N (9 / 4)) = 3 / 4 := by
  rw [fraction_power hN]; norm_num

/-- **THEOREM** (count accounting). A readout of `a + b` fair bits that keeps `a` of them
(`2^a` cells of `2^b` histories each) stores the fraction `a / (a + b)`. With `a = R(n)`
registrations of one bit each and `a + b = n³` histories of one bit each, the fraction is
`R(n) / n³`. -/
theorem storedFraction_pow_two (a b : ℕ) (hab : 0 < a + b) :
    storedFraction (2 ^ a) (2 ^ b) = (a : ℝ) / (a + b) := by
  unfold storedFraction
  push_cast
  rw [← pow_add, Real.log_pow, Real.log_pow]
  have hl := (Real.log_pos one_lt_two).ne'
  have : ((a + b : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hab.ne'
  push_cast at this ⊢
  field_simp

open TimeFromCancellation in
/-- **THEOREM** (finite `n`). The stored fraction of a uniform-class record with `R(n)` cells
(`R(n) = Whole.separatedRank ℝ n`, the fewest terms of a whole over `ℝ`) of the `n³` histories,
`ln R(n) / ln n³`, tends to `3/4`. At finite `n` it is not `3/4`: it depends on `n`. -/
theorem rankFraction_tendsto :
    Tendsto (fun n : ℕ => Real.log (Whole.separatedRank ℝ n : ℝ) / Real.log ((n : ℝ) ^ 3))
      atTop (𝓝 (3 / 4)) := by
  have h := log_bestTicks_div_log_tendsto
  have hlim : Tendsto (fun n : ℕ => 1 - (1 / 3) * (Real.log (bestTicks ℝ n) / Real.log (n : ℝ)))
      atTop (𝓝 (3 / 4)) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub (h.const_mul (1 / 3))
    convert this using 2; norm_num
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hl := (Real.log_pos hn1).ne'
  have hR := separatedRank_pos ℝ (show 1 ≤ n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  unfold bestTicks
  rw [Real.log_div (by positivity) hR.ne', Real.log_pow]
  push_cast
  field_simp
  ring

end Fraction

end

end Unification.RegistrationCore
