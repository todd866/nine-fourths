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

/-! ## 4. The merging record on the horizon -/

namespace Unification.RegistrationCore.HorizonPencil

open Landauer Jacobson Matrix

variable {d : ℕ}

noncomputable section

/-- The cross-section with `l` times as many registrars on the same area: density `l σ`. -/
def CrossSection.rescale {H : HorizonGeometry d} (C : CrossSection H) {l : ℝ} (hl : 0 < l) :
    CrossSection H where
  σ := l * C.σ
  σ_pos := mul_pos hl C.σ_pos
  start := C.start
  stop := C.stop
  area := C.area
  held k s := l * C.held k s
  density k s := by rw [C.density]; ring
  area_change := C.area_change

theorem CrossSection.rescale_σ {H : HorizonGeometry d} (C : CrossSection H) {l : ℝ}
    (hl : 0 < l) : (C.rescale hl).σ = l * C.σ := rfl

theorem CrossSection.rescale_gained {H : HorizonGeometry d} (C : CrossSection H) {l : ℝ}
    (hl : 0 < l) (k : Fin d → ℝ) : (C.rescale hl).gained k = l * C.gained k := by
  unfold CrossSection.gained; simp only [CrossSection.rescale]; ring

/-- **THEOREM** (the matter count is quadratic along null rays). With reversible emitters and the
named flux identification, `bits (t k) = t² bits k` on every null `k`, `t ≠ 0`: the heat law ties
the bits to `δQ = κ c (k·T k)`. -/
theorem LostRegistrars.bits_smul {H : HorizonGeometry d} {ι : Type*} (L : LostRegistrars H ι)
    (hR : L.Reversible) {k : Fin d → ℝ} (hk : IsNull k) {t : ℝ} (ht : t ≠ 0) :
    L.bits (t • k) = t ^ 2 * L.bits k := by
  have htk := (deltaA_smul H hk ht).1
  have h1 := L.heat_law hR (t • k) htk
  have h2 := L.heat_law hR k hk
  rw [H.heat_flux _ htk] at h1
  rw [H.heat_flux _ hk] at h2
  have scale : (t • k) ⬝ᵥ (H.T *ᵥ (t • k)) = t ^ 2 * (k ⬝ᵥ (H.T *ᵥ k)) := by
    rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
  rw [scale] at h1
  have hT := horizon_TU_pos H
  have hl := Real.log_pos one_lt_two
  have : H.TU * Real.log 2 * L.bits (t • k) = H.TU * Real.log 2 * (t ^ 2 * L.bits k) := by
    nlinarith
  exact mul_left_cancel₀ (mul_pos hT hl).ne' this

namespace HorizonCut

variable {H : HorizonGeometry d} {ι : Type*} {L : LostRegistrars H ι} {C : CrossSection H}
  (Hc : HorizonCut L C)

/-- **NAMED HYPOTHESIS** (`MergingLaw θ`): on every null generator `k` the horizon record merges
the fraction `1 − θ k` of the information it absorbs (`HorizonRecord.MergesFraction`). For the
merging record with uniform classes it is a theorem with `θ = ln r / ln (r T)`
(`mergeRecord_fraction_uniform`); at the power law `N^w` cells, `θ = w / 3`
(`fraction_power`). A constant `θ` is the case `fun _ => θ`. -/
def MergingLaw (θ : (Fin d → ℝ) → ℝ) : Prop :=
  ∀ k, IsNull k → (Hc.pencil k).hist.MergesFraction (θ k) (Hc.pencil k).p (Hc.pencil k).q

/-- The record's entropy gain over the pencil of `k`. -/
def entropyGain (k : Fin d → ℝ) : ℝ :=
  shannonEntropy ((Hc.pencil k).hist.record (Hc.pencil k).q) -
    shannonEntropy ((Hc.pencil k).hist.record (Hc.pencil k).p)

variable {Hc}

/-- **THEOREM** (what is merged). Under the merging law the record of a null pencil merges
`(1 − θ) ln 2 · bits` nats. -/
theorem merged_eq {θ : (Fin d → ℝ) → ℝ} (hθ : Hc.MergingLaw θ) {k : Fin d → ℝ} (hk : IsNull k) :
    Hc.merged k = (1 - θ k) * (Real.log 2 * L.bits k) := by
  unfold merged; rw [hθ k hk, Hc.labels_are_lost k hk]

/-- **THEOREM** (what is kept). Under the merging law the record of a null pencil gains
`θ ln 2 · bits` nats. No saturation is used. -/
theorem entropyGain_eq {θ : (Fin d → ℝ) → ℝ} (hθ : Hc.MergingLaw θ) {k : Fin d → ℝ}
    (hk : IsNull k) : Hc.entropyGain k = θ k * (Real.log 2 * L.bits k) := by
  unfold entropyGain
  rw [(Hc.pencil k).hist.entropy_gain_of_fraction (Hc.pencil k).hpq (hθ k hk),
    Hc.labels_are_lost k hk]

/-- **THEOREM** (the split of the Clausius entropy). With reversible emitters and the named flux
identification, the record of a null pencil keeps `θ δQ / T_U` and merges `(1 − θ) δQ / T_U`:
the Clausius entropy of what crosses, `δQ / T_U`, split in the ratio `θ : 1 − θ`. Neither
saturation nor the balance is used. -/
theorem split_clausius {θ : (Fin d → ℝ) → ℝ} (hθ : Hc.MergingLaw θ) (hR : L.Reversible)
    {k : Fin d → ℝ} (hk : IsNull k) :
    Hc.entropyGain k = θ k * (H.deltaQ k / H.TU) ∧
      Hc.merged k = (1 - θ k) * (H.deltaQ k / H.TU) := by
  have hq : Real.log 2 * L.bits k = H.deltaQ k / H.TU := by
    rw [L.heat_law hR k hk]; field_simp [(horizon_TU_pos H).ne']
  exact ⟨by rw [entropyGain_eq hθ hk, hq], by rw [merged_eq hθ hk, hq]⟩

/-- **THEOREM** (the merged part is paid). The record of a null pencil exports at least
`k_B T (1 − θ) ln 2 · bits`; with its bath at `k_B T = T_U` and reversible emitters, at least
`(1 − θ) δQ`. -/
theorem heat_ge_merging {θ : (Fin d → ℝ) → ℝ} (hθ : Hc.MergingLaw θ) {k : Fin d → ℝ}
    (hk : IsNull k) :
    (Hc.pencil k).bath.kT * ((1 - θ k) * (Real.log 2 * L.bits k)) ≤ Hc.heat k := by
  rw [← merged_eq hθ hk]; exact (Hc.pencil k).hist.heat_ge_merged _ _

theorem heat_ge_flux {θ : (Fin d → ℝ) → ℝ} (hθ : Hc.MergingLaw θ) (hR : L.Reversible)
    {k : Fin d → ℝ} (hk : IsNull k) (hT : (Hc.pencil k).bath.kT = H.TU) :
    (1 - θ k) * H.deltaQ k ≤ Hc.heat k := by
  have h := heat_ge_merging hθ hk
  have hTU := (horizon_TU_pos H).ne'
  have hq : Real.log 2 * L.bits k = H.deltaQ k / H.TU := by
    rw [L.heat_law hR k hk]; field_simp
  rw [hT, hq] at h
  calc (1 - θ k) * H.deltaQ k = H.TU * ((1 - θ k) * (H.deltaQ k / H.TU)) := by field_simp
    _ ≤ Hc.heat k := h

/-! ### Branch (S): the horizon is saturated at both ends -/

/-- **THEOREM** (saturated horizon). If the record of a null pencil is saturated at both ends, the
registrars the cross-section gains are `θ` times the bits that cross:
`C.gained k = θ k · L.bits k`. -/
theorem gained_of_saturated {θ : (Fin d → ℝ) → ℝ} (hθ : Hc.MergingLaw θ) {k : Fin d → ℝ}
    (hk : IsNull k) (hs : Hc.SaturatedStart k) (hq : Hc.SaturatedStop k) :
    C.gained k = θ k * L.bits k := by
  have hg := Hc.growth_eq hk
  have he := entropyGain_eq hθ hk
  unfold entropyGain at he
  unfold SaturatedStart HorizonRecord.Saturated at hs
  unfold SaturatedStop HorizonRecord.Saturated at hq
  rw [← hs, ← hq, he, ← C.gained_eq hk] at hg
  have hl := (Real.log_pos one_lt_two).ne'
  apply mul_left_cancel₀ hl
  linarith

/-- **THEOREM** (the extra term). Saturated at both ends, the balance fails on a null pencil by
exactly the merged bits: `L.bits k − C.gained k = (1 − θ k) · L.bits k`. -/
theorem bits_sub_gained {θ : (Fin d → ℝ) → ℝ} (hθ : Hc.MergingLaw θ) {k : Fin d → ℝ}
    (hk : IsNull k) (hs : Hc.SaturatedStart k) (hq : Hc.SaturatedStop k) :
    L.bits k - C.gained k = (1 - θ k) * L.bits k := by
  rw [gained_of_saturated hθ hk hs hq]; ring

/-- **THEOREM**. Saturated at both ends, a null pencil that loses bits and does not keep all it
absorbs (`θ k ≠ 1`) does not balance. -/
theorem balance_fails_of_saturated {θ : (Fin d → ℝ) → ℝ} (hθ : Hc.MergingLaw θ) {k : Fin d → ℝ}
    (hk : IsNull k) (hs : Hc.SaturatedStart k) (hq : Hc.SaturatedStop k) (hθ1 : θ k ≠ 1)
    (hb : L.bits k ≠ 0) : L.bits k ≠ C.gained k := by
  intro h
  have := bits_sub_gained hθ hk hs hq
  rw [h, sub_self] at this
  rcases mul_eq_zero.1 this.symm with h1 | h1
  · exact hθ1 (by linarith)
  · exact hb (h ▸ h1)

/-- **THEOREM** (rescaled density). Saturated on every null pencil with a constant stored
fraction `θ > 0`, the matter count balances the cross-section with `1/θ` times as many
registrars per unit area: `RegistrationBalance L (C.rescale θ⁻¹)`. -/
theorem balance_rescaled {θ : ℝ} (hθ0 : 0 < θ) (hθ : Hc.MergingLaw fun _ => θ)
    (hS : Hc.HorizonSaturated) : RegistrationBalance L (C.rescale (inv_pos.2 hθ0)) := by
  intro k hk
  rw [CrossSection.rescale_gained, gained_of_saturated hθ hk (hS k hk).1 (hS k hk).2]
  field_simp

/-- **THEOREM** (a stored fraction that depends on the direction). Saturated on every null pencil,
if two null generators that both lose bits have different stored fractions, then no cross-section
count, at any density, balances the matter count. -/
theorem no_balance_of_varying {θ : (Fin d → ℝ) → ℝ} (hθ : Hc.MergingLaw θ)
    (hS : Hc.HorizonSaturated) {k₁ k₂ : Fin d → ℝ} (h₁ : IsNull k₁) (h₂ : IsNull k₂)
    (hb₁ : L.bits k₁ ≠ 0) (hb₂ : L.bits k₂ ≠ 0) (hne : θ k₁ ≠ θ k₂) (C' : CrossSection H) :
    ¬ RegistrationBalance L C' := by
  intro hB
  have key : ∀ k, IsNull k → L.bits k ≠ 0 → θ k = C.σ / C'.σ := by
    intro k hk hb
    have e1 := hB k hk
    rw [C'.gained_eq hk] at e1
    have e2 := gained_of_saturated hθ hk (hS k hk).1 (hS k hk).2
    rw [C.gained_eq hk, e1] at e2
    have hA : H.deltaA k ≠ 0 := by
      intro h0; rw [h0, mul_zero] at e1; exact hb e1
    have hσ' := C'.σ_pos.ne'
    have : C.σ = θ k * C'.σ := by
      have := mul_right_cancel₀ hA (show C.σ * H.deltaA k = (θ k * C'.σ) * H.deltaA k by
        rw [e2]; ring)
      exact this
    field_simp; linarith
  exact hne ((key k₁ h₁ hb₁).trans (key k₂ h₂ hb₂).symm)

/-! ### Branch (D): the capacity follows the area, the record does not fill it -/

/-- **THEOREM** (unsaturated end). Saturated at the start of a null pencil, the balance holds there
exactly when the record ends short of its capacity by the merged information,
`(1 − θ k) ln 2 · bits`. -/
theorem balance_at_iff_deficit {θ : (Fin d → ℝ) → ℝ} (hθ : Hc.MergingLaw θ) {k : Fin d → ℝ}
    (hk : IsNull k) (hs : Hc.SaturatedStart k) :
    L.bits k = C.gained k ↔ Hc.deficitStop k = (1 - θ k) * (Real.log 2 * L.bits k) := by
  rw [Hc.balance_at_iff hk, (Hc.pencil k).hist.growth_eq_info_iff (Hc.pencil k).hpq hs,
    ← merged_eq hθ hk]
  rfl

end HorizonCut

/-! ### Einstein's equation with a merging horizon record -/

section Capstone

variable {ι : Type*}

/-- **THEOREM** (branch S: saturated horizon, rescaled coupling). Hypotheses 1–3 of
`einstein_iff_deficit_eq_merged`, every null pencil's record saturated at both ends
(`HorizonSaturated`) and merging with one stored fraction `θ > 0` (`MergingLaw`) at every point.
Then Einstein's equation holds with the coupling of the density `σ / θ`:
`R − ½ (tr R) G + Λ G = (2π θ / ħ σ ln 2) T`, i.e. `G_N = θ / (4 ħ σ ln 2)`
(`newtonG_merging`). -/
theorem einstein_of_saturated_merging {M : Type*} (hd : 3 ≤ d) (F : SpacetimeHorizonField M d)
    (L : ∀ x, LostRegistrars (F.horizon x) ι) (C : ∀ x, CrossSection (F.horizon x)) {σ : ℝ}
    (hσ : 0 < σ) (hCσ : ∀ x, (C x).σ = σ) (hR : ∀ x, (L x).Reversible)
    (Hc : ∀ x, HorizonCut (L x) (C x)) {θ : ℝ} (hθ0 : 0 < θ)
    (hθ : ∀ x, (Hc x).MergingLaw fun _ => θ) (hS : ∀ x, (Hc x).HorizonSaturated) :
    ∃ Λ : ℝ, ∀ x : M,
        F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d +
          Λ • minkowskiMatrix d = couplingConstant F.ħ (θ⁻¹ * σ * Real.log 2) • F.T x :=
  (balance_iff_einstein hd F L (fun x => (C x).rescale (inv_pos.2 hθ0))
      (mul_pos (inv_pos.2 hθ0) hσ) (fun x => by rw [CrossSection.rescale_σ, hCσ x]) hR).1
    fun x => HorizonCut.balance_rescaled hθ0 (hθ x) (hS x)

/-- **THEOREM**. Newton's constant at the density `σ / θ` is `θ / (4 ħ σ ln 2)`: `θ` times the
value at `σ`. -/
theorem newtonG_merging (ħ σ : ℝ) {θ : ℝ} (hθ : θ ≠ 0) :
    newtonG ħ (θ⁻¹ * σ * Real.log 2) = θ * newtonG ħ (σ * Real.log 2) := by
  unfold newtonG; field_simp

/-- **THEOREM** (branch S: the field equation at the density `σ` fails). Under the hypotheses of
`balance_iff_einstein`, if at some point some null pencil's record is saturated at both ends,
merges with stored fraction `θ k ≠ 1`, and loses a nonzero number of bits, then Einstein's
equation with coupling `2π / (ħ σ ln 2)` does not hold. -/
theorem not_einstein_of_saturated_merging {M : Type*} (hd : 3 ≤ d)
    (F : SpacetimeHorizonField M d) (L : ∀ x, LostRegistrars (F.horizon x) ι)
    (C : ∀ x, CrossSection (F.horizon x)) {σ : ℝ} (hσ : 0 < σ) (hCσ : ∀ x, (C x).σ = σ)
    (hR : ∀ x, (L x).Reversible) (Hc : ∀ x, HorizonCut (L x) (C x)) (x₀ : M)
    {θ : (Fin d → ℝ) → ℝ} (hθ : (Hc x₀).MergingLaw θ) {k : Fin d → ℝ} (hk : IsNull k)
    (hs : (Hc x₀).SaturatedStart k) (hq : (Hc x₀).SaturatedStop k) (hθ1 : θ k ≠ 1)
    (hb : (L x₀).bits k ≠ 0) :
    ¬ ∃ Λ : ℝ, ∀ x : M,
        F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d +
          Λ • minkowskiMatrix d = couplingConstant F.ħ (σ * Real.log 2) • F.T x := by
  intro hE
  have hB := (balance_iff_einstein hd F L C hσ hCσ hR).2 hE x₀ k hk
  exact HorizonCut.balance_fails_of_saturated hθ hk hs hq hθ1 hb hB

/-- **THEOREM** (branch S with a direction-dependent fraction: no coupling works). Under the
hypotheses of `balance_iff_einstein`, if at some point the horizon is saturated on every null
pencil and two null generators that lose bits have different stored fractions, then for no
density `σ' > 0` does Einstein's equation hold with coupling `2π / (ħ σ' ln 2)`. -/
theorem not_einstein_of_varying {M : Type*} (hd : 3 ≤ d) (F : SpacetimeHorizonField M d)
    (L : ∀ x, LostRegistrars (F.horizon x) ι) (C : ∀ x, CrossSection (F.horizon x)) {σ : ℝ}
    (hσ : 0 < σ) (hCσ : ∀ x, (C x).σ = σ) (hR : ∀ x, (L x).Reversible)
    (Hc : ∀ x, HorizonCut (L x) (C x)) (x₀ : M) {θ : (Fin d → ℝ) → ℝ}
    (hθ : (Hc x₀).MergingLaw θ) (hS : (Hc x₀).HorizonSaturated) {k₁ k₂ : Fin d → ℝ}
    (h₁ : IsNull k₁) (h₂ : IsNull k₂) (hb₁ : (L x₀).bits k₁ ≠ 0) (hb₂ : (L x₀).bits k₂ ≠ 0)
    (hne : θ k₁ ≠ θ k₂) {σ' : ℝ} (hσ' : 0 < σ') :
    ¬ ∃ Λ : ℝ, ∀ x : M,
        F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d +
          Λ • minkowskiMatrix d = couplingConstant F.ħ (σ' * Real.log 2) • F.T x := by
  intro hE
  have hl : 0 < σ' / σ := div_pos hσ' hσ
  have hB := (balance_iff_einstein hd F L (fun x => (C x).rescale hl) hσ'
    (fun x => by rw [CrossSection.rescale_σ, hCσ x]; field_simp) hR).2 hE x₀
  exact HorizonCut.no_balance_of_varying hθ hS h₁ h₂ hb₁ hb₂ hne _ hB

/-- **THEOREM** (branch D: unsaturated end, coupling unchanged). Hypotheses 1–4 of
`einstein_iff_deficit_eq_merged` and the merging law at every point: Einstein's equation with
coupling `2π / (ħ σ ln 2)` holds exactly when every null pencil's record ends short of its
capacity by `(1 − θ) ln 2 · bits`, the information it merged. -/
theorem einstein_iff_deficit_merging {M : Type*} (hd : 3 ≤ d) (F : SpacetimeHorizonField M d)
    (L : ∀ x, LostRegistrars (F.horizon x) ι) (C : ∀ x, CrossSection (F.horizon x)) {σ : ℝ}
    (hσ : 0 < σ) (hCσ : ∀ x, (C x).σ = σ) (hR : ∀ x, (L x).Reversible)
    (Hc : ∀ x, HorizonCut (L x) (C x)) (hs : ∀ x k, IsNull k → (Hc x).SaturatedStart k)
    {θ : M → (Fin d → ℝ) → ℝ} (hθ : ∀ x, (Hc x).MergingLaw (θ x)) :
    (∃ Λ : ℝ, ∀ x : M,
        F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d +
          Λ • minkowskiMatrix d = couplingConstant F.ħ (σ * Real.log 2) • F.T x) ↔
      ∀ x k, IsNull k → (Hc x).deficitStop k = (1 - θ x k) * (Real.log 2 * (L x).bits k) := by
  rw [einstein_iff_deficit_eq_merged hd F L C hσ hCσ hR Hc hs]
  exact forall_congr' fun x => forall_congr' fun k => forall_congr' fun hk => by
    rw [HorizonCut.merged_eq (hθ x) hk]

end Capstone

/-! ### Obstructions on the whole null cone -/

namespace HorizonCut

variable {H : HorizonGeometry d} {ι : Type*} {L : LostRegistrars H ι} {C : CrossSection H}

/-- **THEOREM** (obstruction: uniform labels). With reversible emitters and the named flux
identification, if on every null generator the information the record absorbs is the logarithm
of a natural number (a label uniform on finitely many histories, as in `mergeRecord` with
`uniformHist`, whose absorbed information is `ln |H|`), then no null pencil loses a bit. The
absorbed information `ln 2 · bits (t k) = t² ln 2 · bits k` takes uncountably many values along a
ray, the logarithms of natural numbers countably many. -/
theorem bits_eq_zero_of_log_nat (Hc : HorizonCut L C) (hR : L.Reversible)
    (hlog : ∀ k, IsNull k → ∃ N : ℕ,
      (Hc.pencil k).hist.condInfo (Hc.pencil k).p (Hc.pencil k).q = Real.log N) :
    ∀ k, IsNull k → L.bits k = 0 := by
  intro k hk
  by_contra hb
  set S : Set ℝ := Set.range (fun N : ℕ => Real.log N)
  have hS : S.Countable := Set.countable_range _
  set g : ℝ → ℝ := fun s => Real.log 2 * (Real.exp (2 * s) * L.bits k)
  have hmaps : Set.MapsTo g Set.univ S := by
    intro s _
    have ht : Real.exp s ≠ 0 := (Real.exp_pos s).ne'
    have htk := (deltaA_smul H hk ht).1
    obtain ⟨N, hN⟩ := hlog _ htk
    rw [Hc.labels_are_lost _ htk, L.bits_smul hR hk ht] at hN
    refine ⟨N, ?_⟩
    simp only [g]
    rw [← hN, show Real.exp (2 * s) = Real.exp s ^ 2 by rw [← Real.exp_nat_mul]; norm_num]
  have hinj : Set.InjOn g Set.univ := by
    intro s₁ _ s₂ _ h
    have hc : Real.log 2 * L.bits k ≠ 0 := mul_ne_zero (Real.log_pos one_lt_two).ne' hb
    have : Real.exp (2 * s₁) = Real.exp (2 * s₂) := by
      have h' : (Real.log 2 * L.bits k) * Real.exp (2 * s₁) =
          (Real.log 2 * L.bits k) * Real.exp (2 * s₂) := by simp only [g] at h; linarith
      exact mul_left_cancel₀ hc h'
    have := Real.exp_injective this
    linarith
  exact Cardinal.not_countable_real (hmaps.countable_of_injOn hinj hS)

end HorizonCut

/-! ### Exponents: bits against area -/

/-- **THEOREM**. With `A = N²` cells of the cut, `N^{9/4}` registrations are `A^{9/8}`. -/
theorem nine_fourths_of_area {N : ℝ} (hN : 0 ≤ N) :
    (N ^ (2 : ℝ)) ^ ((9 : ℝ) / 8) = N ^ ((9 : ℝ) / 4) := by
  rw [← Real.rpow_mul hN]; norm_num

/-- **THEOREM**. With `R = A` registrations, `R^{4/3}` histories: `(R^{3/4})³ = R^{9/4}`; so if the
registrations are the cut's registrars, the histories crossing are `A^{4/3}`. -/
theorem histories_of_registrations {A : ℝ} (hA : 0 ≤ A) :
    (A ^ ((4 : ℝ) / 9)) ^ (3 : ℝ) = A ^ ((4 : ℝ) / 3) ∧
      (A ^ ((4 : ℝ) / 9)) ^ ((9 : ℝ) / 4) = A := by
  constructor
  · rw [← Real.rpow_mul hA]; norm_num
  · rw [← Real.rpow_mul hA]; norm_num

/-- **THEOREM** (an exponent other than `1` is not an area law). If `α ≠ 1`, no `σ` makes
`A^α = σ A` for every `A > 0`. -/
theorem not_area_law_of_exponent {α : ℝ} (hα : α ≠ 1) : ¬ ∃ σ : ℝ, ∀ A : ℝ, 0 < A → A ^ α = σ * A := by
  rintro ⟨σ, h⟩
  have h1 := h 1 one_pos
  rw [Real.one_rpow, mul_one] at h1
  have h2 := h 2 two_pos
  rw [← h1, one_mul] at h2
  have : Real.log ((2 : ℝ) ^ α) = Real.log 2 := by rw [h2]
  rw [Real.log_rpow two_pos] at this
  exact hα (mul_right_cancel₀ (Real.log_pos one_lt_two).ne' (by linarith))

/-- **THEOREM** (a logarithm is not an area law). No `σ` makes `b ln A = σ A` for every `A > 0`
unless `b = 0`. -/
theorem not_area_law_of_log {b : ℝ} (hb : b ≠ 0) :
    ¬ ∃ σ : ℝ, ∀ A : ℝ, 0 < A → b * Real.log A = σ * A := by
  rintro ⟨σ, h⟩
  have h1 := h 1 one_pos
  rw [Real.log_one, mul_zero] at h1
  have h2 := h 2 two_pos
  have hσ0 : σ = 0 := by linarith
  rw [hσ0, zero_mul] at h2
  exact (mul_ne_zero hb (Real.log_pos one_lt_two).ne') h2

/-- **THEOREM** (obstruction: a power law between what crosses and what is held). With reversible
emitters and the named flux identification, if on every null generator with `δA ≥ 0` the bits
that cross are `b · gained^α` with `b > 0` and `α ≠ 1`, then `δA = 0` on every such generator.
Both counts scale as `t²` along a null ray (`bits_smul`, `deltaA_smul`); `t² = t^{2α}` fails at
`t = 2`. -/
theorem power_law_vanish {H : HorizonGeometry d} {ι : Type*} (L : LostRegistrars H ι)
    (C : CrossSection H) (hR : L.Reversible) {b α : ℝ} (hb : 0 < b) (hα : α ≠ 1)
    (hpow : ∀ k, IsNull k → 0 ≤ H.deltaA k → L.bits k = b * C.gained k ^ α) :
    ∀ k, IsNull k → 0 ≤ H.deltaA k → H.deltaA k = 0 := by
  intro k hk hA
  obtain ⟨h2k, hδ⟩ := deltaA_smul H hk (two_ne_zero : (2 : ℝ) ≠ 0)
  have hA2 : 0 ≤ H.deltaA ((2 : ℝ) • k) := by rw [hδ]; positivity
  have e1 := hpow _ h2k hA2
  have e0 := hpow k hk hA
  rw [L.bits_smul hR hk two_ne_zero, C.gained_eq h2k, hδ] at e1
  rw [C.gained_eq hk] at e0
  have hg : 0 ≤ C.σ * H.deltaA k := mul_nonneg C.σ_pos.le hA
  rw [show C.σ * ((2 : ℝ) ^ 2 * H.deltaA k) = (2 : ℝ) ^ 2 * (C.σ * H.deltaA k) by ring,
    Real.mul_rpow (by positivity) hg, e0] at e1
  -- `4 b g^α = b 4^α g^α`.
  have hne : ((2 : ℝ) ^ 2) ^ α ≠ (2 : ℝ) ^ 2 := by
    intro h
    have : Real.log (((2 : ℝ) ^ 2) ^ α) = Real.log ((2 : ℝ) ^ 2) := by rw [h]
    rw [Real.log_rpow (by positivity)] at this
    have hl : Real.log ((2 : ℝ) ^ 2) ≠ 0 := (Real.log_pos (by norm_num)).ne'
    exact hα (mul_right_cancel₀ hl (by linarith))
  have hz : (C.σ * H.deltaA k) ^ α = 0 := by
    have : b * (C.σ * H.deltaA k) ^ α * ((2 : ℝ) ^ 2 - ((2 : ℝ) ^ 2) ^ α) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact (mul_eq_zero.1 h).resolve_left hb.ne'
    · exact absurd (by linarith : ((2 : ℝ) ^ 2) ^ α = (2 : ℝ) ^ 2) hne
  rcases (Real.rpow_eq_zero_iff_of_nonneg hg).1 hz with ⟨h0, -⟩
  exact (mul_eq_zero.1 h0).resolve_left C.σ_pos.ne'

/-- **THEOREM** (obstruction: a logarithmic law). With reversible emitters and the named flux
identification, if on every null generator with `δA ≥ 0` the bits that cross are
`b ln (gained)` with `b ≠ 0`, then `δA = 0` on every such generator. -/
theorem log_law_vanish {H : HorizonGeometry d} {ι : Type*} (L : LostRegistrars H ι)
    (C : CrossSection H) (hR : L.Reversible) {b : ℝ} (hb : b ≠ 0)
    (hlog : ∀ k, IsNull k → 0 ≤ H.deltaA k → L.bits k = b * Real.log (C.gained k)) :
    ∀ k, IsNull k → 0 ≤ H.deltaA k → H.deltaA k = 0 := by
  intro k hk hA
  have scale : ∀ t : ℝ, 1 < t → Real.log (t ^ 2) + Real.log (C.gained k) =
      t ^ 2 * Real.log (C.gained k) ∨ C.gained k = 0 := by
    intro t ht
    obtain ⟨htk, hδ⟩ := deltaA_smul H hk (by linarith : t ≠ 0)
    have hAt : 0 ≤ H.deltaA (t • k) := by rw [hδ]; positivity
    have e1 := hlog _ htk hAt
    have e0 := hlog k hk hA
    rw [L.bits_smul hR hk (by linarith), C.gained_eq htk, hδ, e0] at e1
    rcases (mul_nonneg C.σ_pos.le hA).eq_or_lt with h0 | hpos
    · right; rw [C.gained_eq hk]; exact h0.symm
    · left
      rw [show C.σ * (t ^ 2 * H.deltaA k) = t ^ 2 * (C.σ * H.deltaA k) by ring,
        Real.log_mul (by positivity) hpos.ne'] at e1
      rw [C.gained_eq hk] at e1 ⊢
      exact mul_left_cancel₀ hb (by linear_combination e1.symm)
  rcases scale 2 one_lt_two with h2 | h0
  · rcases scale 3 (by norm_num) with h3 | h0
    · -- `ln g = ln 4 / 3` and `ln g = ln 9 / 8`, and `8 ln 4 ≠ 3 ln 9`.
      exfalso
      norm_num at h2 h3
      have e : Real.log ((4 : ℝ) ^ 8) = Real.log ((9 : ℝ) ^ 3) := by
        rw [Real.log_pow, Real.log_pow]; push_cast; linarith
      have := Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity)) e
      norm_num at this
    · rw [C.gained_eq hk] at h0; exact (mul_eq_zero.1 h0).resolve_left C.σ_pos.ne'
  · rw [C.gained_eq hk] at h0; exact (mul_eq_zero.1 h0).resolve_left C.σ_pos.ne'

end

end Unification.RegistrationCore.HorizonPencil

/-! ## 5. Saturation from the finite cut -/

namespace Unification.RegistrationCore

open Landauer Finset

noncomputable section

section Saturation

/-- **THEOREM** (the equality case of `log |B|`). A distribution supported on a nonempty finset `B`
has entropy exactly `ln |B|` if and only if it is uniform on `B`. -/
theorem shannonEntropy_eq_log_card_iff {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (q : ProbDist Ω)
    (B : Finset Ω) (hB : B.Nonempty) (hsupp : ∀ x ∉ B, q.prob x = 0) :
    shannonEntropy q = Real.log (B.card : ℝ) ↔ ∀ x ∈ B, q.prob x = (B.card : ℝ)⁻¹ := by
  have hn : (0 : ℝ) < B.card := Nat.cast_pos.2 hB.card_pos
  have hS : shannonEntropy q = ∑ x ∈ B, Real.negMulLog (q.prob x) := by
    unfold shannonEntropy
    refine (Finset.sum_subset (subset_univ B) fun x _ hx => ?_).symm
    rw [hsupp x hx, Real.negMulLog_zero]
  have hsum : ∑ x ∈ B, q.prob x = 1 := by
    rw [← q.sum_eq_one]
    exact Finset.sum_subset (subset_univ B) fun x _ hx => hsupp x hx
  set g : Ω → ℝ := fun x => (B.card : ℝ)⁻¹ - q.prob x -
    (Real.negMulLog (q.prob x) - q.prob x * Real.log B.card) with hgdef
  have key : ∀ x, 0 < q.prob x →
      q.prob x * Real.log ((B.card : ℝ)⁻¹ / q.prob x) =
        Real.negMulLog (q.prob x) - q.prob x * Real.log B.card := by
    intro x hpos
    rw [Real.log_div (inv_pos.2 hn).ne' hpos.ne', Real.log_inv, Real.negMulLog]; ring
  have h3 : ∀ x, 0 < q.prob x →
      q.prob x * ((B.card : ℝ)⁻¹ / q.prob x - 1) = (B.card : ℝ)⁻¹ - q.prob x := by
    intro x hpos; field_simp
  have hg : ∀ x, 0 ≤ g x := by
    intro x
    rcases (q.nonneg x).eq_or_lt with h0 | hpos
    · simp only [hgdef, ← h0, Real.negMulLog_zero, zero_mul, sub_zero]; positivity
    · have hr : 0 < (B.card : ℝ)⁻¹ / q.prob x := by positivity
      have h2 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hr) hpos.le
      rw [key x hpos, h3 x hpos] at h2
      simp only [hgdef]; linarith
  have hsumg : ∑ x ∈ B, g x = Real.log B.card - shannonEntropy q := by
    simp only [hgdef, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul,
      hsum, ← hS]
    field_simp; ring
  constructor
  · intro hH x hx
    have hz : ∑ x ∈ B, g x = 0 := by rw [hsumg, hH, sub_self]
    have hgx := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hg y)).1 hz x hx
    rcases (q.nonneg x).eq_or_lt with h0 | hpos
    · exfalso
      simp only [hgdef, ← h0, Real.negMulLog_zero, zero_mul, sub_zero] at hgx
      exact (inv_pos.2 hn).ne' hgx
    · by_contra hne
      have hr : 0 < (B.card : ℝ)⁻¹ / q.prob x := by positivity
      have hr1 : (B.card : ℝ)⁻¹ / q.prob x ≠ 1 := by
        intro h1; apply hne; rw [div_eq_one_iff_eq hpos.ne'] at h1; exact h1.symm
      have h2 := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos hr hr1) hpos
      rw [key x hpos, h3 x hpos] at h2
      simp only [hgdef] at hgx; linarith
  · intro hU
    have : q = ProbDist.uniformOn B hB := by
      ext x
      by_cases hx : x ∈ B
      · simp [ProbDist.uniformOn, hx, hU x hx]
      · simp [ProbDist.uniformOn, hx, hsupp x hx]
    rw [this, shannonEntropy_uniformOn]

/-- **THEOREM** (saturation of a finite cut). A record whose content at step `k` lies in the finite
set `states k`, with capacity `ln |states k|` (`HorizonRecord.ofStates`), is saturated at `k`
exactly when its law is uniform on `states k`: every distinguishable state of the cut carries
the same weight. -/
theorem HorizonRecord.ofStates_saturated_iff {bath : ThermalBath} {R β : Type*} [Fintype R]
    [DecidableEq R] [Fintype β] [DecidableEq β] (Hs : CorrRecordHistory bath R β)
    (states : ℕ → Finset R) (hne : ∀ k, (states k).Nonempty)
    (hsupp : ∀ k, ∀ r ∉ states k, (Hs.record k).prob r = 0) (k : ℕ) :
    (HorizonRecord.ofStates Hs states hne hsupp).Saturated k ↔
      ∀ r ∈ states k, (Hs.record k).prob r = ((states k).card : ℝ)⁻¹ :=
  shannonEntropy_eq_log_card_iff _ _ (hne k) (hsupp k)

open MergingRecord

variable {R₀ H κ : Type} [Fintype R₀] [DecidableEq R₀] [Fintype H] [DecidableEq H]
  [Fintype κ] [DecidableEq κ]

theorem push_prob_eq_zero_of_not_written (f : H → κ) (ν : ProbDist H) {c : κ}
    (hc : c ∉ written f) : (pushDist f ν).prob c = 0 := by
  rw [pushDist_prob]
  change ∑ x ∈ fibre f c, ν.prob x = 0
  rw [fibre_eq_empty_of_not_mem hc, Finset.sum_empty]

/-- **THEOREM** (the merging record is a finite cut). If `μ₀` lives on `S₀`, the record after the
registration lives on `S₀ × (cells written)`, a set of `|S₀| · r` states. -/
theorem mergeRecord_support_one (bath : ThermalBath) (f : H → κ) (μ₀ : ProbDist R₀)
    (ν : ProbDist H) (c₀ : κ) (h₀ : H) (cap₀ cap₁ : ℝ) (hc₀ hc₁) (S₀ : Finset R₀)
    (hS₀ : ∀ r ∉ S₀, μ₀.prob r = 0) :
    (∀ x ∉ S₀ ×ˢ written f,
        ((mergeRecord bath f μ₀ ν c₀ h₀ cap₀ cap₁ hc₀ hc₁).record 1).prob x = 0) ∧
      (S₀ ×ˢ written f).card = S₀.card * registrations f := by
  refine ⟨fun x hx => ?_, Finset.card_product _ _⟩
  change ((mergeHistory bath f μ₀ ν c₀ h₀).record (0 + 1)).prob x = 0
  rw [mergeHistory_record_succ]
  simp only [ProbDist.prod]
  rcases Finset.mem_product.not.1 hx |> not_and_or.1 with h | h
  · rw [hS₀ _ h, zero_mul]
  · rw [push_prob_eq_zero_of_not_written f ν h, mul_zero]

/-- **THEOREM** (saturation after a registration). Saturated at the start (`H(μ₀) = cap₀`), with
the capacity after the registration `cap₀ + ln r` (the cut's distinguishable states multiplied by
the `r` cells written), the merging record is saturated after the registration exactly when the
written cells carry `ln r`, that is, exactly when they are equally likely. -/
theorem mergeRecord_saturated_one_iff [Nonempty H] (bath : ThermalBath) (f : H → κ)
    (μ₀ : ProbDist R₀) (ν : ProbDist H) (c₀ : κ) (h₀ : H) (cap₀ : ℝ) (hc₀ hc₁)
    (h0 : shannonEntropy μ₀ = cap₀) :
    (mergeRecord bath f μ₀ ν c₀ h₀ cap₀ (cap₀ + Real.log (registrations f : ℝ)) hc₀ hc₁).Saturated 1 ↔
      ∀ c ∈ written f, (pushDist f ν).prob c = ((registrations f : ℝ))⁻¹ := by
  unfold HorizonRecord.Saturated
  rw [mergeRecord_entropy_one, mergeRecord_cap_one, h0, add_right_inj]
  exact shannonEntropy_eq_log_card_iff _ (written f) (Finset.univ_nonempty.image f)
    (fun c hc => push_prob_eq_zero_of_not_written f ν hc)

/-- **THEOREM** (saturation from the merging law). Equally weighted histories, uniform classes,
and a start uniform on the cut's states `S₀`: the merging record with the finite-cut capacities
`ln |S₀|` and `ln (|S₀| · r)` is saturated before and after the registration. -/
theorem mergeRecord_saturated_of_uniform [Nonempty H] (bath : ThermalBath) {f : H → κ} {T : ℕ}
    (hT : ∀ c ∈ written f, (fibre f c).card = T) (S₀ : Finset R₀) (hS : S₀.Nonempty) (c₀ : κ)
    (h₀ : H) (hc₀ hc₁) :
    (mergeRecord bath f (ProbDist.uniformOn S₀ hS) (uniformHist H) c₀ h₀
        (Real.log (S₀.card : ℝ)) (Real.log (S₀.card : ℝ) + Real.log (registrations f : ℝ))
        hc₀ hc₁).Saturated 0 ∧
      (mergeRecord bath f (ProbDist.uniformOn S₀ hS) (uniformHist H) c₀ h₀
        (Real.log (S₀.card : ℝ)) (Real.log (S₀.card : ℝ) + Real.log (registrations f : ℝ))
        hc₀ hc₁).Saturated 1 := by
  have h0 := shannonEntropy_uniformOn S₀ hS
  refine ⟨?_, ?_⟩
  · unfold HorizonRecord.Saturated
    rw [mergeRecord_entropy_zero, mergeRecord_cap_zero, h0]
  · unfold HorizonRecord.Saturated
    rw [mergeRecord_entropy_one, mergeRecord_cap_one, h0, (push_uniformHist_uniform hT).1]

/-- The readout of three equally weighted histories into two cells, one of class size `1` and one
of class size `2`. -/
def unequalReadout : Fin 3 → Bool := fun x => decide (x = 0)

theorem unequalReadout_registrations : registrations unequalReadout = 2 := by decide

theorem unequalReadout_entropy :
    shannonEntropy (pushDist unequalReadout (uniformHist (Fin 3))) =
      Real.log 3 - (2 / 3) * Real.log 2 := by
  rw [shannonEntropy_push_uniformHist, Fintype.sum_bool]
  have h1 : (fibre unequalReadout true).card = 1 := by decide
  have h2 : (fibre unequalReadout false).card = 2 := by decide
  rw [h1, h2]
  simp only [Fintype.card_fin, Nat.cast_one, Nat.cast_ofNat, Real.log_one, mul_zero, zero_add]
  ring

theorem unequalReadout_entropy_lt : Real.log 3 - (2 / 3) * Real.log 2 < Real.log 2 := by
  have h : Real.log ((3 : ℝ) ^ 3) < Real.log ((2 : ℝ) ^ 5) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h
  linarith

/-- **THEOREM** (saturation does not follow from the registration core alone). There is a merging
record of three equally weighted histories into two cells (`unequalReadout`) whose capacities are
the finite cut's own (`ln 1` before, `ln (1 · r)` after, `r = 2` cells written), saturated before
the registration and not after it: the cells are not equally likely (classes of sizes `1` and `2`). -/
theorem unequal_classes_unsaturated (bath : ThermalBath) :
    ∃ Hr : HorizonRecord bath (Unit × Bool) (Fin 3),
      Hr.cap 0 = Real.log (1 : ℕ) ∧ Hr.cap 1 = Real.log ((1 * registrations unequalReadout : ℕ)) ∧
      Hr.Saturated 0 ∧ ¬ Hr.Saturated 1 ∧ ¬ Hr.MergeFree 0 1 := by
  have hl := Real.log_pos one_lt_two
  have hE := unequalReadout_entropy
  have hlt := unequalReadout_entropy_lt
  have hc₀ : shannonEntropy (ProbDist.pointMass ()) ≤ 0 := by rw [shannonEntropy_pointMass]
  have hc₁ : shannonEntropy (ProbDist.pointMass ()) +
      shannonEntropy (pushDist unequalReadout (uniformHist (Fin 3))) ≤ Real.log 2 := by
    rw [shannonEntropy_pointMass, hE]; linarith
  refine ⟨mergeRecord bath unequalReadout (ProbDist.pointMass ()) (uniformHist (Fin 3)) false 0
    0 (Real.log 2) hc₀ hc₁, ?_, ?_, ?_, ?_, ?_⟩
  · simp [mergeRecord_cap_zero]
  · rw [mergeRecord_cap_one, unequalReadout_registrations]; norm_num
  · unfold HorizonRecord.Saturated
    rw [mergeRecord_entropy_zero, mergeRecord_cap_zero, shannonEntropy_pointMass]
  · unfold HorizonRecord.Saturated
    rw [mergeRecord_entropy_one, mergeRecord_cap_one, shannonEntropy_pointMass, hE]
    intro h; linarith
  · rw [mergeRecord_mergeFree_iff]
    intro hinj
    have : (1 : Fin 3) = 2 := hinj (by simp [uniformHist, ProbDist.uniformOn])
      (by simp [uniformHist, ProbDist.uniformOn]) (by decide)
    exact absurd this (by decide)

end Saturation

end

end Unification.RegistrationCore
