import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic
import Unification.Landauer

/-!
# Surprisal clock uniqueness and finite records vs dimension

## Part A: forced surprisal clock

Recording an outcome of probability `p ∈ (0, 1]` contributes a duration `f p`. If refinement is
additive on independent composition, `f (p * q) = f p + f q`, and `f` is continuous on `(0, 1]`
or monotone in the sense that rarer outcomes contribute no less (`p ≤ q` implies `f p ≥ f q`),
then the clock is uniquely `f p = -c · log p` with `c = f (1 / Real.exp 1)`; when
rarer-contributes-no-less holds, `c ≥ 0`.

**THESIS.** Measurement reduces dimension. A finite record lists only outcome frequencies on
finitely many tests. In Lean a `FiniteRecord` has finite outcome sets by definition, and its product
distribution on the finite product of outcome sets reproduces every recorded marginal. The reading,
not proved here, is that such a record cannot witness the dimension of a model carrier (equivalently,
it is matched by a diagonal density matrix of finite size); no infinite carrier and no density matrix
occurs in this module. The infinite-dimensional whole therefore does not
contradict finite-dimensional realizations on record data alone; it could only be exposed by
structure a finite model would not produce.

## Part B: finite records cannot witness dimension
-/

namespace Unification.SurprisalUniqueness

open Unification.Landauer
open scoped BigOperators Topology
open Filter

noncomputable section

namespace PartA

/-- Multiplicative refinement on `(0, 1]` adds durations. -/
def AdditiveUnderRefinement (f : ℝ → ℝ) : Prop :=
  ∀ ⦃p q⦄, p ∈ Set.Ioc (0 : ℝ) 1 → q ∈ Set.Ioc (0 : ℝ) 1 → f (p * q) = f p + f q

/-- Rarer outcomes contribute no less: `p ≤ q` implies `f p ≥ f q` on `(0, 1]`. -/
def RarerContributesNoLess (f : ℝ → ℝ) : Prop :=
  AntitoneOn f (Set.Ioc (0 : ℝ) 1)

private theorem certain_outcome_aux {f : ℝ → ℝ} (hf : AdditiveUnderRefinement f) : f 1 = 0 := by
  have h := hf (p := 1) (q := 1) (by simp) (by simp)
  simp at h
  linarith

/-- Recording a certain outcome costs no duration. -/
theorem certain_outcome_zero {f : ℝ → ℝ} (hf : AdditiveUnderRefinement f) : f 1 = 0 :=
  certain_outcome_aux hf

private lemma exp_neg_Ici (u : ℝ) (hu : 0 ≤ u) : Real.exp (-u) ∈ Set.Ioc (0 : ℝ) 1 := by
  constructor
  · exact Real.exp_pos _
  · calc
      Real.exp (-u) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by simpa using neg_nonpos.mpr hu)
      _ = 1 := Real.exp_zero

/-- Log-time coordinate `timeLog f u = f (exp (-u))`. -/
private def timeLog (f : ℝ → ℝ) (u : ℝ) : ℝ := f (Real.exp (-u))

private lemma timeLog_zero {f : ℝ → ℝ} (hf : AdditiveUnderRefinement f) : timeLog f 0 = 0 := by
  simp [timeLog, certain_outcome_aux hf]

private lemma timeLog_add {f : ℝ → ℝ} (hf : AdditiveUnderRefinement f) :
    ∀ ⦃u v⦄, 0 ≤ u → 0 ≤ v → timeLog f (u + v) = timeLog f u + timeLog f v := by
  intro u v hu hv
  simp only [timeLog, neg_add, Real.exp_add, hf (exp_neg_Ici u hu) (exp_neg_Ici v hv)]

private lemma timeLog_antitone_of_rarer {f : ℝ → ℝ} (hr : RarerContributesNoLess f) :
    MonotoneOn (timeLog f) (Set.Ici 0) := by
  intro x hx y hy hxy
  dsimp [timeLog]
  have hx' : Real.exp (-x) ∈ Set.Ioc (0 : ℝ) 1 := exp_neg_Ici x hx
  have hy' : Real.exp (-y) ∈ Set.Ioc (0 : ℝ) 1 := exp_neg_Ici y hy
  have hleq : Real.exp (-y) ≤ Real.exp (-x) :=
    Real.exp_le_exp.mpr (by simpa using hxy)
  exact hr hy' hx' hleq

private lemma nat_smul_timeLog {g : ℝ → ℝ}
    (hadd : ∀ ⦃u v⦄, 0 ≤ u → 0 ≤ v → g (u + v) = g u + g v) (h0 : g 0 = 0) :
    ∀ n : ℕ, g (n : ℝ) = g 1 * n := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
    have hstep : g ((n : ℝ) + 1) = g (n : ℝ) + g 1 := hadd hn (by norm_num)
    rw [Nat.cast_succ, hstep, ih]
    ring

private lemma rat_smul_timeLog {g : ℝ → ℝ}
    (hadd : ∀ ⦃u v⦄, 0 ≤ u → 0 ≤ v → g (u + v) = g u + g v) (h0 : g 0 = 0) :
    ∀ q : ℚ, 0 ≤ q → g (q : ℝ) = g 1 * q := by
  intro q hq
  rcases eq_or_ne q 0 with rfl | _
  · simp [h0]
  set d : ℕ := q.den
  have hd : 0 < d := q.den_pos
  have hdne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hcopy : ∀ k : ℕ, g ((k : ℝ) / d) = (k : ℝ) * g (1 / d) := by
    intro k
    induction k with
    | zero => simp [h0]
    | succ k ih =>
      have hk0 : 0 ≤ (k : ℝ) / d := by positivity
      have hk1 : 0 ≤ (1 : ℝ) / d := by positivity
      calc
        g (((k + 1 : ℕ) : ℝ) / d)
            = g ((k : ℝ) / d + (1 : ℝ) / d) := by rw [Nat.cast_succ]; field_simp [hdne]
        _ = g ((k : ℝ) / d) + g (1 / d) := hadd hk0 hk1
        _ = (k : ℝ) * g (1 / d) + g (1 / d) := by rw [ih]
        _ = ((k + 1 : ℕ) : ℝ) * g (1 / d) := by rw [Nat.cast_succ]; ring
  have hunit : g 1 = (d : ℝ) * g (1 / d) := by simpa [div_self hdne] using hcopy d
  set n : ℕ := q.num.toNat
  have hn0 : 0 ≤ q.num := Rat.num_nonneg.mpr hq
  have hnum : (q.num : ℝ) = (n : ℝ) := by norm_cast; simp [n, Int.toNat_of_nonneg hn0]
  have hqcast : (q : ℝ) = (n : ℝ) / (d : ℝ) := by
    rw [Rat.cast_def, hnum]
  rw [hqcast, hcopy n, hunit]
  calc
    (n : ℝ) * g (1 / (d : ℝ))
        = ((d : ℝ) * (n : ℝ) / (d : ℝ)) * g (1 / (d : ℝ)) := by rw [mul_div_cancel_left₀ _ hdne]
    _ = (d : ℝ) * g (1 / (d : ℝ)) * ((n : ℝ) / (d : ℝ)) := by ring

private theorem timeLog_eq_smul_Ici {g : ℝ → ℝ}
    (hadd : ∀ ⦃u v⦄, 0 ≤ u → 0 ≤ v → g (u + v) = g u + g v)
    (h0 : g 0 = 0) (hmono : MonotoneOn g (Set.Ici 0)) :
    ∀ ⦃u⦄, u ∈ Set.Ici 0 → g u = g 1 * u := by
  have hr := rat_smul_timeLog hadd h0
  intro u hu
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hu) with rfl | hu'
  · simp [h0]
  set c := g 1
  have hc_nonneg : 0 ≤ c := by
    simpa [c, h0] using
      hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 1)) (by norm_num)
  have hge : ∀ q : ℚ, 0 ≤ q → (q : ℝ) ≤ u → c * q ≤ g u := by
    intro q hq0 hqle
    rw [← hr q hq0]
    exact hmono (Set.mem_Ici.mpr (Rat.cast_nonneg.mpr hq0)) (Set.mem_Ici.mpr (le_of_lt hu')) hqle
  have hle : ∀ q : ℚ, u ≤ (q : ℝ) → g u ≤ c * q := by
    intro q hqle
    have hq0r : 0 ≤ (q : ℝ) := le_of_lt (hu'.trans_le hqle)
    have hq0 : 0 ≤ q := Rat.cast_nonneg.mp hq0r
    rw [← hr q hq0]
    exact hmono (Set.mem_Ici.mpr (le_of_lt hu')) (Set.mem_Ici.mpr hq0r) hqle
  rcases eq_or_lt_of_le hc_nonneg with hc0 | hcpos
  · refine le_antisymm ?_ ?_
    · rcases exists_rat_gt u with ⟨q, hqu⟩
      have h1 := hle q (le_of_lt hqu)
      simpa [← hc0] using h1
    · have h1 := hge 0 le_rfl (le_of_lt hu')
      simpa [← hc0] using h1
  · refine le_antisymm ?_ ?_
    · by_contra hlt
      push Not at hlt
      have hlt' : u < g u / c := (lt_div_iff₀ hcpos).mpr (by linarith [mul_comm c u])
      rcases exists_rat_btwn hlt' with ⟨q, hqu, hqg⟩
      have h1 : g u ≤ c * (q : ℝ) := hle q (le_of_lt hqu)
      have h2 : (q : ℝ) * c < g u := (lt_div_iff₀ hcpos).mp hqg
      linarith [mul_comm c (q : ℝ)]
    · by_contra hlt
      push Not at hlt
      have hgu0 : 0 ≤ g u := by
        have h1 := hge 0 le_rfl (le_of_lt hu')
        simpa using h1
      have hlt' : g u / c < u := (div_lt_iff₀ hcpos).mpr (by linarith [mul_comm c u])
      rcases exists_rat_btwn hlt' with ⟨q, hqg, hqu⟩
      have hq0r : (0 : ℝ) ≤ (q : ℝ) := le_trans (div_nonneg hgu0 hcpos.le) (le_of_lt hqg)
      have hq0 : (0 : ℚ) ≤ q := Rat.cast_nonneg.mp hq0r
      have h1 : c * (q : ℝ) ≤ g u := hge q hq0 (le_of_lt hqu)
      have h2 : g u < (q : ℝ) * c := (div_lt_iff₀ hcpos).mp hqg
      linarith [mul_comm c (q : ℝ)]

private lemma timeLog_continuousOn {f : ℝ → ℝ}
    (hc : ContinuousOn f (Set.Ioc (0 : ℝ) 1)) :
    ContinuousOn (timeLog f) (Set.Ici 0) := by
  have hfexp : ContinuousOn (fun u => Real.exp (-u)) (Set.Ici 0) :=
    (Real.continuous_exp.comp continuous_neg).continuousOn
  refine hc.comp hfexp ?_
  intro u hu
  simpa [timeLog] using exp_neg_Ici u hu

private theorem timeLog_eq_smul_continuous {f : ℝ → ℝ} (hf : AdditiveUnderRefinement f)
    (hc : ContinuousOn f (Set.Ioc (0 : ℝ) 1)) :
    ∀ ⦃u⦄, u ∈ Set.Ici 0 → timeLog f u = timeLog f 1 * u := by
  set g := timeLog f
  have hadd := timeLog_add hf
  have h0 := timeLog_zero hf
  have hg := timeLog_continuousOn hc
  intro u hu
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hu) with rfl | hu'
  · simp [g, h0]
  have hcont : ContinuousWithinAt g (Set.Ici 0) u :=
    hg.continuousWithinAt (Set.mem_Ici.mpr (le_of_lt hu'))
  obtain ⟨q, _hmono, _hlt, htend⟩ := Real.exists_seq_rat_strictMono_tendsto u
  have hev : ∀ᶠ n in atTop, (q n : ℝ) ∈ Set.Ici (0 : ℝ) :=
    (htend.eventually (lt_mem_nhds hu')).mono fun _ hn => le_of_lt hn
  have heq : ∀ᶠ n in atTop, g (q n) = g 1 * (q n : ℝ) := by
    filter_upwards [hev] with n hn
    have hq0 : 0 ≤ q n := Rat.cast_nonneg.mp (Set.mem_Ici.mp hn)
    simpa [g] using rat_smul_timeLog hadd h0 (q n) hq0
  have htendW : Tendsto (fun n => (q n : ℝ)) atTop (nhdsWithin u (Set.Ici 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend hev
  have h₁ : Tendsto (fun n => g (q n)) atTop (nhds (g u)) := hcont.tendsto.comp htendW
  have h₂ : Tendsto (fun n => g 1 * (q n : ℝ)) atTop (nhds (g 1 * u)) :=
    (tendsto_const_nhds (x := g 1)).mul htend
  have h₃ : Tendsto (fun n => g (q n)) atTop (nhds (g 1 * u)) :=
    h₂.congr' (heq.mono fun _ h => h.symm)
  exact tendsto_nhds_unique h₁ h₃

private lemma timeLog_eq_smul_of_rarer {f : ℝ → ℝ} (hf : AdditiveUnderRefinement f)
    (hr : RarerContributesNoLess f) :
    ∀ ⦃u⦄, u ∈ Set.Ici 0 → timeLog f u = timeLog f 1 * u :=
  timeLog_eq_smul_Ici (timeLog_add hf) (timeLog_zero hf) (timeLog_antitone_of_rarer hr)

private theorem surprisal_formula_core {f : ℝ → ℝ}
    (hsmul : ∀ ⦃u⦄, u ∈ Set.Ici 0 → timeLog f u = timeLog f 1 * u) :
    ∀ ⦃p⦄, p ∈ Set.Ioc (0 : ℝ) 1 → f p = timeLog f 1 * (-Real.log p) := by
  intro p hp
  have hp0 : 0 < p := hp.1
  set u := -Real.log p
  have hu : 0 ≤ u := neg_nonneg.mpr (Real.log_nonpos (le_of_lt hp.1) hp.2)
  have hlog : Real.exp (-u) = p := by simp [u, Real.exp_log hp0]
  calc
    f p = timeLog f u := by simp [timeLog, hlog]
    _ = timeLog f 1 * u := hsmul (Set.mem_Ici.mpr hu)
    _ = timeLog f 1 * (-Real.log p) := by simp [u]

/-- **Uniqueness.** With continuity or the rarer-contributes-no-less hypothesis,
`f p = -c log p` with `c = f (1 / Real.exp 1)`. Under rarer-contributes-no-less, `c ≥ 0`. -/
theorem surprisal_unique {f : ℝ → ℝ} (hf : AdditiveUnderRefinement f)
    (h : ContinuousOn f (Set.Ioc (0 : ℝ) 1) ∨ RarerContributesNoLess f)
    {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 1) :
    f p = timeLog f 1 * (-Real.log p) ∧
      timeLog f 1 = f (1 / Real.exp 1) ∧
        (RarerContributesNoLess f → 0 ≤ timeLog f 1) := by
  have hsmul :
      ∀ ⦃u⦄, u ∈ Set.Ici 0 → timeLog f u = timeLog f 1 * u := by
    intro u hu
    rcases h with hc | hr
    · exact timeLog_eq_smul_continuous hf hc hu
    · exact timeLog_eq_smul_of_rarer hf hr hu
  have hform := surprisal_formula_core hsmul hp
  have hcdef : timeLog f 1 = f (1 / Real.exp 1) := by
    simp only [timeLog, one_div, Real.exp_neg]
  refine ⟨hform, hcdef, ?_⟩
  intro hr
  have h0 := timeLog_zero hf
  simpa [h0] using
    (timeLog_antitone_of_rarer hr) (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 1))
      (by norm_num : (0 : ℝ) ≤ 1)

/-- Expected recording duration equals scaled Shannon entropy for `f p = -c log p`. -/
theorem expected_duration_eq_entropy {ι : Type*} [Fintype ι] (c : ℝ) (p : ProbDist ι) :
    ∑ i : ι, p.prob i * (c * (-Real.log (p.prob i))) = c * shannonEntropy p := by
  have hterm : ∀ i, p.prob i * (c * (-Real.log (p.prob i))) = c * Real.negMulLog (p.prob i) := by
    intro i
    simp [Real.negMulLog, mul_assoc, mul_comm c]
  simp only [shannonEntropy, hterm, Finset.mul_sum]

end PartA

namespace PartB

/-- A finite battery of `m` tests with outcome frequencies on each test. -/
structure FiniteRecord (m : ℕ) where
  Outcome : Fin m → Type*
  instFintype (i : Fin m) : Fintype (Outcome i)
  prob (i : Fin m) : ProbDist (Outcome i)

namespace FiniteRecord

variable {m : ℕ}

variable (R : FiniteRecord m)
variable [DecidableOut : ∀ i, DecidableEq (R.Outcome i)]

instance {i : Fin m} : Fintype (R.Outcome i) := R.instFintype i

abbrev State := ∀ i : Fin m, R.Outcome i

noncomputable def productDist : ProbDist R.State := ProbDist.pi R.prob

/-- Marginal outcome probability for test `i` under distribution `p`. -/
noncomputable def marginalProb (p : ProbDist R.State) (i : Fin m) (ω : R.Outcome i) : ℝ :=
  ∑ x : R.State, if x i = ω then p.prob x else 0

private def tailSucc (R : FiniteRecord (m + 1)) : FiniteRecord m :=
  { Outcome := fun j => R.Outcome j.succ
    instFintype := fun j => R.instFintype j.succ
    prob := fun j => R.prob j.succ }

instance tailSuccDecidableEq {m : ℕ} (R : FiniteRecord (m + 1))
    [instR : ∀ i, DecidableEq (R.Outcome i)] (j : Fin m) :
    DecidableEq (R.tailSucc.Outcome j) :=
  instR j.succ

private def consStateEquiv {m : ℕ} (R : FiniteRecord (m + 1)) :
    R.Outcome 0 × R.tailSucc.State ≃ R.State where
  toFun xy := Fin.cons (α := R.Outcome) xy.1 xy.2
  invFun x := (x 0, fun k => x k.succ)
  left_inv xy := by
    rcases xy with ⟨a, b⟩
    apply Prod.ext
    · rfl
    · funext k
      rfl
  right_inv x := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ k => rfl

private lemma productDist_consStateEquiv {m : ℕ} (R : FiniteRecord (m + 1))
    (a : R.Outcome 0) (b : R.tailSucc.State) :
    R.productDist.prob (R.consStateEquiv (a, b)) =
      (R.prob 0).prob a * R.tailSucc.productDist.prob b := by
  change (∏ i : Fin (m + 1), (R.prob i).prob (Fin.cons (α := R.Outcome) a b i)) =
    (R.prob 0).prob a * ∏ k : Fin m, (R.prob k.succ).prob (b k)
  rw [Fin.prod_univ_succ]
  rfl

private lemma consStateEquiv_zero {m : ℕ} (R : FiniteRecord (m + 1))
    (a : R.Outcome 0) (b : R.tailSucc.State) :
    R.consStateEquiv (a, b) 0 = a := rfl

private lemma marginal_cons_succ_eq {m : ℕ} (R : FiniteRecord (m + 1))
    [DecidableOut : ∀ i, DecidableEq (R.Outcome i)] (j : Fin m) (ω : R.Outcome j.succ) :
    FiniteRecord.marginalProb R (FiniteRecord.productDist R) j.succ ω =
      FiniteRecord.marginalProb R.tailSucc (FiniteRecord.productDist R.tailSucc) j ω := by
  unfold FiniteRecord.marginalProb
  rw [← Equiv.sum_comp R.consStateEquiv, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases h : b j = ω
  · have h' : ∀ a : R.Outcome 0, R.consStateEquiv (a, b) j.succ = ω := fun _ => h
    have hsum : (∑ a : R.Outcome 0,
        if R.consStateEquiv (a, b) j.succ = ω then R.productDist.prob (R.consStateEquiv (a, b)) else 0) =
        ∑ a : R.Outcome 0, (R.prob 0).prob a * R.tailSucc.productDist.prob b :=
      Finset.sum_congr rfl fun a _ => by simp [h' a, productDist_consStateEquiv]
    rw [hsum, ← Finset.sum_mul, (R.prob 0).sum_eq_one, one_mul]
    simp [h]
    exact fun hne => absurd rfl hne
  · have h' : ∀ a : R.Outcome 0, R.consStateEquiv (a, b) j.succ ≠ ω := fun _ => h
    have hsum : (∑ a : R.Outcome 0,
        if R.consStateEquiv (a, b) j.succ = ω then R.productDist.prob (R.consStateEquiv (a, b)) else 0) = 0 :=
      Finset.sum_eq_zero fun a _ => by simp [h' a]
    rw [hsum]
    simp [h]

private lemma marginal_succ_zero {m : ℕ} (R : FiniteRecord (m + 1))
    [DecidableOut : ∀ i, DecidableEq (R.Outcome i)] (ω : R.Outcome 0) :
    FiniteRecord.marginalProb R (FiniteRecord.productDist R) 0 ω = (R.prob 0).prob ω := by
  unfold FiniteRecord.marginalProb
  rw [← Equiv.sum_comp R.consStateEquiv, Fintype.sum_prod_type]
  have hsplit : ∀ a : R.Outcome 0,
      (∑ b : R.tailSucc.State,
        if R.consStateEquiv (a, b) 0 = ω then R.productDist.prob (R.consStateEquiv (a, b)) else 0) =
      if a = ω then (R.prob 0).prob a else 0 := by
    intro a
    simp_rw [consStateEquiv_zero, productDist_consStateEquiv]
    by_cases h : a = ω
    · simp [h]
      rw [← Finset.mul_sum, R.tailSucc.productDist.sum_eq_one, mul_one]
    · simp [h]
  simp_rw [hsplit]
  simp

theorem marginal_prob (i : Fin m) (ω : R.Outcome i) :
    R.marginalProb R.productDist i ω = (R.prob i).prob ω := by
  induction m with
  | zero =>
    exact Fin.elim0 i
  | succ m ih =>
    cases i using Fin.cases with
    | zero => exact marginal_succ_zero R ω
    | succ j =>
      exact (marginal_cons_succ_eq R j ω).trans (ih R.tailSucc j ω)

def stateCardinality : ℕ := Fintype.card R.State

/-- **Realisation.** The product distribution reproduces every recorded marginal. -/
theorem record_realised_finite_dim (i : Fin m) (ω : R.Outcome i) :
    R.marginalProb R.productDist i ω = (R.prob i).prob ω :=
  marginal_prob R i ω

/-- **Corollary.** A `FiniteRecord` (finite outcome sets by definition) is realised by its product
distribution: the recorded marginals are reproduced on a finite state space, of cardinality
`stateCardinality`. Reading it as "a finite record does not distinguish infinite from finite
carriers" is an interpretation; no infinite carrier occurs here. -/
theorem record_cannot_refute_finite_dim :
    (∀ i : Fin m, ∀ ω : R.Outcome i,
        R.marginalProb R.productDist i ω = (R.prob i).prob ω) ∧
      Finite R.State := by
  refine ⟨fun i ω => record_realised_finite_dim R i ω, ?_⟩
  exact Finite.of_fintype R.State

end FiniteRecord

end PartB

end

end Unification.SurprisalUniqueness