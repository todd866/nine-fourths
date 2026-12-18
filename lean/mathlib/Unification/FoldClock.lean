import Unification.Folds
import Unification.RegistrationCore
import Mathlib.Analysis.Fourier.AddCircle

/-!
# The fold clock: every finite cut counts its folds for ever; the whole folds once

`Unification.Folds` proves that the whole (all prime oscillators, `TimeInfiniteD.primeFlow`) is
folded, in total alignment, at exactly one label, and that every finite cut is folded again to
any tolerance after every label. This module puts those facts on the registration core
(`RegistrationCore.TickCount`). The real parameter `t ≥ 0` is a label along the history, not a
time; the counts below are the times.

**Definitions.**
* `Bump s`: a soft indicator of the fold of the cut `s`: a continuous `f ≥ 0` on the phases of the
  primes in `s` with `f 0 > 0`.
* `foldCount s b`: the cut's count of its folds, `t ↦ ∫₀ᵗ f (cutReading s σ) dσ`, as a
  `TickCount ℝ≥0`.
* `foldRate s b`: the Haar integral `∫ f (x|ₛ) d(primeHaar) x`.
* `wholeFoldCount`: the number of labels in `[0, t]` at which the whole is folded.

**THEOREMS.**
* `foldCount_rate`: the long-run tick rate of the cut, `count t / t`, tends to `foldRate s b`.
* `foldRate_pos`, `foldCount_unending`: the rate is positive, so the cut's count is unending.
* `foldRate_le`: if `f ≤ M` and `f` vanishes outside the set where every coordinate is within
  `ε` of alignment, the rate is at most `M (ε/π)^|s|`. The marginal of Haar measure on the cut is
  the product of the normalised circle measures (`map_proj_primeHaar`).
* `le_foldRate`: if `f ≥ m` wherever every coordinate is within `ε ≤ π` of alignment, the rate is
  at least `m (ε/π)^|s|`. Together: a fold of tolerance `ε < π` read by `|s|` primes ticks at a
  rate between two multiples of `(ε/π)^|s|`.
* `wholeFoldCount_eq_one`, `wholeFoldCount_ends`: the whole's count is `1` at every label: it ends.
* `fold_no_shared_clock`, `fold_no_global_clock`: no count shares a clock both with a finite cut's
  fold count and with the whole's; no count shares a clock with every finite cut and the whole.
* `fold_durability`: for every finite cut the fold recurs after every label, its count is unending,
  and its rate is at most `M (ε/π)^|s|`; for the whole the fold never recurs and the count ends.
* Metatime (`forwardShift`, `forwardShift_hasIntrinsicForwardArrow`,
  `forwardShift_mem_range_iff`): the time-`τ` map `x ↦ x + primeFlow τ` on the forward orbit
  `{primeFlow t : t ≥ 0}` is a `Metatime.InjectiveWhole` with an intrinsic forward arrow: the
  states with no predecessor are exactly those at labels in `[0, τ)`, the fold among them.
  `torusShift_not_hasIntrinsicForwardArrow`, `orbitShift_not_hasIntrinsicForwardArrow`: the same
  map on the whole torus (the closure of the forward orbit, `closure_forwardOrbit`) or on the
  two-sided orbit is a bijection and carries no arrow.
* `isBefore_antisymm`, `isBefore_trans`, `fold_isBefore`: the order of states along the history
  (an order without a count), with the fold first.

**READING** (not proved). Each recurrence of the fold in a cut is an event of that cut, and
`foldCount` is that cut's own count of them. The whole's single fold is the fold that the cut's
recurrences repeat; the cut cannot tell the two apart beyond its tolerance. A larger cut repeats
its fold exponentially more rarely; the limit of all primes repeats it never. The arrow comes
from the fold: the forward orbit starts at the fold, and the fold has no predecessor.

**RESTRICTION.** The cut's count is a soft count: it weighs closeness to alignment by `f`. The
exact alignment of two or more primes of a cut is itself a single event (the argument of
`Folds.primeFlow_eq_zero_iff` applies to any two primes with irrational log-ratio; it is not
proved here for a general cut). The two rate bounds hold for bumps adapted to a box of
tolerance `ε`; the exact rate of a given bump is its Haar integral.
-/

namespace Unification.FoldClock

open TimeInfiniteD TimeLineHull Folds RegistrationCore RegistrationCore.TickCount MeasureTheory Filter Set
open scoped Topology NNReal ENNReal

noncomputable section

local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### The cut's fold count -/

/-- A soft indicator of the fold of the cut `s`: continuous, nonnegative, positive at total
alignment. -/
structure Bump (s : Finset Nat.Primes) where
  /-- Weight given to a joint phase of the primes in `s`. -/
  f : C(s → Phase, ℝ)
  nonneg : ∀ y, 0 ≤ f y
  pos : 0 < f 0

/-- What the cut `s` reads of a state of the whole. -/
def proj (s : Finset Nat.Primes) (x : PrimeTorus) : s → Phase := fun p => x p

theorem continuous_proj (s : Finset Nat.Primes) : Continuous (proj s) :=
  continuous_pi fun p => continuous_apply p.val

theorem measurable_proj (s : Finset Nat.Primes) : Measurable (proj s) :=
  measurable_pi_iff.mpr fun p => measurable_pi_apply p.val

theorem cutReading_eq (s : Finset Nat.Primes) (t : ℝ) : cutReading s t = proj s (primeFlow t) :=
  rfl

theorem continuous_primeFlow : Continuous primeFlow :=
  continuous_pi fun _ => (AddCircle.continuous_mk' _).comp (continuous_id.mul continuous_const)

theorem continuous_cutReading (s : Finset Nat.Primes) : Continuous (cutReading s) :=
  (continuous_proj s).comp continuous_primeFlow

/-- The weight of the cut's reading at label `σ`. -/
def weight (s : Finset Nat.Primes) (b : Bump s) (σ : ℝ) : ℝ := b.f (cutReading s σ)

theorem continuous_weight (s : Finset Nat.Primes) (b : Bump s) : Continuous (weight s b) :=
  b.f.continuous.comp (continuous_cutReading s)

/-- The cut's fold count up to label `t`. -/
def foldIntegral (s : Finset Nat.Primes) (b : Bump s) (t : ℝ) : ℝ :=
  ∫ σ in (0 : ℝ)..t, weight s b σ

/-- **DEFINITION**. The cut's own count of its folds, along labels `t ≥ 0`. -/
def foldCount (s : Finset Nat.Primes) (b : Bump s) : TickCount ℝ≥0 where
  count t := foldIntegral s b t
  mono := by
    intro a c hac
    have hac' : (a : ℝ) ≤ c := hac
    have hi : ∀ u v : ℝ, IntervalIntegrable (weight s b) volume u v := fun u v =>
      (continuous_weight s b).intervalIntegrable u v
    simp only [foldIntegral]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 a) (hi a c)]
    have : 0 ≤ ∫ σ in (a : ℝ)..c, weight s b σ :=
      intervalIntegral.integral_nonneg hac' fun σ _ => b.nonneg _
    linarith

/-- **DEFINITION**. The cut's fold rate: the Haar integral of the bump read through the cut. -/
def foldRate (s : Finset Nat.Primes) (b : Bump s) : ℝ := ∫ x, b.f (proj s x) ∂primeHaar

/-- **THEOREM** (the rate). The cut's ticks per unit label tend to `foldRate s b`. -/
theorem foldIntegral_rate (s : Finset Nat.Primes) (b : Bump s) :
    Tendsto (fun T : ℝ => T⁻¹ * foldIntegral s b T) atTop (𝓝 (foldRate s b)) := by
  let g : C(PrimeTorus, ℂ) :=
    ⟨fun x => (b.f (proj s x) : ℂ),
      Complex.continuous_ofReal.comp (b.f.continuous.comp (continuous_proj s))⟩
  have h := (primeFlow_uniform_haar g).tendsto_at 0
  have hlhs : ∀ T : ℝ, timeAvg (fun t => g (0 + primeFlow t)) T =
      ((T⁻¹ * foldIntegral s b T : ℝ) : ℂ) := by
    intro T
    simp only [timeAvg, zero_add, g, ContinuousMap.coe_mk, foldIntegral, weight,
      cutReading_eq]
    rw [intervalIntegral.integral_ofReal, Complex.real_smul]
    push_cast
    ring
  have hrhs : (∫ y, g y ∂primeHaar) = ((foldRate s b : ℝ) : ℂ) := by
    change (∫ y, ((b.f (proj s y) : ℝ) : ℂ) ∂primeHaar) = _
    rw [integral_complex_ofReal]
    rfl
  simp_rw [hlhs, hrhs] at h
  have := (Complex.continuous_re.tendsto _).comp h
  simpa [Function.comp_def] using this

/-- **THEOREM** (the rate, along the labels of the count). -/
theorem foldCount_rate (s : Finset Nat.Primes) (b : Bump s) :
    Tendsto (fun T : ℝ≥0 => (foldCount s b).count T / T) atTop (𝓝 (foldRate s b)) := by
  have hc : Tendsto (fun T : ℝ≥0 => (T : ℝ)) atTop atTop :=
    tendsto_atTop_atTop.2 fun r => ⟨r.toNNReal, fun a ha => by
      have := (Real.toNNReal_le_iff_le_coe).1 ha; exact this⟩
  have := (foldIntegral_rate s b).comp hc
  refine this.congr fun T => ?_
  simp [foldCount, div_eq_inv_mul]

/-- **THEOREM**. The fold rate of every finite cut is positive. -/
theorem foldRate_pos (s : Finset Nat.Primes) (b : Bump s) : 0 < foldRate s b := by
  have hc : Continuous fun x => b.f (proj s x) := b.f.continuous.comp (continuous_proj s)
  refine integral_pos_of_integrable_nonneg_ne_zero (x := 0) hc
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun x => b.nonneg _) ?_
  exact (show b.f (proj s 0) = b.f 0 from rfl) ▸ b.pos.ne'

/-- **THEOREM** (the cut's clock never stops). For every finite cut and every bump, the fold
count is unending. -/
theorem foldIntegral_unending (s : Finset Nat.Primes) (b : Bump s) (K : ℝ) :
    ∃ T : ℝ, 0 ≤ T ∧ K < foldIntegral s b T := by
  have hr := foldRate_pos s b
  have hev := ((foldIntegral_rate s b).eventually (lt_mem_nhds (half_lt_self hr))).and
    (eventually_ge_atTop (2 * |K| / foldRate s b + 1))
  obtain ⟨T, h1, h2⟩ := hev.exists
  have hpos : 0 < T := lt_of_lt_of_le (by positivity) h2
  refine ⟨T, hpos.le, ?_⟩
  rw [← div_eq_inv_mul, lt_div_iff₀ hpos] at h1
  have h3 : 2 * |K| / foldRate s b < T := by linarith
  rw [div_lt_iff₀ hr] at h3
  nlinarith [le_abs_self K, abs_nonneg K]

theorem foldCount_unending (s : Finset Nat.Primes) (b : Bump s) : (foldCount s b).Unending := by
  intro K
  obtain ⟨T, hT, h⟩ := foldIntegral_unending s b K
  exact ⟨⟨T, hT⟩, h⟩

/-! ### The rate of a narrow bump -/

/-- Normalised Haar measure on the phases of the cut: the product of the circle measures. -/
def cutHaar (s : Finset Nat.Primes) : Measure (s → Phase) :=
  Measure.pi fun _ => AddCircle.haarAddCircle

instance (s : Finset Nat.Primes) : IsProbabilityMeasure (cutHaar s) := by
  unfold cutHaar; infer_instance

instance (s : Finset Nat.Primes) : Measure.IsAddHaarMeasure (cutHaar s) := by
  unfold cutHaar; infer_instance

instance (s : Finset Nat.Primes) : ((primeHaar).map (proj s)).IsAddLeftInvariant := by
  constructor
  intro g
  classical
  let g' : PrimeTorus := fun p => if h : p ∈ s then g ⟨p, h⟩ else 0
  have hcomm : (fun y => g + y) ∘ proj s = proj s ∘ fun x => g' + x := by
    funext x
    funext p
    simp [proj, g', p.2]
  rw [Measure.map_map (measurable_const_add g) (measurable_proj s), hcomm,
    ← Measure.map_map (measurable_proj s) (measurable_const_add g'),
    Measure.IsAddLeftInvariant.map_add_left_eq_self]

/-- **THEOREM**. What a finite cut reads of Haar measure on the whole is the product of the
normalised circle measures. -/
theorem map_proj_primeHaar (s : Finset Nat.Primes) : (primeHaar).map (proj s) = cutHaar s := by
  have h := Measure.isAddInvariant_eq_smul_of_compactSpace ((primeHaar).map (proj s)) (cutHaar s)
  have h1 := congrArg (fun μ : Measure (s → Phase) => μ univ) h
  simp only [measure_univ, smul_apply, ENNReal.smul_def, smul_eq_mul, mul_one] at h1
  have hc : Measure.addHaarScalarFactor ((primeHaar).map (proj s)) (cutHaar s) = 1 := by
    exact_mod_cast h1.symm
  rw [h, hc, one_smul]

theorem integral_proj (s : Finset Nat.Primes) (b : Bump s) :
    foldRate s b = ∫ y, b.f y ∂cutHaar s := by
  rw [foldRate, ← map_proj_primeHaar,
    integral_map (measurable_proj s).aemeasurable b.f.continuous.aestronglyMeasurable]

/-- The normalised measure of an arc of radius `ε ≥ 0` is at most `ε / π`. -/
theorem haarAddCircle_closedBall_le {ε : ℝ} (hε : 0 ≤ ε) :
    (AddCircle.haarAddCircle : Measure Phase).real (Metric.closedBall 0 ε) ≤ ε / Real.pi := by
  have hv := AddCircle.volume_closedBall (T := 2 * Real.pi) (x := 0) ε
  rw [AddCircle.volume_eq_smul_haarAddCircle, smul_apply, smul_eq_mul] at hv
  have hr := congrArg ENNReal.toReal hv
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal Real.two_pi_pos.le,
    ENNReal.toReal_ofReal (le_min Real.two_pi_pos.le (by linarith))] at hr
  have hpi := Real.pi_pos
  rw [measureReal_def, le_div_iff₀ hpi]
  have : min (2 * Real.pi) (2 * ε) ≤ 2 * ε := min_le_right _ _
  nlinarith

/-- **THEOREM** (a narrow fold ticks exponentially slowly). Let the bump be at most `M` and vanish
except where every coordinate of the cut is within `ε ≥ 0` of alignment. Then the cut's fold rate
is at most `M (ε / π)^|s|`. -/
theorem foldRate_le (s : Finset Nat.Primes) (b : Bump s) {ε M : ℝ} (hε : 0 ≤ ε)
    (hM : ∀ y, b.f y ≤ M) (hsupp : ∀ y, b.f y ≠ 0 → ∀ p, dist (y p) 0 ≤ ε) :
    foldRate s b ≤ M * (ε / Real.pi) ^ s.card := by
  set B : Set (s → Phase) := Set.pi univ fun _ => Metric.closedBall 0 ε
  have hB : MeasurableSet B := MeasurableSet.univ_pi fun _ => Metric.isClosed_closedBall.measurableSet
  have hM0 : 0 ≤ M := (b.nonneg 0).trans (hM 0)
  have hle : ∀ y, b.f y ≤ B.indicator (fun _ => M) y := by
    intro y
    by_cases hy : y ∈ B
    · rw [indicator_of_mem hy]; exact hM y
    · rw [indicator_of_notMem hy]
      by_contra hne
      exact hy fun p _ => Metric.mem_closedBall.2 (hsupp y (by intro h; rw [h] at hne; exact hne (le_refl _)) p)
  have hint : ∫ y, b.f y ∂cutHaar s ≤ ∫ y, B.indicator (fun _ => M) y ∂cutHaar s :=
    integral_mono (b.f.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) ((integrable_const M).indicator hB) hle
  rw [integral_indicator_const _ hB, smul_eq_mul] at hint
  have hmeas : (cutHaar s).real B ≤ (ε / Real.pi) ^ s.card := by
    rw [measureReal_def, cutHaar, Measure.pi_pi, ENNReal.toReal_prod]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg (haarAddCircle_closedBall_le hε) _
  rw [integral_proj]
  calc _ ≤ (cutHaar s).real B * M := hint
    _ ≤ (ε / Real.pi) ^ s.card * M := mul_le_mul_of_nonneg_right hmeas hM0
    _ = _ := mul_comm _ _

/-- The normalised measure of an arc of radius `0 ≤ ε ≤ π` is exactly `ε / π`. -/
theorem haarAddCircle_closedBall_eq {ε : ℝ} (hε : 0 ≤ ε) (hπ : ε ≤ Real.pi) :
    (AddCircle.haarAddCircle : Measure Phase).real (Metric.closedBall 0 ε) = ε / Real.pi := by
  have hv := AddCircle.volume_closedBall (T := 2 * Real.pi) (x := 0) ε
  rw [AddCircle.volume_eq_smul_haarAddCircle, smul_apply, smul_eq_mul] at hv
  have hr := congrArg ENNReal.toReal hv
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal Real.two_pi_pos.le,
    ENNReal.toReal_ofReal (le_min Real.two_pi_pos.le (by linarith)),
    min_eq_right (by linarith)] at hr
  have hpi := Real.pi_pos
  rw [measureReal_def, eq_div_iff hpi.ne']
  linarith

/-- **THEOREM** (the matching lower bound). If the bump is at least `m` wherever every coordinate
of the cut is within `ε` of alignment, `0 ≤ ε ≤ π`, the cut's fold rate is at least
`m (ε / π)^|s|`. With `foldRate_le`, a fold of tolerance `ε < π` read by `|s|` primes ticks at a
rate between two multiples of `(ε / π)^|s|`. -/
theorem le_foldRate (s : Finset Nat.Primes) (b : Bump s) {ε m : ℝ} (hε : 0 ≤ ε)
    (hπ : ε ≤ Real.pi) (hm : ∀ y : s → Phase, (∀ p, dist (y p) 0 ≤ ε) → m ≤ b.f y) :
    m * (ε / Real.pi) ^ s.card ≤ foldRate s b := by
  set B : Set (s → Phase) := Set.pi univ fun _ => Metric.closedBall 0 ε
  have hB : MeasurableSet B := MeasurableSet.univ_pi fun _ => Metric.isClosed_closedBall.measurableSet
  have hmeas : (cutHaar s).real B = (ε / Real.pi) ^ s.card := by
    rw [measureReal_def, cutHaar, Measure.pi_pi, ENNReal.toReal_prod]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    rw [← measureReal_def, haarAddCircle_closedBall_eq hε hπ]
  rcases le_or_gt m 0 with hm' | hm'
  · exact (mul_nonpos_of_nonpos_of_nonneg hm' (by positivity)).trans (foldRate_pos s b).le
  have hle' : ∀ y, B.indicator (fun _ => m) y ≤ b.f y := by
    intro y
    by_cases hy : y ∈ B
    · rw [indicator_of_mem hy]
      exact hm y fun p => Metric.mem_closedBall.1 (hy p (mem_univ _))
    · rw [indicator_of_notMem hy]; exact b.nonneg y
  have hint : ∫ y, B.indicator (fun _ => m) y ∂cutHaar s ≤ ∫ y, b.f y ∂cutHaar s :=
    integral_mono ((integrable_const m).indicator hB) (b.f.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) hle'
  rw [integral_indicator_const _ hB, smul_eq_mul, hmeas] at hint
  rw [integral_proj]
  linarith

/-! ### The whole folds once -/

/-- The labels in `[0, t]` at which the whole is folded. -/
def wholeFoldLabels (t : ℝ) : Set ℝ := {σ | 0 ≤ σ ∧ σ ≤ t ∧ primeFlow σ = 0}

theorem wholeFoldLabels_eq {t : ℝ} (ht : 0 ≤ t) : wholeFoldLabels t = {0} := by
  ext σ
  simp only [wholeFoldLabels, mem_ofPred_eq, mem_singleton_iff, primeFlow_eq_zero_iff]
  constructor
  · exact fun h => h.2.2
  · rintro rfl; exact ⟨le_rfl, ht, rfl⟩

/-- **DEFINITION**. The whole's exact count of its folds: the number of labels in `[0, t]` at
which every prime oscillator is in phase. -/
def wholeFoldCount : TickCount ℝ≥0 where
  count t := ((wholeFoldLabels t).ncard : ℝ)
  mono := by
    intro a c _
    show ((wholeFoldLabels a).ncard : ℝ) ≤ ((wholeFoldLabels c).ncard : ℝ)
    rw [wholeFoldLabels_eq a.coe_nonneg, wholeFoldLabels_eq c.coe_nonneg]

/-- **THEOREM**. The whole's fold count is `1` at every label `t ≥ 0`. -/
theorem wholeFoldCount_eq_one (t : ℝ≥0) : wholeFoldCount.count t = 1 := by
  show ((wholeFoldLabels t).ncard : ℝ) = 1
  rw [wholeFoldLabels_eq t.coe_nonneg, ncard_singleton, Nat.cast_one]

/-- **THEOREM** (the whole's count ends). -/
theorem wholeFoldCount_ends : wholeFoldCount.Ends :=
  ⟨1, by rintro _ ⟨t, rfl⟩; exact (wholeFoldCount_eq_one t).le⟩

/-- **THEOREM** (a cut and the whole keep different times). No count shares a clock both with a
finite cut's fold count and with the whole's. -/
theorem fold_no_shared_clock (s : Finset Nat.Primes) (b : Bump s) :
    ¬ ∃ G : TickCount ℝ≥0, G.SharedClock (foldCount s b) ∧ G.SharedClock wholeFoldCount := by
  rintro ⟨G, h1, h2⟩
  exact no_shared_clock (foldCount_unending s b) wholeFoldCount_ends (h1.symm.trans h2)

/-- The constant bump on the empty cut. -/
def emptyBump : Bump ∅ := ⟨ContinuousMap.const _ 1, fun _ => zero_le_one, one_pos⟩

/-- **THEOREM** (no global clock for the folds). No count shares a clock with the fold count of
every finite cut, for every bump, and with the whole's fold count. -/
theorem fold_no_global_clock :
    ¬ ∃ G : TickCount ℝ≥0,
      (∀ (s : Finset Nat.Primes) (b : Bump s), G.SharedClock (foldCount s b)) ∧
        G.SharedClock wholeFoldCount := by
  rintro ⟨G, h1, h2⟩
  exact fold_no_shared_clock ∅ emptyBump ⟨G, h1 ∅ emptyBump, h2⟩

/-! ### Durability -/

/-- **THEOREM** (the fold is durable only for the whole).
For every finite cut `s` and bump `b`:
1. to every tolerance, the cut is folded again after every label;
2. its fold count is unending, with long-run rate `foldRate s b > 0`;
3. if `b ≤ M` and `b` vanishes away from the closed `ε`-neighbourhood of alignment in each
   coordinate, the rate is at most `M (ε/π)^|s|`;
4. if `s` has at least `8q` primes (`q > 0`), some signed unit combination of at least `q` of them,
   started at the fold, takes label length at least `π 2^q / logWidth s` to reach the opposite
   phase (`TimeInfiniteD.exists_exponential_firstOpposite` with `δ = 0`).
For the whole: it is folded exactly at label `0`, never after any positive label, and its fold
count ends. -/
theorem fold_durability :
    (∀ (s : Finset Nat.Primes) (b : Bump s),
      (∀ U ∈ 𝓝 (0 : s → Phase), ∀ a : ℝ, ∃ t, a ≤ t ∧ cutReading s t ∈ U) ∧
      (foldCount s b).Unending ∧ 0 < foldRate s b ∧
      Tendsto (fun T : ℝ≥0 => (foldCount s b).count T / T) atTop (𝓝 (foldRate s b)) ∧
      (∀ ε M : ℝ, 0 ≤ ε → (∀ y, b.f y ≤ M) → (∀ y, b.f y ≠ 0 → ∀ p, dist (y p) 0 ≤ ε) →
        foldRate s b ≤ M * (ε / Real.pi) ^ s.card) ∧
      (∀ q : ℕ, 0 < q → 8 * q ≤ s.card →
        ∃ k : Nat.Primes →₀ ℤ, k.support ⊆ s ∧ q ≤ k.support.card ∧ (∀ p, (k p).natAbs ≤ 1) ∧
          Real.pi * (2 : ℝ) ^ q / logWidth s ≤ sInf (oppositeVisits (frequency k) 0))) ∧
    (∀ t, primeFlow t = 0 ↔ t = 0) ∧ (∀ a : ℝ, 0 < a → ∀ t, a ≤ t → primeFlow t ≠ 0) ∧
      wholeFoldCount.Ends := by
  refine ⟨fun s b => ⟨fun U hU a => finite_fold_recurs s hU a, foldCount_unending s b,
    foldRate_pos s b, foldCount_rate s b, fun ε M hε hM hs => foldRate_le s b hε hM hs,
    fun q hq hn => ?_⟩, primeFlow_eq_zero_iff, fun a ha t hat h => ?_, wholeFoldCount_ends⟩
  · simpa using exists_exponential_firstOpposite s hq hn le_rfl Real.pi_pos
  · linarith [(primeFlow_eq_zero_iff t).1 h]

/-! ### Metatime: an order without a count -/

/-- The forward orbit: the states of the whole at labels `t ≥ 0`. -/
def forwardOrbit : Set PrimeTorus := primeFlow '' Ici 0

/-- The fold, as a state of the forward orbit. -/
def foldState : forwardOrbit := ⟨0, 0, (mem_Ici.2 le_rfl), primeFlow_zero⟩

theorem primeFlow_add (a b : ℝ) : primeFlow (a + b) = primeFlow a + primeFlow b := by
  ext p
  simp [primeFlow, add_mul]

/-- **DEFINITION**. The label-`τ` shift `x ↦ x + primeFlow τ` on the forward orbit, `τ ≥ 0`. It is
injective, so it is a `Metatime.InjectiveWhole`. -/
def forwardShift (τ : ℝ) (hτ : 0 ≤ τ) : Metatime.InjectiveWhole forwardOrbit where
  T x := ⟨x.1 + primeFlow τ, by
    obtain ⟨t, ht, hx⟩ := x.2
    exact ⟨t + τ, add_nonneg ht hτ, by rw [primeFlow_add, hx]⟩⟩
  injective := by
    intro x y h
    exact Subtype.ext (add_right_cancel (congrArg Subtype.val h))

/-- **THEOREM**. A state of the forward orbit at label `t` has a predecessor under the label-`τ`
shift exactly when `τ ≤ t`. -/
theorem forwardShift_mem_range_iff {τ : ℝ} (hτ : 0 ≤ τ) {t : ℝ} (ht : 0 ≤ t) :
    (∃ y, (forwardShift τ hτ).T y = ⟨primeFlow t, t, ht, rfl⟩) ↔ τ ≤ t := by
  constructor
  · rintro ⟨⟨_, u, hu, rfl⟩, h⟩
    have h' : primeFlow (u + τ) = primeFlow t := by
      rw [primeFlow_add]; exact congrArg Subtype.val h
    have := primeFlow_injective h'
    have hu' : (0 : ℝ) ≤ u := hu
    linarith
  · intro h
    refine ⟨⟨primeFlow (t - τ), t - τ, sub_nonneg.2 h, rfl⟩, Subtype.ext ?_⟩
    change primeFlow (t - τ) + primeFlow τ = primeFlow t
    rw [← primeFlow_add, sub_add_cancel]

/-- **THEOREM** (the fold creates an arrow). For `τ > 0` the label-`τ` shift on the forward orbit
has an intrinsic forward arrow: it is injective and not surjective. The fold has no predecessor. -/
theorem forwardShift_hasIntrinsicForwardArrow {τ : ℝ} (hτ : 0 < τ) :
    (forwardShift τ hτ.le).HasIntrinsicForwardArrow ∧
      ∀ y, (forwardShift τ hτ.le).T y ≠ foldState := by
  have hfold : ∀ y, (forwardShift τ hτ.le).T y ≠ foldState := by
    intro y hy
    have : foldState = ⟨primeFlow 0, 0, (mem_Ici.2 le_rfl), rfl⟩ :=
      Subtype.ext (show (0 : PrimeTorus) = primeFlow 0 from primeFlow_zero.symm)
    rw [this] at hy
    exact absurd ((forwardShift_mem_range_iff hτ.le le_rfl).1 ⟨y, hy⟩) (not_le.2 hτ)
  exact ⟨fun hs => by obtain ⟨y, hy⟩ := hs foldState; exact hfold y hy, hfold⟩

/-- **THEOREM**. The closure of the forward orbit is the whole torus. -/
theorem closure_forwardOrbit : closure forwardOrbit = univ :=
  (dense_primeFlow_tail 0).closure_eq

/-- The label-`τ` shift on the whole torus. -/
def torusShift (τ : ℝ) : Metatime.InjectiveWhole PrimeTorus where
  T x := x + primeFlow τ
  injective := fun _ _ h => add_right_cancel h

/-- **THEOREM** (no arrow on the orbit closure). On the whole torus, the closure of the forward
orbit, the shift is a bijection: it has no intrinsic forward arrow. -/
theorem torusShift_not_hasIntrinsicForwardArrow (τ : ℝ) :
    ¬ (torusShift τ).HasIntrinsicForwardArrow :=
  fun h => h fun x => ⟨x - primeFlow τ, sub_add_cancel x _⟩

/-- The label-`τ` shift on the two-sided orbit `{primeFlow t : t ∈ ℝ}`. -/
def orbitShift (τ : ℝ) : Metatime.InjectiveWhole (range primeFlow) where
  T x := ⟨x.1 + primeFlow τ, by
    obtain ⟨t, ht⟩ := x.2
    exact ⟨t + τ, by rw [primeFlow_add, ht]⟩⟩
  injective := fun x y h => Subtype.ext (add_right_cancel (congrArg Subtype.val h))

/-- **THEOREM** (no arrow on the two-sided orbit). Without a first state the shift is a
bijection. -/
theorem orbitShift_not_hasIntrinsicForwardArrow (τ : ℝ) :
    ¬ (orbitShift τ).HasIntrinsicForwardArrow := by
  intro h
  apply h
  rintro ⟨_, t, rfl⟩
  refine ⟨⟨primeFlow (t - τ), t - τ, rfl⟩, Subtype.ext ?_⟩
  change primeFlow (t - τ) + primeFlow τ = primeFlow t
  rw [← primeFlow_add, sub_add_cancel]

/-- State `x` comes no later than state `y` along the history. -/
def IsBefore (x y : PrimeTorus) : Prop := ∃ a b : ℝ, a ≤ b ∧ primeFlow a = x ∧ primeFlow b = y

/-- **THEOREM**. The order of states is antisymmetric: by `Folds.primeFlow_injective` each state
has one label. -/
theorem isBefore_antisymm {x y : PrimeTorus} (h1 : IsBefore x y) (h2 : IsBefore y x) : x = y := by
  obtain ⟨a, b, hab, rfl, rfl⟩ := h1
  obtain ⟨c, d, hcd, hc, hd⟩ := h2
  have := primeFlow_injective hc
  have := primeFlow_injective hd
  have : a = b := by linarith
  rw [this]

/-- **THEOREM**. The order of states is transitive. -/
theorem isBefore_trans {x y z : PrimeTorus} (h1 : IsBefore x y) (h2 : IsBefore y z) :
    IsBefore x z := by
  obtain ⟨a, b, hab, rfl, rfl⟩ := h1
  obtain ⟨c, d, hcd, hc, rfl⟩ := h2
  have := primeFlow_injective hc
  exact ⟨a, d, by linarith, rfl, rfl⟩

/-- **THEOREM**. The fold comes before every state of the forward orbit. -/
theorem fold_isBefore (x : forwardOrbit) : IsBefore 0 x := by
  obtain ⟨_, t, ht, rfl⟩ := x
  exact ⟨0, t, ht, primeFlow_zero, rfl⟩

end

#print axioms foldCount_rate
#print axioms foldCount_unending
#print axioms map_proj_primeHaar
#print axioms foldRate_le
#print axioms le_foldRate
#print axioms wholeFoldCount_ends
#print axioms fold_no_shared_clock
#print axioms fold_no_global_clock
#print axioms fold_durability
#print axioms forwardShift_hasIntrinsicForwardArrow
#print axioms torusShift_not_hasIntrinsicForwardArrow
#print axioms orbitShift_not_hasIntrinsicForwardArrow
#print axioms isBefore_antisymm

end Unification.FoldClock
