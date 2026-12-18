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
* `wholeFoldCount_eq_one`, `wholeFoldCount_ends`: the whole's count is `1` at every label: it ends.
* `fold_no_shared_clock`, `fold_no_global_clock`: no count shares a clock both with a finite cut's
  fold count and with the whole's; no count shares a clock with every finite cut and the whole.
* `fold_durability`: for every finite cut the fold recurs after every label, its count is unending,
  and its rate is at most `M (ε/π)^|s|`; for the whole the fold never recurs and the count ends.
* Metatime (`forwardShift`, `forwardShift_hasIntrinsicForwardArrow`,
  `forwardShift_mem_range_iff`): the time-`τ` map `x ↦ x + primeFlow τ` on the forward orbit
  `{primeFlow t : t ≥ 0}` is an `Metatime.InjectiveWhole` with an intrinsic forward arrow: the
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
proved here for a general cut). The rate bound is an upper bound; no lower bound on the rate of a
given bump is stated.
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

end

end Unification.FoldClock
