import Mathlib

/-!
# The Eckmann–Ruelle limit on a finite sample

Eckmann and Ruelle (1992) observed that a dimension estimated
from `N` points by a log-log slope cannot exceed about `2 log₁₀ N`. The reason is purely
counting: the Grassberger–Procaccia correlation sum `C(r)`, the fraction of ordered pairs of
distinct data points closer than `r`, is a multiple of `1/N²`, so as soon as it is nonzero it
is at least `2/N²` (one pair, both orderings), and it is at most `1`. Over a radius ratio `ρ`
a log-log slope can therefore climb at most `log (N²/2)`, against `log ρ` of radius: with
`ρ = 10` that is `2 log₁₀ N - log₁₀ 2`.

The interval has to span at least that ratio. Over a shorter interval the denominator shrinks
while the numerator does not, and the slope is unbounded by this counting argument
(`logLogSlope_le_of_radius_ratio` has the counterexample to the opposite reading).

This module states that limitation for a finite set of points in a metric space. It needs no
dynamics and no measure: the slope is a plain difference quotient of logarithms of `C`.
`Real.log` is `0` at `0`, so the slope is defined at every radius; the bounds below use
monotonicity of the logarithm only where the correlation sum is positive.

This complements `Unification.Collapse.concentration_kills_information` and the
core module `NoFaithfulGrain`. Here the ceiling follows from the number of pairs
in the sample, even if the estimator reads every pair.
-/

namespace Unification.DimensionEstimateLimit

open Classical

/-- The ordered pairs of distinct points of `s` within distance `r` of each other. -/
noncomputable def closePairs {X : Type*} [MetricSpace X] (s : Finset X) (r : ℝ) :
    Finset (X × X) :=
  (s ×ˢ s).filter (fun p : X × X => p.1 ≠ p.2 ∧ dist p.1 p.2 ≤ r)

/-- The Grassberger–Procaccia correlation sum of a finite sample `s` at radius `r`:
the fraction of all ordered pairs that are distinct and closer than `r`. -/
noncomputable def correlationSum {X : Type*} [MetricSpace X] (s : Finset X) (r : ℝ) : ℝ :=
  (closePairs s r).card / (s.card : ℝ) ^ 2

/-- The log-log slope of a nonnegative function between two radii: the difference quotient
of the logarithms. -/
noncomputable def logLogSlope (f : ℝ → ℝ) (r₁ r₂ : ℝ) : ℝ :=
  (Real.log (f r₂) - Real.log (f r₁)) / (Real.log r₂ - Real.log r₁)

/-- Monotonicity of the logarithm on the positive reals. -/
lemma log_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : Real.log a ≤ Real.log b :=
  Real.strictMonoOn_log.monotoneOn (Set.mem_Ioi.mpr ha) (Set.mem_Ioi.mpr (ha.trans_le hab)) hab

/-- The real size of a nonempty finite set is positive. -/
lemma cast_card_pos {X : Type*} (s : Finset X) (hs : 1 ≤ s.card) : 0 < (s.card : ℝ) := by
  have h : 0 < s.card := lt_of_lt_of_le (by norm_num) hs
  exact_mod_cast h

/-- No more than all the ordered pairs: `C(r) ≤ 1`. -/
theorem correlationSum_le_one {X : Type*} [MetricSpace X] (s : Finset X) (r : ℝ)
    (hs : 1 ≤ s.card) : correlationSum s r ≤ 1 := by
  have hN0 : (0 : ℝ) < (s.card : ℝ) := cast_card_pos s hs
  rw [correlationSum, div_le_one₀ (sq_pos_of_pos hN0)]
  have hsub : closePairs s r ⊆ s ×ˢ s :=
    Finset.filter_subset (fun p : X × X => p.1 ≠ p.2 ∧ dist p.1 p.2 ≤ r) (s ×ˢ s)
  calc
    ((closePairs s r).card : ℝ) ≤ ((s ×ˢ s).card : ℝ) :=
      by exact_mod_cast Finset.card_le_card hsub
    _ = (s.card : ℝ) ^ 2 := by simp [Finset.card_product, sq, Nat.cast_mul]

/-- One pair is two ordered pairs, so a nonzero correlation sum is at least `2/N²`. -/
theorem correlationSum_lower {X : Type*} [MetricSpace X] (s : Finset X) (r : ℝ)
    (hpos : 0 < correlationSum s r) : 2 / (s.card : ℝ) ^ 2 ≤ correlationSum s r := by
  have hN0 : (0 : ℝ) < (s.card : ℝ) := by
    by_contra h
    have h0 : (s.card : ℝ) = 0 := le_antisymm (by linarith) (Nat.cast_nonneg _)
    rw [correlationSum, h0] at hpos
    simp at hpos
  rcases Nat.eq_zero_or_pos (closePairs s r).card with h0 | hne
  · rw [correlationSum, h0] at hpos
    simp at hpos
  · -- One unordered pair gives two ordered pairs: `(x, y)` and `(y, x)`.
    have htwo : 2 ≤ (closePairs s r).card := by
      rcases Finset.card_pos.1 hne with ⟨⟨x, y⟩, hp⟩
      simp only [closePairs, Finset.mem_filter, Finset.mem_product] at hp
      have hswap : (y, x) ∈ closePairs s r := by
        rw [closePairs, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.1.symm, by rw [dist_comm]; exact hp.2.2⟩
      have hne' : (y, x) ≠ (x, y) := fun h => hp.2.1 (congrArg Prod.fst h).symm
      calc
        2 = ({(x, y), (y, x)} : Finset (X × X)).card :=
          Finset.card_eq_two.mpr ⟨(x, y), (y, x), hne'.symm, rfl⟩ |>.symm
        _ ≤ (closePairs s r).card := Finset.card_le_card (by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · simpa only [closePairs, Finset.mem_filter, Finset.mem_product] using ⟨hp.1, hp.2⟩
            · exact hswap)
    calc
      2 / (s.card : ℝ) ^ 2 = ((2 : ℕ) : ℝ) / (s.card : ℝ) ^ 2 := by norm_num
      _ ≤ (closePairs s r).card / (s.card : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right (by exact_mod_cast htwo) (sq_pos_of_pos hN0).le
      _ = correlationSum s r := rfl

/-- **Eckmann–Ruelle limit, finite form.** Across at least a radius ratio `ρ > 1` (from `r₁`
out to any `r₂ ≥ ρ * r₁`), the log-log slope of the correlation sum of any finite sample of
`N ≥ 2` points in a metric space is at most `log (N²/2) / log ρ`.

The bound holds whether the correlation sum rises or falls between the two radii: it can never
exceed `1`, and where it is nonzero it is at least `2/N²`, so the numerator of the slope is at
most `log (N²/2)`, while its denominator is at least `log ρ`.

For example, take four points with `d a b = r₁` and every other distance `2 * r₁` (an ultrametric).
At `r₂ = 2 * r₁`, the counts give `C(r₁) = 2/16` and `C(r₂) = 12/16`, so the slope is
`log 6 / log 2 ≈ 2.585`. Using `ρ = 10` would give `log 8 / log 10 ≈ 0.903`, below that slope.
The theorem requires the radius ratio to be at least `ρ`. -/
theorem logLogSlope_le_of_radius_ratio {X : Type*} [MetricSpace X] (s : Finset X)
    {r₁ r₂ ρ : ℝ} (hN : 2 ≤ s.card) (hr₁ : 0 < r₁) (hr₂ : r₁ ≤ r₂)
    (hρ : 1 < ρ) (hratio : ρ * r₁ ≤ r₂)
    (hpos : 0 < correlationSum s r₁) :
    logLogSlope (correlationSum s) r₁ r₂ ≤ Real.log ((s.card : ℝ) ^ 2 / 2) / Real.log ρ := by
  have hs1 : 1 ≤ s.card := lt_of_lt_of_le (by norm_num) hN
  have hN0 : (0 : ℝ) < (s.card : ℝ) := cast_card_pos s hs1
  have hN2 : (2 : ℝ) ≤ (s.card : ℝ) := by exact_mod_cast hN
  have hr₂pos : 0 < r₂ := hr₁.trans_le hr₂
  have hlow : 2 / (s.card : ℝ) ^ 2 ≤ correlationSum s r₁ := correlationSum_lower s r₁ hpos
  have hup : correlationSum s r₂ ≤ 1 := correlationSum_le_one s r₂ hs1
  have hq : (0 : ℝ) < 2 / (s.card : ℝ) ^ 2 :=
    div_pos (by norm_num) (sq_pos_of_pos hN0)
  have hq1 : 2 / (s.card : ℝ) ^ 2 ≤ 1 := by
    rw [div_le_one₀ (sq_pos_of_pos hN0)]
    nlinarith [sq_nonneg ((s.card : ℝ) - 2)]
  have hlog1 : Real.log (2 / (s.card : ℝ) ^ 2) ≤ Real.log (correlationSum s r₁) :=
    log_mono hq hlow
  have hlog2 : Real.log (correlationSum s r₂) ≤ 0 := by
    have hnn : 0 ≤ correlationSum s r₂ := by
      unfold correlationSum
      positivity
    exact Real.log_nonpos hnn hup
  have hinv : Real.log ((s.card : ℝ) ^ 2 / 2) = -Real.log (2 / (s.card : ℝ) ^ 2) := by
    rw [Real.log_div (sq_pos_of_pos hN0).ne' two_ne_zero,
      Real.log_div two_ne_zero (sq_pos_of_pos hN0).ne']
    ring
  have hqlog : Real.log (2 / (s.card : ℝ) ^ 2) ≤ 0 := Real.log_nonpos hq.le hq1
  have hb : 0 ≤ Real.log ((s.card : ℝ) ^ 2 / 2) := by
    rw [hinv]
    linarith
  have hlogρ : 0 < Real.log ρ := Real.log_pos hρ
  have hden : Real.log ρ ≤ Real.log r₂ - Real.log r₁ := by
    rw [← Real.log_div hr₂pos.ne' hr₁.ne']
    exact log_mono (by linarith) ((le_div_iff₀ hr₁).2 hratio)
  have hd : 0 < Real.log r₂ - Real.log r₁ := lt_of_lt_of_le hlogρ hden
  -- The numerator: `log C(r₂) ≤ 0` and `log C(r₁) ≥ -log (N²/2)`.
  have hnum : Real.log (correlationSum s r₂) - Real.log (correlationSum s r₁) ≤
      Real.log ((s.card : ℝ) ^ 2 / 2) := by
    rw [hinv]
    linarith
  rw [logLogSlope, div_le_div_iff₀ hd hlogρ]
  calc
    (Real.log (correlationSum s r₂) - Real.log (correlationSum s r₁)) * Real.log ρ ≤
        Real.log ((s.card : ℝ) ^ 2 / 2) * Real.log ρ :=
      mul_le_mul_of_nonneg_right hnum hlogρ.le
    _ ≤ Real.log ((s.card : ℝ) ^ 2 / 2) * (Real.log r₂ - Real.log r₁) :=
      mul_le_mul_of_nonneg_left hden hb

/-- A full decade of radius buys at most `2 log₁₀ N` of fitted slope: the `~2 log₁₀ N`
ceiling of Eckmann and Ruelle, in a form free of `log₁₀ 2`. The slope is taken from `r₁` out
to any `r₂ ≥ 10 * r₁`. -/
theorem logLogSlope_le_decade {X : Type*} [MetricSpace X] (s : Finset X)
    {r₁ r₂ : ℝ} (hN : 2 ≤ s.card) (hr₁ : 0 < r₁) (hr₂ : r₁ ≤ r₂)
    (hratio : 10 * r₁ ≤ r₂) (hpos : 0 < correlationSum s r₁) :
    logLogSlope (correlationSum s) r₁ r₂ ≤ 2 * Real.log (s.card : ℝ) / Real.log 10 := by
  have hs1 : 1 ≤ s.card := lt_of_lt_of_le (by norm_num) hN
  have hN0 : (0 : ℝ) < (s.card : ℝ) := cast_card_pos s hs1
  have hnum : Real.log ((s.card : ℝ) ^ 2 / 2) ≤ 2 * Real.log (s.card : ℝ) := by
    rw [sq, Real.log_div (mul_pos hN0 hN0).ne' (by norm_num), Real.log_mul hN0.ne' hN0.ne']
    have h2 := log_mono (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) ≤ 2)
    rw [Real.log_one] at h2
    linarith
  have hlog10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  calc
    logLogSlope (correlationSum s) r₁ r₂ ≤ Real.log ((s.card : ℝ) ^ 2 / 2) / Real.log 10 :=
        logLogSlope_le_of_radius_ratio s hN hr₁ hr₂ (by norm_num) hratio hpos
    _ ≤ 2 * Real.log (s.card : ℝ) / Real.log 10 :=
        (div_le_div_iff₀ hlog10 hlog10).2 (mul_le_mul_of_nonneg_right hnum hlog10.le)

end DimensionEstimateLimit

#print axioms Unification.DimensionEstimateLimit.log_mono
#print axioms Unification.DimensionEstimateLimit.cast_card_pos
#print axioms Unification.DimensionEstimateLimit.correlationSum_le_one
#print axioms Unification.DimensionEstimateLimit.correlationSum_lower
#print axioms Unification.DimensionEstimateLimit.logLogSlope_le_of_radius_ratio
#print axioms Unification.DimensionEstimateLimit.logLogSlope_le_decade
