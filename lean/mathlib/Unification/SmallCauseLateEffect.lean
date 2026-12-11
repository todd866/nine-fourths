import Unification.TimeLineHull
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Separation.Hausdorff

/-!
# Late effects of a change in clock frequency

For each fixed `a ≠ 0`, arbitrarily small chosen shifts `ε ≠ 0` produce a cosine gap of
`2` at arbitrarily late times. For `ε = −2a`, the two readings agree at every time.

Write `clockDifference a ε t = cos(a t) − cos((a + ε) t)`. For `a ≠ 0`, `a + ε ≠ 0` and
`2a + ε ≠ 0`, its long-time mean square is `1` if `ε ≠ 0` and `0` if `ε = 0`.

* **Phase opposition.** For `ε ≠ 0`, the least nonnegative time when the phase difference
  `ε t` is an odd multiple of `π` is `π / |ε|`.
* **Gap of two.** Suppose also that `a (2k + 1) = m ε` for a natural `k` and integer `m`.
  At `t = (2k + 1)(2j + 1) π / |ε|` for every natural `j`, the two cosines differ by `2`
  in absolute value.
* **Threshold one.** Under the same odd-denominator relation and `ε ≠ 0`, the first
  nonnegative time with absolute gap at least `1` lies between `1 / |ε|` and
  `(2k + 1) π / |ε|`. The upper bound depends on the chosen denominator `2k + 1`.
  For any fixed observation window, all sufficiently small nonzero shifts keep the gap
  below `1` throughout that window.

In the prime reading, shift a clock `q ∈ primeClocks P` by `ε`. The mean square difference
tends to `1` for `ε ∉ {0, −log q, −2 log q}`. A prime outside the sum leaves the reading unchanged.
-/

namespace Unification.SmallCauseLateEffect

open Unification.TimeLineHull
open scoped BigOperators
open MeasureTheory intervalIntegral Filter
open scoped Topology

noncomputable section

/-- **DEFINITION**. The difference between one clock and the same clock with its rate changed
by `ε`: `cos (a t) − cos ((a + ε) t)`. -/
def clockDifference (a ε : ℝ) (t : ℝ) : ℝ := Real.cos (a * t) - Real.cos ((a + ε) * t)

/-! ## Averages of cosines -/

lemma tendsto_timeAvg_cos_mul (w : ℝ) :
    Tendsto (fun T => timeAvg (fun t => Real.cos (w * t)) T) atTop (𝓝 (if w = 0 then 1 else 0)) := by
  have h := tendsto_timeAvg_cos w
  rw [show (fun t : ℝ => Real.cos (t * w)) = fun t => Real.cos (w * t) from
    funext fun t => by rw [mul_comm]] at h
  exact h

lemma tendsto_timeAvg_cos_mul_ne (w : ℝ) (hw : w ≠ 0) :
    Tendsto (fun T => timeAvg (fun t => Real.cos (w * t)) T) atTop (𝓝 0) := by
  simpa [hw] using tendsto_timeAvg_cos_mul w

lemma tendsto_timeAvg_cos_mul_cos (A B : ℝ) :
    Tendsto (fun T => timeAvg (fun t => Real.cos (A * t) * Real.cos (B * t)) T) atTop
      (𝓝 (((if A + B = 0 then (1 : ℝ) else 0) + (if A - B = 0 then (1 : ℝ) else 0)) / 2)) := by
  have h := tendsto_timeAvg_cos_prod A B
  rw [show (fun t : ℝ => Real.cos (t * A) * Real.cos (t * B)) =
      fun t => Real.cos (A * t) * Real.cos (B * t) from funext fun t => by
        rw [mul_comm A t, mul_comm B t]] at h
  exact h

lemma tendsto_timeAvg_cos_mul_cos_ne (A B : ℝ) (h₁ : A + B ≠ 0) (h₂ : A - B ≠ 0) :
    Tendsto (fun T => timeAvg (fun t => Real.cos (A * t) * Real.cos (B * t)) T) atTop (𝓝 0) := by
  have h := tendsto_timeAvg_cos_mul_cos A B
  rwa [ite_eq_right h₁, ite_eq_right h₂, add_zero, zero_div] at h

lemma tendsto_timeAvg_const (c : ℝ) :
    Tendsto (fun T => timeAvg (fun _ : ℝ => c) T) atTop (𝓝 c) := by
  have e : (fun T => timeAvg (fun _ : ℝ => c) T) =ᶠ[atTop] fun _ : ℝ => c := by
    filter_upwards [eventually_ge_atTop 1] with T hT
    exact TimeLineHull.timeAvg_const (by linarith) c
  rw [tendsto_congr' e]
  exact tendsto_const_nhds

lemma tendsto_timeAvg_const_mul {f : ℝ → ℝ} {c L : ℝ}
    (h : Tendsto (fun T => timeAvg f T) atTop (𝓝 L)) :
    Tendsto (fun T => timeAvg (fun t => c * f t) T) atTop (𝓝 (c * L)) := by
  have e : (fun T => timeAvg (fun t => c * f t) T) = fun T => c * timeAvg f T := by
    funext T
    simp only [timeAvg, intervalIntegral.integral_const_mul, smul_eq_mul]
    ring
  rw [e]
  exact (tendsto_const_nhds (x := c)).mul h

lemma tendsto_timeAvg_add {f g : ℝ → ℝ} {L M : ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : Tendsto (fun T => timeAvg f T) atTop (𝓝 L))
    (h' : Tendsto (fun T => timeAvg g T) atTop (𝓝 M)) :
    Tendsto (fun T => timeAvg (fun t => f t + g t) T) atTop (𝓝 (L + M)) := by
  have e : (fun T => timeAvg (fun t => f t + g t) T) = fun T => timeAvg f T + timeAvg g T := by
    funext T
    exact TimeLineHull.timeAvg_add f g T (hf.intervalIntegrable 0 T) (hg.intervalIntegrable 0 T)
  rw [e]
  exact h.add h'

/-! ## The late difference -/

lemma cos_sub_cos_sq (x y : ℝ) : (Real.cos x - Real.cos y) ^ 2 =
    1 + Real.cos (x + y) * Real.cos (x - y) - Real.cos (x + y) - Real.cos (x - y) := by
  have e1 : Real.cos x * Real.cos y = (Real.cos (x + y) + Real.cos (x - y)) / 2 := by
    have h := Real.two_mul_cos_mul_cos x y
    linarith
  have e2 : Real.cos (x + y) * Real.cos (x - y) = (Real.cos (2 * x) + Real.cos (2 * y)) / 2 := by
    have h := Real.two_mul_cos_mul_cos (x + y) (x - y)
    rw [show x + y + (x - y) = 2 * x by ring, show x + y - (x - y) = 2 * y by ring] at h
    linarith
  have e3 : Real.cos x * Real.cos x = (1 + Real.cos (2 * x)) / 2 := by
    have h := Real.cos_two_mul x
    have hs := Real.sin_sq_add_cos_sq x
    linarith
  have e4 : Real.cos y * Real.cos y = (1 + Real.cos (2 * y)) / 2 := by
    have h := Real.cos_two_mul y
    have hs := Real.sin_sq_add_cos_sq y
    linarith
  linear_combination e3 + e4 - 2 * e1 - e2

lemma clockDifference_sq_eq (a ε t : ℝ) : clockDifference a ε t ^ 2 =
    1 + Real.cos ((2 * a + ε) * t) * Real.cos (ε * t) -
      Real.cos ((2 * a + ε) * t) - Real.cos (ε * t) := by
  have h := cos_sub_cos_sq (a * t) ((a + ε) * t)
  rw [show a * t + (a + ε) * t = (2 * a + ε) * t by ring,
    show a * t - (a + ε) * t = -(ε * t) by ring, Real.cos_neg] at h
  exact h

/-- **THEOREM**. The long-time average of the squared difference of one changed clock, with no
non-vanishing hypotheses: `1 − [2a + ε = 0] − [ε = 0] + ([2a = 0] + [2(a + ε) = 0]) / 2`. -/
theorem late_difference_general (a ε : ℝ) :
    Tendsto (fun T => timeAvg (fun t => clockDifference a ε t ^ 2) T) atTop
      (𝓝 (1 + ((if 2 * (a + ε) = 0 then (1 : ℝ) else 0) + (if 2 * a = 0 then 1 else 0)) / 2 -
        (if 2 * a + ε = 0 then 1 else 0) - (if ε = 0 then 1 else 0))) := by
  have he : (fun t : ℝ => clockDifference a ε t ^ 2) =
      fun t => (1 + Real.cos ((2 * a + ε) * t) * Real.cos (ε * t)) +
        ((-1) * Real.cos ((2 * a + ε) * t) + (-1) * Real.cos (ε * t)) := by
    funext t
    rw [clockDifference_sq_eq]
    ring
  rw [he]
  have hprod := tendsto_timeAvg_cos_mul_cos (2 * a + ε) ε
  have hprod' : Tendsto (fun T => timeAvg
      (fun t => Real.cos ((2 * a + ε) * t) * Real.cos (ε * t)) T) atTop
      (𝓝 (((if 2 * (a + ε) = 0 then (1 : ℝ) else 0) + (if 2 * a = 0 then 1 else 0)) / 2)) := by
    simpa [show 2 * a + ε + ε = 2 * (a + ε) by ring, show 2 * a + ε - ε = 2 * a by ring] using hprod
  have h1 := tendsto_timeAvg_add continuous_const (by fun_prop) (tendsto_timeAvg_const 1) hprod'
  have h2 := tendsto_timeAvg_const_mul (c := -1) (tendsto_timeAvg_cos_mul (2 * a + ε))
  have h3 := tendsto_timeAvg_const_mul (c := -1) (tendsto_timeAvg_cos_mul ε)
  have h23 := tendsto_timeAvg_add (by fun_prop) (by fun_prop) h2 h3
  have hsum := tendsto_timeAvg_add (by fun_prop) (by fun_prop) h1 h23
  convert hsum using 2
  ring

/-- **THEOREM**. For `a ≠ 0`, `a + ε ≠ 0` and `a ≠ -(a + ε)` (written `2 a + ε ≠ 0`), the
long-time average of `(cos (a t) − cos ((a + ε) t))²` is `1` if `ε ≠ 0` and `0` if `ε = 0`. -/
theorem late_difference (a ε : ℝ) (ha : a ≠ 0) (hb : a + ε ≠ 0) (hc : 2 * a + ε ≠ 0) :
    Tendsto (fun T => timeAvg (fun t => (Real.cos (a * t) - Real.cos ((a + ε) * t)) ^ 2) T) atTop
      (𝓝 (if ε = 0 then 0 else 1)) := by
  have h2a : (2 : ℝ) * a ≠ 0 := mul_ne_zero two_ne_zero ha
  have h2b : (2 : ℝ) * (a + ε) ≠ 0 := mul_ne_zero two_ne_zero hb
  have h := late_difference_general a ε
  simp only [clockDifference] at h
  have hval :
      1 + ((if 2 * (a + ε) = 0 then (1 : ℝ) else 0) + (if 2 * a = 0 then 1 else 0)) / 2 -
        (if 2 * a + ε = 0 then 1 else 0) - (if ε = 0 then 1 else 0) =
      if ε = 0 then 0 else 1 := by
    by_cases hε : ε = 0
    · simp only [hε, add_zero, ite_eq_right h2a]
      norm_num
    · simp only [ite_eq_right hε, ite_eq_right h2a, ite_eq_right h2b, ite_eq_right hc]
      norm_num
  rw [hval] at h
  exact h

/-- **THEOREM**. For `ε ≠ 0`, `a ≠ 0`, `a + ε ≠ 0` and `2a + ε ≠ 0`, the long-time
mean square difference tends to `1`. -/
theorem late_difference_of_ne_zero (a ε : ℝ) (ha : a ≠ 0) (hb : a + ε ≠ 0) (hc : 2 * a + ε ≠ 0)
    (hε : ε ≠ 0) :
    Tendsto (fun T => timeAvg (fun t => (Real.cos (a * t) - Real.cos ((a + ε) * t)) ^ 2) T) atTop
      (𝓝 1) := by
  simpa [hε] using late_difference a ε ha hb hc

/-- **THEOREM**. The degenerate case `a = -(a + ε)`: the two cosines agree at every time. -/
theorem late_difference_degenerate (a ε : ℝ) (hc : 2 * a + ε = 0) (t : ℝ) :
    Real.cos (a * t) - Real.cos ((a + ε) * t) = 0 := by
  have h : a + ε = -a := by linarith
  have ht : (-a) * t = -(a * t) := by ring
  rw [h, ht, Real.cos_neg, sub_self]

/-- **THEOREM**. For fixed `a ≠ 0`, the long-run mean square is discontinuous in `ε` at zero. -/
theorem late_difference_discontinuous (a : ℝ) (ha : a ≠ 0) :
    ¬ ContinuousAt (fun ε : ℝ => limUnder atTop
      (fun T => timeAvg (fun t => (Real.cos (a * t) - Real.cos ((a + ε) * t)) ^ 2) T)) 0 := by
  intro hcont
  set φ : ℝ → ℝ := fun ε => limUnder atTop
    (fun T => timeAvg (fun t => (Real.cos (a * t) - Real.cos ((a + ε) * t)) ^ 2) T)
  have hφ0 : φ 0 = 0 := by
    have hb0 : a + 0 ≠ 0 := by simpa using ha
    have hc0 : 2 * a + 0 ≠ 0 := by simpa using mul_ne_zero two_ne_zero ha
    have h := late_difference a 0 ha hb0 hc0
    rw [ite_eq_left (rfl : (0 : ℝ) = 0)] at h
    unfold φ
    exact h.limUnder_eq
  have hnear : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), φ ε = 1 := by
    have hball : Metric.ball (0 : ℝ) |a| ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds _ (abs_pos.mpr ha)
    filter_upwards [nhdsWithin_le_nhds hball, self_mem_nhdsWithin] with ε hε hne
    rw [Metric.mem_ball, dist_zero_right] at hε
    rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hne
    have hb : a + ε ≠ 0 := by
      intro h0
      have : ε = -a := by linarith
      rw [this, norm_neg, Real.norm_eq_abs] at hε
      exact lt_irrefl _ hε
    have hc : 2 * a + ε ≠ 0 := by
      intro h0
      have : ε = -(2 * a) := by linarith
      rw [this, norm_neg, Real.norm_eq_abs, abs_mul, abs_of_pos two_pos] at hε
      nlinarith [abs_nonneg a, abs_pos.mpr ha]
    have hlim := late_difference a ε ha hb hc
    rw [ite_eq_right hne] at hlim
    simpa using hlim.limUnder_eq
  unfold ContinuousAt at hcont
  have hto0 : Tendsto φ (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    simpa [hφ0] using hcont.mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
  have hto1 : Tendsto φ (𝓝[≠] (0 : ℝ)) (𝓝 1) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [hnear] with ε hε
      exact hε.symm)
  exact one_ne_zero (tendsto_nhds_unique hto1 hto0)

/-! ## Phase opposition and reading thresholds -/

/-- **THEOREM**. A cause of size `ε` changes the reading by at most `|ε| |t|` at time `t`. -/
theorem early_times_agree (a ε t : ℝ) : |clockDifference a ε t| ≤ |ε| * |t| := by
  unfold clockDifference
  calc |Real.cos (a * t) - Real.cos ((a + ε) * t)|
      ≤ |a * t - (a + ε) * t| := Real.abs_cos_sub_cos_le _ _
    _ = |ε| * |t| := by rw [show a * t - (a + ε) * t = -(ε * t) by ring, abs_neg, abs_mul]

/-- **THEOREM**. On each fixed interval `[0, T₀]`, all sufficiently small nonzero shifts
keep the absolute gap strictly below `1` throughout the interval. -/
theorem gap_lt_one_on_fixed_window (a T₀ : ℝ) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ∀ t ∈ Set.Icc (0 : ℝ) T₀, |clockDifference a ε t| < 1 := by
  let B := max T₀ (1 : ℝ)
  have hB : (0 : ℝ) < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (neg_lt_zero.mpr (inv_pos.mpr hB))
      (inv_pos.mpr hB))] with ε hε t ht
  have habs : |ε| < B⁻¹ := abs_lt.mpr (Set.mem_Ioo.mp hε)
  obtain ⟨ht0, htT⟩ := ht
  by_cases hT : T₀ < 0
  · linarith
  · have hT0 : 0 ≤ T₀ := not_lt.mp hT
    calc |clockDifference a ε t| ≤ |ε| * |t| := early_times_agree a ε t
      _ = |ε| * t := by rw [abs_of_nonneg ht0]
      _ ≤ |ε| * B := mul_le_mul_of_nonneg_left (le_trans htT (le_max_left _ _)) (abs_nonneg ε)
      _ < B⁻¹ * B := mul_lt_mul_of_pos_right habs hB
      _ = 1 := inv_mul_cancel₀ hB.ne'

@[deprecated (since := "2026-12-11")]
alias decorrelation_time_unbounded := gap_lt_one_on_fixed_window

lemma odd_pow_neg_one (k n : ℕ) : (-1 : ℝ) ^ ((2 * k + 1) * (2 * n + 1)) = -1 := by
  have hN : (2 * k + 1) * (2 * n + 1) = 2 * (k + n + 2 * k * n) + 1 := by ring
  rw [hN, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]

/-- For `ε ≠ 0` and `a (2k+1) = m ε`, at every time with
`|ε| t = (2k+1)(2n+1) π` the phase difference is an odd multiple of `π` and the readings differ by `2`. -/
lemma opposite_at_multiple (a ε : ℝ) (m : ℤ) (k n : ℕ) (he : ε ≠ 0)
    (hka : a * ((2 * k + 1 : ℕ) : ℝ) = (m : ℝ) * ε) (t : ℝ)
    (ht : |ε| * t = (((2 * k + 1) * (2 * n + 1) : ℕ) : ℝ) * Real.pi) :
    ∃ N : ℤ, (a + ε) * t - a * t = (2 * N + 1) * Real.pi ∧ |clockDifference a ε t| = 2 := by
  have hsign := odd_pow_neg_one k n
  have hkc : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hN : (2 * k + 1) * (2 * n + 1) = 2 * (k + n + 2 * k * n) + 1 := by ring
  by_cases hε : 0 < ε
  · have het : ε * t = (((2 * k + 1) * (2 * n + 1) : ℕ) : ℝ) * Real.pi := by
      simpa [abs_of_pos hε] using ht
    have hat : a * t = ((m * ((2 * n + 1 : ℕ) : ℤ) : ℤ) : ℝ) * Real.pi := by
      apply mul_right_cancel₀ hkc
      calc a * t * ((2 * k + 1 : ℕ) : ℝ)
          = (a * ((2 * k + 1 : ℕ) : ℝ)) * t := by ring
        _ = ((m : ℝ) * ε) * t := by rw [hka]
        _ = (m : ℝ) * (ε * t) := by ring
        _ = (m : ℝ) * ((((2 * k + 1) * (2 * n + 1) : ℕ) : ℝ) * Real.pi) := by rw [het]
        _ = (m : ℝ) * ((2 * k + 1 : ℕ) : ℝ) * ((2 * n + 1 : ℕ) : ℝ) * Real.pi := by
            rw [Nat.cast_mul]; ring
        _ = ((m * ((2 * n + 1 : ℕ) : ℤ) : ℤ) : ℝ) * Real.pi * ((2 * k + 1 : ℕ) : ℝ) := by
            rw [Int.cast_mul, Int.cast_natCast]; ring
    have hcos : Real.cos ((a + ε) * t) = -Real.cos (a * t) := by
      have harg : (a + ε) * t =
          a * t + (((2 * k + 1) * (2 * n + 1) : ℕ) : ℝ) * Real.pi := by
        rw [show (a + ε) * t = a * t + ε * t by ring, het]
      rw [harg, Real.cos_add_nat_mul_pi, hsign]
      ring
    have habs : |Real.cos (a * t)| = 1 := by
      rw [hat, Real.cos_int_mul_pi, abs_neg_one_zpow]
    refine ⟨(k + n + 2 * k * n : ℤ), ?_, ?_⟩
    · rw [show (a + ε) * t - a * t = ε * t by ring, het, hN]
      norm_cast
    · unfold clockDifference
      rw [hcos, sub_neg_eq_add, ← two_mul, abs_mul, abs_of_pos two_pos, habs, mul_one]
  · have hn : ε < 0 := lt_of_le_of_ne (not_lt.mp hε) he
    have het : ε * t = -((((2 * k + 1) * (2 * n + 1) : ℕ) : ℝ) * Real.pi) := by
      have hmul : (-ε) * t = (((2 * k + 1) * (2 * n + 1) : ℕ) : ℝ) * Real.pi := by
        simpa [abs_of_neg hn] using ht
      linarith
    have hat : a * t = (((-m) * ((2 * n + 1 : ℕ) : ℤ) : ℤ) : ℝ) * Real.pi := by
      apply mul_right_cancel₀ hkc
      calc a * t * ((2 * k + 1 : ℕ) : ℝ)
          = (a * ((2 * k + 1 : ℕ) : ℝ)) * t := by ring
        _ = ((m : ℝ) * ε) * t := by rw [hka]
        _ = (m : ℝ) * (ε * t) := by ring
        _ = (m : ℝ) * (-((((2 * k + 1) * (2 * n + 1) : ℕ) : ℝ) * Real.pi)) := by rw [het]
        _ = -((m : ℝ) * ((2 * k + 1 : ℕ) : ℝ) * ((2 * n + 1 : ℕ) : ℝ) * Real.pi) := by
            rw [Nat.cast_mul]; ring
        _ = (((-m) * ((2 * n + 1 : ℕ) : ℤ) : ℤ) : ℝ) * Real.pi * ((2 * k + 1 : ℕ) : ℝ) := by
            rw [Int.cast_mul, Int.cast_neg, Int.cast_natCast]; ring
    have hcos : Real.cos ((a + ε) * t) = -Real.cos (a * t) := by
      have harg : (a + ε) * t =
          a * t - (((2 * k + 1) * (2 * n + 1) : ℕ) : ℝ) * Real.pi := by
        rw [show (a + ε) * t = a * t + ε * t by ring, het]
        ring
      rw [harg, Real.cos_sub_nat_mul_pi, hsign]
      ring
    have habs : |Real.cos (a * t)| = 1 := by
      rw [hat, Real.cos_int_mul_pi, abs_neg_one_zpow]
    refine ⟨-((k + n + 2 * k * n : ℕ) : ℤ) - 1, ?_, ?_⟩
    · rw [show (a + ε) * t - a * t = ε * t by ring, het, hN]
      push_cast
      ring
    · unfold clockDifference
      rw [hcos, sub_neg_eq_add, ← two_mul, abs_mul, abs_of_pos two_pos, habs, mul_one]

/-- For a nonzero shift, the least nonnegative time of phase opposition is `π / |ε|`. -/
theorem isLeast_opposite_phase_time (ε : ℝ) (he : ε ≠ 0) :
    IsLeast {t : ℝ | 0 ≤ t ∧ ∃ n : ℤ, ε * t = (2 * n + 1) * Real.pi} (Real.pi / |ε|) := by
  have hpos := abs_pos.mpr he
  refine ⟨⟨(div_pos Real.pi_pos hpos).le, ?_⟩, ?_⟩
  · rcases lt_or_gt_of_ne he with h | h
    · refine ⟨-1, ?_⟩
      rw [abs_of_neg h]
      push_cast
      field_simp
      ring
    · refine ⟨0, ?_⟩
      simp [abs_of_pos h, mul_div_cancel₀ _ he]
  · rintro t ⟨ht, n, hn⟩
    have hone : (1 : ℤ) ≤ |2 * n + 1| := Int.one_le_abs (by omega)
    have hone' : (1 : ℝ) ≤ |2 * (n : ℝ) + 1| := by exact_mod_cast hone
    apply (div_le_iff₀ hpos).mpr
    calc Real.pi ≤ |2 * (n : ℝ) + 1| * Real.pi := le_mul_of_one_le_left Real.pi_pos.le hone'
      _ = |ε * t| := by rw [hn, abs_mul, abs_of_pos Real.pi_pos]
      _ = t * |ε| := by rw [abs_mul, abs_of_nonneg ht, mul_comm]

/-- For `ε ≠ 0` and `a (2k + 1) = m ε`, the absolute phase difference is `π` at
`π / |ε|`, and the absolute reading gap is `2` at `(2k + 1) π / |ε|`. -/
theorem phase_opposition_and_gap_two_at_odd_denominator (a ε : ℝ) (m : ℤ) (k : ℕ) (he : ε ≠ 0)
    (hka : a * ((2 * k + 1 : ℕ) : ℝ) = (m : ℝ) * ε) :
    |ε * (Real.pi / abs ε)| = Real.pi ∧
      ∃ N : ℤ, (a + ε) * (((2 * k + 1 : ℕ) : ℝ) * Real.pi / |ε|) -
          a * (((2 * k + 1 : ℕ) : ℝ) * Real.pi / |ε|) = (2 * N + 1) * Real.pi ∧
        |clockDifference a ε (((2 * k + 1 : ℕ) : ℝ) * Real.pi / |ε|)| = 2 := by
  have h0 : |ε| ≠ 0 := abs_ne_zero.mpr he
  refine ⟨?_, ?_⟩
  · calc abs (ε * (Real.pi / abs ε))
        = |ε| * abs (Real.pi / abs ε) := abs_mul _ _
      _ = |ε| * (Real.pi / abs ε) := by rw [abs_div, abs_of_pos Real.pi_pos, abs_abs]
      _ = Real.pi := mul_div_cancel₀ _ h0
  · let t : ℝ := ((2 * k + 1 : ℕ) : ℝ) * Real.pi / |ε|
    have ht : |ε| * t = (((2 * k + 1) * (2 * 0 + 1) : ℕ) : ℝ) * Real.pi := by
      have hprod : (2 * k + 1) * (2 * 0 + 1) = 2 * k + 1 := by ring
      change |ε| * (((2 * k + 1 : ℕ) : ℝ) * Real.pi / |ε|) = _
      rw [mul_div_cancel₀ _ h0, hprod]
    exact opposite_at_multiple a ε m k 0 he hka t ht

@[deprecated (since := "2026-12-11")]
alias opposite_phase_first_time := phase_opposition_and_gap_two_at_odd_denominator

/-- **DEFINITION**. The infimum of the nonnegative times with absolute gap at least `1`.
For `ε = −2a` the hit set is empty because cosine is even. -/
def firstFullTime (a ε : ℝ) : ℝ := sInf {t : ℝ | 0 ≤ t ∧ 1 ≤ |clockDifference a ε t|}

/-- If the threshold is hit at a nonnegative time, its infimum is the first such hit. -/
theorem isLeast_firstFullTime (a ε : ℝ)
    (hhit : ∃ t, 0 ≤ t ∧ 1 ≤ |clockDifference a ε t|) :
    IsLeast {t : ℝ | 0 ≤ t ∧ 1 ≤ |clockDifference a ε t|} (firstFullTime a ε) := by
  have hc : Continuous (fun t => |clockDifference a ε t|) := by
    unfold clockDifference
    fun_prop
  exact (isClosed_Ici.inter (isClosed_le continuous_const hc)).isLeast_csInf hhit
    ⟨0, fun _ ht => ht.1⟩

/-- For `ε ≠ 0` and `a (2k + 1) = m ε`, a gap of two supplies a threshold-one hit.
The first threshold-one hit lies between `1 / |ε|` and `(2k + 1) π / |ε|`. -/
theorem firstFullTime_bounds_of_odd_denominator (a ε : ℝ) (m : ℤ) (k : ℕ) (he : ε ≠ 0)
    (hka : a * ((2 * k + 1 : ℕ) : ℝ) = (m : ℝ) * ε) :
    1 / |ε| ≤ firstFullTime a ε ∧ firstFullTime a ε ≤ ((2 * k + 1 : ℕ) : ℝ) * Real.pi / |ε| := by
  have habs0 : (0 : ℝ) < |ε| := abs_pos.mpr he
  obtain ⟨_, N, _, hab⟩ := phase_opposition_and_gap_two_at_odd_denominator a ε m k he hka
  let t0 : ℝ := ((2 * k + 1 : ℕ) : ℝ) * Real.pi / |ε|
  have ht0 : 0 ≤ t0 := div_nonneg (mul_nonneg (Nat.cast_nonneg _) Real.pi_pos.le) habs0.le
  have hmem : t0 ∈ {t : ℝ | 0 ≤ t ∧ 1 ≤ |clockDifference a ε t|} := by
    refine ⟨ht0, ?_⟩
    rw [hab]
    norm_num
  obtain ⟨⟨hfirst, hgap⟩, hleast⟩ := isLeast_firstFullTime a ε ⟨t0, hmem⟩
  refine ⟨?_, hleast hmem⟩
  have hle := hgap.trans (early_times_agree a ε (firstFullTime a ε))
  rw [abs_of_nonneg hfirst] at hle
  exact (div_le_iff₀ habs0).mpr (by simpa [mul_comm] using hle)

@[deprecated (since := "2026-12-11")]
alias decorrelation_time_bounds := firstFullTime_bounds_of_odd_denominator

/-- **THEOREM**. For `ε ≠ 0` and `a (2k + 1) = m ε`, the absolute phase difference at
`π / |ε|` is `π`. For every cutoff `T₀`, some `t ≥ T₀` has opposite phases and absolute gap `2`. -/
theorem phase_opposition_and_late_gap_two (a ε : ℝ) (m : ℤ) (k : ℕ) (he : ε ≠ 0)
    (hka : a * ((2 * k + 1 : ℕ) : ℝ) = (m : ℝ) * ε) (T₀ : ℝ) :
    |ε * (Real.pi / abs ε)| = Real.pi ∧
      ∃ t : ℝ, T₀ ≤ t ∧ ∃ N : ℤ, (a + ε) * t - a * t = (2 * N + 1) * Real.pi ∧
        |clockDifference a ε t| = 2 := by
  obtain ⟨hpi, _⟩ := phase_opposition_and_gap_two_at_odd_denominator a ε m k he hka
  refine ⟨hpi, ?_⟩
  have habs0 : (0 : ℝ) < |ε| := abs_pos.mpr he
  have hc : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) * Real.pi := by positivity
  obtain ⟨j, hj⟩ := exists_nat_ge
    (max 0 (T₀ * |ε| / (((2 * k + 1 : ℕ) : ℝ) * Real.pi)))
  let t : ℝ := (((2 * k + 1) * (2 * j + 1) : ℕ) : ℝ) * Real.pi / |ε|
  have ht0 : T₀ ≤ t := by
    have hratio : T₀ * |ε| / (((2 * k + 1 : ℕ) : ℝ) * Real.pi) ≤ (j : ℝ) :=
      le_trans (le_max_right _ _) hj
    have hstep : T₀ * |ε| ≤ (j : ℝ) * (((2 * k + 1 : ℕ) : ℝ) * Real.pi) :=
      (div_le_iff₀ hc).mp hratio
    have hj1 : (j : ℝ) ≤ ((2 * j + 1 : ℕ) : ℝ) := by
      norm_cast
      omega
    have hmul := mul_le_mul_of_nonneg_right hj1 hc.le
    rw [le_div_iff₀ habs0]
    calc T₀ * |ε| ≤ (j : ℝ) * (((2 * k + 1 : ℕ) : ℝ) * Real.pi) := hstep
      _ ≤ ((2 * j + 1 : ℕ) : ℝ) * (((2 * k + 1 : ℕ) : ℝ) * Real.pi) := hmul
      _ = (((2 * k + 1) * (2 * j + 1) : ℕ) : ℝ) * Real.pi := by
          rw [Nat.cast_mul]; ring
  have ht : |ε| * t = (((2 * k + 1) * (2 * j + 1) : ℕ) : ℝ) * Real.pi := by
    change |ε| * ((((2 * k + 1) * (2 * j + 1) : ℕ) : ℝ) * Real.pi / |ε|) = _
    exact mul_div_cancel₀ _ (abs_ne_zero.mpr he)
  exact ⟨t, ht0, opposite_at_multiple a ε m k j he hka t ht⟩

@[deprecated (since := "2026-12-11")]
alias decorrelation_time := phase_opposition_and_late_gap_two

/-- At each fixed nonzero frequency, one can choose arbitrarily small nonzero shifts
whose absolute reading gap reaches two beyond every time cutoff. -/
theorem exists_small_shift_late_gap_two (a : ℝ) (ha : a ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, ε ≠ 0 ∧ |ε| < δ ∧ ∀ T₀ : ℝ, ∃ t ≥ T₀, |clockDifference a ε t| = 2 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (|a| / δ)
  have hnpos : 0 < (n : ℝ) := (div_nonneg (abs_nonneg a) hδ.le).trans_lt hn
  refine ⟨a / n, div_ne_zero ha hnpos.ne', ?_, ?_⟩
  · rw [abs_div, abs_of_pos hnpos, div_lt_iff₀ hnpos, mul_comm]
    exact (div_lt_iff₀ hδ).mp hn
  · intro T₀
    have hrel : a * ((2 * 0 + 1 : ℕ) : ℝ) = ((n : ℤ) : ℝ) * (a / n) := by
      simp [mul_div_cancel₀ _ hnpos.ne']
    obtain ⟨_, t, ht, _, _, hgap⟩ :=
      phase_opposition_and_late_gap_two a (a / n) n 0 (div_ne_zero ha hnpos.ne') hrel T₀
    exact ⟨t, ht, hgap⟩

/-! ## The prime reading -/

/-- **DEFINITION**. The prime reading with `ε` added to the frequency of `q` if `q ∈ primeClocks P`. -/
def primeReadingShifted (P q : ℕ) (ε : ℝ) (t : ℝ) : ℝ :=
  ∑ p ∈ primeClocks P, Real.cos (t * (if p = q then Real.log p + ε else Real.log p))

theorem prime_reading_sub_shifted (P q : ℕ) (ε : ℝ) (hq : q ∈ primeClocks P) (t : ℝ) :
    primeReading P t - primeReadingShifted P q ε t =
      Real.cos (t * Real.log q) - Real.cos (t * (Real.log q + ε)) := by
  rw [primeReading, primeReadingShifted, ← Finset.sum_sub_distrib]
  refine Eq.trans (Finset.sum_eq_single_of_mem q hq ?_) ?_
  · intro b _ hb
    simp [hb]
  · simp

/-- **THEOREM**. Shift a prime clock `q ∈ primeClocks P` by `ε`. For `ε ≠ 0`,
`ε ≠ −log q` and `ε ≠ −2 log q`, the long-time average of `(S_P − S_P^ε)²` tends to `1`.
The other summands cancel pointwise. -/
theorem prime_reading_sensitive (P q : ℕ) (hq : q ∈ primeClocks P) (ε : ℝ)
    (hε : ε ≠ 0) (h₁ : ε ≠ -Real.log q) (h₂ : ε ≠ -2 * Real.log q) :
    Tendsto (fun T => timeAvg (fun t => (primeReading P t - primeReadingShifted P q ε t) ^ 2) T)
      atTop (𝓝 1) := by
  have hlog : Real.log (q : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast Nat.Prime.one_lt (primeClocks_prime P q hq))).ne'
  have he : (fun t : ℝ => (primeReading P t - primeReadingShifted P q ε t) ^ 2) =
      fun t => (Real.cos (Real.log q * t) - Real.cos ((Real.log q + ε) * t)) ^ 2 := by
    funext t
    rw [prime_reading_sub_shifted P q ε hq t, mul_comm (t) (Real.log q),
      mul_comm t (Real.log q + ε)]
  rw [he]
  exact late_difference_of_ne_zero (Real.log q) ε hlog
    (fun h => h₁ (eq_neg_of_add_eq_zero_right h))
    (fun h => h₂ (by rw [eq_neg_of_add_eq_zero_right h, neg_mul])) hε

#print axioms late_difference_general
#print axioms late_difference
#print axioms late_difference_of_ne_zero
#print axioms late_difference_degenerate
#print axioms late_difference_discontinuous
#print axioms early_times_agree
#print axioms gap_lt_one_on_fixed_window
#print axioms isLeast_opposite_phase_time
#print axioms phase_opposition_and_gap_two_at_odd_denominator
#print axioms isLeast_firstFullTime
#print axioms firstFullTime_bounds_of_odd_denominator
#print axioms phase_opposition_and_late_gap_two
#print axioms exists_small_shift_late_gap_two
#print axioms prime_reading_sub_shifted
#print axioms prime_reading_sensitive

end

end Unification.SmallCauseLateEffect
