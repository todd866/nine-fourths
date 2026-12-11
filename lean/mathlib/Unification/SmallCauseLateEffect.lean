import Unification.TimeLineHull

/-!
# Small causes, late effects: one clock changed by `ε`

A reading of clocks `S(t) = ∑_{p ∈ s} cos (ω_p t)`, and the same reading `S_ε` with one clock's
rate changed from `ω_q` to `ω_q + ε`. The two histories differ by the single-clock difference
`clockDifference ω_q ε t = cos (ω_q t) − cos ((ω_q + ε) t)`, and this file follows that difference
along one time line, with `timeAvg` the average over `[0, T]`.

**THEOREM** (`late_difference`). For `a ≠ 0`, `a + ε ≠ 0` and `a ≠ -(a + ε)`, the long-time
average of `(cos (a t) − cos ((a + ε) t))²` is `1` for every `ε ≠ 0` and `0` for `ε = 0`.
`late_difference_general` gives the value without hypotheses: `1 − [2a + ε = 0] − [ε = 0] +
([2a = 0] + [2(a + ε) = 0]) / 2`. `late_difference_discontinuous`: the long-run outcome, read as a
function of `ε`, is not continuous at `ε = 0`.

**THEOREM** (`decorrelation_time`). If `a` and `a + ε` are independent over `ℚ`, then for every
`T₀` there is `t ≥ T₀` with `1 ≤ |cos (a t) − cos ((a + ε) t)|`. The proof is an average: the
long-time average of `(cos (a t) − cos ((a + ε) t))⁴ − 1` is `5/4 > 0`, and the polynomial is
`≤ 0` wherever the difference is `< 1`.

**THEOREM** (`decorrelation_time_opposite`). If `a (2k + 1) = m ε` for integers `m` and
`k ∈ ℕ` (`a / ε` rational with odd denominator), then at every time
`t = (2k + 1)(2j + 1) π / |ε|` the two phases are opposite, `(a + ε) t − a t` is an odd multiple
of `π`, and the difference is `2`.

**THEOREM** (`early_times_agree`, `decorrelation_time_unbounded`). `|cos (a t) − cos ((a + ε) t)|
≤ |ε| |t|`: no time before `1 / |ε|` shows a full-size difference, and for every `T₀` all small
enough `ε ≠ 0` change nothing of size `1` on `[0, T₀]`.

**THEOREM** (`decorrelation_time_bounds`). Under the hypothesis of `decorrelation_time_opposite`,
the first full-size time lies between `1 / |ε|` and `(2k + 1) π / |ε|`.

**THEOREM** (`prime_reading_sensitive`). If `q ≤ P` is prime, `ε ≠ 0`, `ε ≠ -log q` and
`ε ≠ -2 log q`, the long-time average of `(S_P − S_P^ε)²` is `1`. The difference of the readings is
the single-clock difference of `late_difference`; no independence is used.

**BRIDGE** (Poincaré, 1890). Small causes can have large effects later: sensitive dependence on
initial conditions.

**BRIDGE** (Lyapunov times). An error grows by a factor `e` per Lyapunov time; the time to reach a
given size scales like the logarithm of the size divided by the exponent.

**BRIDGE** (Kronecker, Weyl). A line whose frequencies are independent over `ℚ` is dense in, and
equidistributed on, its torus.

**THESIS**. An arbitrarily small difference carried along one time line produces a full-size
difference later, so the time connectivity allows is not bounded by the size of a signal.
-/

namespace Unification.SmallCauseLateEffect

open Unification.TimeLineHull
open scoped BigOperators Topology
open MeasureTheory intervalIntegral Filter

noncomputable section

/-- **DEFINITION**. The difference between one clock and the same clock with its rate changed
by `ε`: `cos (a t) − cos ((a + ε) t)`. -/
def clockDifference (a ε : ℝ) (t : ℝ) : ℝ := Real.cos (a * t) - Real.cos ((a + ε) * t)

/-! ## Averages of cosines -/

/-- The average of `cos (w t)`: `1` for `w = 0` and `0` otherwise (`TimeLineHull.tendsto_timeAvg_cos`
with the factors commuted). -/
lemma tendsto_timeAvg_cos_mul (w : ℝ) :
    Tendsto (fun T => timeAvg (fun t => Real.cos (w * t)) T) atTop (𝓝 (if w = 0 then 1 else 0)) := by
  have h := tendsto_timeAvg_cos w
  rw [show (fun t : ℝ => Real.cos (t * w)) = fun t => Real.cos (w * t) from
    funext fun t => by rw [mul_comm]] at h
  exact h

lemma tendsto_timeAvg_cos_mul_ne (w : ℝ) (hw : w ≠ 0) :
    Tendsto (fun T => timeAvg (fun t => Real.cos (w * t)) T) atTop (𝓝 0) := by
  have h := tendsto_timeAvg_cos_mul w
  rwa [if_neg hw] at h

/-- The average of a product of two cosines (`TimeLineHull.tendsto_timeAvg_cos_prod`). -/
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
  rwa [if_neg h₁, if_neg h₂, add_zero, zero_div] at h

/-- A constant has itself as its average. -/
lemma tendsto_timeAvg_const (c : ℝ) :
    Tendsto (fun T => timeAvg (fun _ : ℝ => c) T) atTop (𝓝 c) := by
  have e : (fun T => timeAvg (fun _ : ℝ => c) T) =ᶠ[atTop] fun _ : ℝ => c := by
    filter_upwards [eventually_ge_atTop 1] with T hT
    exact TimeLineHull.timeAvg_const (by linarith) c
  rw [tendsto_congr' e]
  exact tendsto_const_nhds

/-- A constant factor leaves the average. -/
lemma tendsto_timeAvg_const_mul {f : ℝ → ℝ} {c L : ℝ}
    (h : Tendsto (fun T => timeAvg f T) atTop (𝓝 L)) :
    Tendsto (fun T => timeAvg (fun t => c * f t) T) atTop (𝓝 (c * L)) := by
  rw [show (fun T => timeAvg (fun t => c * f t) T) = fun T => c * timeAvg f T from
    funext fun T => by
      simp only [timeAvg, intervalIntegral.integral_const_mul, smul_eq_mul]
      ring]
  exact (tendsto_const_nhds (x := c)).mul h

/-- The average of a sum is the sum of the averages. -/
lemma tendsto_timeAvg_add {f g : ℝ → ℝ} {L M : ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : Tendsto (fun T => timeAvg f T) atTop (𝓝 L))
    (h' : Tendsto (fun T => timeAvg g T) atTop (𝓝 M)) :
    Tendsto (fun T => timeAvg (fun t => f t + g t) T) atTop (𝓝 (L + M)) := by
  have e : (fun T => timeAvg (fun t => f t + g t) T) =ᶠ[atTop] fun T => timeAvg f T + timeAvg g T := by
    filter_upwards [eventually_ge_atTop 1] with T hT
    exact TimeLineHull.timeAvg_add f g T (hf.intervalIntegrable 0 T) (hg.intervalIntegrable 0 T)
  rw [tendsto_congr' e]
  exact h.add h'

lemma cos_sq_eq (x : ℝ) : Real.cos x ^ 2 = 1 / 2 + Real.cos (2 * x) / 2 := by
  nlinarith [Real.cos_two_mul x, Real.sin_sq_add_cos_sq x]

/-- The average of `cos (w t)²` for `w ≠ 0` is `1 / 2`. -/
lemma tendsto_timeAvg_cos_mul_sq (w : ℝ) (hw : w ≠ 0) :
    Tendsto (fun T => timeAvg (fun t => Real.cos (w * t) ^ 2) T) atTop (𝓝 (1 / 2)) := by
  rw [show (fun t : ℝ => Real.cos (w * t) ^ 2) =
      fun t => 1 / 2 + (1 / 2) * Real.cos ((2 * w) * t) from by
        funext t
        rw [cos_sq_eq]
        ring]
  exact tendsto_timeAvg_add (f := fun _ : ℝ => 1 / 2) continuous_const (by fun_prop)
    (tendsto_timeAvg_const _) (tendsto_timeAvg_const_mul
      (tendsto_timeAvg_cos_mul_ne _ (mul_ne_zero two_ne_zero hw)))

/-- The average of `cos (A t)² cos (B t)` vanishes when no combination of the frequencies is `0`. -/
lemma tendsto_timeAvg_cos_sq_mul_cos (A B : ℝ) (hA : A ≠ 0) (h₁ : 2 * A + B ≠ 0) (h₂ : 2 * A - B ≠ 0) :
    Tendsto (fun T => timeAvg (fun t => Real.cos (A * t) ^ 2 * Real.cos (B * t)) T) atTop (𝓝 0) := by
  rw [show (fun t : ℝ => Real.cos (A * t) ^ 2 * Real.cos (B * t)) =
      fun t => (1 / 2) * Real.cos (B * t) + (1 / 2) * (Real.cos ((2 * A) * t) * Real.cos (B * t)) from
        by funext t; rw [cos_sq_eq]; ring]
  rw [show (𝓝 ((1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) * 0)) = 𝓝 (0 : ℝ) by norm_num]
  exact tendsto_timeAvg_add (by fun_prop) (by fun_prop)
    (tendsto_timeAvg_const_mul (tendsto_timeAvg_cos_mul_ne _ hA))
    (tendsto_timeAvg_const_mul (tendsto_timeAvg_cos_mul_cos_ne _ _ h₁ h₂))

/-- The average of `cos (A t)² cos (B t)²` is `1 / 4` when no combination of the frequencies
is `0`. -/
lemma tendsto_timeAvg_cos_sq_mul_cos_sq (A B : ℝ) (hA : A ≠ 0) (hB : B ≠ 0)
    (h₁ : 2 * A + 2 * B ≠ 0) (h₂ : 2 * A - 2 * B ≠ 0) :
    Tendsto (fun T => timeAvg (fun t => Real.cos (A * t) ^ 2 * Real.cos (B * t) ^ 2) T) atTop
      (𝓝 (1 / 4)) := by
  rw [show (fun t : ℝ => Real.cos (A * t) ^ 2 * Real.cos (B * t) ^ 2) =
      fun t => 1 / 4 + ((1 / 4) * Real.cos ((2 * A) * t) +
        ((1 / 4) * Real.cos ((2 * B) * t) + (1 / 4) * (Real.cos ((2 * A) * t) * Real.cos ((2 * B) * t)))) from
        by funext t; rw [cos_sq_eq (A * t), cos_sq_eq (B * t)]; ring]
  have hprod := tendsto_timeAvg_cos_mul_cos_ne (2 * A) (2 * B) h₁ h₂
  have hlast : Tendsto (fun T => timeAvg (fun t => (1 / 4) * Real.cos ((2 * A) * t) +
        ((1 / 4) * Real.cos ((2 * B) * t) +
          (1 / 4) * (Real.cos ((2 * A) * t) * Real.cos ((2 * B) * t)))) T) atTop (𝓝 0) := by
    rw [show (𝓝 ((1 / 4 : ℝ) * 0 + ((1 / 4 : ℝ) * 0 + (1 / 4 : ℝ) * 0)) = 𝓝 (0 : ℝ) by norm_num]
    exact tendsto_timeAvg_add (by fun_prop) (by fun_prop)
      (tendsto_timeAvg_const_mul (tendsto_timeAvg_cos_mul_ne _ (mul_ne_zero two_ne_zero hA)))
      (tendsto_timeAvg_add (by fun_prop) (by fun_prop)
        (tendsto_timeAvg_const_mul (tendsto_timeAvg_cos_mul_ne _ (mul_ne_zero two_ne_zero hB)))
        (tendsto_timeAvg_const_mul hprod))
  have h := tendsto_timeAvg_add (f := fun _ : ℝ => 1 / 4) continuous_const (by fun_prop)
    (tendsto_timeAvg_const _) hlast
  rw [show 1 / 4 + (0:ℝ) = 1 / 4 by ring] at h
  exact h

/-! ## The late difference -/

/-- The squared difference of two cosines, in terms of the sum and difference of their angles. -/
lemma cos_sub_cos_sq (x y : ℝ) : (Real.cos x - Real.cos y) ^ 2 =
    1 + Real.cos (x + y) * Real.cos (x - y) - Real.cos (x + y) - Real.cos (x - y) := by
  have h1 := Real.two_mul_cos_mul_cos x y
  have h2 := Real.two_mul_cos_mul_cos (x + y) (x - y)
  rw [show x + y + (x - y) = 2 * x from by ring, show x + y - (x - y) = 2 * y from by ring] at h2
  have hx := Real.cos_two_mul x
  have hy := Real.cos_two_mul y
  have e1 : Real.cos x * Real.cos y = (Real.cos (x + y) + Real.cos (x - y)) / 2 := by linarith
  have e2 : Real.cos (x + y) * Real.cos (x - y) = (Real.cos (2 * x) + Real.cos (2 * y)) / 2 := by
    linarith
  have e3 : Real.cos x * Real.cos x = (1 + Real.cos (2 * x)) / 2 := by linarith
  have e4 : Real.cos y * Real.cos y = (1 + Real.cos (2 * y)) / 2 := by linarith
  linear_combination e3 + e4 - 2 * e1 - e2

/-- The squared difference of one changed clock, in terms of the frequencies `2a + ε` and `ε`. -/
lemma clockDifference_sq_eq (a ε t : ℝ) : clockDifference a ε t ^ 2 =
    1 + Real.cos ((2 * a + ε) * t) * Real.cos (ε * t) - Real.cos ((2 * a + ε) * t) - Real.cos (ε * t) := by
  have h := cos_sub_cos_sq (a * t) ((a + ε) * t)
  rw [show a * t + (a + ε) * t = (2 * a + ε) * t from by ring,
    show a * t - (a + ε) * t = ε * t from by ring] at h
  exact h

/-- **THEOREM**. The long-time average of the squared difference of one changed clock, without
hypotheses: `1 − [2a + ε = 0] − [ε = 0] + ([2a = 0] + [2(a + ε) = 0]) / 2`. -/
theorem late_difference_general (a ε : ℝ) :
    Tendsto (fun T => timeAvg (fun t => clockDifference a ε t ^ 2) T) atTop
      (𝓝 (1 + ((if 2 * (a + ε) = 0 then (1 : ℝ) else 0) + (if 2 * a = 0 then 1 else 0)) / 2 -
        (if 2 * a + ε = 0 then 1 else 0) - (if ε = 0 then 1 else 0))) := by
  have e : (fun t : ℝ => clockDifference a ε t ^ 2) =
      fun t => (1 + Real.cos ((2 * a + ε) * t) * Real.cos (ε * t)) +
        (-(1 : ℝ) * Real.cos ((2 * a + ε) * t) + -(1 : ℝ) * Real.cos (ε * t)) := by
    funext t
    rw [clockDifference_sq_eq]
    ring
  rw [e]
  have hprod : Tendsto (fun T => timeAvg (fun t => Real.cos ((2 * a + ε) * t) * Real.cos (ε * t)) T)
      atTop (𝓝 (((if 2 * (a + ε) = 0 then (1 : ℝ) else 0) + (if 2 * a = 0 then 1 else 0)) / 2)) := by
    have h := tendsto_timeAvg_cos_mul_cos (2 * a + ε) ε
    rw [show 2 * a + ε + ε = 2 * (a + ε) from by ring, show 2 * a + ε - ε = 2 * a from by ring] at h
    exact h
  have h1 := tendsto_timeAvg_add (f := fun _ : ℝ => (1 : ℝ)) continuous_const (by fun_prop)
    (tendsto_timeAvg_const _) hprod
  have h2 := tendsto_timeAvg_const_mul (tendsto_timeAvg_cos_mul (2 * a + ε))
  have h3 := tendsto_timeAvg_const_mul (tendsto_timeAvg_cos_mul ε)
  exact tendsto_timeAvg_add (by fun_prop) (by fun_prop) h1 (tendsto_timeAvg_add (by fun_prop)
    (by fun_prop) h2 h3)

/-- **THEOREM**. For `a ≠ 0`, `a + ε ≠ 0` and `a ≠ -(a + ε)`, the long-time average of
`(cos (a t) − cos ((a + ε) t))²` is `1` if `ε ≠ 0` and `0` if `ε = 0`. -/
theorem late_difference (a ε : ℝ) (ha : a ≠ 0) (hb : a + ε ≠ 0) (hc : 2 * a + ε ≠ 0) :
    Tendsto (fun T => timeAvg (fun t => (Real.cos (a * t) - Real.cos ((a + ε) * t)) ^ 2) T) atTop
      (𝓝 (if ε = 0 then 0 else 1)) := by
  have h2a : (2 : ℝ) * a ≠ 0 := mul_ne_zero two_ne_zero ha
  have h2b : (2 : ℝ) * (a + ε) ≠ 0 := mul_ne_zero two_ne_zero hb
  have h := late_difference_general a ε
  unfold clockDifference at h
  by_cases hε : ε = 0
  · rw [if_pos hε]
    rw [if_pos hε, if_neg hc, if_neg h2a, if_neg h2b] at h
    norm_num at h
    exact h
  · rw [if_neg hε]
    rw [if_neg hε, if_neg hc, if_neg h2a, if_neg h2b] at h
    norm_num at h
    exact h

/-- **THEOREM**. For every nonzero change of the rate, however small, the two histories end up
with long-time mean square difference `1`: the difference of two independent clocks. -/
theorem late_difference_of_ne_zero (a ε : ℝ) (ha : a ≠ 0) (hb : a + ε ≠ 0) (hc : 2 * a + ε ≠ 0)
    (hε : ε ≠ 0) :
    Tendsto (fun T => timeAvg (fun t => (Real.cos (a * t) - Real.cos ((a + ε) * t)) ^ 2) T) atTop
      (𝓝 1) := by
  rw [← (if_neg hε : (if ε = 0 then (0:ℝ) else 1) = 1)]
  exact late_difference a ε ha hb hc

/-- **THEOREM**. The degenerate case `a = -(a + ε)` with `a ≠ 0`: the two cosines coincide and
the squared difference is `0` at every time. -/
theorem late_difference_degenerate (a ε : ℝ) (ha : 2 * a + ε = 0) (t : ℝ) :
    Real.cos (a * t) - Real.cos ((a + ε) * t) = 0 := by
  have h : a + ε = -a := by linarith
  rw [h, Real.cos_neg, sub_self]

/-- **THEOREM**. The long-run outcome is not a continuous function of the size of the cause: at
`ε = 0` it is `0`, and at every `ε ≠ 0` near `0` it is `1`. -/
theorem late_difference_discontinuous (a : ℝ) (ha : a ≠ 0) :
    ¬ ContinuousAt (fun ε : ℝ => limUnder atTop
      (fun T => timeAvg (fun t => (Real.cos (a * t) - Real.cos ((a + ε) * t)) ^ 2) T)) 0 := by
  intro hcont
  have heq : (fun ε : ℝ => limUnder atTop
      (fun T => timeAvg (fun t => (Real.cos (a * t) - Real.cos ((a + ε) * t)) ^ 2) T)) =ᶠ[𝓝 0]
      fun ε => if ε = 0 then (0:ℝ) else 1 := by
    filter_upwards [Metric.ball_zero_mem (abs_pos.mpr ha)] with ε hε
    rw [Metric.mem_ball, dist_zero_right] at hε
    rw [(late_difference a ε ha (by
        intro h0
        rw [eq_neg_iff_add_eq_zero.mp h0, abs_neg] at hε
        exact absurd hε (lt_irrefl _)) (by
        intro h0
        have h2 := abs_mul (2 : ℝ) a
        rw [abs_of_pos two_pos, eq_neg_iff_add_eq_zero.mp h0, abs_neg] at h2
        linarith)).limUnder_eq]
  have h1 : Tendsto (fun ε => if ε = 0 then (0:ℝ) else 1) (𝓝[≠] 0) (𝓝 1) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      rw [if_neg hε])
  have h0 : Tendsto (fun ε => if ε = 0 then (0:ℝ) else 1) (𝓝[≠] 0) (𝓝 0) := by
    have := (hcont.congr' heq).tendsto.mono_left inf_le_left
    convert this using 1
  exact one_ne_zero (tendsto_nhds_unique h1 h0)

/-! ## Times -/

/-- The average over a time interval shifted by `s`, in terms of averages from `0`. -/
lemma timeAvg_shift (f : ℝ → ℝ) (hf : Continuous f) (s T : ℝ) :
    timeAvg (fun t => f (t + s)) T =
      (T⁻¹ * (T + s)) • timeAvg f (T + s) - (T⁻¹ * s) • timeAvg f s := by
  simp only [timeAvg]
  rw [intervalIntegral.integral_comp_add_right,
    ← intervalIntegral.integral_interval_sub_left (hf.intervalIntegrable 0 (T + s))
      (hf.intervalIntegrable 0 s), ← smul_sub, smul_smul, smul_smul]

/-- A shifted average has the same limit as the unshifted one. -/
lemma tendsto_timeAvg_shift {f : ℝ → ℝ} (hf : Continuous f) {L : ℝ}
    (h : Tendsto (fun T => timeAvg f T) atTop (𝓝 L)) (s : ℝ) :
    Tendsto (fun T => timeAvg (fun t => f (t + s)) T) atTop (𝓝 L) := by
  have e : (fun T => timeAvg (fun t => f (t + s)) T) =ᶠ[atTop] fun T =>
      ((T + s) / T) * timeAvg f (T + s) - (s / T) * timeAvg f s := by
    filter_upwards [eventually_gt_atTop 0] with T hT
    rw [timeAvg_shift f hf s T, smul_eq_mul, smul_eq_mul, div_eq_mul_inv]
    ring
  rw [tendsto_congr' e]
  have hratio : Tendsto (fun T => ((T + s) / T)) atTop (𝓝 1) := by
    have hr := (tendsto_const_nhds (x := s)).mul tendsto_inv_atTop_zero
    have : Tendsto (fun T => (1 : ℝ) + s * T⁻¹) atTop (𝓝 (1 + 0)) :=
      (tendsto_const_nhds (x := (1:ℝ))).add hr
    convert this using 1 <;> field_simp
  have h1 : Tendsto (fun T => ((T + s) / T) * timeAvg f (T + s)) atTop (𝓝 L) := by
    have hs := h.comp (tendsto_id.add_const s)
    have := hratio.mul hs
    convert this using 1 <;> norm_num
  have h2 : Tendsto (fun T => (s / T) * timeAvg f s) atTop (𝓝 0) := by
    have hr := (tendsto_const_nhds (x := s)).mul tendsto_inv_atTop_zero
    have : Tendsto (fun T => s * T⁻¹ * timeAvg f s) atTop (𝓝 (0 * timeAvg f s)) :=
      hr.mul tendsto_const_nhds
    convert this using 1 <;> simp [div_eq_mul_inv]
  convert h1.sub h2 using 1 <;> norm_num

/-- A positive integral over `[0, T]` gives a point of `[0, T]` with a positive value. -/
lemma exists_pos_of_integral_pos {f : ℝ → ℝ} {T : ℝ} (hT : 0 < T) (hc : Continuous f)
    (h : 0 < ∫ t in (0:ℝ)..T, f t) : ∃ t : ℝ, 0 ≤ t ∧ t ≤ T ∧ 0 < f t := by
  by_contra hcon
  push_neg at hcon
  have hle : ∫ t in (0:ℝ)..T, f t ≤ 0 := by
    have hnn := intervalIntegral.integral_nonneg hT.le fun u hu =>
      neg_nonneg.mpr (sub_nonpos.mpr (hcon u hu.1 hu.2))
    rw [← intervalIntegral.integral_neg] at hnn
    linarith
  exact absurd (lt_of_le_of_lt hle h) (not_lt_zero _)

/-- A continuous reading with a positive long-time average takes a positive value at some time
after every `T₀`. -/
lemma exists_ge_of_tendsto_timeAvg_pos {f : ℝ → ℝ} (hf : Continuous f) {L : ℝ} (hL : 0 < L)
    (h : Tendsto (fun T => timeAvg f T) atTop (𝓝 L)) (T₀ : ℝ) :
    ∃ t : ℝ, T₀ ≤ t ∧ 0 < f t := by
  obtain ⟨T, hT⟩ := eventually_atTop.2
    ((tendsto_timeAvg_shift hf h T₀).eventually_const_lt (by linarith)).and (eventually_ge_atTop 1)
  have hT1 : (0:ℝ) < max T 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hpos : 0 < timeAvg (fun t => f (t + T₀)) (max T 1) := (hT _ (le_max_left _ _)).1
  rw [timeAvg, smul_pos_iff (inv_pos.mpr hT1)] at hpos
  obtain ⟨t, ht0, ht1, htp⟩ := exists_pos_of_integral_pos hT1 (hf.comp (continuous_id.add_const T₀)) hpos
  exact ⟨t + T₀, by linarith, htp⟩

/-! ## The decorrelation time -/

/-- **DEFINITION**. The moments of one cosine of an independent phase: `1`, `0`, `1 / 2` for the
powers `0`, `1`, `2`. -/
def cosMean (i : ℕ) : ℝ := if i = 0 then 1 else if i = 2 then 1 / 2 else 0

/-- **DEFINITION**. The coefficients of the square of `1 + x y − x − y = (1 − x) (1 − y)`. -/
def sqCoeff : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 1, 0 => -2
  | 2, 0 => 1
  | 0, 1 => -2
  | 1, 1 => 4
  | 2, 1 => -2
  | 0, 2 => 1
  | 1, 2 => -2
  | 2, 2 => 1
  | _, _ => 0

lemma sum_Icc_two (g : ℕ → ℝ) : ∑ i ∈ Finset.Icc 0 2, g i = g 0 + g 1 + g 2 := by
  rw [show (Finset.Icc (0 : ℕ) 2) = {0, 1, 2} from Finset.ext fun x => by simp; omega]
  simp

/-- The factors of a product commute under the average. -/
lemma tendsto_timeAvg_mul_comm {f g : ℝ → ℝ} {L : ℝ}
    (h : Tendsto (fun T => timeAvg (fun t => f t * g t) T) atTop (𝓝 L)) :
    Tendsto (fun T => timeAvg (fun t => g t * f t) T) atTop (𝓝 L) :=
  h.congr' (by
    filter_upwards [] with T
    exact congrArg (fun u => timeAvg u T) (funext fun t => mul_comm _ _))

/-- The average of a monomial `cos (w₁ t) ^ i cos (w₂ t) ^ j` of degree at most `2` in each
factor, when no integer combination of the two frequencies that can occur vanishes. -/
lemma tendsto_timeAvg_cos_pow_mul_cos_pow (w₁ w₂ : ℝ) (h₁ : w₁ ≠ 0) (h₂ : w₂ ≠ 0)
    (hs : w₁ + w₂ ≠ 0) (hd : w₁ - w₂ ≠ 0)
    (hs2 : 2 * w₁ + w₂ ≠ 0) (hd2 : 2 * w₁ - w₂ ≠ 0)
    (hs3 : 2 * w₂ + w₁ ≠ 0) (hd3 : 2 * w₂ - w₁ ≠ 0)
    {i j : ℕ} (hi : i ≤ 2) (hj : j ≤ 2) :
    Tendsto (fun T => timeAvg (fun t => Real.cos (w₁ * t) ^ i * Real.cos (w₂ * t) ^ j) T) atTop
      (𝓝 (cosMean i * cosMean j)) := by
  interval_cases i
  interval_cases j
  · simp only [pow_zero, mul_one]
    simpa [cosMean] using tendsto_timeAvg_const 1
  · simp only [pow_zero, pow_one, one_mul, mul_one]
    simpa [cosMean] using tendsto_timeAvg_cos_mul_ne w₂ h₂
  · simp only [pow_zero, one_mul]
    simpa [cosMean] using tendsto_timeAvg_cos_mul_sq w₂ h₂
  · simp only [pow_zero, pow_one, mul_one, one_mul]
    simpa [cosMean] using tendsto_timeAvg_cos_mul_ne w₁ h₁
  · simp only [pow_one]
    simpa [cosMean] using tendsto_timeAvg_cos_mul_cos_ne w₁ w₂ hs hd
  · simp only [pow_one]
    exact tendsto_timeAvg_mul_comm (tendsto_timeAvg_cos_sq_mul_cos w₂ w₁ h₂ hs3 hd3)
  · simp only [pow_zero, mul_one]
    simpa [cosMean] using tendsto_timeAvg_cos_mul_sq w₁ h₁
  · simp only [pow_one]
    simpa [cosMean] using tendsto_timeAvg_cos_sq_mul_cos w₁ w₂ h₁ hs2 hd2
  · simpa [cosMean] using tendsto_timeAvg_cos_sq_mul_cos_sq w₁ w₂ h₁ h₂
      (by rwa [← mul_add]) (by rwa [← mul_sub])

/-- The fourth moment of the single-clock difference: `9 / 4` for independent clocks. -/
lemma tendsto_timeAvg_diff_sq_pow_two (w₁ w₂ : ℝ) (h₁ : w₁ ≠ 0) (h₂ : w₂ ≠ 0)
    (hs : w₁ + w₂ ≠ 0) (hd : w₁ - w₂ ≠ 0)
    (hs2 : 2 * w₁ + w₂ ≠ 0) (hd2 : 2 * w₁ - w₂ ≠ 0)
    (hs3 : 2 * w₂ + w₁ ≠ 0) (hd3 : 2 * w₂ - w₁ ≠ 0) :
    Tendsto (fun T => timeAvg (fun t => (1 + Real.cos (w₁ * t) * Real.cos (w₂ * t) -
        Real.cos (w₁ * t) - Real.cos (w₂ * t)) ^ 2) T) atTop (𝓝 (9 / 4)) := by
  rw [show (fun t : ℝ => (1 + Real.cos (w₁ * t) * Real.cos (w₂ * t) -
        Real.cos (w₁ * t) - Real.cos (w₂ * t)) ^ 2) =
      fun t => ∑ i ∈ Finset.Icc 0 2, ∑ j ∈ Finset.Icc 0 2,
        sqCoeff i j * (Real.cos (w₁ * t) ^ i * Real.cos (w₂ * t) ^ j) from by
        funext t
        rw [sum_Icc_two, sum_Icc_two (fun j => sqCoeff 0 j * _)]
        simp only [sqCoeff]
        ring]
  have key : ∀ i ∈ Finset.Icc 0 2, ∀ j ∈ Finset.Icc 0 2, Tendsto (fun T => timeAvg (fun t =>
        sqCoeff i j * (Real.cos (w₁ * t) ^ i * Real.cos (w₂ * t) ^ j)) T) atTop
      (𝓝 (sqCoeff i j * (cosMean i * cosMean j))) := by
    intro i hi j hj
    exact tendsto_timeAvg_const_mul (tendsto_timeAvg_cos_pow_mul_cos_pow w₁ w₂ h₁ h₂ hs hd hs2 hd2
      hs3 hd3 (Finset.mem_Icc.mp hi).2 (Finset.mem_Icc.mp hj).2)
  have hsum := tendsto_timeAvg_sum (Finset.Icc 0 2)
    (fun i t => ∑ j ∈ Finset.Icc 0 2, sqCoeff i j * (Real.cos (w₁ * t) ^ i * Real.cos (w₂ * t) ^ j))
    (fun i => ∑ j ∈ Finset.Icc 0 2, sqCoeff i j * (cosMean i * cosMean j))
    (fun i hi => by fun_prop)
    (fun i hi => tendsto_timeAvg_sum _ _ _ (fun j hj => by fun_prop) (fun j hj => key i hi j hj))
  rw [show (∑ i ∈ Finset.Icc 0 2, ∑ j ∈ Finset.Icc 0 2, sqCoeff i j * (cosMean i * cosMean j)) = 9 / 4 from by
        rw [sum_Icc_two, sum_Icc_two (fun j => sqCoeff 0 j * _), sum_Icc_two (fun j => sqCoeff 1 j * _),
          sum_Icc_two (fun j => sqCoeff 2 j * _)]
        simp only [sqCoeff, cosMean]
        norm_num] at hsum
  exact hsum

/-- **THEOREM**. A cause of size `ε` cannot show before order `1 / |ε|`: the two readings differ
by at most `|ε| |t|` at time `t`. -/
theorem early_times_agree (a ε t : ℝ) : |clockDifference a ε t| ≤ |ε| * |t| := by
  unfold clockDifference
  rw [← Real.abs_cos_sub_cos_le (a * t) ((a + ε) * t), show a * t - (a + ε) * t = -(ε * t) from by
    ring, abs_neg, abs_mul]

/-- **THEOREM**. For every `T₀`, every change small enough makes no difference of size `1` on
`[0, T₀]`: the time at which a cause shows is unbounded as `ε → 0`. -/
theorem decorrelation_time_unbounded (a T₀ : ℝ) :
    ∀ᶠ ε in 𝓝[≠] 0, ∀ t ∈ Set.Icc 0 T₀, |clockDifference a ε t| < 1 := by
  have hpos : (0:ℝ) < |T₀| + 1 := by positivity
  filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr (by positivity)) (by positivity)] with ε hε
  rw [Set.mem_Ioo] at hε
  intro t ht
  obtain ⟨ht0, ht1⟩ := Set.mem_Icc.mp ht
  rw [Set.mem_Ioo] at hε
  calc |clockDifference a ε t| ≤ |ε| * |t| := early_times_agree a ε t
    _ ≤ |ε| * |T₀| := by
        gcongr
        rw [abs_le]
        constructor <;> linarith [abs_nonneg T₀, le_abs_self T₀]
    _ < 1 / (|T₀| + 1) * (|T₀| + 1) :=
        (mul_lt_mul_right hpos).mpr (lt_of_lt_of_le hε.2 (le_abs_self T₀))
    _ = 1 := by field_simp

/-- **THEOREM**. If `a` and `a + ε` are independent over `ℚ`, then after every `T₀` there is a time
at which the two readings differ by at least `1`. -/
theorem decorrelation_time (a ε : ℝ)
    (hindep : ∀ m n : ℤ, (m : ℝ) * a + (n : ℝ) * (a + ε) = 0 → m = 0 ∧ n = 0) (T₀ : ℝ) :
    ∃ t : ℝ, T₀ ≤ t ∧ 1 ≤ |clockDifference a ε t| := by
  have key (m n : ℤ) (hm : m ≠ 0) : (m : ℝ) * a + (n : ℝ) * (a + ε) ≠ 0 :=
    fun h => hm ((hindep m n h).1)
  have ha : a ≠ 0 := fun h => key 1 0 one_ne_zero (by linear_combination h)
  have hab : a + ε ≠ 0 := fun h => key 0 1 one_ne_zero (by linear_combination h)
  have h₁ : 2 * a + ε ≠ 0 := fun h => key 1 1 one_ne_zero (by linear_combination h)
  have h₂ : ε ≠ 0 := fun h => key (-1) 1 (by decide) (by linear_combination h)
  have hs : 2 * a + ε + ε ≠ 0 := fun h => hab (by linarith)
  have hd : 2 * a + ε - ε ≠ 0 := fun h => ha (by linarith)
  have hs2 : 2 * (2 * a + ε) + ε ≠ 0 := fun h => key 1 3 one_ne_zero (by linear_combination h)
  have hd2 : 2 * (2 * a + ε) - ε ≠ 0 := fun h => key 3 1 one_ne_zero (by linear_combination h)
  have hs3 : 2 * ε + (2 * a + ε) ≠ 0 := fun h => key (-1) 3 (by decide) (by linear_combination h)
  have hd3 : 2 * ε - (2 * a + ε) ≠ 0 := fun h => key (-2) 1 (by decide) (by linear_combination h)
  have hfour := tendsto_timeAvg_diff_sq_pow_two (2 * a + ε) ε h₁ h₂ hs hd hs2 hd2 hs3 hd3
  have hF : Tendsto (fun T => timeAvg (fun t => clockDifference a ε t ^ 4 - (1 : ℝ)) T) atTop
      (𝓝 (5 / 4)) := by
    have e : (fun T => timeAvg (fun t => clockDifference a ε t ^ 4 - (1 : ℝ)) T) =ᶠ[atTop] fun T =>
        timeAvg (fun t => (1 + Real.cos ((2 * a + ε) * t) * Real.cos (ε * t) -
          Real.cos ((2 * a + ε) * t) - Real.cos (ε * t)) ^ 2) T - 1 := by
      filter_upwards [eventually_ge_atTop 1] with T hT
      have hpt : (fun t : ℝ => clockDifference a ε t ^ 4 - (1 : ℝ)) =
          (fun t => (1 + Real.cos ((2 * a + ε) * t) * Real.cos (ε * t) -
          Real.cos ((2 * a + ε) * t) - Real.cos (ε * t)) ^ 2) + fun _ : ℝ => -(1 : ℝ) := by
        funext t
        have hsq := clockDifference_sq_eq a ε t
        have h4 : clockDifference a ε t ^ 4 = clockDifference a ε t ^ 2 ^ 2 := by ring
        rw [h4, hsq]
        ring
      rw [hpt, TimeLineHull.timeAvg_add _ _ T (by fun_prop) continuous_const.intervalIntegrable,
        TimeLineHull.timeAvg_const (by linarith) _]
      ring
    rw [tendsto_congr' e]
    have hsub := hfour.sub (tendsto_const_nhds (x := (1 : ℝ)))
    convert hsub using 1 <;> norm_num
  obtain ⟨t, ht0, htp⟩ := exists_ge_of_tendsto_timeAvg_pos (by fun_prop) (by norm_num) hF T₀
  refine ⟨t, ht0, ?_⟩
  by_contra hcon
  push_neg at hcon
  have h4 : clockDifference a ε t ^ 4 < 1 := by
    have h := pow_lt_one (abs_nonneg _) hcon (by norm_num : (1 : ℕ) ≤ 4)
    rwa [← abs_pow, abs_of_nonneg (sq_nonneg (clockDifference a ε t ^ 2))] at h
  linarith

/-! ## Opposite phases -/

/-- At a time where the phase change `ε t` is an odd multiple of `π` and `a t` is an integer
multiple of `π`, the two phases are opposite and the readings differ by `2`. -/
lemma opposite_phase_time (a ε t : ℝ) (m : ℤ) (k n : ℕ)
    (hka : a * ((2 * k + 1 : ℕ) : ℝ) = (m : ℝ) * ε)
    (het : ε * t = (((2 * k + 1) * (2 * n + 1) : ℕ) : ℝ) * Real.pi) :
    Real.cos ((a + ε) * t) = -Real.cos (a * t) ∧ |clockDifference a ε t| = 2 ∧
      ∃ N : ℤ, (a + ε) * t - a * t = (2 * N + 1) * Real.pi := by
  have hkc : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h1 : a * t * ((2 * k + 1 : ℕ) : ℝ) =
      (((m * (2 * n + 1) : ℤ)) : ℝ) * Real.pi * ((2 * k + 1 : ℕ) : ℝ) := by
    calc a * t * ((2 * k + 1 : ℕ) : ℝ) = (a * ((2 * k + 1 : ℕ) : ℝ)) * t := by ring
      _ = (m : ℝ) * ε * t := by rw [hka]; ring
      _ = (m : ℝ) * ((((2 * k + 1) * (2 * n + 1) : ℕ) : ℝ) * Real.pi) := by rw [het]; ring
      _ = ((m * (2 * n + 1) : ℤ) : ℝ) * Real.pi * ((2 * k + 1 : ℕ) : ℝ) := by push_cast; ring
  have hat : a * t = ((m * (2 * n + 1) : ℤ) : ℝ) * Real.pi := by
    apply (mul_right_cancel₀ hkc)
    rw [h1]
    ring
  have hsign : (-1 : ℝ) ^ ((2 * k + 1) * (2 * n + 1) : ℕ) = -1 := by
    rw [show (2 * k + 1) * (2 * n + 1) = 2 * (k + n + 2 * k * n) + 1 by ring, pow_succ, pow_mul,
      neg_one_sq, one_pow, mul_one]
  have hcos : Real.cos ((a + ε) * t) = -Real.cos (a * t) := by
    rw [show (a + ε) * t = a * t + (((2 * k + 1) * (2 * n + 1) : ℕ) : ℝ) * Real.pi by rw [← het]; ring,
      ← nsmul_eq_mul, Real.cos_add_nat_mul_pi, hsign]
    ring
  have hsq : Real.cos (a * t) ^ 2 = 1 := by
    rw [hat, Real.cos_int_mul_pi, ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  have habs : |Real.cos (a * t)| = 1 := by
    rcases sq_eq_one_iff.mp (by rw [← sq_abs]; exact hsq) with h | h
    · rw [h]; norm_num
    · rw [h]; norm_num
  refine ⟨hcos, ?_, ⟨(k + n + 2 * k * n : ℤ), ?_⟩⟩
  · unfold clockDifference
    rw [hcos, ← mul_neg, sub_neg_eq_add, ← two_mul, abs_mul, abs_of_pos two_pos, habs, mul_one]
  · push_cast
    rw [show (2 : ℝ) * ((k + n + 2 * k * n : ℕ) : ℝ) + 1 = ((2 * k + 1) * (2 * n + 1) : ℕ) by
        push_cast; ring]
    have : (a + ε) * t - a * t = ε * t := by ring
    rw [this, het]
    ring

/-- **THEOREM**. If `a (2k + 1) = m ε` (`a / ε` is rational with an odd denominator in lowest
terms), then at `t = (2k + 1) π / |ε|` the phase difference is `π` up to sign and the readings
differ by `2`. -/
lemma opposite_phase_time_abs (a ε t : ℝ) (m : ℤ) (k n : ℕ)
    (hka : a * ((2 * k + 1 : ℕ) : ℝ) = (m : ℝ) * ε)
    (het : |ε| * t = (((2 * k + 1) * (2 * n + 1) : ℕ) : ℝ) * Real.pi) :
    ∃ N : ℤ, (a + ε) * t - a * t = (2 * N + 1) * Real.pi ∧ |clockDifference a ε t| = 2 := by
  by_cases hε : 0 < ε
  · have habs : |ε| = ε := abs_of_pos hε
    rw [habs] at het
    obtain ⟨hcos, hab, ⟨N, hN⟩⟩ := opposite_phase_time a ε t m k n hka het
    exact ⟨N, hN, hab⟩
  · have hn : ε < 0 := lt_of_le_of_ne (not_lt.mp hε) (abs_pos_iff.mp (by
      intro h0
      rw [h0] at het
      positivity)).ne'
    have habs : |ε| = -ε := abs_of_neg hn
    rw [habs] at het
    have hka' : (-a) * ((2 * k + 1 : ℕ) : ℝ) = (-m : ℤ) * (-ε) := by
      have h1 : (a : ℝ) * ((2 * k + 1 : ℕ) : ℝ) = -((-m : ℤ)) * (-ε) := by
        rw [neg_mul]
        rw [← hka, neg_mul]
      rw [neg_mul]
      exact h1
    have het' : (-ε) * t = (((2 * k + 1) * (2 * n + 1) : ℕ) : ℝ) * Real.pi := by
      rw [← neg_mul, ← habs]
      exact het
    obtain ⟨hcos, hab, ⟨N, hN⟩⟩ := opposite_phase_time (-a) (-ε) t (-m) k n hka' het'
    have hdiff : clockDifference (-a) (-ε) t = clockDifference a ε t := by
      unfold clockDifference
      rw [Real.cos_neg]
      push_cast
      ring
    refine ⟨-N - 1, ?_, ?_⟩
    · have h1 : (a + ε) * t = -((-a + -ε) * t) := by ring
      have h2 : a * t = -((-a) * t) := by ring
      rw [h1, h2, hN]
      push_cast
      ring
    · rw [← hdiff]
      exact hab

/-- **THEOREM**. The phase difference `ε t` reaches `π` (up to sign) at `t = π / |ε|`; when
`a (2k + 1) = m ε`, the two phases are opposite at `t = (2k + 1) π / |ε|` and the readings differ
by `2`. -/
theorem opposite_phase_first_time (a ε : ℝ) (m : ℤ) (k : ℕ) (he : ε ≠ 0)
    (hka : a * ((2 * k + 1 : ℕ) : ℝ) = (m : ℝ) * ε) :
    |ε * (Real.pi / |ε|)| = Real.pi ∧
      ∃ N : ℤ, (a + ε) * ((2 * k + 1 : ℕ) * Real.pi / |ε|) -
          a * ((2 * k + 1 : ℕ) * Real.pi / |ε|) = (2 * N + 1) * Real.pi ∧
        |clockDifference a ε ((2 * k + 1 : ℕ) * Real.pi / |ε|)| = 2 := by
  have habs0 : (0:ℝ) < |ε| := abs_pos.mpr he
  have hpi : |ε| * (((2 * k + 1 : ℕ) : ℝ) * Real.pi / |ε|) =
      (((2 * k + 1) * (2 * 0 + 1) : ℕ) : ℝ) * Real.pi := by
    rw [mul_div_cancel₀ _ habs0.ne']
    push_cast
    ring
  obtain ⟨N, hN, hab⟩ := opposite_phase_time_abs a ε _ m k 0 hka hpi
  refine ⟨?_, N, ?_, ?_⟩
  · rw [abs_mul, abs_div, abs_of_pos Real.pi_pos, div_mul_cancel₀ _ habs0.ne']
  · exact hN
  · exact hab

/-- **DEFINITION**. The first time at which the difference of the readings has size `1`. -/
def firstFullTime (a ε : ℝ) : ℝ := sInf {t : ℝ | 0 ≤ t ∧ 1 ≤ |clockDifference a ε t|}

/-- **THEOREM**. Under the hypothesis of `opposite_phase_first_time`, the first full-size time is
of order `1 / |ε|`: it is at least `1 / |ε|` and at most `(2k + 1) π / |ε|`. -/
theorem decorrelation_time_bounds (a ε : ℝ) (m : ℤ) (k : ℕ) (he : ε ≠ 0)
    (hka : a * ((2 * k + 1 : ℕ) : ℝ) = (m : ℝ) * ε) :
    1 / |ε| ≤ firstFullTime a ε ∧ firstFullTime a ε ≤ (2 * k + 1 : ℕ) * Real.pi / |ε| := by
  have habs0 : (0:ℝ) < |ε| := abs_pos.mpr he
  obtain ⟨_, N, hN, hab⟩ := opposite_phase_first_time a ε m k he hka
  have htnonneg : (0:ℝ) ≤ (2 * k + 1 : ℕ) * Real.pi / |ε| :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) Real.pi_pos.le) habs0.le
  refine ⟨Real.le_sInf ⟨_, htnonneg, by rw [← hab]; norm_num⟩ ?_,
    Real.sInf_le ⟨htnonneg, by rw [← hab]; norm_num⟩⟩
  · intro t ht
    obtain ⟨ht0, ht1⟩ := ht
    have hle : 1 ≤ |ε| * |t| := le_trans ht1 (early_times_agree a ε t)
    rw [abs_of_nonneg ht0] at hle
    have hε1 : |ε| ≤ 1 := by nlinarith [sq_nonneg |ε|, sq_nonneg ε, abs_nonneg ε]
    rw [le_div_iff₀ habs0]
    linarith

/-- **THEOREM**. If `a (2k + 1) = m ε`, then after every `T₀` there is a time at which the two
phases are opposite (their difference is an odd multiple of `π`) and the readings differ by `2`. -/
theorem decorrelation_time_opposite (a ε : ℝ) (m : ℤ) (k : ℕ) (he : ε ≠ 0)
    (hka : a * ((2 * k + 1 : ℕ) : ℝ) = (m : ℝ) * ε) (T₀ : ℝ) :
    ∃ t : ℝ, T₀ ≤ t ∧ ∃ N : ℤ, (a + ε) * t - a * t = (2 * N + 1) * Real.pi ∧
      |clockDifference a ε t| = 2 := by
  have habs0 : (0:ℝ) < |ε| := abs_pos.mpr he
  have hk : (0:ℝ) < (2 * k + 1 : ℕ) := by positivity
  obtain ⟨j, hj⟩ := exists_nat_ge (max 0 (T₀ * |ε| / ((2 * k + 1 : ℕ) * Real.pi)))
  have hj0 : (0:ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have hjt : T₀ * |ε| / ((2 * k + 1 : ℕ) * Real.pi) ≤ (j : ℝ) := le_trans (le_max_right _ _) hj
  refine ⟨((2 * k + 1) * (2 * j + 1) : ℕ) * Real.pi / |ε|, ?_, ?_⟩
  · rw [le_div_iff₀ habs0, ← abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) Real.pi_pos.le)]
    have h1 : T₀ * |ε| = (T₀ * |ε| / ((2 * k + 1 : ℕ) * Real.pi)) * ((2 * k + 1 : ℕ) * Real.pi) := by
      field_simp
    have h2 : (j : ℝ) * ((2 * k + 1 : ℕ) * Real.pi) ≤
        ((2 * j + 1 : ℕ) : ℝ) * ((2 * k + 1 : ℕ) * Real.pi) :=
      mul_le_mul_of_nonneg_right (by push_cast; linarith) (by positivity)
    rw [h1]
    push_cast
    linarith
  · exact opposite_phase_time_abs a ε _ m k j hka (by
      rw [mul_div_cancel₀ _ habs0.ne']
      push_cast
      ring)

/-! ## The prime reading -/

/-- **DEFINITION**. The prime reading with the clock `q` changed by `ε`. -/
def primeReadingShifted (P q : ℕ) (ε : ℝ) (t : ℝ) : ℝ :=
  ∑ p ∈ primeClocks P, Real.cos (t * (if p = q then Real.log p + ε else Real.log p))

/-- The difference of the two readings is the difference of the changed clock alone. -/
theorem prime_reading_sub_shifted (P q : ℕ) (ε : ℝ) (hq : q ∈ primeClocks P) (t : ℝ) :
    primeReading P t - primeReadingShifted P q ε t =
      Real.cos (t * Real.log q) - Real.cos (t * (Real.log q + ε)) := by
  rw [primeReading, primeReadingShifted, ← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem q hq]
  · simp
  · intro b _ hb
    simp [hb]

/-- **THEOREM**. -/
theorem prime_reading_sensitive (P q : ℕ) (hq : q ∈ primeClocks P) (ε : ℝ)
    (hε : ε ≠ 0) (h₁ : ε ≠ -Real.log q) (h₂ : ε ≠ -2 * Real.log q) :
    Tendsto (fun T => timeAvg (fun t => (primeReading P t - primeReadingShifted P q ε t) ^ 2) T)
      atTop (𝓝 1) := by
  have hlog : Real.log q ≠ 0 := Nat.Prime.log_ne_zero (primeClocks_prime P q hq)
  rw [show (fun t : ℝ => (primeReading P t - primeReadingShifted P q ε t) ^ 2) =
      fun t => (Real.cos (Real.log q * t) - Real.cos ((Real.log q + ε) * t)) ^ 2 from by
        funext t
        rw [prime_reading_sub_shifted P q ε hq t, mul_comm t (Real.log q),
          mul_comm t (Real.log q + ε)]]
  exact late_difference_of_ne_zero (Real.log q) ε hlog (fun h => h₁ (eq_neg_of_add_eq_zero_right h))
    (fun h => h₂ (eq_neg_of_add_eq_zero_right h)) hε

#print axioms late_difference_general
#print axioms late_difference
#print axioms late_difference_of_ne_zero
#print axioms late_difference_degenerate
#print axioms late_difference_discontinuous
#print axioms early_times_agree
#print axioms decorrelation_time_unbounded
#print axioms decorrelation_time
#print axioms opposite_phase_first_time
#print axioms decorrelation_time_bounds
#print axioms decorrelation_time_opposite
#print axioms prime_reading_sub_shifted
#print axioms prime_reading_sensitive

end
