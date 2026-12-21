import Mathlib.Analysis.SpecialFunctions.Arsinh
import Unification.RegistrationCoreHorizon
import Unification.Unruh

/-!
# Moving clocks as counts: velocity, light, acceleration

Flat `1+1` spacetime with `c = 1`. Every clock here is a `RegistrationCore.TickCount`: a system
that registers once per `τ₀` of its proper time, its count labelled by the coordinate `t` of some
inertial frame. The label is a label. What a clock registers between two events is its count, and
that does not depend on which frame supplies the label (`inertialCount_frame`,
`inertialCount_elapsed_eq_interval`, `segmentTicks_boost`).

**THEOREMS.**
* `inertialCount`: a clock at velocity `v` registers `t √(1 − v²) / τ₀` ticks by label `t`.
  `inertial_shares`: any two massive inertial clocks share a clock, at ratio
  `√(1 − v₁²) / √(1 − v₂²)`.
* Frames. `inertialCount_frame`: relabel the same worldline by a frame boosted by `u`; there the
  clock moves at `(v − u) / (1 − u v)`, and its count between any two of its events is unchanged.
  `inertialCount_elapsed_eq_interval`: that count is `√(Δt² − Δx²) / τ₀`, and
  `interval_boost` shows the interval is the same in every frame. `reciprocal_dilation`: compared
  by the labels of either clock's rest frame, the other registers fewer ticks per label; both
  statements hold and neither is the frame-free comparison, which is between common events.
* Twin. `twin_reverse_triangle`: between two events, a broken timelike worldline registers at
  most what the unbroken one does, strictly less unless the two legs are parallel.
  `twin_roundTrip`: a piecewise-inertial round trip registers strictly fewer ticks than the clock
  that stayed, whenever any leg of positive length moves.
* Light. `properRate_tendsto_zero`: ticks per label go to zero as `v → 1`. `lightlike_ends`: a
  lightlike worldline's count is constant. `light_no_shared_clock`, `light_no_global_clock`: it
  shares a clock with no massive clock, and no clock is shared by a family containing both.
  `photon_change_without_ticks`: along it the position changes while the count does not.
* Acceleration. `rindlerCount`: a clock of proper acceleration `a` registers
  `arsinh(a t) / (a τ₀)` by inertial label `t`; `rindlerCount_own` checks it is `τ / τ₀` in its
  own proper time. `rindler_no_shared_clock`: although both counts are unending, it shares a
  clock with no inertial clock (`rindler_inertial_no_common_clock`).
* Rindler horizon. `rindler_receives_iff`: a ray from an inertial emitter at `x_e < 1/a`
  reaches the accelerated clock exactly when emitted at `t_e < x_e`. `latestReading_eq`: the
  latest reading a receiver gets is then `min τ τh / τ₀`, which is `Horizon.outsideRecord`.
  `rindler_two_clocks`: the emitter's own count and the accelerated clock's record of it are the
  pair of `Horizon.horizon_two_clocks`, with the cut-off derived from light rays.
* Unruh. `unruh_tickDuration`: the thermal tick `ħβ` at the Unruh temperature `ħ a / 2π` lasts
  `2π / a`. `unruhCount_own`: such a clock registers once per `2π` of rapidity, for every `a` and
  `ħ`.

**READINGS** (interpretation, not theorems). A photon registers nothing: it is change without
time. An accelerated clock and an inertial one each keep an unending count, yet their counts fall
into different classes of `sharedClock_equivalence`: many clocks without any count ending.
-/

namespace Unification.RegistrationCore.Kinematics

open Real Set Filter
open scoped Topology
open TickCount

/-! ## Velocity -/

/-- Ticks per unit label of a clock moving at velocity `v`, per tick of proper time:
`√(1 − v²)`. -/
noncomputable def properRate (v : ℝ) : ℝ := √(1 - v ^ 2)

theorem properRate_nonneg (v : ℝ) : 0 ≤ properRate v := Real.sqrt_nonneg _

theorem one_sub_sq_pos {v : ℝ} (hv : |v| < 1) : 0 < 1 - v ^ 2 := by
  have := (sq_lt_one_iff_abs_lt_one v).2 hv
  linarith

theorem properRate_pos {v : ℝ} (hv : |v| < 1) : 0 < properRate v :=
  Real.sqrt_pos.2 (one_sub_sq_pos hv)

theorem properRate_sq {v : ℝ} (hv : |v| ≤ 1) : properRate v ^ 2 = 1 - v ^ 2 := by
  have h : v ^ 2 ≤ 1 := by
    have := sq_le_one_iff_abs_le_one v
    exact this.2 hv
  exact Real.sq_sqrt (by linarith)

theorem properRate_le_one (v : ℝ) : properRate v ≤ 1 :=
  Real.sqrt_le_one.2 (by nlinarith [sq_nonneg v])

theorem properRate_lt_one {v : ℝ} (hv : v ≠ 0) : properRate v < 1 := by
  have h : 0 < v ^ 2 := by positivity
  rw [properRate, Real.sqrt_lt' one_pos]
  linarith

theorem properRate_zero : properRate 0 = 1 := by simp [properRate]

theorem properRate_eq_zero {v : ℝ} (hv : |v| = 1) : properRate v = 0 := by
  have h : v ^ 2 = 1 := by rw [← sq_abs, hv, one_pow]
  simp [properRate, h]

theorem properRate_neg (v : ℝ) : properRate (-v) = properRate v := by simp [properRate]

/-- The count of a clock moving at constant velocity `v`, ticking once per `τ₀` of its proper
time, labelled by the coordinate `t` of a rest frame. -/
noncomputable def inertialCount (v τ₀ : ℝ) (hτ₀ : 0 < τ₀) : TickCount ℝ :=
  ⟨fun t => t * properRate v / τ₀, fun _ _ h =>
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h (properRate_nonneg v)) hτ₀.le⟩

variable {τ₀ : ℝ} (hτ₀ : 0 < τ₀)

theorem inertialCount_elapsed (v p q : ℝ) :
    (inertialCount v τ₀ hτ₀).elapsed p q = (q - p) * properRate v / τ₀ := by
  simp only [elapsed, inertialCount]; ring

/-- **THEOREM**. Any two massive inertial clocks share a clock: the count of the clock at `v₁`
advances `√(1 − v₁²) / √(1 − v₂²)` times as fast as the count of the clock at `v₂`, over every
stretch of the label. -/
theorem inertial_shares {v₁ v₂ : ℝ} (hv₁ : |v₁| < 1) (hv₂ : |v₂| < 1) :
    (inertialCount v₂ τ₀ hτ₀).Shares (inertialCount v₁ τ₀ hτ₀)
      (properRate v₁ / properRate v₂) (properRate v₁ / properRate v₂) := by
  have h₁ := properRate_pos hv₁
  have h₂ := properRate_pos hv₂
  refine ⟨div_pos h₁ h₂, div_pos h₁ h₂, fun p q _ => ?_⟩
  have h : properRate v₁ / properRate v₂ * (inertialCount v₂ τ₀ hτ₀).elapsed p q =
      (inertialCount v₁ τ₀ hτ₀).elapsed p q := by
    rw [inertialCount_elapsed, inertialCount_elapsed]
    field_simp
  exact ⟨h.le, h.ge⟩

/-- **THEOREM**. A massive inertial count is unending. -/
theorem inertialCount_unending {v : ℝ} (hv : |v| < 1) : (inertialCount v τ₀ hτ₀).Unending := by
  intro K
  have hp := properRate_pos hv
  refine ⟨(K + 1) * τ₀ / properRate v, ?_⟩
  change K < (K + 1) * τ₀ / properRate v * properRate v / τ₀
  rw [div_mul_cancel₀ _ hp.ne', mul_div_cancel_right₀ _ hτ₀.ne']
  linarith

/-! ## Frames -/

/-- The time coordinate of the event `(t, x)` in the frame moving at velocity `u`. -/
noncomputable def boostT (u t x : ℝ) : ℝ := (t - u * x) / properRate u

/-- The space coordinate of the event `(t, x)` in the frame moving at velocity `u`. -/
noncomputable def boostX (u t x : ℝ) : ℝ := (x - u * t) / properRate u

/-- The velocity in the frame moving at `u` of a clock moving at `v`. -/
noncomputable def relVel (u v : ℝ) : ℝ := (v - u) / (1 - u * v)

/-- The squared interval between two events. -/
def interval (t₁ x₁ t₂ x₂ : ℝ) : ℝ := (t₂ - t₁) ^ 2 - (x₂ - x₁) ^ 2

theorem one_sub_mul_pos {u v : ℝ} (hu : |u| < 1) (hv : |v| < 1) : 0 < 1 - u * v := by
  have : |u * v| < 1 := by
    rw [abs_mul]
    nlinarith [abs_nonneg u, abs_nonneg v]
  have := (abs_lt.1 this).2
  linarith

/-- **THEOREM**. The interval between two events is the same in every frame. -/
theorem interval_boost {u : ℝ} (hu : |u| < 1) (t₁ x₁ t₂ x₂ : ℝ) :
    interval (boostT u t₁ x₁) (boostX u t₁ x₁) (boostT u t₂ x₂) (boostX u t₂ x₂) =
      interval t₁ x₁ t₂ x₂ := by
  have hp := (properRate_pos hu).ne'
  have hsq := properRate_sq hu.le
  simp only [interval, boostT, boostX]
  field_simp
  rw [hsq]
  ring

theorem one_sub_relVel_sq {u v : ℝ} (hu : |u| < 1) (hv : |v| < 1) :
    1 - relVel u v ^ 2 = (1 - u ^ 2) * (1 - v ^ 2) / (1 - u * v) ^ 2 := by
  have h := (one_sub_mul_pos hu hv).ne'
  simp only [relVel]
  rw [div_pow, one_sub_div (pow_ne_zero 2 h)]
  congr 1
  ring

theorem properRate_relVel {u v : ℝ} (hu : |u| < 1) (hv : |v| < 1) :
    properRate (relVel u v) = properRate u * properRate v / (1 - u * v) := by
  have h := one_sub_mul_pos hu hv
  rw [properRate, one_sub_relVel_sq hu hv, Real.sqrt_div' _ (sq_nonneg _),
    Real.sqrt_mul (one_sub_sq_pos hu).le, Real.sqrt_sq h.le]
  rfl

theorem abs_relVel_lt_one {u v : ℝ} (hu : |u| < 1) (hv : |v| < 1) : |relVel u v| < 1 := by
  have h : 0 < 1 - relVel u v ^ 2 := by
    rw [one_sub_relVel_sq hu hv]
    have := one_sub_mul_pos hu hv
    exact div_pos (mul_pos (one_sub_sq_pos hu) (one_sub_sq_pos hv)) (by positivity)
  exact (sq_lt_one_iff_abs_lt_one _).1 (by linarith)

/-- **THEOREM**. In the frame moving at `u`, the worldline `x = x₀ + v t` moves at
`relVel u v`. -/
theorem boost_worldline {u v : ℝ} (hu : |u| < 1) (hv : |v| < 1) (x₀ t₁ t₂ : ℝ) :
    boostX u t₂ (x₀ + v * t₂) - boostX u t₁ (x₀ + v * t₁) =
      relVel u v * (boostT u t₂ (x₀ + v * t₂) - boostT u t₁ (x₀ + v * t₁)) := by
  have hp := (properRate_pos hu).ne'
  have h := (one_sub_mul_pos hu hv).ne'
  simp only [boostX, boostT, relVel]
  rw [div_sub_div_same, div_sub_div_same, mul_div_assoc']
  congr 1
  rw [div_mul_eq_mul_div, eq_div_iff h]
  ring

/-- **THEOREM** (the count between two events does not depend on the frame). Take the clock on
the worldline `x = x₀ + v t` and two of its events, at labels `t₁` and `t₂`. Relabel by the frame
moving at `u`, where the clock moves at `relVel u v`: the clock's count between the two events is
the same number. -/
theorem inertialCount_frame {u v : ℝ} (hu : |u| < 1) (hv : |v| < 1) (x₀ t₁ t₂ : ℝ) :
    (inertialCount (relVel u v) τ₀ hτ₀).elapsed (boostT u t₁ (x₀ + v * t₁))
        (boostT u t₂ (x₀ + v * t₂)) =
      (inertialCount v τ₀ hτ₀).elapsed t₁ t₂ := by
  have hp := (properRate_pos hu).ne'
  have h := (one_sub_mul_pos hu hv).ne'
  rw [inertialCount_elapsed, inertialCount_elapsed, properRate_relVel hu hv]
  simp only [boostT]
  field_simp
  ring

/-- **THEOREM**. Between two of its events, an inertial clock registers `√(interval) / τ₀`. -/
theorem inertialCount_elapsed_eq_interval {v : ℝ} (hv : |v| ≤ 1) (x₀ : ℝ) {t₁ t₂ : ℝ}
    (h : t₁ ≤ t₂) :
    (inertialCount v τ₀ hτ₀).elapsed t₁ t₂ =
      √(interval t₁ (x₀ + v * t₁) t₂ (x₀ + v * t₂)) / τ₀ := by
  rw [inertialCount_elapsed]
  have hi : interval t₁ (x₀ + v * t₁) t₂ (x₀ + v * t₂) = ((t₂ - t₁) * properRate v) ^ 2 := by
    rw [mul_pow, properRate_sq hv]
    simp only [interval]
    ring
  rw [hi, Real.sqrt_sq (mul_nonneg (sub_nonneg.2 h) (properRate_nonneg v))]

/-- The ticks a clock registers along a straight segment between two events. -/
noncomputable def segmentTicks (τ₀ t₁ x₁ t₂ x₂ : ℝ) : ℝ := √(interval t₁ x₁ t₂ x₂) / τ₀

/-- **THEOREM**. The ticks along a segment are the same in every frame. -/
theorem segmentTicks_boost {u : ℝ} (hu : |u| < 1) (t₁ x₁ t₂ x₂ : ℝ) :
    segmentTicks τ₀ (boostT u t₁ x₁) (boostX u t₁ x₁) (boostT u t₂ x₂) (boostX u t₂ x₂) =
      segmentTicks τ₀ t₁ x₁ t₂ x₂ := by
  simp only [segmentTicks, interval_boost hu]

/-- **THEOREM** (each clock is slow in the other's labels). Label by the rest frame of a clock
at rest: the clock at `v` advances `√(1 − v²)` times as fast. Label by the rest frame of the clock
at `v`, where the first clock moves at `relVel v 0 = −v`: the first advances `√(1 − v²)` times as
fast as the second. A rate per label compares labels. What two clocks register between common
events is `segmentTicks`, which no frame changes. -/
theorem reciprocal_dilation {v : ℝ} (hv : |v| < 1) :
    (inertialCount 0 τ₀ hτ₀).Shares (inertialCount v τ₀ hτ₀) (properRate v) (properRate v) ∧
      relVel v 0 = -v ∧
      (inertialCount 0 τ₀ hτ₀).Shares (inertialCount (relVel v 0) τ₀ hτ₀)
        (properRate v) (properRate v) := by
  have h0 : |(0 : ℝ)| < 1 := by simp
  have hrel : relVel v 0 = -v := by simp [relVel]
  have h1 := inertial_shares hτ₀ hv h0
  rw [properRate_zero, div_one] at h1
  have hneg : |-v| < 1 := by rwa [abs_neg]
  have h2 := inertial_shares hτ₀ hneg h0
  rw [properRate_zero, div_one, properRate_neg] at h2
  exact ⟨h1, hrel, hrel ▸ h2⟩

/-! ## The twin -/

/-- **THEOREM** (reverse triangle inequality). Two future-directed causal legs `(A, X)` and
`(B, Y)` (`|X| ≤ A`, `|Y| ≤ B`) register together at most what the single leg `(A + B, X + Y)`
between the same two events registers, and strictly less unless the legs are parallel
(`A Y = B X`). -/
theorem twin_reverse_triangle {A X B Y : ℝ} (hX : |X| ≤ A) (hY : |Y| ≤ B) :
    √(A ^ 2 - X ^ 2) + √(B ^ 2 - Y ^ 2) ≤ √((A + B) ^ 2 - (X + Y) ^ 2) ∧
      (A * Y ≠ B * X →
        √(A ^ 2 - X ^ 2) + √(B ^ 2 - Y ^ 2) < √((A + B) ^ 2 - (X + Y) ^ 2)) := by
  obtain ⟨hX1, hX2⟩ := abs_le.1 hX
  obtain ⟨hY1, hY2⟩ := abs_le.1 hY
  have hp : 0 ≤ A ^ 2 - X ^ 2 := by nlinarith
  have hq : 0 ≤ B ^ 2 - Y ^ 2 := by nlinarith
  have hm : 0 ≤ A * B - X * Y := by
    have h1 : X * Y ≤ |X| * |Y| := by rw [← abs_mul]; exact le_abs_self _
    have h2 : |X| * |Y| ≤ A * B := mul_le_mul hX hY (abs_nonneg _) ((abs_nonneg _).trans hX)
    linarith
  have hid : (A * B - X * Y) ^ 2 - (A ^ 2 - X ^ 2) * (B ^ 2 - Y ^ 2) = (A * Y - B * X) ^ 2 := by
    ring
  have hsum : (A + B) ^ 2 - (X + Y) ^ 2 =
      (A ^ 2 - X ^ 2) + (B ^ 2 - Y ^ 2) + 2 * (A * B - X * Y) := by ring
  have hsqp := Real.sq_sqrt hp
  have hsqq := Real.sq_sqrt hq
  have hs0 := Real.sqrt_nonneg (A ^ 2 - X ^ 2)
  have ht0 := Real.sqrt_nonneg (B ^ 2 - Y ^ 2)
  have hprod : √(A ^ 2 - X ^ 2) * √(B ^ 2 - Y ^ 2) = √((A ^ 2 - X ^ 2) * (B ^ 2 - Y ^ 2)) :=
    (Real.sqrt_mul hp _).symm
  have hle : √((A ^ 2 - X ^ 2) * (B ^ 2 - Y ^ 2)) ≤ A * B - X * Y := by
    rw [Real.sqrt_le_left hm]
    nlinarith [sq_nonneg (A * Y - B * X)]
  constructor
  · rw [Real.le_sqrt (add_nonneg hs0 ht0) (by nlinarith)]
    nlinarith
  · intro hne
    have hpos : 0 < (A * Y - B * X) ^ 2 := by
      have : A * Y - B * X ≠ 0 := sub_ne_zero.2 hne
      positivity
    have hlt : √((A ^ 2 - X ^ 2) * (B ^ 2 - Y ^ 2)) < A * B - X * Y := by
      have hm' : 0 < A * B - X * Y := by
        rcases hm.lt_or_eq with h | h
        · exact h
        · exfalso
          have h0 : (A * B - X * Y) ^ 2 = 0 := by rw [← h]; ring
          nlinarith [mul_nonneg hp hq]
      rw [Real.sqrt_lt' hm']
      nlinarith
    rw [Real.lt_sqrt (add_nonneg hs0 ht0)]
    nlinarith

/-- A piecewise-inertial journey labelled by the stay-at-home clock's frame: leg `i` lasts `dt i`
of label at velocity `v i`, and the legs return to the start. -/
structure RoundTrip (n : ℕ) where
  /-- Label length of each leg. -/
  dt : ℕ → ℝ
  /-- Velocity on each leg. -/
  v : ℕ → ℝ
  dt_nonneg : ∀ i ∈ Finset.range n, 0 ≤ dt i
  subluminal : ∀ i ∈ Finset.range n, |v i| < 1
  /-- The journey ends where it began: same two events as the clock that stayed. -/
  returns : ∑ i ∈ Finset.range n, v i * dt i = 0

/-- The traveller's count: the sum over legs of its inertial count on each leg. -/
noncomputable def RoundTrip.travellerTicks {n : ℕ} (J : RoundTrip n) : ℝ :=
  ∑ i ∈ Finset.range n, (inertialCount (J.v i) τ₀ hτ₀).elapsed 0 (J.dt i)

/-- The count of the clock that stayed, between the same two events. -/
noncomputable def RoundTrip.homeTicks {n : ℕ} (J : RoundTrip n) : ℝ :=
  (inertialCount 0 τ₀ hτ₀).elapsed 0 (∑ i ∈ Finset.range n, J.dt i)

/-- **THEOREM** (the twin). The traveller registers no more than the clock that stayed, and
strictly fewer as soon as one leg of positive length moves. -/
theorem twin_roundTrip {n : ℕ} (J : RoundTrip n) :
    J.travellerTicks hτ₀ ≤ J.homeTicks hτ₀ ∧
      ((∃ i ∈ Finset.range n, 0 < J.dt i ∧ J.v i ≠ 0) →
        J.travellerTicks hτ₀ < J.homeTicks hτ₀) := by
  have hterm : ∀ i ∈ Finset.range n, (inertialCount (J.v i) τ₀ hτ₀).elapsed 0 (J.dt i) ≤
      J.dt i / τ₀ := by
    intro i hi
    rw [inertialCount_elapsed, sub_zero]
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (J.dt_nonneg i hi) (properRate_le_one _)) hτ₀.le
  have hhome : J.homeTicks hτ₀ = ∑ i ∈ Finset.range n, J.dt i / τ₀ := by
    rw [RoundTrip.homeTicks, inertialCount_elapsed, properRate_zero, sub_zero, mul_one,
      Finset.sum_div]
  refine ⟨?_, ?_⟩
  · rw [hhome]
    exact Finset.sum_le_sum hterm
  · rintro ⟨j, hj, hdt, hv⟩
    rw [hhome]
    refine Finset.sum_lt_sum hterm ⟨j, hj, ?_⟩
    rw [inertialCount_elapsed, sub_zero]
    exact div_lt_div_of_pos_right ((mul_lt_iff_lt_one_right hdt).2 (properRate_lt_one hv)) hτ₀

/-! ## Light -/

/-- **THEOREM**. As the velocity approaches the speed of light, the ticks per label go to
zero. -/
theorem properRate_tendsto_zero :
    Tendsto (fun v => properRate v / τ₀) (𝓝[<] 1) (𝓝 0) := by
  have hc : Continuous fun v : ℝ => properRate v / τ₀ := by
    unfold properRate
    fun_prop
  have h1 : properRate 1 / τ₀ = 0 := by simp [properRate]
  exact h1 ▸ (hc.tendsto 1).mono_left nhdsWithin_le_nhds

/-- **THEOREM**. A lightlike worldline's count is constant: it registers nothing. -/
theorem lightlike_count {v : ℝ} (hv : |v| = 1) (t : ℝ) : (inertialCount v τ₀ hτ₀).count t = 0 := by
  simp [inertialCount, properRate_eq_zero hv]

/-- **THEOREM**. A lightlike worldline's count ends. -/
theorem lightlike_ends {v : ℝ} (hv : |v| = 1) : (inertialCount v τ₀ hτ₀).Ends :=
  ⟨0, by rintro _ ⟨t, rfl⟩; exact (lightlike_count hτ₀ hv t).le⟩

/-- **THEOREM**. A lightlike worldline and any massive inertial clock share no clock. -/
theorem light_no_shared_clock {v w : ℝ} (hv : |v| < 1) (hw : |w| = 1) :
    ¬ (inertialCount v τ₀ hτ₀).SharedClock (inertialCount w τ₀ hτ₀) :=
  no_shared_clock (inertialCount_unending hτ₀ hv) (lightlike_ends hτ₀ hw)

/-- **THEOREM**. In any family of inertial worldlines containing a massive one and a lightlike
one, no clock is shared by all of them. -/
theorem light_no_global_clock {ι : Type*} (v : ι → ℝ) {i j : ι} (hi : |v i| < 1)
    (hj : |v j| = 1) :
    ¬ ∃ G : TickCount ℝ, ∀ k, G.SharedClock (inertialCount (v k) τ₀ hτ₀) :=
  no_global_clock (fun k => inertialCount (v k) τ₀ hτ₀) (inertialCount_unending hτ₀ hi)
    (lightlike_ends hτ₀ hj)

/-- **THEOREM**. Along the lightlike worldline `x = x₀ + v t`, `|v| = 1`, the position differs
between any two distinct labels while the count does not advance. -/
theorem photon_change_without_ticks {v : ℝ} (hv : |v| = 1) (x₀ : ℝ) {t₁ t₂ : ℝ} (h : t₁ ≠ t₂) :
    x₀ + v * t₁ ≠ x₀ + v * t₂ ∧ (inertialCount v τ₀ hτ₀).elapsed t₁ t₂ = 0 := by
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv
  refine ⟨fun he => h (mul_left_cancel₀ hv0 (add_left_cancel he)), ?_⟩
  simp [elapsed, lightlike_count hτ₀ hv]

/-! ## Acceleration -/

/-- Inertial time coordinate of the uniformly accelerated clock at its own proper time `τ`. -/
noncomputable def rindlerT (a τ : ℝ) : ℝ := sinh (a * τ) / a

/-- Inertial position of the uniformly accelerated clock at its own proper time `τ`. -/
noncomputable def rindlerX (a τ : ℝ) : ℝ := cosh (a * τ) / a

/-- The worldline has unit four-velocity: `(dt/dτ)² − (dx/dτ)² = cosh² − sinh² = 1`, so `τ` is
its proper time. -/
theorem rindler_four_velocity (a τ : ℝ) : cosh (a * τ) ^ 2 - sinh (a * τ) ^ 2 = 1 :=
  Real.cosh_sq_sub_sinh_sq _

/-- The count of a clock of proper acceleration `a > 0`, ticking once per `τ₀` of its proper
time, labelled by inertial time `t`. -/
noncomputable def rindlerCount (a : ℝ) (ha : 0 < a) (τ₀ : ℝ) (hτ₀ : 0 < τ₀) : TickCount ℝ :=
  ⟨fun t => Real.arsinh (a * t) / (a * τ₀), fun _ _ h =>
    div_le_div_of_nonneg_right (Real.arsinh_le_arsinh.2 (mul_le_mul_of_nonneg_left h ha.le))
      (mul_pos ha hτ₀).le⟩

variable {a : ℝ}

/-- **THEOREM**. At the event of its own proper time `τ`, the accelerated clock has registered
`τ / τ₀`. -/
theorem rindlerCount_own (ha : 0 < a) (τ : ℝ) : (rindlerCount a ha τ₀ hτ₀).count (rindlerT a τ) = τ / τ₀ := by
  simp only [rindlerCount, rindlerT]
  rw [mul_div_cancel₀ _ ha.ne', Real.arsinh_sinh]
  field_simp

/-- **THEOREM**. The accelerated clock's count is unending. -/
theorem rindlerCount_unending (ha : 0 < a) : (rindlerCount a ha τ₀ hτ₀).Unending := by
  intro K
  refine ⟨rindlerT a ((K + 1) * τ₀), ?_⟩
  rw [rindlerCount_own hτ₀ ha, mul_div_cancel_right₀ _ hτ₀.ne']
  linarith

theorem arsinh_le_log (x : ℝ) (hx : 0 ≤ x) : Real.arsinh x ≤ log (1 + 2 * x) := by
  have hs : √(1 + x ^ 2) ≤ 1 + x := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have h0 : 0 < x + √(1 + x ^ 2) := by
    have : 0 < √(1 + x ^ 2) := Real.sqrt_pos.2 (by positivity)
    linarith
  exact Real.log_le_log h0 (by linarith)

/-- **THEOREM**. An inertial clock at rest and an accelerated clock share no clock, although both
counts are unending: per stretch of label the accelerated count grows only logarithmically. -/
theorem rindler_no_shared_clock_rest (ha : 0 < a) :
    ¬ (inertialCount 0 τ₀ hτ₀).SharedClock (rindlerCount a ha τ₀ hτ₀) := by
  rintro ⟨c, C, hc, -, h⟩
  have hbound : ∀ x : ℝ, 0 ≤ x → c * x ≤ Real.arsinh x := by
    intro x hx
    have h1 := (h 0 (x / a) (div_nonneg hx ha.le)).1
    rw [inertialCount_elapsed, properRate_zero] at h1
    simp only [elapsed, rindlerCount, mul_zero, Real.arsinh_zero, zero_div, sub_zero,
      mul_one] at h1
    rw [mul_div_cancel₀ _ ha.ne'] at h1
    have h2 : c * (x / a / τ₀) * (a * τ₀) ≤ Real.arsinh x / (a * τ₀) * (a * τ₀) :=
      mul_le_mul_of_nonneg_right h1 (mul_pos ha hτ₀).le
    rw [div_mul_cancel₀ _ (mul_pos ha hτ₀).ne'] at h2
    have h3 : c * (x / a / τ₀) * (a * τ₀) = c * x := by field_simp
    linarith
  have hlo := Real.isLittleO_log_id_atTop.bound (show 0 < c / 4 by positivity)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hlo
  set x := max N 1
  have hx1 : 1 ≤ x := le_max_right _ _
  have hxN : N ≤ 1 + 2 * x := by have := le_max_left N 1; linarith
  have h1 := hN (1 + 2 * x) hxN
  rw [Real.norm_eq_abs, Real.norm_eq_abs, id, abs_of_pos (by linarith : (0 : ℝ) < 1 + 2 * x)]
    at h1
  have h2 := (le_abs_self _).trans h1
  have h3 := (hbound x (by linarith)).trans (arsinh_le_log x (by linarith))
  nlinarith

/-- **THEOREM**. A massive inertial clock at any velocity and an accelerated clock share no
clock. -/
theorem rindler_no_shared_clock (ha : 0 < a) {v : ℝ} (hv : |v| < 1) :
    ¬ (inertialCount v τ₀ hτ₀).SharedClock (rindlerCount a ha τ₀ hτ₀) := by
  intro h
  have h0 : |(0 : ℝ)| < 1 := by simp
  have h1 : (inertialCount 0 τ₀ hτ₀).SharedClock (inertialCount v τ₀ hτ₀) :=
    ⟨_, _, inertial_shares hτ₀ hv h0⟩
  exact rindler_no_shared_clock_rest hτ₀ ha (h1.trans h)

/-- **THEOREM** (many clocks without an ending count). The inertial and accelerated counts are
both unending, and no count shares a clock with both. -/
theorem rindler_inertial_no_common_clock (ha : 0 < a) {v : ℝ} (hv : |v| < 1) :
    (inertialCount v τ₀ hτ₀).Unending ∧ (rindlerCount a ha τ₀ hτ₀).Unending ∧
      ¬ ∃ G : TickCount ℝ, G.SharedClock (inertialCount v τ₀ hτ₀) ∧
        G.SharedClock (rindlerCount a ha τ₀ hτ₀) := by
  refine ⟨inertialCount_unending hτ₀ hv, rindlerCount_unending hτ₀ ha, ?_⟩
  rintro ⟨G, h1, h2⟩
  exact rindler_no_shared_clock hτ₀ ha hv (h1.symm.trans h2)

/-! ## The Rindler horizon -/

/-- A light ray sent in the `+x` direction from the event `(t_e, x_e)` reaches the accelerated
clock: some event of the clock, no earlier than the emission, lies on the ray `x − t = x_e − t_e`.
-/
def RindlerReceives (a xe te : ℝ) : Prop :=
  ∃ τ : ℝ, rindlerX a τ - rindlerT a τ = xe - te ∧ te ≤ rindlerT a τ

/-- An emitter at rest at `x_e < 1/a` is always strictly behind the accelerated clock, so the
`+x` ray is the only one that can reach it. -/
theorem emitter_behind (ha : 0 < a) {xe : ℝ} (hxe : xe < 1 / a) (τ : ℝ) : xe < rindlerX a τ := by
  have : 1 / a ≤ rindlerX a τ := by
    unfold rindlerX
    exact div_le_div_of_nonneg_right (Real.one_le_cosh _) ha.le
  linarith

/-- **THEOREM** (the Rindler horizon from light rays). A ray from an emitter at rest at
`x_e < 1/a` reaches the accelerated clock exactly when it is emitted at `t_e < x_e`, before the
emitter's worldline meets the null line `t = x`. -/
theorem rindler_receives_iff (ha : 0 < a) {xe : ℝ} (hxe : xe < 1 / a) (te : ℝ) :
    RindlerReceives a xe te ↔ te < xe := by
  have hdiff : ∀ τ, rindlerX a τ - rindlerT a τ = exp (-(a * τ)) / a := by
    intro τ
    simp only [rindlerX, rindlerT]
    rw [← sub_div, Real.cosh_sub_sinh]
  constructor
  · rintro ⟨τ, h, -⟩
    rw [hdiff] at h
    have : 0 < exp (-(a * τ)) / a := div_pos (Real.exp_pos _) ha
    linarith
  · intro h
    have hu : 0 < xe - te := by linarith
    refine ⟨-Real.log (a * (xe - te)) / a, ?_, ?_⟩
    · rw [hdiff, mul_div_cancel₀ _ ha.ne', neg_neg, Real.exp_log (mul_pos ha hu)]
      field_simp
    · have h1 := emitter_behind ha hxe (-Real.log (a * (xe - te)) / a)
      have h2 : rindlerX a (-Real.log (a * (xe - te)) / a) -
          rindlerT a (-Real.log (a * (xe - te)) / a) = xe - te := by
        rw [hdiff, mul_div_cancel₀ _ ha.ne', neg_neg, Real.exp_log (mul_pos ha hu)]
        field_simp
      linarith

/-! ## Records from rays -/

/-- The latest reading a receiver ever gets by label `τ`: the highest count `σ / τ₀` among the
ticks emitted at labels `σ ≤ τ` that reach it. -/
noncomputable def latestReading (τ₀ : ℝ) (Reg : ℝ → Prop) (τ : ℝ) : ℝ :=
  sSup ((fun σ => σ / τ₀) '' {σ | σ ≤ τ ∧ Reg σ})

/-- **THEOREM**. If a tick reaches the receiver exactly when emitted before `τh`, the latest
reading is `min τ τh / τ₀`: the record `Horizon.outsideRecord`. -/
theorem latestReading_eq {Reg : ℝ → Prop} {τh : ℝ} (hReg : ∀ σ, Reg σ ↔ σ < τh) (τ : ℝ) :
    latestReading τ₀ Reg τ = (Horizon.outsideRecord τ₀ hτ₀ τh).count τ := by
  change _ = min τ τh / τ₀
  unfold latestReading
  apply csSup_eq_of_forall_le_of_forall_lt_exists_gt
  · exact ⟨_, min τ τh - 1, ⟨by linarith [min_le_left τ τh],
      (hReg _).2 (by linarith [min_le_right τ τh])⟩, rfl⟩
  · rintro _ ⟨σ, ⟨h1, h2⟩, rfl⟩
    exact div_le_div_of_nonneg_right (le_min h1 ((hReg σ).1 h2).le) hτ₀.le
  · intro w hw
    have hw' : w * τ₀ < min τ τh := by rwa [lt_div_iff₀ hτ₀] at hw
    refine ⟨_, ⟨(w * τ₀ + min τ τh) / 2, ⟨?_, (hReg _).2 ?_⟩, rfl⟩, ?_⟩
    · linarith [min_le_left τ τh]
    · linarith [min_le_right τ τh]
    · rw [lt_div_iff₀ hτ₀]
      linarith

/-- **THEOREM** (the Rindler horizon as a pair of counts). An emitter at rest at `x_e < 1/a`
registers once per `τ₀` of its own time `t`. The accelerated clock's latest reading of it is
`Horizon.outsideRecord τ₀ x_e`, derived from light rays. So the emitter's count is unending, the
record ends at `x_e / τ₀`, they share no clock, and the emitter's count advances by any amount
while the record advances by a bounded amount. -/
theorem rindler_two_clocks (ha : 0 < a) {xe : ℝ} (hxe : xe < 1 / a) (p₀ : ℝ) :
    (fun τ => latestReading τ₀ (RindlerReceives a xe) τ) =
        (Horizon.outsideRecord τ₀ hτ₀ xe).count ∧
      (Horizon.insideCount τ₀ hτ₀).count = (inertialCount 0 τ₀ hτ₀).count ∧
      (Horizon.insideCount τ₀ hτ₀).Unending ∧ (Horizon.outsideRecord τ₀ hτ₀ xe).Ends ∧
      ¬ (Horizon.insideCount τ₀ hτ₀).SharedClock (Horizon.outsideRecord τ₀ hτ₀ xe) ∧
      ∃ M : ℝ, ∀ K : ℝ, ∃ p, p₀ ≤ p ∧ K ≤ (Horizon.insideCount τ₀ hτ₀).elapsed p₀ p ∧
        (Horizon.outsideRecord τ₀ hτ₀ xe).elapsed p₀ p ≤ M := by
  refine ⟨funext fun τ => latestReading_eq hτ₀ (rindler_receives_iff ha hxe) τ, ?_,
    Horizon.horizon_two_clocks hτ₀ xe p₀⟩
  funext t
  simp [Horizon.insideCount, thermalCount, inertialCount, properRate_zero]

/-! ## Unruh -/

/-- **THEOREM**. The thermal tick `ħβ` at the Unruh temperature `T_U = ħ a / 2π` (with `k_B = 1`,
`β = 1 / T_U`) lasts `2π / a`, whatever `ħ`. -/
theorem unruh_tickDuration (ha : 0 < a) {ħ : ℝ} (hħ : 0 < ħ) :
    ħ * (1 / Unruh.unruhTemperature ħ a) = 2 * π / a := by
  unfold Unruh.unruhTemperature
  field_simp

theorem unruh_tickDuration_pos (ha : 0 < a) {ħ : ℝ} (hħ : 0 < ħ) :
    0 < ħ * (1 / Unruh.unruhTemperature ħ a) := by
  rw [unruh_tickDuration ha hħ]
  positivity

/-- **THEOREM** (one tick per `2π` of rapidity). A uniformly accelerated clock whose tick is the
thermal tick at its Unruh temperature registers, by inertial label `t`, `arsinh(a t) / 2π`, and
`a τ / 2π` at its own proper time `τ`: one tick per `2π` of rapidity, for every acceleration and
every `ħ`. -/
theorem unruhCount_own (ha : 0 < a) {ħ : ℝ} (hħ : 0 < ħ) (t τ : ℝ) :
    (rindlerCount a ha _ (unruh_tickDuration_pos ha hħ)).count t = Real.arsinh (a * t) / (2 * π) ∧
      (rindlerCount a ha _ (unruh_tickDuration_pos ha hħ)).count (rindlerT a τ) =
        a * τ / (2 * π) := by
  constructor
  · simp only [rindlerCount]
    rw [unruh_tickDuration ha hħ, mul_div_cancel₀ _ ha.ne']
  · rw [rindlerCount_own, unruh_tickDuration ha hħ]
    field_simp

#print axioms inertial_shares
#print axioms inertialCount_unending
#print axioms interval_boost
#print axioms properRate_relVel
#print axioms boost_worldline
#print axioms inertialCount_frame
#print axioms inertialCount_elapsed_eq_interval
#print axioms segmentTicks_boost
#print axioms reciprocal_dilation
#print axioms twin_reverse_triangle
#print axioms twin_roundTrip
#print axioms properRate_tendsto_zero
#print axioms lightlike_ends
#print axioms light_no_shared_clock
#print axioms light_no_global_clock
#print axioms photon_change_without_ticks
#print axioms rindlerCount_own
#print axioms rindlerCount_unending
#print axioms rindler_no_shared_clock
#print axioms rindler_inertial_no_common_clock
#print axioms rindler_receives_iff
#print axioms latestReading_eq
#print axioms rindler_two_clocks
#print axioms unruhCount_own

end Unification.RegistrationCore.Kinematics
