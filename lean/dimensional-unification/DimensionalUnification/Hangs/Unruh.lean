import DimensionalUnification.Hangs.Einstein

/-!
# The temperature of a horizon

The core takes `T_U = ħκ/2π` as given. Here it follows from two statements about the vacuum near the horizon:

* its correlations depend on two events only through the interval between them. They are an analytic function of it except at
  time-like separation, and they grow without bound as the two come close to being light-like apart (`IsVacuum`), and
* "thermal along a flow" means the KMS condition (`IsThermal`): the correlations continue to imaginary times, and moving one
  event by the imaginary time `ħ/kT` exchanges the two.

`orbit` is the path of the boost that keeps its distance `ρ` from the horizon, with the boost's strength `κ`.

* `interval_orbit`: the interval between two of its points is `2ρ²(1 - cosh κ(s - t))`, which has the imaginary period `2π/κ`.
* `thermal_of_interval`: so correlations that are **any** such analytic function of the interval are thermal along the boost at
  `ħκ/2π`, whatever the function and whatever the distance.
* `temperature_unique`: the correlations of a vacuum are thermal along the boost at `ħκ/2π` and at no other temperature. Nothing
  is asked about the field, its mass or the dimension.
* `bath_unique`: the bath used in `Hangs/Einstein.lean` is the only one at which the vacuum is thermal.
-/

namespace DimensionalUnification.Unruh

open Complex Filter Topology

noncomputable section

/-- The point `(t, x) = ρ (sinh κs, cosh κs)` of the boost's path at distance `ρ` from the horizon. -/
def orbit (ρ κ s : ℝ) : ℝ × ℝ := (ρ * Real.sinh (κ * s), ρ * Real.cosh (κ * s))

/-- The interval between two events of the plane, `-(Δt)² + (Δx)²`. -/
def interval (a b : ℝ × ℝ) : ℝ := -(a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2

/-- The interval between two points of the path, as a function of the complex difference of their parameters. -/
def sep (ρ κ : ℝ) (z : ℂ) : ℂ := 2 * (ρ : ℂ) ^ 2 * (1 - cosh (κ * z))

theorem interval_orbit (ρ κ s t : ℝ) : ((interval (orbit ρ κ s) (orbit ρ κ t) : ℝ) : ℂ) = sep ρ κ ((s : ℂ) - t) := by
  have h : interval (orbit ρ κ s) (orbit ρ κ t) = 2 * ρ ^ 2 * (1 - Real.cosh (κ * (s - t))) := by
    simp only [interval, orbit]
    rw [mul_sub κ s t, Real.cosh_sub]
    linear_combination ρ ^ 2 * Real.cosh_sq_sub_sinh_sq (κ * s) + ρ ^ 2 * Real.cosh_sq_sub_sinh_sq (κ * t)
  rw [h, sep]
  push_cast
  ring

/-- **Thermal along a flow** (the KMS condition). `G z` is the correlation of two events whose parameters differ by `z`. It
continues to the strip `-b < Im z < 0`, and there the shift by `-ib` exchanges the two events. At temperature `kT` the width of
the strip is `b = ħ/kT`. -/
structure IsThermal (G : ℂ → ℂ) (b : ℝ) : Prop where
  pos : 0 < b
  continues : ∀ z : ℂ, -b < z.im → z.im < 0 → AnalyticAt ℂ G z
  exchange : ∀ z : ℂ, -b < z.im → z.im < 0 → G (-(b * I) - z) = G z

variable {ρ κ : ℝ}

theorem sep_period (hκ : κ ≠ 0) (z : ℂ) : sep ρ κ (-(((2 * Real.pi / κ : ℝ) : ℂ) * I) - z) = sep ρ κ z := by
  have hκ' : (κ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hκ
  have h : (κ : ℂ) * (-(((2 * Real.pi / κ : ℝ) : ℂ) * I) - z) = -(κ * z + 2 * Real.pi * I) := by
    push_cast
    field_simp
    ring
  rw [sep, sep, h, cosh_neg, cosh_periodic (κ * z)]

theorem sep_eq (ρ κ : ℝ) (z : ℂ) : sep ρ κ z =
    ((2 * ρ ^ 2 * (1 - Real.cosh (κ * z.re) * Real.cos (κ * z.im)) : ℝ) : ℂ) +
      ((-(2 * ρ ^ 2 * (Real.sinh (κ * z.re) * Real.sin (κ * z.im))) : ℝ) : ℂ) * I := by
  have h : (κ : ℂ) * z = ((κ * z.re : ℝ) : ℂ) + ((κ * z.im : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp
  rw [sep, h, cosh_add, cosh_mul_I, sinh_mul_I]
  push_cast
  ring

theorem sep_re (ρ κ : ℝ) (z : ℂ) : (sep ρ κ z).re = 2 * ρ ^ 2 * (1 - Real.cosh (κ * z.re) * Real.cos (κ * z.im)) := by
  rw [sep_eq, add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]

theorem sep_im (ρ κ : ℝ) (z : ℂ) : (sep ρ κ z).im = -(2 * ρ ^ 2 * (Real.sinh (κ * z.re) * Real.sin (κ * z.im))) := by
  rw [sep_eq, add_im, ofReal_im, im_ofReal_mul, I_im, mul_one, zero_add]

/-- Inside the strip the interval is never zero and never negative: no two events there are light-like or time-like apart. -/
theorem sep_mem_slitPlane (hρ : 0 < ρ) (hκ : 0 < κ) {z : ℂ} (h1 : -(2 * Real.pi / κ) < z.im) (h2 : z.im < 0) :
    sep ρ κ z ∈ slitPlane := by
  have hπ := Real.pi_pos
  have hy1 : -(2 * Real.pi) < κ * z.im := by
    have := mul_lt_mul_of_pos_left h1 hκ
    rwa [mul_neg, mul_div_cancel₀ _ hκ.ne'] at this
  have hy2 : κ * z.im < 0 := mul_neg_of_pos_of_neg hκ h2
  rw [mem_slitPlane_iff, sep_re, sep_im]
  by_cases him : Real.sinh (κ * z.re) * Real.sin (κ * z.im) = 0
  · left
    have hρ2 : 0 < 2 * ρ ^ 2 := by positivity
    refine mul_pos hρ2 (sub_pos.mpr ?_)
    rcases mul_eq_zero.mp him with h | h
    · -- the two events have the same real parameter
      rw [Real.sinh_eq_zero.mp h, Real.cosh_zero, one_mul]
      refine lt_of_le_of_ne (Real.cos_le_one _) fun hc => ?_
      obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).mp hc
      have hn1 : (n : ℝ) < 0 := by nlinarith
      have hn2 : (-1 : ℝ) < n := by nlinarith
      have h3 : n < 0 := by exact_mod_cast hn1
      have h4 : -1 < n := by exact_mod_cast hn2
      omega
    · -- half way across the strip
      obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp h
      have hn1 : (n : ℝ) < 0 := by nlinarith
      have hn2 : (-2 : ℝ) < n := by nlinarith
      have h3 : n < 0 := by exact_mod_cast hn1
      have h4 : -2 < n := by exact_mod_cast hn2
      obtain rfl : n = -1 := by omega
      have hc : Real.cos (κ * z.im) = -1 := by
        rw [← hn]; push_cast; rw [neg_one_mul, Real.cos_neg, Real.cos_pi]
      rw [hc]
      have := Real.cosh_pos (κ * z.re)
      linarith
  · right
    have hρ2 : (2 * ρ ^ 2 : ℝ) ≠ 0 := by positivity
    exact neg_ne_zero.mpr (mul_ne_zero hρ2 him)

theorem analytic_sep (ρ κ : ℝ) (z : ℂ) : AnalyticAt ℂ (sep ρ κ) z := by
  have h : Differentiable ℂ (sep ρ κ) := by
    unfold sep
    fun_prop
  exact h.analyticAt z

/-- **The vacuum is thermal along a boost.** Correlations that are a function `W` of the interval alone, analytic away from
time-like separations, satisfy the KMS condition along the boost of strength `κ` at every distance, with strip `2π/κ`: the
temperature is `ħκ/2π`. -/
theorem thermal_of_interval (hρ : 0 < ρ) (hκ : 0 < κ) {W : ℂ → ℂ} (hW : ∀ w ∈ slitPlane, AnalyticAt ℂ W w) :
    IsThermal (fun z => W (sep ρ κ z)) (2 * Real.pi / κ) where
  pos := div_pos (mul_pos two_pos Real.pi_pos) hκ
  continues z h1 h2 := (hW _ (sep_mem_slitPlane hρ hκ h1 h2)).comp (analytic_sep ρ κ z)
  exchange z _ _ := congrArg W (sep_period hκ.ne' z)

/-- **The correlations of a vacuum**, as a function `W` of the interval alone. They are analytic away from time-like separations, and
they grow without bound as two events come close to being light-like apart, from the space-like side. -/
structure IsVacuum (W : ℂ → ℂ) : Prop where
  analytic : ∀ w ∈ slitPlane, AnalyticAt ℂ W w
  singular : Tendsto (fun x : ℝ => ‖W x‖) (𝓝[>] 0) atTop

/-- For example `1/σ`, with `σ` the interval: a massless field in four dimensions. -/
theorem isVacuum_inv : IsVacuum fun w => w⁻¹ where
  analytic _ hw := analyticAt_inv (slitPlane_ne_zero hw)
  singular := tendsto_inv_nhdsGT_zero.congr' <| by
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [norm_inv, norm_real, Real.norm_of_nonneg (le_of_lt hx)]

/-- Two events of the path whose parameters differ by an imaginary time are space-like apart. -/
theorem sep_imaginary (ρ κ y : ℝ) : sep ρ κ (-((y : ℂ) * I)) = ((2 * ρ ^ 2 * (1 - Real.cos (κ * y)) : ℝ) : ℂ) := by
  rw [sep_eq]
  simp

/-- **There is one temperature.** The correlations of a vacuum are thermal along the boost with strip `2π/κ` and no other. A
narrower strip would make them finite where they are not, and a wider one would contain two events that are light-like apart. -/
theorem temperature_unique (hρ : 0 < ρ) (hκ : 0 < κ) {W : ℂ → ℂ} (hW : IsVacuum W) (b : ℝ) :
    IsThermal (fun z => W (sep ρ κ z)) b ↔ b = 2 * Real.pi / κ := by
  set P : ℝ := 2 * Real.pi / κ with hP
  have hP0 : 0 < P := div_pos (mul_pos two_pos Real.pi_pos) hκ
  refine ⟨fun h => ?_, fun h => h ▸ thermal_of_interval hρ hκ hW.analytic⟩
  -- the interval across an imaginary time shorter than `P` is positive
  have hpos : ∀ y : ℝ, 0 < y → y < P → 0 < 2 * ρ ^ 2 * (1 - Real.cos (κ * y)) := fun y h0 h1 => by
    have h2 : κ * y < 2 * Real.pi := by rwa [hP, lt_div_iff₀' hκ] at h1
    have h3 := mul_pos hκ h0
    have h4 : Real.cos (κ * y) ≠ 1 := fun hc =>
      h3.ne' ((Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos]) h2).mp hc)
    exact mul_pos (by positivity) (sub_pos.mpr (lt_of_le_of_ne (Real.cos_le_one _) h4))
  -- so the correlations grow without bound as it goes to zero
  have hblow : Tendsto (fun y : ℝ => ‖W (sep ρ κ (-((y : ℂ) * I)))‖) (𝓝[>] 0) atTop := by
    have hu : Tendsto (fun y : ℝ => 2 * ρ ^ 2 * (1 - Real.cos (κ * y))) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have : Continuous fun y : ℝ => 2 * ρ ^ 2 * (1 - Real.cos (κ * y)) := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT hP0] with y hy using hpos y hy.1 hy.2
    exact (hW.singular.comp hu).congr fun y => by rw [sep_imaginary]; rfl
  have hb := h.pos
  rcases lt_trichotomy b P with hlt | heq | hgt
  · -- the exchange would carry the singularity to a pair that is space-like apart
    exfalso
    have hcont : ContinuousAt (fun y : ℝ => ‖W (sep ρ κ (-(((b - y : ℝ) : ℂ) * I)))‖) 0 := by
      have h1 : ContinuousAt W (sep ρ κ (-(((b - 0 : ℝ) : ℂ) * I))) := by
        rw [sub_zero, sep_imaginary]
        exact (hW.analytic _ (ofReal_mem_slitPlane.mpr (hpos b hb hlt))).continuousAt
      have h2 : Continuous fun y : ℝ => sep ρ κ (-(((b - y : ℝ) : ℂ) * I)) := by
        unfold sep
        fun_prop
      exact (ContinuousAt.comp (f := fun y : ℝ => sep ρ κ (-(((b - y : ℝ) : ℂ) * I))) h1 h2.continuousAt).norm
    refine not_tendsto_nhds_of_tendsto_atTop hblow _ ((hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT hb] with y hy
    have he := h.exchange (-((y : ℂ) * I)) (by simp [hy.2]) (by simp [hy.1])
    have e : -((b : ℂ) * I) - -((y : ℂ) * I) = -(((b - y : ℝ) : ℂ) * I) := by push_cast; ring
    rw [e] at he
    exact congrArg norm he
  · exact heq
  · -- the end of the strip `P` would lie inside, and there the two events are light-like apart
    exfalso
    have hcont : ContinuousAt (fun y : ℝ => ‖W (sep ρ κ (-((P : ℂ) * I) - (y : ℂ) * I))‖) 0 := by
      have h1 : ContinuousAt (fun z => W (sep ρ κ z)) (-((P : ℂ) * I) - ((0 : ℝ) : ℂ) * I) :=
        (h.continues _ (by simp [hgt]) (by simp [hP0])).continuousAt
      have h2 : Continuous fun y : ℝ => -((P : ℂ) * I) - (y : ℂ) * I := by fun_prop
      exact (ContinuousAt.comp (f := fun y : ℝ => -((P : ℂ) * I) - (y : ℂ) * I) h1 h2.continuousAt).norm
    refine not_tendsto_nhds_of_tendsto_atTop hblow _ ((hcont.tendsto.mono_left nhdsWithin_le_nhds).congr fun y => ?_)
    have h1 := sep_period (ρ := ρ) hκ.ne' ((y : ℂ) * I)
    have h2 : sep ρ κ (-((y : ℂ) * I)) = sep ρ κ ((y : ℂ) * I) := by rw [sep, sep, mul_neg, cosh_neg]
    rw [h1, h2]

open DimensionalUnification.Geometry DimensionalUnification.S3 in
/-- **The horizon's bath is the only one at which the vacuum is thermal.** `b` is any bath. The vacuum's correlations along the
boost at `p` are thermal at the temperature of `b` exactly when it is that of the bath in `Spacetime.einstein_iff_reversible`. -/
theorem bath_unique {d : ℕ} (S : Spacetime d) (K : Scales d) (p : Vec d) (hρ : 0 < ρ) {W : ℂ → ℂ} (hW : IsVacuum W)
    (b : ThermalBath) : IsThermal (fun z => W (sep ρ (K.κ p) z)) (K.ħ / b.kT) ↔ b.kT = (S.bath K p).kT := by
  rw [temperature_unique hρ (K.κ_pos p) hW]
  change K.ħ / b.kT = 2 * Real.pi / K.κ p ↔ b.kT = K.ħ * K.κ p / (2 * Real.pi)
  have h1 := b.hkT.ne'
  have h2 := (K.κ_pos p).ne'
  have h3 := Real.pi_pos.ne'
  rw [div_eq_div_iff h1 h2, eq_div_iff (by positivity)]
  constructor <;> intro h <;> linarith

end

end DimensionalUnification.Unruh

#print axioms DimensionalUnification.Unruh.thermal_of_interval
#print axioms DimensionalUnification.Unruh.isVacuum_inv
#print axioms DimensionalUnification.Unruh.temperature_unique
#print axioms DimensionalUnification.Unruh.bath_unique
