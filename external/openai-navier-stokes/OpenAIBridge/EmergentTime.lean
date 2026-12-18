import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-!
# Emergent time for a time-dependent clock rate (Mathlib only)

A port of `nine-fourths/lean/mathlib/Unification/EmergentNavierStokes.lean` to Lean 4.34 and
the Mathlib pinned by OpenAI's `NavierStokesAndEuler`, in a pointwise form. The clock rate is a
function `w` of coordinate time on `[0, T)` rather than of an abstract state, so that it can be
evaluated on a velocity field `u : ℝ × E → V` through its spatial supremum.

**THEOREM.**
* `sigma_hasDerivAt`: let `w` be continuous and positive on `[0, T)` and let registered time
  `τ(t) = ∫₀ᵗ w` diverge as `t → T⁻`. Its inverse `σ` maps `[0, ∞)` strictly increasingly onto
  `[0, T)` and has derivative `1 / w(σ τ)` at every `τ > 0`.
* `emergent_pointwise`: if `t ↦ u (t, x)` has derivative `G t x` at every `t ∈ (0, T)`, then
  `τ ↦ u (σ τ, x)` has derivative `(w (σ τ))⁻¹ • G (σ τ) x` at every `τ > 0`, for every `x`.
* `regTime_diverges_of_inv`: registered time diverges whenever `w t ≥ K (T − t)⁻¹` on some
  final interval `[t₀, T)` and `w ≥ 0` on `[0, T)`.
* `cube_clock_diverges`: the Premise P clock `κ (L M(t) / ν)³ + w₀` has divergent registered
  time whenever `M(t) ≥ A (T − t)^{-α}` near `T` with `α ≥ 1/3`. Leray's bound is `α = 1/2`.
-/

noncomputable section

namespace OpenAIBridge.EmergentTime

open Set Filter MeasureTheory
open scoped Topology

/-- A clock rate on the coordinate interval `[0, T)`: writes per unit coordinate time. -/
structure Rate where
  T : ℝ
  T_pos : 0 < T
  w : ℝ → ℝ
  cont : ContinuousOn w (Ico 0 T)
  pos : ∀ t ∈ Ico 0 T, 0 < w t

variable (R : Rate)

/-- Registered time through coordinate time `t`. -/
def regTime (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, R.w s

lemma rate_continuousAt {t : ℝ} (ht : t ∈ Ioo 0 R.T) : ContinuousAt R.w t :=
  R.cont.continuousAt (Ico_mem_nhds ht.1 ht.2)

lemma rate_intervalIntegrable {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < R.T) :
    IntervalIntegrable R.w volume a b := by
  refine (R.cont.mono ?_).intervalIntegrable
  rw [uIcc_of_le hab]
  exact fun s hs => ⟨ha.trans hs.1, lt_of_le_of_lt hs.2 hb⟩

theorem regTime_zero : regTime R 0 = 0 := by simp [regTime]

/-- **THEOREM**. Registered time advances at the clock rate. -/
theorem regTime_hasDerivAt {t : ℝ} (ht : t ∈ Ioo 0 R.T) :
    HasDerivAt (regTime R) (R.w t) t :=
  intervalIntegral.integral_hasDerivAt_right
    (rate_intervalIntegrable R le_rfl ht.1.le ht.2)
    ((R.cont.mono Ioo_subset_Ico_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
    (rate_continuousAt R ht)

/-- **THEOREM**. Registered time is strictly increasing in coordinate time. -/
theorem regTime_strictMonoOn : StrictMonoOn (regTime R) (Ico 0 R.T) := by
  intro x hx y hy hxy
  unfold regTime
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (rate_intervalIntegrable R le_rfl hx.1 hx.2)
    (rate_intervalIntegrable R hx.1 hxy.le hy.2)]
  have : 0 < ∫ s in x..y, R.w s :=
    intervalIntegral.intervalIntegral_pos_of_pos_on
      (rate_intervalIntegrable R hx.1 hxy.le hy.2)
      (fun s hs => R.pos s ⟨hx.1.trans hs.1.le, hs.2.trans hy.2⟩) hxy
  linarith

lemma regTime_continuousOn {t₁ : ℝ} (h0 : 0 ≤ t₁) (h1 : t₁ < R.T) :
    ContinuousOn (regTime R) (Icc 0 t₁) := by
  have hI : IntegrableOn R.w (uIcc 0 t₁) volume := by
    rw [uIcc_of_le h0]
    exact (R.cont.mono
      (fun s (hs : s ∈ Icc 0 t₁) => ⟨hs.1, lt_of_le_of_lt hs.2 h1⟩)).integrableOn_Icc
  have := intervalIntegral.continuousOn_primitive_interval hI
  rwa [uIcc_of_le h0] at this

lemma regTime_nonneg {t : ℝ} (ht : t ∈ Ico 0 R.T) : 0 ≤ regTime R t := by
  rw [← regTime_zero R]
  exact (regTime_strictMonoOn R).monotoneOn ⟨le_rfl, R.T_pos⟩ ht ht.1

variable {R}

/-- **THEOREM**. If registered time diverges at `T`, every registered time is reached. -/
theorem regTime_surj (hdiv : Tendsto (regTime R) (𝓝[<] R.T) atTop) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∃ t ∈ Ico 0 R.T, regTime R t = τ := by
  obtain ⟨t₁, hgt, hmem⟩ := ((hdiv.eventually_gt_atTop τ).and (Ioo_mem_nhdsLT R.T_pos)).exists
  obtain ⟨t, ht, hteq⟩ := intermediate_value_Icc hmem.1.le
    (regTime_continuousOn R hmem.1.le hmem.2) ⟨by rw [regTime_zero]; exact hτ, hgt.le⟩
  exact ⟨t, ⟨ht.1, lt_of_le_of_lt ht.2 hmem.2⟩, hteq⟩

variable (R)

open Classical in
/-- The change of clock: the coordinate time registered at `τ`. -/
def sigma (τ : ℝ) : ℝ :=
  if h : ∃ t ∈ Ico 0 R.T, regTime R t = τ then h.choose else 0

variable {R}

lemma sigma_spec (hdiv : Tendsto (regTime R) (𝓝[<] R.T) atTop) {τ : ℝ} (hτ : 0 ≤ τ) :
    sigma R τ ∈ Ico 0 R.T ∧ regTime R (sigma R τ) = τ := by
  have h := regTime_surj hdiv hτ
  unfold sigma
  split
  · rename_i h'
    exact h'.choose_spec
  · exact absurd h ‹_›

lemma sigma_regTime (hdiv : Tendsto (regTime R) (𝓝[<] R.T) atTop) {t : ℝ}
    (ht : t ∈ Ico 0 R.T) : sigma R (regTime R t) = t := by
  obtain ⟨hm, he⟩ := sigma_spec hdiv (regTime_nonneg R ht)
  exact (regTime_strictMonoOn R).injOn hm ht he

/-- **THEOREM**. The change of clock is strictly increasing on `[0, ∞)`. -/
theorem sigma_strictMonoOn (hdiv : Tendsto (regTime R) (𝓝[<] R.T) atTop) :
    StrictMonoOn (sigma R) (Ici 0) := by
  intro a ha b hb hab
  obtain ⟨hma, hea⟩ := sigma_spec hdiv ha
  obtain ⟨hmb, heb⟩ := sigma_spec hdiv hb
  refine lt_of_not_ge fun hle => ?_
  have := (regTime_strictMonoOn R).monotoneOn hmb hma hle
  rw [hea, heb] at this
  linarith

lemma sigma_pos (hdiv : Tendsto (regTime R) (𝓝[<] R.T) atTop) {τ : ℝ} (hτ : 0 < τ) :
    0 < sigma R τ := by
  obtain ⟨hm, he⟩ := sigma_spec hdiv hτ.le
  rcases hm.1.eq_or_lt with h | h
  · rw [← h, regTime_zero] at he; linarith
  · exact h

lemma sigma_mem_Ioo (hdiv : Tendsto (regTime R) (𝓝[<] R.T) atTop) {τ : ℝ} (hτ : 0 < τ) :
    sigma R τ ∈ Ioo 0 R.T :=
  ⟨sigma_pos hdiv hτ, (sigma_spec hdiv hτ.le).1.2⟩

lemma sigma_continuousAt (hdiv : Tendsto (regTime R) (𝓝[<] R.T) atTop) {a : ℝ}
    (ha : 0 < a) : ContinuousAt (sigma R) a := by
  refine continuousAt_of_monotoneOn_of_image_mem_nhds
    ((sigma_strictMonoOn hdiv).monotoneOn.mono (Ioi_subset_Ici_self)) (Ioi_mem_nhds ha) ?_
  have hmem := (sigma_spec hdiv ha.le).1
  refine mem_of_superset (Ioo_mem_nhds (sigma_pos hdiv ha) hmem.2) ?_
  intro t ht
  refine ⟨regTime R t, ?_, sigma_regTime hdiv (Ioo_subset_Ico_self ht)⟩
  show 0 < regTime R t
  rw [← regTime_zero R]
  exact (regTime_strictMonoOn R) ⟨le_rfl, R.T_pos⟩ (Ioo_subset_Ico_self ht) ht.1

/-- **THEOREM**. The change of clock has derivative `1 / w(σ τ)`. -/
theorem sigma_hasDerivAt (hdiv : Tendsto (regTime R) (𝓝[<] R.T) atTop) {a : ℝ} (ha : 0 < a) :
    HasDerivAt (sigma R) (R.w (sigma R a))⁻¹ a := by
  have hmem := sigma_mem_Ioo hdiv ha
  refine HasDerivAt.of_local_left_inverse (sigma_continuousAt hdiv ha)
    (regTime_hasDerivAt R hmem) (R.pos _ (Ioo_subset_Ico_self hmem)).ne' ?_
  filter_upwards [Ioi_mem_nhds ha] with y hy
  exact (sigma_spec hdiv (le_of_lt hy)).2

/-- **THEOREM** (the change of clock). If registered time diverges at `T`, then `σ 0 = 0`,
`σ` is strictly increasing on `[0, ∞)`, maps `[0, ∞)` onto `[0, T)`, and has derivative
`1 / w(σ τ)` at every `τ > 0`. -/
theorem sigma_bijective (hdiv : Tendsto (regTime R) (𝓝[<] R.T) atTop) :
    sigma R 0 = 0 ∧ StrictMonoOn (sigma R) (Ici 0) ∧
    MapsTo (sigma R) (Ici 0) (Ico 0 R.T) ∧ SurjOn (sigma R) (Ici 0) (Ico 0 R.T) ∧
    ∀ τ > 0, HasDerivAt (sigma R) (R.w (sigma R τ))⁻¹ τ := by
  refine ⟨?_, sigma_strictMonoOn hdiv, fun τ hτ => (sigma_spec hdiv hτ).1, ?_,
    fun τ hτ => sigma_hasDerivAt hdiv hτ⟩
  · have := sigma_regTime hdiv (t := 0) ⟨le_rfl, R.T_pos⟩
    rwa [regTime_zero] at this
  · intro t ht
    exact ⟨regTime R t, regTime_nonneg R ht, sigma_regTime hdiv ht⟩

/-- **THEOREM** (pointwise emergent-time equation). If `t ↦ u (t, x)` has derivative `G t x` at
every coordinate time `t ∈ (0, T)`, then `v (τ, x) = u (σ τ, x)` satisfies
`∂_τ v (τ, x) = (w (σ τ))⁻¹ • G (σ τ) x` at every registered time `τ > 0` and every `x`. -/
theorem emergent_pointwise {E V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hdiv : Tendsto (regTime R) (𝓝[<] R.T) atTop) {u : ℝ × E → V} {G : ℝ → E → V}
    (hu : ∀ t ∈ Ioo 0 R.T, ∀ x, HasDerivAt (fun s => u (s, x)) (G t x) t) :
    ∀ τ > 0, ∀ x, HasDerivAt (fun τ' => u (sigma R τ', x))
      ((R.w (sigma R τ))⁻¹ • G (sigma R τ) x) τ := by
  intro τ hτ x
  exact (hu _ (sigma_mem_Ioo hdiv hτ) x).scomp τ (sigma_hasDerivAt hdiv hτ)

/-! ### Divergence of registered time -/

/-- `∫_{t₀}^{t} (T − s)⁻¹ ds = log ((T − t₀) / (T − t))`, which diverges as `t → T⁻`. -/
lemma integral_inv_gap {T t₀ t : ℝ} (h0 : t₀ < T) (ht : t < T) :
    ∫ s in t₀..t, (T - s)⁻¹ = Real.log ((T - t₀) / (T - t)) := by
  rw [intervalIntegral.integral_comp_sub_left (fun x => x⁻¹) T,
    integral_inv_of_pos (sub_pos.mpr ht) (sub_pos.mpr h0)]

lemma tendsto_integral_inv_gap {T t₀ : ℝ} (h0 : t₀ < T) :
    Tendsto (fun t => ∫ s in t₀..t, (T - s)⁻¹) (𝓝[<] T) atTop := by
  have hgap : Tendsto (fun t => T - t) (𝓝[<] T) (𝓝[>] 0) := by
    have h1 : Tendsto (fun t => T - t) (𝓝 T) (𝓝 0) := by
      have := ((continuous_sub_left T).tendsto T)
      rwa [sub_self] at this
    refine tendsto_nhdsWithin_iff.2 ⟨h1.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < T)
    exact sub_pos.mpr ht
  have hdiv : Tendsto (fun t => (T - t₀) / (T - t)) (𝓝[<] T) atTop :=
    (tendsto_inv_nhdsGT_zero.comp hgap).const_mul_atTop (sub_pos.mpr h0) |>.congr
      (fun t => by simp [div_eq_mul_inv])
  refine (Real.tendsto_log_atTop.comp hdiv).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : t < T)
  exact (integral_inv_gap h0 ht).symm

/-- **THEOREM**. Registered time diverges at `T` if the rate is at least `K (T − t)⁻¹` on a final
interval `[t₀, T)`. -/
theorem regTime_diverges_of_inv {K t₀ : ℝ} (hK : 0 < K) (ht₀ : t₀ ∈ Ico 0 R.T)
    (hge : ∀ t ∈ Ico t₀ R.T, K * (R.T - t)⁻¹ ≤ R.w t) :
    Tendsto (regTime R) (𝓝[<] R.T) atTop := by
  refine tendsto_atTop_mono' _ ?_ ((tendsto_integral_inv_gap ht₀.2).const_mul_atTop hK)
  filter_upwards [Ioo_mem_nhdsLT ht₀.2] with t ht
  have hint : IntervalIntegrable (fun s => (R.T - s)⁻¹) volume t₀ t := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le ht.1.le]
    exact (continuousOn_const.sub continuousOn_id).inv₀
      (fun s hs => (sub_pos.mpr (lt_of_le_of_lt hs.2 ht.2)).ne')
  unfold regTime
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (rate_intervalIntegrable R le_rfl ht₀.1 ht₀.2)
    (rate_intervalIntegrable R ht₀.1 ht.1.le ht.2), ← intervalIntegral.integral_const_mul]
  have h1 : 0 ≤ ∫ s in (0 : ℝ)..t₀, R.w s :=
    intervalIntegral.integral_nonneg ht₀.1 (fun s hs => (R.pos s
      ⟨hs.1, lt_of_le_of_lt hs.2 ht₀.2⟩).le)
  have h2 : ∫ s in t₀..t, K * (R.T - s)⁻¹ ≤ ∫ s in t₀..t, R.w s :=
    intervalIntegral.integral_mono_on ht.1.le (hint.const_mul K)
      (rate_intervalIntegrable R ht₀.1 ht.1.le ht.2)
      (fun s hs => hge s ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩)
  linarith

/-! ### The Premise P clock -/

/-- The Premise P rate for a peak speed `M t`: `κ (L M(t) / ν)³ + w₀`. -/
def cubeRate (κ L ν w₀ : ℝ) (M : ℝ → ℝ) (t : ℝ) : ℝ := κ * (L * M t / ν) ^ 3 + w₀

/-- The Premise P clock as a `Rate`, for a continuous nonnegative peak speed. -/
def cubeClock {T κ L ν w₀ : ℝ} (hT : 0 < T) (hκ : 0 < κ) (_hL : 0 < L) (hν : 0 < ν)
    (hw₀ : 0 < w₀) {M : ℝ → ℝ} (hM : ContinuousOn M (Ico 0 T))
    (hM0 : ∀ t ∈ Ico 0 T, 0 ≤ M t) : Rate where
  T := T
  T_pos := hT
  w := cubeRate κ L ν w₀ M
  cont := by
    unfold cubeRate
    exact ((continuousOn_const.mul hM).div_const ν |>.pow 3 |>.const_smul κ).add
      continuousOn_const
  pos t ht := by
    unfold cubeRate
    have := hM0 t ht
    positivity

/-- A power lower bound with exponent `α ≥ 1/3` on the peak speed gives the cube rate at least
`K (T − t)⁻¹`. -/
lemma cubeRate_ge_inv {T κ L ν w₀ A α : ℝ} (_hT : 0 < T) (hκ : 0 < κ) (hL : 0 < L)
    (hν : 0 < ν) (hw₀ : 0 < w₀) (hA : 0 < A) (hα : 1 / 3 ≤ α) {M : ℝ → ℝ} {t : ℝ}
    (ht0 : 0 ≤ t) (ht : t < T) (hM : A * (T - t) ^ (-α) ≤ M t) :
    κ * (L * A / ν) ^ 3 * T ^ (1 - 3 * α) * (T - t)⁻¹ ≤ cubeRate κ L ν w₀ M t := by
  have hgap : 0 < T - t := sub_pos.mpr ht
  have hlow : 0 ≤ A * (T - t) ^ (-α) := mul_nonneg hA.le (Real.rpow_nonneg hgap.le _)
  have hcube : (L * (A * (T - t) ^ (-α)) / ν) ^ 3 ≤ (L * M t / ν) ^ 3 :=
    pow_le_pow_left₀ (div_nonneg (mul_nonneg hL.le hlow) hν.le)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hM hL.le) hν.le) 3
  have hpow : ((T - t) ^ (-α)) ^ 3 = (T - t) ^ (-(3 * α)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hgap.le]
    ring_nf
  -- `(T − t)^{-3α} = (T − t)⁻¹ (T − t)^{1 − 3α} ≥ (T − t)⁻¹ T^{1 − 3α}`.
  have hsplit : (T - t) ^ (-(3 * α)) = (T - t)⁻¹ * (T - t) ^ (1 - 3 * α) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hgap]
    ring_nf
  have hmono : T ^ (1 - 3 * α) ≤ (T - t) ^ (1 - 3 * α) :=
    Real.rpow_le_rpow_of_nonpos hgap (by linarith) (by linarith)
  have key : (L * A / ν) ^ 3 * T ^ (1 - 3 * α) * (T - t)⁻¹ ≤
      (L * (A * (T - t) ^ (-α)) / ν) ^ 3 := by
    have : (L * (A * (T - t) ^ (-α)) / ν) ^ 3 =
        (L * A / ν) ^ 3 * ((T - t)⁻¹ * (T - t) ^ (1 - 3 * α)) := by
      rw [← hsplit, ← hpow]
      ring
    rw [this]
    have hc : 0 ≤ (L * A / ν) ^ 3 := by positivity
    have hi : 0 ≤ (T - t)⁻¹ := inv_nonneg.mpr hgap.le
    nlinarith [mul_le_mul_of_nonneg_left hmono (mul_nonneg hc hi)]
  unfold cubeRate
  nlinarith [mul_le_mul_of_nonneg_left (key.trans hcube) hκ.le]

/-- **THEOREM**. The Premise P clock has divergent registered time whenever the peak speed obeys
`M(t) ≥ A (T − t)^{-α}` on a final interval `[t₀, T)` with `α ≥ 1/3`. -/
theorem cube_clock_diverges {T κ L ν w₀ A α t₀ : ℝ} (hT : 0 < T) (hκ : 0 < κ) (hL : 0 < L)
    (hν : 0 < ν) (hw₀ : 0 < w₀) (hA : 0 < A) (hα : 1 / 3 ≤ α) {M : ℝ → ℝ}
    (hM : ContinuousOn M (Ico 0 T)) (hM0 : ∀ t ∈ Ico 0 T, 0 ≤ M t) (ht₀ : t₀ ∈ Ico 0 T)
    (hlow : ∀ t ∈ Ico t₀ T, A * (T - t) ^ (-α) ≤ M t) :
    Tendsto (regTime (cubeClock hT hκ hL hν hw₀ hM hM0)) (𝓝[<] T) atTop :=
  regTime_diverges_of_inv (R := cubeClock hT hκ hL hν hw₀ hM hM0)
    (K := κ * (L * A / ν) ^ 3 * T ^ (1 - 3 * α))
    (by positivity) ht₀ (fun t ht => cubeRate_ge_inv hT hκ hL hν hw₀ hA hα
      (ht₀.1.trans ht.1) ht.2 (hlow t ht))

end OpenAIBridge.EmergentTime

#print axioms OpenAIBridge.EmergentTime.sigma_bijective
#print axioms OpenAIBridge.EmergentTime.emergent_pointwise
#print axioms OpenAIBridge.EmergentTime.cube_clock_diverges
