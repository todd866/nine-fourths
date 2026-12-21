import Unification.Leray.Oseen

/-!
# Calculus of the heat kernel for the Duhamel formula

Tools for step (B2) of Leray's lower bound (`Unification.Leray.DuhamelProof`).

* `dir f v = ∂_v f`, the directional derivative, and `dir_comm`: for a `C^∞` function the order
  of two directional derivatives does not matter.
* `contDiff_heatKernel`: `G_σ` is `C^∞` for `σ > 0`.
* `hasDerivAt_heatKernel_time`, `heatKernel_time_eq_laplacian`: the heat equation
  `∂_σ G_σ = Σᵢ ∂ᵢ∂ᵢ G_σ`.
* `heatKernel_le`: `G_σ ≤ (4πσ)^{-3/2}`.
* `conv_ibp`: integration by parts against a convolution kernel. For `A` of class `C¹` and `W`
  of class `C¹` with compact support, `∫ A(x − y) • ∂_v W(y) dy = ∫ ∂_v A(x − y) • W(y) dy`.
  The derivative moves from `W` to the kernel with no change of sign.
* `hasDerivAt_integral_bilin`: differentiation under the integral sign of
  `s ↦ ∫ B (k s y) (w s y) dy` when `w` vanishes off one compact set.
* `heatConv_eq_scaled`: `∫ G_τ(x − y) • g(y) dy = ∫ G_1(w) • g(x − √τ w) dw` for `τ > 0`.

Ported material: none beyond `heatKernel` and its gradient (credited in `HeatKernel`).
-/

namespace Unification.Leray

open MeasureTheory Set Real Filter
open scoped ContDiff Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The directional derivative `∂_v f`. -/
def dir (f : Space → E) (v : Space) : Space → E := fun z => fderiv ℝ f z v

lemma contDiff_one_of_infty {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Space → F} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ 1 f :=
  hf.of_le (by exact_mod_cast le_top)

lemma contDiff_dir {f : Space → E} (hf : ContDiff ℝ ∞ f) (v : Space) :
    ContDiff ℝ ∞ (dir f v) :=
  (hf.fderiv_right (m := ∞) (by exact_mod_cast le_top)).clm_apply contDiff_const

lemma dir_dir_eq {f : Space → E} (hf : ContDiff ℝ ∞ f) (a b z : Space) :
    dir (dir f a) b z = fderiv ℝ (fderiv ℝ f) z b a := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) z :=
    ((hf.fderiv_right (m := ∞) (by exact_mod_cast le_top)).differentiable
      (by simp)) z
  show fderiv ℝ (fun y => fderiv ℝ f y a) z b = _
  rw [fderiv_clm_apply hd (differentiableAt_const a)]
  simp

/-- **THEOREM**. Directional derivatives of a `C^∞` function commute. -/
theorem dir_comm {f : Space → E} (hf : ContDiff ℝ ∞ f) (a b : Space) :
    dir (dir f a) b = dir (dir f b) a := by
  funext z
  rw [dir_dir_eq hf, dir_dir_eq hf]
  exact ((hf.contDiffAt).isSymmSndFDerivAt (by simp)) b a

/-! ## The heat kernel -/

/-- **THEOREM**. `G_σ` is `C^∞`. -/
theorem contDiff_heatKernel (σ : ℝ) : ContDiff ℝ ∞ (heatKernel σ) := by
  unfold heatKernel
  exact contDiff_const.mul (((contDiff_norm_sq ℝ).neg.div_const _).exp)

lemma heatKernel_le {σ : ℝ} (hσ : 0 < σ) (z : Space) :
    heatKernel σ z ≤ (4 * π * σ) ^ (-(3 / 2 : ℝ)) := by
  unfold heatKernel
  have h1 : Real.exp (-(‖z‖ ^ 2) / (4 * σ)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg ‖z‖]) (by positivity)
  have h0 : 0 ≤ (4 * π * σ) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg (by positivity) _
  calc _ ≤ (4 * π * σ) ^ (-(3 / 2 : ℝ)) * 1 := by gcongr
    _ = _ := mul_one _

/-- The time derivative of the heat kernel, `G_σ(z) (‖z‖²/(4σ²) − 3/(2σ))`. -/
def heatKernelTime (σ : ℝ) (z : Space) : ℝ :=
  heatKernel σ z * (‖z‖ ^ 2 / (4 * σ ^ 2) - 3 / (2 * σ))

/-- **THEOREM**. `∂_σ G_σ(z) = G_σ(z) (‖z‖²/(4σ²) − 3/(2σ))` for `σ > 0`. -/
theorem hasDerivAt_heatKernel_time {σ : ℝ} (hσ : 0 < σ) (z : Space) :
    HasDerivAt (fun σ => heatKernel σ z) (heatKernelTime σ z) σ := by
  have hc : 0 < 4 * π * σ := by positivity
  have h1 : HasDerivAt (fun σ => (4 * π * σ) ^ (-(3 / 2 : ℝ)))
      ((-(3 / 2 : ℝ)) * (4 * π * σ) ^ (-(3 / 2 : ℝ) - 1) * (4 * π)) σ := by
    have := ((hasDerivAt_id σ).const_mul (4 * π)).rpow_const (p := -(3 / 2 : ℝ))
      (Or.inl hc.ne')
    simpa [mul_comm, mul_left_comm, mul_assoc] using this
  have h2 : HasDerivAt (fun σ => Real.exp (-(‖z‖ ^ 2) / (4 * σ)))
      (Real.exp (-(‖z‖ ^ 2) / (4 * σ)) * (‖z‖ ^ 2 / (4 * σ ^ 2))) σ := by
    have hd : HasDerivAt (fun σ => -(‖z‖ ^ 2) / (4 * σ)) (‖z‖ ^ 2 / (4 * σ ^ 2)) σ := by
      have := ((hasDerivAt_id σ).const_mul 4).inv (by positivity : (4 : ℝ) * σ ≠ 0)
      have := this.const_mul (-(‖z‖ ^ 2))
      convert this using 1
      · funext s; simp [div_eq_mul_inv]
      · simp only [id]; field_simp
    exact hd.exp
  have h := h1.mul h2
  unfold heatKernelTime heatKernel
  convert h using 1
  rw [Real.rpow_sub_one hc.ne']
  field_simp
  ring

lemma sum_inner_single_sq (z : Space) :
    ∑ i : Fin 3, inner ℝ (EuclideanSpace.single i (1 : ℝ) : Space) z ^ 2 = ‖z‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [EuclideanSpace.inner_single_left]

/-- The unit vector `eᵢ`. -/
abbrev e (i : Fin 3) : Space := EuclideanSpace.single i (1 : ℝ)

/-- **THEOREM** (the heat equation). `∂_σ G_σ = Σᵢ ∂ᵢ∂ᵢ G_σ`. -/
theorem heatKernelTime_eq_laplacian {σ : ℝ} (hσ : 0 < σ) (z : Space) :
    heatKernelTime σ z = ∑ i : Fin 3, dir (dir (heatKernel σ) (e i)) (e i) z := by
  have h : ∀ i : Fin 3, dir (dir (heatKernel σ) (e i)) (e i) z =
      heatKernel σ z * (inner ℝ (e i) z ^ 2 / (4 * σ ^ 2) - 1 / (2 * σ)) := by
    intro i
    have := congrFun (second_dir_heatKernel hσ (e i)) z
    show fderiv ℝ (fun w => fderiv ℝ (heatKernel σ) w (e i)) z (e i) = _
    rw [this]
    simp
  simp only [h, heatKernelTime]
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, sum_inner_single_sq]
  simp
  ring

/-! ## Integration by parts against a kernel -/

/-- **THEOREM** (integration by parts against a convolution kernel). For `A` of class `C¹` and
`W` of class `C¹` with compact support, `∫ A(x − y) • ∂_v W(y) dy = ∫ ∂_v A(x − y) • W(y) dy`. -/
theorem conv_ibp {A : Space → ℝ} (hA : ContDiff ℝ 1 A) {W : Space → E} (hW : ContDiff ℝ 1 W)
    (hWs : HasCompactSupport W) (x v : Space) :
    ∫ y, A (x - y) • dir W v y = ∫ y, dir A v (x - y) • W y := by
  have hAd : Differentiable ℝ A := hA.differentiable (by simp)
  have hWd : Differentiable ℝ W := hW.differentiable (by simp)
  have hfd : ∀ y, HasFDerivAt (fun y => A (x - y))
      ((fderiv ℝ A (x - y)).comp (-ContinuousLinearMap.id ℝ Space)) y := by
    intro y
    have h1 : HasFDerivAt (fun y : Space => x - y) (-ContinuousLinearMap.id ℝ Space) y := by
      simpa using (hasFDerivAt_id y).const_sub x
    exact (hAd (x - y)).hasFDerivAt.comp y h1
  have hf' : ∀ y, fderiv ℝ (fun y => A (x - y)) y v = -dir A v (x - y) := by
    intro y; rw [(hfd y).fderiv]; simp [dir]
  have hcA : Continuous fun y => A (x - y) := hA.continuous.comp (continuous_const.sub continuous_id)
  have hcdA : Continuous fun y => dir A v (x - y) :=
    ((hA.continuous_fderiv (by simp)).clm_apply continuous_const).comp
      (continuous_const.sub continuous_id)
  have hcW : Continuous W := hW.continuous
  have hcdW : Continuous (dir W v) := (hW.continuous_fderiv (by simp)).clm_apply continuous_const
  have h := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := volume)
    (f := fun y => A (x - y)) (g := W) (v := v) ?_ ?_ ?_
    (fun y _ => (hfd y).differentiableAt) (fun y _ => hWd y)
  · simp only [hf', neg_smul, integral_neg, neg_neg] at h
    exact h
  · simp only [hf']
    exact (((hcdA.neg).smul hcW)).integrable_of_hasCompactSupport hWs.smul_left
  · exact (hcA.smul hcdW).integrable_of_hasCompactSupport (hWs.fderiv_apply (𝕜 := ℝ) v).smul_left
  · exact (hcA.smul hcW).integrable_of_hasCompactSupport hWs.smul_left

/-! ## Differentiation under the integral sign -/

variable {E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]

lemma continuous_slice_of_continuousOn {F : Type*} [TopologicalSpace F] {I : Set ℝ}
    {g : ℝ → Space → F} (hg : ContinuousOn (fun z : ℝ × Space => g z.1 z.2) (I ×ˢ univ))
    {s : ℝ} (hs : s ∈ I) : Continuous (g s) :=
  hg.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨hs, trivial⟩)

/-- **THEOREM** (differentiation under the integral sign). Let `k, k'` and `w, w'` be continuous
on `[a, b] × ℝ³`, with `∂ₛk = k'` and `∂ₛw = w'` on `(a, b)`, and let `w, w'` vanish off one
compact set `K`. Then for `s₀ ∈ (a, b)`,
`d/ds ∫ B (k s y) (w s y) dy = ∫ B (k s₀ y) (w' s₀ y) + B (k' s₀ y) (w s₀ y) dy`. -/
theorem hasDerivAt_integral_bilin [CompleteSpace E₃] (B : E₁ →L[ℝ] E₂ →L[ℝ] E₃)
    {k k' : ℝ → Space → E₁} {w w' : ℝ → Space → E₂}
    {K : Set Space} (hK : IsCompact K) {a b s₀ : ℝ} (hs₀ : s₀ ∈ Ioo a b)
    (hk : ContinuousOn (fun z : ℝ × Space => k z.1 z.2) (Icc a b ×ˢ univ))
    (hk' : ContinuousOn (fun z : ℝ × Space => k' z.1 z.2) (Icc a b ×ˢ univ))
    (hw : ContinuousOn (fun z : ℝ × Space => w z.1 z.2) (Icc a b ×ˢ univ))
    (hw' : ContinuousOn (fun z : ℝ × Space => w' z.1 z.2) (Icc a b ×ˢ univ))
    (hdk : ∀ s ∈ Ioo a b, ∀ y, HasDerivAt (fun s => k s y) (k' s y) s)
    (hdw : ∀ s ∈ Ioo a b, ∀ y, HasDerivAt (fun s => w s y) (w' s y) s)
    (hsupp : ∀ s ∈ Icc a b, ∀ y ∉ K, w s y = 0 ∧ w' s y = 0) :
    HasDerivAt (fun s => ∫ y, B (k s y) (w s y))
      (∫ y, (B (k s₀ y) (w' s₀ y) + B (k' s₀ y) (w s₀ y))) s₀ := by
  set F' : ℝ → Space → E₃ := fun s y => B (k s y) (w' s y) + B (k' s y) (w s y) with hF'
  have hF'c : ContinuousOn (fun z : ℝ × Space => F' z.1 z.2) (Icc a b ×ˢ univ) :=
    ((B.continuous.comp_continuousOn hk).clm_apply hw').add
      ((B.continuous.comp_continuousOn hk').clm_apply hw)
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn
    (hF'c.mono (prod_mono subset_rfl (subset_univ K)))
  have hIoo : Ioo a b ⊆ Icc a b := Ioo_subset_Icc_self
  have hF'0 : ∀ s ∈ Icc a b, ∀ y ∉ K, F' s y = 0 := by
    intro s hs y hy
    simp [hF', (hsupp s hs y hy).1, (hsupp s hs y hy).2]
  have hcont : ∀ s ∈ Icc a b, Continuous fun y => B (k s y) (w s y) := fun s hs =>
    (B.continuous.comp (continuous_slice_of_continuousOn hk hs)).clm_apply (continuous_slice_of_continuousOn hw hs)
  have hcont' : ∀ s ∈ Icc a b, Continuous (F' s) := fun s hs =>
    ((B.continuous.comp (continuous_slice_of_continuousOn hk hs)).clm_apply (continuous_slice_of_continuousOn hw' hs)).add
      ((B.continuous.comp (continuous_slice_of_continuousOn hk' hs)).clm_apply (continuous_slice_of_continuousOn hw hs))
  have hs₀' : s₀ ∈ Icc a b := hIoo hs₀
  have hsupp' : HasCompactSupport fun y => B (k s₀ y) (w s₀ y) :=
    HasCompactSupport.intro hK fun y hy => by simp [(hsupp s₀ hs₀' y hy).1]
  have hbound_int : Integrable (K.indicator fun _ => C) :=
    (integrableOn_const hK.measure_lt_top.ne).integrable_indicator hK.measurableSet
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun s y => B (k s y) (w s y)) (F' := F') (x₀ := s₀) (s := Ioo a b)
    (bound := K.indicator fun _ => C) (Ioo_mem_nhds hs₀.1 hs₀.2) ?_
    ((hcont s₀ hs₀').integrable_of_hasCompactSupport hsupp')
    (hcont' s₀ hs₀').aestronglyMeasurable ?_ hbound_int ?_
  · exact h.2
  · filter_upwards [Ioo_mem_nhds hs₀.1 hs₀.2] with s hs
    exact (hcont s (hIoo hs)).aestronglyMeasurable
  · refine Eventually.of_forall fun y s hs => ?_
    by_cases hy : y ∈ K
    · rw [indicator_of_mem hy]
      exact hC (s, y) ⟨hIoo hs, hy⟩
    · rw [indicator_of_notMem hy, hF'0 s (hIoo hs) y hy, norm_zero]
  · refine Eventually.of_forall fun y s hs => ?_
    exact B.hasDerivAt_of_bilinear (fun _ => hdk s hs y) (fun _ => hdw s hs y)

/-! ## Rescaling the heat kernel -/

lemma heatKernel_smul {τ : ℝ} (hτ : 0 < τ) (w : Space) :
    heatKernel τ (Real.sqrt τ • w) = τ ^ (-(3 / 2 : ℝ)) * heatKernel 1 w := by
  unfold heatKernel
  have hs : Real.sqrt τ ^ 2 = τ := Real.sq_sqrt hτ.le
  rw [norm_smul, mul_pow, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), hs,
    Real.mul_rpow (by positivity) hτ.le]
  have : -(τ * ‖w‖ ^ 2) / (4 * τ) = -(‖w‖ ^ 2) / (4 * 1) := by field_simp
  rw [this, mul_one]
  ring_nf

/-- **THEOREM** (rescaling). For `τ > 0`,
`∫ G_τ(x − y) • g(y) dy = ∫ G_1(w) • g(x − √τ w) dw`. -/
theorem heatConv_eq_scaled {τ : ℝ} (hτ : 0 < τ) (g : Space → E) (x : Space) :
    ∫ y, heatKernel τ (x - y) • g y = ∫ w, heatKernel 1 w • g (x - Real.sqrt τ • w) := by
  rw [← integral_sub_left_eq_self (fun y => heatKernel τ (x - y) • g y) volume x]
  simp only [sub_sub_cancel]
  have h := Measure.integral_comp_smul (μ := (volume : Measure Space))
    (fun z => heatKernel τ z • g (x - z)) (Real.sqrt τ)
  simp only [heatKernel_smul hτ, finrank_space] at h
  have hq : Real.sqrt τ ^ 3 = τ ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hτ.le]; norm_num
  rw [hq, abs_of_pos (by positivity), ← Real.rpow_neg hτ.le] at h
  have hne : τ ^ (-(3 / 2 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hτ _).ne'
  simp only [mul_smul] at h
  rw [integral_smul] at h
  exact (smul_right_injective E hne h).symm

/-- `‖∫ G_σ(x − y) • g(y) dy‖ ≤ (4πσ)^{-3/2} ∫ ‖g‖`. -/
lemma norm_heatConv_le_L1 {σ : ℝ} (hσ : 0 < σ) {g : Space → E} (hg : Integrable g) (x : Space) :
    ‖∫ y, heatKernel σ (x - y) • g y‖ ≤ (4 * π * σ) ^ (-(3 / 2 : ℝ)) * ∫ y, ‖g y‖ := by
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (hg.norm.const_mul _) (Eventually.of_forall fun y => ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (heatKernel_nonneg _ _)]
  exact mul_le_mul_of_nonneg_right (heatKernel_le hσ _) (norm_nonneg _)

/-- **THEOREM**. For integrable `g`, `∫ G_σ(x − y) • g(y) dy → 0` as `σ → ∞`. -/
theorem tendsto_heatConv_atTop {g : Space → E} (hg : Integrable g) (x : Space) :
    Tendsto (fun σ => ∫ y, heatKernel σ (x - y) • g y) atTop (𝓝 0) := by
  have hlim : Tendsto (fun σ : ℝ => (4 * π * σ) ^ (-(3 / 2 : ℝ)) * ∫ y, ‖g y‖) atTop
      (𝓝 (0 * ∫ y, ‖g y‖)) := by
    refine Tendsto.mul_const _ ?_
    exact (tendsto_rpow_neg_atTop (by norm_num)).comp
      (tendsto_id.const_mul_atTop (by positivity))
  rw [zero_mul] at hlim
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_gt_atTop 0] with σ hσ
  exact norm_heatConv_le_L1 hσ hg x

/-! ## Joint continuity in time and space -/

/-- **THEOREM**. `(σ, z) ↦ G_σ(z)` is continuous on `(0, ∞) × ℝ³`. -/
theorem continuousOn_heatKernel :
    ContinuousOn (fun z : ℝ × Space => heatKernel z.1 z.2) (Ioi 0 ×ˢ univ) := by
  unfold heatKernel
  have h1 : ContinuousOn (fun z : ℝ × Space => 4 * π * z.1) (Ioi 0 ×ˢ univ) :=
    (continuous_const.mul continuous_fst).continuousOn
  refine (h1.rpow_const fun z hz => Or.inl ?_).mul ?_
  · have : 0 < z.1 := hz.1; positivity
  · refine Real.continuous_exp.comp_continuousOn ?_
    refine ContinuousOn.div (continuous_snd.norm.pow 2).neg.continuousOn
      (continuous_const.mul continuous_fst).continuousOn fun z hz => ?_
    have : 0 < z.1 := hz.1; exact mul_ne_zero four_ne_zero this.ne'

/-- **THEOREM**. `(σ, z) ↦ ∂_σ G_σ(z)` is continuous on `(0, ∞) × ℝ³`. -/
theorem continuousOn_heatKernelTime :
    ContinuousOn (fun z : ℝ × Space => heatKernelTime z.1 z.2) (Ioi 0 ×ˢ univ) := by
  unfold heatKernelTime
  refine continuousOn_heatKernel.mul (ContinuousOn.sub ?_ ?_)
  · refine ContinuousOn.div (continuous_snd.norm.pow 2).continuousOn
      (continuous_const.mul (continuous_fst.pow 2)).continuousOn fun z hz => ?_
    have : 0 < z.1 := hz.1; exact mul_ne_zero four_ne_zero (pow_ne_zero 2 this.ne')
  · refine ContinuousOn.div continuousOn_const
      (continuous_const.mul continuous_fst).continuousOn fun z hz => ?_
    have : 0 < z.1 := hz.1; exact mul_ne_zero two_ne_zero this.ne'

lemma continuousOn_heatKernel_comp {X : Type*} [TopologicalSpace X] {f : X → ℝ} {g : X → Space}
    {s : Set X} (hf : ContinuousOn f s) (hg : ContinuousOn g s) (hpos : ∀ x ∈ s, 0 < f x) :
    ContinuousOn (fun x => heatKernel (f x) (g x)) s := by
  have h := ContinuousOn.comp (g := fun z : ℝ × Space => heatKernel z.1 z.2)
    (f := fun x => (f x, g x)) (t := Ioi 0 ×ˢ univ) continuousOn_heatKernel (hf.prodMk hg)
    (fun x hx => ⟨hpos x hx, trivial⟩)
  exact h

lemma continuousOn_heatKernelTime_comp {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    {g : X → Space} {s : Set X} (hf : ContinuousOn f s) (hg : ContinuousOn g s)
    (hpos : ∀ x ∈ s, 0 < f x) : ContinuousOn (fun x => heatKernelTime (f x) (g x)) s := by
  have h := ContinuousOn.comp (g := fun z : ℝ × Space => heatKernelTime z.1 z.2)
    (f := fun x => (f x, g x)) (t := Ioi 0 ×ˢ univ) continuousOn_heatKernelTime (hf.prodMk hg)
    (fun x hx => ⟨hpos x hx, trivial⟩)
  exact h

end

end Unification.Leray

#print axioms Unification.Leray.dir_comm
#print axioms Unification.Leray.contDiff_heatKernel
#print axioms Unification.Leray.hasDerivAt_heatKernel_time
#print axioms Unification.Leray.heatKernelTime_eq_laplacian
#print axioms Unification.Leray.conv_ibp
#print axioms Unification.Leray.hasDerivAt_integral_bilin
#print axioms Unification.Leray.heatConv_eq_scaled
#print axioms Unification.Leray.tendsto_heatConv_atTop
#print axioms Unification.Leray.continuousOn_heatKernel
#print axioms Unification.Leray.continuousOn_heatKernelTime
