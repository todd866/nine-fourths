import Unification.Leray.OseenContinuity

/-!
# The Duhamel formula with a force

For a forced `Solution`, the Duhamel formula holds with the force term

    forceTerm τ s x = ∫ G_τ(x − y) (f − ∇p)(s, y) dy + ∫_τ^∞ ∫ pressureIntegrand σ (x − y) (u(s, y)) dy dσ.

`f − ∇p = ∂ₛu + (u·∇)u − νΔu` is compactly supported, so both terms are defined without a decay
hypothesis on `p`. In the standard theory, with `∇p = ∇p_u + Q f` split into the pressure of `u`
and the gradient part of `f`, the first term is `e^{τΔ}(P f − ∇p_u)` and the second is
`e^{τΔ}∇p_u`, so `forceTerm τ s = e^{τΔ} P f(s)`, the heat-propagated projected force. For a
force with compact spatial support this is proved in `Unification.Leray.ForceBound`
(`Solution.forceTerm_eq`). What is proved here:

**THEOREM** (`Solution.forceTerm_eq_zero_of_unforced`). With `f = 0`, `forceTerm τ s x = 0` for
`s ∈ (0, T)` and `τ > 0` (by `Solution.heatConv_gradient_p`).

**HYPOTHESIS** (`Solution.ForceBound`). `‖forceTerm τ s x‖ ≤ F` for `τ > 0`,
`s ∈ (0, T)`. Proved for a force with compact spatial support in `Unification.Leray.ForceBound`
(`Solution.forceBound_of_compactForce`). This is the `force_bound` field of `Duhamel` for this
force term. It is not automatic from the definition: `f − ∇p` involves `∂ₛu` and `Δu`, which
may grow as `t → T`; the growth cancels against the pressure part, which `Solution.forceTerm_eq`
makes explicit.

**THEOREM** (`Solution.hasDerivAt_heatConv_u_forced`). `d/ds ∫ G_{ν(t−s)}(x − y) u(s, y) dy =
−oseenOp (ν(t − s)) (u(s)) x + forceTerm (ν(t − s)) s x`.

**THEOREM** (`Solution.duhamel_formula_forced`, `Solution.duhamel`). Under `ForceBound`, `S`
satisfies `Duhamel` with `Φ = forceTerm`.

**THEOREM** (`leray_lower_bound_forced`). Under `ForceBound`, a solution whose peak speed is
unbounded as `t → T⁻` satisfies `√(c₀ ν / (T − t)) ≤ ‖u(t)‖_∞` on some `[t₁, T)`.
-/

namespace Unification.Leray

open MeasureTheory Set Real Filter
open scoped ContDiff Topology

noncomputable section

namespace Solution

variable {ν T : ℝ} (S : Solution ν T)

/-- The force term of the Duhamel formula: `G_τ ∗ (f − ∇p)(s)` plus the pressure part of
`oseenOp τ (u(s))`. In the standard theory this is `e^{τΔ} P f(s)`. -/
def forceTerm (τ s : ℝ) (x : Space) : Space :=
  (∫ y, heatKernel τ (x - y) • (S.f s y - gradient (S.p s) y)) +
    ∫ σ in Ioi τ, ∫ y, pressureIntegrand σ (x - y) (S.u s y)

/-- **THEOREM**. Unforced, the force term vanishes on `(0, T)`. -/
theorem forceTerm_eq_zero_of_unforced (hf : S.Unforced) {s : ℝ} (hs : s ∈ Ioo 0 T) {τ : ℝ}
    (hτ : 0 < τ) (x : Space) : S.forceTerm τ s x = 0 := by
  have h0 : ∀ y, heatKernel τ (x - y) • (S.f s y - gradient (S.p s) y) =
      -(heatKernel τ (x - y) • gradient (S.p s) y) := fun y => by rw [hf]; simp
  simp only [forceTerm, h0, integral_neg, S.heatConv_gradient_p hf hs hτ x, neg_add_cancel]

/-- **HYPOTHESIS**. The force term of the Duhamel formula is bounded on `(0, T)`. A theorem
for a force with compact spatial support (`Solution.forceBound_of_compactForce`). -/
structure ForceBound where
  F : ℝ
  F_nonneg : 0 ≤ F
  bound : ∀ τ > 0, ∀ s ∈ Ioo 0 T, ∀ x, ‖S.forceTerm τ s x‖ ≤ F

lemma f_sub_gradient_eq {s : ℝ} (hs : s ∈ Ioo 0 T) (y : Space) :
    S.f s y - gradient (S.p s) y =
      S.ut s y + fderiv ℝ (S.u s) y (S.u s y) - ν • lap (S.u s) y := by
  rw [S.gradient_p_eq hs]
  abel

lemma hasCompactSupport_f_sub_gradient {s : ℝ} (hs : s ∈ Ioo 0 T) :
    HasCompactSupport fun y => S.f s y - gradient (S.p s) y := by
  have hs' : s ∈ Ico 0 T := Ioo_subset_Ico_self hs
  refine HasCompactSupport.intro S.K_compact fun y hy => ?_
  have hts : y ∉ tsupport (S.u s) := fun h =>
    hy (closure_minimal (fun z hz => by_contra fun hzK =>
      (Function.mem_support.mp hz) (S.u_support s hs' z hzK)) S.K_compact.isClosed h)
  rw [S.f_sub_gradient_eq hs, S.ut_eq_zero hs hy, S.u_support s hs' y hy,
    lap_eq_zero_of_notMem hts]
  simp

lemma continuous_f_sub_gradient {s : ℝ} (hs : s ∈ Ioo 0 T) :
    Continuous fun y => S.f s y - gradient (S.p s) y :=
  (S.f_smooth.continuous.comp (continuous_const.prodMk continuous_id)).sub
    (S.continuous_gradient_p (Ioo_subset_Ico_self hs))

/-- **THEOREM** (step (i), forced). For `0 ≤ t₀ < s < t < T`,
`d/ds ∫ G_{ν(t−s)}(x − y) u(s, y) dy = −oseenOp (ν(t − s)) (u(s)) x + forceTerm (ν(t − s)) s x`. -/
theorem hasDerivAt_heatConv_u_forced {t₀ t s : ℝ} (ht₀ : 0 ≤ t₀) (htT : t < T)
    (hs : s ∈ Ioo t₀ t) (x : Space) :
    HasDerivAt (fun r => ∫ y, heatKernel (ν * (t - r)) (x - y) • S.u r y)
      (-oseenOp (ν * (t - s)) (S.u s) x + S.forceTerm (ν * (t - s)) s x) s := by
  have hν := S.ν_pos
  set a := (t₀ + s) / 2
  set b := (s + t) / 2
  have has : a < s := by simp only [a]; linarith [hs.1]
  have hsb : s < b := by simp only [b]; linarith [hs.2]
  have ha0 : 0 < a := by simp only [a]; linarith [hs.1]
  have hbt : b < t := by simp only [b]; linarith [hs.2]
  have hIcc : Icc a b ⊆ Ioo 0 T := fun r hr => ⟨ha0.trans_le hr.1, hr.2.trans_lt (hbt.trans htT)⟩
  have hpos : ∀ z ∈ Icc a b ×ˢ (univ : Set Space), 0 < ν * (t - z.1) := fun z hz =>
    mul_pos hν (sub_pos.mpr (hz.1.2.trans_lt hbt))
  have hcf : ContinuousOn (fun z : ℝ × Space => ν * (t - z.1)) (Icc a b ×ˢ univ) :=
    (continuous_const.mul (continuous_const.sub continuous_fst)).continuousOn
  have hcg : ContinuousOn (fun z : ℝ × Space => x - z.2) (Icc a b ×ˢ univ) :=
    (continuous_const.sub continuous_snd).continuousOn
  have hk : ContinuousOn (fun z : ℝ × Space => heatKernel (ν * (t - z.1)) (x - z.2))
      (Icc a b ×ˢ univ) := continuousOn_heatKernel_comp hcf hcg hpos
  have hk' : ContinuousOn
      (fun z : ℝ × Space => heatKernelTime (ν * (t - z.1)) (x - z.2) * (ν * -1))
      (Icc a b ×ˢ univ) := (continuousOn_heatKernelTime_comp hcf hcg hpos).mul continuousOn_const
  have hdk : ∀ r ∈ Ioo a b, ∀ y, HasDerivAt (fun r => heatKernel (ν * (t - r)) (x - y))
      (heatKernelTime (ν * (t - r)) (x - y) * (ν * -1)) r := by
    intro r hr y
    have hτ : 0 < ν * (t - r) := mul_pos hν (sub_pos.mpr (hr.2.trans hbt))
    have h1 : HasDerivAt (fun r => ν * (t - r)) (ν * -1) r :=
      ((hasDerivAt_id r).const_sub t).const_mul ν
    have h2 := HasDerivAt.comp (h₂ := fun σ => heatKernel σ (x - y)) r
      (hasDerivAt_heatKernel_time hτ (x - y)) h1
    exact h2
  have hD := hasDerivAt_integral_bilin (ContinuousLinearMap.lsmul ℝ ℝ)
    (k := fun r y => heatKernel (ν * (t - r)) (x - y))
    (k' := fun r y => heatKernelTime (ν * (t - r)) (x - y) * (ν * -1))
    (w := S.u) (w' := S.ut) S.K_compact (s₀ := s) ⟨has, hsb⟩ hk hk'
    (S.u_continuousOn.mono (prod_mono (hIcc.trans Ioo_subset_Ico_self) subset_rfl))
    (S.continuousOn_ut.mono (prod_mono hIcc subset_rfl)) hdk
    (fun r hr y => S.hasDerivAt_ut (hIcc (Ioo_subset_Icc_self hr)) y)
    (fun r hr y hy => ⟨S.u_support r (Ioo_subset_Ico_self (hIcc hr)) y hy,
      S.ut_eq_zero (hIcc hr) hy⟩)
  refine hD.congr_deriv ?_
  -- identify the derivative with `−oseenOp`
  have hsT : s ∈ Ioo 0 T := hIcc ⟨has.le, hsb.le⟩
  have hs' : s ∈ Ico 0 T := Ioo_subset_Ico_self hsT
  have hτ : 0 < ν * (t - s) := mul_pos hν (sub_pos.mpr hs.2)
  have hu := S.slice_contDiff hs'
  have hus := S.hasCompactSupport_slice hs'
  have hGc : Continuous (heatKernel (ν * (t - s))) := (contDiff_heatKernel _).continuous
  have i_ut : Integrable fun y => heatKernel (ν * (t - s)) (x - y) • S.ut s y :=
    integrable_kernel_smul hGc (S.ut_slice_continuous hsT) (S.hasCompactSupport_ut hsT) x
  have i_adv : Integrable fun y => heatKernel (ν * (t - s)) (x - y) •
      fderiv ℝ (S.u s) y (S.u s y) :=
    integrable_kernel_smul hGc (S.continuous_advection hs') (S.hasCompactSupport_advection hs') x
  have i_g : Integrable fun y => heatKernel (ν * (t - s)) (x - y) •
      (S.f s y - gradient (S.p s) y) :=
    integrable_kernel_smul hGc (S.continuous_f_sub_gradient hsT)
      (S.hasCompactSupport_f_sub_gradient hsT) x
  have i_lap : Integrable fun y => heatKernel (ν * (t - s)) (x - y) • lap (S.u s) y :=
    integrable_kernel_smul hGc (continuous_lap hu) (hasCompactSupport_lap hus) x
  have i_kt : Integrable fun y => heatKernelTime (ν * (t - s)) (x - y) • S.u s y :=
    integrable_kernel_smul (continuous_heatKernelTime hτ) hu.continuous hus x
  have e1 : (fun y => (ContinuousLinearMap.lsmul ℝ ℝ) (heatKernel (ν * (t - s)) (x - y)) (S.ut s y)
      + (ContinuousLinearMap.lsmul ℝ ℝ) (heatKernelTime (ν * (t - s)) (x - y) * (ν * -1))
        (S.u s y)) =
      fun y => heatKernel (ν * (t - s)) (x - y) • S.ut s y +
        (-ν) • (heatKernelTime (ν * (t - s)) (x - y) • S.u s y) := by
    funext y
    simp only [ContinuousLinearMap.lsmul_apply, smul_smul]
    congr 2; ring
  have e2 : ∀ y, heatKernel (ν * (t - s)) (x - y) • S.ut s y =
      heatKernel (ν * (t - s)) (x - y) • (S.f s y - gradient (S.p s) y) -
        heatKernel (ν * (t - s)) (x - y) • fderiv ℝ (S.u s) y (S.u s y) +
        ν • (heatKernel (ν * (t - s)) (x - y) • lap (S.u s) y) := by
    intro y
    rw [S.f_sub_gradient_eq hsT y, smul_comm ν]
    simp only [smul_sub, smul_add]
    abel
  have i_kt' : Integrable fun y => (-ν) • (heatKernelTime (ν * (t - s)) (x - y) • S.u s y) :=
    i_kt.smul (-ν)
  have i_gl : Integrable fun y => heatKernel (ν * (t - s)) (x - y) •
      (S.f s y - gradient (S.p s) y) -
      heatKernel (ν * (t - s)) (x - y) • fderiv ℝ (S.u s) y (S.u s y) := i_g.sub i_adv
  have i_lap' : Integrable fun y => ν • (heatKernel (ν * (t - s)) (x - y) • lap (S.u s) y) :=
    i_lap.smul ν
  rw [e1, integral_add i_ut i_kt', integral_smul,
    heatConv_laplacian hτ hu hus x, integral_congr_ae (Eventually.of_forall e2),
    integral_add i_gl i_lap', integral_sub i_g i_adv,
    integral_smul, conv_transport hτ hu hus (S.div_slice hs') x]
  simp only [oseenOp, forceTerm, neg_smul]
  abel

/-- **THEOREM** (the Duhamel formula, forced). Under `ForceBound`, for `0 ≤ t₀ < t < T`,
`u(t, x) = ∫ G_{ν(t−t₀)}(x − y) u(t₀, y) dy − ∫_{t₀}^t oseenOp (ν(t − s)) (u(s)) x ds
  + ∫_{t₀}^t forceTerm (ν(t − s)) s x ds`. -/
theorem duhamel_formula_forced (H : S.ForceBound) {t₀ : ℝ} (ht₀ : t₀ ∈ Ico 0 T) {t : ℝ}
    (ht : t ∈ Ioo t₀ T) (x : Space) :
    S.u t x = (∫ y, heatKernel (ν * (t - t₀)) (x - y) • S.u t₀ y) -
      (∫ s in t₀..t, oseenOp (ν * (t - s)) (S.u s) x) +
      ∫ s in t₀..t, S.forceTerm (ν * (t - s)) s x := by
  have hν := S.ν_pos
  have htt₀ := ht.1
  have hIcc : Icc t₀ t ⊆ Ico 0 T := fun r hr => ⟨ht₀.1.trans hr.1, hr.2.trans_lt ht.2⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (S.speed_continuousOn.mono hIcc)
  have hu_le : ∀ r ∈ Icc t₀ t, ∀ y, ‖S.u r y‖ ≤ M := fun r hr y =>
    (S.norm_le_speed (hIcc hr) y).trans ((le_abs_self _).trans (by simpa using hM r hr))
  set F : ℝ → Space → Space := fun r w => heatKernel 1 w • S.u r (x - Real.sqrt (ν * (t - r)) • w)
    with hF
  set Ψ : ℝ → Space := fun r => ∫ w, F r w with hΨ
  have hmap : ∀ w : Space, Continuous fun r : ℝ => (r, x - Real.sqrt (ν * (t - r)) • w) :=
    fun w => continuous_id.prodMk (continuous_const.sub
      ((Real.continuous_sqrt.comp (continuous_const.mul (continuous_const.sub continuous_id))).smul
        continuous_const))
  have hcont : ContinuousOn Ψ (Icc t₀ t) := by
    refine continuousOn_of_dominated (F := F) (bound := fun w => heatKernel 1 w * M) ?_ ?_ ?_ ?_
    · intro r hr
      have h1 : Continuous fun w : Space => S.u r (x - Real.sqrt (ν * (t - r)) • w) :=
        (S.slice_continuous (hIcc hr)).comp
          (continuous_const.sub (continuous_const_smul _))
      have h2 : Continuous (F r) := (continuous_heatKernel 1).smul h1
      exact h2.aestronglyMeasurable
    · intro r hr
      refine Eventually.of_forall fun w => ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (heatKernel_nonneg _ _)]
      exact mul_le_mul_of_nonneg_left (hu_le r hr _) (heatKernel_nonneg _ _)
    · exact (integrable_heatKernel one_pos).mul_const M
    · refine Eventually.of_forall fun w => ?_
      have h : ContinuousOn (fun r => S.u r (x - Real.sqrt (ν * (t - r)) • w)) (Icc t₀ t) :=
        S.u_continuousOn.comp (hmap w).continuousOn
          (fun r hr => ⟨hIcc hr, trivial⟩ : MapsTo _ (Icc t₀ t) (Ico 0 T ×ˢ univ))
      have h2 := ContinuousOn.smul (f := fun _ : ℝ => heatKernel 1 w)
        (g := fun r => S.u r (x - Real.sqrt (ν * (t - r)) • w)) (s := Icc t₀ t)
        continuousOn_const h
      exact h2
  have hΨt : Ψ t = S.u t x := by
    simp only [hΨ, hF, sub_self, mul_zero, Real.sqrt_zero, zero_smul, sub_zero]
    rw [integral_smul_const, integral_heatKernel one_pos, one_smul]
  have hΨt₀ : Ψ t₀ = ∫ y, heatKernel (ν * (t - t₀)) (x - y) • S.u t₀ y :=
    (heatConv_eq_scaled (mul_pos hν (sub_pos.2 htt₀)) _ x).symm
  have hderiv : ∀ s ∈ Ioo t₀ t, HasDerivAt Ψ
      (-oseenOp (ν * (t - s)) (S.u s) x + S.forceTerm (ν * (t - s)) s x) s := by
    intro s hs
    refine (S.hasDerivAt_heatConv_u_forced ht₀.1 ht.2 hs x).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hs.2] with r hr
    exact (heatConv_eq_scaled (mul_pos hν (sub_pos.2 hr)) _ x).symm
  have hbk : IntegrableOn (fun s => 30 * Real.sqrt 2 * (Real.sqrt ν)⁻¹ * M ^ 2 *
      (t - s) ^ (-(1 / 2 : ℝ))) (Ioc t₀ t) :=
    ((kernel_intervalIntegrable t₀ t).const_mul _).1
  have hO_le : ∀ s ∈ Ioo t₀ t, ‖oseenOp (ν * (t - s)) (S.u s) x‖ ≤
      30 * Real.sqrt 2 * (Real.sqrt ν)⁻¹ * M ^ 2 * (t - s) ^ (-(1 / 2 : ℝ)) := by
    intro s hs
    have h := norm_oseenOp_le (mul_pos hν (sub_pos.2 hs.2)) (hu_le s ⟨hs.1.le, hs.2.le⟩) x
    rw [rpow_neg_half_mul hν (sub_pos.2 hs.2).le] at h
    calc _ ≤ _ := h
      _ = _ := by ring
  have hIoo : ∀ᵐ s ∂(volume.restrict (Ioc t₀ t)), s ∈ Ioo t₀ t := by
    refine (ae_restrict_iff' measurableSet_Ioc).mpr ?_
    filter_upwards [ae_ne_real t] with s hst hs
    exact ⟨hs.1, lt_of_le_of_ne hs.2 hst⟩
  -- the Oseen integrand is continuous on `(t₀, t)`, hence integrable
  have hfam : FieldFamily S.u (Ioo t₀ t) S.K M :=
    { isOpen := isOpen_Ioo
      compact := S.K_compact
      cont := S.u_continuousOn.mono (prod_mono (Ioo_subset_Icc_self.trans hIcc) subset_rfl)
      supp := fun s hs y hy => S.u_support s (hIcc (Ioo_subset_Icc_self hs)) y hy
      bound := fun s hs y => hu_le s (Ioo_subset_Icc_self hs) y }
  have hOc : ContinuousOn (fun s => oseenOp (ν * (t - s)) (S.u s) x) (Ioo t₀ t) := fun s hs =>
    (hfam.continuousAt_oseenOp hs
      ((continuous_const.mul (continuous_const.sub continuous_id)).continuousAt)
      (mul_pos hν (sub_pos.2 hs.2)) x).continuousWithinAt
  have hO_int : IntervalIntegrable (fun s => oseenOp (ν * (t - s)) (S.u s) x) volume t₀ t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le htt₀.le]
    refine hbk.mono' ?_ ?_
    · have h := hOc.aestronglyMeasurable (μ := volume) measurableSet_Ioo
      rwa [Measure.restrict_congr_set Ioo_ae_eq_Ioc] at h
    · filter_upwards [hIoo] with s hs
      exact hO_le s hs
  have hint : IntervalIntegrable (fun s => -oseenOp (ν * (t - s)) (S.u s) x +
      S.forceTerm (ν * (t - s)) s x) volume t₀ t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le htt₀.le]
    refine (hbk.add (integrableOn_const (C := H.F) (by simp))).mono' ?_ ?_
    · refine (stronglyMeasurable_deriv Ψ).aestronglyMeasurable.congr ?_
      filter_upwards [hIoo] with s hs
      exact (hderiv s hs).deriv
    · filter_upwards [hIoo] with s hs
      refine (norm_add_le _ _).trans ?_
      rw [norm_neg]
      exact add_le_add (hO_le s hs)
        (H.bound _ (mul_pos hν (sub_pos.2 hs.2)) s ⟨ht₀.1.trans_lt hs.1, hs.2.trans ht.2⟩ x)
  have hΦ_int : IntervalIntegrable (fun s => S.forceTerm (ν * (t - s)) s x) volume t₀ t := by
    have h := hint.add hO_int
    refine h.congr fun s _ => ?_
    show -oseenOp (ν * (t - s)) (S.u s) x + S.forceTerm (ν * (t - s)) s x +
      oseenOp (ν * (t - s)) (S.u s) x = S.forceTerm (ν * (t - s)) s x
    abel
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le htt₀.le hcont hderiv hint
  have hOn : IntervalIntegrable (fun s => -oseenOp (ν * (t - s)) (S.u s) x) volume t₀ t :=
    hO_int.neg
  rw [intervalIntegral.integral_add hOn hΦ_int, intervalIntegral.integral_neg, hΨt,
    hΨt₀] at hftc
  calc S.u t x = (∫ y, heatKernel (ν * (t - t₀)) (x - y) • S.u t₀ y) +
        (S.u t x - ∫ y, heatKernel (ν * (t - t₀)) (x - y) • S.u t₀ y) := by abel
    _ = _ := by rw [← hftc]; abel

/-- The force term set to `0` at `s ≤ 0`, where the equation is not imposed. It agrees with
`forceTerm` on `(0, T)`, so the Duhamel integrals are unchanged. -/
def forceTerm₀ (τ s : ℝ) (x : Space) : Space := if 0 < s then S.forceTerm τ s x else 0

/-- **THEOREM** (step (B2), forced). Under `ForceBound`, `S` satisfies the Duhamel formula
with `Φ = forceTerm₀` (the force term, set to `0` at `s = 0`) and force bound `F`. -/
def duhamel (H : S.ForceBound) : Duhamel S where
  Φ := S.forceTerm₀
  F := H.F
  F_nonneg := H.F_nonneg
  force_bound := fun τ hτ s hs x => by
    unfold forceTerm₀
    split_ifs with h0
    · exact H.bound τ hτ s ⟨h0, hs.2⟩ x
    · simpa using H.F_nonneg
  duhamel := fun t₀ ht₀ t ht x => by
    rw [S.duhamel_formula_forced H ht₀ ht x]
    congr 1
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs => ?_)
    rw [uIoc_of_le ht.1.le] at hs
    simp [forceTerm₀, ht₀.1.trans_lt hs.1]

end Solution

/-- **THEOREM** (Leray's lower bound, forced). Under `ForceBound`, if `‖u(t)‖_∞` is unbounded as
`t → T⁻`, then `√(c₀ ν / (T − t)) ≤ ‖u(t)‖_∞` on some `[t₁, T)`, `c₀ = 1/(256 · 1800)`. -/
theorem leray_lower_bound_forced {ν T : ℝ} (S : Solution ν T) (H : S.ForceBound)
    (hblow : UnboundedNear S.speed T) :
    ∃ t₁ ∈ Ico 0 T, ∀ t ∈ Ico t₁ T,
      Real.sqrt (bootConst oseenConst * ν / (T - t)) ≤ S.speed t :=
  leray_lower_bound_of_duhamel S (S.duhamel H) hblow

end

end Unification.Leray

#print axioms Unification.Leray.Solution.forceTerm_eq_zero_of_unforced
#print axioms Unification.Leray.Solution.hasDerivAt_heatConv_u_forced
#print axioms Unification.Leray.Solution.duhamel_formula_forced
#print axioms Unification.Leray.Solution.duhamel
#print axioms Unification.Leray.leray_lower_bound_forced
