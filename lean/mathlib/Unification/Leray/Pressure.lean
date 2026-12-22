import Unification.Leray.SolutionCalculus

/-!
# The pressure term of the Duhamel formula

For an unforced `Solution` (`f = 0`) and `s ∈ (0, T)`, the heat-propagated pressure gradient is
the pressure part of `oseenOp`:

**THEOREM** (`heatConv_gradient_p`). For `τ > 0`,
`∫ G_τ(x − y) ∇p(s, y) dy = ∫_τ^∞ ∫ pressureIntegrand σ (x − y) (u(s, y)) dy dσ`.

No decay hypothesis on `p` is needed. With `f = 0` the equation gives
`∇p = −∂ₛu − (u·∇)u + νΔu`, which vanishes off the support set `K`, so `∇p(s)` has compact
support (`hasCompactSupport_gradient_p`). The proof is the identity `Δ⁻¹ e^{τΔ} = −∫_τ^∞ e^{σΔ} dσ`
applied to `∇p`:

1. `h(σ) = G_σ ∗ ∇p` has `h'(σ) = (∂_σ G_σ) ∗ ∇p` and `h(σ) → 0` as `σ → ∞`, so
   `h(τ) = −∫_τ^∞ h'(σ) dσ`.
2. (`heatConv_gradient_p_deriv`) `h'(σ) = −∫ pressureIntegrand σ (x − y) (u(s, y)) dy`. Paired with
   a vector `w`: `∂_σ G = ΔG`; one derivative moves from the kernel onto `∂_w p`, the symmetry of
   the Hessian of `p` turns `∂ᵢ∂_w p` into `∂_w ∂ᵢ p`, and `∂_w` moves back onto the kernel. This
   gives `⟨h'(σ), w⟩ = ∫ ∇(∂_w G_σ)(x − y) · ∇p(s, y) dy`. In that pairing the `∂ₛu` term
   vanishes (`conv_ut_eq_zero`: the time derivative of `∫ ∇φ · u(s) = ∫ φ ∇·u(s) = 0`), the
   `Δu` term vanishes (`conv_laplacian_eq_zero`), and the `(u·∇)u` term gives the pressure
   integrand (`conv_advection`, `dir_heatKernel_pressure`).
-/

namespace Unification.Leray

open MeasureTheory Set Real Filter
open scoped ContDiff Topology

noncomputable section

lemma lap_eq_zero_of_notMem {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {v : Space → F} {y : Space} (hy : y ∉ tsupport v) : lap v y = 0 := by
  have h : iteratedFDeriv ℝ 2 v y = 0 := by
    by_contra hne
    exact hy (support_iteratedFDeriv_subset 2 hne)
  simp [lap, h]

lemma hasCompactSupport_lap {v : Space → Space} (hvs : HasCompactSupport v) :
    HasCompactSupport (lap v) :=
  hvs.mono' fun y hy => by
    by_contra h
    exact hy (lap_eq_zero_of_notMem h)

lemma continuous_lap {v : Space → Space} (hv : ContDiff ℝ ∞ v) : Continuous (lap v) := by
  have h : lap v = fun y => ∑ i : Fin 3, dir (dir v (e i)) (e i) y := by
    funext y; simp only [lap, iteratedFDeriv_two_eq_dir hv]
  rw [h]
  exact continuous_finsetSum _ fun i _ =>
    continuous_dir (contDiff_one_of_infty (contDiff_dir hv _)) _

namespace Solution

variable {ν T : ℝ} (S : Solution ν T)

/-- The solution is unforced: `f = 0`. -/
def Unforced : Prop := ∀ t x, S.f t x = 0

/-- **THEOREM**. Unforced: `∇p(s) = −(∂ₛu + (u·∇)u − ν Δu)`. -/
theorem gradient_p_eq_unforced (hf : S.Unforced) {s : ℝ} (hs : s ∈ Ioo 0 T) (y : Space) :
    gradient (S.p s) y =
      -(S.ut s y + fderiv ℝ (S.u s) y (S.u s y) - ν • lap (S.u s) y) := by
  rw [S.gradient_p_eq hs, hf]
  abel

lemma hasCompactSupport_advection {s : ℝ} (hs : s ∈ Ico 0 T) :
    HasCompactSupport fun y => fderiv ℝ (S.u s) y (S.u s y) :=
  hasCompactSupport_apply (S.hasCompactSupport_slice hs)

lemma continuous_advection {s : ℝ} (hs : s ∈ Ico 0 T) :
    Continuous fun y => fderiv ℝ (S.u s) y (S.u s y) :=
  ((S.slice_contDiff hs).continuous_fderiv (by simp)).clm_apply (S.slice_contDiff hs).continuous

/-- **THEOREM**. Unforced: `∇p(s)` has compact support. -/
theorem hasCompactSupport_gradient_p (hf : S.Unforced) {s : ℝ} (hs : s ∈ Ioo 0 T) :
    HasCompactSupport (gradient (S.p s)) := by
  have hs' : s ∈ Ico 0 T := Ioo_subset_Ico_self hs
  refine HasCompactSupport.intro S.K_compact fun y hy => ?_
  have hts : y ∉ tsupport (S.u s) := fun h =>
    hy (closure_minimal (fun z hz => by_contra fun hzK => (Function.mem_support.mp hz) (S.u_support s hs' z hzK))
      S.K_compact.isClosed h)
  rw [S.gradient_p_eq_unforced hf hs, S.ut_eq_zero hs hy, S.u_support s hs' y hy,
    lap_eq_zero_of_notMem hts]
  simp

lemma continuous_gradient_p {s : ℝ} (hs : s ∈ Ico 0 T) : Continuous (gradient (S.p s)) := by
  have h : gradient (S.p s) = fun y => (InnerProductSpace.toDual ℝ Space).symm
      (fderiv ℝ (S.p s) y) := rfl
  rw [h]
  exact (InnerProductSpace.toDual ℝ Space).symm.continuous.comp
    ((S.pslice_contDiff hs).continuous_fderiv (by simp))

/-- **THEOREM**. For a `C^∞` kernel `φ` and `s ∈ (0, T)`, `∫ ∇φ(x − y) · ∂ₛu(s, y) dy = 0`:
it is the time derivative of `∫ ∇φ(x − y) · u(s, y) dy = ∫ φ(x − y) (∇·u)(s, y) dy = 0`. -/
theorem conv_ut_eq_zero {s : ℝ} (hs : s ∈ Ioo 0 T) {φ : Space → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (x : Space) : ∫ y, fderiv ℝ φ (x - y) (S.ut s y) = 0 := by
  set a := s / 2
  set b := (s + T) / 2
  have has : a < s := by simp only [a]; linarith [hs.1]
  have hsb : s < b := by simp only [b]; linarith [hs.2]
  have ha0 : 0 < a := by simp only [a]; linarith [hs.1]
  have hbT : b < T := by simp only [b]; linarith [hs.2]
  have hIcc : Icc a b ⊆ Ioo 0 T := fun r hr => ⟨ha0.trans_le hr.1, hr.2.trans_lt hbT⟩
  have hφc : Continuous fun y => fderiv ℝ φ (x - y) :=
    (hφ.continuous_fderiv (by simp)).comp (continuous_const.sub continuous_id)
  have hD := hasDerivAt_integral_bilin (ContinuousLinearMap.id ℝ (Space →L[ℝ] ℝ))
    (k := fun _ y => fderiv ℝ φ (x - y)) (k' := fun _ _ => 0) (w := S.u) (w' := S.ut)
    S.K_compact (s₀ := s) ⟨has, hsb⟩
    (hφc.comp continuous_snd).continuousOn continuousOn_const
    (S.u_continuousOn.mono (prod_mono (hIcc.trans Ioo_subset_Ico_self) subset_rfl))
    (S.continuousOn_ut.mono (prod_mono hIcc subset_rfl))
    (fun r _ y => hasDerivAt_const r _)
    (fun r hr y => S.hasDerivAt_ut (hIcc (Ioo_subset_Icc_self hr)) y)
    (fun r hr y hy => ⟨S.u_support r (Ioo_subset_Ico_self (hIcc hr)) y hy,
      S.ut_eq_zero (hIcc hr) hy⟩)
  have hzero : ∀ r ∈ Ico 0 T,
      ∫ y, (ContinuousLinearMap.id ℝ (Space →L[ℝ] ℝ)) (fderiv ℝ φ (x - y)) (S.u r y) = 0 := by
    intro r hr
    simp only [ContinuousLinearMap.id_apply]
    rw [conv_fderiv_eq_div (contDiff_one_of_infty hφ) (contDiff_one_of_infty (S.slice_contDiff hr))
      (S.hasCompactSupport_slice hr) x]
    simp [S.div_slice hr]
  have h0 : HasDerivAt (fun r => ∫ y, (ContinuousLinearMap.id ℝ (Space →L[ℝ] ℝ))
      (fderiv ℝ φ (x - y)) (S.u r y)) 0 s := by
    refine (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
    exact hzero r (Ioo_subset_Ico_self hr)
  have := hD.unique h0
  simpa using this

/-- **THEOREM** (the pressure integrand as `∂_σ` of the heat-propagated pressure gradient).
Unforced, for `s ∈ (0, T)` and `σ > 0`:
`∫ ∂_σG_σ(x − y) ∇p(s, y) dy = −∫ pressureIntegrand σ (x − y) (u(s, y)) dy`. -/
theorem heatConv_gradient_p_deriv (hf : S.Unforced) {s : ℝ} (hs : s ∈ Ioo 0 T) {σ : ℝ}
    (hσ : 0 < σ) (x : Space) :
    ∫ y, heatKernelTime σ (x - y) • gradient (S.p s) y =
      -∫ y, pressureIntegrand σ (x - y) (S.u s y) := by
  have hs' := Ioo_subset_Ico_self hs
  have hq := S.pslice_contDiff hs'
  have hu := S.slice_contDiff hs'
  have hus := S.hasCompactSupport_slice hs'
  have hG := contDiff_heatKernel σ
  set g := gradient (S.p s) with hg_def
  have hgc : Continuous g := S.continuous_gradient_p hs'
  have hgs : HasCompactSupport g := S.hasCompactSupport_gradient_p hf hs
  -- the directional derivatives of `p`
  have hP : ∀ a y, dir (S.p s) a y = inner ℝ (g y) a := fun a y => by
    simp [dir, hg_def, inner_gradient_left]
  have hPs : ∀ a, HasCompactSupport (dir (S.p s) a) := by
    intro a
    have : dir (S.p s) a = fun y => inner ℝ (g y) a := funext (hP a)
    rw [this]
    exact hgs.comp_left (g := fun v => inner ℝ v a) (by simp)
  have hP1 : ∀ a, ContDiff ℝ 1 (dir (S.p s) a) := fun a => contDiff_one_of_infty (contDiff_dir hq a)
  have hdG : ∀ a, ContDiff ℝ ∞ (dir (heatKernel σ) a) := fun a => contDiff_dir hG a
  have hdG1 : ∀ a, ContDiff ℝ 1 (dir (heatKernel σ) a) := fun a => contDiff_one_of_infty (hdG a)
  have hddG1 : ∀ a b, ContDiff ℝ 1 (dir (dir (heatKernel σ) a) b) :=
    fun a b => contDiff_one_of_infty (contDiff_dir (hdG a) b)
  have hint_l : Integrable fun y => heatKernelTime σ (x - y) • g y := by
    refine integrable_kernel_smul ?_ hgc hgs x
    have := continuousOn_heatKernelTime_comp (f := fun _ : Space => σ) (g := id)
      continuousOn_const continuousOn_id (s := univ) (fun _ _ => hσ)
    exact continuousOn_univ.mp this
  have hint_r : Integrable fun y => pressureIntegrand σ (x - y) (S.u s y) := by
    have hc : Continuous fun y => pressureIntegrand σ (x - y) (S.u s y) := by
      unfold pressureIntegrand
      have h1 : Continuous fun y => heatKernel σ (x - y) :=
        (contDiff_heatKernel σ).continuous.comp (continuous_const.sub continuous_id)
      have h2 : Continuous fun y => x - y := continuous_const.sub continuous_id
      fun_prop
    refine hc.integrable_of_hasCompactSupport ?_
    exact hus.mono' fun y hy => subset_tsupport _ fun h => hy (by simp [h, pressureIntegrand])
  refine ext_inner_right ℝ fun w => ?_
  set φ := dir (heatKernel σ) w with hφ_def
  have hφ : ContDiff ℝ ∞ φ := hdG w
  have hφc : Continuous fun y => fderiv ℝ φ (x - y) :=
    (hφ.continuous_fderiv (by simp)).comp (continuous_const.sub continuous_id)
  -- the left side, paired with `w`
  have hL : inner ℝ (∫ y, heatKernelTime σ (x - y) • g y) w =
      ∫ y, fderiv ℝ φ (x - y) (g y) := by
    rw [real_inner_comm, ← integral_inner hint_l]
    have h1 : ∀ y, inner ℝ w (heatKernelTime σ (x - y) • g y) =
        ∑ i : Fin 3, dir (dir (heatKernel σ) (e i)) (e i) (x - y) * dir (S.p s) w y := by
      intro y
      rw [inner_smul_right, heatKernelTime_eq_laplacian hσ, Finset.sum_mul, hP, real_inner_comm]
    have h2 : ∀ y, fderiv ℝ φ (x - y) (g y) =
        ∑ i : Fin 3, dir (dir (heatKernel σ) (e i)) w (x - y) * dir (S.p s) (e i) y := by
      intro y
      rw [clm_apply_eq_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hP, real_inner_comm]
      show dir φ (e i) (x - y) * _ = _
      rw [hφ_def, dir_comm hG]
    rw [integral_congr_ae (Eventually.of_forall h1), integral_congr_ae (Eventually.of_forall h2),
      integral_finsetSum, integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [← conv_ibp_mul (hdG1 (e i)) (hP1 w) (hPs w) x (e i), dir_comm hq w (e i),
        conv_ibp_mul (hdG1 (e i)) (hP1 (e i)) (hPs (e i)) x w]
    · intro i _
      exact integrable_kernel_mul (hddG1 _ _).continuous (hP1 _).continuous (hPs _) x
    · intro i _
      exact integrable_kernel_mul (hddG1 _ _).continuous (hP1 _).continuous (hPs _) x
  -- the right side, paired with `w`
  have hR : inner ℝ (-∫ y, pressureIntegrand σ (x - y) (S.u s y)) w =
      -∫ y, fderiv ℝ (fderiv ℝ φ) (x - y) (S.u s y) (S.u s y) := by
    rw [inner_neg_left, real_inner_comm, ← integral_inner hint_r]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [hφ_def]
    rw [dir_heatKernel_pressure hσ, real_inner_comm]
  rw [hL, hR]
  -- substitute the equation for `∇p`
  have hF1 : Integrable fun y => fderiv ℝ φ (x - y) (S.ut s y) :=
    (hφc.clm_apply (S.ut_slice_continuous hs)).integrable_of_hasCompactSupport
      (hasCompactSupport_apply (S.hasCompactSupport_ut hs))
  have hF2 : Integrable fun y => fderiv ℝ φ (x - y) (fderiv ℝ (S.u s) y (S.u s y)) :=
    (hφc.clm_apply (S.continuous_advection hs')).integrable_of_hasCompactSupport
      (hasCompactSupport_apply (S.hasCompactSupport_advection hs'))
  have hF3 : Integrable fun y => fderiv ℝ φ (x - y) (lap (S.u s) y) :=
    (hφc.clm_apply (continuous_lap hu)).integrable_of_hasCompactSupport
      (hasCompactSupport_apply (hasCompactSupport_lap hus))
  have hsplit : ∀ y, fderiv ℝ φ (x - y) (g y) =
      -(fderiv ℝ φ (x - y) (S.ut s y) + fderiv ℝ φ (x - y) (fderiv ℝ (S.u s) y (S.u s y)) -
        ν * fderiv ℝ φ (x - y) (lap (S.u s) y)) := by
    intro y
    rw [hg_def, S.gradient_p_eq_unforced hf hs y]
    simp [map_sub, map_add, map_smul]
  have hF12 : Integrable fun y => fderiv ℝ φ (x - y) (S.ut s y) +
      fderiv ℝ φ (x - y) (fderiv ℝ (S.u s) y (S.u s y)) := hF1.add hF2
  have hF3' : Integrable fun y => ν * fderiv ℝ φ (x - y) (lap (S.u s) y) := hF3.const_mul ν
  rw [integral_congr_ae (Eventually.of_forall hsplit), integral_neg,
    integral_sub hF12 hF3', integral_add hF1 hF2, integral_const_mul,
    S.conv_ut_eq_zero hs hφ x,
    conv_laplacian_eq_zero hφ hu hus (S.div_slice hs') x,
    conv_advection hφ hu hus (S.div_slice hs') x]
  ring

/-- **THEOREM** (the pressure term). Unforced, for `s ∈ (0, T)` and `τ > 0`,
`∫ G_τ(x − y) ∇p(s, y) dy = ∫_τ^∞ ∫ pressureIntegrand σ (x − y) (u(s, y)) dy dσ`. -/
theorem heatConv_gradient_p (hf : S.Unforced) {s : ℝ} (hs : s ∈ Ioo 0 T) {τ : ℝ} (hτ : 0 < τ)
    (x : Space) :
    ∫ y, heatKernel τ (x - y) • gradient (S.p s) y =
      ∫ σ in Ioi τ, ∫ y, pressureIntegrand σ (x - y) (S.u s y) := by
  have hs' := Ioo_subset_Ico_self hs
  set g := gradient (S.p s) with hg_def
  have hgc : Continuous g := S.continuous_gradient_p hs'
  have hgs : HasCompactSupport g := S.hasCompactSupport_gradient_p hf hs
  set h : ℝ → Space := fun σ => ∫ y, heatKernel σ (x - y) • g y with hh
  set h' : ℝ → Space := fun σ => ∫ y, heatKernelTime σ (x - y) • g y with hh'
  have hd : ∀ σ, 0 < σ → HasDerivAt h (h' σ) σ := by
    intro σ hσ
    have hk : ContinuousOn (fun z : ℝ × Space => heatKernel z.1 (x - z.2))
        (Icc (σ / 2) (2 * σ) ×ˢ univ) :=
      continuousOn_heatKernel_comp continuous_fst.continuousOn
        (continuous_const.sub continuous_snd).continuousOn
        (fun z hz => lt_of_lt_of_le (by linarith) hz.1.1)
    have hk' : ContinuousOn (fun z : ℝ × Space => heatKernelTime z.1 (x - z.2))
        (Icc (σ / 2) (2 * σ) ×ˢ univ) :=
      continuousOn_heatKernelTime_comp continuous_fst.continuousOn
        (continuous_const.sub continuous_snd).continuousOn
        (fun z hz => lt_of_lt_of_le (by linarith) hz.1.1)
    have hw : ContinuousOn (fun z : ℝ × Space => g z.2) (Icc (σ / 2) (2 * σ) ×ˢ univ) :=
      (hgc.comp continuous_snd).continuousOn
    have hw' : ContinuousOn (fun _ : ℝ × Space => (0 : Space)) (Icc (σ / 2) (2 * σ) ×ˢ univ) :=
      continuousOn_const
    have hD := hasDerivAt_integral_bilin (ContinuousLinearMap.lsmul ℝ ℝ)
      (k := fun σ y => heatKernel σ (x - y)) (k' := fun σ y => heatKernelTime σ (x - y))
      (w := fun _ y => g y) (w' := fun _ _ => 0) hgs (a := σ / 2) (b := 2 * σ) (s₀ := σ)
      ⟨by linarith, by linarith⟩ hk hk' hw hw'
      (fun r hr y => hasDerivAt_heatKernel_time (by linarith [hr.1]) (x - y))
      (fun r _ y => hasDerivAt_const r _)
      (fun r _ y hy => ⟨image_eq_zero_of_notMem_tsupport hy, rfl⟩)
    have e1 : (fun r => ∫ y, (ContinuousLinearMap.lsmul ℝ ℝ) (heatKernel r (x - y)) (g y)) = h := by
      funext r; rfl
    have e2 : (∫ y, ((ContinuousLinearMap.lsmul ℝ ℝ) (heatKernel σ (x - y)) (0 : Space) +
        (ContinuousLinearMap.lsmul ℝ ℝ) (heatKernelTime σ (x - y)) (g y))) = h' σ := by
      simp only [map_zero, zero_add]; rfl
    rw [e1, e2] at hD
    exact hD
  -- the derivative is the pressure integral, bounded by `14√2 M² σ^{-3/2}`
  have hd_eq : ∀ σ ∈ Ioi τ, h' σ = -∫ y, pressureIntegrand σ (x - y) (S.u s y) :=
    fun σ hσ => S.heatConv_gradient_p_deriv hf hs (hτ.trans hσ) x
  have hint : IntegrableOn h' (Ioi τ) := by
    have hb : IntegrableOn (fun σ => 14 * Real.sqrt 2 * S.speed s ^ 2 * σ ^ (-(3 / 2 : ℝ)))
        (Ioi τ) := (integrableOn_Ioi_rpow_of_lt (by norm_num) hτ).const_mul _
    refine hb.mono' ?_ ?_
    · refine (stronglyMeasurable_deriv h).aestronglyMeasurable.congr ?_
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun σ hσ => ?_)
      exact (hd σ (hτ.trans hσ)).deriv
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun σ hσ => ?_)
      rw [hd_eq σ hσ, norm_neg]
      exact norm_pressure_slice_le (hτ.trans hσ) (S.norm_le_speed hs') x
  have hlim : Tendsto h atTop (𝓝 0) :=
    tendsto_heatConv_atTop (hgc.integrable_of_hasCompactSupport hgs) x
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto (hd τ hτ).continuousAt.continuousWithinAt
    (fun σ hσ => hd σ (hτ.trans hσ)) hint hlim
  rw [setIntegral_congr_fun measurableSet_Ioi hd_eq, integral_neg, zero_sub] at hftc
  exact (neg_inj.mp hftc).symm

end Solution

end

end Unification.Leray

#print axioms Unification.Leray.Solution.gradient_p_eq_unforced
#print axioms Unification.Leray.Solution.hasCompactSupport_gradient_p
#print axioms Unification.Leray.Solution.conv_ut_eq_zero
#print axioms Unification.Leray.Solution.heatConv_gradient_p_deriv
#print axioms Unification.Leray.Solution.heatConv_gradient_p
