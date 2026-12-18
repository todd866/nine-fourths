import Unification.Leray.ForceRegularity

/-!
# The force term depends on the force alone, and is bounded up to `T`

For a forced `Solution` whose force has compact spatial support (`Solution.CompactForce`), the
force term of the Duhamel formula is

    forceTerm τ s x = ∫ G_τ(x − y) f(s, y) dy + ∫_τ^∞ ∫ G_σ(x − y) ∇(∇·f)(s, y) dy dσ,

that is `e^{τΔ} f(s) − e^{τΔ} ∇Δ⁻¹∇·f(s) = e^{τΔ} P f(s)`, the heat-propagated Leray projection of
the force. The velocity has dropped out. The bound then uses only `f`:
`‖e^{τΔ} f‖_∞ ≤ ‖f‖_∞`, and `‖e^{σΔ} ∇(∇·f)‖_∞ ≤ min(A, (4πσ)^{-3/2} ‖∇(∇·f)‖_{L¹})`, which is
integrable over `σ ∈ (0, ∞)`. Both constants are uniform in `s ∈ (0, T)` because `f` is smooth on
the compact set `[0, T] × L`.

**THEOREM** (`Solution.hasCompactSupport_gradient_p_forced`). With compact force, `∇p(s)` has
compact support: off `K ∪ L` the equation gives `∇p = f − ∂ₛu − (u·∇)u + νΔu = 0`.

**THEOREM** (`Solution.heatConv_gradient_p_deriv_forced`). For `σ > 0`,
`∫ ∂_σG_σ(x − y) ∇p(s, y) dy = ∫ G_σ(x − y) ∇(∇·f)(s, y) dy − ∫ pressureIntegrand σ (x − y) (u(s, y)) dy`.
The force enters through `∫ ∇∂_w G_σ(x − y) · f(s, y) dy = ∫ G_σ(x − y) ∂_w(∇·f)(s, y) dy`
(two integrations by parts); the velocity terms are those of the unforced case.

**THEOREM** (`Solution.heatConv_gradient_p_forced`). For `τ > 0`,
`∫ G_τ(x − y) ∇p(s, y) dy = ∫_τ^∞ ∫ pressureIntegrand σ (x − y) (u(s, y)) dy dσ
  − ∫_τ^∞ ∫ G_σ(x − y) ∇(∇·f)(s, y) dy dσ`.

**THEOREM** (`Solution.forceTerm_eq`). `forceTerm τ s x = ∫ G_τ(x − y) f(s, y) dy +
∫_τ^∞ ∫ G_σ(x − y) ∇(∇·f)(s, y) dy dσ`.

**THEOREM** (`Solution.forceBound_of_compactForce`). A compact force gives `ForceBound`.

**THEOREM** (`leray_lower_bound_forced_unconditional`). If the force has compact spatial support
and `‖u(t)‖_∞` is unbounded as `t → T⁻`, then `√(c₀ ν / (T − t)) ≤ ‖u(t)‖_∞` on some `[t₁, T)`,
`c₀ = 1/(256 · 1800)`. The hypotheses are on the data `f` and on blowup only.

**THEOREM** (`leray_lower_bound_of_hasCompactSupport`). The same for a force with compact support
in space-time, the class of OpenAI's construction.
-/

namespace Unification.Leray

open MeasureTheory Set Real Filter
open scoped ContDiff Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **THEOREM**. For continuous compactly supported `g` and `σ > 0`,
`d/dσ ∫ G_σ(x − y) g(y) dy = ∫ ∂_σG_σ(x − y) g(y) dy`. -/
theorem hasDerivAt_heatConv_sigma {g : Space → E} (hgc : Continuous g) (hgs : HasCompactSupport g)
    (x : Space) {σ : ℝ} (hσ : 0 < σ) :
    HasDerivAt (fun σ => ∫ y, heatKernel σ (x - y) • g y)
      (∫ y, heatKernelTime σ (x - y) • g y) σ := by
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
  have hw' : ContinuousOn (fun _ : ℝ × Space => (0 : E)) (Icc (σ / 2) (2 * σ) ×ˢ univ) :=
    continuousOn_const
  have hD := hasDerivAt_integral_bilin (ContinuousLinearMap.lsmul ℝ ℝ)
    (k := fun σ y => heatKernel σ (x - y)) (k' := fun σ y => heatKernelTime σ (x - y))
    (w := fun _ y => g y) (w' := fun _ _ => 0) hgs (a := σ / 2) (b := 2 * σ) (s₀ := σ)
    ⟨by linarith, by linarith⟩ hk hk' hw hw'
    (fun r hr y => hasDerivAt_heatKernel_time (by linarith [hr.1]) (x - y))
    (fun r _ y => hasDerivAt_const r _)
    (fun r _ y hy => ⟨image_eq_zero_of_notMem_tsupport hy, rfl⟩)
  have e2 : (∫ y, ((ContinuousLinearMap.lsmul ℝ ℝ) (heatKernel σ (x - y)) (0 : E) +
      (ContinuousLinearMap.lsmul ℝ ℝ) (heatKernelTime σ (x - y)) (g y))) =
      ∫ y, heatKernelTime σ (x - y) • g y := by
    simp only [map_zero, zero_add]; rfl
  rw [e2] at hD
  exact hD

namespace Solution

variable {ν T : ℝ} (S : Solution ν T)

/-- The `L¹`-in-`σ` piece of the force term: `∫ G_σ(x − y) ∇(∇·f)(s, y) dy`. -/
def forceGradDivConv (σ s : ℝ) (x : Space) : Space :=
  ∫ y, heatKernel σ (x - y) • S.forceGradDiv s y

variable {S}

lemma hasCompactSupport_fslice {L : Set Space} (hL : IsCompact L)
    (hfL : ∀ s ∈ Ioo 0 T, ∀ y ∉ L, S.f s y = 0) {s : ℝ} (hs : s ∈ Ioo 0 T) :
    HasCompactSupport (S.f s) :=
  HasCompactSupport.intro hL (hfL s hs)

lemma hasCompactSupport_div_fslice {L : Set Space} (hL : IsCompact L)
    (hfL : ∀ s ∈ Ioo 0 T, ∀ y ∉ L, S.f s y = 0) {s : ℝ} (hs : s ∈ Ioo 0 T) :
    HasCompactSupport (div (S.f s)) :=
  HasCompactSupport.intro hL fun _ hy => div_fslice_eq_zero hL hfL hs hy

lemma hasCompactSupport_forceGradDiv {L : Set Space} (hL : IsCompact L)
    (hfL : ∀ s ∈ Ioo 0 T, ∀ y ∉ L, S.f s y = 0) {s : ℝ} (hs : s ∈ Ioo 0 T) :
    HasCompactSupport (S.forceGradDiv s) :=
  HasCompactSupport.intro hL fun _ hy => forceGradDiv_eq_zero hL hfL hs hy

/-- **THEOREM**. With compact force, `∇p(s)` has compact support. -/
theorem hasCompactSupport_gradient_p_forced {L : Set Space} (hL : IsCompact L)
    (hfL : ∀ s ∈ Ioo 0 T, ∀ y ∉ L, S.f s y = 0) {s : ℝ} (hs : s ∈ Ioo 0 T) :
    HasCompactSupport (gradient (S.p s)) := by
  have hs' : s ∈ Ico 0 T := Ioo_subset_Ico_self hs
  refine HasCompactSupport.intro (S.K_compact.union hL) fun y hy => ?_
  have hyK : y ∉ S.K := fun h => hy (Or.inl h)
  have hyL : y ∉ L := fun h => hy (Or.inr h)
  have hts : y ∉ tsupport (S.u s) := fun h =>
    hyK (closure_minimal (fun z hz => by_contra fun hzK =>
      (Function.mem_support.mp hz) (S.u_support s hs' z hzK)) S.K_compact.isClosed h)
  rw [S.gradient_p_eq hs, S.ut_eq_zero hs hyK, S.u_support s hs' y hyK,
    lap_eq_zero_of_notMem hts, hfL s hs y hyL]
  simp

/-- **THEOREM** (the force part of the pressure derivative). For `σ > 0` and a vector `w`,
`∫ ∇(∂_w G_σ)(x − y) · f(s, y) dy = ⟨∫ G_σ(x − y) ∇(∇·f)(s, y) dy, w⟩`. -/
theorem conv_fderiv_dir_force {L : Set Space} (hL : IsCompact L)
    (hfL : ∀ s ∈ Ioo 0 T, ∀ y ∉ L, S.f s y = 0) {s : ℝ} (hs : s ∈ Ioo 0 T) (σ : ℝ)
    (x w : Space) :
    ∫ y, fderiv ℝ (dir (heatKernel σ) w) (x - y) (S.f s y) =
      inner ℝ (S.forceGradDivConv σ s x) w := by
  have hG := contDiff_heatKernel σ
  have hfs1 : ContDiff ℝ 1 (S.f s) := contDiff_one_of_infty (S.fslice_contDiff s)
  have hdv := S.contDiff_div_fslice s
  have hint : Integrable fun y => heatKernel σ (x - y) • S.forceGradDiv s y :=
    integrable_kernel_smul hG.continuous (S.continuous_forceGradDiv s)
      (hasCompactSupport_forceGradDiv hL hfL hs) x
  rw [conv_fderiv_eq_div (contDiff_one_of_infty (contDiff_dir hG w)) hfs1
      (hasCompactSupport_fslice hL hfL hs) x,
    ← conv_ibp_mul (contDiff_one_of_infty hG) (contDiff_one_of_infty hdv)
      (hasCompactSupport_div_fslice hL hfL hs) x w,
    forceGradDivConv, real_inner_comm, ← integral_inner hint]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [inner_smul_right, forceGradDiv, dir]
  rw [real_inner_comm, inner_gradient_left]

/-- **THEOREM** (the pressure derivative, forced). With compact force, for `s ∈ (0, T)` and
`σ > 0`, `∫ ∂_σG_σ(x − y) ∇p(s, y) dy = ∫ G_σ(x − y) ∇(∇·f)(s, y) dy −
∫ pressureIntegrand σ (x − y) (u(s, y)) dy`. -/
theorem heatConv_gradient_p_deriv_forced {L : Set Space} (hL : IsCompact L)
    (hfL : ∀ s ∈ Ioo 0 T, ∀ y ∉ L, S.f s y = 0) {s : ℝ} (hs : s ∈ Ioo 0 T) {σ : ℝ}
    (hσ : 0 < σ) (x : Space) :
    ∫ y, heatKernelTime σ (x - y) • gradient (S.p s) y =
      S.forceGradDivConv σ s x - ∫ y, pressureIntegrand σ (x - y) (S.u s y) := by
  have hs' := Ioo_subset_Ico_self hs
  have hq := S.pslice_contDiff hs'
  have hu := S.slice_contDiff hs'
  have hus := S.hasCompactSupport_slice hs'
  have hG := contDiff_heatKernel σ
  set g := gradient (S.p s) with hg_def
  have hgc : Continuous g := S.continuous_gradient_p hs'
  have hgs : HasCompactSupport g := hasCompactSupport_gradient_p_forced hL hfL hs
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
  have hL' : inner ℝ (∫ y, heatKernelTime σ (x - y) • g y) w =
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
  have hR : inner ℝ (S.forceGradDivConv σ s x - ∫ y, pressureIntegrand σ (x - y) (S.u s y)) w =
      (∫ y, fderiv ℝ φ (x - y) (S.f s y)) -
        ∫ y, fderiv ℝ (fderiv ℝ φ) (x - y) (S.u s y) (S.u s y) := by
    have hRp : inner ℝ (∫ y, pressureIntegrand σ (x - y) (S.u s y)) w =
        ∫ y, fderiv ℝ (fderiv ℝ φ) (x - y) (S.u s y) (S.u s y) := by
      rw [real_inner_comm, ← integral_inner hint_r]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [hφ_def]
      rw [dir_heatKernel_pressure hσ, real_inner_comm]
    rw [inner_sub_left, ← conv_fderiv_dir_force hL hfL hs σ x w, hRp, hφ_def]
  rw [hL', hR]
  -- substitute the equation for `∇p`
  have hF0 : Integrable fun y => fderiv ℝ φ (x - y) (S.f s y) :=
    (hφc.clm_apply (S.fslice_contDiff s).continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_apply (hasCompactSupport_fslice hL hfL hs))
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
      fderiv ℝ φ (x - y) (S.f s y) -
        (fderiv ℝ φ (x - y) (S.ut s y) + fderiv ℝ φ (x - y) (fderiv ℝ (S.u s) y (S.u s y)) -
          ν * fderiv ℝ φ (x - y) (lap (S.u s) y)) := by
    intro y
    rw [hg_def, S.gradient_p_eq hs y]
    simp only [map_sub, map_add, map_smul, smul_eq_mul]
    ring
  have hF12 : Integrable fun y => fderiv ℝ φ (x - y) (S.ut s y) +
      fderiv ℝ φ (x - y) (fderiv ℝ (S.u s) y (S.u s y)) := hF1.add hF2
  have hF3' : Integrable fun y => ν * fderiv ℝ φ (x - y) (lap (S.u s) y) := hF3.const_mul ν
  have hF123 : Integrable fun y => fderiv ℝ φ (x - y) (S.ut s y) +
      fderiv ℝ φ (x - y) (fderiv ℝ (S.u s) y (S.u s y)) -
        ν * fderiv ℝ φ (x - y) (lap (S.u s) y) := hF12.sub hF3'
  rw [integral_congr_ae (Eventually.of_forall hsplit), integral_sub hF0 hF123,
    integral_sub hF12 hF3', integral_add hF1 hF2, integral_const_mul,
    S.conv_ut_eq_zero hs hφ x,
    conv_laplacian_eq_zero hφ hu hus (S.div_slice hs') x,
    conv_advection hφ hu hus (S.div_slice hs') x]
  ring

lemma rpow_heat_eq {σ : ℝ} (hσ : 0 < σ) :
    (4 * π * σ) ^ (-(3 / 2 : ℝ)) = (4 * π) ^ (-(3 / 2 : ℝ)) * σ ^ (-(3 / 2 : ℝ)) :=
  Real.mul_rpow (by positivity) hσ.le

/-- **THEOREM** (the pressure term, forced). With compact force, for `s ∈ (0, T)` and `τ > 0`,
`∫ G_τ(x − y) ∇p(s, y) dy = ∫_τ^∞ ∫ pressureIntegrand σ (x − y) (u(s, y)) dy dσ −
∫_τ^∞ ∫ G_σ(x − y) ∇(∇·f)(s, y) dy dσ`, both integrals over `σ` converging. -/
theorem heatConv_gradient_p_forced {L : Set Space} (hL : IsCompact L)
    (hfL : ∀ s ∈ Ioo 0 T, ∀ y ∉ L, S.f s y = 0) {s : ℝ} (hs : s ∈ Ioo 0 T) {τ : ℝ} (hτ : 0 < τ)
    (x : Space) :
    IntegrableOn (fun σ => S.forceGradDivConv σ s x) (Ioi τ) ∧
    ∫ y, heatKernel τ (x - y) • gradient (S.p s) y =
      (∫ σ in Ioi τ, ∫ y, pressureIntegrand σ (x - y) (S.u s y)) -
        ∫ σ in Ioi τ, S.forceGradDivConv σ s x := by
  have hs' := Ioo_subset_Ico_self hs
  set g := gradient (S.p s) with hg_def
  have hgc : Continuous g := S.continuous_gradient_p hs'
  have hgs : HasCompactSupport g := hasCompactSupport_gradient_p_forced hL hfL hs
  set h : ℝ → Space := fun σ => ∫ y, heatKernel σ (x - y) • g y with hh
  set h' : ℝ → Space := fun σ => ∫ y, heatKernelTime σ (x - y) • g y with hh'
  have hd : ∀ σ, 0 < σ → HasDerivAt h (h' σ) σ := fun σ hσ =>
    hasDerivAt_heatConv_sigma hgc hgs x hσ
  set R : ℝ → Space := fun σ => S.forceGradDivConv σ s x with hR
  set P : ℝ → Space := fun σ => ∫ y, pressureIntegrand σ (x - y) (S.u s y) with hPdef
  have hdc := S.continuous_forceGradDiv s
  have hds := hasCompactSupport_forceGradDiv hL hfL hs
  have hd_eq : ∀ σ ∈ Ioi τ, h' σ = R σ - P σ :=
    fun σ hσ => heatConv_gradient_p_deriv_forced hL hfL hs (hτ.trans hσ) x
  -- the force piece is continuous in `σ > 0` and bounded by `c σ^{-3/2}`
  set c := (4 * π) ^ (-(3 / 2 : ℝ)) * ∫ y, ‖S.forceGradDiv s y‖ with hc
  have hRcont : ContinuousOn R (Ioi τ) := fun σ hσ =>
    (hasDerivAt_heatConv_sigma hdc hds x (hτ.trans hσ)).continuousAt.continuousWithinAt
  have hRle : ∀ σ ∈ Ioi τ, ‖R σ‖ ≤ c * σ ^ (-(3 / 2 : ℝ)) := by
    intro σ hσ
    have := norm_heatConv_le_L1 (hτ.trans hσ) (hdc.integrable_of_hasCompactSupport hds) x
    rw [rpow_heat_eq (hτ.trans hσ)] at this
    calc ‖R σ‖ ≤ _ := this
      _ = c * σ ^ (-(3 / 2 : ℝ)) := by rw [hc]; ring
  have hpow : IntegrableOn (fun σ : ℝ => σ ^ (-(3 / 2 : ℝ))) (Ioi τ) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hτ
  have hRint : IntegrableOn R (Ioi τ) := by
    refine (hpow.const_mul c).mono' (hRcont.aestronglyMeasurable measurableSet_Ioi) ?_
    exact (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hRle)
  have hint : IntegrableOn h' (Ioi τ) := by
    have hb : IntegrableOn (fun σ => c * σ ^ (-(3 / 2 : ℝ)) +
        14 * Real.sqrt 2 * S.speed s ^ 2 * σ ^ (-(3 / 2 : ℝ))) (Ioi τ) :=
      (hpow.const_mul c).add (hpow.const_mul _)
    refine hb.mono' ?_ ?_
    · refine (stronglyMeasurable_deriv h).aestronglyMeasurable.congr ?_
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun σ hσ => ?_)
      exact (hd σ (hτ.trans hσ)).deriv
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun σ hσ => ?_)
      rw [hd_eq σ hσ]
      exact (norm_sub_le _ _).trans (add_le_add (hRle σ hσ)
        (norm_pressure_slice_le (hτ.trans hσ) (S.norm_le_speed hs') x))
  have hPint : IntegrableOn P (Ioi τ) := by
    refine (hRint.sub hint).congr_fun (fun σ hσ => ?_) measurableSet_Ioi
    show R σ - h' σ = P σ
    rw [hd_eq σ hσ]; abel
  have hlim : Tendsto h atTop (𝓝 0) :=
    tendsto_heatConv_atTop (hgc.integrable_of_hasCompactSupport hgs) x
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto (hd τ hτ).continuousAt.continuousWithinAt
    (fun σ hσ => hd σ (hτ.trans hσ)) hint hlim
  rw [setIntegral_congr_fun measurableSet_Ioi hd_eq, integral_sub hRint hPint, zero_sub] at hftc
  refine ⟨hRint, ?_⟩
  show h τ = _
  have h2 := congrArg Neg.neg hftc
  rw [neg_neg] at h2
  rw [← h2]
  abel

/-- **THEOREM** (the force term depends on the force alone). With compact force, for
`s ∈ (0, T)` and `τ > 0`, `forceTerm τ s x = ∫ G_τ(x − y) f(s, y) dy +
∫_τ^∞ ∫ G_σ(x − y) ∇(∇·f)(s, y) dy dσ`, i.e. `e^{τΔ} P f(s)`. -/
theorem forceTerm_eq {L : Set Space} (hL : IsCompact L)
    (hfL : ∀ s ∈ Ioo 0 T, ∀ y ∉ L, S.f s y = 0) {s : ℝ} (hs : s ∈ Ioo 0 T) {τ : ℝ} (hτ : 0 < τ)
    (x : Space) :
    S.forceTerm τ s x = (∫ y, heatKernel τ (x - y) • S.f s y) +
      ∫ σ in Ioi τ, S.forceGradDivConv σ s x := by
  have hs' := Ioo_subset_Ico_self hs
  have hGc : Continuous (heatKernel τ) := (contDiff_heatKernel τ).continuous
  have i1 : Integrable fun y => heatKernel τ (x - y) • S.f s y :=
    integrable_kernel_smul hGc (S.fslice_contDiff s).continuous
      (hasCompactSupport_fslice hL hfL hs) x
  have i2 : Integrable fun y => heatKernel τ (x - y) • gradient (S.p s) y :=
    integrable_kernel_smul hGc (S.continuous_gradient_p hs')
      (hasCompactSupport_gradient_p_forced hL hfL hs) x
  have hp := (heatConv_gradient_p_forced hL hfL hs hτ x).2
  simp only [forceTerm, smul_sub]
  rw [integral_sub i1 i2, hp]
  abel

/-- **THEOREM** (the force bound). A force with compact spatial support gives `ForceBound`:
`‖forceTerm τ s x‖ ≤ ‖f‖_∞ + ∫_0^∞ min(A, (4πσ)^{-3/2} B) dσ` for all `τ > 0`, `s ∈ (0, T)`,
with `A = sup ‖∇(∇·f)‖` and `B` its `L¹` bound, both uniform in `s`. -/
def forceBound_of_compactForce (hF : S.CompactForce) : S.ForceBound := by
  choose L hL hfL using hF
  choose A hA0 hA using exists_bound_forceGradDiv hL hfL
  choose Fm hFm using S.f_bounded
  set B : ℝ := ∫ y, L.indicator (fun _ => A) y with hB
  have hB0 : 0 ≤ B := integral_nonneg fun y => by
    by_cases hy : y ∈ L <;> simp [hy, hA0]
  set m : ℝ → ℝ := fun σ => min A ((4 * π * σ) ^ (-(3 / 2 : ℝ)) * B) with hm
  have hm0 : ∀ σ ∈ Ioi (0 : ℝ), 0 ≤ m σ := fun σ hσ =>
    le_min hA0 (mul_nonneg (Real.rpow_nonneg (by have : (0 : ℝ) < σ := hσ; positivity) _) hB0)
  have hmeas : Measurable m := by
    refine measurable_const.min ?_
    exact ((measurable_const.mul measurable_id).pow_const _).mul_const _
  have hmint : IntegrableOn m (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    refine IntegrableOn.union ?_ ?_
    · refine (integrableOn_const (C := A) (by simp)).mono' hmeas.aestronglyMeasurable ?_
      refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun σ hσ => ?_)
      rw [Real.norm_of_nonneg (hm0 σ hσ.1)]
      exact min_le_left _ _
    · refine (((integrableOn_Ioi_rpow_of_lt (by norm_num : (-(3 / 2 : ℝ)) < -1) one_pos).const_mul
        ((4 * π) ^ (-(3 / 2 : ℝ)) * B))).mono' hmeas.aestronglyMeasurable ?_
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun σ hσ => ?_)
      have hσ0 : (0 : ℝ) < σ := zero_lt_one.trans hσ
      rw [Real.norm_of_nonneg (hm0 σ hσ0)]
      refine (min_le_right _ _).trans (le_of_eq ?_)
      rw [rpow_heat_eq hσ0]
      ring
  have hRle : ∀ s ∈ Ioo 0 T, ∀ σ > 0, ∀ x, ‖S.forceGradDivConv σ s x‖ ≤ m σ := by
    intro s hs σ hσ x
    refine le_min (norm_heatConv_le hσ (hA s hs) x) ?_
    have hdc := S.continuous_forceGradDiv s
    have hds := hasCompactSupport_forceGradDiv hL hfL hs
    refine (norm_heatConv_le_L1 hσ (hdc.integrable_of_hasCompactSupport hds) x).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by positivity) _)
    refine integral_mono (hdc.integrable_of_hasCompactSupport hds).norm
      (integrable_indicator_const hL) fun y => ?_
    by_cases hy : y ∈ L
    · simpa [hy] using hA s hs y
    · simp [hy, forceGradDiv_eq_zero hL hfL hs hy]
  refine
    { F := max Fm 0 + ∫ σ in Ioi 0, m σ
      F_nonneg := add_nonneg (le_max_right _ _) (setIntegral_nonneg measurableSet_Ioi
        fun σ hσ => hm0 σ hσ)
      bound := fun τ hτ s hs x => ?_ }
  rw [forceTerm_eq hL hfL hs hτ x]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact norm_heatConv_le hτ (fun y => (hFm s y).trans (le_max_left _ _)) x
  · have hsub : Ioi τ ⊆ Ioi 0 := Ioi_subset_Ioi hτ.le
    calc ‖∫ σ in Ioi τ, S.forceGradDivConv σ s x‖ ≤ ∫ σ in Ioi τ, m σ :=
          norm_integral_le_of_norm_le (hmint.mono_set hsub)
            ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun σ hσ =>
              hRle s hs σ (hτ.trans hσ) x))
      _ ≤ ∫ σ in Ioi 0, m σ :=
          setIntegral_mono_set hmint
            ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hm0))
            (Eventually.of_forall hsub)

end Solution

/-- **THEOREM** (Leray's lower bound for forced solutions, no analytic hypothesis). If the force
has compact spatial support uniformly in time and `‖u(t)‖_∞` is unbounded as `t → T⁻`, then
`√(c₀ ν / (T − t)) ≤ ‖u(t)‖_∞` on some `[t₁, T)`, `c₀ = 1/(256 · 1800)`. -/
theorem leray_lower_bound_forced_unconditional {ν T : ℝ} (S : Solution ν T)
    (hF : S.CompactForce) (hblow : UnboundedNear S.speed T) :
    ∃ t₁ ∈ Ico 0 T, ∀ t ∈ Ico t₁ T,
      Real.sqrt (bootConst oseenConst * ν / (T - t)) ≤ S.speed t :=
  leray_lower_bound_forced S (S.forceBound_of_compactForce hF) hblow

/-- **THEOREM** (Leray's lower bound for OpenAI's force class). A force with compact support in
space-time: the conclusion of `leray_lower_bound_forced_unconditional`. -/
theorem leray_lower_bound_of_hasCompactSupport {ν T : ℝ} (S : Solution ν T)
    (hf : HasCompactSupport fun z : ℝ × Space => S.f z.1 z.2) (hblow : UnboundedNear S.speed T) :
    ∃ t₁ ∈ Ico 0 T, ∀ t ∈ Ico t₁ T,
      Real.sqrt (bootConst oseenConst * ν / (T - t)) ≤ S.speed t :=
  leray_lower_bound_forced_unconditional S (S.compactForce_of_hasCompactSupport hf) hblow

end

end Unification.Leray

#print axioms Unification.Leray.hasDerivAt_heatConv_sigma
#print axioms Unification.Leray.Solution.hasCompactSupport_gradient_p_forced
#print axioms Unification.Leray.Solution.conv_fderiv_dir_force
#print axioms Unification.Leray.Solution.heatConv_gradient_p_deriv_forced
#print axioms Unification.Leray.Solution.heatConv_gradient_p_forced
#print axioms Unification.Leray.Solution.forceTerm_eq
#print axioms Unification.Leray.Solution.forceBound_of_compactForce
#print axioms Unification.Leray.leray_lower_bound_forced_unconditional
#print axioms Unification.Leray.leray_lower_bound_of_hasCompactSupport
