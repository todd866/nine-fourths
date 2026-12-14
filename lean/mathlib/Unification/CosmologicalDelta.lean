import Unification.SliceVsContainerDelta
import Unification.CosmicWebAlphabet
import Unification.Foundations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Matter-fraction identities, growth comparison, and logarithmic slope bounds

For positive `a, Ωm₀` and `0 ≤ ε < 3(1 − Ωm₀)`, the model matter fractions have ratio
`1 - ε/3`.

For `ε > 0` in this range the clustering fraction is smaller. Suppose the two growth
rates are differentiable at every point of `[x₀, x₁]`, where `x₀ < x₁`, and solve the
corresponding Riccati equations there with a common continuous coefficient `μ`.
Then `f_s(x₀) ≤ f_g(x₀)` gives `f_s < f_g` on `(x₀, x₁]`. For positive differentiable
amplitudes on the closed interval with logarithmic derivatives `f_s, f_g` and
`δ_s(x₀) ≤ δ_g(x₀)`, this rate ordering gives `δ_s < δ_g` on `(x₀, x₁]`. The product
inequality `f_s δ_s < f_g δ_g` holds there wherever `0 < f_s`.

For constant positive `ε` in the same range, the matter deficit equals both `1 + w_inf`
and `(2/3)(q_inf + 1)` for the stipulated expressions `w_inf = −1 + ε/3` and
`q_inf = −1 + ε/2`. Equal positive matter fractions give zero deficit, incompatible
with `1 + w_inf > 0`. An observational comparison would require a separate link to
`S₈` and a justification of the proposed limiting values.

For a sign-invariant probability measure with zero singular mass, the filament and node
probabilities sum to one half. A Gaussian ensemble is a possible application once both
measure assumptions are verified. The local CPL theorem assumes that the prescribed
fraction starts at this combined mass. With positive normalization, a positive
differentiable fraction, dust, positive effective Λ, temperature matching, heat balance
and zero continuity leak at `t`, the proxy `w_fn(t)` equals the effective equation of
state there and exceeds `−1`. The local slope uses `w_fn′(t)`. The separate result for
the effective equation of state's derivative assumes temperature matching, heat balance
and zero continuity leak throughout a neighborhood of `t`.

For `H₀, Ωm₀ > 0` and constant `0 < ε₀ < 3(1 − Ωm₀)`, the closed-form `matterSliceEOS`
decreases strictly on positive scale factors. Separately, a differentiable fraction
`0 < f ≤ 1` on `[a₀, 2a₀]` starting at `f(a₀) = 1/2` with `a₀ > 0` has no uniform lower
bound above one on its logarithmic slope. This allows steeper growth at individual points.
-/

namespace Unification.CosmologicalDelta

open Filter Topology

/-! ## Growth comparison -/

section GrowthSuppression

/-- True 4D clustering matter fraction `Ω_m,true(a) = Ωm₀ a⁻³ / (H(a)/H₀)²`. -/
noncomputable def omegaM_true (Ωm₀ ε a : ℝ) : ℝ :=
  Ωm₀ * a ^ (-3 : ℝ) / SliceVsContainerDelta.matterSliceH2 1 Ωm₀ ε a

/-- Apparent high-`z` geometric matter fraction `Ω_m,geom(a) = (Ωm₀/(1 - ε/3)) a⁻³ / (H(a)/H₀)²`. -/
noncomputable def omegaM_geom_eff (Ωm₀ ε a : ℝ) : ℝ :=
  (Ωm₀ / (1 - ε / 3)) * a ^ (-3 : ℝ) / SliceVsContainerDelta.matterSliceH2 1 Ωm₀ ε a

theorem matterSliceH2_pos_of_subcritical {H₀ Ωm₀ ε a : ℝ} (hH₀ : 0 < H₀) (hΩ : 0 < Ωm₀)
    (hsub : ε < 3 * (1 - Ωm₀)) (ha : 0 < a) :
    0 < SliceVsContainerDelta.matterSliceH2 H₀ Ωm₀ ε a := by
  have h1ε : 0 < 1 - ε / 3 := by linarith
  have hA : 0 < Ωm₀ / (1 - ε / 3) := div_pos hΩ h1ε
  have hB : 0 ≤ 1 - Ωm₀ / (1 - ε / 3) := by
    rw [sub_nonneg, div_le_one h1ε]
    linarith
  have ha3 : 0 < a ^ (-3 : ℝ) := Real.rpow_pos_of_pos ha _
  have hae : 0 < a ^ (-ε) := Real.rpow_pos_of_pos ha _
  unfold SliceVsContainerDelta.matterSliceH2
  have h1 : 0 < (Ωm₀ / (1 - ε / 3)) * a ^ (-3 : ℝ) := mul_pos hA ha3
  have h2 : 0 ≤ (1 - Ωm₀ / (1 - ε / 3)) * a ^ (-ε) := mul_nonneg hB hae.le
  positivity

private theorem matterSliceH2_pos_legacy {H₀ Ωm₀ ε a : ℝ} (hH₀ : 0 < H₀) (hΩ : 0 < Ωm₀)
    (_hε0 : 0 ≤ ε) (hsub : ε < 3 * (1 - Ωm₀)) (ha : 0 < a) :
    0 < SliceVsContainerDelta.matterSliceH2 H₀ Ωm₀ ε a :=
  matterSliceH2_pos_of_subcritical hH₀ hΩ hsub ha

/-- For positive `Ωm₀, a` and `0 ≤ ε < 3 (1 − Ωm₀)`, the defined matter fractions have
ratio `1 − ε/3` and positive numerator. For `ε > 0` the numerator is smaller than the denominator. -/
theorem clustering_to_geometry_exact_ratio {Ωm₀ ε a : ℝ} (hΩ : 0 < Ωm₀)
    (hε0 : 0 ≤ ε) (hsub : ε < 3 * (1 - Ωm₀)) (ha : 0 < a) :
    omegaM_true Ωm₀ ε a / omegaM_geom_eff Ωm₀ ε a = 1 - ε / 3 ∧
    0 < omegaM_true Ωm₀ ε a ∧
    (0 < ε → omegaM_true Ωm₀ ε a < omegaM_geom_eff Ωm₀ ε a) := by
  have h1ε : 0 < 1 - ε / 3 := by linarith
  have hH2_pos : 0 < SliceVsContainerDelta.matterSliceH2 1 Ωm₀ ε a :=
    matterSliceH2_pos_of_subcritical one_pos hΩ hsub ha
  have ha3 : 0 < a ^ (-3 : ℝ) := Real.rpow_pos_of_pos ha _
  have htrue_pos : 0 < omegaM_true Ωm₀ ε a := by
    unfold omegaM_true
    positivity
  have hratio : omegaM_true Ωm₀ ε a / omegaM_geom_eff Ωm₀ ε a = 1 - ε / 3 := by
    unfold omegaM_true omegaM_geom_eff
    field_simp [hH2_pos.ne', ha3.ne', hΩ.ne', h1ε.ne']
  refine ⟨hratio, htrue_pos, fun hε_pos => ?_⟩
  have hgeom_pos : 0 < omegaM_geom_eff Ωm₀ ε a := by
    unfold omegaM_geom_eff
    positivity
  have hlt1 : omegaM_true Ωm₀ ε a / omegaM_geom_eff Ωm₀ ε a < 1 := by
    rw [hratio]
    linarith
  exact (div_lt_one hgeom_pos).mp hlt1

/-- For `x₀ < x₁`, suppose two differentiable solutions satisfy the Riccati equations with
the same continuous coefficient `μ` on `[x₀, x₁]`. If `Ω_s < Ω_g` there and the initial rates
satisfy `f_s(x₀) ≤ f_g(x₀)`, then `f_s < f_g` on `(x₀, x₁]`. -/
theorem riccati_growth_strict_suppression {x₀ x₁ : ℝ} (hx01 : x₀ < x₁)
    {μ Ω_s Ω_g f_s f_g : ℝ → ℝ}
    (hμ_cont : ContinuousOn μ (Set.Icc x₀ x₁))
    (hf_s_diff : ∀ x ∈ Set.Icc x₀ x₁, DifferentiableAt ℝ f_s x)
    (hf_g_diff : ∀ x ∈ Set.Icc x₀ x₁, DifferentiableAt ℝ f_g x)
    (hΩ_lt : ∀ x ∈ Set.Icc x₀ x₁, Ω_s x < Ω_g x)
    (hODE_s : ∀ x ∈ Set.Icc x₀ x₁, deriv f_s x + (f_s x) ^ 2 + μ x * f_s x = (3 / 2) * Ω_s x)
    (hODE_g : ∀ x ∈ Set.Icc x₀ x₁, deriv f_g x + (f_g x) ^ 2 + μ x * f_g x = (3 / 2) * Ω_g x)
    (hinit : f_s x₀ ≤ f_g x₀) :
    ∀ x ∈ Set.Ioc x₀ x₁, f_s x < f_g x := by
  let d : ℝ → ℝ := fun x => f_g x - f_s x
  let p : ℝ → ℝ := fun x => f_g x + f_s x + μ x
  have hd_diff : ∀ x ∈ Set.Icc x₀ x₁, DifferentiableAt ℝ d x := fun x hx =>
    (hf_g_diff x hx).sub (hf_s_diff x hx)
  have hp_cont : ContinuousOn p (Set.Icc x₀ x₁) := by
    have hfg : ContinuousOn (fun x => f_g x + f_s x) (Set.Icc x₀ x₁) :=
      fun x hx => ((hf_g_diff x hx).continuousAt.add (hf_s_diff x hx).continuousAt).continuousWithinAt
    exact hfg.add hμ_cont
  obtain ⟨m, _, hm_min⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hx01.le) hp_cont
  let K : ℝ := p m
  have hK_le : ∀ x ∈ Set.Icc x₀ x₁, K ≤ p x := fun x hx => hm_min hx
  let h : ℝ → ℝ := fun x => Real.exp (K * x) * d x
  have hh_deriv : ∀ x ∈ Set.Icc x₀ x₁,
      HasDerivAt h
        (Real.exp (K * x) * ((K - p x) * d x + (3 / 2) * (Ω_g x - Ω_s x))) x := by
    intro x hx
    have hexp : HasDerivAt (fun t : ℝ => Real.exp (K * t)) (Real.exp (K * x) * K) x := by
      have hlin : HasDerivAt (fun t : ℝ => K * t) K x := by
        simpa using (hasDerivAt_id x).const_mul K
      exact hlin.exp
    have hprod := hexp.mul (hd_diff x hx).hasDerivAt
    have hd'_eq : deriv d x = (3 / 2) * (Ω_g x - Ω_s x) - p x * d x := by
      have hderiv_sub : deriv d x = deriv f_g x - deriv f_s x :=
        deriv_sub (hf_g_diff x hx) (hf_s_diff x hx)
      have hg' : deriv f_g x = (3 / 2) * Ω_g x - (f_g x) ^ 2 - μ x * f_g x := by
        linarith [hODE_g x hx]
      have hs' : deriv f_s x = (3 / 2) * Ω_s x - (f_s x) ^ 2 - μ x * f_s x := by
        linarith [hODE_s x hx]
      rw [hderiv_sub, hg', hs']
      dsimp [p, d]
      ring
    convert hprod using 1
    rw [hd'_eq]
    ring
  have hh_deriv_pos_of_nonpos : ∀ x ∈ Set.Icc x₀ x₁, h x ≤ 0 → 0 < deriv h x := by
    intro x hx hx_le
    have hexp_pos : 0 < Real.exp (K * x) := Real.exp_pos _
    have hd_nonpos : d x ≤ 0 := by
      by_contra hpos
      push Not at hpos
      have hmul_pos : 0 < h x := mul_pos hexp_pos hpos
      linarith
    have hKp : K - p x ≤ 0 := sub_nonpos.mpr (hK_le x hx)
    have hterm1 : 0 ≤ (K - p x) * d x := mul_nonneg_of_nonpos_of_nonpos hKp hd_nonpos
    have hterm2 : 0 < (3 / 2 : ℝ) * (Ω_g x - Ω_s x) :=
      mul_pos (by norm_num) (sub_pos.mpr (hΩ_lt x hx))
    rw [(hh_deriv x hx).deriv]
    exact mul_pos hexp_pos (by linarith)
  intro x hx
  have hx_mem : x ∈ Set.Icc x₀ x₁ := ⟨hx.1.le, hx.2⟩
  have hexp_x : 0 < Real.exp (K * x) := Real.exp_pos _
  suffices hh_pos : 0 < h x by
    by_contra hle
    push Not at hle
    have hd_nonpos : d x ≤ 0 := sub_nonpos.mpr hle
    have : h x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hexp_x.le hd_nonpos
    linarith
  by_contra hx_nonpos
  push Not at hx_nonpos
  have hh_x0_nonneg : 0 ≤ h x₀ := mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hinit)
  have hx0_mem : x₀ ∈ Set.Icc x₀ x₁ := ⟨le_rfl, hx01.le⟩
  have exists_pos_left : ∃ a₀ ∈ Set.Ico x₀ x, 0 < h a₀ := by
    rcases lt_or_eq_of_le hh_x0_nonneg with hpos0 | heq0
    · exact ⟨x₀, ⟨le_rfl, hx.1⟩, hpos0⟩
    · have hderiv0_pos : 0 < deriv h x₀ := hh_deriv_pos_of_nonpos x₀ hx0_mem heq0.symm.le
      have hderiv0_at : HasDerivAt h (deriv h x₀) x₀ :=
        (hh_deriv x₀ hx0_mem).differentiableAt.hasDerivAt
      have hslope : Tendsto (slope h x₀) (𝓝[>] x₀) (𝓝 (deriv h x₀)) :=
        (hasDerivAt_iff_tendsto_slope.mp hderiv0_at).mono_left
          (nhdsWithin_mono x₀ fun y (hy : y ∈ Set.Ioi x₀) => ne_of_gt hy)
      have hev_pos : ∀ᶠ y in 𝓝[>] x₀, 0 < slope h x₀ y := hslope (Ioi_mem_nhds hderiv0_pos)
      have hev_lt : ∀ᶠ y in 𝓝[>] x₀, y < x := nhdsWithin_le_nhds (Iio_mem_nhds hx.1)
      have hev_gt : ∀ᶠ y in 𝓝[>] x₀, x₀ < y := self_mem_nhdsWithin
      obtain ⟨a₀, ⟨ha0_slope, ha0_lt⟩, ha0_gt⟩ := ((hev_pos.and hev_lt).and hev_gt).exists
      have hsub_pos : 0 < a₀ - x₀ := sub_pos.mpr ha0_gt
      have ha0_pos : 0 < h a₀ := by
        rw [slope_def_field] at ha0_slope
        have hnum_pos : 0 < h a₀ - h x₀ := by
          have := (lt_div_iff₀ hsub_pos).mp (by simpa using ha0_slope)
          linarith
        linarith [heq0]
      exact ⟨a₀, ⟨ha0_gt.le, ha0_lt⟩, ha0_pos⟩
  obtain ⟨a₀, ha₀_mem, ha₀_pos⟩ := exists_pos_left
  have ha0x_lt : a₀ < x := ha₀_mem.2
  have hIcc_sub : Set.Icc a₀ x ⊆ Set.Icc x₀ x₁ := fun z hz =>
    ⟨ha₀_mem.1.trans hz.1, hz.2.trans hx.2⟩
  have hh_cont : ContinuousOn h (Set.Icc a₀ x) := fun z hz =>
    (hh_deriv z (hIcc_sub hz)).continuousAt.continuousWithinAt
  obtain ⟨c, hc_mem, hc_min⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr ha0x_lt.le) hh_cont
  have hc_le_x : h c ≤ h x := hc_min ⟨ha0x_lt.le, le_rfl⟩
  have hc_nonpos : h c ≤ 0 := hc_le_x.trans hx_nonpos
  have hc_ne_a0 : c ≠ a₀ := fun hca => by
    rw [hca] at hc_nonpos
    linarith
  have ha0_lt_c : a₀ < c := lt_of_le_of_ne hc_mem.1 hc_ne_a0.symm
  have hc_deriv_pos : 0 < deriv h c := hh_deriv_pos_of_nonpos c (hIcc_sub hc_mem) hc_nonpos
  have hc_deriv_at : HasDerivAt h (deriv h c) c :=
    (hh_deriv c (hIcc_sub hc_mem)).differentiableAt.hasDerivAt
  have hslope_left : Tendsto (slope h c) (𝓝[<] c) (𝓝 (deriv h c)) :=
    (hasDerivAt_iff_tendsto_slope.mp hc_deriv_at).mono_left
      (nhdsWithin_mono c fun y (hy : y ∈ Set.Iio c) => ne_of_lt hy)
  have hev_nonpos : ∀ᶠ y in 𝓝[<] c, slope h c y ≤ 0 := by
    have hIoo_mem : Set.Ioo a₀ c ∈ 𝓝[<] c := Ioo_mem_nhdsLT ha0_lt_c
    filter_upwards [hIoo_mem] with y hy
    have hy_mem : y ∈ Set.Icc a₀ x := ⟨hy.1.le, hy.2.le.trans hc_mem.2⟩
    have hcy : 0 ≤ h y - h c := sub_nonneg.mpr (hc_min hy_mem)
    have hyc : y - c < 0 := sub_neg.mpr hy.2
    rw [slope_def_field]
    exact div_nonpos_of_nonneg_of_nonpos hcy hyc.le
  have hderiv_nonpos : deriv h c ≤ 0 := le_of_tendsto hslope_left hev_nonpos
  linarith

/-- For positive differentiable amplitudes with logarithmic derivatives `f_s, f_g`, ordered
initial amplitudes and `f_s < f_g` on `(x₀, x₁]` imply `δ_s < δ_g` there. At each point
where `0 < f_s`, also `f_s δ_s < f_g δ_g`. -/
theorem growth_amplitude_lt_of_log_deriv_lt {x₀ x₁ : ℝ} (hx01 : x₀ < x₁)
    {δ_s δ_g f_s f_g : ℝ → ℝ}
    (hδs_pos : ∀ x ∈ Set.Icc x₀ x₁, 0 < δ_s x)
    (hδg_pos : ∀ x ∈ Set.Icc x₀ x₁, 0 < δ_g x)
    (hδs_diff : ∀ x ∈ Set.Icc x₀ x₁, DifferentiableAt ℝ δ_s x)
    (hδg_diff : ∀ x ∈ Set.Icc x₀ x₁, DifferentiableAt ℝ δ_g x)
    (hlogs : ∀ x ∈ Set.Icc x₀ x₁, deriv (fun t => Real.log (δ_s t)) x = f_s x)
    (hlogg : ∀ x ∈ Set.Icc x₀ x₁, deriv (fun t => Real.log (δ_g t)) x = f_g x)
    (hf_lt : ∀ x ∈ Set.Ioc x₀ x₁, f_s x < f_g x)
    (hinit : δ_s x₀ ≤ δ_g x₀) :
    ∀ x ∈ Set.Ioc x₀ x₁, δ_s x < δ_g x ∧ (0 < f_s x → f_s x * δ_s x < f_g x * δ_g x) := by
  let g : ℝ → ℝ := fun x => Real.log (δ_g x) - Real.log (δ_s x)
  have hg_diff : ∀ x ∈ Set.Icc x₀ x₁,
      HasDerivAt g (f_g x - f_s x) x := by
    intro x hx
    have hlogg_at : HasDerivAt (fun t => Real.log (δ_g t)) (deriv (fun t => Real.log (δ_g t)) x) x :=
      ((hδg_diff x hx).hasDerivAt.log (hδg_pos x hx).ne').differentiableAt.hasDerivAt
    have hlogs_at : HasDerivAt (fun t => Real.log (δ_s t)) (deriv (fun t => Real.log (δ_s t)) x) x :=
      ((hδs_diff x hx).hasDerivAt.log (hδs_pos x hx).ne').differentiableAt.hasDerivAt
    rw [hlogg x hx] at hlogg_at
    rw [hlogs x hx] at hlogs_at
    exact hlogg_at.sub hlogs_at
  have hg_mono : StrictMonoOn g (Set.Icc x₀ x₁) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc x₀ x₁)
    · intro x hx
      exact (hg_diff x hx).continuousAt.continuousWithinAt
    · rw [interior_Icc]
      intro x hx
      rw [(hg_diff x ⟨hx.1.le, hx.2.le⟩).deriv]
      exact sub_pos.mpr (hf_lt x ⟨hx.1, hx.2.le⟩)
  intro x hx
  have hg0 : 0 ≤ g x₀ := sub_nonneg.mpr (Real.log_le_log (hδs_pos x₀ ⟨le_rfl, hx01.le⟩) hinit)
  have hg_lt : g x₀ < g x := hg_mono ⟨le_rfl, hx01.le⟩ ⟨hx.1.le, hx.2⟩ hx.1
  have hlog_lt : Real.log (δ_s x) < Real.log (δ_g x) := by
    dsimp [g] at hg0 hg_lt
    linarith
  have hδ_lt : δ_s x < δ_g x :=
    (Real.log_lt_log_iff (hδs_pos x ⟨hx.1.le, hx.2⟩) (hδg_pos x ⟨hx.1.le, hx.2⟩)).mp hlog_lt
  refine ⟨hδ_lt, fun hfs_pos => ?_⟩
  have hfs_lt : f_s x < f_g x := hf_lt x hx
  exact mul_lt_mul' hfs_lt.le hδ_lt (hδs_pos x ⟨hx.1.le, hx.2⟩).le (hfs_pos.trans hfs_lt)

/-- Suppose `Ωm₀ > 0` and `0 < ε < 3 (1 − Ωm₀)`. On `[x₀, x₁]`, let differentiable rates
solve the two matter-fraction Riccati equations at `a = exp x` with a common continuous `μ`.
Let the amplitudes be positive and differentiable with logarithmic derivatives equal to
their respective rates. If the initial rates and amplitudes are weakly ordered, then `f_s < f_g`
and `δ_s < δ_g` on `(x₀, x₁]`. There `f_s δ_s < f_g δ_g` wherever `0 < f_s`. -/
theorem matterSlice_strict_growth_suppression {Ωm₀ ε x₀ x₁ : ℝ} (hx01 : x₀ < x₁)
    (hΩ : 0 < Ωm₀) (hε : 0 < ε) (hsub : ε < 3 * (1 - Ωm₀))
    {μ f_s f_g δ_s δ_g : ℝ → ℝ}
    (hμ_cont : ContinuousOn μ (Set.Icc x₀ x₁))
    (hf_s_diff : ∀ x ∈ Set.Icc x₀ x₁, DifferentiableAt ℝ f_s x)
    (hf_g_diff : ∀ x ∈ Set.Icc x₀ x₁, DifferentiableAt ℝ f_g x)
    (hODE_s : ∀ x ∈ Set.Icc x₀ x₁,
      deriv f_s x + (f_s x) ^ 2 + μ x * f_s x =
        (3 / 2) * omegaM_true Ωm₀ ε (Real.exp x))
    (hODE_g : ∀ x ∈ Set.Icc x₀ x₁,
      deriv f_g x + (f_g x) ^ 2 + μ x * f_g x =
        (3 / 2) * omegaM_geom_eff Ωm₀ ε (Real.exp x))
    (hf_init : f_s x₀ ≤ f_g x₀)
    (hδs_pos : ∀ x ∈ Set.Icc x₀ x₁, 0 < δ_s x)
    (hδg_pos : ∀ x ∈ Set.Icc x₀ x₁, 0 < δ_g x)
    (hδs_diff : ∀ x ∈ Set.Icc x₀ x₁, DifferentiableAt ℝ δ_s x)
    (hδg_diff : ∀ x ∈ Set.Icc x₀ x₁, DifferentiableAt ℝ δ_g x)
    (hlogs : ∀ x ∈ Set.Icc x₀ x₁, deriv (fun t => Real.log (δ_s t)) x = f_s x)
    (hlogg : ∀ x ∈ Set.Icc x₀ x₁, deriv (fun t => Real.log (δ_g t)) x = f_g x)
    (hδ_init : δ_s x₀ ≤ δ_g x₀) :
    ∀ x ∈ Set.Ioc x₀ x₁,
      f_s x < f_g x ∧ δ_s x < δ_g x ∧ (0 < f_s x → f_s x * δ_s x < f_g x * δ_g x) := by
  have hΩ_lt : ∀ x ∈ Set.Icc x₀ x₁,
      omegaM_true Ωm₀ ε (Real.exp x) < omegaM_geom_eff Ωm₀ ε (Real.exp x) :=
    fun x _ => (clustering_to_geometry_exact_ratio hΩ hε.le hsub (Real.exp_pos x)).2.2 hε
  have hf_lt := riccati_growth_strict_suppression hx01 hμ_cont hf_s_diff hf_g_diff
    hΩ_lt hODE_s hODE_g hf_init
  have hδ_lt := growth_amplitude_lt_of_log_deriv_lt hx01 hδs_pos hδg_pos
    hδs_diff hδg_diff hlogs hlogg hf_lt hδ_init
  intro x hx
  exact ⟨hf_lt x hx, hδ_lt x hx⟩

@[deprecated matterSliceH2_pos_of_subcritical (since := "2026-12-11")]
alias matterSliceH2_pos_of_nonneg := matterSliceH2_pos_legacy

@[deprecated growth_amplitude_lt_of_log_deriv_lt (since := "2026-12-11")]
alias slice_strictly_suppresses_growth_amplitude := growth_amplitude_lt_of_log_deriv_lt

end GrowthSuppression

/-! ## Matter-fraction identities -/

section ConsistencyTriangle

/-- For constant `ε` in the stated range, set `w_inf = −1 + ε/3` and `q_inf = −1 + ε/2`.
Then `1 − omegaM_true / omegaM_geom_eff = 1 + w_inf = (2/3)(q_inf + 1)` is positive. -/
theorem slice_parameter_free_consistency_triangle {Ωm₀ ε a : ℝ}
    (hΩ : 0 < Ωm₀) (hε : 0 < ε) (hsub : ε < 3 * (1 - Ωm₀)) (ha : 0 < a) :
    let w_inf := -1 + ε / 3
    let q_inf := -1 + ε / 2
    1 - omegaM_true Ωm₀ ε a / omegaM_geom_eff Ωm₀ ε a = 1 + w_inf ∧
    1 + w_inf = (2 / 3 : ℝ) * (q_inf + 1) ∧
    0 < 1 - omegaM_true Ωm₀ ε a / omegaM_geom_eff Ωm₀ ε a := by
  have hratio := (clustering_to_geometry_exact_ratio hΩ hε.le hsub ha).1
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- Equal matter fractions with positive denominator give zero deficit, so the deficit
differs from `1 + w_inf` whenever `−1 < w_inf`. -/
theorem equal_matter_fractions_violate_deficit_identity
    {Ωm_clust Ωm_geom w_inf : ℝ} (hgeom_pos : 0 < Ωm_geom)
    (heq : Ωm_clust = Ωm_geom) (hw : 0 < 1 + w_inf) :
    1 - Ωm_clust / Ωm_geom ≠ 1 + w_inf := by
  rw [heq, div_self hgeom_pos.ne', sub_self]
  linarith

@[deprecated equal_matter_fractions_violate_deficit_identity (since := "2026-12-11")]
theorem container_quintessence_violates_slice_triangle
    {Ωm_clust Ωm_geom w_inf : ℝ} (hgeom_pos : 0 < Ωm_geom)
    (huncoupled : Ωm_clust = Ωm_geom) (hthaw : 0 < 1 + w_inf) :
    1 - Ωm_clust / Ωm_geom ≠ 1 + w_inf :=
  equal_matter_fractions_violate_deficit_identity hgeom_pos huncoupled hthaw

end ConsistencyTriangle

/-! ## Logarithmic slope bounds -/

section CosmicWebBridge

/-- For a sign-invariant probability measure on `Sym3` that gives the singular set measure
zero, the filament and node probabilities sum to one half. -/
theorem filament_add_node_mass_eq_half
    (μ : MeasureTheory.Measure Unification.CosmicWebAlphabet.Sym3)
    [MeasureTheory.IsProbabilityMeasure μ]
    (hneg : MeasureTheory.Measure.map (Neg.neg : Unification.CosmicWebAlphabet.Sym3 →
      Unification.CosmicWebAlphabet.Sym3) μ = μ)
    (hsing : μ Unification.CosmicWebAlphabet.singularSet = 0) :
    (μ (Unification.CosmicWebAlphabet.classSet .filament)).toReal +
      (μ (Unification.CosmicWebAlphabet.classSet .node)).toReal = 1 / 2 := by
  have hf := Unification.CosmicWebAlphabet.measure_wall_eq_filament μ hneg hsing
  have hn := Unification.CosmicWebAlphabet.measure_void_eq_node μ hneg hsing
  have hvw := Unification.CosmicWebAlphabet.measure_toReal_void_add_wall_eq_half μ hneg hsing
  rw [← hf, ← hn]
  linarith

/-- Define `ε(t) = 2 ε₀ f_coll(t)`, so `ε(t) = ε₀` whenever `f_coll(t) = 1/2`. -/
noncomputable def webWeightedEpsilon (ε₀ : ℝ) (f_coll : ℝ → ℝ) (t : ℝ) : ℝ :=
  ε₀ * (f_coll t / (1 / 2 : ℝ))

/-- Multiplication by the positive normalization factor preserves the fractional growth rate. -/
theorem webWeightedEpsilon_fractional_rate {ε₀ H t f' : ℝ} {f : ℝ → ℝ}
    (hε₀ : 0 < ε₀) (hH : 0 < H) (hf : 0 < f t) (hd : HasDerivAt f f' t) :
    deriv (webWeightedEpsilon ε₀ f) t / (H * webWeightedEpsilon ε₀ f t) = f' / (H * f t) := by
  have hdε := (hd.div_const (1 / 2 : ℝ)).const_mul ε₀
  unfold webWeightedEpsilon
  rw [hdε.deriv]
  field_simp [hε₀.ne', hH.ne', hf.ne']

/-- For a sign-invariant probability measure with zero singular mass, the combined filament
and node mass is one half. Assuming the prescribed fraction starts at this mass gives
`ε(t₀) = ε₀`. Suppose `ε₀ > 0` and the fraction is positive and differentiable at `t`. Under
the temperature, balance, continuity and dust hypotheses at `t`, with positive effective
Λ there, the prescribed `w_fn(t)` equals the effective equation of state and exceeds
`−1`. For `wₐ = −w_fn′(t)/H(t)`, the two thresholds characterize `wₐ < 0` and
`w₀ + wₐ < −1` at that time. -/
theorem web_weighted_epsilon_local_cpl_thresholds {Cell : Type*}
    (μ : MeasureTheory.Measure Unification.CosmicWebAlphabet.Sym3)
    [MeasureTheory.IsProbabilityMeasure μ]
    (hneg : MeasureTheory.Measure.map (Neg.neg : Unification.CosmicWebAlphabet.Sym3 →
      Unification.CosmicWebAlphabet.Sym3) μ = μ)
    (hsing : μ Unification.CosmicWebAlphabet.singularSet = 0)
    {pc : BlackHole.PhysicalConstants} (U : SliceVsContainerDelta.DiffFLRW pc) (t₀ t : ℝ)
    (reg : Registration.Registrar Cell)
    (hTemp : reg.kT = (Cosmology.apparentBath U.toFLRWHistory t).kT)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (f_coll : ℝ → ℝ) {f_coll' : ℝ}
    (hf_init : f_coll t₀ =
      (μ (Unification.CosmicWebAlphabet.classSet .filament)).toReal +
      (μ (Unification.CosmicWebAlphabet.classSet .node)).toReal)
    (hf_deriv : HasDerivAt f_coll f_coll' t) (hf_pos : 0 < f_coll t)
    (hBalance : reg.minHeat (deriv (Cosmology.apparentBits U.toFLRWHistory) t) =
      Cosmology.apparentHeatFlux U.toFLRWHistory t +
        reg.minHeat (webWeightedEpsilon ε₀ f_coll t * (U.H t * Cosmology.apparentBits U.toFLRWHistory t)))
    (hcont : SliceVsContainerDelta.continuityLeak U t = 0)
    (hp : U.p t = 0)
    (hLam : 0 < SliceVsContainerDelta.effectiveLambda U t) :
    let ε := webWeightedEpsilon ε₀ f_coll
    let w_fn : ℝ → ℝ := fun s => -1 + ε s / (3 * SliceVsContainerDelta.omegaLambda U s)
    let w₀ : ℝ := w_fn t
    let wₐ : ℝ := -(deriv w_fn t / U.H t)
    let p_coll : ℝ := f_coll' / (U.H t * f_coll t)
    ((μ (Unification.CosmicWebAlphabet.classSet .filament)).toReal +
      (μ (Unification.CosmicWebAlphabet.classSet .node)).toReal = 1 / 2 ∧
      ε t₀ = ε₀) ∧
    (w₀ = SliceVsContainerDelta.effectiveDarkEnergyEOS U t ∧ -1 < w₀) ∧
    wₐ = -(1 + w₀) * (p_coll + 3 * w₀ * (1 - SliceVsContainerDelta.omegaLambda U t)) ∧
    (wₐ < 0 ↔ -3 * w₀ * (1 - SliceVsContainerDelta.omegaLambda U t) < p_coll) ∧
    (w₀ + wₐ < -1 ↔ 1 - 3 * w₀ * (1 - SliceVsContainerDelta.omegaLambda U t) < p_coll) ∧
    (1 - 3 * w₀ * (1 - SliceVsContainerDelta.omegaLambda U t) < p_coll →
      -1 < w₀ ∧ wₐ < 0 ∧ w₀ + wₐ < -1) := by
  have hhalf := filament_add_node_mass_eq_half μ hneg hsing
  have hε_t0 : webWeightedEpsilon ε₀ f_coll t₀ = ε₀ := by
    unfold webWeightedEpsilon
    rw [hf_init, hhalf]
    ring
  have hε_pos : 0 < webWeightedEpsilon ε₀ f_coll t := by
    unfold webWeightedEpsilon
    positivity
  have hε_deriv : HasDerivAt (webWeightedEpsilon ε₀ f_coll) (ε₀ * (f_coll' / (1 / 2 : ℝ))) t := by
    unfold webWeightedEpsilon
    exact (hf_deriv.div_const (1 / 2 : ℝ)).const_mul ε₀
  have hdym := SliceVsContainerDelta.dynamic_slice_cpl_slope_and_mirage U t reg hTemp
    (webWeightedEpsilon ε₀ f_coll) hε_deriv hε_pos hBalance hcont hp hLam
  have hp_eq :
      ε₀ * (f_coll' / (1 / 2 : ℝ)) / (U.H t * webWeightedEpsilon ε₀ f_coll t) =
        f_coll' / (U.H t * f_coll t) := by
    rw [← hε_deriv.deriv]
    exact webWeightedEpsilon_fractional_rate hε₀ (U.hH_pos t) hf_pos hf_deriv
  obtain ⟨⟨hw0_eos, hw0_gt⟩, hwa_eq, hthaw_iff, hmir_iff, hmir⟩ := hdym
  rw [hp_eq] at hwa_eq hthaw_iff hmir_iff hmir
  exact ⟨⟨hhalf, hε_t0⟩, ⟨hw0_eos, hw0_gt⟩, hwa_eq, hthaw_iff, hmir_iff, hmir⟩

/-- Assume temperature matching, heat balance and vanishing continuity leak throughout a
neighborhood of `t`. If the fluid is dust at `t`, effective Λ is positive there, `ε₀ > 0`,
and the fraction is positive and differentiable at `t`, the two thresholds characterize
`wₐ < 0` and `w₀ + wₐ < −1` for the slope of the effective equation of state itself. -/
theorem web_weighted_epsilon_effective_eos_thresholds {Cell : Type*}
    {pc : BlackHole.PhysicalConstants} (U : SliceVsContainerDelta.DiffFLRW pc) (t : ℝ)
    (reg : ℝ → Registration.Registrar Cell)
    (hTemp : ∀ᶠ s in 𝓝 t, (reg s).kT = (Cosmology.apparentBath U.toFLRWHistory s).kT)
    {ε₀ f' : ℝ} {f : ℝ → ℝ} (hε₀ : 0 < ε₀) (hf : 0 < f t) (hd : HasDerivAt f f' t)
    (hBalance : ∀ᶠ s in 𝓝 t, (reg s).minHeat (deriv (Cosmology.apparentBits U.toFLRWHistory) s) =
      Cosmology.apparentHeatFlux U.toFLRWHistory s +
        (reg s).minHeat (webWeightedEpsilon ε₀ f s * (U.H s * Cosmology.apparentBits U.toFLRWHistory s)))
    (hcont : ∀ᶠ s in 𝓝 t, SliceVsContainerDelta.continuityLeak U s = 0)
    (hp : U.p t = 0) (hLam : 0 < SliceVsContainerDelta.effectiveLambda U t) :
    let w₀ := SliceVsContainerDelta.effectiveDarkEnergyEOS U t
    let wₐ := -(deriv (SliceVsContainerDelta.effectiveDarkEnergyEOS U) t / U.H t)
    let p := f' / (U.H t * f t)
    (-1 < w₀) ∧
      (wₐ < 0 ↔ -3 * w₀ * (1 - SliceVsContainerDelta.omegaLambda U t) < p) ∧
      (w₀ + wₐ < -1 ↔ 1 - 3 * w₀ * (1 - SliceVsContainerDelta.omegaLambda U t) < p) := by
  have hdε : HasDerivAt (webWeightedEpsilon ε₀ f) (ε₀ * (f' / (1 / 2 : ℝ))) t :=
    (hd.div_const (1 / 2 : ℝ)).const_mul ε₀
  have hpos : 0 < webWeightedEpsilon ε₀ f t := by unfold webWeightedEpsilon; positivity
  obtain ⟨hw, _, ht, hm, _⟩ := SliceVsContainerDelta.dynamic_slice_cpl_slope_and_mirage_exact
    U t reg hTemp (webWeightedEpsilon ε₀ f) hdε hpos hBalance hcont hp hLam
  have hrate := webWeightedEpsilon_fractional_rate hε₀ (U.hH_pos t) hf hd
  rw [hdε.deriv] at hrate
  exact ⟨hw, by simpa only [hrate] using ht, by simpa only [hrate] using hm⟩

/-- For constant `0 < ε₀ < 3 (1 − Ωm₀)` and positive `H₀, Ωm₀`, the model equation of
state is strictly decreasing on positive scale factors. -/
theorem matterSliceEOS_strictAntiOn_of_constant_epsilon {H₀ Ωm₀ ε₀ : ℝ}
    (hH₀ : 0 < H₀) (hΩ : 0 < Ωm₀) (hε₀ : 0 < ε₀) (hsub : ε₀ < 3 * (1 - Ωm₀)) :
    StrictAntiOn (SliceVsContainerDelta.matterSliceEOS H₀ Ωm₀ ε₀) (Set.Ioi 0) :=
  (SliceVsContainerDelta.matterSlice_freezing_and_attractors hH₀ hΩ hε₀ hsub).2.1

/-- Suppose `a₀ > 0` and `f` is differentiable with `0 < f ≤ 1` on `[a₀, 2a₀]`.
If `f(a₀) = 1/2`, every uniform lower bound `p_min` on `a f′(a)/f(a)` satisfies
`p_min ≤ 1`. Thus `p_min < 1 − 3 w₀ (1 − Ω_Λ)` whenever `w₀ < 0` and `Ω_Λ < 1`. -/
theorem uniform_log_slope_le_one_over_doubling
    {a₀ p_min : ℝ} (ha₀ : 0 < a₀)
    {f f' : ℝ → ℝ}
    (hf_deriv : ∀ a ∈ Set.Icc a₀ (2 * a₀), HasDerivAt f (f' a) a)
    (hf_pos : ∀ a ∈ Set.Icc a₀ (2 * a₀), 0 < f a)
    (hf_le_one : ∀ a ∈ Set.Icc a₀ (2 * a₀), f a ≤ 1)
    (hf_init : f a₀ = 1 / 2)
    (hslope : ∀ a ∈ Set.Icc a₀ (2 * a₀), p_min ≤ a * f' a / f a) :
    p_min ≤ 1 ∧
    ∀ {w₀ Ω_Λ : ℝ}, w₀ < 0 → Ω_Λ < 1 → p_min < 1 - 3 * w₀ * (1 - Ω_Λ) := by
  let g : ℝ → ℝ := fun a => Real.log (f a) - p_min * Real.log a
  have hg_deriv : ∀ a ∈ Set.Icc a₀ (2 * a₀), HasDerivAt g (f' a / f a - p_min / a) a := by
    intro a ha
    have ha_pos : 0 < a := lt_of_lt_of_le ha₀ ha.1
    have hf_ne : f a ≠ 0 := (hf_pos a ha).ne'
    have ha_ne : a ≠ 0 := ha_pos.ne'
    have h1 : HasDerivAt (fun x => Real.log (f x)) (f' a / f a) a :=
      (hf_deriv a ha).log hf_ne
    have h2 : HasDerivAt (fun x => p_min * Real.log x) (p_min / a) a := by
      convert (Real.hasDerivAt_log ha_ne).const_mul p_min using 1
      ring
    exact h1.sub h2
  have hg_mono : MonotoneOn g (Set.Icc a₀ (2 * a₀)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a₀ (2 * a₀)) ?_ ?_ ?_
    · exact fun a ha => (hg_deriv a ha).continuousAt.continuousWithinAt
    · exact fun a ha => (hg_deriv a (interior_subset ha)).differentiableAt.differentiableWithinAt
    · intro a ha
      have haI : a ∈ Set.Icc a₀ (2 * a₀) := interior_subset ha
      have ha_pos : 0 < a := lt_of_lt_of_le ha₀ haI.1
      have hfa_pos : 0 < f a := hf_pos a haI
      rw [(hg_deriv a haI).deriv]
      have hsl : p_min * f a ≤ a * f' a := (le_div_iff₀ hfa_pos).mp (hslope a haI)
      have hden : 0 < a * f a := mul_pos ha_pos hfa_pos
      have hnum : 0 ≤ f' a * a - p_min * f a := by linarith
      have heq : f' a / f a - p_min / a = (f' a * a - p_min * f a) / (a * f a) := by
        field_simp [ha_pos.ne', hfa_pos.ne']
      rw [heq]
      exact div_nonneg hnum hden.le
  have h2a_mem : 2 * a₀ ∈ Set.Icc a₀ (2 * a₀) := ⟨by linarith, le_rfl⟩
  have ha_mem : a₀ ∈ Set.Icc a₀ (2 * a₀) := ⟨le_rfl, by linarith⟩
  have hga : g a₀ ≤ g (2 * a₀) := hg_mono ha_mem h2a_mem (by linarith)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hf2_pos : 0 < f (2 * a₀) := hf_pos (2 * a₀) h2a_mem
  have hlog_f2 : Real.log (f (2 * a₀)) ≤ 0 := Real.log_nonpos hf2_pos.le (hf_le_one (2 * a₀) h2a_mem)
  have hlog_fa0 : Real.log (f a₀) = -Real.log 2 := by
    rw [hf_init, one_div, Real.log_inv]
  have hlog_2a0 : Real.log (2 * a₀) = Real.log 2 + Real.log a₀ :=
    Real.log_mul (by norm_num) ha₀.ne'
  have hp_le : p_min * Real.log 2 ≤ Real.log 2 := by
    dsimp [g] at hga
    rw [hlog_fa0, hlog_2a0] at hga
    linarith
  have hp1 : p_min ≤ 1 := by nlinarith
  refine ⟨hp1, fun {w₀ Ω_Λ} hw₀ hOm => ?_⟩
  have hpos : 0 < -3 * w₀ * (1 - Ω_Λ) := by
    have h1m : 0 < 1 - Ω_Λ := sub_pos.mpr hOm
    nlinarith
  linarith

@[deprecated filament_add_node_mass_eq_half (since := "2026-12-11")]
alias doroshkevich_collapsed_sector_half := filament_add_node_mass_eq_half

@[deprecated web_weighted_epsilon_local_cpl_thresholds (since := "2026-12-11")]
alias cosmicWeb_collapse_drives_thawing_and_cpl_mirage := web_weighted_epsilon_local_cpl_thresholds

@[deprecated matterSliceEOS_strictAntiOn_of_constant_epsilon (since := "2026-12-11")]
alias constant_web_fraction_cannot_thaw := matterSliceEOS_strictAntiOn_of_constant_epsilon

@[deprecated uniform_log_slope_le_one_over_doubling (since := "2026-12-11")]
alias web_fraction_bounded_cannot_sustain_cpl_mirage := uniform_log_slope_le_one_over_doubling

end CosmicWebBridge

end Unification.CosmologicalDelta

#print axioms Unification.CosmologicalDelta.matterSliceH2_pos_of_subcritical
#print axioms Unification.CosmologicalDelta.clustering_to_geometry_exact_ratio
#print axioms Unification.CosmologicalDelta.riccati_growth_strict_suppression
#print axioms Unification.CosmologicalDelta.growth_amplitude_lt_of_log_deriv_lt
#print axioms Unification.CosmologicalDelta.matterSlice_strict_growth_suppression
#print axioms Unification.CosmologicalDelta.slice_parameter_free_consistency_triangle
#print axioms Unification.CosmologicalDelta.equal_matter_fractions_violate_deficit_identity
#print axioms Unification.CosmologicalDelta.container_quintessence_violates_slice_triangle
#print axioms Unification.CosmologicalDelta.filament_add_node_mass_eq_half
#print axioms Unification.CosmologicalDelta.web_weighted_epsilon_local_cpl_thresholds
#print axioms Unification.CosmologicalDelta.matterSliceEOS_strictAntiOn_of_constant_epsilon
#print axioms Unification.CosmologicalDelta.uniform_log_slope_le_one_over_doubling

#print axioms Unification.CosmologicalDelta.webWeightedEpsilon_fractional_rate
#print axioms Unification.CosmologicalDelta.web_weighted_epsilon_effective_eos_thresholds
