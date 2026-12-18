import Unification.OscillatorNavierStokes.Reflection

/-!
# Convergence of solutions: the memory equation tends to Galerkin Navier–Stokes

`Viscosity` shows that the vector field of the resolved law converges along a fixed path. Here the
solutions themselves converge. The comparison is between

    u̇ = N(u) - ∫₀ˢ K(s-r) u(r) dr      (memory equation)
    v̇ = N(v) - γ v                       (Markov equation)

on a finite resolved space, per coordinate kernels `K p` and rates `γ p`.

## What is proved

* `memory_stability`: **an explicit stability bound.** If `N` is `Lip`-Lipschitz on a ball of
  radius `R` holding both solutions on `[0, t]`, each kernel has `∫₀ᵗ |K| ≤ Γ`, and `u(0) = v(0)`,
  then on `[0, t]`
  `‖u(s) - v(s)‖ ≤ 2 e^{κ t} ∫₀ᵗ ‖∫₀ʳ K(r-q) v(q) dq - γ v(r)‖ dr` with `κ = 2(Lip + Γ) + 1`.
  The right side is the memory defect of the Markov solution alone. The proof is a Grönwall
  argument in the weighted norm `sup ‖u - v‖ e^{-κs}`, which absorbs the history in the memory term.
* `memory_solutions_tendstoUniformlyOn`: a family of memory solutions with uniform `Lip`, `Γ`, `R`
  whose defects tend to `0` converges uniformly on `[0, t]` to the Markov solution.
* `integral_norm_gaussianKernel_le`: `∫₀ᵗ |K_L| ≤ γ` for the Gaussian band, uniformly in `L`.
* `gaussian_defect_tendsto`: the defect of every continuous path tends to `0` as `L → ∞`
  (`MarkovLimit.gaussian_markov_limit` and dominated convergence).
* `memory_shadow_tendsto_navier_stokes`: **solutions of the resolved memory law with Gaussian bands
  of coupling density `ν |k|²` converge uniformly on `[0, t]` to the solution of Galerkin
  Navier–Stokes with the same initial data, as `L → ∞`.**

## What is assumed

`MemoryShadowSolutions` (existence of solutions of the memory law for every `L > 0`, with a bound
`R` uniform in `L`) and `GalerkinNSSolution` (existence of the Galerkin Navier–Stokes solution on
`[0, t]`) are named hypotheses. Uniqueness is not needed. `FiniteWholes` covers the exact finite
wholes, where the uniform bound is proved from energy conservation.
-/

noncomputable section

namespace Unification.OscillatorNavierStokes

open Complex MeasureTheory Filter Set intervalIntegral Unification.Triads
open scoped Topology NNReal Interval Real

/-! ## Memory operators -/

section Abstract

variable {ι : Type*} [Fintype ι]

/-- The memory term `p ↦ ∫₀ˢ K_p(s-r) u_p(r) dr` with one kernel per coordinate. -/
def memOp (K : ι → ℝ → ℂ) (u : ℝ → ι → ℂ) (s : ℝ) : ι → ℂ :=
  fun p => kernelAction (K p) (fun r => u r p) s

/-- The Markov damping `p ↦ γ_p x_p`. -/
def markovOp (γ : ι → ℝ) (x : ι → ℂ) : ι → ℂ := fun p => (γ p : ℂ) * x p

theorem continuous_kernelAction {K g : ℝ → ℂ} (hK : Continuous K) (hg : Continuous g) :
    Continuous (kernelAction K g) := by
  unfold kernelAction
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun s r => K (s - r) * g r) ?_ continuous_id
  show Continuous fun p : ℝ × ℝ => K (p.1 - p.2) * g p.2
  exact (hK.comp (continuous_fst.sub continuous_snd)).mul (hg.comp continuous_snd)

omit [Fintype ι] in
theorem continuous_memOp {K : ι → ℝ → ℂ} (hK : ∀ p, Continuous (K p)) {u : ℝ → ι → ℂ}
    (hu : Continuous u) : Continuous (memOp K u) :=
  continuous_pi fun p => continuous_kernelAction (hK p) ((continuous_apply p).comp hu)

omit [Fintype ι] in
theorem continuous_markovOp (γ : ι → ℝ) : Continuous (markovOp γ) :=
  continuous_pi fun p => continuous_const.mul (continuous_apply p)

theorem kernelAction_sub {K f g : ℝ → ℂ} (hK : Continuous K) (hf : Continuous f)
    (hg : Continuous g) (s : ℝ) :
    kernelAction K f s - kernelAction K g s = kernelAction K (fun r => f r - g r) s := by
  have hc : ∀ h : ℝ → ℂ, Continuous h → Continuous fun r => K (s - r) * h r :=
    fun h hh => (hK.comp (continuous_const.sub continuous_id)).mul hh
  unfold kernelAction
  rw [← intervalIntegral.integral_sub ((hc f hf).intervalIntegrable _ _)
    ((hc g hg).intervalIntegrable _ _)]
  congr 1
  funext r
  ring

omit [Fintype ι] in
theorem memOp_sub {K : ι → ℝ → ℂ} (hK : ∀ p, Continuous (K p)) {u v : ℝ → ι → ℂ}
    (hu : Continuous u) (hv : Continuous v) (s : ℝ) :
    memOp K u s - memOp K v s = memOp K (fun r => u r - v r) s := by
  funext p
  exact kernelAction_sub (hK p) ((continuous_apply p).comp hu) ((continuous_apply p).comp hv) s

/-- A memory term is bounded by the kernel's `L¹` norm on `[0, r]` times a bound of the path. -/
theorem norm_kernelAction_le {K g : ℝ → ℂ} (hK : Continuous K) (hg : Continuous g) {r C : ℝ}
    (hr : 0 ≤ r) (hC : ∀ q ∈ Icc 0 r, ‖g q‖ ≤ C) :
    ‖kernelAction K g r‖ ≤ (∫ τ in (0 : ℝ)..r, ‖K τ‖) * C := by
  have hc : Continuous fun q => K (r - q) := hK.comp (continuous_const.sub continuous_id)
  unfold kernelAction
  refine (intervalIntegral.norm_integral_le_integral_norm hr).trans ?_
  have h2 : ∫ q in (0 : ℝ)..r, ‖K (r - q)‖ = ∫ τ in (0 : ℝ)..r, ‖K τ‖ := by
    have := intervalIntegral.integral_comp_sub_left (fun τ => ‖K τ‖) (a := 0) (b := r) r
    simpa using this
  rw [← h2, ← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_mono_on hr ((hc.mul hg).norm.intervalIntegrable _ _)
    ((hc.norm.mul continuous_const).intervalIntegrable _ _) fun q hq => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hC q hq) (norm_nonneg _)

theorem norm_memOp_le {K : ι → ℝ → ℂ} (hK : ∀ p, Continuous (K p)) {u : ℝ → ι → ℂ}
    (hu : Continuous u) {Γ r C : ℝ} (hΓ : 0 ≤ Γ) (hr : 0 ≤ r) (hC0 : 0 ≤ C)
    (hKΓ : ∀ p, ∫ τ in (0 : ℝ)..r, ‖K p τ‖ ≤ Γ) (hC : ∀ q ∈ Icc 0 r, ‖u q‖ ≤ C) :
    ‖memOp K u r‖ ≤ Γ * C := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hΓ hC0)).2 fun p => ?_
  refine (norm_kernelAction_le (hK p) ((continuous_apply p).comp hu) hr
    fun q hq => (norm_le_pi_norm (u q) p).trans (hC q hq)).trans ?_
  exact mul_le_mul_of_nonneg_right (hKΓ p) hC0

theorem integral_norm_mono {K : ℝ → ℂ} (hK : Continuous K) {r t : ℝ} (hr : 0 ≤ r) (hrt : r ≤ t) :
    ∫ τ in (0 : ℝ)..r, ‖K τ‖ ≤ ∫ τ in (0 : ℝ)..t, ‖K τ‖ :=
  intervalIntegral.integral_mono_interval le_rfl hr hrt
    (Eventually.of_forall fun _ => norm_nonneg _) (hK.norm.intervalIntegrable _ _)

/-- `κ ∫₀ˢ e^{κr} dr ≤ e^{κs}`. -/
theorem integral_exp_le (κ s : ℝ) :
    κ * ∫ r in (0 : ℝ)..s, Real.exp (κ * r) ≤ Real.exp (κ * s) := by
  have hd : ∀ r ∈ uIcc (0 : ℝ) s, HasDerivAt (fun r => Real.exp (κ * r))
      (Real.exp (κ * r) * κ) r := fun r _ => by
    simpa using ((hasDerivAt_id r).const_mul κ).exp
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun r => Real.exp (κ * r) * κ).intervalIntegrable _ _)
  rw [intervalIntegral.integral_mul_const] at this
  rw [mul_comm, this]
  simp

/-- **Stability of the memory equation against the Markov equation.** Let `N` be `Lip`-Lipschitz
on the closed ball of radius `R`, let every kernel satisfy `∫₀ᵗ |K_p| ≤ Γ`, and let `u` solve the
memory equation and `v` the Markov equation on `(0, t)`, both continuous, in the ball on `[0, t]`,
with `u(0) = v(0)`. Then for every `s ∈ [0, t]`,
`‖u(s) - v(s)‖ ≤ 2 e^{κt} ∫₀ᵗ ‖memOp K v r - γ v(r)‖ dr` with `κ = 2(Lip + Γ) + 1`. -/
theorem memory_stability {N : (ι → ℂ) → ι → ℂ} {Lip : ℝ≥0} {R : ℝ}
    (hN : LipschitzOnWith Lip N (Metric.closedBall 0 R)) {K : ι → ℝ → ℂ}
    (hK : ∀ p, Continuous (K p)) {Γ : ℝ} (hΓ : 0 ≤ Γ) {t : ℝ} (ht : 0 ≤ t)
    (hKΓ : ∀ p, ∫ τ in (0 : ℝ)..t, ‖K p τ‖ ≤ Γ) {γ : ι → ℝ} {u v : ℝ → ι → ℂ}
    (huc : Continuous u) (hvc : Continuous v)
    (hu : ∀ s ∈ Ioo 0 t, HasDerivAt u (N (u s) - memOp K u s) s)
    (hv : ∀ s ∈ Ioo 0 t, HasDerivAt v (N (v s) - markovOp γ (v s)) s)
    (huR : ∀ s ∈ Icc 0 t, ‖u s‖ ≤ R) (hvR : ∀ s ∈ Icc 0 t, ‖v s‖ ≤ R) (h0 : u 0 = v 0) :
    ∀ s ∈ Icc 0 t, ‖u s - v s‖ ≤
      2 * Real.exp ((2 * (Lip + Γ) + 1) * t) *
        ∫ r in (0 : ℝ)..t, ‖memOp K v r - markovOp γ (v r)‖ := by
  set κ : ℝ := 2 * (Lip + Γ) + 1 with hκ
  have hLip : (0 : ℝ) ≤ Lip := Lip.2
  have hκ0 : 0 < κ := by positivity
  set δ : ℝ → ℝ := fun r => ‖memOp K v r - markovOp γ (v r)‖ with hδ
  have hδc : Continuous δ :=
    ((continuous_memOp hK hvc).sub ((continuous_markovOp γ).comp hvc)).norm
  set D := ∫ r in (0 : ℝ)..t, δ r
  have hD0 : 0 ≤ D := intervalIntegral.integral_nonneg ht fun _ _ => norm_nonneg _
  set e : ℝ → ι → ℂ := fun s => u s - v s with he
  have hec : Continuous e := huc.sub hvc
  set e' : ℝ → ι → ℂ := fun r => (N (u r) - memOp K u r) - (N (v r) - markovOp γ (v r))
  have hball : ∀ x : ι → ℂ, ‖x‖ ≤ R → x ∈ Metric.closedBall 0 R :=
    fun x hx => mem_closedBall_zero_iff.mpr hx
  have he'c : ContinuousOn e' (Icc 0 t) := by
    have hNu : ContinuousOn (fun r => N (u r)) (Icc 0 t) :=
      hN.continuousOn.comp huc.continuousOn fun r hr => hball _ (huR r hr)
    have hNv : ContinuousOn (fun r => N (v r)) (Icc 0 t) :=
      hN.continuousOn.comp hvc.continuousOn fun r hr => hball _ (hvR r hr)
    exact (hNu.sub (continuous_memOp hK huc).continuousOn).sub
      (hNv.sub ((continuous_markovOp γ).comp hvc).continuousOn)
  -- the integral form
  have hFTC : ∀ s ∈ Icc 0 t, e s = ∫ r in (0 : ℝ)..s, e' r := by
    intro s hs
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1 hec.continuousOn
      (fun r hr => (hu r ⟨hr.1, hr.2.trans_le hs.2⟩).sub (hv r ⟨hr.1, hr.2.trans_le hs.2⟩))
      ((he'c.mono (Icc_subset_Icc le_rfl hs.2)).intervalIntegrable_of_Icc hs.1)
    rw [this]
    simp [e, h0]
  -- the pointwise bound on the derivative
  have hpt : ∀ r ∈ Icc 0 t, ‖e' r‖ ≤ Lip * ‖e r‖ + ‖memOp K e r‖ + δ r := by
    intro r hr
    have hsplit : e' r = (N (u r) - N (v r)) - memOp K e r - (memOp K v r - markovOp γ (v r)) := by
      rw [show memOp K e r = memOp K u r - memOp K v r from (memOp_sub hK huc hvc r).symm]
      simp only [e']
      abel
    rw [hsplit]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add ?_ le_rfl)) le_rfl)
    exact hN.norm_sub_le (hball _ (huR r hr)) (hball _ (hvR r hr))
  -- the weighted maximum
  obtain ⟨s₀, hs₀, hmax⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := t)).exists_isMaxOn
    ⟨0, le_rfl, ht⟩ ((hec.norm.mul (by fun_prop : Continuous fun s => Real.exp (-κ * s)))).continuousOn
  set M := ‖e s₀‖ * Real.exp (-κ * s₀)
  have hM0 : 0 ≤ M := by positivity
  have hE : ∀ r ∈ Icc 0 t, ‖e r‖ ≤ M * Real.exp (κ * r) := by
    intro r hr
    have h := hmax hr
    simp only [mem_ofPred_eq] at h
    calc ‖e r‖ = ‖e r‖ * Real.exp (-κ * r) * Real.exp (κ * r) := by
          rw [mul_assoc, ← Real.exp_add]; simp
      _ ≤ M * Real.exp (κ * r) := mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
  have hmem : ∀ r ∈ Icc 0 t, ‖memOp K e r‖ ≤ Γ * (M * Real.exp (κ * r)) := by
    intro r hr
    refine norm_memOp_le hK hec hΓ hr.1 (by positivity)
      (fun p => (integral_norm_mono (hK p) hr.1 hr.2).trans (hKΓ p)) fun q hq => ?_
    refine (hE q ⟨hq.1, hq.2.trans hr.2⟩).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hq.2 hκ0.le)) hM0
  have hbd : ∀ r ∈ Icc 0 t, ‖e' r‖ ≤ (Lip + Γ) * M * Real.exp (κ * r) + δ r := by
    intro r hr
    refine (hpt r hr).trans ?_
    have h1 := mul_le_mul_of_nonneg_left (hE r hr) hLip
    have h2 := hmem r hr
    nlinarith
  -- integrate at the maximum
  have hint : ‖e s₀‖ ≤ (Lip + Γ) * M * (∫ r in (0 : ℝ)..s₀, Real.exp (κ * r)) + D := by
    have hAc : Continuous fun r => (Lip + Γ) * M * Real.exp (κ * r) := by fun_prop
    have h1 := intervalIntegral.norm_integral_le_integral_norm (f := e') (μ := volume) hs₀.1
    have hmono : ∫ r in (0 : ℝ)..s₀, ‖e' r‖ ≤
        ∫ r in (0 : ℝ)..s₀, ((Lip + Γ) * M * Real.exp (κ * r) + δ r) :=
      intervalIntegral.integral_mono_on hs₀.1
        (((he'c.mono (Icc_subset_Icc le_rfl hs₀.2)).norm).intervalIntegrable_of_Icc hs₀.1)
        ((hAc.add hδc).intervalIntegrable _ _) fun r hr => hbd r ⟨hr.1, hr.2.trans hs₀.2⟩
    have hadd : ∫ r in (0 : ℝ)..s₀, ((Lip + Γ) * M * Real.exp (κ * r) + δ r) =
        (Lip + Γ) * M * (∫ r in (0 : ℝ)..s₀, Real.exp (κ * r)) + ∫ r in (0 : ℝ)..s₀, δ r := by
      rw [intervalIntegral.integral_add (hAc.intervalIntegrable _ _)
        (hδc.intervalIntegrable _ _), intervalIntegral.integral_const_mul]
    have hδle : ∫ r in (0 : ℝ)..s₀, δ r ≤ D :=
      intervalIntegral.integral_mono_interval le_rfl hs₀.1 hs₀.2
        (Eventually.of_forall fun r => norm_nonneg (memOp K v r - markovOp γ (v r)))
        (hδc.intervalIntegrable (μ := volume) _ _)
    rw [hFTC s₀ hs₀]
    calc _ ≤ _ := h1
      _ ≤ _ := hmono
      _ = _ := hadd
      _ ≤ _ := add_le_add le_rfl hδle
  have hX : ‖e s₀‖ = M * Real.exp (κ * s₀) := by
    simp only [M, mul_assoc, ← Real.exp_add]
    simp
  have hI := integral_exp_le κ s₀
  have hI0 : 0 ≤ ∫ r in (0 : ℝ)..s₀, Real.exp (κ * r) :=
    intervalIntegral.integral_nonneg hs₀.1 fun _ _ => (Real.exp_pos _).le
  have hX2 : M * Real.exp (κ * s₀) ≤ 2 * D := by
    have hLG : 2 * (Lip + Γ) ≤ κ := by linarith
    have hA : 2 * ((Lip + Γ) * M * ∫ r in (0 : ℝ)..s₀, Real.exp (κ * r)) ≤
        M * Real.exp (κ * s₀) := by
      calc 2 * ((Lip + Γ) * M * ∫ r in (0 : ℝ)..s₀, Real.exp (κ * r)) =
            (2 * (Lip + Γ)) * (M * ∫ r in (0 : ℝ)..s₀, Real.exp (κ * r)) := by ring
        _ ≤ κ * (M * ∫ r in (0 : ℝ)..s₀, Real.exp (κ * r)) :=
            mul_le_mul_of_nonneg_right hLG (mul_nonneg hM0 hI0)
        _ = M * (κ * ∫ r in (0 : ℝ)..s₀, Real.exp (κ * r)) := by ring
        _ ≤ M * Real.exp (κ * s₀) := mul_le_mul_of_nonneg_left hI hM0
    linarith
  have hM2 : M ≤ 2 * D := by
    refine le_trans ?_ hX2
    exact le_mul_of_one_le_right hM0 (Real.one_le_exp (by nlinarith [hs₀.1]))
  intro s hs
  calc ‖u s - v s‖ = ‖e s‖ := rfl
    _ ≤ M * Real.exp (κ * s) := hE s hs
    _ ≤ 2 * D * Real.exp (κ * t) :=
        mul_le_mul hM2 (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hκ0.le))
          (Real.exp_pos _).le (by positivity)
    _ = _ := by ring

/-- **Memory solutions converge to the Markov solution.** A family of solutions of memory
equations, with a common Lipschitz constant on a common ball, a common kernel bound `Γ` and the
initial value of the Markov solution, converges uniformly on `[0, t]` to the Markov solution when
the memory defects of the Markov solution tend to `0`. -/
theorem memory_solutions_tendstoUniformlyOn {α : Type*} {l : Filter α}
    {N : (ι → ℂ) → ι → ℂ} {Lip : ℝ≥0} {R : ℝ}
    (hN : LipschitzOnWith Lip N (Metric.closedBall 0 R)) {K : α → ι → ℝ → ℂ} {Γ : ℝ}
    (hΓ : 0 ≤ Γ) {t : ℝ} (ht : 0 ≤ t) {γ : ι → ℝ} {u : α → ℝ → ι → ℂ} {v : ℝ → ι → ℂ}
    (hK : ∀ᶠ a in l, ∀ p, Continuous (K a p) ∧ ∫ τ in (0 : ℝ)..t, ‖K a p τ‖ ≤ Γ)
    (hu : ∀ᶠ a in l, Continuous (u a) ∧
      (∀ s ∈ Ioo 0 t, HasDerivAt (u a) (N (u a s) - memOp (K a) (u a) s) s) ∧
      (∀ s ∈ Icc 0 t, ‖u a s‖ ≤ R) ∧ u a 0 = v 0)
    (hvc : Continuous v) (hv : ∀ s ∈ Ioo 0 t, HasDerivAt v (N (v s) - markovOp γ (v s)) s)
    (hvR : ∀ s ∈ Icc 0 t, ‖v s‖ ≤ R)
    (hD : Tendsto (fun a => ∫ r in (0 : ℝ)..t, ‖memOp (K a) v r - markovOp γ (v r)‖) l (𝓝 0)) :
    TendstoUniformlyOn u v l (Icc 0 t) := by
  have hD' := hD.const_mul (2 * Real.exp ((2 * (Lip + Γ) + 1) * t))
  rw [mul_zero] at hD'
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hK, hu, hD'.eventually (gt_mem_nhds hε)] with a hKa hua hDa s hs
  rw [dist_eq_norm, norm_sub_rev]
  exact (memory_stability hN (fun p => (hKa p).1) hΓ ht (fun p => (hKa p).2) hua.1 hvc hua.2.1 hv
    hua.2.2.1 hvR hua.2.2.2 s hs).trans_lt hDa

theorem norm_markovOp_le {γ : ι → ℝ} {Γ : ℝ} (hγ : ∀ p, 0 ≤ γ p) (hΓ : ∀ p, γ p ≤ Γ)
    (x : ι → ℂ) : ‖markovOp γ x‖ ≤ Γ * ‖x‖ := by
  have hΓ0 : ∀ p, 0 ≤ Γ := fun p => (hγ p).trans (hΓ p)
  by_cases hι : Nonempty ι
  · obtain ⟨p₀⟩ := hι
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg (hΓ0 p₀) (norm_nonneg _))).2 fun p => ?_
    rw [markovOp, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hγ p)]
    exact mul_le_mul (hΓ p) (norm_le_pi_norm x p) (norm_nonneg _) (hΓ0 p)
  · have : markovOp γ x = 0 := funext fun p => (hι ⟨p⟩).elim
    rw [this, norm_zero]
    have hx : x = 0 := funext fun p => (hι ⟨p⟩).elim
    simp [hx]

end Abstract

/-! ## The Gaussian band -/

theorem continuous_gaussianKernel (γ : ℝ) {L : ℝ} (hL : 0 < L) :
    Continuous (continuumKernel (gaussianDensity γ L)) := by
  rw [funext (gaussian_continuumKernel γ hL)]
  unfold scaledKernel gaussianProfile
  fun_prop

theorem integral_gaussianProfile_real (γ : ℝ) :
    ∫ x in Ioi (0 : ℝ), γ / √π * Real.exp (-x ^ 2 / 4) = γ := by
  have h := gaussianProfile_integral γ
  unfold gaussianProfile at h
  rw [integral_complex_ofReal] at h
  exact_mod_cast h

theorem integrableOn_gaussianProfile_real (γ : ℝ) :
    IntegrableOn (fun x : ℝ => γ / √π * Real.exp (-x ^ 2 / 4)) (Ioi 0) := by
  have h : Integrable fun x : ℝ => Real.exp (-(1 / 4 : ℝ) * x ^ 2) :=
    integrable_exp_neg_mul_sq (by norm_num)
  refine ((h.const_mul (γ / √π)).congr (Eventually.of_forall fun x => ?_)).integrableOn
  simp only
  congr 2
  ring

/-- **The Gaussian kernels have `L¹` norm at most `γ` on every `[0, t]`, uniformly in the width.** -/
theorem integral_norm_gaussianKernel_le {γ : ℝ} (hγ : 0 ≤ γ) {L : ℝ} (hL : 0 < L) {t : ℝ}
    (ht : 0 ≤ t) : ∫ τ in (0 : ℝ)..t, ‖continuumKernel (gaussianDensity γ L) τ‖ ≤ γ := by
  set f : ℝ → ℝ := fun x => γ / √π * Real.exp (-x ^ 2 / 4)
  have hf0 : ∀ x, 0 ≤ f x := fun x => by positivity
  have hn : ∀ τ, ‖continuumKernel (gaussianDensity γ L) τ‖ = L * f (L * τ) := by
    intro τ
    rw [gaussian_continuumKernel γ hL, scaledKernel, gaussianProfile, norm_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hL, abs_of_nonneg (hf0 _)]
  rw [intervalIntegral.integral_congr (fun τ _ => hn τ), intervalIntegral.integral_const_mul,
    intervalIntegral.mul_integral_comp_mul_left,
    mul_zero, intervalIntegral.integral_of_le (by positivity)]
  rw [← integral_gaussianProfile_real γ]
  exact setIntegral_mono_set (integrableOn_gaussianProfile_real γ)
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x _ => hf0 x))
    (Eventually.of_forall fun x hx => (Ioc_subset_Ioi_self : Ioc (0 : ℝ) (L * t) ⊆ Ioi 0) hx)

section GaussianFamily

variable {ι : Type*} [Fintype ι]

/-- Gaussian bands of width `L`, one per coordinate, with rates `γ_p`. -/
def bandKernels (γ : ι → ℝ) (L : ℝ) : ι → ℝ → ℂ :=
  fun p => continuumKernel (gaussianDensity (γ p) L)

/-- **The memory defect of every continuous path vanishes in the flat-band limit.**
`∫₀ᵗ ‖memOp K_L v r - γ v(r)‖ dr → 0` as `L → ∞`. -/
theorem gaussian_defect_tendsto {γ : ι → ℝ} (hγ : ∀ p, 0 ≤ γ p) {v : ℝ → ι → ℂ}
    (hv : Continuous v) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun L => ∫ r in (0 : ℝ)..t, ‖memOp (bandKernels γ L) v r - markovOp γ (v r)‖)
      atTop (𝓝 0) := by
  obtain ⟨Rv, hRv⟩ := isCompact_Icc.exists_bound_of_continuousOn (hv.continuousOn (s := Icc 0 t))
  have hRv0 : 0 ≤ Rv := (norm_nonneg _).trans (hRv 0 ⟨le_rfl, ht⟩)
  set Γ := ∑ p, γ p
  have hγΓ : ∀ p, γ p ≤ Γ := fun p =>
    Finset.single_le_sum (fun q _ => hγ q) (Finset.mem_univ p)
  have hΓ0 : 0 ≤ Γ := Finset.sum_nonneg fun p _ => hγ p
  have hK : ∀ L, 0 < L → ∀ p, Continuous (bandKernels γ L p) :=
    fun L hL p => continuous_gaussianKernel _ hL
  have h := intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume)
    (a := 0) (b := t) (l := atTop) (f := fun _ => (0 : ℝ))
    (F := fun L r => ‖memOp (bandKernels γ L) v r - markovOp γ (v r)‖)
    (fun _ => Γ * Rv + Γ * Rv) ?_ ?_ intervalIntegrable_const ?_
  · simpa using h
  · filter_upwards [eventually_gt_atTop 0] with L hL
    exact ((continuous_memOp (hK L hL) hv).sub ((continuous_markovOp γ).comp hv)).norm
      |>.aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop 0] with L hL
    refine Eventually.of_forall fun r hr => ?_
    rw [uIoc_of_le ht] at hr
    rw [norm_norm]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · exact norm_memOp_le (hK L hL) hv hΓ0 hr.1.le hRv0
        (fun p => (integral_norm_gaussianKernel_le (hγ p) hL hr.1.le).trans (hγΓ p))
        fun q hq => hRv q ⟨hq.1, hq.2.trans hr.2⟩
    · exact (norm_markovOp_le hγ hγΓ _).trans
        (mul_le_mul_of_nonneg_left (hRv r ⟨hr.1.le, hr.2⟩) hΓ0)
  · refine Eventually.of_forall fun r hr => ?_
    rw [uIoc_of_le ht] at hr
    have hlim : Tendsto (fun L => memOp (bandKernels γ L) v r) atTop (𝓝 (markovOp γ (v r))) :=
      tendsto_pi_nhds.2 fun p => gaussian_markov_limit (γ p) ((continuous_apply p).comp hv) hr.1
    simpa using (hlim.sub_const (markovOp γ (v r))).norm

end GaussianFamily

/-! ## Galerkin Navier–Stokes -/

variable {T : Truncation}

/-- The rates `γ_(k,a) = ν |k|²` on resolved coordinates. -/
def viscousRates (ν : ℝ) : Coord T → ℝ := fun p => viscousRate ν p.1

theorem memOp_bandKernels (ν L : ℝ) (u : ℝ → Coord T → ℂ) (s : ℝ) (p : Coord T) :
    memOp (bandKernels (viscousRates ν) L) u s p = bandMemory ν L u p s := rfl

/-- Solutions, for every width `L > 0`, of the resolved memory law with an empty bath and Gaussian
bands of coupling density `ν |k|²`, `dû/ds = navierQuad(û, û) - ∫₀ˢ K_L(s-r) û(r) dr` on `(0, t)`,
with initial value `x₀` and a bound `R` uniform in `L`. A hypothesis: existence and the a priori
bound are not proved here. -/
structure MemoryShadowSolutions (ν t R : ℝ) (u : ℝ → ℝ → Coord T → ℂ) (x₀ : Coord T → ℂ) :
    Prop where
  /-- Each solution is continuous. -/
  continuous : ∀ L, 0 < L → Continuous (u L)
  /-- The resolved memory law on `(0, t)`. -/
  solves : ∀ L, 0 < L → ∀ s ∈ Ioo 0 t, HasDerivAt (u L)
    (fun p => navierQuad T (toField T (u L s)) (toField T (u L s)) p.1 p.2 -
      bandMemory ν L (u L) p s) s
  /-- The a priori bound, uniform in `L`. -/
  bounded : ∀ L, 0 < L → ∀ s ∈ Icc 0 t, ‖u L s‖ ≤ R
  /-- The common initial value. -/
  initial : ∀ L, 0 < L → u L 0 = x₀

/-- A solution of Galerkin Navier–Stokes `dû/ds = navierQuad(û, û) - ν |k|² û` on `(0, t)`,
continuous, with initial value `x₀`. A hypothesis: existence is not proved here. -/
structure GalerkinNSSolution (ν t : ℝ) (v : ℝ → Coord T → ℂ) (x₀ : Coord T → ℂ) : Prop where
  /-- The solution is continuous. -/
  continuous : Continuous v
  /-- Galerkin Navier–Stokes on `(0, t)`. -/
  solves : ∀ s ∈ Ioo 0 t, HasDerivAt v
    (fun p => (navierQuad T (toField T (v s)) (toField T (v s)) p.1 +
      viscousTerm T ν (toField T (v s)) p.1) p.2) s
  /-- The initial value. -/
  initial : v 0 = x₀

theorem GalerkinNSSolution.markov {ν t : ℝ} {v : ℝ → Coord T → ℂ} {x₀ : Coord T → ℂ}
    (hv : GalerkinNSSolution ν t v x₀) :
    ∀ s ∈ Ioo 0 t, HasDerivAt v (galerkinF T (v s) - markovOp (viscousRates ν) (v s)) s := by
  intro s hs
  refine (hv.solves s hs).congr_deriv (funext fun p => ?_)
  simp only [Pi.add_apply, viscousTerm_apply, Pi.sub_apply, galerkinF, markovOp, viscousRates,
    ofField, sub_eq_add_neg]
  rfl

/-- **Solutions of the resolved memory law converge to Galerkin Navier–Stokes.** For `ν ≥ 0` and
`t ≥ 0`, solutions of the resolved memory law with Gaussian bands of coupling density `ν |k|²`
(`MemoryShadowSolutions`) converge uniformly on `[0, t]`, as the bands become flat (`L → ∞`), to
the solution of Galerkin Navier–Stokes with the same initial value (`GalerkinNSSolution`). -/
theorem memory_shadow_tendsto_navier_stokes {ν t R : ℝ} (hν : 0 ≤ ν) (ht : 0 ≤ t)
    {u : ℝ → ℝ → Coord T → ℂ} {v : ℝ → Coord T → ℂ} {x₀ : Coord T → ℂ}
    (hu : MemoryShadowSolutions ν t R u x₀) (hv : GalerkinNSSolution ν t v x₀) :
    TendstoUniformlyOn u v atTop (Icc 0 t) := by
  obtain ⟨Rv, hRv⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hv.continuous.continuousOn (s := Icc 0 t))
  obtain ⟨Lip, hLip⟩ := galerkinF_lipschitzOnWith (T := T) (max R Rv)
  have hγ : ∀ p : Coord T, 0 ≤ viscousRates ν p := fun p => viscousRate_nonneg hν p.1
  set Γ := ∑ p, viscousRates (T := T) ν p
  have hγΓ : ∀ p, viscousRates ν p ≤ Γ := fun p =>
    Finset.single_le_sum (fun q _ => hγ q) (Finset.mem_univ p)
  have hΓ0 : 0 ≤ Γ := Finset.sum_nonneg fun p _ => hγ p
  refine memory_solutions_tendstoUniformlyOn hLip hΓ0 ht (K := bandKernels (viscousRates ν))
    ?_ ?_ hv.continuous hv.markov (fun s hs => (hRv s hs).trans (le_max_right _ _))
    (gaussian_defect_tendsto hγ hv.continuous ht)
  · filter_upwards [eventually_gt_atTop 0] with L hL p
    exact ⟨continuous_gaussianKernel _ hL,
      (integral_norm_gaussianKernel_le (hγ p) hL ht).trans (hγΓ p)⟩
  · filter_upwards [eventually_gt_atTop 0] with L hL
    refine ⟨hu.continuous L hL, fun s hs => hu.solves L hL s hs,
      fun s hs => (hu.bounded L hL s hs).trans (le_max_left _ _), ?_⟩
    rw [hu.initial L hL, hv.initial]

/-! ## The exact finite wholes -/

theorem kernelAction_sub_kernel {K₁ K₂ g : ℝ → ℂ} (h₁ : Continuous K₁) (h₂ : Continuous K₂)
    (hg : Continuous g) (s : ℝ) :
    kernelAction K₁ g s - kernelAction K₂ g s = kernelAction (fun τ => K₁ τ - K₂ τ) g s := by
  have hc : ∀ K : ℝ → ℂ, Continuous K → Continuous fun r => K (s - r) * g r :=
    fun K hK => (hK.comp (continuous_const.sub continuous_id)).mul hg
  unfold kernelAction
  rw [← intervalIntegral.integral_sub ((hc _ h₁).intervalIntegrable _ _)
    ((hc _ h₂).intervalIntegrable _ _)]
  congr 1
  funext r
  ring

/-- The kernel of the `n`-th concrete lattice bath of width `L` at resolved coordinate `p`. -/
def latticeKernels (ν L : ℝ) (n : ℕ) (p : Coord T) : ℝ → ℂ :=
  memoryKernel (galerkinWhole T (fun _ => 0) (viscousLatticeΩ L n) (viscousLatticeC ν L n)) p

theorem continuous_latticeKernels (ν L : ℝ) (n : ℕ) (p : Coord T) :
    Continuous (latticeKernels ν L n p) := by
  unfold latticeKernels memoryKernel
  exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_rot _)

/-- **A diagonal refinement.** For `ν ≥ 0` and `t ≥ 0` there is, for every width `L > 0`, a lattice
refinement `m L` whose kernels are within `1/L` of the Gaussian-band kernels on `[0, t]`. -/
theorem exists_diagonal_refinement {ν t : ℝ} (hν : 0 ≤ ν) (ht : 0 ≤ t) :
    ∃ m : ℝ → ℕ, ∀ L, 0 < L → ∀ (p : Coord T), ∀ τ ∈ Icc 0 t,
      ‖latticeKernels ν L (m L) p τ - bandKernels (viscousRates ν) L p τ‖ < 1 / L := by
  have : ∀ L : ℝ, ∃ n : ℕ, 0 < L → ∀ (p : Coord T), ∀ τ ∈ Icc 0 t,
      ‖latticeKernels ν L n p τ - bandKernels (viscousRates ν) L p τ‖ < 1 / L := by
    intro L
    by_cases hL : 0 < L
    · have hev : ∀ᶠ n in atTop, ∀ k : T.K, ∀ τ ∈ Icc 0 t,
          dist (continuumKernel (gaussianDensity (viscousRate ν k) L) τ)
            (∑ j, (normSq (viscousLatticeC ν L n k j) : ℂ) * rot (viscousLatticeΩ L n k j) τ) <
            1 / L :=
        Filter.eventually_all.2 fun k => Metric.tendstoUniformlyOn_iff.1
          ((viscousLattice_family (T := T) hν ht).dense L hL k).uniform (1 / L) (by positivity)
      obtain ⟨n, hn⟩ := hev.exists
      refine ⟨n, fun _ p τ hτ => ?_⟩
      rw [← dist_eq_norm, dist_comm]
      exact hn p.1 τ hτ
    · exact ⟨0, fun h => (hL h).elim⟩
  choose m hm using this
  exact ⟨m, hm⟩

/-- **Solutions of the exact conservative wholes converge to Galerkin Navier–Stokes.** Fix `ν ≥ 0`,
`t ≥ 0` and a solenoidal real initial field `x₀`. There is a diagonal refinement `m` of the concrete
lattice baths (`DenseBath.viscousLattice_family`) such that: if, for every width `L > 0`, the finite
Galerkin whole with zero resolved frequencies and the bath `(L, m L)` has a solution `(u L, b L)`
starting from `x₀` with an empty bath, and Galerkin Navier–Stokes has a solution `v` from `x₀` on
`[0, t]`, then the resolved trajectories `u L` converge to `v` uniformly on `[0, t]` as `L → ∞`.

The a priori bound is not assumed: it is energy conservation of the whole along the physical path
(`Reflection.physicalPath_of_empty_bath`). Only existence of the solutions is assumed. -/
theorem finite_wholes_tendsto_navier_stokes {ν t : ℝ} (hν : 0 ≤ ν) (ht : 0 ≤ t) :
    ∃ m : ℝ → ℕ, ∀ (x₀ : Coord T → ℂ), IsIncomp T (toField T x₀) → IsReal T (toField T x₀) →
      ∀ (u : ℝ → ℝ → Coord T → ℂ) (b : (L : ℝ) → ℝ → Coord T → LatticeIndex (m L) → ℂ)
        (v : ℝ → Coord T → ℂ),
      (∀ L, 0 < L → IsWholeSolution
        (galerkinWhole T (fun _ => 0) (viscousLatticeΩ L (m L)) (viscousLatticeC ν L (m L)))
        (u L) (b L)) →
      (∀ L, 0 < L → u L 0 = x₀ ∧ b L 0 = 0) →
      GalerkinNSSolution ν t v x₀ →
      TendstoUniformlyOn u v atTop (Icc 0 t) := by
  obtain ⟨m, hm⟩ := exists_diagonal_refinement (T := T) hν ht
  refine ⟨m, fun x₀ hI hR u b v hsol hinit hv => ?_⟩
  -- bounds for the Navier–Stokes solution
  obtain ⟨Rv, hRv⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hv.continuous.continuousOn (s := Icc 0 t))
  have hRv0 : 0 ≤ Rv := (norm_nonneg _).trans (hRv 0 ⟨le_rfl, ht⟩)
  -- the a priori bound from energy conservation
  set R := Real.sqrt (shadowEnergy x₀)
  have hbound : ∀ L, 0 < L → ∀ s, ‖u L s‖ ≤ R := by
    intro L hL s
    have hP := physicalPath_of_empty_bath (viscousLattice_symmetric ν L (m L)) (hsol L hL)
      (by rw [(hinit L hL).1]; exact hI) (by rw [(hinit L hL).1]; exact hR) (hinit L hL).2
    have hE := galerkin_energy_conserved (hsol L hL) hP s
    rw [(hinit L hL).1, (hinit L hL).2] at hE
    have hb0 : bathEnergy (0 : Coord T → LatticeIndex (m L) → ℂ) = 0 := by simp [bathEnergy]
    have hbs : 0 ≤ bathEnergy (b L s) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
    have hle : shadowEnergy (u L s) ≤ shadowEnergy x₀ := by linarith
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun p => ?_
    refine Real.le_sqrt_of_sq_le (le_trans ?_ hle)
    exact Finset.single_le_sum (f := fun q => ‖u L s q‖ ^ 2) (fun q _ => by positivity)
      (Finset.mem_univ p)
  obtain ⟨Lip, hLip⟩ := galerkinF_lipschitzOnWith (T := T) (max R Rv)
  have hγ : ∀ p : Coord T, 0 ≤ viscousRates ν p := fun p => viscousRate_nonneg hν p.1
  set Γ := ∑ p, viscousRates (T := T) ν p
  have hγΓ : ∀ p, viscousRates ν p ≤ Γ := fun p =>
    Finset.single_le_sum (fun q _ => hγ q) (Finset.mem_univ p)
  have hΓ0 : 0 ≤ Γ := Finset.sum_nonneg fun p _ => hγ p
  set K : ℝ → Coord T → ℝ → ℂ := fun L => latticeKernels ν L (m L)
  have hKc : ∀ L p, Continuous (K L p) := fun L p => continuous_latticeKernels ν L (m L) p
  have hBc : ∀ L, 0 < L → ∀ p : Coord T, Continuous (bandKernels (viscousRates ν) L p) :=
    fun L hL p => continuous_gaussianKernel _ hL
  -- the difference kernel is small
  have hdiff : ∀ L, 0 < L → ∀ p, ∀ r ∈ Icc 0 t,
      ∫ τ in (0 : ℝ)..r, ‖K L p τ - bandKernels (viscousRates ν) L p τ‖ ≤ t / L := by
    intro L hL p r hr
    calc ∫ τ in (0 : ℝ)..r, ‖K L p τ - bandKernels (viscousRates ν) L p τ‖ ≤
          ∫ τ in (0 : ℝ)..r, 1 / L :=
          intervalIntegral.integral_mono_on hr.1
            (((hKc L p).sub (hBc L hL p)).norm.intervalIntegrable _ _)
            intervalIntegrable_const fun τ hτ => (hm L hL p τ ⟨hτ.1, hτ.2.trans hr.2⟩).le
      _ = r / L := by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]; ring
      _ ≤ t / L := div_le_div_of_nonneg_right hr.2 hL.le
  refine memory_solutions_tendstoUniformlyOn hLip (add_nonneg hΓ0 ht) ht (K := K)
    (γ := viscousRates ν) ?_ ?_ hv.continuous hv.markov
    (fun s hs => (hRv s hs).trans (le_max_right _ _)) ?_
  · -- kernel bounds, for `L ≥ 1`
    filter_upwards [eventually_ge_atTop 1] with L hL1 p
    have hL : 0 < L := by linarith
    refine ⟨hKc L p, ?_⟩
    calc ∫ τ in (0 : ℝ)..t, ‖K L p τ‖ ≤
          ∫ τ in (0 : ℝ)..t, (‖bandKernels (viscousRates ν) L p τ‖ +
            ‖K L p τ - bandKernels (viscousRates ν) L p τ‖) :=
          intervalIntegral.integral_mono_on ht ((hKc L p).norm.intervalIntegrable _ _)
            (((hBc L hL p).norm.add ((hKc L p).sub (hBc L hL p)).norm).intervalIntegrable _ _)
            fun τ _ => by
              have := norm_add_le (bandKernels (viscousRates ν) L p τ)
                (K L p τ - bandKernels (viscousRates ν) L p τ)
              rwa [add_sub_cancel] at this
      _ = (∫ τ in (0 : ℝ)..t, ‖bandKernels (viscousRates ν) L p τ‖) +
            ∫ τ in (0 : ℝ)..t, ‖K L p τ - bandKernels (viscousRates ν) L p τ‖ :=
          intervalIntegral.integral_add ((hBc L hL p).norm.intervalIntegrable _ _)
            (((hKc L p).sub (hBc L hL p)).norm.intervalIntegrable _ _)
      _ ≤ Γ + t := by
          refine add_le_add ((integral_norm_gaussianKernel_le (hγ p) hL ht).trans (hγΓ p)) ?_
          refine (hdiff L hL p t ⟨ht, le_rfl⟩).trans ?_
          exact div_le_self ht hL1
  · -- the solutions
    filter_upwards [eventually_gt_atTop 0] with L hL
    have hsolL := hsol L hL
    refine ⟨continuous_pi fun p => hsolL.continuous_shadow p, fun s _ => ?_,
      fun s _ => (hbound L hL s).trans (le_max_left _ _), by rw [(hinit L hL).1, hv.initial]⟩
    refine hasDerivAt_pi.2 fun p => ?_
    refine (generalized_langevin_empty_bath hsolL (hinit L hL).2 p s).congr_deriv ?_
    change -I * ((0 : ℝ) : ℂ) * u L s p + galerkinF T (u L s) p - memory _ (u L) p s = _
    simp only [ofReal_zero, mul_zero, zero_mul, zero_add, Pi.sub_apply]
    rfl
  · -- the defect
    have hD := gaussian_defect_tendsto hγ hv.continuous ht
    have hupper : Tendsto (fun L => t * (t / L * Rv) +
        ∫ r in (0 : ℝ)..t, ‖memOp (bandKernels (viscousRates ν) L) v r -
          markovOp (viscousRates ν) (v r)‖) atTop (𝓝 0) := by
      have h1 : Tendsto (fun L : ℝ => t * (t / L * Rv)) atTop (𝓝 0) := by
        have := ((tendsto_const_nhds (x := t)).div_atTop tendsto_id).mul_const Rv |>.const_mul t
        simpa using this
      simpa using h1.add hD
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall fun L => intervalIntegral.integral_nonneg ht fun _ _ => norm_nonneg _)
      ?_
    filter_upwards [eventually_gt_atTop 0] with L hL
    have hcont : Continuous fun r => ‖memOp (K L) v r - markovOp (viscousRates ν) (v r)‖ :=
      ((continuous_memOp (hKc L) hv.continuous).sub
        ((continuous_markovOp _).comp hv.continuous)).norm
    have hcontB : Continuous fun r => ‖memOp (bandKernels (viscousRates ν) L) v r -
        markovOp (viscousRates ν) (v r)‖ :=
      ((continuous_memOp (hBc L hL) hv.continuous).sub
        ((continuous_markovOp _).comp hv.continuous)).norm
    calc ∫ r in (0 : ℝ)..t, ‖memOp (K L) v r - markovOp (viscousRates ν) (v r)‖ ≤
          ∫ r in (0 : ℝ)..t, (t / L * Rv + ‖memOp (bandKernels (viscousRates ν) L) v r -
            markovOp (viscousRates ν) (v r)‖) := by
          refine intervalIntegral.integral_mono_on ht (hcont.intervalIntegrable _ _)
            ((continuous_const.add hcontB).intervalIntegrable _ _) fun r hr => ?_
          have hsplit : memOp (K L) v r - markovOp (viscousRates ν) (v r) =
              memOp (fun p τ => K L p τ - bandKernels (viscousRates ν) L p τ) v r +
                (memOp (bandKernels (viscousRates ν) L) v r - markovOp (viscousRates ν) (v r)) := by
            funext p
            have := kernelAction_sub_kernel (g := fun r => v r p) (hKc L p) (hBc L hL p)
              ((continuous_apply p).comp hv.continuous) r
            simp only [Pi.add_apply, Pi.sub_apply, memOp]
            linear_combination this
          rw [hsplit]
          refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
          exact norm_memOp_le (fun p => (hKc L p).sub (hBc L hL p)) hv.continuous
            (by positivity) hr.1 hRv0 (fun p => hdiff L hL p r hr)
            fun q hq => hRv q ⟨hq.1, hq.2.trans hr.2⟩
      _ = t * (t / L * Rv) + ∫ r in (0 : ℝ)..t, ‖memOp (bandKernels (viscousRates ν) L) v r -
            markovOp (viscousRates ν) (v r)‖ := by
          rw [intervalIntegral.integral_add intervalIntegrable_const (hcontB.intervalIntegrable _ _),
            intervalIntegral.integral_const, smul_eq_mul, sub_zero]

#print axioms memory_stability
#print axioms memory_solutions_tendstoUniformlyOn
#print axioms integral_norm_gaussianKernel_le
#print axioms gaussian_defect_tendsto
#print axioms memory_shadow_tendsto_navier_stokes
#print axioms exists_diagonal_refinement
#print axioms finite_wholes_tendsto_navier_stokes

end Unification.OscillatorNavierStokes
