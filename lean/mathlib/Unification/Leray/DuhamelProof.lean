import Unification.Leray.Pressure
import Unification.Leray.Duhamel

/-!
# The Duhamel formula for unforced solutions

This module proves step (B2) of Leray's lower bound for unforced solutions: every `Solution`
with `f = 0` satisfies the hypothesis structure `Duhamel` with force term `Φ = 0`.

**THEOREM** (`Solution.hasDerivAt_heatConv_u`, step (i)). Fix `t` and `x`, and let
`Ψ(s) = ∫ G_{ν(t−s)}(x − y) u(s, y) dy`. For `s` between `t₀ ≥ 0` and `t < T`,
`Ψ'(s) = −oseenOp (ν(t − s)) (u(s)) x`. The derivative falls on the kernel and on `u`. The heat
equation `∂_σG = ΔG` and two integrations by parts (`heatConv_laplacian`) turn the kernel term
into `−ν ∫ G Δu`, which cancels the viscous term. What remains is `∫ G (∂ₛu − νΔu) =
−∫ G ((u·∇)u + ∇p)`. The transport part is `conv_transport` (step (ii)), and the pressure part is
`heatConv_gradient_p` (step (iii), in `Unification.Leray.Pressure`).

**THEOREM** (`Solution.duhamel_formula_unforced`, step (iv)). For `0 ≤ t₀ < t < T`,
`u(t, x) = ∫ G_{ν(t−t₀)}(x − y) u(t₀, y) dy − ∫_{t₀}^t oseenOp (ν(t − s)) (u(s)) x ds`. The
rescaled form `Ψ(s) = ∫ G_1(w) u(s, x − √(ν(t − s)) w) dw` is continuous on `[t₀, t]` and equals
`u(t, x)` at `s = t`, so the fundamental theorem of calculus applies on the closed interval. The
integrand is a derivative, hence measurable, and the Oseen bound dominates it by
`C (t − s)^{-1/2}`.

**THEOREM** (`Solution.duhamelOfUnforced`). An unforced solution satisfies `Duhamel` with
`Φ = 0` and `F = 0`.

**RESTRICTION.** For `f = 0` the class `Solution` is expected to contain only `u = 0`, which
would make this statement vacuous. A solution that vanishes outside the fixed compact set `K` for
all `t ∈ [0, T)` has vorticity `ω = ∇×u` vanishing on the open set `ℝ³ ∖ K` for those `t`. `ω`
solves the linear parabolic system `∂ₜω + (u·∇)ω − (ω·∇)u = νΔω` with smooth coefficients, so
unique continuation for parabolic equations (Saut–Scheurer 1987) gives `ω = 0`; a field that is
divergence-free, curl-free and compactly supported is harmonic and zero. That argument is not
formalised here. The unforced theorem is kept as a step of the forced proof; the statement about
a class that is certainly inhabited is `leray_lower_bound_forced_unconditional`
(`Unification.Leray.ForceBound`, with `exists_forced_solution` in `ForcedExample`).
-/

namespace Unification.Leray

open MeasureTheory Set Real Filter
open scoped ContDiff Topology

noncomputable section

/-- **THEOREM**. `∫ ∂_τG_τ(x − y) v(y) dy = ∫ G_τ(x − y) Δv(y) dy` for `v` of class `C^∞` with
compact support. -/
theorem heatConv_laplacian {τ : ℝ} (hτ : 0 < τ) {v : Space → Space} (hv : ContDiff ℝ ∞ v)
    (hvs : HasCompactSupport v) (x : Space) :
    ∫ y, heatKernelTime τ (x - y) • v y = ∫ y, heatKernel τ (x - y) • lap v y := by
  have hG := contDiff_heatKernel τ
  have hdv : ∀ i, ContDiff ℝ ∞ (dir v (e i)) := fun i => contDiff_dir hv _
  have hl : ∀ y, heatKernelTime τ (x - y) • v y =
      ∑ i : Fin 3, dir (dir (heatKernel τ) (e i)) (e i) (x - y) • v y := by
    intro y; rw [heatKernelTime_eq_laplacian hτ, Finset.sum_smul]
  have hr : ∀ y, heatKernel τ (x - y) • lap v y =
      ∑ i : Fin 3, heatKernel τ (x - y) • dir (dir v (e i)) (e i) y := by
    intro y; simp only [lap, iteratedFDeriv_two_eq_dir hv, Finset.smul_sum]
  rw [integral_congr_ae (Eventually.of_forall hl), integral_congr_ae (Eventually.of_forall hr),
    integral_finsetSum, integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← conv_ibp (contDiff_one_of_infty (contDiff_dir hG _)) (contDiff_one_of_infty hv) hvs,
      ← conv_ibp (contDiff_one_of_infty hG) (contDiff_one_of_infty (hdv i))
        (hasCompactSupport_dir hvs _)]
  · intro i _
    exact integrable_kernel_smul hG.continuous
      (continuous_dir (contDiff_one_of_infty (hdv i)) _)
      (hasCompactSupport_dir (hasCompactSupport_dir hvs _) _) x
  · intro i _
    exact integrable_kernel_smul (contDiff_dir (contDiff_dir hG _) _).continuous hv.continuous
      hvs x

lemma continuous_heatKernelTime {τ : ℝ} (hτ : 0 < τ) : Continuous (heatKernelTime τ) := by
  have := continuousOn_heatKernelTime_comp (f := fun _ : Space => τ) (g := id)
    continuousOn_const continuousOn_id (s := univ) (fun _ _ => hτ)
  exact continuousOn_univ.mp this

namespace Solution

variable {ν T : ℝ} (S : Solution ν T)

/-- **THEOREM** (step (i): the time derivative of the heat-propagated velocity). Unforced, for
`0 ≤ t₀ < s < t < T`, `d/ds ∫ G_{ν(t−s)}(x − y) u(s, y) dy = −oseenOp (ν(t − s)) (u(s)) x`. -/
theorem hasDerivAt_heatConv_u (hf : S.Unforced) {t₀ t s : ℝ} (ht₀ : 0 ≤ t₀) (htT : t < T)
    (hs : s ∈ Ioo t₀ t) (x : Space) :
    HasDerivAt (fun r => ∫ y, heatKernel (ν * (t - r)) (x - y) • S.u r y)
      (-oseenOp (ν * (t - s)) (S.u s) x) s := by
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
  have i_p : Integrable fun y => heatKernel (ν * (t - s)) (x - y) • gradient (S.p s) y :=
    integrable_kernel_smul hGc (S.continuous_gradient_p hs') (S.hasCompactSupport_gradient_p hf hsT) x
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
      -(heatKernel (ν * (t - s)) (x - y) • fderiv ℝ (S.u s) y (S.u s y)) -
        heatKernel (ν * (t - s)) (x - y) • gradient (S.p s) y +
        ν • (heatKernel (ν * (t - s)) (x - y) • lap (S.u s) y) := by
    intro y
    rw [S.gradient_p_eq_unforced hf hsT y, smul_comm ν]
    simp only [smul_neg, smul_sub, smul_add]
    abel
  have i_kt' : Integrable fun y => (-ν) • (heatKernelTime (ν * (t - s)) (x - y) • S.u s y) :=
    i_kt.smul (-ν)
  have i_al : Integrable fun y => -(heatKernel (ν * (t - s)) (x - y) •
      fderiv ℝ (S.u s) y (S.u s y)) - heatKernel (ν * (t - s)) (x - y) • gradient (S.p s) y :=
    i_adv.neg.sub i_p
  have i_lap' : Integrable fun y => ν • (heatKernel (ν * (t - s)) (x - y) • lap (S.u s) y) :=
    i_lap.smul ν
  have i_adv' : Integrable fun y => -(heatKernel (ν * (t - s)) (x - y) •
      fderiv ℝ (S.u s) y (S.u s y)) := i_adv.neg
  rw [e1, integral_add i_ut i_kt', integral_smul,
    heatConv_laplacian hτ hu hus x, integral_congr_ae (Eventually.of_forall e2),
    integral_add i_al i_lap', integral_sub i_adv' i_p,
    integral_neg, integral_smul, conv_transport hτ hu hus (S.div_slice hs') x,
    S.heatConv_gradient_p hf hsT hτ x]
  simp only [oseenOp, neg_smul]
  abel

/-- **THEOREM** (the Duhamel formula, unforced). For `0 ≤ t₀ < t < T`,
`u(t, x) = ∫ G_{ν(t−t₀)}(x − y) u(t₀, y) dy − ∫_{t₀}^t oseenOp (ν(t − s)) (u(s)) x ds`. -/
theorem duhamel_formula_unforced (hf : S.Unforced) {t₀ : ℝ} (ht₀ : t₀ ∈ Ico 0 T) {t : ℝ}
    (ht : t ∈ Ioo t₀ T) (x : Space) :
    S.u t x = (∫ y, heatKernel (ν * (t - t₀)) (x - y) • S.u t₀ y) -
      ∫ s in t₀..t, oseenOp (ν * (t - s)) (S.u s) x := by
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
  have hderiv : ∀ s ∈ Ioo t₀ t, HasDerivAt Ψ (-oseenOp (ν * (t - s)) (S.u s) x) s := by
    intro s hs
    refine (S.hasDerivAt_heatConv_u hf ht₀.1 ht.2 hs x).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hs.2] with r hr
    exact (heatConv_eq_scaled (mul_pos hν (sub_pos.2 hr)) _ x).symm
  have hint : IntervalIntegrable (fun s => -oseenOp (ν * (t - s)) (S.u s) x) volume t₀ t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le htt₀.le]
    have hb : IntegrableOn (fun s => 30 * Real.sqrt 2 * (Real.sqrt ν)⁻¹ * M ^ 2 *
        (t - s) ^ (-(1 / 2 : ℝ))) (Ioc t₀ t) :=
      ((kernel_intervalIntegrable t₀ t).const_mul _).1
    refine hb.mono' ?_ ?_
    · refine (stronglyMeasurable_deriv Ψ).aestronglyMeasurable.congr ?_
      refine (ae_restrict_iff' measurableSet_Ioc).mpr ?_
      filter_upwards [ae_ne_real t] with s hst hs
      exact (hderiv s ⟨hs.1, lt_of_le_of_ne hs.2 hst⟩).deriv
    · refine (ae_restrict_iff' measurableSet_Ioc).mpr ?_
      filter_upwards [ae_ne_real t] with s hst hs
      have hst' : s < t := lt_of_le_of_ne hs.2 hst
      rw [norm_neg]
      have h := norm_oseenOp_le (mul_pos hν (sub_pos.2 hst')) (hu_le s ⟨hs.1.le, hs.2⟩) x
      rw [rpow_neg_half_mul hν (sub_pos.2 hst').le] at h
      calc _ ≤ _ := h
        _ = _ := by ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le htt₀.le hcont hderiv hint
  rw [intervalIntegral.integral_neg, hΨt, hΨt₀] at hftc
  rw [← neg_neg (∫ s in t₀..t, oseenOp (ν * (t - s)) (S.u s) x), hftc]
  abel

/-- **THEOREM** (step (B2) for unforced solutions). An unforced `Solution` satisfies the
Duhamel formula with force term `Φ = 0` and force bound `F = 0`. -/
def duhamelOfUnforced (hf : S.Unforced) : Duhamel S where
  Φ := fun _ _ _ => 0
  F := 0
  F_nonneg := le_rfl
  force_bound := fun _ _ _ _ _ => by simp
  duhamel := fun t₀ ht₀ t ht x => by
    rw [S.duhamel_formula_unforced hf ht₀ ht x]
    simp

@[simp] lemma duhamelOfUnforced_F (hf : S.Unforced) : (S.duhamelOfUnforced hf).F = 0 := rfl

end Solution

/-- **THEOREM** (Leray's lower bound for unforced solutions, no analytic hypothesis). An
unforced smooth solution whose peak speed is unbounded as `t → T⁻` satisfies
`(1/(480√2)) √(ν / (T − t)) ≤ ‖u(t)‖_∞` for every `t ∈ [0, T)`.

**RESTRICTION.** The unforced class is expected to be `{u = 0}` (unique continuation; see the
module docstring), so this may be vacuous. The forced form, on an inhabited class, is
`leray_lower_bound_forced_unconditional`. -/
theorem leray_lower_bound_unconditional {ν T : ℝ} (S : Solution ν T) (hf : S.Unforced)
    (hblow : UnboundedNear S.speed T) {t : ℝ} (ht : t ∈ Ico 0 T) :
    1 / (480 * Real.sqrt 2) * Real.sqrt (ν / (T - t)) ≤ S.speed t :=
  leray_lower_bound_of_duhamel_unforced S (S.duhamelOfUnforced hf) rfl hblow ht

end

end Unification.Leray

#print axioms Unification.Leray.heatConv_laplacian
#print axioms Unification.Leray.Solution.hasDerivAt_heatConv_u
#print axioms Unification.Leray.Solution.duhamel_formula_unforced
#print axioms Unification.Leray.Solution.duhamelOfUnforced
#print axioms Unification.Leray.leray_lower_bound_unconditional
