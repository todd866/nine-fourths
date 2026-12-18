import Unification.Leray.Bootstrap
import Unification.Leray.Solution

/-!
# Leray's lower bound for smooth Navier–Stokes solutions, from the mild formulation

This module assembles Leray's 1934 lower bound for the solution class of
`Unification.Leray.Solution`. The two analytic inputs that are **not** proved here enter as
one named hypothesis structure, `MildOseen`:

* **(B2) Duhamel formula** (field `duhamel`). For `0 ≤ t₀ < t < T`,
  `u(t) = e^{ν(t−t₀)Δ} u(t₀) − ∫_{t₀}^t O_{ν(t−s)}[u(s)] ds + ∫_{t₀}^t Φ_{ν(t−s)}(s) ds`,
  where the heat semigroup is the convolution with `heatKernel`, `O_τ[v] = e^{τΔ} P ∇·(v ⊗ v)`
  is the Oseen operator and `Φ_τ(s) = e^{τΔ} P f(s)` is the force term.
* **(B3) Oseen bound** (field `oseen_bound`). `‖O_τ[v]‖_∞ ≤ C τ^{-1/2} ‖v‖_∞²` for `τ > 0`.
* **Force bound** (field `force_bound`). `‖Φ_τ(s)‖_∞ ≤ F`.

The operators `O` and `Φ` are data of the structure. A proof of (B2) and (B3) would construct
them as the Oseen-kernel and projected-heat convolutions and prove the three fields from the
equations in `Solution`. That is the remaining work (see `docs/LERAY_BOUND.md`).

**THEOREM** (`integralBound_of_mild`, proved). The heat semigroup is an `L∞` contraction
(`HeatKernel.norm_heatConv_le`), so `MildOseen` gives the integral inequality (★) of
`Unification.Leray.Bootstrap` for `M(t) = ‖u(t)‖_∞`:
`M(t) ≤ M(t₀) + F (t − t₀) + (C/√ν) ∫_{t₀}^t M(s)² (t − s)^{-1/2} ds`.

**THEOREM** (`leray_lower_bound`). Under `MildOseen`, a solution whose peak speed is unbounded
as `t → T⁻` satisfies `‖u(t)‖_∞ ≥ √(c₀ ν / (T − t))` on some `[t₁, T)`, `c₀ = 1/(256 C²)`.

**THEOREM** (`leray_lower_bound_unforced`). If the force term vanishes (`F = 0`, as for
`f = 0`), then `‖u(t)‖_∞ ≥ (1/(16 C)) √(ν / (T − t))` for every `t ∈ [0, T)`. The constant
`c = 1/(16 C)` depends only on the Oseen constant `C`, which is universal in the true theorem.
-/

namespace Unification.Leray

open Set MeasureTheory intervalIntegral

noncomputable section

variable {ν T : ℝ}

/-- **HYPOTHESIS** (steps (B2) and (B3), not proved here). The mild formulation of a solution
with the Oseen bound on its nonlinear term and a bound on its force term. -/
structure MildOseen (S : Solution ν T) where
  /-- The Oseen operator `O τ v = e^{τΔ} P ∇·(v ⊗ v)`. -/
  O : ℝ → (Space → Space) → Space → Space
  /-- The force term `Φ τ s = e^{τΔ} P f(s)`. -/
  Φ : ℝ → ℝ → Space → Space
  /-- The Oseen constant. -/
  C : ℝ
  C_pos : 0 < C
  /-- The force bound. -/
  F : ℝ
  F_nonneg : 0 ≤ F
  /-- (B3) `‖e^{τΔ} P ∇·(v ⊗ v)‖_∞ ≤ C τ^{-1/2} ‖v‖_∞²`. -/
  oseen_bound : ∀ τ > 0, ∀ (v : Space → Space) (K : ℝ), (∀ y, ‖v y‖ ≤ K) →
    ∀ x, ‖O τ v x‖ ≤ C * τ ^ (-(1 / 2 : ℝ)) * K ^ 2
  /-- `‖e^{τΔ} P f(s)‖_∞ ≤ F`. -/
  force_bound : ∀ τ > 0, ∀ s ∈ Ico 0 T, ∀ x, ‖Φ τ s x‖ ≤ F
  /-- (B2) The Duhamel formula from any initial time `t₀`. -/
  duhamel : ∀ t₀ ∈ Ico 0 T, ∀ t ∈ Ioo t₀ T, ∀ x,
    S.u t x = (∫ y, heatKernel (ν * (t - t₀)) (x - y) • S.u t₀ y)
      - (∫ s in t₀..t, O (ν * (t - s)) (S.u s) x) + ∫ s in t₀..t, Φ (ν * (t - s)) s x

lemma ae_ne_real (t : ℝ) : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ t := by
  simpa using (Set.countable_singleton t).ae_notMem volume

/-- `(ν τ)^{-1/2} = (√ν)⁻¹ τ^{-1/2}`. -/
lemma rpow_neg_half_mul {ν τ : ℝ} (hν : 0 < ν) (hτ : 0 ≤ τ) :
    (ν * τ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt ν)⁻¹ * τ ^ (-(1 / 2 : ℝ)) := by
  rw [Real.mul_rpow hν.le hτ, Real.sqrt_eq_rpow, Real.rpow_neg hν.le]

/-- **THEOREM**. `MildOseen` gives the integral inequality (★) for the peak speed. -/
theorem integralBound_of_mild (S : Solution ν T) (H : MildOseen S) :
    IntegralBound S.speed T H.C ν H.F := by
  intro t₀ ht₀ t ht
  rcases eq_or_lt_of_le ht.1 with heq | hlt
  · subst heq; simp
  have htI : t ∈ Ioo t₀ T := ⟨hlt, ht.2⟩
  have htT : t ∈ Ico 0 T := ⟨ht₀.1.trans ht.1, ht.2⟩
  have hν := S.ν_pos
  have hsub : ∀ s ∈ Icc t₀ t, s ∈ Ico 0 T :=
    fun s hs => ⟨ht₀.1.trans hs.1, lt_of_le_of_lt hs.2 ht.2⟩
  -- integrability of the bound `M(s)² (t − s)^{-1/2}`
  have hMc : ContinuousOn (fun s => S.speed s ^ 2) (uIcc t₀ t) := by
    rw [uIcc_of_le hlt.le]
    exact ((S.speed_continuousOn).mono hsub).pow 2
  have hint : IntervalIntegrable (fun s => S.speed s ^ 2 * (t - s) ^ (-(1 / 2 : ℝ)))
      volume t₀ t :=
    (kernel_intervalIntegrable t₀ t).continuousOn_mul hMc
  refine ciSup_le fun x => ?_
  rw [H.duhamel t₀ ht₀ t htI x]
  -- the three terms
  have h1 : ‖∫ y, heatKernel (ν * (t - t₀)) (x - y) • S.u t₀ y‖ ≤ S.speed t₀ :=
    norm_heatConv_le (mul_pos hν (sub_pos.mpr hlt)) (S.norm_le_speed ht₀) x
  have h2 : ‖∫ s in t₀..t, H.O (ν * (t - s)) (S.u s) x‖ ≤
      H.C / Real.sqrt ν * ∫ s in t₀..t, S.speed s ^ 2 * (t - s) ^ (-(1 / 2 : ℝ)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.norm_integral_le_of_norm_le hlt.le ?_ (hint.const_mul _)
    filter_upwards [ae_ne_real t] with s hst hs
    have hs' : s < t := lt_of_le_of_ne hs.2 hst
    have hτ : 0 < ν * (t - s) := mul_pos hν (sub_pos.mpr hs')
    have := H.oseen_bound _ hτ (S.u s) (S.speed s)
      (S.norm_le_speed (hsub s ⟨hs.1.le, hs.2⟩)) x
    rw [rpow_neg_half_mul hν (sub_pos.mpr hs').le] at this
    calc _ ≤ _ := this
      _ = _ := by rw [div_eq_mul_inv]; ring
  have h3 : ‖∫ s in t₀..t, H.Φ (ν * (t - s)) s x‖ ≤ H.F * (t - t₀) := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const_ae (a := t₀) (b := t)
      (C := H.F) (f := fun s => H.Φ (ν * (t - s)) s x) ?_
    · rwa [abs_of_pos (sub_pos.mpr hlt)] at this
    filter_upwards [ae_ne_real t] with s hst hs
    rw [uIoc_of_le hlt.le] at hs
    have hs' : s < t := lt_of_le_of_ne hs.2 hst
    exact H.force_bound _ (mul_pos hν (sub_pos.mpr hs')) s (hsub s ⟨hs.1.le, hs.2⟩) x
  calc ‖(∫ y, heatKernel (ν * (t - t₀)) (x - y) • S.u t₀ y)
        - (∫ s in t₀..t, H.O (ν * (t - s)) (S.u s) x) + ∫ s in t₀..t, H.Φ (ν * (t - s)) s x‖
      ≤ ‖(∫ y, heatKernel (ν * (t - t₀)) (x - y) • S.u t₀ y)
          - (∫ s in t₀..t, H.O (ν * (t - s)) (S.u s) x)‖ +
          ‖∫ s in t₀..t, H.Φ (ν * (t - s)) s x‖ := norm_add_le _ _
    _ ≤ ‖∫ y, heatKernel (ν * (t - t₀)) (x - y) • S.u t₀ y‖ +
          ‖∫ s in t₀..t, H.O (ν * (t - s)) (S.u s) x‖ +
          ‖∫ s in t₀..t, H.Φ (ν * (t - s)) s x‖ := by gcongr; exact norm_sub_le _ _
    _ ≤ _ := by linarith

/-- **THEOREM** (Leray's lower bound, forced). Under `MildOseen`, if `‖u(t)‖_∞` is unbounded as
`t → T⁻`, there is `t₁ ∈ [0, T)` with `√(c₀ ν / (T − t)) ≤ ‖u(t)‖_∞` for all `t ∈ [t₁, T)`,
where `c₀ = 1/(256 C²)`. -/
theorem leray_lower_bound (S : Solution ν T) (H : MildOseen S)
    (hblow : UnboundedNear S.speed T) :
    ∃ t₁ ∈ Ico 0 T, ∀ t ∈ Ico t₁ T,
      Real.sqrt (bootConst H.C * ν / (T - t)) ≤ S.speed t :=
  leray_of_integralBound S.T_pos H.C_pos S.ν_pos H.F_nonneg S.speed_continuousOn
    (fun _ ht => S.speed_nonneg ht) (integralBound_of_mild S H) hblow

/-- **THEOREM** (Leray's lower bound, unforced). Under `MildOseen` with force bound `F = 0`,
if `‖u(t)‖_∞` is unbounded as `t → T⁻`, then `(1/(16 C)) √(ν / (T − t)) ≤ ‖u(t)‖_∞` for
every `t ∈ [0, T)`. -/
theorem leray_lower_bound_unforced (S : Solution ν T) (H : MildOseen S) (hF : H.F = 0)
    (hblow : UnboundedNear S.speed T) {t : ℝ} (ht : t ∈ Ico 0 T) :
    1 / (16 * H.C) * Real.sqrt (ν / (T - t)) ≤ S.speed t := by
  have h := leray_of_integralBound_unforced H.C_pos S.ν_pos S.speed_continuousOn
    (fun _ ht => S.speed_nonneg ht) (hF ▸ integralBound_of_mild S H) hblow ht
  have hgap : 0 < T - t := sub_pos.mpr ht.2
  rwa [mul_div_assoc, sqrt_bootConst_mul _ H.C_pos] at h

/-- The same bound in the form `A (T − t)^{-1/2} ≤ ‖u(t)‖_∞`, with `A = √(c₀ ν)`. -/
theorem leray_lower_bound_unforced_rpow (S : Solution ν T) (H : MildOseen S) (hF : H.F = 0)
    (hblow : UnboundedNear S.speed T) {t : ℝ} (ht : t ∈ Ico 0 T) :
    Real.sqrt (bootConst H.C * ν) * (T - t) ^ (-(1 / 2 : ℝ)) ≤ S.speed t :=
  rpow_form ht.2 (leray_of_integralBound_unforced H.C_pos S.ν_pos S.speed_continuousOn
    (fun _ ht => S.speed_nonneg ht) (hF ▸ integralBound_of_mild S H) hblow ht)

end

end Unification.Leray

#print axioms Unification.Leray.integralBound_of_mild
#print axioms Unification.Leray.leray_lower_bound
#print axioms Unification.Leray.leray_lower_bound_unforced
#print axioms Unification.Leray.leray_lower_bound_unforced_rpow
