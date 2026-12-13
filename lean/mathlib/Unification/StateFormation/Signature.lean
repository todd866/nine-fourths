/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Unification.StateFormation.Yield
import Unification.StateFormation.Cycles

/-!
# State formation: critical slowing down and scalar AR(1) proxies

As tightness `τ` approaches `τ*` from below, the linear return rate tends to
zero and the recovery time diverges. The Jacobian in
`Unification.StateFormation.Cycles` has trace tending to zero and positive
determinant near the threshold.

## What is proved

1. **Spectral identification (`eigPlus_charpoly`, `eigMinus_charpoly`,
   `max_re_eq_leadingRealPart`):**
   For any planar linearization with trace `T` and determinant `D`, the complex
   roots `λ₊, λ₋` of `λ² - T λ + D = 0` satisfy
   `max (Re λ₊) (Re λ₋) = (T + √(T² - 4 D)) / 2` (with `√x = 0` for `x ≤ 0`).
2. **Damped-oscillatory approach window (`oscillatory_window_below_tauStar`):**
   Because `tr J(τ*) = 0` and `det J(τ*) > 0`, there is an interval
   `(τ* - δ, τ*)` on which `(tr J(τ))² < 4 det J(τ)`, so both eigenvalues form
   a damped complex conjugate pair with real part `tr J(τ) / 2 < 0`. Inside
   this window, tightening `τ` strictly reduces the return rate and strictly
   lengthens recovery time after perturbations.
3. **Critical slowing down (`leadingRe_tendsto_zero`, `returnRate_tendsto_zero`,
   `recoveryTime_tendsto_atTop`, `dampingTime_tendsto_atTop`):**
   As `τ → (τ*)⁻`, the leading eigenvalue real part tends to `0`, the slowest
   return rate `κ(τ) = -Re λ_lead(τ)` tends to `0⁺`, and both the `e`-folding
   recovery time `1 / κ(τ)` and the time `(-log θ) / κ(τ)` to damp a
   mode envelope to any target fraction `θ ∈ (0, 1)` diverge to `+∞`.
4. **Scalar AR(1) proxies (`lag1Autocorr_tendsto_one`,
   `varAmplification_tendsto_atTop`)**
   For fixed `Δt > 0`, `ρ = exp(-κ(τ) Δt)` tends to one from below and
   `1 / (1 - ρ²)` diverges. Interpreting these as lag-one correlation and
   stationary variance assumes a scalar AR(1) process with independent
   unit-variance innovations. Lean proves limits of the formulas only.
   An observed oscillatory mode can also have a cosine factor in its correlation.
5. **Combined chain (`stateFormation_chain`)**
   Combines the yield reversal, continuous Hopf conditions, ordering of the
   discrete determinant crossing and continuous threshold, and scalar limits.
-/

namespace Unification.StateFormation.Signature

open Filter Topology
open Unification.StateFormation.Yield
open Unification.StateFormation.Cycles

noncomputable section

/-! ### Exact eigenvalues and leading real part of a planar linearization -/

/-- Upper root `λ₊` of the quadratic characteristic equation `λ² - T λ + D = 0`
in `ℂ`. -/
def eigPlus (T D : ℝ) : ℂ :=
  if 4 * D ≤ T ^ 2 then
    (((T + Real.sqrt (T ^ 2 - 4 * D)) / 2 : ℝ) : ℂ)
  else
    ⟨T / 2, Real.sqrt (4 * D - T ^ 2) / 2⟩

/-- Lower root `λ₋` of the quadratic characteristic equation `λ² - T λ + D = 0`
in `ℂ`. -/
def eigMinus (T D : ℝ) : ℂ :=
  if 4 * D ≤ T ^ 2 then
    (((T - Real.sqrt (T ^ 2 - 4 * D)) / 2 : ℝ) : ℂ)
  else
    ⟨T / 2, -(Real.sqrt (4 * D - T ^ 2) / 2)⟩

/-- Leading (least-negative) real part of the eigenvalues of a `2 × 2` real matrix
with trace `T` and determinant `D`. Because `Real.sqrt x = 0` for `x ≤ 0`, this
equals `(T + √(T² - 4 D)) / 2` in the real-eigenvalue regime and `T / 2` in the
complex-conjugate regime. -/
def leadingRealPart (T D : ℝ) : ℝ :=
  (T + Real.sqrt (T ^ 2 - 4 * D)) / 2

/-- `λ₊` satisfies the characteristic equation `λ² - T λ + D = 0`. -/
theorem eigPlus_charpoly (T D : ℝ) :
    (eigPlus T D) ^ 2 - (T : ℂ) * eigPlus T D + (D : ℂ) = 0 := by
  unfold eigPlus
  split_ifs with h
  · have hnonneg : 0 ≤ T ^ 2 - 4 * D := by linarith
    norm_cast
    have hsq : Real.sqrt (T ^ 2 - 4 * D) ^ 2 = T ^ 2 - 4 * D := Real.sq_sqrt hnonneg
    nlinarith
  · have hnonneg : 0 ≤ 4 * D - T ^ 2 := by linarith
    have hsq : Real.sqrt (4 * D - T ^ 2) * Real.sqrt (4 * D - T ^ 2) = 4 * D - T ^ 2 :=
      Real.mul_self_sqrt hnonneg
    rw [pow_two]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.sub_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re]
      nlinarith
    · simp only [Complex.add_im, Complex.sub_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.zero_im]
      ring

/-- `λ₋` satisfies the characteristic equation `λ² - T λ + D = 0`. -/
theorem eigMinus_charpoly (T D : ℝ) :
    (eigMinus T D) ^ 2 - (T : ℂ) * eigMinus T D + (D : ℂ) = 0 := by
  unfold eigMinus
  split_ifs with h
  · have hnonneg : 0 ≤ T ^ 2 - 4 * D := by linarith
    norm_cast
    have hsq : Real.sqrt (T ^ 2 - 4 * D) ^ 2 = T ^ 2 - 4 * D := Real.sq_sqrt hnonneg
    nlinarith
  · have hnonneg : 0 ≤ 4 * D - T ^ 2 := by linarith
    have hsq : Real.sqrt (4 * D - T ^ 2) * Real.sqrt (4 * D - T ^ 2) = 4 * D - T ^ 2 :=
      Real.mul_self_sqrt hnonneg
    rw [pow_two]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.sub_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re]
      nlinarith
    · simp only [Complex.add_im, Complex.sub_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.zero_im]
      ring

/-- Vieta sum: `λ₊ + λ₋ = T`. -/
theorem eig_sum (T D : ℝ) :
    eigPlus T D + eigMinus T D = (T : ℂ) := by
  unfold eigPlus eigMinus
  split_ifs
  · norm_cast; ring
  · apply Complex.ext
    · simp only [Complex.add_re, Complex.ofReal_re]; ring
    · simp only [Complex.add_im, Complex.ofReal_im]; ring

/-- Vieta product: `λ₊ * λ₋ = D`. -/
theorem eig_prod (T D : ℝ) :
    eigPlus T D * eigMinus T D = (D : ℂ) := by
  unfold eigPlus eigMinus
  split_ifs with h
  · have hnonneg : 0 ≤ T ^ 2 - 4 * D := by linarith
    norm_cast
    have hsq : Real.sqrt (T ^ 2 - 4 * D) ^ 2 = T ^ 2 - 4 * D := Real.sq_sqrt hnonneg
    nlinarith
  · have hnonneg : 0 ≤ 4 * D - T ^ 2 := by linarith
    have hsq : Real.sqrt (4 * D - T ^ 2) * Real.sqrt (4 * D - T ^ 2) = 4 * D - T ^ 2 :=
      Real.mul_self_sqrt hnonneg
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.ofReal_re]; nlinarith
    · simp only [Complex.mul_im, Complex.ofReal_im]; ring

/-- The maximum of the real parts of `λ₊` and `λ₋` equals `leadingRealPart T D`. -/
theorem max_re_eq_leadingRealPart (T D : ℝ) :
    max (eigPlus T D).re (eigMinus T D).re = leadingRealPart T D := by
  unfold eigPlus eigMinus leadingRealPart
  split_ifs with h
  · simp only [Complex.ofReal_re]
    have hs : 0 ≤ Real.sqrt (T ^ 2 - 4 * D) := Real.sqrt_nonneg _
    exact max_eq_left (by linarith)
  · have hle : T ^ 2 - 4 * D ≤ 0 := by linarith
    rw [Real.sqrt_eq_zero_of_nonpos hle, add_zero, max_self]

/-- In the complex-conjugate regime (`T² ≤ 4 D`), the leading real part is `T / 2`. -/
theorem leadingRealPart_eq_half_trace {T D : ℝ} (h : T ^ 2 ≤ 4 * D) :
    leadingRealPart T D = T / 2 := by
  unfold leadingRealPart
  have hle : T ^ 2 - 4 * D ≤ 0 := by linarith
  rw [Real.sqrt_eq_zero_of_nonpos hle, add_zero]

/-- Whenever `T < 0` and `D > 0`, the leading real part is strictly negative
(asymptotic linear stability). -/
theorem leadingRealPart_neg {T D : ℝ} (hT : T < 0) (hD : 0 < D) :
    leadingRealPart T D < 0 := by
  unfold leadingRealPart
  by_cases hdisc : T ^ 2 - 4 * D ≤ 0
  · rw [Real.sqrt_eq_zero_of_nonpos hdisc, add_zero]
    linarith
  · push Not at hdisc
    have hsq : Real.sqrt (T ^ 2 - 4 * D) < -T := by
      have hnonneg : 0 ≤ T ^ 2 - 4 * D := le_of_lt hdisc
      have hnegT : 0 < -T := by linarith
      have hsq_lt : (Real.sqrt (T ^ 2 - 4 * D)) ^ 2 < (-T) ^ 2 := by
        rw [Real.sq_sqrt hnonneg]
        nlinarith
      nlinarith [Real.sqrt_nonneg (T ^ 2 - 4 * D)]
    linarith

/-! ### Critical slowing down in the consumer–resource state-formation model -/

/-- Leading eigenvalue real part of the consumer–resource Jacobian at tightness `τ`. -/
def leadingRe (p : ConsumerResource) (τ : ℝ) : ℝ :=
  leadingRealPart (p.jacTrace τ) (p.jacDet τ)

/-- Slowest linear return rate `κ(τ) = -leadingRe(τ)` back to equilibrium after
a small perturbation. Positive for `τ_min < τ < τ*`. -/
def returnRate (p : ConsumerResource) (τ : ℝ) : ℝ :=
  -leadingRe p τ

/-- On `τ_min < τ < τ*`, the positive return rate gives the exponential
envelope an `e`-folding recovery time of `1 / κ(τ)`. -/
def recoveryTime (p : ConsumerResource) (τ : ℝ) : ℝ :=
  (returnRate p τ)⁻¹

/-- For `τ_min < τ < τ*` and `0 < θ < 1`, the time for the slowest mode's
exponential envelope to decay to fraction `θ` of its initial value. -/
def dampingTime (p : ConsumerResource) (θ τ : ℝ) : ℝ :=
  -Real.log θ / returnRate p τ

/-- The envelope multiplier `exp(-κ(τ) Δt)`, used as a scalar AR(1)
lag-one correlation proxy for `Δt > 0` in the stable interior. -/
def lag1Autocorr (p : ConsumerResource) (Δt τ : ℝ) : ℝ :=
  Real.exp (-returnRate p τ * Δt)

/-- Scalar AR(1) variance proxy `1 / (1 - ρ²)`, interpreted for `|ρ| < 1`
with independent unit-variance innovations. -/
def varAmplification (p : ConsumerResource) (Δt τ : ℝ) : ℝ :=
  (1 - (lag1Autocorr p Δt τ) ^ 2)⁻¹

/-- Throughout the stable interior regime `τ_min < τ < τ*`, the slowest return
rate `κ(τ)` is strictly positive. -/
theorem returnRate_pos (p : ConsumerResource) {τ : ℝ}
    (hmin : p.tauMin < τ) (hlt : τ < p.tauStar) :
    0 < returnRate p τ := by
  unfold returnRate leadingRe
  have htr : p.jacTrace τ < 0 := p.jacTrace_neg_of_lt (lt_trans p.tauMin_pos hmin) hlt
  have hdet : 0 < p.jacDet τ := p.jacDet_pos hmin
  have hneg := leadingRealPart_neg htr hdet
  linarith

/-- Continuity of `jacTrace` at every `τ ≠ 0`. -/
theorem continuousAt_jacTrace (p : ConsumerResource) {τ : ℝ} (hτ : τ ≠ 0) :
    ContinuousAt p.jacTrace τ :=
  (p.hasDerivAt_jacTrace hτ).continuousAt

/-- Continuity of `jacDet` at every `τ ≠ 0`. -/
theorem continuousAt_jacDet (p : ConsumerResource) {τ : ℝ} (hτ : τ ≠ 0) :
    ContinuousAt p.jacDet τ := by
  have hfun : p.jacDet = fun x =>
      (p.r * p.m * (p.e - p.m * p.b) / p.e) * (1 - p.tauMin / x) := by
    ext x
    exact p.jacDet_eq x
  rw [hfun]
  have hdiv : ContinuousAt (fun x : ℝ => p.tauMin / x) τ :=
    continuousAt_const.div continuousAt_id hτ
  exact continuousAt_const.mul (continuousAt_const.sub hdiv)

/-- **Damped-oscillatory approach window below `τ*`:**
Because `tr J(τ*) = 0` and `det J(τ*) > 0`, there exists `δ > 0` such that
`τ_min < τ* - δ` and on `(τ* - δ, τ*)`, `(tr J(τ))² < 4 det J(τ)`, so the
leading real part is identically `tr J(τ) / 2` and the return rate is
`-tr J(τ) / 2`. -/
theorem oscillatory_window_below_tauStar (p : ConsumerResource) :
    ∃ δ > 0, p.tauMin < p.tauStar - δ ∧
      ∀ τ, p.tauStar - δ < τ → τ < p.tauStar →
        (p.jacTrace τ) ^ 2 < 4 * p.jacDet τ ∧
        leadingRe p τ = p.jacTrace τ / 2 ∧
        returnRate p τ = -(p.jacTrace τ) / 2 := by
  have hτ_ne : p.tauStar ≠ 0 := ne_of_gt p.tauStar_pos
  have hcont : ContinuousAt (fun τ => (p.jacTrace τ) ^ 2 - 4 * p.jacDet τ) p.tauStar :=
    ((continuousAt_jacTrace p hτ_ne).pow 2).sub
      (continuousAt_const.mul (continuousAt_jacDet p hτ_ne))
  have hval : (p.jacTrace p.tauStar) ^ 2 - 4 * p.jacDet p.tauStar < 0 := by
    rw [p.jacTrace_zero_at_tauStar]
    have hdet := p.jacDet_pos p.tauMin_lt_tauStar
    nlinarith
  have hev : ∀ᶠ τ in nhds p.tauStar, (p.jacTrace τ) ^ 2 - 4 * p.jacDet τ < 0 :=
    hcont.eventually (gt_mem_nhds hval)
  rcases Metric.eventually_nhds_iff.mp hev with ⟨ε, hε, hball⟩
  set δ := min (ε / 2) ((p.tauStar - p.tauMin) / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith [p.tauMin_lt_tauStar])
  have hδ_lt_ε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδ_min : p.tauMin < p.tauStar - δ := by
    have hle : δ ≤ (p.tauStar - p.tauMin) / 2 := min_le_right _ _
    linarith [p.tauMin_lt_tauStar]
  refine ⟨δ, hδ_pos, hδ_min, ?_⟩
  intro τ hlo hhi
  have hdist : dist τ p.tauStar < ε := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hdisc : (p.jacTrace τ) ^ 2 < 4 * p.jacDet τ := by
    have := hball hdist
    linarith
  have hlead : leadingRe p τ = p.jacTrace τ / 2 :=
    leadingRealPart_eq_half_trace (le_of_lt hdisc)
  have hret : returnRate p τ = -(p.jacTrace τ) / 2 := by
    unfold returnRate
    rw [hlead]
    ring
  exact ⟨hdisc, hlead, hret⟩

/-- Inside the oscillatory approach window, tightening `τ` strictly lowers the
return rate and strictly lengthens the recovery time after perturbations. -/
theorem monotone_slowing_near_tauStar (p : ConsumerResource) :
    ∃ δ > 0, p.tauMin < p.tauStar - δ ∧
      ∀ τ₁ τ₂, p.tauStar - δ < τ₁ → τ₁ < τ₂ → τ₂ < p.tauStar →
        returnRate p τ₂ < returnRate p τ₁ ∧
        recoveryTime p τ₁ < recoveryTime p τ₂ := by
  obtain ⟨δ, hδ, hmin, hwin⟩ := oscillatory_window_below_tauStar p
  refine ⟨δ, hδ, hmin, ?_⟩
  intro τ₁ τ₂ h1 h12 h2
  have h1_lt : τ₁ < p.tauStar := lt_trans h12 h2
  have h2_gt : p.tauStar - δ < τ₂ := lt_trans h1 h12
  have h1_min : p.tauMin < τ₁ := lt_trans hmin h1
  have h2_min : p.tauMin < τ₂ := lt_trans h1_min h12
  have hret1 := (hwin τ₁ h1 h1_lt).2.2
  have hret2 := (hwin τ₂ h2_gt h2).2.2
  have htr_lt : p.jacTrace τ₁ < p.jacTrace τ₂ :=
    p.jacTrace_strictMono (lt_trans p.tauMin_pos h1_min) h12
  have hret_lt : returnRate p τ₂ < returnRate p τ₁ := by
    rw [hret1, hret2]
    linarith
  have hret2_pos : 0 < returnRate p τ₂ := returnRate_pos p h2_min h2
  have hrec_lt : recoveryTime p τ₁ < recoveryTime p τ₂ := by
    unfold recoveryTime
    exact inv_strictAnti₀ hret2_pos hret_lt
  exact ⟨hret_lt, hrec_lt⟩

/-- **Critical slowing down (leading eigenvalue real part → 0):**
As `τ → τ*`, `leadingRe p τ → 0`. -/
theorem leadingRe_tendsto_zero (p : ConsumerResource) :
    Tendsto (leadingRe p) (nhds p.tauStar) (nhds 0) := by
  have hτ_ne : p.tauStar ≠ 0 := ne_of_gt p.tauStar_pos
  have htr : Tendsto p.jacTrace (nhds p.tauStar) (nhds 0) := by
    simpa [p.jacTrace_zero_at_tauStar] using (continuousAt_jacTrace p hτ_ne).tendsto
  have hdet : Tendsto p.jacDet (nhds p.tauStar) (nhds (p.jacDet p.tauStar)) :=
    (continuousAt_jacDet p hτ_ne).tendsto
  have hdisc : Tendsto (fun τ => (p.jacTrace τ) ^ 2 - 4 * p.jacDet τ)
      (nhds p.tauStar) (nhds (-(4 * p.jacDet p.tauStar))) := by
    have hsq : Tendsto (fun τ => (p.jacTrace τ) ^ 2) (nhds p.tauStar) (nhds 0) := by
      simpa using htr.pow 2
    have h4 : Tendsto (fun τ => 4 * p.jacDet τ) (nhds p.tauStar)
        (nhds (4 * p.jacDet p.tauStar)) := hdet.const_mul 4
    simpa using hsq.sub h4
  have hsqrt : Tendsto (fun τ => Real.sqrt ((p.jacTrace τ) ^ 2 - 4 * p.jacDet τ))
      (nhds p.tauStar) (nhds 0) := by
    have hval : Real.sqrt (-(4 * p.jacDet p.tauStar)) = 0 := by
      apply Real.sqrt_eq_zero_of_nonpos
      linarith [p.jacDet_pos p.tauMin_lt_tauStar]
    have hcomp := (Real.continuous_sqrt.tendsto (-(4 * p.jacDet p.tauStar))).comp hdisc
    simpa [Function.comp_def, hval] using hcomp
  unfold leadingRe leadingRealPart
  simpa using (htr.add hsqrt).div_const 2

/-- **Slowest return rate tends to zero from above as `τ → (τ*)⁻`:**
`κ(τ) → 0⁺`. -/
theorem returnRate_tendsto_nhdsGT_zero (p : ConsumerResource) :
    Tendsto (returnRate p) (nhdsWithin p.tauStar (Set.Iio p.tauStar))
      (nhdsWithin 0 (Set.Ioi 0)) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have hzero : Tendsto (returnRate p) (nhds p.tauStar) (nhds 0) := by
      unfold returnRate
      simpa using (leadingRe_tendsto_zero p).neg
    exact hzero.mono_left nhdsWithin_le_nhds
  · have hmem : Set.Ioo p.tauMin p.tauStar ∈ nhdsWithin p.tauStar (Set.Iio p.tauStar) :=
      Ioo_mem_nhdsLT p.tauMin_lt_tauStar
    filter_upwards [hmem] with τ hτ
    exact returnRate_pos p hτ.1 hτ.2

/-- Slowest return rate tends to `0` as `τ → (τ*)⁻`. -/
theorem returnRate_tendsto_zero (p : ConsumerResource) :
    Tendsto (returnRate p) (nhdsWithin p.tauStar (Set.Iio p.tauStar)) (nhds 0) :=
  (returnRate_tendsto_nhdsGT_zero p).mono_right nhdsWithin_le_nhds

/-- As `τ → (τ*)⁻`, the `e`-folding recovery time `1 / κ(τ)` diverges to `+∞`. -/
theorem recoveryTime_tendsto_atTop (p : ConsumerResource) :
    Tendsto (recoveryTime p) (nhdsWithin p.tauStar (Set.Iio p.tauStar)) atTop :=
  tendsto_inv_nhdsGT_zero.comp (returnRate_tendsto_nhdsGT_zero p)

/-- For `τ_min < τ < τ*` and every `θ > 0`, the formula solves
`exp(-κ(τ) * t) = θ`. It describes forward decay only for `0 < θ < 1`.
At `θ = 1` the time is zero, and for `θ > 1` it is negative. -/
theorem dampingTime_identity (p : ConsumerResource)
    {θ τ : ℝ} (hθ : 0 < θ) (hmin : p.tauMin < τ) (hlt : τ < p.tauStar) :
    Real.exp (-returnRate p τ * dampingTime p θ τ) = θ := by
  unfold dampingTime
  have hκ : returnRate p τ ≠ 0 := ne_of_gt (returnRate_pos p hmin hlt)
  have hexp : -returnRate p τ * (-Real.log θ / returnRate p τ) = Real.log θ := by
    field_simp [hκ]
  rw [hexp, Real.exp_log hθ]

/-- For any target damping fraction `θ ∈ (0, 1)`, the recovery time
`dampingTime p θ τ` diverges to `+∞` as `τ → (τ*)⁻`. -/
theorem dampingTime_tendsto_atTop (p : ConsumerResource)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    Tendsto (fun τ => dampingTime p θ τ)
      (nhdsWithin p.tauStar (Set.Iio p.tauStar)) atTop := by
  have hlog : 0 < -Real.log θ := by
    have := Real.log_neg hθ0 hθ1
    linarith
  have hfun : (fun τ => dampingTime p θ τ) = fun τ => (-Real.log θ) * recoveryTime p τ := by
    ext τ
    unfold dampingTime recoveryTime
    ring
  rw [hfun]
  exact Filter.Tendsto.const_mul_atTop hlog (recoveryTime_tendsto_atTop p)

/-! ### Limits of scalar AR(1) proxies -/

/-- For `Δt > 0` and `τ_min < τ < τ*`, the multiplier lies in `(0, 1)`. -/
theorem lag1Autocorr_mem_Ioo (p : ConsumerResource)
    {Δt τ : ℝ} (hΔ : 0 < Δt) (hmin : p.tauMin < τ) (hlt : τ < p.tauStar) :
    0 < lag1Autocorr p Δt τ ∧ lag1Autocorr p Δt τ < 1 := by
  unfold lag1Autocorr
  have hκ : 0 < returnRate p τ := returnRate_pos p hmin hlt
  have hneg : -returnRate p τ * Δt < 0 := by nlinarith
  exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr hneg⟩

/-- For any fixed real `Δt`, the multiplier `exp(-κ(τ) Δt)` tends to one
as `τ → (τ*)⁻`. -/
theorem lag1Autocorr_tendsto_one (p : ConsumerResource) (Δt : ℝ) :
    Tendsto (lag1Autocorr p Δt)
      (nhdsWithin p.tauStar (Set.Iio p.tauStar)) (nhds 1) := by
  unfold lag1Autocorr
  have harg : Tendsto (fun τ => -returnRate p τ * Δt)
      (nhdsWithin p.tauStar (Set.Iio p.tauStar)) (nhds 0) := by
    simpa using ((returnRate_tendsto_zero p).neg).mul_const Δt
  simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp harg

/-- For fixed `Δt > 0`, the variance proxy `1 / (1 - ρ(τ)²)` diverges to
`+∞` as `τ → (τ*)⁻`. -/
theorem varAmplification_tendsto_atTop (p : ConsumerResource)
    {Δt : ℝ} (hΔ : 0 < Δt) :
    Tendsto (varAmplification p Δt)
      (nhdsWithin p.tauStar (Set.Iio p.tauStar)) atTop := by
  unfold varAmplification
  have hden : Tendsto (fun τ => 1 - (lag1Autocorr p Δt τ) ^ 2)
      (nhdsWithin p.tauStar (Set.Iio p.tauStar)) (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have hsq : Tendsto (fun τ => (lag1Autocorr p Δt τ) ^ 2)
          (nhdsWithin p.tauStar (Set.Iio p.tauStar)) (nhds 1) := by
        simpa using (lag1Autocorr_tendsto_one p Δt).pow 2
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hsq
    · have hmem : Set.Ioo p.tauMin p.tauStar ∈ nhdsWithin p.tauStar (Set.Iio p.tauStar) :=
        Ioo_mem_nhdsLT p.tauMin_lt_tauStar
      filter_upwards [hmem] with τ hτ
      have hρ := lag1Autocorr_mem_Ioo p hΔ hτ.1 hτ.2
      have hsq : (lag1Autocorr p Δt τ) ^ 2 < 1 := by nlinarith
      show 0 < 1 - (lag1Autocorr p Δt τ) ^ 2
      linarith
  exact tendsto_inv_nhdsGT_zero.comp hden

/-! ### Yield reversal, stability conditions and scalar limits -/

/-- Tightening increases short-run output at any fixed positive reservoir.
For `τ_MSY ≤ τ₁ < τ₂ < r`, output rises at the old equilibrium while the
new equilibrium reservoir, sustainable yield and concentrated stock fall.

The continuous Hopf conditions give linear stability for `τ_min < τ < τ*`
and instability for `τ > τ*`. For `Δt > 0` the discrete comparison here is
`τ*_disc(Δt) < τ*`. The determinant crosses one there
(`ConsumerResource.discJacDet_sign_change`). Identifying the onset of
instability would also require checking the other discrete stability conditions.

As `τ → (τ*)⁻`, the return rate vanishes, recovery time diverges, the
scalar AR(1) multiplier tends to one and its variance proxy diverges. -/
theorem stateFormation_chain
    (p : ConsumerResource) (s : StockConversion) {Δt : ℝ} (hΔ : 0 < Δt) :
    let lr : LogisticReservoir := ⟨p.r, p.K, p.hr, p.hK⟩
    (∀ C, 0 < C → StrictMono (fun τ => shortRunYield τ C)) ∧
    (∀ τ₁ τ₂, lr.tauMSY ≤ τ₁ → τ₁ < τ₂ → τ₂ < lr.r →
      shortRunYield τ₁ (lr.eqReservoir τ₁) < shortRunYield τ₂ (lr.eqReservoir τ₁) ∧
      lr.eqReservoir τ₂ < lr.eqReservoir τ₁ ∧
      lr.eqYield τ₂ < lr.eqYield τ₁ ∧
      eqStock lr s τ₂ < eqStock lr s τ₁) ∧
    HasHopfConditions p p.tauStar ∧
    p.tauStarDisc Δt < p.tauStar ∧
    Tendsto (returnRate p) (nhdsWithin p.tauStar (Set.Iio p.tauStar)) (nhds 0) ∧
    Tendsto (recoveryTime p) (nhdsWithin p.tauStar (Set.Iio p.tauStar)) atTop ∧
    Tendsto (lag1Autocorr p Δt) (nhdsWithin p.tauStar (Set.Iio p.tauStar)) (nhds 1) ∧
    Tendsto (varAmplification p Δt) (nhdsWithin p.tauStar (Set.Iio p.tauStar)) atTop := by
  intro lr
  refine ⟨fun _ hC => shortRunYield_strictMono hC, ?_, rosenzweigMacArthur_hopfConditions p,
    p.tauStarDisc_lt_tauStar hΔ, returnRate_tendsto_zero p, recoveryTime_tendsto_atTop p,
    lag1Autocorr_tendsto_one p Δt, varAmplification_tendsto_atTop p hΔ⟩
  intro τ₁ τ₂ h1 h12 h2r
  have hrev := shortRun_vs_longRun_reversal lr s h1 h12 h2r
  exact ⟨hrev.1, hrev.2.2.1, hrev.2.2.2.1, hrev.2.2.2.2⟩

end

end Unification.StateFormation.Signature

#print axioms Unification.StateFormation.Signature.eigPlus_charpoly
#print axioms Unification.StateFormation.Signature.eigMinus_charpoly
#print axioms Unification.StateFormation.Signature.max_re_eq_leadingRealPart
#print axioms Unification.StateFormation.Signature.oscillatory_window_below_tauStar
#print axioms Unification.StateFormation.Signature.monotone_slowing_near_tauStar
#print axioms Unification.StateFormation.Signature.leadingRe_tendsto_zero
#print axioms Unification.StateFormation.Signature.returnRate_tendsto_zero
#print axioms Unification.StateFormation.Signature.recoveryTime_tendsto_atTop
#print axioms Unification.StateFormation.Signature.dampingTime_tendsto_atTop
#print axioms Unification.StateFormation.Signature.lag1Autocorr_tendsto_one
#print axioms Unification.StateFormation.Signature.varAmplification_tendsto_atTop
#print axioms Unification.StateFormation.Signature.stateFormation_chain
