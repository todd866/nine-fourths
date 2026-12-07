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
# State formation: critical slowing down as the operational signature

In the consumer–resource model of `Unification.StateFormation.Cycles`, as
individuals holding extracting roles tighten the legible layer `τ` toward the
Hopf instability threshold `τ*` from below (`τ → (τ*)⁻`), the Jacobian trace
`tr J(τ)` rises smoothly to `0` while `det J(τ)` stays strictly positive.

This module proves the operational pre-bust signature (Scheffer et al. 2009):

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
   perturbation to any target fraction `θ ∈ (0, 1)` diverge to `+∞`.
4. **Time-series early-warning indicators (`lag1Autocorr_tendsto_one`,
   `varAmplification_tendsto_atTop`):**
   At any fixed sampling interval `Δt > 0`, the lag-1 perturbation multiplier
   `ρ(τ) = exp(-κ(τ) Δt)` tends to `1⁻` and the stationary variance
   amplification factor `1 / (1 - ρ(τ)²)` under repeated perturbations diverges
   to `+∞`.
5. **Combined chain (`stateFormation_chain`):**
   Links the short-run extraction incentive (`Yield`), the Hopf instability
   threshold (`Cycles`), and the operational critical-slowing signature
   (`Signature`) in one theorem.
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

/-- Characteristic `e`-folding recovery time `1 / κ(τ)` after a perturbation. -/
def recoveryTime (p : ConsumerResource) (τ : ℝ) : ℝ :=
  (returnRate p τ)⁻¹

/-- Exact time `(-log θ) / κ(τ)` for a perturbation along the slowest mode to
decay to target fraction `θ ∈ (0, 1)`. -/
def dampingTime (p : ConsumerResource) (θ τ : ℝ) : ℝ :=
  -Real.log θ / returnRate p τ

/-- Lag-1 perturbation autocorrelation `ρ(τ) = exp(-κ(τ) Δt)` at fixed observation
interval `Δt > 0` (Scheffer et al. 2009). -/
def lag1Autocorr (p : ConsumerResource) (Δt τ : ℝ) : ℝ :=
  Real.exp (-returnRate p τ * Δt)

/-- Stationary variance amplification factor `1 / (1 - ρ(τ)²)` under repeated
unit perturbations along the slowest mode (Scheffer et al. 2009). -/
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

/-- **Diverging perturbation recovery time before the bust:**
As `τ → (τ*)⁻`, the `e`-folding recovery time `1 / κ(τ)` diverges to `+∞`. -/
theorem recoveryTime_tendsto_atTop (p : ConsumerResource) :
    Tendsto (recoveryTime p) (nhdsWithin p.tauStar (Set.Iio p.tauStar)) atTop :=
  tendsto_inv_nhdsGT_zero.comp (returnRate_tendsto_nhdsGT_zero p)

/-- Exact damping relation: after `t = dampingTime p θ τ`, a perturbation along
the slowest mode decays to fraction `θ` (`exp(-κ(τ) * t) = θ`). -/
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

/-! ### Operational time-series indicators under repeated perturbations -/

/-- In the stable interior regime, the lag-1 perturbation autocorrelation sits
strictly in `(0, 1)`. -/
theorem lag1Autocorr_mem_Ioo (p : ConsumerResource)
    {Δt τ : ℝ} (hΔ : 0 < Δt) (hmin : p.tauMin < τ) (hlt : τ < p.tauStar) :
    0 < lag1Autocorr p Δt τ ∧ lag1Autocorr p Δt τ < 1 := by
  unfold lag1Autocorr
  have hκ : 0 < returnRate p τ := returnRate_pos p hmin hlt
  have hneg : -returnRate p τ * Δt < 0 := by nlinarith
  exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr hneg⟩

/-- **Rising autocorrelation early warning (Scheffer et al. 2009):**
At any fixed observation cadence `Δt > 0`, `ρ(τ) = exp(-κ(τ) Δt) → 1` as `τ → (τ*)⁻`. -/
theorem lag1Autocorr_tendsto_one (p : ConsumerResource) (Δt : ℝ) :
    Tendsto (lag1Autocorr p Δt)
      (nhdsWithin p.tauStar (Set.Iio p.tauStar)) (nhds 1) := by
  unfold lag1Autocorr
  have harg : Tendsto (fun τ => -returnRate p τ * Δt)
      (nhdsWithin p.tauStar (Set.Iio p.tauStar)) (nhds 0) := by
    simpa using ((returnRate_tendsto_zero p).neg).mul_const Δt
  simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp harg

/-- **Diverging variance amplification early warning (Scheffer et al. 2009):**
At any fixed observation cadence `Δt > 0`, the stationary variance amplification
factor `1 / (1 - ρ(τ)²)` under repeated perturbations diverges to `+∞` as `τ → (τ*)⁻`. -/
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

/-! ### Combined chain: incentive → instability threshold → operational signature -/

/-- **End-to-end state-formation theorem:**
(1) *Incentive (`Yield`):* at any fixed positive reservoir, tightening `τ`
raises short-run output, yet past `τ_MSY = r / 2` it lowers equilibrium
reservoir, sustainable yield, and equilibrium concentrated stock.
(2) *Instability (`Cycles`):* in the saturating consumer–resource apparatus, the
interior equilibrium satisfies all algebraic and transversality Hopf conditions
at `τ*` (stable below `τ*`, unstable above `τ*`), and under any discrete fiscal
step `Δt > 0` instability sets in strictly earlier at `τ*_disc(Δt) < τ*`.
(3) *Operational signature (`Signature`):* as `τ → (τ*)⁻`, the slowest return
rate vanishes, perturbation recovery time diverges, lag-1 autocorrelation tends
to `1`, and perturbation variance amplification diverges. -/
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
