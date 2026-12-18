import Unification.OscillatorNavierStokes.Elimination
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The Markov limit of the memory term (Wigner–Weisskopf, van Hove)

The exact shadow law (`Elimination.generalized_langevin`) carries a memory term
`∫₀ᵗ K(t-s) u(s) ds`. Here the memory term is shown to become the local damping `γ u(t)` when
the bath becomes dense and its band becomes flat and infinitely wide.

## Model

A continuum bath with spectral density `J : ℝ → ℝ` (coupling weight per unit frequency) has
memory kernel `K_J(τ) = ∫ J(Ω) e^{-iΩτ} dΩ` (`continuumKernel`). A finite bath with
frequencies `Ωⱼ` spaced `Δ` apart and couplings `|cⱼ|² = J(Ωⱼ) Δ` has the Riemann sum of this
integral as its kernel. The flat band of the Wigner–Weisskopf regime is `J = γ/π`.

The flat band itself has no convergent kernel integral, so the flat band is reached as the
limit of a Gaussian band `J_L(Ω) = (γ/π) e^{-(Ω/L)²}` of width `L` (`gaussianDensity`), which is
flat at density `γ/π` as `L → ∞` (`gaussianDensity_tendsto_flat`).

## What is proved

* `kernelAction_scaled`: a kernel of the scaling form `L φ(Lτ)` acts as `∫₀^{Lt} φ(x) g(t - x/L) dx`.
* `markov_limit`: **for every `φ` integrable on `(0, ∞)`, every continuous `g` and every `t > 0`,
  `∫₀ᵗ L φ(L(t-s)) g(s) ds → (∫₀^∞ φ) · g(t)` as `L → ∞`.** Dominated convergence.
* `gaussian_continuumKernel`: the Gaussian band has the exact kernel
  `K_L(τ) = L φ(Lτ)` with `φ(x) = (γ/√π) e^{-x²/4}` (Fourier transform of a Gaussian).
* `gaussianProfile_integral`: `∫₀^∞ φ = γ`. The half on the half-line is the usual factor `1/2`
  of Wigner–Weisskopf: the kernel tends to `2γ δ(τ)` and the integral from `0` to `t` sees half.
* `gaussian_markov_limit`: **the memory term of the Gaussian band tends to `γ g(t)` for every
  continuous `g` and `t > 0`, as the band becomes flat at density `γ/π`.**
* `DenseBathLimit.tendsto_kernelAction`: if the kernels of a sequence of finite baths converge
  uniformly on `[0, t]` to a continuum kernel, their memory terms converge too.

## What is assumed and not proved

`DenseBathLimit` is a hypothesis: that the Riemann sums of a particular sequence of finite
baths converge uniformly on `[0, t]` to the continuum kernel. It is standard for the Gaussian
band (the integrand is smooth and decays fast) but it is not proved here. Only the action of the
memory term on a fixed continuous path converges; convergence of the solutions of the
nonlinear generalized Langevin equation to the solution of the Markovian equation is not proved.
-/

noncomputable section

namespace Unification.OscillatorNavierStokes

open Complex MeasureTheory Filter Set intervalIntegral
open scoped Topology Real Interval

/-- The action `∫₀ᵗ K(t-s) g(s) ds` of a memory kernel on a path. -/
def kernelAction (K : ℝ → ℂ) (g : ℝ → ℂ) (t : ℝ) : ℂ := ∫ s in (0 : ℝ)..t, K (t - s) * g s

theorem memory_eq_kernelAction {ι J : Type*} [Fintype J] (W : Whole ι J) (u : ℝ → ι → ℂ)
    (k : ι) (t : ℝ) : memory W u k t = kernelAction (memoryKernel W k) (fun s => u s k) t := rfl

/-- The kernel `L φ(Lτ)` of width `1/L` and fixed total weight. -/
def scaledKernel (φ : ℝ → ℂ) (L τ : ℝ) : ℂ := (L : ℂ) * φ (L * τ)

theorem kernelAction_scaled (φ g : ℝ → ℂ) {L : ℝ} (hL : 0 < L) (t : ℝ) :
    kernelAction (scaledKernel φ L) g t = ∫ x in (0 : ℝ)..L * t, φ x * g (t - x / L) := by
  have h1 : kernelAction (scaledKernel φ L) g t =
      ∫ σ in (0 : ℝ)..t, (L : ℂ) * (φ (L * σ) * g (t - σ)) := by
    have h := intervalIntegral.integral_comp_sub_left
      (fun σ => (L : ℂ) * (φ (L * σ) * g (t - σ))) (a := 0) (b := t) t
    simp only [sub_self, sub_zero] at h
    rw [← h, kernelAction]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [scaledKernel, sub_sub_cancel]
    ring
  have h3 : (fun σ => φ (L * σ) * g (t - σ)) = fun σ => (fun x => φ x * g (t - x / L)) (L * σ) := by
    funext σ
    simp only [mul_div_cancel_left₀ _ hL.ne']
  have h2 := intervalIntegral.smul_integral_comp_mul_left (fun x => φ x * g (t - x / L)) L
    (a := 0) (b := t)
  rw [h1, intervalIntegral.integral_const_mul, h3, ← Complex.real_smul, h2, mul_zero]

/-- **The Markov limit of a scaled memory kernel.** For every profile `φ` integrable on
`(0, ∞)`, every continuous path `g` and every time `t > 0`, the memory term of the kernel
`L φ(Lτ)` tends to `(∫₀^∞ φ) · g(t)` as the width `1/L` of the kernel goes to `0`. -/
theorem markov_limit {φ g : ℝ → ℂ} (hφ : IntegrableOn φ (Ioi 0)) (hg : Continuous g) {t : ℝ}
    (ht : 0 < t) :
    Tendsto (fun L => kernelAction (scaledKernel φ L) g t) atTop
      (𝓝 ((∫ x in Ioi 0, φ x) * g t)) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg.continuousOn (s := Icc 0 t))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, ht.le⟩)
  set F : ℝ → ℝ → ℂ := fun L => indicator (Ioc 0 (L * t)) (fun x => φ x * g (t - x / L))
  have hF : ∀ L, 0 < L → kernelAction (scaledKernel φ L) g t = ∫ x in Ioi 0, F L x := by
    intro L hL
    rw [kernelAction_scaled φ g hL, intervalIntegral.integral_of_le (by positivity),
      setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr Ioc_subset_Ioi_self]
  have hlim : Tendsto (fun L => ∫ x in Ioi 0, F L x) atTop (𝓝 (∫ x in Ioi 0, φ x * g t)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖φ x‖ * M) ?_ ?_ ?_ ?_
    · refine Eventually.of_forall fun L => ?_
      refine AEStronglyMeasurable.indicator ?_ measurableSet_Ioc
      exact hφ.aestronglyMeasurable.mul
        (hg.comp (continuous_const.sub (continuous_id.div_const L))).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop 0] with L hL
      refine ae_of_all _ fun x => ?_
      by_cases hx : x ∈ Ioc 0 (L * t)
      · simp only [F, indicator_of_mem hx, norm_mul]
        refine mul_le_mul_of_nonneg_left (hM _ ⟨?_, ?_⟩) (norm_nonneg _)
        · rw [sub_nonneg, div_le_iff₀ hL]
          linarith [hx.2]
        · have : 0 ≤ x / L := div_nonneg hx.1.le hL.le
          linarith
      · simp only [F, indicator_of_notMem hx, norm_zero]
        exact mul_nonneg (norm_nonneg _) hM0
    · exact hφ.norm.mul_const M
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
      have hev : (fun L => φ x * g (t - x / L)) =ᶠ[atTop] fun L => F L x := by
        filter_upwards [eventually_gt_atTop (x / t)] with L hL
        have hxL : x < L * t := by
          rw [div_lt_iff₀ ht] at hL
          linarith
        exact (indicator_of_mem (show x ∈ Ioc 0 (L * t) from ⟨hx, hxL.le⟩)
          (fun x => φ x * g (t - x / L))).symm
      refine Tendsto.congr' hev (tendsto_const_nhds.mul ?_)
      have h0 : Tendsto (fun L => t - x / L) atTop (𝓝 (t - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
      rw [sub_zero] at h0
      exact (hg.tendsto t).comp h0
  rw [MeasureTheory.integral_mul_const] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  exact (hF L hL).symm

/-! ## The Gaussian band and its flat limit -/

/-- The memory kernel `K_J(τ) = ∫ J(Ω) e^{-iΩτ} dΩ` of a continuum bath of spectral density
`J`. -/
def continuumKernel (J : ℝ → ℝ) (τ : ℝ) : ℂ := ∫ Ω : ℝ, (J Ω : ℂ) * rot Ω τ

/-- The Gaussian band of width `L` and flat density `γ/π`: `J_L(Ω) = (γ/π) e^{-(Ω/L)²}`. -/
def gaussianDensity (γ L Ω : ℝ) : ℝ := γ / π * Real.exp (-(Ω / L) ^ 2)

/-- The profile `φ(x) = (γ/√π) e^{-x²/4}` of the Gaussian band's kernel. -/
def gaussianProfile (γ : ℝ) (x : ℝ) : ℂ := ((γ / √π * Real.exp (-x ^ 2 / 4) : ℝ) : ℂ)

/-- As the width grows the Gaussian band becomes flat at the Wigner–Weisskopf density `γ/π`. -/
theorem gaussianDensity_tendsto_flat (γ Ω : ℝ) :
    Tendsto (fun L => gaussianDensity γ L Ω) atTop (𝓝 (γ / π)) := by
  have h : Tendsto (fun L => Ω / L) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have h2 : Tendsto (fun L => Real.exp (-(Ω / L) ^ 2)) atTop (𝓝 (Real.exp (-(0 : ℝ) ^ 2))) :=
    (Real.continuous_exp.comp (continuous_neg.comp (continuous_pow 2))).continuousAt.tendsto.comp h
  simpa [gaussianDensity] using h2.const_mul (γ / π)

/-- **The kernel of the Gaussian band.** For width `L > 0`,
`∫ (γ/π) e^{-(Ω/L)²} e^{-iΩτ} dΩ = L φ(Lτ)` with `φ(x) = (γ/√π) e^{-x²/4}`. -/
theorem gaussian_continuumKernel (γ : ℝ) {L : ℝ} (hL : 0 < L) (τ : ℝ) :
    continuumKernel (gaussianDensity γ L) τ = scaledKernel (gaussianProfile γ) L τ := by
  have hb : 0 < ((1 / L ^ 2 : ℝ) : ℂ).re := by
    rw [Complex.ofReal_re]
    positivity
  have hF := fourierIntegral_gaussian hb (-(τ : ℂ))
  have hint : ∀ Ω : ℝ, ((gaussianDensity γ L Ω : ℝ) : ℂ) * rot Ω τ =
      ((γ / π : ℝ) : ℂ) * (cexp (I * -(τ : ℂ) * Ω) * cexp (-((1 / L ^ 2 : ℝ) : ℂ) * Ω ^ 2)) := by
    intro Ω
    simp only [gaussianDensity, rot, Complex.ofReal_mul, Complex.ofReal_exp]
    rw [mul_assoc, mul_comm (cexp _) (cexp _)]
    congr 2
    · congr 1
      ring
    · congr 1
      push_cast
      field_simp
  rw [continuumKernel, funext hint, MeasureTheory.integral_const_mul, hF]
  have hsq : ((π : ℂ) / ((1 / L ^ 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) = ((√π * L : ℝ) : ℂ) := by
    have e : ((π : ℂ) / ((1 / L ^ 2 : ℝ) : ℂ)) = ((π * L ^ 2 : ℝ) : ℂ) := by
      push_cast
      field_simp
    rw [e, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_mul Real.pi_pos.le,
      Real.sqrt_sq hL.le]
  rw [hsq, scaledKernel, gaussianProfile]
  have hπ : (√π : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have hπ2 : (√π : ℝ) ^ 2 = π := Real.sq_sqrt Real.pi_pos.le
  have hexp : cexp (-(-(τ : ℂ)) ^ 2 / (4 * ((1 / L ^ 2 : ℝ) : ℂ))) =
      ((Real.exp (-(L * τ) ^ 2 / 4) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    field_simp
  have e1 : γ / π * √π = γ / √π := by
    field_simp
    rw [Real.sq_sqrt Real.pi_pos.le]
  have key : γ / π * (√π * L * Real.exp (-(L * τ) ^ 2 / 4)) =
      L * (γ / √π * Real.exp (-(L * τ) ^ 2 / 4)) := by
    rw [← e1]
    ring
  rw [hexp]
  exact_mod_cast key

theorem integrableOn_gaussianProfile (γ : ℝ) : IntegrableOn (gaussianProfile γ) (Ioi 0) := by
  have h : Integrable fun x : ℝ => Real.exp (-(1 / 4 : ℝ) * x ^ 2) :=
    integrable_exp_neg_mul_sq (by norm_num)
  have h2 : Integrable fun x : ℝ => γ / √π * Real.exp (-x ^ 2 / 4) := by
    refine (h.const_mul (γ / √π)).congr (Eventually.of_forall fun x => ?_)
    simp only
    congr 2
    ring
  exact h2.ofReal.integrableOn

/-- The profile of the Gaussian kernel has weight `γ` on the half-line. -/
theorem gaussianProfile_integral (γ : ℝ) : ∫ x in Ioi 0, gaussianProfile γ x = γ := by
  have h : ∫ x in Ioi (0 : ℝ), Real.exp (-x ^ 2 / 4) = √π := by
    have e : (fun x : ℝ => Real.exp (-x ^ 2 / 4)) = fun x => Real.exp (-(1 / 4) * x ^ 2) := by
      funext x
      congr 1
      ring
    rw [e, integral_gaussian_Ioi]
    rw [show π / (1 / 4) = 2 ^ 2 * π by ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
    ring
  have hπ : (√π : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  unfold gaussianProfile
  rw [integral_complex_ofReal, MeasureTheory.integral_const_mul, h, div_mul_cancel₀ _ hπ]

/-- **The Markov limit of the Gaussian band.** For every continuous path `g` and time `t > 0`, as
the band becomes flat at density `γ/π`, the memory term tends to the local damping `γ g(t)`. -/
theorem gaussian_markov_limit (γ : ℝ) {g : ℝ → ℂ} (hg : Continuous g) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun L => kernelAction (continuumKernel (gaussianDensity γ L)) g t) atTop
      (𝓝 ((γ : ℂ) * g t)) := by
  have h := markov_limit (integrableOn_gaussianProfile γ) hg ht
  rw [gaussianProfile_integral] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  rw [funext (gaussian_continuumKernel γ hL)]

/-! ## From finite baths to the continuum -/

/-- A sequence of kernels `Kn` (of finite baths) converges to the continuum kernel `K` uniformly
on `[0, t]`. This is a hypothesis about a chosen sequence of finite baths. -/
structure DenseBathLimit (Kn : ℕ → ℝ → ℂ) (K : ℝ → ℂ) (t : ℝ) : Prop where
  /-- Each finite kernel is continuous. -/
  continuous_approx : ∀ n, Continuous (Kn n)
  /-- The continuum kernel is continuous. -/
  continuous_limit : Continuous K
  /-- Uniform convergence on `[0, t]`. -/
  uniform : TendstoUniformlyOn Kn K atTop (Icc 0 t)

/-- Memory terms of finite baths converge to the memory term of their continuum limit. -/
theorem DenseBathLimit.tendsto_kernelAction {Kn : ℕ → ℝ → ℂ} {K : ℝ → ℂ} {t : ℝ}
    (h : DenseBathLimit Kn K t) (ht : 0 ≤ t) {g : ℝ → ℂ} (hg : Continuous g) :
    Tendsto (fun n => kernelAction (Kn n) g t) atTop (𝓝 (kernelAction K g t)) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg.continuousOn (s := Icc 0 t))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, ht⟩)
  have hcomp : ∀ f : ℝ → ℂ, Continuous f → Continuous fun s => f (t - s) * g s :=
    fun f hf => (hf.comp (continuous_const.sub continuous_id)).mul hg
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ := ε / (M * t + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h.uniform δ hδ] with n hn
  rw [dist_eq_norm, kernelAction, kernelAction, ← intervalIntegral.integral_sub
    ((hcomp _ (h.continuous_approx n)).intervalIntegrable 0 t)
    ((hcomp _ h.continuous_limit).intervalIntegrable 0 t)]
  have hbound : ∀ s ∈ Ι (0 : ℝ) t, ‖Kn n (t - s) * g s - K (t - s) * g s‖ ≤ δ * M := by
    intro s hs
    rw [uIoc_of_le ht] at hs
    have hτ : t - s ∈ Icc 0 t := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    rw [← sub_mul, norm_mul]
    refine mul_le_mul ?_ (hM s ⟨hs.1.le, hs.2⟩) (norm_nonneg _) hδ.le
    have := hn _ hτ
    rw [dist_eq_norm, norm_sub_rev] at this
    exact this.le
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hbound).trans_lt ?_
  rw [sub_zero, abs_of_nonneg ht]
  have : δ * M * t = ε * (M * t) / (M * t + 1) := by
    simp only [δ]
    ring
  rw [this, div_lt_iff₀ (by positivity)]
  nlinarith [mul_nonneg hM0 ht]

#print axioms kernelAction_scaled
#print axioms markov_limit
#print axioms gaussianDensity_tendsto_flat
#print axioms gaussian_continuumKernel
#print axioms integrableOn_gaussianProfile
#print axioms gaussianProfile_integral
#print axioms gaussian_markov_limit
#print axioms DenseBathLimit.tendsto_kernelAction

end Unification.OscillatorNavierStokes
