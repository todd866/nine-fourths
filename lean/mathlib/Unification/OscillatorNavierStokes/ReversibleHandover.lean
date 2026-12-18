import Unification.OscillatorNavierStokes.PrimeArrow
import Unification.LerayRegistration

/-!
# Where classical Navier–Stokes stops: the reversible handover

PLACEHOLDER
-/

noncomputable section

namespace Unification.OscillatorNavierStokes

open Complex MeasureTheory Filter Set intervalIntegral
open scoped Topology ComplexConjugate Real

/-! ## 1. The golden rule for the Gaussian band -/

/-- The memory kernel `K_L(τ) = L φ(Lτ)` of the Gaussian band of width `L` and flat density
`γ/π` (`MarkovLimit.gaussian_continuumKernel`). -/
def bandKernel (γ L : ℝ) : ℝ → ℂ := continuumKernel (gaussianDensity γ L)

/-- The finite-time response `R_L(Ω, t) = ∫₀ᵗ K_L(σ) e^{iΩσ} dσ` of the band to a mode of
frequency `Ω`. -/
def bandResponse (γ L Ω t : ℝ) : ℂ := ∫ σ in (0 : ℝ)..t, bandKernel γ L σ * rot Ω (-σ)

/-- The long-time response `Λ_L(Ω) = ∫₀^∞ K_L(σ) e^{iΩσ} dσ`. Its real part is the decay rate
and its imaginary part the frequency shift. -/
def lateResponse (γ L Ω : ℝ) : ℂ := ∫ σ in Ioi (0 : ℝ), bandKernel γ L σ * rot Ω (-σ)

/-- The golden-rule decay rate `Γ_L(Ω) = γ e^{-(Ω/L)²}` of a mode of frequency `Ω`. -/
def goldenRate (γ L Ω : ℝ) : ℝ := γ * Real.exp (-(Ω / L) ^ 2)

/-- The memory term of the Gaussian band on the free mode `g(s) = e^{-iΩs}`. -/
def bandAction (γ L Ω t : ℝ) : ℂ := kernelAction (bandKernel γ L) (rot Ω) t

/-- The damping the memory term exerts on the mode `g = e^{-iΩs}`: `Re(conj g(t) · memory(t))`.
Since `|g(t)| = 1` this is the instantaneous decay rate of `|g|²`, halved. -/
def bandDamping (γ L Ω t : ℝ) : ℝ := (conj (rot Ω t) * bandAction γ L Ω t).re

/-- The Markov error in the damping: `Re(conj g(t) · (γ g(t) - memory(t)))`, how much the local
Markov damping `γ g(t)` exceeds the damping that the band actually exerts. -/
def markovError (γ L Ω t : ℝ) : ℝ :=
  (conj (rot Ω t) * ((γ : ℂ) * rot Ω t - bandAction γ L Ω t)).re

theorem conj_rot (Ω τ : ℝ) : conj (rot Ω τ) = rot Ω (-τ) := by
  simp only [rot, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
  congr 1
  push_cast
  ring

theorem conj_rot_mul_rot (Ω τ : ℝ) : conj (rot Ω τ) * rot Ω τ = 1 := by
  rw [conj_rot, mul_comm, rot_mul_rot_neg, sub_self, rot_zero]

/-- **The memory term on a free mode factorises.** For every kernel `K`,
`∫₀ᵗ K(t-s) e^{-iΩs} ds = (∫₀ᵗ K(σ) e^{iΩσ} dσ) · e^{-iΩt}`. -/
theorem kernelAction_rot (K : ℝ → ℂ) (Ω t : ℝ) :
    kernelAction K (rot Ω) t = (∫ σ in (0 : ℝ)..t, K σ * rot Ω (-σ)) * rot Ω t := by
  rw [← intervalIntegral.integral_mul_const]
  have h := intervalIntegral.integral_comp_sub_left
    (fun σ => K σ * rot Ω (-σ) * rot Ω t) (a := 0) (b := t) t
  simp only [sub_self, sub_zero] at h
  rw [← h, kernelAction]
  refine intervalIntegral.integral_congr fun s _ => ?_
  show K (t - s) * rot Ω s = K (t - s) * rot Ω (-(t - s)) * rot Ω t
  rw [mul_assoc, mul_comm (rot Ω (-(t - s))), rot_mul_rot_neg, sub_sub_cancel]

theorem bandAction_eq (γ L Ω t : ℝ) :
    bandAction γ L Ω t = bandResponse γ L Ω t * rot Ω t :=
  kernelAction_rot _ Ω t

theorem bandDamping_eq (γ L Ω t : ℝ) : bandDamping γ L Ω t = (bandResponse γ L Ω t).re := by
  rw [bandDamping, bandAction_eq, mul_comm, mul_assoc, mul_comm (rot Ω t), conj_rot_mul_rot,
    mul_one]

theorem markovError_eq (γ L Ω t : ℝ) : markovError γ L Ω t = γ - bandDamping γ L Ω t := by
  rw [markovError, mul_sub, Complex.sub_re, bandDamping, mul_left_comm, conj_rot_mul_rot,
    mul_one, Complex.ofReal_re]

/-- The Gaussian profile is integrable on the whole line. -/
theorem integrable_gaussianProfile (γ : ℝ) : Integrable (gaussianProfile γ) := by
  have h : Integrable fun x : ℝ => Real.exp (-(1 / 4 : ℝ) * x ^ 2) :=
    integrable_exp_neg_mul_sq (by norm_num)
  have h2 : Integrable fun x : ℝ => γ / √π * Real.exp (-x ^ 2 / 4) := by
    refine (h.const_mul (γ / √π)).congr (Eventually.of_forall fun x => ?_)
    simp only
    congr 2
    ring
  exact h2.ofReal

theorem continuous_gaussianProfile (γ : ℝ) : Continuous (gaussianProfile γ) := by
  unfold gaussianProfile
  fun_prop

theorem bandKernel_eq {γ L : ℝ} (hL : 0 < L) :
    bandKernel γ L = scaledKernel (gaussianProfile γ) L :=
  funext (gaussian_continuumKernel γ hL)

theorem integrable_bandKernel (γ : ℝ) {L : ℝ} (hL : 0 < L) : Integrable (bandKernel γ L) := by
  rw [bandKernel_eq hL]
  exact ((integrable_gaussianProfile γ).comp_mul_left' hL.ne').const_mul (L : ℂ)

theorem continuous_bandKernel (γ : ℝ) {L : ℝ} (hL : 0 < L) : Continuous (bandKernel γ L) := by
  rw [bandKernel_eq hL]
  unfold scaledKernel
  exact continuous_const.mul ((continuous_gaussianProfile γ).comp (continuous_const.mul
    continuous_id))

theorem integrable_bandIntegrand (γ : ℝ) {L : ℝ} (hL : 0 < L) (Ω : ℝ) :
    Integrable fun σ => bandKernel γ L σ * rot Ω (-σ) := by
  refine (integrable_bandKernel γ hL).norm.mono'
    ((continuous_bandKernel γ hL).mul ((continuous_rot Ω).comp continuous_neg)).aestronglyMeasurable
    (Eventually.of_forall fun σ => ?_)
  rw [norm_mul, norm_rot, mul_one]

/-- **The response tends to the long-time response.** -/
theorem bandResponse_tendsto (γ : ℝ) {L : ℝ} (hL : 0 < L) (Ω : ℝ) :
    Tendsto (bandResponse γ L Ω) atTop (𝓝 (lateResponse γ L Ω)) :=
  intervalIntegral_tendsto_integral_Ioi 0 (integrable_bandIntegrand γ hL Ω).integrableOn
    tendsto_id

/-- The integrand `K_L(σ) e^{iΩσ}` at `-σ` is the conjugate of its value at `σ`: the kernel is
real and even. -/
theorem bandIntegrand_neg (γ : ℝ) {L : ℝ} (hL : 0 < L) (Ω σ : ℝ) :
    bandKernel γ L (-σ) * rot Ω (-(-σ)) = conj (bandKernel γ L σ * rot Ω (-σ)) := by
  rw [bandKernel_eq hL, map_mul, conj_rot, neg_neg]
  congr 1
  simp only [scaledKernel, gaussianProfile, map_mul, Complex.conj_ofReal, mul_neg, neg_sq]

/-- The full-line Fourier transform of the band kernel: `∫ K_L(σ) e^{iΩσ} dσ = 2γ e^{-(Ω/L)²}`. -/
theorem bandKernel_fourier (γ : ℝ) {L : ℝ} (hL : 0 < L) (Ω : ℝ) :
    ∫ σ : ℝ, bandKernel γ L σ * rot Ω (-σ) = ((2 * goldenRate γ L Ω : ℝ) : ℂ) := by
  have hb : 0 < ((L ^ 2 / 4 : ℝ) : ℂ).re := by
    rw [Complex.ofReal_re]
    positivity
  have hF := fourierIntegral_gaussian hb (Ω : ℂ)
  have hint : ∀ σ : ℝ, bandKernel γ L σ * rot Ω (-σ) =
      ((L * (γ / √π) : ℝ) : ℂ) * (cexp (I * (Ω : ℂ) * σ) * cexp (-((L ^ 2 / 4 : ℝ) : ℂ) * σ ^ 2)) := by
    intro σ
    rw [bandKernel_eq hL]
    simp only [scaledKernel, gaussianProfile, rot, Complex.ofReal_mul, Complex.ofReal_exp,
      mul_assoc, ← Complex.exp_add]
    congr 3
    push_cast
    ring
  rw [funext hint, MeasureTheory.integral_const_mul, hF]
  have hsq : ((π : ℂ) / ((L ^ 2 / 4 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) = ((2 * √π / L : ℝ) : ℂ) := by
    have e : ((π : ℂ) / ((L ^ 2 / 4 : ℝ) : ℂ)) = (((2 * √π / L) ^ 2 : ℝ) : ℂ) := by
      rw [div_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le]
      push_cast
      field_simp
      ring
    rw [e, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow,
      Real.sqrt_sq (by positivity)]
  have hexp : cexp (-(Ω : ℂ) ^ 2 / (4 * ((L ^ 2 / 4 : ℝ) : ℂ))) =
      ((Real.exp (-(Ω / L) ^ 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    field_simp
  rw [hsq, hexp, goldenRate]
  have hπ : (√π : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have key : L * (γ / √π) * (2 * √π / L * Real.exp (-(Ω / L) ^ 2)) =
      2 * (γ * Real.exp (-(Ω / L) ^ 2)) := by
    field_simp
  exact_mod_cast key

/-- **The golden rule for the Gaussian band.** The long-time decay rate of a mode of frequency
`Ω` is `Re ∫₀^∞ L φ(Lx) e^{iΩx} dx = γ e^{-(Ω/L)²}`. -/
theorem lateResponse_re (γ : ℝ) {L : ℝ} (hL : 0 < L) (Ω : ℝ) :
    (lateResponse γ L Ω).re = goldenRate γ L Ω := by
  have hI := integrable_bandIntegrand γ hL Ω
  have hsplit := intervalIntegral.integral_Iic_add_Ioi (b := 0) hI.integrableOn hI.integrableOn
  have hleft : ∫ σ in Iic (0 : ℝ), bandKernel γ L σ * rot Ω (-σ) = conj (lateResponse γ L Ω) := by
    rw [← neg_zero, ← integral_comp_neg_Ioi, lateResponse, ← integral_conj]
    exact setIntegral_congr_fun measurableSet_Ioi fun σ _ => bandIntegrand_neg γ hL Ω σ
  rw [hleft, bandKernel_fourier γ hL Ω] at hsplit
  have hre := congrArg Complex.re hsplit
  rw [Complex.add_re, Complex.conj_re, Complex.ofReal_re] at hre
  change _ + (lateResponse γ L Ω).re = _ at hre
  linarith

/-- **The long-time damping of a free mode is the golden-rule rate.** -/
theorem bandDamping_tendsto (γ : ℝ) {L : ℝ} (hL : 0 < L) (Ω : ℝ) :
    Tendsto (bandDamping γ L Ω) atTop (𝓝 (goldenRate γ L Ω)) := by
  rw [funext (bandDamping_eq γ L Ω), ← lateResponse_re γ hL Ω]
  exact (Complex.continuous_re.tendsto _).comp (bandResponse_tendsto γ hL Ω)

/-- **The long-time memory term is `(Γ + i·shift) g(t)`.** For every `ε > 0`, eventually
`‖memory(t) - Λ_L(Ω) g(t)‖ < ε`, where `Re Λ_L(Ω) = γ e^{-(Ω/L)²}`. -/
theorem bandAction_late (γ : ℝ) {L : ℝ} (hL : 0 < L) (Ω : ℝ) :
    Tendsto (fun t => bandAction γ L Ω t - lateResponse γ L Ω * rot Ω t) atTop (𝓝 0) ∧
      (lateResponse γ L Ω).re = goldenRate γ L Ω := by
  refine ⟨?_, lateResponse_re γ hL Ω⟩
  have h := (bandResponse_tendsto γ hL Ω).sub_const (lateResponse γ L Ω)
  rw [sub_self] at h
  rw [tendsto_zero_iff_norm_tendsto_zero] at h ⊢
  refine h.congr fun t => ?_
  rw [bandAction_eq, ← sub_mul, norm_mul, norm_rot, mul_one]

theorem goldenRate_tendsto_markov (γ Ω : ℝ) :
    Tendsto (fun L => goldenRate γ L Ω) atTop (𝓝 γ) := by
  have h : Tendsto (fun L => Ω / L) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have h2 : Tendsto (fun L => Real.exp (-(Ω / L) ^ 2)) atTop (𝓝 (Real.exp (-(0 : ℝ) ^ 2))) :=
    (Real.continuous_exp.comp (continuous_neg.comp (continuous_pow 2))).continuousAt.tendsto.comp h
  simpa [goldenRate] using h2.const_mul γ

/-- **A mode faster than the band decouples.** For fixed bandwidth `L > 0`, `Γ_L(Ω) → 0` as
`Ω → ∞`. -/
theorem goldenRate_tendsto_zero (γ : ℝ) {L : ℝ} (hL : 0 < L) :
    Tendsto (fun Ω => goldenRate γ L Ω) atTop (𝓝 0) := by
  have h : Tendsto (fun Ω => (Ω / L) ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).comp (tendsto_id.atTop_div_const hL)
  have h2 := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h)
  simpa [goldenRate, Function.comp_def] using h2.const_mul γ

/-- **The Markov error in the long-time limit.** The local Markov damping `γ` exceeds the
damping the band exerts on `e^{-iΩs}` by `γ (1 - e^{-(Ω/L)²})` at late times. -/
theorem markovError_tendsto (γ : ℝ) {L : ℝ} (hL : 0 < L) (Ω : ℝ) :
    Tendsto (markovError γ L Ω) atTop (𝓝 (γ * (1 - Real.exp (-(Ω / L) ^ 2)))) := by
  have h := (bandDamping_tendsto γ hL Ω).const_sub γ
  rw [show γ - goldenRate γ L Ω = γ * (1 - Real.exp (-(Ω / L) ^ 2)) by rw [goldenRate]; ring] at h
  exact h.congr fun t => (markovError_eq γ L Ω t).symm

#print axioms kernelAction_rot
#print axioms bandResponse_tendsto
#print axioms bandKernel_fourier
#print axioms lateResponse_re
#print axioms bandDamping_tendsto
#print axioms bandAction_late
#print axioms goldenRate_tendsto_markov
#print axioms goldenRate_tendsto_zero
#print axioms markovError_tendsto

end Unification.OscillatorNavierStokes
