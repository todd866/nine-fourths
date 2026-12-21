import Unification.OscillatorNavierStokes.PrimeArrow
import Unification.LerayRegistration
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Where classical Navier–Stokes stops: the reversible handover

`Viscosity.navier_stokes_markov_limit` obtains Galerkin Navier–Stokes as the Markov limit
`L → ∞` of the exact resolved law of a conservative oscillator whole. At a finite bandwidth `L`
the limit holds only for resolved motion slow compared with `L`. This module computes what a
Gaussian band of finite width does to a mode of frequency `Ω`. It then shows that a Leray blowup
drives the viscous-scale frequency past every finite bandwidth strictly before the blowup time.

## What is proved

*The golden rule.* On the free mode `g(s) = e^{-iΩs}` the memory term of the Gaussian band of
width `L` and flat density `γ/π` factorises as `R_L(Ω, t) g(t)` with
`R_L(Ω, t) = ∫₀ᵗ K_L(σ) e^{iΩσ} dσ` (`kernelAction_rot`, `bandAction_eq`). As `t → ∞`,
`R_L → Λ_L(Ω) = ∫₀^∞ K_L(σ) e^{iΩσ} dσ` (`bandResponse_tendsto`, `bandAction_late`), and
`Re Λ_L(Ω) = γ e^{-(Ω/L)²}` (`lateResponse_re`). The proof uses the full-line Fourier transform
`∫ K_L(σ) e^{iΩσ} dσ = 2γ e^{-(Ω/L)²}` (`bandKernel_fourier`) and the evenness of the real
kernel (`bandIntegrand_neg`). So the long-time damping of the mode (`bandDamping`) tends to
`Γ_L(Ω) = γ e^{-(Ω/L)²}` (`goldenRate`, `bandDamping_tendsto`). `Γ_L(Ω) → γ` as `L → ∞`
(`goldenRate_tendsto_markov`) and `Γ_L(Ω) → 0` as `Ω → ∞` (`goldenRate_tendsto_zero`).

*The Markov error.* The Markov damping `γ g(t)` exceeds the damping the band exerts
(`markovError`) by `γ (1 - e^{-(Ω/L)²})` at late times (`markovError_tendsto`). At finite
`t > 0` the excess is at least `γ (1 - e^{-(Ω/L)²}) - (4|γ|/(√π L t)) e^{-(Lt)²/4}`
(`markovError_ge`, from `markovError_sub_le` and the Gaussian tail `bandKernel_tail_le`).

*The blowup.* For a `LerayBlowup` the viscous-scale frequency `Ω(t) = U(t)²/ν`
(`viscousFrequency`) is at least `A²/(ν(T★ - t))` (`viscousFrequency_ge`) and diverges at `T★`
(`viscousFrequency_tendsto`). For every `L > 0` the handover time
`t_c = max 0 (T★ - A²/(νL))` (`handoverTime`) satisfies `t_c < T★` (`handoverTime_lt`), and
`Ω(t) > L` on `(t_c, T★)` (`viscousFrequency_gt`). There `Γ_L(Ω(t)) < γ/e`
(`goldenRate_lt_of_gt`), and the ratio `γ / Γ_L(Ω(t)) = e^{(Ω(t)/L)²}` (`damping_ratio_eq`)
diverges as `t → T★⁻` (`damping_ratio_tendsto`).

*Reversibility.* Running a solution of the whole backwards and conjugating it, `t ↦ conj u(-t)`,
`t ↦ conj b(-t)`, gives a solution of the reversed whole (`Whole.reverse`,
`IsWholeSolution.reverse`). The reversed whole has the same frequencies and the same memory
kernels (`memoryKernel_reverse`), and reversal is an involution (`Whole.reverse_reverse`,
`reverseShadow_reverseShadow`, `reverseBath_reverseBath`). It preserves the shadow and bath
energies (`shadowEnergy_reverse`, `bathEnergy_reverse`). `exact_law_reversible` collects these
with `total_energy_conserved`. The Markov law is not reversible: if `u̇ = -γu` with `γ ≠ 0` and
the reversed path also obeys it, then `u = 0` (`markov_damping_irreversible`).

*The thermal bandwidth.* `k_BΘ/ħ` (`thermalBandwidth`) is the inverse of Kim's Markov time `ħβ`
(`thermalBandwidth_mul_markovTime`). The validity condition `U²/ν < L` is `|U| < √(νL)`
(`classical_valid_iff`). With `A = c√ν` the handover window `T★ - t_c` is `c²` Markov times,
whatever the viscosity (`handover_window_thermal`).

*Capstone.* `classical_fails_before_blowup` combines the handover time, the frequency bound, the
golden-rule damping, the Markov error and the divergent damping ratio. It also states the exact
generalized Langevin law, energy conservation and time reversal for every finite whole.

## What is assumed

* `LerayBlowup`: Leray's lower bound `U(t) ≥ A (T★ - t)^{-1/2}`, as in `LerayRegistration`.
* The Gaussian band is the model of the bath. Other spectral densities give other rates
  `Γ(Ω) = π J(Ω)`, and the same argument holds for any band that decays at large `Ω`. Only the
  Gaussian is proved here.
* Identifying `L` with the thermal bandwidth `k_BΘ/ħ` is a physical reading. Lean proves only
  the arithmetic.

## What is not shown

* The damping statements are about the memory term acting on a free mode `e^{-iΩs}` of fixed
  frequency. Reading them at `Ω = Ω(t)` treats the viscous-scale mode as oscillating at its
  instantaneous frequency for many bath memory times `1/L`. That frozen-frequency reading is not
  proved. The capstone states the threshold and the single-mode rates at each `t`. It does not
  state the behaviour of a nonlinear solution.
* Solutions of the whole are not shown to converge to solutions of Navier–Stokes, nor to
  deviate from them by a computed amount (see `Viscosity`).
* Time reversal is the symmetry of the law. Backward uniqueness of solutions is not proved.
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
Along a path through `g(t)` the memory term lowers `|u|²` at twice this rate. -/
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

/-- **The long-time memory term is `(Γ + i·shift) g(t)`.** `memory(t) - Λ_L(Ω) g(t) → 0` as
`t → ∞`, and `Re Λ_L(Ω) = γ e^{-(Ω/L)²}`. -/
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

/-! ## 2. The Markov error at finite time -/

/-- **The Markov error at finite time is controlled by the tail of the kernel.** For `t ≥ 0`,
the damping deficit differs from its late value `γ (1 - e^{-(Ω/L)²})` by at most
`∫_t^∞ |K_L(σ)| dσ`. -/
theorem markovError_sub_le (γ : ℝ) {L : ℝ} (hL : 0 < L) (Ω : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    |markovError γ L Ω t - γ * (1 - Real.exp (-(Ω / L) ^ 2))| ≤
      ∫ σ in Ioi t, ‖bandKernel γ L σ‖ := by
  have hI := integrable_bandIntegrand γ hL Ω
  have hsplit : lateResponse γ L Ω - bandResponse γ L Ω t =
      ∫ σ in Ioi t, bandKernel γ L σ * rot Ω (-σ) := by
    rw [lateResponse, bandResponse, intervalIntegral.integral_of_le ht,
      ← Ioc_union_Ioi_eq_Ioi ht, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        hI.integrableOn hI.integrableOn]
    ring
  have hval : markovError γ L Ω t - γ * (1 - Real.exp (-(Ω / L) ^ 2)) =
      (lateResponse γ L Ω - bandResponse γ L Ω t).re := by
    rw [markovError_eq, bandDamping_eq, Complex.sub_re, lateResponse_re γ hL Ω, goldenRate]
    ring
  rw [hval, hsplit]
  refine (Complex.abs_re_le_norm _).trans ((MeasureTheory.norm_integral_le_integral_norm _).trans_eq ?_)
  refine setIntegral_congr_fun measurableSet_Ioi fun σ _ => ?_
  simp only [norm_mul, norm_rot, mul_one]

/-- The tail of the Gaussian kernel: for `t > 0`,
`∫_t^∞ |K_L| ≤ (4|γ| / (√π L t)) e^{-(Lt)²/4}`. -/
theorem bandKernel_tail_le (γ : ℝ) {L : ℝ} (hL : 0 < L) {t : ℝ} (ht : 0 < t) :
    ∫ σ in Ioi t, ‖bandKernel γ L σ‖ ≤
      4 * |γ| / (√π * L * t) * Real.exp (-(L * t) ^ 2 / 4) := by
  have hπ : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
  set C := L * |γ| / √π
  have hC : 0 ≤ C := by positivity
  have hnorm : ∀ σ, ‖bandKernel γ L σ‖ = C * Real.exp (-(L * σ) ^ 2 / 4) := by
    intro σ
    rw [bandKernel_eq hL]
    simp only [scaledKernel, gaussianProfile, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_div, abs_of_pos hL, abs_of_pos hπ, Real.abs_exp, C]
    ring
  have ha : -(L ^ 2 * t / 4) < 0 := by
    have : 0 < L ^ 2 * t / 4 := by positivity
    linarith
  have hle : ∫ σ in Ioi t, ‖bandKernel γ L σ‖ ≤
      ∫ σ in Ioi t, C * Real.exp (-(L ^ 2 * t / 4) * σ) := by
    refine setIntegral_mono_on ?_ ((integrableOn_exp_mul_Ioi ha t).const_mul C) measurableSet_Ioi
      fun σ hσ => ?_
    · exact (integrable_bandKernel γ hL).norm.integrableOn
    · rw [hnorm]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC
      have hσ' : t ≤ σ := le_of_lt hσ
      have hσ0 : 0 ≤ σ := ht.le.trans hσ'
      have : L ^ 2 * σ * t ≤ L ^ 2 * σ * σ :=
        mul_le_mul_of_nonneg_left hσ' (mul_nonneg (sq_nonneg L) hσ0)
      nlinarith
  refine hle.trans_eq ?_
  rw [MeasureTheory.integral_const_mul, integral_exp_mul_Ioi ha]
  simp only [C]
  have hL' : L ≠ 0 := hL.ne'
  have ht' : t ≠ 0 := ht.ne'
  rw [show -(L ^ 2 * t / 4) * t = -(L * t) ^ 2 / 4 by ring]
  field_simp

/-- **The Markov error at finite time, explicitly.** For `t > 0`, the damping the band exerts on
`e^{-iΩs}` falls short of the Markov damping `γ` by at least
`γ (1 - e^{-(Ω/L)²}) - (4|γ| / (√π L t)) e^{-(Lt)²/4}`. -/
theorem markovError_ge (γ : ℝ) {L : ℝ} (hL : 0 < L) (Ω : ℝ) {t : ℝ} (ht : 0 < t) :
    γ * (1 - Real.exp (-(Ω / L) ^ 2)) - 4 * |γ| / (√π * L * t) * Real.exp (-(L * t) ^ 2 / 4) ≤
      markovError γ L Ω t := by
  have h1 := markovError_sub_le γ hL Ω ht.le
  have h2 := bandKernel_tail_le γ hL ht
  have := neg_abs_le (markovError γ L Ω t - γ * (1 - Real.exp (-(Ω / L) ^ 2)))
  linarith

/-! ## 3. A blowup drives the shadow past the bandwidth -/

open Unification.LerayRegistration (LerayBlowup)

/-- The frequency `Ω(t) = U(t)² / ν` of the viscous-scale mode: the inverse of the time `ν / U²`
in which viscosity acts across the scale `ν / U` at which the local Reynolds number is one. -/
def viscousFrequency (F : LerayBlowup) (t : ℝ) : ℝ := F.U t ^ 2 / F.ν

/-- Leray's bound makes the viscous frequency at least `A² / (ν (T★ - t))`. -/
theorem viscousFrequency_ge (F : LerayBlowup) {t : ℝ} (ht : t ∈ Ico 0 F.T) :
    F.A ^ 2 / (F.ν * (F.T - t)) ≤ viscousFrequency F t := by
  have h := F.leray t ht
  have hpos : 0 < F.T - t := sub_pos.mpr ht.2
  have h0 : 0 ≤ F.A * (F.T - t) ^ (-(1 / 2 : ℝ)) :=
    mul_nonneg F.A_pos.le (Real.rpow_nonneg hpos.le _)
  have hsq : (F.A * (F.T - t) ^ (-(1 / 2 : ℝ))) ^ 2 = F.A ^ 2 / (F.T - t) := by
    rw [mul_pow, ← Real.rpow_natCast ((F.T - t) ^ _), ← Real.rpow_mul hpos.le]
    norm_num [Real.rpow_neg_one, div_eq_mul_inv]
  have h2 := pow_le_pow_left₀ h0 h 2
  rw [hsq] at h2
  rw [viscousFrequency, mul_comm, ← div_div]
  exact div_le_div_of_nonneg_right h2 F.ν_pos.le

/-- The handover time `t_c = max 0 (T★ - A² / (ν L))` for bandwidth `L`. -/
def handoverTime (F : LerayBlowup) (L : ℝ) : ℝ := max 0 (F.T - F.A ^ 2 / (F.ν * L))

theorem handoverTime_lt (F : LerayBlowup) {L : ℝ} (hL : 0 < L) : handoverTime F L < F.T := by
  have : 0 < F.A ^ 2 / (F.ν * L) := by
    have := F.A_pos
    have := F.ν_pos
    positivity
  exact max_lt F.T_pos (by linarith)

/-- **Past the handover time the viscous-scale mode is faster than the bath.** For every finite
bandwidth `L > 0` and every `t ∈ (t_c, T★)`, `Ω(t) > L`. -/
theorem viscousFrequency_gt (F : LerayBlowup) {L : ℝ} (hL : 0 < L) {t : ℝ}
    (ht : t ∈ Ioo (handoverTime F L) F.T) : L < viscousFrequency F t := by
  have h0 : 0 ≤ t := (le_max_left _ _).trans ht.1.le
  have h1 : F.T - F.A ^ 2 / (F.ν * L) < t := (le_max_right _ _).trans_lt ht.1
  have hpos : 0 < F.T - t := sub_pos.mpr ht.2
  refine lt_of_lt_of_le ?_ (viscousFrequency_ge F ⟨h0, ht.2⟩)
  rw [lt_div_iff₀ (mul_pos F.ν_pos hpos)]
  have h2 : F.T - t < F.A ^ 2 / (F.ν * L) := by linarith
  rw [lt_div_iff₀ (mul_pos F.ν_pos hL)] at h2
  linarith [show L * (F.ν * (F.T - t)) = (F.T - t) * (F.ν * L) by ring]

/-- The viscous frequency diverges at the blowup time. -/
theorem viscousFrequency_tendsto (F : LerayBlowup) :
    Tendsto (viscousFrequency F) (𝓝[<] F.T) atTop := by
  have hsub : Tendsto (fun t => F.T - t) (𝓝[<] F.T) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : Tendsto (fun t => F.T - t) (𝓝 F.T) (𝓝 (F.T - F.T)) :=
        tendsto_const_nhds.sub tendsto_id
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact sub_pos.mpr (Set.mem_Iio.mp ht)
  have hA : 0 < F.A ^ 2 / F.ν := div_pos (pow_pos F.A_pos 2) F.ν_pos
  have hlow : Tendsto (fun t => F.A ^ 2 / F.ν * (F.T - t)⁻¹) (𝓝[<] F.T) atTop :=
    (tendsto_inv_nhdsGT_zero.comp hsub).const_mul_atTop hA
  refine tendsto_atTop_mono' _ ?_ hlow
  filter_upwards [Ioo_mem_nhdsLT F.T_pos] with t ht
  refine le_trans (le_of_eq ?_) (viscousFrequency_ge F ⟨ht.1.le, ht.2⟩)
  have hne : F.T - t ≠ 0 := (sub_pos.mpr ht.2).ne'
  have hν : F.ν ≠ 0 := F.ν_pos.ne'
  field_simp

/-- The Markov damping `γ` over the golden-rule damping is `e^{(Ω/L)²}`. -/
theorem damping_ratio_eq {γ : ℝ} (hγ : γ ≠ 0) (L Ω : ℝ) :
    γ / goldenRate γ L Ω = Real.exp ((Ω / L) ^ 2) := by
  rw [goldenRate, Real.exp_neg]
  have := Real.exp_pos ((Ω / L) ^ 2)
  field_simp

/-- **The classical damping overestimates the true damping without bound.** As `t → T★⁻`,
`γ / Γ_L(Ω(t)) = e^{(Ω(t)/L)²} → ∞`. -/
theorem damping_ratio_tendsto (F : LerayBlowup) {γ L : ℝ} (hγ : γ ≠ 0) (hL : 0 < L) :
    Tendsto (fun t => γ / goldenRate γ L (viscousFrequency F t)) (𝓝[<] F.T) atTop := by
  simp_rw [damping_ratio_eq hγ]
  exact Real.tendsto_exp_atTop.comp ((tendsto_pow_atTop two_ne_zero).comp
    ((viscousFrequency_tendsto F).atTop_div_const hL))

/-- A mode faster than the bandwidth is damped at less than `γ / e`. -/
theorem goldenRate_lt_of_gt {γ L Ω : ℝ} (hγ : 0 < γ) (hL : 0 < L) (hΩ : L < Ω) :
    goldenRate γ L Ω < γ * Real.exp (-1) := by
  rw [goldenRate]
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) hγ
  have h1 : 1 < Ω / L := (one_lt_div hL).mpr hΩ
  nlinarith

/-! ## 4. The exact law is reversible; the Markov law is not -/

variable {ι J : Type*}

/-- The time-reversed whole: the same frequencies, conjugate couplings, and the conjugated
nonlinearity `x ↦ -conj F(conj x)`. -/
def Whole.reverse (W : Whole ι J) : Whole ι J where
  ω := W.ω
  Ω := W.Ω
  c := fun k j => conj (W.c k j)
  F := fun x k => -conj (W.F (fun k => conj (x k)) k)

theorem Whole.reverse_reverse (W : Whole ι J) : W.reverse.reverse = W := by
  cases W
  simp [Whole.reverse]

/-- The time-reversed shadow path `t ↦ conj u(-t)`. -/
def reverseShadow (u : ℝ → ι → ℂ) : ℝ → ι → ℂ := fun t k => conj (u (-t) k)

/-- The time-reversed bath path `t ↦ conj b(-t)`. -/
def reverseBath (b : ℝ → ι → J → ℂ) : ℝ → ι → J → ℂ := fun t k j => conj (b (-t) k j)

theorem reverseShadow_reverseShadow (u : ℝ → ι → ℂ) : reverseShadow (reverseShadow u) = u := by
  funext t k
  simp [reverseShadow]

theorem reverseBath_reverseBath (b : ℝ → ι → J → ℂ) : reverseBath (reverseBath b) = b := by
  funext t k j
  simp [reverseBath]

/-- Reversal keeps the memory kernel: `|conj c|² = |c|²`. -/
theorem memoryKernel_reverse [Fintype J] (W : Whole ι J) : memoryKernel W.reverse = memoryKernel W := by
  funext k τ
  simp [memoryKernel, Whole.reverse]

/-- **The exact law is time-reversible.** Every solution of the whole, run backwards and
conjugated, solves the reversed whole, which has the same frequencies and the same memory
kernels. -/
theorem IsWholeSolution.reverse [Fintype J] {W : Whole ι J} {u : ℝ → ι → ℂ}
    {b : ℝ → ι → J → ℂ} (h : IsWholeSolution W u b) :
    IsWholeSolution W.reverse (reverseShadow u) (reverseBath b) where
  shadow t k := by
    have h1 := ((h.shadow (-t) k).scomp t (hasDerivAt_neg t)).star
    refine h1.congr_deriv ?_
    simp only [reverseShadow, reverseBath, Whole.reverse, Complex.star_def, map_add,
      map_sub, map_mul, map_neg, map_sum, Complex.conj_I, Complex.conj_ofReal, Complex.conj_conj,
      neg_smul, one_smul]
    ring
  bath t k j := by
    have h1 := ((h.bath (-t) k j).scomp t (hasDerivAt_neg t)).star
    refine h1.congr_deriv ?_
    simp only [reverseShadow, reverseBath, Whole.reverse, Complex.star_def,
      map_sub, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, Complex.conj_conj,
      neg_smul, one_smul]
    ring

theorem shadowEnergy_reverse [Fintype ι] (u : ℝ → ι → ℂ) (t : ℝ) :
    shadowEnergy (reverseShadow u t) = shadowEnergy (u (-t)) := by
  simp [shadowEnergy, reverseShadow]

theorem bathEnergy_reverse [Fintype ι] [Fintype J] (b : ℝ → ι → J → ℂ) (t : ℝ) :
    bathEnergy (reverseBath b t) = bathEnergy (b (-t)) := by
  simp [bathEnergy, reverseBath]

/-- **The Markov law is not time-reversible.** If `u̇ = -γ u` with `γ ≠ 0` and the reversed path
`t ↦ conj u(-t)` also obeys `v̇ = -γ v`, then `u = 0`: reversal turns damping into growth. -/
theorem markov_damping_irreversible {γ : ℝ} (hγ : γ ≠ 0) {u : ℝ → ℂ}
    (hu : ∀ t, HasDerivAt u (-(γ : ℂ) * u t) t)
    (hv : ∀ t, HasDerivAt (fun s => conj (u (-s))) (-(γ : ℂ) * conj (u (-t))) t) : u = 0 := by
  funext t
  have h1 := ((hu (-(-t))).scomp (-t) (hasDerivAt_neg (-t))).star
  have h2 := h1.unique (hv (-t))
  simp only [Complex.star_def, map_mul, map_neg, Complex.conj_ofReal, neg_smul,
    one_smul, neg_neg] at h2
  have h3 : (2 * (γ : ℂ)) * conj (u t) = 0 := by linear_combination h2
  have hγ' : (2 * (γ : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hγ)
  have h4 : conj (u t) = 0 := (mul_eq_zero.mp h3).resolve_left hγ'
  simpa using h4

/-- **Reversibility of the exact whole past the handover.** Along every solution of the whole:
the reversed path solves the reversed whole with the same memory kernels; if the nonlinearity does
no work, total energy is constant; and for a finite prime bath the memory returns. -/
theorem exact_law_reversible [Fintype ι] [Fintype J] {W : Whole ι J} {u : ℝ → ι → ℂ}
    {b : ℝ → ι → J → ℂ} (h : IsWholeSolution W u b) :
    IsWholeSolution W.reverse (reverseShadow u) (reverseBath b) ∧
    memoryKernel W.reverse = memoryKernel W ∧
    W.reverse.reverse = W ∧ reverseShadow (reverseShadow u) = u ∧
      reverseBath (reverseBath b) = b ∧
    ((∀ t, power W (u t) = 0) →
      ∀ t, shadowEnergy (u t) + bathEnergy (b t) = shadowEnergy (u 0) + bathEnergy (b 0)) :=
  ⟨h.reverse, memoryKernel_reverse W, W.reverse_reverse, reverseShadow_reverseShadow u,
    reverseBath_reverseBath b, fun hF t => total_energy_conserved h hF t⟩

/-! ## 5. The physical bandwidth -/

/-- The thermal registration bandwidth `k_B Θ / ħ` at temperature `Θ`. -/
def thermalBandwidth (kB Θ ħ : ℝ) : ℝ := kB * Θ / ħ

/-- The thermal bandwidth is the inverse of Kim's Markov time `ħ β`, `β = 1 / (k_B Θ)`
(`MarkovTick`). -/
theorem thermalBandwidth_mul_markovTime {kB Θ ħ : ℝ} (hk : 0 < kB) (hΘ : 0 < Θ) (hħ : 0 < ħ) :
    thermalBandwidth kB Θ ħ * (ħ * (1 / (kB * Θ))) = 1 := by
  unfold thermalBandwidth
  field_simp

/-- **The classical-validity condition.** `U² / ν < L` exactly when `|U| < √(ν L)`. -/
theorem classical_valid_iff {U ν L : ℝ} (hν : 0 < ν) :
    U ^ 2 / ν < L ↔ |U| < √(ν * L) := by
  rw [div_lt_iff₀ hν, Real.lt_sqrt (abs_nonneg U), sq_abs, mul_comm]

/-- **The handover window in thermal time.** With Leray's constant written `A = c √ν`, the window
`T★ - t_c = A² / (ν L)` is `c² / L`, independent of the viscosity; at the thermal bandwidth it is
`c²` Markov times `ħ β`. -/
theorem handover_window_thermal (F : LerayBlowup) {c kB Θ ħ : ℝ} (hA : F.A = c * √F.ν)
    (hk : 0 < kB) (hΘ : 0 < Θ) (hħ : 0 < ħ) :
    F.A ^ 2 / (F.ν * thermalBandwidth kB Θ ħ) = c ^ 2 * (ħ * (1 / (kB * Θ))) := by
  rw [hA, mul_pow, Real.sq_sqrt F.ν_pos.le, thermalBandwidth]
  have := F.ν_pos.ne'
  field_simp

/-! ## 6. Capstone -/

/-- **Classical Navier–Stokes fails before the blowup; the reversible whole does not.** Let `F` be
a finite-time singularity with Leray's bound, `γ > 0` the Markov damping of a Gaussian band and
`L > 0` its bandwidth. Then:

1. the handover time `t_c = max 0 (T★ - A²/(νL))` lies in `[0, T★)`;
2. for every `t ∈ (t_c, T★)`, the viscous-scale frequency `Ω(t) = U(t)²/ν` exceeds `L`; the
   golden-rule damping of a mode at `Ω(t)` is below `γ/e`; and the Markov error in the damping of
   that mode tends at late times to `γ (1 - e^{-(Ω/L)²}) > γ (1 - 1/e)`;
3. the ratio of classical to true damping, `e^{(Ω(t)/L)²}`, diverges as `t → T★⁻`;
4. for every finite whole and every solution, the exact generalized Langevin law holds at every
   time, total energy is conserved when the nonlinearity does no work, and the time-reversed path
   solves the reversed whole.

Items 2 and 3 give the rates for a free mode of frequency `Ω(t)`, the frozen-frequency reading.
They are not statements about a nonlinear solution. -/
theorem classical_fails_before_blowup (F : LerayBlowup) {γ L : ℝ} (hγ : 0 < γ) (hL : 0 < L) :
    (0 ≤ handoverTime F L ∧ handoverTime F L < F.T ∧
      F.T - F.A ^ 2 / (F.ν * L) ≤ handoverTime F L) ∧
    (∀ t ∈ Ioo (handoverTime F L) F.T,
      L < viscousFrequency F t ∧
      goldenRate γ L (viscousFrequency F t) < γ * Real.exp (-1) ∧
      Tendsto (markovError γ L (viscousFrequency F t)) atTop
        (𝓝 (γ * (1 - Real.exp (-(viscousFrequency F t / L) ^ 2)))) ∧
      γ * (1 - Real.exp (-1)) < γ * (1 - Real.exp (-(viscousFrequency F t / L) ^ 2))) ∧
    Tendsto (fun t => γ / goldenRate γ L (viscousFrequency F t)) (𝓝[<] F.T) atTop ∧
    (∀ (ι J : Type) [Fintype ι] [Fintype J] (W : Whole ι J) (u : ℝ → ι → ℂ)
      (b : ℝ → ι → J → ℂ), IsWholeSolution W u b →
      (∀ k t, HasDerivAt (fun s => u s k)
        (-I * (W.ω k : ℂ) * u t k + W.F (u t) k - memory W u k t + noise W (b 0) k t) t) ∧
      ((∀ t, power W (u t) = 0) →
        ∀ t, shadowEnergy (u t) + bathEnergy (b t) = shadowEnergy (u 0) + bathEnergy (b 0)) ∧
      IsWholeSolution W.reverse (reverseShadow u) (reverseBath b)) := by
  refine ⟨⟨le_max_left _ _, handoverTime_lt F hL, le_max_right _ _⟩, ?_,
    damping_ratio_tendsto F hγ.ne' hL, ?_⟩
  · intro t ht
    have hΩ := viscousFrequency_gt F hL ht
    have hg := goldenRate_lt_of_gt hγ hL hΩ
    refine ⟨hΩ, hg, markovError_tendsto γ hL _, ?_⟩
    rw [goldenRate] at hg
    nlinarith
  · intro ι J _ _ W u b h
    exact ⟨fun k t => generalized_langevin h k t, fun hF t => total_energy_conserved h hF t,
      h.reverse⟩

#print axioms markovError_sub_le
#print axioms bandKernel_tail_le
#print axioms markovError_ge
#print axioms viscousFrequency_ge
#print axioms handoverTime_lt
#print axioms viscousFrequency_gt
#print axioms viscousFrequency_tendsto
#print axioms damping_ratio_eq
#print axioms damping_ratio_tendsto
#print axioms goldenRate_lt_of_gt
#print axioms Whole.reverse_reverse
#print axioms memoryKernel_reverse
#print axioms IsWholeSolution.reverse
#print axioms shadowEnergy_reverse
#print axioms bathEnergy_reverse
#print axioms markov_damping_irreversible
#print axioms exact_law_reversible
#print axioms thermalBandwidth_mul_markovTime
#print axioms classical_valid_iff
#print axioms handover_window_thermal
#print axioms classical_fails_before_blowup

end Unification.OscillatorNavierStokes
