import Unification.OscillatorNavierStokes.Viscosity

/-!
# Dense lattice baths: the Riemann-sum limit, proved

`MarkovLimit.DenseBathLimit` asks that the kernels of a sequence of finite baths converge uniformly
on `[0, t]` to a continuum kernel. Here that is proved for lattice baths: the bath of band density
`J` with frequencies `Ωⱼ = jΔ` for `|j| ≤ N` and couplings `|cⱼ|² = J(jΔ) Δ` (`latticeKernel`).

## What is proved

* `cell_error`, `riemann_error`: for a `C¹` integrand `f` with `‖f'‖ ≤ g`, the left Riemann sum of
  `M` cells of width `Δ` differs from the integral by at most `Δ ∫ g` over the same interval. The
  bound uses the total variation of `f`, not a global Lipschitz constant, so it does not grow with
  the number of cells.
* `latticeKernel_error`: for a band density `J ≥ 0`, bounded by `B`, `C¹`, with `J` and `J'`
  integrable, and every `|τ| ≤ t`,
  `‖K_{Δ,N}(τ) - K_J(τ)‖ ≤ Δ (∫ |J'| + t ∫ J) + Δ B + (∫ J - ∫_{-NΔ}^{NΔ} J)`.
* `latticeKernel_tendstoUniformlyOn`, `latticeKernel_denseBathLimit`: **as `Δ → 0` and
  `NΔ → ∞` the lattice kernels converge uniformly on `[-t, t]` (so on `[0, t]`) to the continuum
  kernel.**
* `gaussian_latticeKernel_denseBathLimit`: the same for the Gaussian band
  `J_L(Ω) = (γ/π) e^{-(Ω/L)²}` with `γ ≥ 0`.
* `viscousLattice_family`: **the concrete lattice baths `Δₙ = 1/(n+1)`, `Nₙ = (n+1)²`, with real
  couplings `cₖⱼ = √(J_L(jΔ) Δ)` for the band of density `ν |k|²`, form a `ViscousBathFamily` for
  every `ν ≥ 0` and `t ≥ 0`.**
* `galerkin_lattice_markov_limit`: `Viscosity.galerkin_whole_markov_limit` for that family, with no
  hypothesis left on the baths.
-/

noncomputable section

namespace Unification.OscillatorNavierStokes

open Complex MeasureTheory Filter Set intervalIntegral Finset Unification.Triads
open scoped Topology Real Interval

/-! ## Riemann sums of `C¹` integrands -/

/-- **One Riemann cell.** For a `C¹` integrand with `‖f'‖ ≤ g`, the error of the left-point rule
on `[a, a + Δ]` is at most `Δ ∫_a^{a+Δ} g`. -/
theorem cell_error {f f' : ℝ → ℂ} {g : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : Continuous f') (hg : Continuous g) (hfg : ∀ x, ‖f' x‖ ≤ g x) (a : ℝ) {Δ : ℝ}
    (hΔ : 0 ≤ Δ) :
    ‖(∫ x in a..a + Δ, f x) - (Δ : ℂ) * f a‖ ≤ Δ * ∫ x in a..a + Δ, g x := by
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have hg0 : ∀ x, 0 ≤ g x := fun x => (norm_nonneg _).trans (hfg x)
  have e : (∫ x in a..a + Δ, f x) - (Δ : ℂ) * f a = ∫ x in a..a + Δ, (f x - f a) := by
    rw [intervalIntegral.integral_sub (hfc.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, add_sub_cancel_left, Complex.real_smul]
  rw [e]
  have hb : ∀ x ∈ Ι a (a + Δ), ‖f x - f a‖ ≤ ∫ y in a..a + Δ, g y := by
    intro x hx
    rw [uIoc_of_le (by linarith)] at hx
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hf y)
      (hf'.intervalIntegrable _ _)]
    calc ‖∫ y in a..x, f' y‖ ≤ ∫ y in a..x, ‖f' y‖ :=
          intervalIntegral.norm_integral_le_integral_norm hx.1.le
      _ ≤ ∫ y in a..x, g y :=
          intervalIntegral.integral_mono_on hx.1.le (hf'.norm.intervalIntegrable _ _)
            (hg.intervalIntegrable _ _) fun y _ => hfg y
      _ ≤ ∫ y in a..a + Δ, g y :=
          intervalIntegral.integral_mono_interval le_rfl hx.1.le hx.2
            (Eventually.of_forall fun y => hg0 y) (hg.intervalIntegrable _ _)
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans ?_
  rw [add_sub_cancel_left, abs_of_nonneg hΔ, mul_comm]

/-- **The left Riemann sum of `M` cells.** For a `C¹` integrand with `‖f'‖ ≤ g`,
`‖∫_a^{a+MΔ} f - Σ_{k<M} Δ f(a + kΔ)‖ ≤ Δ ∫_a^{a+MΔ} g`. -/
theorem riemann_error {f f' : ℝ → ℂ} {g : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : Continuous f') (hg : Continuous g) (hfg : ∀ x, ‖f' x‖ ≤ g x) (a : ℝ) {Δ : ℝ}
    (hΔ : 0 ≤ Δ) (M : ℕ) :
    ‖(∫ x in a..a + M * Δ, f x) - ∑ k ∈ range M, (Δ : ℂ) * f (a + k * Δ)‖ ≤
      Δ * ∫ x in a..a + M * Δ, g x := by
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  induction M with
  | zero => simp
  | succ M ih =>
    have e : a + ((M + 1 : ℕ) : ℝ) * Δ = (a + M * Δ) + Δ := by push_cast; ring
    rw [e, sum_range_succ, ← intervalIntegral.integral_add_adjacent_intervals
      (hfc.intervalIntegrable a (a + M * Δ)) (hfc.intervalIntegrable _ _),
      ← intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable a (a + M * Δ)) (hg.intervalIntegrable _ _), mul_add]
    have h1 := cell_error hf hf' hg hfg (a + M * Δ) hΔ
    calc _ = ‖((∫ x in a..a + M * Δ, f x) - ∑ k ∈ range M, (Δ : ℂ) * f (a + k * Δ)) +
          ((∫ x in a + M * Δ..a + M * Δ + Δ, f x) - (Δ : ℂ) * f (a + M * Δ))‖ := by
          congr 1; ring
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add ih h1)

/-! ## Lattice baths -/

/-- The lattice frequency `Ωᵢ = (i - N) Δ` of oscillator `i : Fin (2N+1)`, that is `jΔ` with
`j = i - N ∈ [-N, N]`. -/
def latticeFreq (Δ : ℝ) (N : ℕ) (i : Fin (2 * N + 1)) : ℝ := ((i : ℝ) - N) * Δ

/-- The kernel `Σ_{|j| ≤ N} J(jΔ) Δ e^{-ijΔτ}` of the lattice bath of band density `J`. -/
def latticeKernel (J : ℝ → ℝ) (Δ : ℝ) (N : ℕ) (τ : ℝ) : ℂ :=
  ∑ i : Fin (2 * N + 1), ((J (latticeFreq Δ N i) * Δ : ℝ) : ℂ) * rot (latticeFreq Δ N i) τ

theorem continuous_latticeKernel (J : ℝ → ℝ) (Δ : ℝ) (N : ℕ) :
    Continuous (latticeKernel J Δ N) := by
  unfold latticeKernel
  exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_rot _)

theorem latticeFreq_rev (Δ : ℝ) (N : ℕ) (i : Fin (2 * N + 1)) :
    latticeFreq Δ N (Fin.rev i) = -latticeFreq Δ N i := by
  unfold latticeFreq
  rw [Fin.val_rev]
  have hi : (i : ℕ) ≤ 2 * N := Nat.lt_succ_iff.mp i.2
  rw [show 2 * N + 1 - (i + 1) = 2 * N - i by omega, Nat.cast_sub hi]
  push_cast
  ring

/-- The phase `e^{-iΩτ}` as a function of the frequency. -/
theorem hasDerivAt_rot_freq (Ω τ : ℝ) :
    HasDerivAt (fun Ω => rot Ω τ) (rot Ω τ * (-I * (τ : ℂ))) Ω := by
  have h : HasDerivAt (fun Ω : ℝ => -I * (Ω : ℂ) * (τ : ℂ)) (-I * (τ : ℂ)) Ω := by
    have := ((Complex.ofRealCLM.hasDerivAt (x := Ω)).const_mul (-I)).mul_const (τ : ℂ)
    simpa using this
  exact h.cexp

theorem continuous_rot_freq (τ : ℝ) : Continuous fun Ω => rot Ω τ := by
  unfold rot
  fun_prop

section Band

variable {J J' : ℝ → ℝ} {B : ℝ}

/-- The integrand `J(Ω) e^{-iΩτ}` of the continuum kernel. -/
def bandIntegrand (J : ℝ → ℝ) (τ Ω : ℝ) : ℂ := (J Ω : ℂ) * rot Ω τ

/-- The frequency derivative of `bandIntegrand`. -/
def bandIntegrand' (J J' : ℝ → ℝ) (τ Ω : ℝ) : ℂ :=
  (J' Ω : ℂ) * rot Ω τ + (J Ω : ℂ) * (rot Ω τ * (-I * (τ : ℂ)))

theorem hasDerivAt_bandIntegrand (hJ : ∀ x, HasDerivAt J (J' x) x) (τ Ω : ℝ) :
    HasDerivAt (bandIntegrand J τ) (bandIntegrand' J J' τ Ω) Ω :=
  ((hJ Ω).ofReal_comp.mul (hasDerivAt_rot_freq Ω τ))

theorem continuous_bandIntegrand' (hJ : ∀ x, HasDerivAt J (J' x) x) (hJ' : Continuous J')
    (τ : ℝ) : Continuous (bandIntegrand' J J' τ) := by
  have hJc : Continuous J := continuous_iff_continuousAt.mpr fun x => (hJ x).continuousAt
  have h := continuous_rot_freq τ
  exact ((Complex.continuous_ofReal.comp hJ').mul h).add
    ((Complex.continuous_ofReal.comp hJc).mul (h.mul continuous_const))

theorem norm_bandIntegrand (hJ0 : ∀ x, 0 ≤ J x) (τ Ω : ℝ) : ‖bandIntegrand J τ Ω‖ = J Ω := by
  rw [bandIntegrand, norm_mul, norm_rot, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (hJ0 Ω)]

theorem norm_bandIntegrand'_le (hJ0 : ∀ x, 0 ≤ J x) {τ t : ℝ} (hτ : |τ| ≤ t) (Ω : ℝ) :
    ‖bandIntegrand' J J' τ Ω‖ ≤ |J' Ω| + t * J Ω := by
  unfold bandIntegrand'
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, norm_rot, mul_one, Complex.norm_real, Real.norm_eq_abs]
  · rw [norm_mul, norm_mul, norm_rot, one_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hJ0 Ω), mul_comm]
    exact mul_le_mul_of_nonneg_right hτ (hJ0 Ω)

theorem continuumKernel_eq_integral (τ : ℝ) :
    continuumKernel J τ = ∫ Ω, bandIntegrand J τ Ω := rfl

theorem integrable_densityBandIntegrand (hJ : ∀ x, HasDerivAt J (J' x) x) (hJ0 : ∀ x, 0 ≤ J x)
    (hJi : Integrable J) (τ : ℝ) : Integrable (bandIntegrand J τ) := by
  have hJc : Continuous J := continuous_iff_continuousAt.mpr fun x => (hJ x).continuousAt
  have hc : Continuous (bandIntegrand J τ) := by
    unfold bandIntegrand
    have := continuous_rot_freq τ
    fun_prop
  exact hJi.mono' hc.aestronglyMeasurable
    (Eventually.of_forall fun Ω => (norm_bandIntegrand hJ0 τ Ω).le)

/-- The lattice kernel as a left Riemann sum on `[-NΔ, NΔ]` plus the top lattice point. -/
theorem latticeKernel_eq_riemann (Δ : ℝ) (N : ℕ) (τ : ℝ) :
    latticeKernel J Δ N τ =
      ∑ k ∈ range (2 * N), (Δ : ℂ) * bandIntegrand J τ (-(N * Δ) + k * Δ) +
        (Δ : ℂ) * bandIntegrand J τ (N * Δ) := by
  unfold latticeKernel latticeFreq
  rw [Fin.sum_univ_eq_sum_range (fun k => ((J (((k : ℝ) - N) * Δ) * Δ : ℝ) : ℂ) *
    rot (((k : ℝ) - N) * Δ) τ), sum_range_succ]
  congr 1
  · refine sum_congr rfl fun k _ => ?_
    rw [bandIntegrand, show -(N * Δ) + k * Δ = ((k : ℝ) - N) * Δ by ring]
    push_cast
    ring
  · rw [bandIntegrand]
    push_cast
    rw [show ((2 * N : ℝ) - N) * Δ = N * Δ by ring]
    ring

/-- **The error of a lattice bath.** For a band density `0 ≤ J ≤ B` with `J` and `J'` integrable
and continuous `J'`, every lattice spacing `Δ > 0`, every `N` and every `|τ| ≤ t`,
`‖K_{Δ,N}(τ) - K_J(τ)‖ ≤ Δ ∫(|J'| + t J) + Δ B + (∫ J - ∫_{-NΔ}^{NΔ} J)`. -/
theorem latticeKernel_error (hJ : ∀ x, HasDerivAt J (J' x) x) (hJ' : Continuous J')
    (hJ0 : ∀ x, 0 ≤ J x) (hJB : ∀ x, J x ≤ B) (hJi : Integrable J) (hJ'i : Integrable J')
    {Δ : ℝ} (hΔ : 0 < Δ) (N : ℕ) {t τ : ℝ} (hτ : |τ| ≤ t) :
    ‖latticeKernel J Δ N τ - continuumKernel J τ‖ ≤
      Δ * (∫ Ω, (|J' Ω| + t * J Ω)) + Δ * B +
        ((∫ Ω, J Ω) - ∫ Ω in -(N * Δ)..N * Δ, J Ω) := by
  have hJc : Continuous J := continuous_iff_continuousAt.mpr fun x => (hJ x).continuousAt
  have ht : 0 ≤ t := (abs_nonneg τ).trans hτ
  set g : ℝ → ℝ := fun Ω => |J' Ω| + t * J Ω
  have hgc : Continuous g := by fun_prop
  have hgi : Integrable g := hJ'i.abs.add (hJi.const_mul t)
  have hg0 : ∀ Ω, 0 ≤ g Ω := fun Ω => add_nonneg (abs_nonneg _) (mul_nonneg ht (hJ0 Ω))
  have hR : -(N * Δ) ≤ N * Δ := by
    have : 0 ≤ (N : ℝ) * Δ := mul_nonneg (Nat.cast_nonneg _) hΔ.le
    linarith
  -- the Riemann part
  have h1 := riemann_error (hasDerivAt_bandIntegrand hJ τ) (continuous_bandIntegrand' hJ hJ' τ)
    hgc (norm_bandIntegrand'_le hJ0 hτ) (-(N * Δ)) hΔ.le (2 * N)
  rw [show -(N * Δ) + ((2 * N : ℕ) : ℝ) * Δ = N * Δ by push_cast; ring] at h1
  have h1' : Δ * ∫ x in -(N * Δ)..N * Δ, g x ≤ Δ * ∫ Ω, g Ω := by
    refine mul_le_mul_of_nonneg_left ?_ hΔ.le
    rw [intervalIntegral.integral_of_le hR]
    exact setIntegral_le_integral hgi (Eventually.of_forall hg0)
  -- the top point
  have h2 : ‖(Δ : ℂ) * bandIntegrand J τ (N * Δ)‖ ≤ Δ * B := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hΔ, norm_bandIntegrand hJ0]
    exact mul_le_mul_of_nonneg_left (hJB _) hΔ.le
  -- the tails
  have hfi := integrable_densityBandIntegrand hJ hJ0 hJi τ
  have h3 : ‖(∫ Ω in -(N * Δ)..N * Δ, bandIntegrand J τ Ω) - ∫ Ω, bandIntegrand J τ Ω‖ ≤
      (∫ Ω, J Ω) - ∫ Ω in -(N * Δ)..N * Δ, J Ω := by
    rw [intervalIntegral.integral_of_le hR, intervalIntegral.integral_of_le hR,
      ← integral_add_compl (measurableSet_Ioc (a := -(N * Δ)) (b := N * Δ)) hfi,
      ← integral_add_compl (measurableSet_Ioc (a := -(N * Δ)) (b := N * Δ)) hJi,
      sub_add_cancel_left, add_sub_cancel_left, norm_neg]
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    exact integral_congr_ae (Eventually.of_forall fun Ω => norm_bandIntegrand hJ0 τ Ω)
  rw [latticeKernel_eq_riemann, continuumKernel_eq_integral]
  calc _ = ‖-((∫ Ω in -(N * Δ)..N * Δ, bandIntegrand J τ Ω) -
          ∑ k ∈ range (2 * N), (Δ : ℂ) * bandIntegrand J τ (-(N * Δ) + k * Δ)) +
        (Δ : ℂ) * bandIntegrand J τ (N * Δ) +
        ((∫ Ω in -(N * Δ)..N * Δ, bandIntegrand J τ Ω) - ∫ Ω, bandIntegrand J τ Ω)‖ := by
        congr 1; ring
    _ ≤ _ := by
      refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add ?_ h2)) h3)
      rw [norm_neg]
      exact h1.trans h1'

/-- **Dense lattice baths converge.** If `Δₙ → 0⁺` and `NₙΔₙ → ∞`, the lattice kernels converge to
the continuum kernel uniformly on `[-t, t]`. -/
theorem latticeKernel_tendstoUniformlyOn (hJ : ∀ x, HasDerivAt J (J' x) x)
    (hJ' : Continuous J') (hJ0 : ∀ x, 0 ≤ J x) (hJB : ∀ x, J x ≤ B) (hJi : Integrable J)
    (hJ'i : Integrable J') {Δ : ℕ → ℝ} {N : ℕ → ℕ} (hΔ : ∀ n, 0 < Δ n)
    (hΔ0 : Tendsto Δ atTop (𝓝 0)) (hNΔ : Tendsto (fun n => N n * Δ n) atTop atTop) (t : ℝ) :
    TendstoUniformlyOn (fun n => latticeKernel J (Δ n) (N n)) (continuumKernel J) atTop
      (Icc (-t) t) := by
  set G := ∫ Ω, (|J' Ω| + t * J Ω)
  set b : ℕ → ℝ := fun n => Δ n * G + Δ n * B +
    ((∫ Ω, J Ω) - ∫ Ω in -(N n * Δ n)..N n * Δ n, J Ω)
  have hb : Tendsto b atTop (𝓝 0) := by
    have htail : Tendsto (fun n => ∫ Ω in -(N n * Δ n)..N n * Δ n, J Ω) atTop
        (𝓝 (∫ Ω, J Ω)) :=
      intervalIntegral_tendsto_integral hJi (tendsto_neg_atTop_atBot.comp hNΔ) hNΔ
    have := ((hΔ0.mul_const G).add (hΔ0.mul_const B)).add ((tendsto_const_nhds (x := ∫ Ω, J Ω)).sub htail)
    simpa [b] using this
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hb.eventually (gt_mem_nhds hε)] with n hn τ hτ
  rw [dist_eq_norm, norm_sub_rev]
  exact (latticeKernel_error hJ hJ' hJ0 hJB hJi hJ'i (hΔ n) (N n) (abs_le.mpr hτ)).trans_lt hn

end Band

/-! ## The Gaussian band -/

/-- The frequency derivative of the Gaussian band. -/
def gaussianDensity' (γ L Ω : ℝ) : ℝ := gaussianDensity γ L Ω * (-(2 * Ω / L ^ 2))

theorem hasDerivAt_gaussianDensity (γ : ℝ) {L : ℝ} (hL : 0 < L) (Ω : ℝ) :
    HasDerivAt (gaussianDensity γ L) (gaussianDensity' γ L Ω) Ω := by
  have hL0 : L ≠ 0 := hL.ne'
  have h1 : HasDerivAt (fun x : ℝ => x / L) (1 / L) Ω := (hasDerivAt_id Ω).div_const L
  have h2 : HasDerivAt (fun x : ℝ => -(x / L) ^ 2) (-(2 * Ω / L ^ 2)) Ω := by
    have := (h1.pow 2).neg
    refine this.congr_deriv ?_
    rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    push_cast
    field_simp
  have := (h2.exp).const_mul (γ / π)
  show HasDerivAt (fun y => γ / π * Real.exp (-(y / L) ^ 2)) _ Ω
  refine this.congr_deriv ?_
  unfold gaussianDensity' gaussianDensity
  ring

theorem continuous_gaussianDensity' (γ L : ℝ) : Continuous (gaussianDensity' γ L) := by
  unfold gaussianDensity' gaussianDensity
  fun_prop

theorem gaussianDensity_nonneg {γ : ℝ} (hγ : 0 ≤ γ) (L Ω : ℝ) : 0 ≤ gaussianDensity γ L Ω :=
  mul_nonneg (div_nonneg hγ Real.pi_pos.le) (Real.exp_pos _).le

theorem gaussianDensity_le {γ : ℝ} (hγ : 0 ≤ γ) (L Ω : ℝ) : gaussianDensity γ L Ω ≤ γ / π := by
  unfold gaussianDensity
  refine mul_le_of_le_one_right (div_nonneg hγ Real.pi_pos.le) ?_
  rw [Real.exp_le_one_iff, neg_nonpos]
  positivity

theorem gaussianDensity_eq (γ : ℝ) {L : ℝ} (hL : 0 < L) (Ω : ℝ) :
    gaussianDensity γ L Ω = γ / π * Real.exp (-(1 / L ^ 2) * Ω ^ 2) := by
  unfold gaussianDensity
  congr 2
  field_simp

theorem integrable_gaussianDensity (γ : ℝ) {L : ℝ} (hL : 0 < L) :
    Integrable (gaussianDensity γ L) := by
  rw [funext (gaussianDensity_eq γ hL)]
  exact (integrable_exp_neg_mul_sq (by positivity)).const_mul _

theorem integrable_gaussianDensity' (γ : ℝ) {L : ℝ} (hL : 0 < L) :
    Integrable (gaussianDensity' γ L) := by
  have h := (integrable_mul_exp_neg_mul_sq (b := 1 / L ^ 2) (by positivity)).const_mul
    (-(2 / L ^ 2) * (γ / π))
  refine h.congr (Eventually.of_forall fun Ω => ?_)
  simp only [gaussianDensity', gaussianDensity_eq γ hL]
  ring

/-- **Dense lattice baths of the Gaussian band converge.** For `γ ≥ 0`, `L > 0`, `Δₙ → 0⁺` and
`NₙΔₙ → ∞`, the lattice kernels of the band `J_L` converge uniformly on `[0, t]` to its continuum
kernel; this is `DenseBathLimit`. -/
theorem gaussian_latticeKernel_denseBathLimit {γ : ℝ} (hγ : 0 ≤ γ) {L : ℝ} (hL : 0 < L)
    {Δ : ℕ → ℝ} {N : ℕ → ℕ} (hΔ : ∀ n, 0 < Δ n) (hΔ0 : Tendsto Δ atTop (𝓝 0))
    (hNΔ : Tendsto (fun n => N n * Δ n) atTop atTop) {t : ℝ} (ht : 0 ≤ t) :
    DenseBathLimit (fun n => latticeKernel (gaussianDensity γ L) (Δ n) (N n))
      (continuumKernel (gaussianDensity γ L)) t where
  continuous_approx n := continuous_latticeKernel _ _ _
  continuous_limit := by
    rw [funext (gaussian_continuumKernel γ hL)]
    unfold scaledKernel gaussianProfile
    fun_prop
  uniform := (latticeKernel_tendstoUniformlyOn (hasDerivAt_gaussianDensity γ hL)
    (continuous_gaussianDensity' γ L) (gaussianDensity_nonneg hγ L) (gaussianDensity_le hγ L)
    (integrable_gaussianDensity γ hL) (integrable_gaussianDensity' γ hL) hΔ hΔ0 hNΔ t).mono
    (Icc_subset_Icc (by linarith) le_rfl)

/-! ## A concrete viscous bath family -/

/-- Lattice spacing `Δₙ = 1/(n+1)` of the concrete family. -/
def latticeSpacing (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

/-- Lattice half-width `Nₙ = (n+1)²` of the concrete family, so `NₙΔₙ = n + 1`. -/
def latticeSize (n : ℕ) : ℕ := (n + 1) ^ 2

theorem latticeSpacing_pos (n : ℕ) : 0 < latticeSpacing n := by
  unfold latticeSpacing; positivity

theorem latticeSpacing_tendsto : Tendsto latticeSpacing atTop (𝓝 0) := by
  exact tendsto_one_div_add_atTop_nhds_zero_nat

theorem latticeSize_mul_spacing (n : ℕ) : (latticeSize n : ℝ) * latticeSpacing n = n + 1 := by
  unfold latticeSize latticeSpacing
  push_cast
  field_simp

theorem latticeSize_mul_spacing_tendsto :
    Tendsto (fun n => (latticeSize n : ℝ) * latticeSpacing n) atTop atTop := by
  simp_rw [latticeSize_mul_spacing]
  exact tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop

/-- The oscillators of the `n`-th lattice bath, `j ∈ [-Nₙ, Nₙ]`. -/
abbrev LatticeIndex (n : ℕ) := Fin (2 * latticeSize n + 1)

/-- Frequencies `Ωⱼ = jΔₙ` of the concrete family, the same for every wavevector and band. -/
def viscousLatticeΩ {T : Truncation} (_L : ℝ) (n : ℕ) (_k : T.K) (i : LatticeIndex n) : ℝ :=
  latticeFreq (latticeSpacing n) (latticeSize n) i

/-- Real couplings `cₖⱼ = √(J_L(jΔₙ) Δₙ)` for the band of coupling density `ν |k|²`. -/
def viscousLatticeC {T : Truncation} (ν L : ℝ) (n : ℕ) (k : T.K) (i : LatticeIndex n) : ℂ :=
  ((Real.sqrt (gaussianDensity (viscousRate ν k) L (viscousLatticeΩ L n k i) *
    latticeSpacing n) : ℝ) : ℂ)

theorem viscousRate_nonneg {T : Truncation} {ν : ℝ} (hν : 0 ≤ ν) (k : T.K) :
    0 ≤ viscousRate ν k := by
  unfold viscousRate
  have : (0 : ℝ) ≤ (waveNormSq k.1 : ℝ) := by
    unfold waveNormSq
    push_cast
    exact Finset.sum_nonneg fun j _ => mul_self_nonneg _
  positivity

theorem normSq_viscousLatticeC {T : Truncation} {ν : ℝ} (hν : 0 ≤ ν) (L : ℝ) (n : ℕ) (k : T.K)
    (i : LatticeIndex n) :
    normSq (viscousLatticeC ν L n k i) =
      gaussianDensity (viscousRate ν k) L (viscousLatticeΩ L n k i) * latticeSpacing n := by
  rw [viscousLatticeC, Complex.normSq_ofReal, Real.mul_self_sqrt]
  exact mul_nonneg (gaussianDensity_nonneg (viscousRate_nonneg hν k) _ _)
    (latticeSpacing_pos n).le

/-- **A concrete viscous bath family.** For every `ν ≥ 0` and `t ≥ 0`, the lattice baths
`Ωⱼ = jΔₙ`, `|j| ≤ Nₙ`, `cₖⱼ = √(J_L(jΔₙ) Δₙ)` with `Δₙ = 1/(n+1)` and `Nₙ = (n+1)²` satisfy
`ViscousBathFamily`: their kernels converge uniformly on `[0, t]` to the Gaussian-band kernels of
coupling density `ν |k|²`. -/
theorem viscousLattice_family {T : Truncation} {ν : ℝ} (hν : 0 ≤ ν) {t : ℝ} (ht : 0 ≤ t) :
    ViscousBathFamily ν t (J := LatticeIndex) (viscousLatticeΩ (T := T)) (viscousLatticeC (T := T) ν) where
  dense L hL k := by
    have h := gaussian_latticeKernel_denseBathLimit (viscousRate_nonneg hν k) hL
      latticeSpacing_pos latticeSpacing_tendsto latticeSize_mul_spacing_tendsto ht
    convert h using 2 with n
    funext τ
    unfold latticeKernel
    refine sum_congr rfl fun i _ => ?_
    rw [normSq_viscousLatticeC hν]
    rfl

/-- **The Markov limit of the exact memory of concrete Galerkin wholes.** For `ν ≥ 0`, `t > 0`,
the lattice baths of `viscousLattice_family`, every resolved frequency `ω` and every continuous
resolved path, the exact memory term of the Galerkin whole converges, as the lattice becomes dense,
to the Gaussian-band memory, and that converges, as the band becomes flat, to `ν |k|² ûₖ(t)`.
No hypothesis on the baths remains. -/
theorem galerkin_lattice_markov_limit {T : Truncation} {ν : ℝ} (hν : 0 ≤ ν) {t : ℝ} (ht : 0 < t)
    (ω : T.K → ℝ) {u : ℝ → Coord T → ℂ} (hu : ∀ p, Continuous fun s => u s p) (k : T.K)
    (a : Fin 3) :
    (∀ L, 0 < L → Tendsto
      (fun n => memory (galerkinWhole T ω (viscousLatticeΩ L n) (viscousLatticeC ν L n)) u
        (k, a) t) atTop (𝓝 (bandMemory ν L u (k, a) t))) ∧
    Tendsto (fun L => bandMemory ν L u (k, a) t) atTop
      (𝓝 ((viscousRate ν k : ℂ) * u t (k, a))) :=
  galerkin_whole_markov_limit ν ht (viscousLattice_family hν ht.le) ω hu k a

#print axioms cell_error
#print axioms riemann_error
#print axioms latticeFreq_rev
#print axioms latticeKernel_eq_riemann
#print axioms latticeKernel_error
#print axioms latticeKernel_tendstoUniformlyOn
#print axioms gaussian_latticeKernel_denseBathLimit
#print axioms viscousLattice_family
#print axioms galerkin_lattice_markov_limit

end Unification.OscillatorNavierStokes
