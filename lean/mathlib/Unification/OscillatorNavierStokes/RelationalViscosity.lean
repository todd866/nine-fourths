import Unification.OscillatorNavierStokes.Viscosity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The viscous rate from relational registration

`Viscosity` takes the coupling density `γₖ = ν |k|²` as a choice. Here it is derived from one
premise: **a registration channel registers only relative motion, locally and isotropically.**

A channel reads a finite linear stencil `Σ_r w(r) u(x + r)` of the velocity field. On the plane
wave `e^{iκ·x}` it acts as multiplication by its symbol `m(κ) = Σ_r w(r) e^{iκ·r}`
(`stencil_plane_wave`); on a uniform motion `U` it reads `m(0) U` (`stencil_uniform`).

* **Relative motion only.** A stencil is blind to uniform motion iff `m(0) = 0`
  (`uniformBlind_iff`), iff it is a combination of velocity differences `u(x + r) - u(x)`
  (`stencilSymbol_eq_differences`). Its registration rate `|m(κ)|²` then vanishes at `κ = 0`
  (`blind_rate_zero`) and is at most `(Σ_r |w(r)| |r|)² |κ|²` (`blind_rate_le`): every
  Galilean-blind local registration is at least quadratic in the wavevector. A coupling to the
  velocity itself (drag) is not blind and has rate `c > 0` at `κ = 0` (`drag_rate`,
  `drag_not_blind`).
* **The difference channels.** The channel of displacement `r` with weight `c(r) ≥ 0` has
  amplitude `√(c(r)/2) (e^{iκ·r} - 1)` (`channelAmp`), so strength
  `|·|² = c(r) (1 - cos κ·r)` (`normSq_channelAmp`). The factor `1/2` is the normalisation:
  in a symmetric set the channels `r` and `-r` read the same pair of points. The registration
  rate is `γ(κ) = Σ_r c(r) (1 - cos κ·r)` (`regRate`, `regRate_eq_sum_normSq`).
  `γ(0) = 0` (`regRate_zero`), `0 ≤ γ ≤ 2 Σ_r c(r)` (`regRate_nonneg`, `regRate_le_total`).
* **Isotropy.** For a stencil invariant under the cubic group (`CubicStencil`),
  `Σ_r c(r) (κ·r)² = (Σ_r c(r)|r|²/3) |κ|²` (`cubic_second_moment`). With
  `ν := Σ_r c(r)|r|²/6` (`viscosityOf`) and `C := Σ_r c(r)|r|⁴/24` (`quarticConst`):
  `ν|κ|² - C|κ|⁴ ≤ γ(κ) ≤ ν|κ|²` (`regRate_sandwich`), so `|γ(κ) - ν|κ|²| ≤ C|κ|⁴`
  (`abs_regRate_sub_le`).
* **Scaling limit.** With lattice spacing `a`, displacements `a r` and weights `c(r)/a²`
  (`latticeRate`, `latticeRate_eq`), `|γₐ(κ) - ν|κ|²| ≤ a² C |κ|⁴` (`abs_latticeRate_sub_le`) and
  `γₐ(κ) → ν|κ|²` as `a → 0` (`latticeRate_tendsto`). `ν` does not depend on `a`.
* **`ν = ℓ²/(6τ)`.** On one shell `|r| = ℓ` with total weight `Σ_r c(r) = 1/τ`,
  `ν = ℓ²/(6τ)` exactly (`shell_viscosity`).

The Whole, the Markov limit and Navier–Stokes with the derived viscosity are in the second half
of the file (`relational_memoryKernel`, `relational_whole_markov_limit`,
`relational_navier_stokes`, `relational_viscosity`).

## What is assumed

The premise itself (channels read finite stencils; isotropy is the cubic invariance of
`CubicStencil`). `UnitBandFamily` (uniform convergence of the finite base baths to the unit
Gaussian band, as `DenseBathLimit`). The value of `ν` is a material constant: the weights `c(r)`
are not derived.
-/

noncomputable section

namespace Unification.OscillatorNavierStokes

open Complex Filter Unification.Triads
open scoped Topology ComplexConjugate

/-! ## Displacements and phases -/

/-- A displacement, or a real wavevector, in `ℝ³`. -/
abbrev Disp := Fin 3 → ℝ

/-- The phase `κ · r`. -/
def phase (κ r : Disp) : ℝ := ∑ j, κ j * r j

/-- The squared length `|r|²`. -/
def sqNorm (r : Disp) : ℝ := ∑ j, r j ^ 2

/-- An integer wavevector of the torus as a real wavevector. -/
def realWave (k : WaveVec) : Disp := fun j => (k j : ℝ)

theorem sqNorm_realWave (k : WaveVec) : sqNorm (realWave k) = (waveNormSq k : ℝ) := by
  simp [sqNorm, realWave, waveNormSq, sq]

theorem sqNorm_nonneg (r : Disp) : 0 ≤ sqNorm r := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem phase_smul (a : ℝ) (κ r : Disp) : phase (a • κ) r = a * phase κ r := by
  simp [phase, Finset.mul_sum, mul_assoc]

theorem phase_smul_right (a : ℝ) (κ r : Disp) : phase κ (a • r) = a * phase κ r := by
  simp only [phase, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem sqNorm_smul (a : ℝ) (κ : Disp) : sqNorm (a • κ) = a ^ 2 * sqNorm κ := by
  simp [sqNorm, mul_pow, Finset.mul_sum]

@[simp] theorem phase_zero_left (r : Disp) : phase 0 r = 0 := by simp [phase]

theorem phase_add_right (κ x r : Disp) : phase κ (x + r) = phase κ x + phase κ r := by
  simp [phase, mul_add, Finset.sum_add_distrib]

/-- Cauchy–Schwarz: `(κ · r)² ≤ |κ|² |r|²`. -/
theorem phase_sq_le (κ r : Disp) : phase κ r ^ 2 ≤ sqNorm κ * sqNorm r :=
  Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-! ## Stencils: what a registration channel reads -/

/-- The plane wave `e^{iκ·x}`. -/
def planeWave (κ x : Disp) : ℂ := exp ((phase κ x : ℂ) * I)

/-- The symbol `m(κ) = Σ_r w(r) e^{iκ·r}` of a channel that reads `Σ_r w(r) u(x + r)`. -/
def stencilSymbol (R : Finset Disp) (w : Disp → ℂ) (κ : Disp) : ℂ :=
  ∑ r ∈ R, w r * planeWave κ r

/-- On a plane wave the stencil acts as multiplication by its symbol. -/
theorem stencil_plane_wave (R : Finset Disp) (w : Disp → ℂ) (κ x : Disp) :
    ∑ r ∈ R, w r * planeWave κ (x + r) = stencilSymbol R w κ * planeWave κ x := by
  rw [stencilSymbol, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [planeWave, planeWave, planeWave, phase_add_right, Complex.ofReal_add, add_mul,
    Complex.exp_add]
  ring

/-- On a uniform motion `U` the stencil reads `m(0) U`. -/
theorem stencil_uniform (R : Finset Disp) (w : Disp → ℂ) (U : ℂ) :
    ∑ r ∈ R, w r * U = stencilSymbol R w 0 * U := by
  simp [stencilSymbol, planeWave, Finset.sum_mul]

/-- A channel is blind to uniform motion: it reads `0` on every uniform velocity. -/
def UniformBlind (R : Finset Disp) (w : Disp → ℂ) : Prop := ∀ U : ℂ, ∑ r ∈ R, w r * U = 0

/-- **Blindness to uniform motion is `m(0) = 0`.** -/
theorem uniformBlind_iff (R : Finset Disp) (w : Disp → ℂ) :
    UniformBlind R w ↔ stencilSymbol R w 0 = 0 := by
  constructor
  · intro h
    have := h 1
    rwa [stencil_uniform, mul_one] at this
  · intro h U
    rw [stencil_uniform, h, zero_mul]

/-- The amplitude `e^{iκ·r} - 1` of the difference `u(x + r) - u(x)` on the plane wave `e^{iκ·x}`. -/
def diffAmp (κ r : Disp) : ℂ := planeWave κ r - 1

/-- On a plane wave the difference `u(x + r) - u(x)` is multiplication by `e^{iκ·r} - 1`. -/
theorem diff_plane_wave (κ x r : Disp) :
    planeWave κ (x + r) - planeWave κ x = diffAmp κ r * planeWave κ x := by
  rw [diffAmp, planeWave, planeWave, planeWave, phase_add_right, Complex.ofReal_add, add_mul,
    Complex.exp_add]
  ring

/-- **A blind stencil is a combination of differences.** If the channel does not see uniform motion,
its symbol is `Σ_r w(r) (e^{iκ·r} - 1)`: it reads only `u(x + r) - u(x)`. -/
theorem stencilSymbol_eq_differences {R : Finset Disp} {w : Disp → ℂ} (h : UniformBlind R w)
    (κ : Disp) : stencilSymbol R w κ = ∑ r ∈ R, w r * diffAmp κ r := by
  have h0 : ∑ r ∈ R, w r = 0 := by simpa using h 1
  simp only [diffAmp, mul_sub, mul_one, Finset.sum_sub_distrib, h0, sub_zero, stencilSymbol]

theorem normSq_diffAmp (κ r : Disp) :
    normSq (diffAmp κ r) = 2 * (1 - Real.cos (phase κ r)) := by
  rw [diffAmp, planeWave, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Complex.one_re, Complex.one_im, sub_zero]
  nlinarith [Real.sin_sq_add_cos_sq (phase κ r)]

theorem norm_diffAmp_le (κ r : Disp) : ‖diffAmp κ r‖ ≤ |phase κ r| := by
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := phase κ r)
  rw [diffAmp, planeWave, mul_comm]
  simpa using h

/-- **Uniform motion is not registered.** A blind channel has rate `|m(0)|² = 0`. -/
theorem blind_rate_zero {R : Finset Disp} {w : Disp → ℂ} (h : UniformBlind R w) :
    normSq (stencilSymbol R w 0) = 0 := by
  rw [(uniformBlind_iff R w).mp h, map_zero]

/-- **A blind local channel registers at most quadratically in the wavevector.**
`|m(κ)|² ≤ (Σ_r |w(r)| |r|)² |κ|²`. -/
theorem blind_rate_le {R : Finset Disp} {w : Disp → ℂ} (h : UniformBlind R w) (κ : Disp) :
    normSq (stencilSymbol R w κ) ≤
      (∑ r ∈ R, ‖w r‖ * Real.sqrt (sqNorm r)) ^ 2 * sqNorm κ := by
  have hb : ‖stencilSymbol R w κ‖ ≤
      (∑ r ∈ R, ‖w r‖ * Real.sqrt (sqNorm r)) * Real.sqrt (sqNorm κ) := by
    rw [stencilSymbol_eq_differences h, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
    rw [norm_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (norm_diffAmp_le κ r).trans ?_
    rw [mul_comm, ← Real.sqrt_mul (sqNorm_nonneg κ)]
    exact Real.abs_le_sqrt (phase_sq_le κ r)
  rw [Complex.normSq_eq_norm_sq]
  calc ‖stencilSymbol R w κ‖ ^ 2
      ≤ ((∑ r ∈ R, ‖w r‖ * Real.sqrt (sqNorm r)) * Real.sqrt (sqNorm κ)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hb 2
    _ = (∑ r ∈ R, ‖w r‖ * Real.sqrt (sqNorm r)) ^ 2 * sqNorm κ := by
        rw [mul_pow, Real.sq_sqrt (sqNorm_nonneg κ)]

/-- **Drag.** A channel coupled to the velocity itself, `√c · u(x)`, has rate `c` at every
wavevector, in particular at `κ = 0`. -/
theorem drag_rate (c : ℝ) (hc : 0 ≤ c) (κ : Disp) :
    normSq (stencilSymbol {0} (fun _ => ((Real.sqrt c : ℝ) : ℂ)) κ) = c := by
  have h0 : phase κ 0 = 0 := by simp [phase]
  simp [stencilSymbol, planeWave, h0, Real.mul_self_sqrt hc]

/-- A drag channel with `c > 0` sees uniform motion. -/
theorem drag_not_blind {c : ℝ} (hc : 0 < c) :
    ¬ UniformBlind {0} (fun _ => ((Real.sqrt c : ℝ) : ℂ)) := by
  intro h
  have h0 := blind_rate_zero h
  rw [drag_rate c hc.le] at h0
  exact hc.ne' h0

/-! ## The difference channels and the registration rate -/

/-- The amplitude `√(c(r)/2) (e^{iκ·r} - 1)` of the channel of displacement `r`. -/
def channelAmp (c : Disp → ℝ) (κ r : Disp) : ℂ := ((Real.sqrt (c r / 2) : ℝ) : ℂ) * diffAmp κ r

/-- The registration rate `γ(κ) = Σ_r c(r) (1 - cos κ·r)`. -/
def regRate (R : Finset Disp) (c : Disp → ℝ) (κ : Disp) : ℝ :=
  ∑ r ∈ R, c r * (1 - Real.cos (phase κ r))

/-- The viscosity `ν = Σ_r c(r) |r|² / 6` of the stencil. -/
def viscosityOf (R : Finset Disp) (c : Disp → ℝ) : ℝ := (∑ r ∈ R, c r * sqNorm r) / 6

/-- The constant `C = Σ_r c(r) |r|⁴ / 24` of the first departure from `ν|κ|²`. -/
def quarticConst (R : Finset Disp) (c : Disp → ℝ) : ℝ := (∑ r ∈ R, c r * sqNorm r ^ 2) / 24

theorem normSq_channelAmp {c : Disp → ℝ} {r : Disp} (hc : 0 ≤ c r) (κ : Disp) :
    normSq (channelAmp c κ r) = c r * (1 - Real.cos (phase κ r)) := by
  rw [channelAmp, map_mul, normSq_diffAmp, Complex.normSq_ofReal,
    Real.mul_self_sqrt (by positivity)]
  ring

/-- **The registration rate is the summed strength of the difference channels.** -/
theorem regRate_eq_sum_normSq {R : Finset Disp} {c : Disp → ℝ} (hc : ∀ r ∈ R, 0 ≤ c r)
    (κ : Disp) : regRate R c κ = ∑ r ∈ R, normSq (channelAmp c κ r) :=
  Finset.sum_congr rfl fun r hr => (normSq_channelAmp (hc r hr) κ).symm

/-- **Uniform motion is not registered:** `γ(0) = 0`. -/
@[simp] theorem regRate_zero (R : Finset Disp) (c : Disp → ℝ) : regRate R c 0 = 0 := by
  simp [regRate]

theorem regRate_nonneg {R : Finset Disp} {c : Disp → ℝ} (hc : ∀ r ∈ R, 0 ≤ c r) (κ : Disp) :
    0 ≤ regRate R c κ :=
  Finset.sum_nonneg fun r hr => mul_nonneg (hc r hr) (by linarith [Real.cos_le_one (phase κ r)])

/-- No mode is registered faster than `2 Σ_r c(r)`. -/
theorem regRate_le_total {R : Finset Disp} {c : Disp → ℝ} (hc : ∀ r ∈ R, 0 ≤ c r) (κ : Disp) :
    regRate R c κ ≤ 2 * ∑ r ∈ R, c r := by
  rw [regRate, Finset.mul_sum]
  refine Finset.sum_le_sum fun r hr => ?_
  nlinarith [hc r hr, Real.neg_one_le_cos (phase κ r)]

/-! ## Cosine bounds -/

theorem one_sub_cos_le (x : ℝ) : 1 - Real.cos x ≤ x ^ 2 / 2 := by
  linarith [Real.one_sub_sq_div_two_le_cos (x := x)]

private theorem quartic_le_one_sub_cos_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    x ^ 2 / 2 - x ^ 4 / 24 ≤ 1 - Real.cos x := by
  set y := x / 2 with hy
  have hc : 1 - Real.cos x = 2 * Real.sin y ^ 2 := by
    have : x = 2 * y := by rw [hy]; ring
    rw [this, Real.cos_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq y]
  have hy0 : 0 ≤ y := by positivity
  rw [hc, show x = 2 * y by rw [hy]; ring]
  rcases le_or_gt 3 (y ^ 2) with h3 | h3
  · nlinarith [sq_nonneg (Real.sin y), sq_nonneg y]
  · rcases hy0.eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · have hs := Real.sin_gt_sub_cube h0
      have hp : 0 ≤ y - y ^ 3 / 6 := by nlinarith
      have hsq : (y - y ^ 3 / 6) ^ 2 ≤ Real.sin y ^ 2 := pow_le_pow_left₀ hp hs.le 2
      nlinarith [sq_nonneg (y ^ 3)]

/-- `x²/2 - x⁴/24 ≤ 1 - cos x` for every real `x`. -/
theorem quartic_le_one_sub_cos (x : ℝ) : x ^ 2 / 2 - x ^ 4 / 24 ≤ 1 - Real.cos x := by
  rcases le_total 0 x with hx | hx
  · exact quartic_le_one_sub_cos_of_nonneg hx
  · have := quartic_le_one_sub_cos_of_nonneg (neg_nonneg.mpr hx)
    rwa [Real.cos_neg, neg_sq, show (-x) ^ 4 = x ^ 4 by ring] at this

/-- `γ(κ) ≤ ½ Σ_r c(r) (κ·r)²`, for any nonnegative weights. -/
theorem regRate_le_half_moment {R : Finset Disp} {c : Disp → ℝ} (hc : ∀ r ∈ R, 0 ≤ c r)
    (κ : Disp) : regRate R c κ ≤ (∑ r ∈ R, c r * phase κ r ^ 2) / 2 := by
  rw [regRate, Finset.sum_div]
  refine Finset.sum_le_sum fun r hr => ?_
  have := mul_le_mul_of_nonneg_left (one_sub_cos_le (phase κ r)) (hc r hr)
  linarith

/-- `½ Σ_r c(r) (κ·r)² - γ(κ) ≤ (Σ_r c(r)|r|⁴/24) |κ|⁴`, for any nonnegative weights. -/
theorem half_moment_sub_regRate_le {R : Finset Disp} {c : Disp → ℝ} (hc : ∀ r ∈ R, 0 ≤ c r)
    (κ : Disp) :
    (∑ r ∈ R, c r * phase κ r ^ 2) / 2 - regRate R c κ ≤ quarticConst R c * sqNorm κ ^ 2 := by
  rw [regRate, quarticConst, Finset.sum_div, ← Finset.sum_sub_distrib, div_mul_eq_mul_div,
    Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_le_sum fun r hr => ?_
  have h1 := mul_le_mul_of_nonneg_left (quartic_le_one_sub_cos (phase κ r)) (hc r hr)
  have h4 : phase κ r ^ 4 ≤ sqNorm r ^ 2 * sqNorm κ ^ 2 := by
    have := pow_le_pow_left₀ (sq_nonneg _) (phase_sq_le κ r) 2
    nlinarith
  have h5 := mul_le_mul_of_nonneg_left h4 (hc r hr)
  nlinarith

/-! ## Cubic symmetry -/

/-- Reflection of the `i`-th coordinate. -/
def flipAt (i : Fin 3) (r : Disp) : Disp := Function.update r i (-r i)

/-- Exchange of the `i`-th and `j`-th coordinates. -/
def swapAt (i j : Fin 3) (r : Disp) : Disp := r ∘ Equiv.swap i j

/-- **Isotropy of registration.** The stencil and its weights are invariant under the cubic group,
generated by coordinate reflections and coordinate exchanges, and the weights are nonnegative. -/
structure CubicStencil (R : Finset Disp) (c : Disp → ℝ) : Prop where
  /-- Weights are nonnegative. -/
  nonneg : ∀ r ∈ R, 0 ≤ c r
  /-- Reflections preserve the stencil. -/
  flip_mem : ∀ i, ∀ r ∈ R, flipAt i r ∈ R
  /-- Reflections preserve the weights. -/
  flip_weight : ∀ i, ∀ r ∈ R, c (flipAt i r) = c r
  /-- Exchanges preserve the stencil. -/
  swap_mem : ∀ i j, ∀ r ∈ R, swapAt i j r ∈ R
  /-- Exchanges preserve the weights. -/
  swap_weight : ∀ i j, ∀ r ∈ R, c (swapAt i j r) = c r

theorem flipAt_flipAt (i : Fin 3) (r : Disp) : flipAt i (flipAt i r) = r := by
  funext j
  by_cases h : j = i
  · subst h; simp [flipAt]
  · simp [flipAt, Function.update_of_ne h]

theorem swapAt_swapAt (i j : Fin 3) (r : Disp) : swapAt i j (swapAt i j r) = r := by
  funext l
  simp [swapAt]

/-- A sum over a stencil is invariant under a weight-preserving involution of the stencil. -/
theorem sum_invariant {R : Finset Disp} {c : Disp → ℝ} (g : Disp → Disp)
    (hg : ∀ r, g (g r) = r) (hmem : ∀ r ∈ R, g r ∈ R) (hw : ∀ r ∈ R, c (g r) = c r)
    (f : Disp → ℝ) : ∑ r ∈ R, c r * f (g r) = ∑ r ∈ R, c r * f r :=
  Finset.sum_nbij' g g hmem hmem (fun r _ => hg r) (fun r _ => hg r)
    (fun r hr => by rw [hw r hr])

/-- The second moment `Σ_r c(r) rᵢ rⱼ`. -/
def moment2 (R : Finset Disp) (c : Disp → ℝ) (i j : Fin 3) : ℝ := ∑ r ∈ R, c r * (r i * r j)

theorem CubicStencil.moment2_offdiag {R : Finset Disp} {c : Disp → ℝ} (h : CubicStencil R c)
    {i j : Fin 3} (hij : i ≠ j) : moment2 R c i j = 0 := by
  have e := sum_invariant (flipAt i) (flipAt_flipAt i) (h.flip_mem i) (h.flip_weight i)
    (fun r => r i * r j)
  have hj : j ≠ i := hij.symm
  simp only [flipAt, Function.update_self, Function.update_of_ne hj, neg_mul] at e
  rw [Finset.sum_congr rfl fun r _ => (mul_neg (c r) (r i * r j)), Finset.sum_neg_distrib] at e
  unfold moment2
  linarith

theorem CubicStencil.moment2_diag {R : Finset Disp} {c : Disp → ℝ} (h : CubicStencil R c)
    (i j : Fin 3) : moment2 R c i i = moment2 R c j j := by
  have e := sum_invariant (swapAt i j) (swapAt_swapAt i j) (h.swap_mem i j) (h.swap_weight i j)
    (fun r => r i * r i)
  simp only [swapAt, Function.comp_apply, Equiv.swap_apply_left] at e
  unfold moment2
  linarith

theorem sum_phase_sq (R : Finset Disp) (c : Disp → ℝ) (κ : Disp) :
    ∑ r ∈ R, c r * phase κ r ^ 2 =
      κ 0 ^ 2 * moment2 R c 0 0 + κ 1 ^ 2 * moment2 R c 1 1 + κ 2 ^ 2 * moment2 R c 2 2 +
      2 * κ 0 * κ 1 * moment2 R c 0 1 + 2 * κ 0 * κ 2 * moment2 R c 0 2 +
      2 * κ 1 * κ 2 * moment2 R c 1 2 := by
  simp only [moment2, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [phase, Fin.sum_univ_three]
  ring

theorem sum_sqNorm (R : Finset Disp) (c : Disp → ℝ) :
    ∑ r ∈ R, c r * sqNorm r = moment2 R c 0 0 + moment2 R c 1 1 + moment2 R c 2 2 := by
  simp only [moment2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [sqNorm, Fin.sum_univ_three]
  ring

/-- **Isotropy of the second moment.** For a cubic stencil,
`Σ_r c(r) (κ·r)² = (Σ_r c(r)|r|²/3) |κ|²`. -/
theorem cubic_second_moment {R : Finset Disp} {c : Disp → ℝ} (h : CubicStencil R c) (κ : Disp) :
    ∑ r ∈ R, c r * phase κ r ^ 2 = (∑ r ∈ R, c r * sqNorm r) / 3 * sqNorm κ := by
  rw [sum_phase_sq, sum_sqNorm, h.moment2_offdiag (by decide : (0 : Fin 3) ≠ 1),
    h.moment2_offdiag (by decide : (0 : Fin 3) ≠ 2), h.moment2_offdiag (by decide : (1 : Fin 3) ≠ 2),
    h.moment2_diag 1 0, h.moment2_diag 2 0]
  simp only [sqNorm, Fin.sum_univ_three]
  ring

/-- **The registration rate is `ν|κ|²` to fourth order.** For a cubic stencil,
`ν|κ|² - C|κ|⁴ ≤ γ(κ) ≤ ν|κ|²` with `ν = Σ_r c(r)|r|²/6` and `C = Σ_r c(r)|r|⁴/24`. -/
theorem regRate_sandwich {R : Finset Disp} {c : Disp → ℝ} (h : CubicStencil R c) (κ : Disp) :
    viscosityOf R c * sqNorm κ - quarticConst R c * sqNorm κ ^ 2 ≤ regRate R c κ ∧
      regRate R c κ ≤ viscosityOf R c * sqNorm κ := by
  have hm : (∑ r ∈ R, c r * phase κ r ^ 2) / 2 = viscosityOf R c * sqNorm κ := by
    rw [cubic_second_moment h, viscosityOf]
    ring
  have h1 := regRate_le_half_moment h.nonneg κ
  have h2 := half_moment_sub_regRate_le h.nonneg κ
  rw [hm] at h1 h2
  exact ⟨by linarith, h1⟩

/-- `|γ(κ) - ν|κ|²| ≤ C|κ|⁴` for a cubic stencil. -/
theorem abs_regRate_sub_le {R : Finset Disp} {c : Disp → ℝ} (h : CubicStencil R c) (κ : Disp) :
    |regRate R c κ - viscosityOf R c * sqNorm κ| ≤ quarticConst R c * sqNorm κ ^ 2 := by
  obtain ⟨h1, h2⟩ := regRate_sandwich h κ
  rw [abs_le]
  constructor <;> linarith

theorem quarticConst_nonneg {R : Finset Disp} {c : Disp → ℝ} (hc : ∀ r ∈ R, 0 ≤ c r) :
    0 ≤ quarticConst R c :=
  div_nonneg (Finset.sum_nonneg fun r hr => mul_nonneg (hc r hr) (sq_nonneg _)) (by norm_num)

theorem viscosityOf_nonneg {R : Finset Disp} {c : Disp → ℝ} (hc : ∀ r ∈ R, 0 ≤ c r) :
    0 ≤ viscosityOf R c :=
  div_nonneg (Finset.sum_nonneg fun r hr => mul_nonneg (hc r hr) (sqNorm_nonneg r)) (by norm_num)

/-! ## The scaling limit -/

/-- The registration rate at lattice spacing `a`: displacements `a r`, weights `c(r)/a²`. -/
def latticeRate (R : Finset Disp) (c : Disp → ℝ) (a : ℝ) (κ : Disp) : ℝ :=
  regRate R c (a • κ) / a ^ 2

/-- `γₐ(κ) = Σ_r (c(r)/a²) (1 - cos κ·(a r))`. -/
theorem latticeRate_eq (R : Finset Disp) (c : Disp → ℝ) (a : ℝ) (κ : Disp) :
    latticeRate R c a κ = ∑ r ∈ R, c r / a ^ 2 * (1 - Real.cos (phase κ (a • r))) := by
  rw [latticeRate, regRate, Finset.sum_div]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [phase_smul, phase_smul_right]
  ring

@[simp] theorem latticeRate_zero_wave (R : Finset Disp) (c : Disp → ℝ) (a : ℝ) :
    latticeRate R c a 0 = 0 := by
  simp [latticeRate]

/-- `|γₐ(κ) - ν|κ|²| ≤ a² C |κ|⁴`; `ν` and `C` do not depend on `a`. -/
theorem abs_latticeRate_sub_le {R : Finset Disp} {c : Disp → ℝ} (h : CubicStencil R c)
    {a : ℝ} (ha : a ≠ 0) (κ : Disp) :
    |latticeRate R c a κ - viscosityOf R c * sqNorm κ| ≤
      a ^ 2 * (quarticConst R c * sqNorm κ ^ 2) := by
  have h0 := abs_regRate_sub_le h (a • κ)
  have ha2 : 0 < a ^ 2 := by positivity
  rw [sqNorm_smul] at h0
  have e : latticeRate R c a κ - viscosityOf R c * sqNorm κ =
      (regRate R c (a • κ) - viscosityOf R c * (a ^ 2 * sqNorm κ)) / a ^ 2 := by
    rw [latticeRate]
    field_simp
  rw [e, abs_div, abs_of_pos ha2, div_le_iff₀ ha2]
  calc _ ≤ quarticConst R c * (a ^ 2 * sqNorm κ) ^ 2 := h0
    _ = _ := by ring

/-- **The exact law in the scaling limit.** `γₐ(κ) → ν|κ|²` as the lattice spacing `a → 0`. -/
theorem latticeRate_tendsto {R : Finset Disp} {c : Disp → ℝ} (h : CubicStencil R c) (κ : Disp) :
    Tendsto (fun a => latticeRate R c a κ) (𝓝[≠] 0) (𝓝 (viscosityOf R c * sqNorm κ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hb : Tendsto (fun a : ℝ => a ^ 2 * (quarticConst R c * sqNorm κ ^ 2)) (𝓝[≠] 0) (𝓝 0) := by
    have : Tendsto (fun a : ℝ => a ^ 2 * (quarticConst R c * sqNorm κ ^ 2)) (𝓝 0)
        (𝓝 ((0 : ℝ) ^ 2 * (quarticConst R c * sqNorm κ ^ 2))) :=
      ((continuous_pow 2).mul continuous_const).tendsto 0
    rw [zero_pow two_ne_zero, zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hb
  filter_upwards [self_mem_nhdsWithin] with a ha
  rw [Real.norm_eq_abs]
  exact abs_latticeRate_sub_le h ha κ

/-- **`ν = ℓ²/(6τ)`.** If every displacement of the stencil has length `ℓ` and the total weight is
`Σ_r c(r) = 1/τ`, then `ν = ℓ²/(6τ)`. -/
theorem shell_viscosity {R : Finset Disp} {c : Disp → ℝ} {ℓ τ : ℝ}
    (hℓ : ∀ r ∈ R, sqNorm r = ℓ ^ 2) (hτ : ∑ r ∈ R, c r = 1 / τ) :
    viscosityOf R c = ℓ ^ 2 / (6 * τ) := by
  rw [viscosityOf, Finset.sum_congr rfl fun r hr => by rw [hℓ r hr], ← Finset.sum_mul, hτ]
  ring

/-- At lattice spacing `a` the shell has length `a ℓ` and total weight `1/(a² τ)`, and
`ν = (a ℓ)² / (6 a² τ)` is the same for every `a ≠ 0`. -/
theorem lattice_shell_viscosity {R : Finset Disp} {c : Disp → ℝ} {ℓ τ a : ℝ} (ha : a ≠ 0)
    (hℓ : ∀ r ∈ R, sqNorm r = ℓ ^ 2) (hτ : ∑ r ∈ R, c r = 1 / τ) :
    (∀ r ∈ R, sqNorm (a • r) = (a * ℓ) ^ 2) ∧ ∑ r ∈ R, c r / a ^ 2 = 1 / (a ^ 2 * τ) ∧
      viscosityOf R c = (a * ℓ) ^ 2 / (6 * (a ^ 2 * τ)) := by
  refine ⟨fun r hr => by rw [sqNorm_smul, hℓ r hr]; ring, ?_, ?_⟩
  · rw [← Finset.sum_div, hτ]
    field_simp
  · rw [shell_viscosity hℓ hτ]
    field_simp

#print axioms stencil_plane_wave
#print axioms stencil_uniform
#print axioms uniformBlind_iff
#print axioms diff_plane_wave
#print axioms stencilSymbol_eq_differences
#print axioms normSq_diffAmp
#print axioms blind_rate_zero
#print axioms blind_rate_le
#print axioms drag_rate
#print axioms drag_not_blind
#print axioms normSq_channelAmp
#print axioms regRate_eq_sum_normSq
#print axioms regRate_zero
#print axioms regRate_nonneg
#print axioms regRate_le_total
#print axioms quartic_le_one_sub_cos
#print axioms regRate_le_half_moment
#print axioms half_moment_sub_regRate_le
#print axioms cubic_second_moment
#print axioms regRate_sandwich
#print axioms abs_regRate_sub_le
#print axioms latticeRate_eq
#print axioms abs_latticeRate_sub_le
#print axioms latticeRate_tendsto
#print axioms shell_viscosity
#print axioms lattice_shell_viscosity

end Unification.OscillatorNavierStokes
