import Unification.OscillatorNavierStokes.Viscosity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The viscous rate from relational registration

The coupling density `γₖ = ν |k|²` of `Viscosity` is derived here, as the scaling limit of a
registration rate, from one premise: **a registration channel registers only relative motion,
locally and isotropically.**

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

* **The hypothesis is not vacuous.** The six nearest neighbours `±eᵢ` with a constant weight
  `c₀ ≥ 0` form a cubic stencil (`nnStencil_cubic`) with `ν = c₀` (`nnStencil_viscosity`) and
  `γ(κ) = 2c₀ Σᵢ (1 - cos κᵢ)`, the symbol of the lattice Laplacian (`nnStencil_regRate`).

## The relational whole

Every resolved mode `k` of the Galerkin truncation gets one copy of a base bath (frequencies
`Ω₀ⱼ`, couplings `dⱼ`) per displacement `r`, coupled through the difference amplitude:
`c_{k,(r,j)} = √(c(r)/(2a²)) (e^{ik·(a r)} - 1) dⱼ` (`relCoupling`, `relWhole`). The base bath does
not depend on `k`.

* `relational_memoryKernel`: the exact memory kernel of mode `k` is
  `Kₖ(τ) = γₐ(k) · Σⱼ |dⱼ|² e^{-iΩ₀ⱼ τ}`. The coupling density `γₐ(k)` is an output.
* `relational_whole_markov_limit`: under `UnitBandFamily`, the exact memory term converges (dense
  base baths, then a flat band) to `γₐ(k) ûₖ(t)`. `bandMemory_eq_rateMemory`: `Viscosity`'s band
  memory is the case `γ = ν|k|²`.
* `relational_navier_stokes`: as `a → 0` the Markovian field `navierQuad(û, û)ₖ - γₐ(k) ûₖ` tends
  to the Galerkin Navier–Stokes field with `ν = Σ_r c(r)|r|²/6`. `relational_departure`: at
  spacing `a` the two fields differ by at most `a² C |k|⁴ |ûₖ|`.
* `relRate_zero_mode`: the mode `k = 0` is undamped. `relRate_le_viscousRate`: `γₐ(k) ≤ ν|k|²`.
* `rate_markov_bath_gain`, `relational_loss_tendsto`, `rateLoss_le_viscousLoss`: the bath gains
  `2 Σₖ γₐ(k) |ûₖ|²`, which is at most, and as `a → 0` tends to, the viscous loss
  `2ν Σₖ |k|² |ûₖ|²`.
* `relational_viscosity`: the capstone, collecting these.

## A viscosity floor

`no_floor_without_ballistic`: a registration time `τ ≥ t₀` and a length `ℓ ≥ λ` alone give no
lower bound on `ν = ℓ²/(6τ)`, because `ν` falls as `τ` grows. With the further hypothesis
`BallisticRegistration` (`ℓ = vτ`): `planckian_floor` gives `ν ≥ ħ/(6m)` from `v² = k_BT/m` and
`τ ≥ ħ/(k_BT)`, and `de_broglie_floor` gives `ν ≥ √(2π) ħ/(6m)` from `v = √(k_BT/m)` and `ℓ` at
least the thermal de Broglie length `ħ√(2π/(m k_BT))`. Reading `ħ/(k_BT)` as the thermal tick and
`ℓ`, `τ` as the registration length and time is an interpretation.

## What is assumed

The premise itself: channels read finite stencils of the velocity field; relative motion only is
the difference form; isotropy is the cubic invariance of `CubicStencil`. `UnitBandFamily`:
uniform convergence of the finite base baths to the unit Gaussian band, as `DenseBathLimit`.
`BallisticRegistration`, for the floor only. The value of `ν` is a material constant: the weights
`c(r)` are not derived. As in `Viscosity`, only vector fields along a fixed path converge, not
solutions.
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

/-! ## A cubic stencil exists: the six nearest neighbours -/

/-- The unit vector `+eᵢ` (`true`) or `-eᵢ` (`false`). -/
def nnVec (p : Fin 3 × Bool) : Disp := if p.2 then Pi.single p.1 1 else -Pi.single p.1 1

open scoped Classical in
/-- The six nearest neighbours `±eᵢ`. -/
def nnStencil : Finset Disp := Finset.univ.image nnVec

theorem flipAt_nnVec (i : Fin 3) (p : Fin 3 × Bool) :
    flipAt i (nnVec p) = nnVec (p.1, if p.1 = i then !p.2 else p.2) := by
  obtain ⟨j, b⟩ := p
  funext l
  fin_cases i <;> fin_cases j <;> fin_cases l <;> cases b <;>
    simp [flipAt, nnVec]

theorem swapAt_nnVec (i j : Fin 3) (p : Fin 3 × Bool) :
    swapAt i j (nnVec p) = nnVec (Equiv.swap i j p.1, p.2) := by
  obtain ⟨l, b⟩ := p
  funext m
  cases b <;> simp [swapAt, nnVec, Pi.single_apply, Equiv.swap_apply_eq_iff]

theorem nnVec_injective : Function.Injective nnVec := by
  rintro ⟨i, b⟩ ⟨j, b'⟩ h
  have h1 := congrFun h i
  have h2 := congrFun h j
  fin_cases i <;> fin_cases j <;> cases b <;> cases b' <;> first | rfl | norm_num [nnVec] at h1

theorem sqNorm_nnVec (p : Fin 3 × Bool) : sqNorm (nnVec p) = 1 ^ 2 := by
  obtain ⟨i, b⟩ := p
  fin_cases i <;> cases b <;> simp [sqNorm, nnVec, Fin.sum_univ_three]

/-- **The nearest-neighbour stencil with a constant weight is cubic.** `CubicStencil` is not
vacuous. -/
theorem nnStencil_cubic {c₀ : ℝ} (hc : 0 ≤ c₀) : CubicStencil nnStencil (fun _ => c₀) := by
  classical
  refine ⟨fun _ _ => hc, ?_, fun _ _ _ => rfl, ?_, fun _ _ _ _ => rfl⟩
  · intro i r hr
    simp only [nnStencil, Finset.mem_image, Finset.mem_univ, true_and] at hr ⊢
    obtain ⟨p, rfl⟩ := hr
    exact ⟨_, (flipAt_nnVec i p).symm⟩
  · intro i j r hr
    simp only [nnStencil, Finset.mem_image, Finset.mem_univ, true_and] at hr ⊢
    obtain ⟨p, rfl⟩ := hr
    exact ⟨_, (swapAt_nnVec i j p).symm⟩

/-- The nearest-neighbour stencil of weight `c₀` has viscosity `ν = c₀`. -/
theorem nnStencil_viscosity (c₀ : ℝ) : viscosityOf nnStencil (fun _ => c₀) = c₀ := by
  classical
  have hcard : nnStencil.card = 6 := by
    rw [nnStencil, Finset.card_image_of_injective _ nnVec_injective]
    simp
  have hsum : ∑ r ∈ nnStencil, (fun _ => c₀) r = 1 / (1 / (6 * c₀)) := by
    simp only [Finset.sum_const, hcard, nsmul_eq_mul]
    rcases eq_or_ne c₀ 0 with h | h
    · simp [h]
    · field_simp; norm_num
  have hℓ : ∀ r ∈ nnStencil, sqNorm r = 1 ^ 2 := by
    intro r hr
    simp only [nnStencil, Finset.mem_image, Finset.mem_univ, true_and] at hr
    obtain ⟨p, rfl⟩ := hr
    exact sqNorm_nnVec p
  rw [shell_viscosity hℓ hsum]
  rcases eq_or_ne c₀ 0 with h | h
  · simp [h]
  · field_simp

/-- The nearest-neighbour registration rate is the symbol of the lattice Laplacian,
`γ(κ) = 2 c₀ Σᵢ (1 - cos κᵢ)`. -/
theorem nnStencil_regRate (c₀ : ℝ) (κ : Disp) :
    regRate nnStencil (fun _ => c₀) κ = 2 * c₀ * ∑ i, (1 - Real.cos (κ i)) := by
  classical
  rw [regRate, nnStencil, Finset.sum_image fun x _ y _ h => nnVec_injective h,
    Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hp : phase κ (Pi.single i 1) = κ i := by simp [phase, Pi.single_apply]
  have hn : phase κ (-Pi.single i 1) = -κ i := by
    simp only [phase, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
    simpa [phase] using congrArg Neg.neg hp
  simp only [Fintype.univ_bool, Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true,
    Finset.sum_insert, Finset.sum_singleton, nnVec, ite_true, Bool.false_eq_true, ite_false, hp, hn,
    Real.cos_neg]
  ring

/-! ## The relational bath of the Galerkin whole -/

section Whole

variable {T : Truncation} {J : Type*} [Fintype J]

/-- Frequency of bath oscillator `(r, j)`: the base frequency `Ω₀ j`, the same in every channel. -/
def relFreq (R : Finset Disp) (Ω₀ : J → ℝ) : T.K → (R × J) → ℝ := fun _ q => Ω₀ q.2

/-- Coupling of mode `k` to bath oscillator `(r, j)` at lattice spacing `a`: the amplitude
`√(c(r)/(2a²)) (e^{ik·(a r)} - 1)` of the difference across displacement `a r`, times the base
coupling `d j`. Nothing here is a coupling density of `k`: the `k`-dependence is the difference. -/
def relCoupling (R : Finset Disp) (c : Disp → ℝ) (a : ℝ) (d : J → ℂ) : T.K → (R × J) → ℂ :=
  fun k q => ((Real.sqrt (c q.1 / (2 * a ^ 2)) : ℝ) : ℂ) * diffAmp (realWave k.1) (a • q.1.1) * d q.2

/-- The Galerkin whole with relational registration channels: zero resolved frequencies, the
triad advection, and for every mode one base bath per displacement. -/
def relWhole (R : Finset Disp) (c : Disp → ℝ) (a : ℝ) (Ω₀ : J → ℝ) (d : J → ℂ) :
    Whole (Coord T) (R × J) :=
  galerkinWhole T (fun _ => 0) (relFreq R Ω₀) (relCoupling R c a d)

/-- The kernel `Σⱼ |dⱼ|² e^{-iΩ₀ⱼ τ}` of the base bath, the same for every mode and channel. -/
def unitKernel (Ω₀ : J → ℝ) (d : J → ℂ) (τ : ℝ) : ℂ := ∑ j, (normSq (d j) : ℂ) * rot (Ω₀ j) τ

/-- The registration rate of mode `k` at lattice spacing `a`. -/
def relRate (R : Finset Disp) (c : Disp → ℝ) (a : ℝ) (k : T.K) : ℝ :=
  latticeRate R c a (realWave k.1)

/-- **The memory kernel of the relational whole factors.** For every mode `k`,
`Kₖ(τ) = γₐ(k) · Σⱼ |dⱼ|² e^{-iΩ₀ⱼ τ}`: the coupling density `γₐ(k)` comes out of the difference
couplings; it is not put in. -/
theorem relational_memoryKernel {R : Finset Disp} {c : Disp → ℝ} (hc : ∀ r ∈ R, 0 ≤ c r)
    (a : ℝ) (Ω₀ : J → ℝ) (d : J → ℂ) (k : T.K) (b : Fin 3) (τ : ℝ) :
    memoryKernel (relWhole (T := T) R c a Ω₀ d) (k, b) τ =
      (relRate R c a k : ℂ) * unitKernel Ω₀ d τ := by
  rw [relWhole, galerkin_memoryKernel, Fintype.sum_prod_type, relRate, latticeRate_eq, unitKernel,
    Complex.ofReal_sum, Finset.sum_mul, ← Finset.sum_coe_sort R]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hs : 0 ≤ c r / (2 * a ^ 2) := div_nonneg (hc r r.2) (by positivity)
  simp only [relCoupling, relFreq, map_mul, normSq_diffAmp, Complex.normSq_ofReal,
    Real.mul_self_sqrt hs]
  push_cast
  rcases eq_or_ne a 0 with ha | ha
  · subst ha; simp
  · field_simp

theorem kernelAction_const_mul (z : ℂ) (K g : ℝ → ℂ) (t : ℝ) :
    kernelAction (fun τ => z * K τ) g t = z * kernelAction K g t := by
  simp only [kernelAction, mul_assoc, intervalIntegral.integral_const_mul]

/-- The Gaussian band of density `γ` is `γ` times the unit band. -/
theorem continuumKernel_gaussianDensity (γ L τ : ℝ) :
    continuumKernel (gaussianDensity γ L) τ =
      (γ : ℂ) * continuumKernel (gaussianDensity 1 L) τ := by
  rw [continuumKernel, continuumKernel, ← MeasureTheory.integral_const_mul]
  congr 1
  funext Ω
  simp only [gaussianDensity]
  push_cast
  ring

/-- The memory term of the Gaussian band of width `L` and coupling density `γ(k)`. -/
def rateMemory (γ : T.K → ℝ) (L : ℝ) (u : ℝ → Coord T → ℂ) (p : Coord T) (t : ℝ) : ℂ :=
  kernelAction (continuumKernel (gaussianDensity (γ p.1) L)) (fun s => u s p) t

/-- `Viscosity.bandMemory` is the case `γ = ν|k|²`. -/
theorem bandMemory_eq_rateMemory (ν L : ℝ) (u : ℝ → Coord T → ℂ) (p : Coord T) (t : ℝ) :
    bandMemory ν L u p t = rateMemory (viscousRate ν) L u p t := rfl

theorem rateMemory_eq (γ : T.K → ℝ) (L : ℝ) (u : ℝ → Coord T → ℂ) (p : Coord T) (t : ℝ) :
    rateMemory γ L u p t = (γ p.1 : ℂ) * rateMemory (fun _ => 1) L u p t := by
  rw [rateMemory, rateMemory, funext (continuumKernel_gaussianDensity (γ p.1) L),
    kernelAction_const_mul]

/-- The Markov limit for any coupling density `γ`. -/
theorem rate_markov_limit (γ : T.K → ℝ) {u : ℝ → Coord T → ℂ}
    (hu : ∀ p, Continuous fun s => u s p) (p : Coord T) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun L => rateMemory γ L u p t) atTop (𝓝 ((γ p.1 : ℂ) * u t p)) :=
  gaussian_markov_limit _ (hu p) ht

/-- Finite base baths, indexed by a width `L` and a refinement `n`, whose kernels converge
uniformly on `[0, t]` to the kernel of the unit Gaussian band, for every `L > 0`. A hypothesis
about one scalar bath; unlike `ViscousBathFamily` it carries no dependence on the wavevector. -/
structure UnitBandFamily (t : ℝ) {J : ℕ → Type*} [∀ n, Fintype (J n)]
    (Ω₀ : ℝ → (n : ℕ) → J n → ℝ) (d : ℝ → (n : ℕ) → J n → ℂ) : Prop where
  /-- Dense-bath convergence of the base kernels. -/
  dense : ∀ L, 0 < L →
    DenseBathLimit (fun n => unitKernel (Ω₀ L n) (d L n)) (continuumKernel (gaussianDensity 1 L)) t

/-- **The relational whole has local damping at the registration rate as its iterated limit.** At
every lattice spacing `a`, the exact memory term of the relational whole converges as the base baths
become dense to the band memory of density `γₐ(k)`, and that converges as the band becomes flat to
`γₐ(k) ûₖ(t)`. -/
theorem relational_whole_markov_limit {R : Finset Disp} {c : Disp → ℝ} (hc : ∀ r ∈ R, 0 ≤ c r)
    (a : ℝ) {t : ℝ} (ht : 0 < t) {J : ℕ → Type*} [∀ n, Fintype (J n)]
    {Ω₀ : ℝ → (n : ℕ) → J n → ℝ} {d : ℝ → (n : ℕ) → J n → ℂ} (hB : UnitBandFamily t Ω₀ d)
    {u : ℝ → Coord T → ℂ} (hu : ∀ p, Continuous fun s => u s p) (k : T.K) (b : Fin 3) :
    (∀ L, 0 < L → Tendsto
      (fun n => memory (relWhole (T := T) R c a (Ω₀ L n) (d L n)) u (k, b) t) atTop
      (𝓝 (rateMemory (relRate R c a) L u (k, b) t))) ∧
    Tendsto (fun L => rateMemory (relRate R c a) L u (k, b) t) atTop
      (𝓝 ((relRate R c a k : ℂ) * u t (k, b))) := by
  refine ⟨fun L hL => ?_, rate_markov_limit _ hu _ ht⟩
  have h := ((hB.dense L hL).tendsto_kernelAction ht.le (hu (k, b))).const_mul
    (relRate R c a k : ℂ)
  rw [rateMemory_eq]
  refine h.congr fun n => ?_
  rw [memory_eq_kernelAction, funext (relational_memoryKernel hc a _ _ k b),
    kernelAction_const_mul]

/-! ## Navier–Stokes with the derived viscosity -/

/-- The mode `k = 0`, uniform motion, is not damped at any lattice spacing. -/
theorem relRate_zero_mode (R : Finset Disp) (c : Disp → ℝ) (a : ℝ) {k : T.K} (hk : k.1 = 0) :
    relRate R c a k = 0 := by
  have : realWave k.1 = 0 := by funext j; simp [realWave, hk]
  rw [relRate, this, latticeRate_zero_wave]

/-- `|γₐ(k) - ν|k|²| ≤ a² C |k|⁴` on the torus modes. -/
theorem abs_relRate_sub_le {R : Finset Disp} {c : Disp → ℝ} (h : CubicStencil R c) {a : ℝ}
    (ha : a ≠ 0) (k : T.K) :
    |relRate R c a k - viscousRate (viscosityOf R c) k| ≤
      a ^ 2 * (quarticConst R c * (waveNormSq k.1 : ℝ) ^ 2) := by
  have := abs_latticeRate_sub_le h ha (realWave k.1)
  rwa [sqNorm_realWave] at this

/-- `γₐ(k) ≤ ν|k|²`: the lattice registers no mode faster than Navier–Stokes damps it. -/
theorem relRate_le_viscousRate {R : Finset Disp} {c : Disp → ℝ} (h : CubicStencil R c) {a : ℝ}
    (ha : a ≠ 0) (k : T.K) : relRate R c a k ≤ viscousRate (viscosityOf R c) k := by
  have h1 := (regRate_sandwich h (a • realWave k.1)).2
  rw [sqNorm_smul, sqNorm_realWave] at h1
  rw [relRate, latticeRate, viscousRate, div_le_iff₀ (by positivity)]
  linarith

theorem relRate_tendsto {R : Finset Disp} {c : Disp → ℝ} (h : CubicStencil R c) (k : T.K) :
    Tendsto (fun a => relRate R c a k) (𝓝[≠] 0) (𝓝 (viscousRate (viscosityOf R c) k)) := by
  have := latticeRate_tendsto h (realWave k.1)
  rwa [sqNorm_realWave] at this

/-- **Galerkin Navier–Stokes with the derived viscosity.** The Markovian vector field
`navierQuad(û, û)ₖ - γₐ(k) ûₖ` of the relational whole tends, as `a → 0`, to the Galerkin
Navier–Stokes field with `ν = Σ_r c(r)|r|²/6`. -/
theorem relational_navier_stokes {R : Finset Disp} {c : Disp → ℝ} (h : CubicStencil R c)
    (x : Coord T → ℂ) (k : T.K) (b : Fin 3) :
    Tendsto (fun a => navierQuad T (toField T x) (toField T x) k b - (relRate R c a k : ℂ) * x (k, b))
      (𝓝[≠] 0)
      (𝓝 ((navierQuad T (toField T x) (toField T x) k +
        viscousTerm T (viscosityOf R c) (toField T x) k) b)) := by
  rw [Pi.add_apply, viscousTerm_apply, ← sub_eq_add_neg]
  have := ((Complex.continuous_ofReal.tendsto _).comp (relRate_tendsto h k)).mul_const (x (k, b))
  exact this.const_sub _

/-- **The first departure from Navier–Stokes is fourth order.** The Markovian field of the
relational whole differs from the Galerkin Navier–Stokes field by at most `a² C |k|⁴ |ûₖ|`. -/
theorem relational_departure {R : Finset Disp} {c : Disp → ℝ} (h : CubicStencil R c) {a : ℝ}
    (ha : a ≠ 0) (x : Coord T → ℂ) (k : T.K) (b : Fin 3) :
    ‖(navierQuad T (toField T x) (toField T x) k b - (relRate R c a k : ℂ) * x (k, b)) -
      (navierQuad T (toField T x) (toField T x) k +
        viscousTerm T (viscosityOf R c) (toField T x) k) b‖ ≤
      a ^ 2 * (quarticConst R c * (waveNormSq k.1 : ℝ) ^ 2) * ‖x (k, b)‖ := by
  rw [Pi.add_apply, viscousTerm_apply]
  have e : navierQuad T (toField T x) (toField T x) k b - (relRate R c a k : ℂ) * x (k, b) -
      (navierQuad T (toField T x) (toField T x) k b +
        -((viscousRate (viscosityOf R c) k : ℂ) * toField T x k b)) =
      ((viscousRate (viscosityOf R c) k - relRate R c a k : ℝ) : ℂ) * x (k, b) := by
    push_cast
    simp only [toField]
    ring
  rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  exact mul_le_mul_of_nonneg_right (abs_relRate_sub_le h ha k) (norm_nonneg _)

/-! ## Energy -/

/-- Rate `2 Σₖ γ(k) |ûₖ|²` at which damping of density `γ` removes energy. -/
def rateLoss (γ : T.K → ℝ) (x : Coord T → ℂ) : ℝ := 2 * ∑ p, γ p.1 * ‖x p‖ ^ 2

theorem viscousLoss_eq_rateLoss (ν : ℝ) (x : Coord T → ℂ) :
    viscousLoss ν x = rateLoss (viscousRate ν) x := rfl

/-- In the Markov limit the bath gains energy at the rate `rateLoss γ`. -/
theorem rate_markov_bath_gain (γ : T.K → ℝ) {u : ℝ → Coord T → ℂ}
    (hu : ∀ p, Continuous fun s => u s p) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun L => 2 * ∑ p, (conj (u t p) * rateMemory γ L u p t).re) atTop
      (𝓝 (rateLoss γ (u t))) := by
  rw [rateLoss]
  refine Tendsto.const_mul 2 (tendsto_finsetSum _ fun p _ => ?_)
  have h := ((rate_markov_limit γ hu p ht).const_mul (conj (u t p)))
  have hre := (Complex.continuous_re.tendsto _).comp h
  have e : (conj (u t p) * ((γ p.1 : ℂ) * u t p)).re = γ p.1 * ‖u t p‖ ^ 2 := by
    rw [mul_left_comm, Complex.re_ofReal_mul, mul_comm (conj _), Complex.mul_conj,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [← e]
  exact hre

/-- As `a → 0` the bath gain of the relational whole tends to the viscous loss of Navier–Stokes. -/
theorem relational_loss_tendsto {R : Finset Disp} {c : Disp → ℝ} (h : CubicStencil R c)
    (x : Coord T → ℂ) :
    Tendsto (fun a => rateLoss (relRate R c a) x) (𝓝[≠] 0)
      (𝓝 (viscousLoss (viscosityOf R c) x)) := by
  rw [viscousLoss_eq_rateLoss]
  exact (tendsto_finsetSum _ fun p _ => (relRate_tendsto h p.1).mul_const _).const_mul 2

/-- The relational whole dissipates no faster than Navier–Stokes: `rateLoss γₐ ≤ viscousLoss ν`. -/
theorem rateLoss_le_viscousLoss {R : Finset Disp} {c : Disp → ℝ} (h : CubicStencil R c) {a : ℝ}
    (ha : a ≠ 0) (x : Coord T → ℂ) :
    rateLoss (relRate R c a) x ≤ viscousLoss (viscosityOf R c) x := by
  rw [viscousLoss_eq_rateLoss, rateLoss, rateLoss]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => ?_) (by norm_num)
  exact mul_le_mul_of_nonneg_right (relRate_le_viscousRate h ha p.1) (sq_nonneg _)

/-- **Galerkin Navier–Stokes, with its viscosity derived from relational registration.** For a
cubic stencil of difference channels with weights `c(r)`, and base baths with
`UnitBandFamily`:

1. uniform motion (`k = 0`) is not damped at any lattice spacing;
2. at every spacing `a ≠ 0`, `γₐ(k) ≤ ν|k|²` and `|γₐ(k) - ν|k|²| ≤ a² C |k|⁴`, with
   `ν = Σ_r c(r)|r|²/6` and `C = Σ_r c(r)|r|⁴/24`;
3. at every spacing, the exact memory term of the relational whole converges, as the base baths
   become dense and then as the bands become flat, to `γₐ(k) ûₖ(t)`;
4. as `a → 0` the resulting vector field tends to the Galerkin Navier–Stokes field with viscosity
   `ν`, and the bath gain tends to the viscous loss. -/
theorem relational_viscosity {R : Finset Disp} {c : Disp → ℝ} (h : CubicStencil R c) {t : ℝ}
    (ht : 0 < t) {J : ℕ → Type*} [∀ n, Fintype (J n)] {Ω₀ : ℝ → (n : ℕ) → J n → ℝ}
    {d : ℝ → (n : ℕ) → J n → ℂ} (hB : UnitBandFamily t Ω₀ d) :
    -- 1. uniform motion is not registered
    (∀ a (k : T.K), k.1 = 0 → relRate R c a k = 0) ∧
    -- 2. the k² law and its fourth-order departure
    (∀ a, a ≠ 0 → ∀ k : T.K, relRate R c a k ≤ viscousRate (viscosityOf R c) k ∧
      |relRate R c a k - viscousRate (viscosityOf R c) k| ≤
        a ^ 2 * (quarticConst R c * (waveNormSq k.1 : ℝ) ^ 2)) ∧
    -- 3. the Markov limit of the exact memory at every spacing
    (∀ a (v : ℝ → Coord T → ℂ), (∀ p, Continuous fun s => v s p) → ∀ k b,
      (∀ L, 0 < L → Tendsto
        (fun n => memory (relWhole (T := T) R c a (Ω₀ L n) (d L n)) v (k, b) t) atTop
        (𝓝 (rateMemory (relRate R c a) L v (k, b) t))) ∧
      Tendsto (fun L => rateMemory (relRate R c a) L v (k, b) t) atTop
        (𝓝 ((relRate R c a k : ℂ) * v t (k, b)))) ∧
    -- 4. Navier–Stokes and its energy bookkeeping in the scaling limit
    (∀ (x : Coord T → ℂ) k b,
      Tendsto (fun a => navierQuad T (toField T x) (toField T x) k b -
          (relRate R c a k : ℂ) * x (k, b)) (𝓝[≠] 0)
        (𝓝 ((navierQuad T (toField T x) (toField T x) k +
          viscousTerm T (viscosityOf R c) (toField T x) k) b))) ∧
    (∀ x : Coord T → ℂ, Tendsto (fun a => rateLoss (relRate R c a) x) (𝓝[≠] 0)
      (𝓝 (viscousLoss (viscosityOf R c) x))) :=
  ⟨fun a _ hk => relRate_zero_mode R c a hk,
    fun _ ha k => ⟨relRate_le_viscousRate h ha k, abs_relRate_sub_le h ha k⟩,
    fun a _ hv k b => relational_whole_markov_limit h.nonneg a ht hB hv k b,
    fun x k b => relational_navier_stokes h x k b,
    fun x => relational_loss_tendsto h x⟩

end Whole

/-! ## A viscosity floor under ballistic registration -/

/-- **Ballistic registration** (a hypothesis): the registration length `ℓ` is covered at speed
`v ≥ 0` in the registration time `τ > 0`. -/
structure BallisticRegistration (ℓ τ v : ℝ) : Prop where
  /-- The registration time is positive. -/
  time_pos : 0 < τ
  /-- The speed is nonnegative. -/
  speed_nonneg : 0 ≤ v
  /-- `ℓ = v τ`. -/
  ballistic : ℓ = v * τ

theorem BallisticRegistration.viscosity_eq {ℓ τ v : ℝ} (h : BallisticRegistration ℓ τ v) :
    ℓ ^ 2 / (6 * τ) = v ^ 2 * τ / 6 ∧ ℓ ^ 2 / (6 * τ) = v * ℓ / 6 := by
  have hτ := h.time_pos.ne'
  rw [h.ballistic]
  constructor <;> field_simp

/-- **Planckian floor.** With ballistic registration at the thermal speed `v² = k_B T / m` and a
registration time no shorter than the thermal time `ħ/(k_B T)`, `ν = ℓ²/(6τ) ≥ ħ/(6m)`. -/
theorem planckian_floor {ℓ τ v ħ kT m : ℝ} (h : BallisticRegistration ℓ τ v) (hm : 0 < m)
    (hkT : 0 < kT) (hv : v ^ 2 = kT / m) (hτ : ħ / kT ≤ τ) : ħ / (6 * m) ≤ ℓ ^ 2 / (6 * τ) := by
  rw [h.viscosity_eq.1, hv]
  have : kT / m * (ħ / kT) ≤ kT / m * τ := mul_le_mul_of_nonneg_left hτ (by positivity)
  have e : kT / m * (ħ / kT) = ħ / m := by field_simp
  rw [e] at this
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  rw [div_le_iff₀ hm] at this
  nlinarith

/-- **de Broglie floor.** With ballistic registration at the thermal speed `v = √(k_B T / m)` over a
length no shorter than the thermal de Broglie length `ħ √(2π/(m k_B T))`,
`ν = ℓ²/(6τ) ≥ √(2π) ħ/(6m)`. -/
theorem de_broglie_floor {ℓ τ v ħ kT m : ℝ} (h : BallisticRegistration ℓ τ v) (hm : 0 < m)
    (hkT : 0 < kT) (hv : v = Real.sqrt (kT / m))
    (hℓ : ħ * Real.sqrt (2 * Real.pi / (m * kT)) ≤ ℓ) :
    Real.sqrt (2 * Real.pi) * ħ / (6 * m) ≤ ℓ ^ 2 / (6 * τ) := by
  rw [h.viscosity_eq.2]
  have hvl : v * (ħ * Real.sqrt (2 * Real.pi / (m * kT))) = Real.sqrt (2 * Real.pi) * ħ / m := by
    rw [hv, mul_left_comm, ← Real.sqrt_mul (by positivity)]
    have e : kT / m * (2 * Real.pi / (m * kT)) = (2 * Real.pi) / m ^ 2 := by field_simp
    rw [e, Real.sqrt_div' _ (sq_nonneg m), Real.sqrt_sq hm.le]
    ring
  have := mul_le_mul_of_nonneg_left hℓ h.speed_nonneg
  rw [hvl] at this
  have e6 : Real.sqrt (2 * Real.pi) * ħ / (6 * m) = (Real.sqrt (2 * Real.pi) * ħ / m) / 6 := by
    field_simp
  rw [e6]
  linarith

/-- **No floor from the two bounds alone.** A registration time no shorter than `t₀ > 0` and a
length no shorter than any `λ` do not bound `ν = ℓ²/(6τ)` below: `ν` falls as `τ` grows. -/
theorem no_floor_without_ballistic {t₀ lam ε : ℝ} (ht₀ : 0 < t₀) (hε : 0 < ε) :
    ∃ ℓ τ : ℝ, lam ≤ ℓ ∧ t₀ ≤ τ ∧ ℓ ^ 2 / (6 * τ) < ε := by
  refine ⟨lam, t₀ + lam ^ 2 / ε + 1, le_rfl, by have := div_nonneg (sq_nonneg lam) hε.le; linarith,
    ?_⟩
  have hτ : 0 < t₀ + lam ^ 2 / ε + 1 := by have := div_nonneg (sq_nonneg lam) hε.le; linarith
  rw [div_lt_iff₀ (by positivity)]
  have e : ε * (6 * (t₀ + lam ^ 2 / ε + 1)) = 6 * ε * t₀ + 6 * lam ^ 2 + 6 * ε := by
    field_simp
  rw [e]
  nlinarith [sq_nonneg lam, mul_pos hε ht₀]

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

#print axioms nnStencil_cubic
#print axioms nnStencil_viscosity
#print axioms nnStencil_regRate
#print axioms relational_memoryKernel
#print axioms continuumKernel_gaussianDensity
#print axioms rateMemory_eq
#print axioms rate_markov_limit
#print axioms relational_whole_markov_limit
#print axioms relRate_zero_mode
#print axioms abs_relRate_sub_le
#print axioms relRate_le_viscousRate
#print axioms relRate_tendsto
#print axioms relational_navier_stokes
#print axioms relational_departure
#print axioms rate_markov_bath_gain
#print axioms relational_loss_tendsto
#print axioms rateLoss_le_viscousLoss
#print axioms relational_viscosity
#print axioms BallisticRegistration.viscosity_eq
#print axioms planckian_floor
#print axioms de_broglie_floor
#print axioms no_floor_without_ballistic

end Unification.OscillatorNavierStokes
