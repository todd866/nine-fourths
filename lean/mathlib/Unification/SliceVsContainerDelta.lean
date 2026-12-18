import Unification.Cosmology
import Unification.FeedbackBound
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Cosmological Delta: Container vs. Slice Mathematical Comparisons

This module proves three groups of mathematical results — conditional FLRW identities, finite
matrix inequalities, and finite probability-distribution bounds — motivated by and interpreted as
contrasting two physical pictures (neither an infinite-dimensional whole nor causal spacetime
geometry is formalized directly here):

* **Model A (Container — interpretation):** 4D spacetime *contains* high-dimensional dynamics inside
  ordinary 4D fields (local `T_{μν}`, autonomous 4D updates, causal-diamond common-cause locality).
* **Model B (Slice — interpretation):** an infinite-dimensional whole is *sliced/measured* in 4D
  spacetime (horizon registration, unread degrees of freedom coupled to 4D observables, shared
  latent correlations beyond a finite common past).

## Three Proved Comparisons

1. **Part 1 — Conditional Horizon Irreversibility Trilemma & Budget-Ratio Limit:**
   * `noneq_registration_iff_modified_raychaudhuri`: Assuming temperature matching
     `reg.kT = (apparentBath U t).kT`, non-equilibrium apparent-horizon Landauer registration with
     irreversible bit production `σ_irr` (`minHeat(N_A') = Q_flux + minHeat(σ_irr)`) holds **iff**
     the Raychaudhuri equation acquires the exact dimensionless drag `-(H / 2) * (σ_irr / N_A)`.
   * `horizon_irreversibility_trilemma_identity` and `horizon_trilemma_no_go`: Under temperature
     matching and the assumed non-equilibrium registration balance, combining with the time
     derivative of `Λ_eff = (3/c²)(H² - (8πG/3)ρ)` yields the exact trilemma:
     `Λ_eff' + (8πG/c²) * continuityLeak = -(3 H² / c²) * (σ_irr / N_A)`.
     When `σ_irr > 0`, 4D matter continuity (`continuityLeak = 0`) and a static cosmological
     constant (`Λ_eff' = 0`) cannot both hold.
   * `conserved_matter_forces_thawing_lambda` & `thawing_eos_exact_and_ge_neg_one`:
     Under temperature matching, the assumed registration balance, conserved 4D matter
     (`continuityLeak = 0`), and `σ_irr ≥ 0`, we get `Λ_eff' ≤ 0` (`< 0` if `σ_irr > 0`);
     assuming additionally `Λ_eff > 0`, the effective dark-energy equation of state obeys
     `w_DE = -1 + (σ_irr / (H N_A)) / (3 Ω_Λ) ≥ -1` (strictly `> -1` if `σ_irr > 0`),
     ruling out phantom values (`w_DE < -1`) under those premises.
   * `fixed_lambda_forces_4d_energy_leak`: Under temperature matching, the assumed registration
     balance, `Λ_eff' = 0`, and `σ_irr > 0`, we have `continuityLeak < 0` (interpreted as 4D
     matter-energy draining into unread degrees of freedom; the negative residual alone establishes
     no destination).
   * `ckn_bulk_to_horizon_vanishes`: For the two defined budget functions
     `cknBulkEntropy C ℓP r = C (r / ℓP)^(3/2)` (motivated by Cohen–Kaplan–Nelson 1999) and
     `horizonAreaBits ℓP r = π r² / (ℓP² ln 2)` (`ℓP > 0`), their ratio equals
     `(C ln 2 / π) (r / ℓP)^(-1/2)` for `r > 0` and vanishes as `r → ∞`. (Any implication for
     dimensionless horizon rates `σ_irr / (H N_A)` would require an additional rate-to-budget
     premise.)

2. **Part 2 — Traceless WEC Sign Inequality vs. Schur-Complement Softening & Linear Non-Closure:**
   * `green_wald_container_decelerates`: Any traceless weak-energy-condition fluid
     (`p_eff = ρ_eff / 3`, `ρ_eff ≥ 0`, `G > 0`) satisfies `ρ_eff + 3 p_eff = 2 ρ_eff ≥ 0` and
     nonpositive acceleration contribution `-(4πG/3)(ρ_eff + 3 p_eff) ≤ 0` (equal to `0` at
     `ρ_eff = 0`, and strictly negative `< 0` when `ρ_eff > 0`).
   * `schur_complement_softening` & `schur_complement_strict_softening`: For finite real matrices,
     eliminating a positive-definite block `M_YY` via the Schur complement
     `M_XX - M_XY M_YY⁻¹ M_XYᵀ` produces a nonpositive quadratic-form shift, strictly negative on
     every vector `x` with `M_XYᵀ x ≠ 0`.
   * `slice_vs_container_sign_split`: Under `ρ_eff > 0` and `M_XYᵀ x ≠ 0`, juxtaposes opposite
     signs (`sliceShift < 0` and `0 < ρ_eff + 3 p_eff`).
   * `coupled_slice_fails_autonomous_closure`: Any nonzero linear coupling matrix `A_XY ≠ 0` rules
     out an autonomous update law `f(x)` depending on `x` alone (interpreted as non-closure of
     4D slice coordinates).

3. **Part 3 — Finite Conditionally Independent Mixture Ceiling vs. Copied-Bits Mutual Information:**
   * `commonCause_zero_overlap_info_zero` & `commonCause_info_le_log_card`: Modeling two causally
     separated patches mediated by a common past as a finite conditionally independent mixture
     `commonCauseJoint pΛ q₁ q₂` over a finite nonempty latent space `Λ`, the Markov
     data-processing bound gives `I(P₁; P₂) ≤ S(Λ) ≤ log |Λ|`, and `= 0` when "no overlap" is
     modeled by a singleton latent space (`[Subsingleton Λ] [Nonempty Λ]`, i.e., `|Λ| = 1`, never
     empty).
   * `shared_whole_beats_container_diamond`: The copied-bits distribution on `r ≥ 1` uniform bits
     (interpreted as a shared-whole slice) has `I(P₁; P₂) = r log 2 > 0`, strictly exceeding the
     `commonCauseJoint` bound whenever `|Λ| < 2^r` (in particular for singleton `Λ`).
-/

namespace Unification.SliceVsContainerDelta

open Filter Set Topology Matrix
open scoped Topology BigOperators

noncomputable section

/-! ### Part 1: Cosmological Horizon Irreversibility Trilemma & CKN Separation -/

/-- A differentiable FLRW expansion and matter-density history without assuming
    4D energy conservation (`continuityLeak = 0`) a priori. -/
structure DiffFLRW (pc : BlackHole.PhysicalConstants) extends Cosmology.FLRWHistory pc where
  /-- Time derivative `ρ'(t)` of the comoving mass-density `ρ(t)`. -/
  ρ' : ℝ → ℝ
  /-- Differentiability of `ρ` with derivative `ρ'(t)` at every `t : ℝ`. -/
  hρ_deriv : ∀ t : ℝ, HasDerivAt ρ (ρ' t) t

/-- Effective cosmological constant `Λ_eff(t) = (3 / c²)(H(t)² - (8πG/3) ρ(t))`. -/
def effectiveLambda {pc : BlackHole.PhysicalConstants} (U : DiffFLRW pc) (t : ℝ) : ℝ :=
  (3 / pc.c ^ 2) * ((U.H t) ^ 2 - (8 * Real.pi * pc.G / 3) * U.ρ t)

/-- 4D matter-energy continuity residual `ρ'(t) + 3 H(t) (ρ(t) + p(t) / c²)`. -/
def continuityLeak {pc : BlackHole.PhysicalConstants} (U : DiffFLRW pc) (t : ℝ) : ℝ :=
  U.ρ' t + 3 * U.H t * (U.ρ t + U.p t / pc.c ^ 2)

/-- Effective dark-energy density fraction `Ω_Λ(t) = Λ_eff(t) c² / (3 H(t)²)`. -/
def omegaLambda {pc : BlackHole.PhysicalConstants} (U : DiffFLRW pc) (t : ℝ) : ℝ :=
  effectiveLambda U t * pc.c ^ 2 / (3 * (U.H t) ^ 2)

/-- Effective dark-energy equation-of-state parameter
    `w_DE(t) = -1 - Λ_eff'(t) / (3 H(t) Λ_eff(t))` from `ρ_Λ' + 3 H (1 + w_DE) ρ_Λ = 0`. -/
def effectiveDarkEnergyEOS {pc : BlackHole.PhysicalConstants} (U : DiffFLRW pc) (t : ℝ) : ℝ :=
  -1 - deriv (effectiveLambda U) t / (3 * U.H t * effectiveLambda U t)

theorem apparentBits_pos {pc : BlackHole.PhysicalConstants}
    (U : Cosmology.FLRWHistory pc) (t : ℝ) : 0 < Cosmology.apparentBits U t := by
  rw [Cosmology.apparentBits_eq]
  have hc := pc.hc
  have hG := pc.hG
  have hħ := pc.hħ
  have hH := U.hH_pos t
  have hpi := Real.pi_pos
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  positivity

/-- **Non-equilibrium apparent-horizon Landauer balance is equivalent to modified Raychaudhuri.**
    Including irreversible horizon entropy production `σ_irr` (in bits/time) shifts `H'(t)` by
    `-(H(t) / 2) * (σ_irr / N_A(t))`. -/
theorem noneq_registration_iff_modified_raychaudhuri {Cell : Type*}
    {pc : BlackHole.PhysicalConstants} (U : Cosmology.FLRWHistory pc) (t : ℝ)
    (reg : Registration.Registrar Cell)
    (hTemp : reg.kT = (Cosmology.apparentBath U t).kT)
    (σ_irr : ℝ) :
    reg.minHeat (deriv (Cosmology.apparentBits U) t) =
        Cosmology.apparentHeatFlux U t + reg.minHeat σ_irr ↔
      U.H' t = -4 * Real.pi * pc.G * (U.ρ t + U.p t / pc.c ^ 2) -
        (U.H t / 2) * (σ_irr / Cosmology.apparentBits U t) := by
  rw [Cosmology.apparent_registration_heat_rate_eq U t reg hTemp, Cosmology.apparentHeatFlux_eq]
  unfold Registration.Registrar.minHeat
  rw [hTemp]
  dsimp only [Cosmology.apparentBath, Landauer.ThermalBath.kT, Cosmology.apparentTemp]
  rw [Cosmology.apparentBits_eq]
  have hK : 0 < pc.c ^ 5 / (pc.G * (U.H t) ^ 2) := by
    have hc := pc.hc; have hG := pc.hG; have hH := U.hH_pos t; positivity
  have hc : pc.c ≠ 0 := pc.hc.ne'
  have hG : pc.G ≠ 0 := pc.hG.ne'
  have hħ : pc.ħ ≠ 0 := pc.hħ.ne'
  have hkB : pc.kB ≠ 0 := pc.hkB.ne'
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hH : U.H t ≠ 0 := (U.hH_pos t).ne'
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have h_irr :
      σ_irr * (pc.kB * (pc.ħ * U.H t / (2 * Real.pi * pc.kB)) * Real.log 2) =
        (pc.c ^ 5 / (pc.G * (U.H t) ^ 2)) *
          ((U.H t / 2) * (σ_irr / (Real.pi * pc.c ^ 5 / (pc.G * pc.ħ * (U.H t) ^ 2 * Real.log 2)))) := by
    field_simp [hc, hG, hħ, hkB, hpi, hH, hlog]
  have h_lhs :
      -pc.c ^ 5 * U.H' t / (pc.G * (U.H t) ^ 2) =
        (pc.c ^ 5 / (pc.G * (U.H t) ^ 2)) * (-U.H' t) := by
    ring
  have h_flux :
      4 * Real.pi * pc.c ^ 5 * (U.ρ t + U.p t / pc.c ^ 2) / (U.H t) ^ 2 =
        (pc.c ^ 5 / (pc.G * (U.H t) ^ 2)) * (4 * Real.pi * pc.G * (U.ρ t + U.p t / pc.c ^ 2)) := by
    field_simp [hG, hH]
  rw [h_lhs, h_flux, h_irr, ← mul_add, mul_right_inj' hK.ne']
  constructor <;> intro h <;> linarith

/-- Exact derivative of `effectiveLambda U` under non-equilibrium apparent-horizon balance. -/
theorem hasDerivAt_effectiveLambda_of_noneq {Cell : Type*}
    {pc : BlackHole.PhysicalConstants} (U : DiffFLRW pc)
    (reg : Registration.Registrar Cell)
    (hTemp : reg.kT = (Cosmology.apparentBath U.toFLRWHistory t).kT)
    (σ_irr : ℝ)
    (hBalance : reg.minHeat (deriv (Cosmology.apparentBits U.toFLRWHistory) t) =
      Cosmology.apparentHeatFlux U.toFLRWHistory t + reg.minHeat σ_irr) :
    HasDerivAt (effectiveLambda U)
      (-(8 * Real.pi * pc.G / pc.c ^ 2) * continuityLeak U t -
        (3 * (U.H t) ^ 2 / pc.c ^ 2) * (σ_irr / Cosmology.apparentBits U.toFLRWHistory t)) t := by
  have hRay :=
    (noneq_registration_iff_modified_raychaudhuri U.toFLRWHistory t reg hTemp σ_irr).mp hBalance
  have hHsq : HasDerivAt (fun s : ℝ => (U.H s) ^ 2) (2 * U.H t * U.H' t) t := by
    convert (U.hH_deriv t).pow 2 using 1
    ring
  have hρ := (U.hρ_deriv t).const_mul (8 * Real.pi * pc.G / 3)
  have hdiff := (hHsq.sub hρ).const_mul (3 / pc.c ^ 2)
  have heq :
      (3 / pc.c ^ 2) * (2 * U.H t * U.H' t - (8 * Real.pi * pc.G / 3) * U.ρ' t) =
        -(8 * Real.pi * pc.G / pc.c ^ 2) * continuityLeak U t -
          (3 * (U.H t) ^ 2 / pc.c ^ 2) * (σ_irr / Cosmology.apparentBits U.toFLRWHistory t) := by
    unfold continuityLeak
    rw [hRay]
    have hc : pc.c ≠ 0 := pc.hc.ne'
    field_simp [hc]
    ring
  rw [heq] at hdiff
  exact hdiff

/-- **Horizon Irreversibility Trilemma Identity:**
    `Λ_eff'(t) + (8πG/c²) * continuityLeak(t) = -(3 H(t)² / c²) * (σ_irr / N_A(t))`. -/
theorem horizon_irreversibility_trilemma_identity {Cell : Type*}
    {pc : BlackHole.PhysicalConstants} (U : DiffFLRW pc) (t : ℝ)
    (reg : Registration.Registrar Cell)
    (hTemp : reg.kT = (Cosmology.apparentBath U.toFLRWHistory t).kT)
    (σ_irr : ℝ)
    (hBalance : reg.minHeat (deriv (Cosmology.apparentBits U.toFLRWHistory) t) =
      Cosmology.apparentHeatFlux U.toFLRWHistory t + reg.minHeat σ_irr) :
    deriv (effectiveLambda U) t + (8 * Real.pi * pc.G / pc.c ^ 2) * continuityLeak U t =
      -(3 * (U.H t) ^ 2 / pc.c ^ 2) * (σ_irr / Cosmology.apparentBits U.toFLRWHistory t) := by
  rw [(hasDerivAt_effectiveLambda_of_noneq U reg hTemp σ_irr hBalance).deriv]
  ring

/-- **Trilemma No-Go Theorem:** Under temperature matching `hTemp`, the assumed registration
    balance `hBalance`, and strictly positive irreversible horizon bit production (`0 < σ_irr`),
    4D matter continuity (`continuityLeak = 0`) and a static cosmological constant
    (`deriv (effectiveLambda U) t = 0`) cannot both hold. -/
theorem horizon_trilemma_no_go {Cell : Type*}
    {pc : BlackHole.PhysicalConstants} (U : DiffFLRW pc) (t : ℝ)
    (reg : Registration.Registrar Cell)
    (hTemp : reg.kT = (Cosmology.apparentBath U.toFLRWHistory t).kT)
    {σ_irr : ℝ} (hσ : 0 < σ_irr)
    (hBalance : reg.minHeat (deriv (Cosmology.apparentBits U.toFLRWHistory) t) =
      Cosmology.apparentHeatFlux U.toFLRWHistory t + reg.minHeat σ_irr) :
    ¬ (continuityLeak U t = 0 ∧ deriv (effectiveLambda U) t = 0) := by
  rintro ⟨hcont, hlam⟩
  have hid := horizon_irreversibility_trilemma_identity U t reg hTemp σ_irr hBalance
  rw [hcont, hlam, mul_zero, add_zero] at hid
  have hc := pc.hc
  have hH := U.hH_pos t
  have hbits := apparentBits_pos U.toFLRWHistory t
  have hpos : 0 < (3 * (U.H t) ^ 2 / pc.c ^ 2) * (σ_irr / Cosmology.apparentBits U.toFLRWHistory t) := by
    positivity
  linarith

/-- Under temperature matching `hTemp`, the assumed registration balance `hBalance`, conserved
    4D matter-energy (`continuityLeak = 0`), and `0 ≤ σ_irr`, `Λ_eff` cannot increase
    (`deriv (effectiveLambda U) t ≤ 0`, and strictly `< 0` if `0 < σ_irr`).
    *(Terminology note: "thawing" in the theorem name refers only to non-increasing `Λ_eff` /
    non-phantom `w_DE ≥ -1`; constant `ε` yields strictly decreasing `matterSliceEOS`
    (`StrictAntiOn`) in Part 1C, whereas positive CPL slope requires growing `ε(t)` in
    `dynamic_slice_cpl_slope_and_mirage_exact`.)* -/
theorem conserved_matter_forces_thawing_lambda {Cell : Type*}
    {pc : BlackHole.PhysicalConstants} (U : DiffFLRW pc) (t : ℝ)
    (reg : Registration.Registrar Cell)
    (hTemp : reg.kT = (Cosmology.apparentBath U.toFLRWHistory t).kT)
    {σ_irr : ℝ} (hσ : 0 ≤ σ_irr)
    (hBalance : reg.minHeat (deriv (Cosmology.apparentBits U.toFLRWHistory) t) =
      Cosmology.apparentHeatFlux U.toFLRWHistory t + reg.minHeat σ_irr)
    (hcont : continuityLeak U t = 0) :
    deriv (effectiveLambda U) t ≤ 0 ∧ (0 < σ_irr → deriv (effectiveLambda U) t < 0) := by
  have hid := horizon_irreversibility_trilemma_identity U t reg hTemp σ_irr hBalance
  rw [hcont, mul_zero, add_zero] at hid
  have hc := pc.hc
  have hH := U.hH_pos t
  have hbits := apparentBits_pos U.toFLRWHistory t
  refine ⟨?_, fun hpos => ?_⟩
  · rw [hid]
    have hnonneg : 0 ≤ (3 * (U.H t) ^ 2 / pc.c ^ 2) * (σ_irr / Cosmology.apparentBits U.toFLRWHistory t) := by
      positivity
    linarith
  · rw [hid]
    have hpos_term : 0 < (3 * (U.H t) ^ 2 / pc.c ^ 2) * (σ_irr / Cosmology.apparentBits U.toFLRWHistory t) := by
      positivity
    linarith

/-- **Non-Phantom Dark Energy EOS Theorem (`w_DE ≥ -1`):** Under temperature matching `hTemp`,
    the assumed registration balance `hBalance`, `0 ≤ σ_irr`, conserved 4D matter
    (`continuityLeak = 0`), and `0 < Λ_eff`, we have
    `w_DE = -1 + (σ_irr / (H N_A)) / (3 Ω_Λ) ≥ -1` (strictly `> -1` for `0 < σ_irr`),
    forbidding phantom values (`w_DE < -1`) under these premises.
    *(Audit terminology note: this proves non-phantom `w_DE ≥ -1`, not thawing `dw/da > 0`.)* -/
theorem thawing_eos_exact_and_ge_neg_one {Cell : Type*}
    {pc : BlackHole.PhysicalConstants} (U : DiffFLRW pc) (t : ℝ)
    (reg : Registration.Registrar Cell)
    (hTemp : reg.kT = (Cosmology.apparentBath U.toFLRWHistory t).kT)
    {σ_irr : ℝ} (hσ : 0 ≤ σ_irr)
    (hBalance : reg.minHeat (deriv (Cosmology.apparentBits U.toFLRWHistory) t) =
      Cosmology.apparentHeatFlux U.toFLRWHistory t + reg.minHeat σ_irr)
    (hcont : continuityLeak U t = 0)
    (hLam : 0 < effectiveLambda U t) :
    effectiveDarkEnergyEOS U t =
      -1 + (σ_irr / (U.H t * Cosmology.apparentBits U.toFLRWHistory t)) / (3 * omegaLambda U t) ∧
    -1 ≤ effectiveDarkEnergyEOS U t ∧
    (0 < σ_irr → -1 < effectiveDarkEnergyEOS U t) := by
  have hid := horizon_irreversibility_trilemma_identity U t reg hTemp σ_irr hBalance
  rw [hcont, mul_zero, add_zero] at hid
  have hc : pc.c ≠ 0 := pc.hc.ne'
  have hH : U.H t ≠ 0 := (U.hH_pos t).ne'
  have hbits : Cosmology.apparentBits U.toFLRWHistory t ≠ 0 := (apparentBits_pos U.toFLRWHistory t).ne'
  have hL : effectiveLambda U t ≠ 0 := hLam.ne'
  have heos :
      effectiveDarkEnergyEOS U t =
        -1 + (σ_irr / (U.H t * Cosmology.apparentBits U.toFLRWHistory t)) / (3 * omegaLambda U t) := by
    unfold effectiveDarkEnergyEOS omegaLambda
    rw [hid]
    field_simp [hc, hH, hbits, hL]
    ring
  have hH_pos := U.hH_pos t
  have hbits_pos := apparentBits_pos U.toFLRWHistory t
  have hOm_pos : 0 < omegaLambda U t := by
    unfold omegaLambda
    have hc_pos := pc.hc
    positivity
  refine ⟨heos, ?_, fun hpos => ?_⟩
  · rw [heos]
    have hterm : 0 ≤ (σ_irr / (U.H t * Cosmology.apparentBits U.toFLRWHistory t)) / (3 * omegaLambda U t) := by
      positivity
    linarith
  · rw [heos]
    have hterm : 0 < (σ_irr / (U.H t * Cosmology.apparentBits U.toFLRWHistory t)) / (3 * omegaLambda U t) := by
      positivity
    linarith

/-- **Negative Continuity Residual Dual:** Under temperature matching `hTemp`, the assumed
    registration balance `hBalance`, `0 < σ_irr`, and constant `Λ_eff`
    (`deriv (effectiveLambda U) t = 0`), the 4D continuity residual is strictly negative
    (`continuityLeak U t < 0`; interpreted as 4D energy leakage into unread degrees of freedom,
    though the identity itself establishes no destination for the residual). -/
theorem fixed_lambda_forces_4d_energy_leak {Cell : Type*}
    {pc : BlackHole.PhysicalConstants} (U : DiffFLRW pc) (t : ℝ)
    (reg : Registration.Registrar Cell)
    (hTemp : reg.kT = (Cosmology.apparentBath U.toFLRWHistory t).kT)
    {σ_irr : ℝ} (hσ : 0 < σ_irr)
    (hBalance : reg.minHeat (deriv (Cosmology.apparentBits U.toFLRWHistory) t) =
      Cosmology.apparentHeatFlux U.toFLRWHistory t + reg.minHeat σ_irr)
    (hlam : deriv (effectiveLambda U) t = 0) :
    continuityLeak U t < 0 := by
  have hid := horizon_irreversibility_trilemma_identity U t reg hTemp σ_irr hBalance
  rw [hlam, zero_add] at hid
  have hc := pc.hc
  have hG := pc.hG
  have hH := U.hH_pos t
  have hbits := apparentBits_pos U.toFLRWHistory t
  have hpi := Real.pi_pos
  have hcoeff : 0 < 8 * Real.pi * pc.G / pc.c ^ 2 := by positivity
  have hrhs : 0 < (3 * (U.H t) ^ 2 / pc.c ^ 2) * (σ_irr / Cosmology.apparentBits U.toFLRWHistory t) := by
    positivity
  nlinarith

/-- Defined bulk entropy scaling function `S_CKN(r) = C * (r / ℓP)^(3/2)` (motivated by
    Cohen–Kaplan–Nelson 1999; stipulated here rather than derived from quantum field theory). -/
def cknBulkEntropy (C ℓP r : ℝ) : ℝ :=
  C * (r / ℓP) ^ ((3 : ℝ) / 2)

/-- Defined horizon area bit budget function at radius `r`: `N_A(r) = π r² / (ℓP² ln 2)`. -/
def horizonAreaBits (ℓP r : ℝ) : ℝ :=
  Real.pi * r ^ 2 / (ℓP ^ 2 * Real.log 2)

/-- **Ratio Limit of `cknBulkEntropy` to `horizonAreaBits`:** For `ℓP > 0`, the ratio of the two
    defined budget functions equals `(C ln 2 / π) * (r / ℓP)^(-1/2)` for every `r > 0` and vanishes
    as `r → ∞`. *(Scope note: proves only the asymptotic ratio of these two defined functions; it
    does not derive the CKN bound from field theory or bound `σ_irr / (H N_A)` without an extra
    rate-to-budget premise.)* -/
theorem ckn_bulk_to_horizon_vanishes (C ℓP : ℝ) (hℓP : 0 < ℓP) :
    (∀ r : ℝ, 0 < r →
      cknBulkEntropy C ℓP r / horizonAreaBits ℓP r =
        (C * Real.log 2 / Real.pi) * (r / ℓP) ^ (-(1 : ℝ) / 2)) ∧
    Tendsto (fun r : ℝ => cknBulkEntropy C ℓP r / horizonAreaBits ℓP r) atTop (𝓝 0) := by
  have hratio : ∀ r : ℝ, 0 < r →
      cknBulkEntropy C ℓP r / horizonAreaBits ℓP r =
        (C * Real.log 2 / Real.pi) * (r / ℓP) ^ (-(1 : ℝ) / 2) := by
    intro r hr
    unfold cknBulkEntropy horizonAreaBits
    have hx_pos : 0 < r / ℓP := div_pos hr hℓP
    have hlog_ne : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hr2 : r ^ 2 / ℓP ^ 2 = (r / ℓP) ^ (2 : ℝ) := by
      have h1 : (r / ℓP) ^ (2 : ℝ) = (r / ℓP) ^ (2 : ℕ) := by norm_cast
      rw [h1, div_pow]
    have hrpow : (r / ℓP) ^ ((3 : ℝ) / 2) / (r / ℓP) ^ (2 : ℝ) = (r / ℓP) ^ (-(1 : ℝ) / 2) := by
      rw [← Real.rpow_sub hx_pos]
      norm_num
    calc
      C * (r / ℓP) ^ ((3 : ℝ) / 2) / (Real.pi * r ^ 2 / (ℓP ^ 2 * Real.log 2))
          = (C * Real.log 2 / Real.pi) * ((r / ℓP) ^ ((3 : ℝ) / 2) / (r ^ 2 / ℓP ^ 2)) := by
            field_simp [hpi_ne, hlog_ne, hℓP.ne', hr.ne']
      _ = (C * Real.log 2 / Real.pi) * (r / ℓP) ^ (-(1 : ℝ) / 2) := by
            rw [hr2, hrpow]
  refine ⟨hratio, ?_⟩
  have ht_div : Tendsto (fun r : ℝ => r / ℓP) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => ⟨b * ℓP, fun r hr => by
      rwa [le_div_iff₀ hℓP]⟩
  have ht_rpow0 : Tendsto (fun r : ℝ => (r / ℓP) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp ht_div
  have ht_rpow : Tendsto (fun r : ℝ => (r / ℓP) ^ (-(1 : ℝ) / 2)) atTop (𝓝 0) := by
    refine ht_rpow0.congr fun r => ?_
    congr 1
    norm_num
  have ht_mul : Tendsto (fun r : ℝ => (C * Real.log 2 / Real.pi) * (r / ℓP) ^ (-(1 : ℝ) / 2)) atTop (𝓝 0) := by
    simpa [mul_zero] using ht_rpow.const_mul (C * Real.log 2 / Real.pi)
  exact ht_mul.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun r hr => (hratio r hr).symm)

/-! ### Part 2: Green–Wald Container Deceleration vs. Schur-Complement Slice Softening & Non-Closure -/

/-- **Traceless WEC Container Sign Inequality (motivated by Green–Wald 2011):** Any traceless
    weak-energy-condition fluid (`p_eff = ρ_eff / 3`, `0 ≤ ρ_eff`, `G > 0`) has
    `ρ_eff + 3 p_eff = 2 ρ_eff ≥ 0` and nonpositive prefactor `-(4πG/3)(ρ_eff + 3 p_eff) ≤ 0`
    (equal to `0` at `ρ_eff = 0`, and strictly negative `< 0` when `0 < ρ_eff`). *(Scope note:
    algebraic sign identity only; does not formalize the Burnett / Green–Wald high-frequency GR
    limit.)* -/
theorem green_wald_container_decelerates {G ρ_eff p_eff : ℝ}
    (hG : 0 < G) (hρ : 0 ≤ ρ_eff) (htrace : p_eff = ρ_eff / 3) :
    ρ_eff + 3 * p_eff = 2 * ρ_eff ∧
    0 ≤ ρ_eff + 3 * p_eff ∧
    -(4 * Real.pi * G / 3) * (ρ_eff + 3 * p_eff) ≤ 0 ∧
    (0 < ρ_eff → -(4 * Real.pi * G / 3) * (ρ_eff + 3 * p_eff) < 0) := by
  have hsum : ρ_eff + 3 * p_eff = 2 * ρ_eff := by rw [htrace]; ring
  have hpi := Real.pi_pos
  refine ⟨hsum, by linarith, ?_, fun hpos => ?_⟩
  · rw [hsum]
    have hnonneg : 0 ≤ (4 * Real.pi * G / 3) * (2 * ρ_eff) := by positivity
    linarith
  · rw [hsum]
    have hpos_val : 0 < (4 * Real.pi * G / 3) * (2 * ρ_eff) := by positivity
    linarith

/-- Schur complement `M_XX - M_XY M_YY⁻¹ M_XYᵀ` obtained by eliminating coupled unread
    coordinates `Y` against a positive-definite quadratic block `M_YY`. -/
def schurComplement {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (M_XX : Matrix ι ι ℝ) (M_XY : Matrix ι κ ℝ) (M_YY : Matrix κ κ ℝ) : Matrix ι ι ℝ :=
  M_XX - M_XY * M_YY⁻¹ * M_XYᵀ

private theorem schur_quadratic_identity {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (M_XX : Matrix ι ι ℝ) (M_XY : Matrix ι κ ℝ) (M_YY : Matrix κ κ ℝ) (x : ι → ℝ) :
    x ⬝ᵥ (schurComplement M_XX M_XY M_YY *ᵥ x) =
      x ⬝ᵥ (M_XX *ᵥ x) - (M_XYᵀ *ᵥ x) ⬝ᵥ (M_YY⁻¹ *ᵥ (M_XYᵀ *ᵥ x)) := by
  unfold schurComplement
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec]
  congr 1
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

/-- **Schur-Complement Slice Softening:** Eliminating a positive-definite unread block `M_YY`
    from a coupled system lowers the effective quadratic form (`≤`), strictly (`<`) whenever the
    coupling `M_XYᵀ *ᵥ x` is nonzero. -/
theorem schur_complement_softening {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (M_XX : Matrix ι ι ℝ) (M_XY : Matrix ι κ ℝ) {M_YY : Matrix κ κ ℝ}
    (hYY : M_YY.PosDef) (x : ι → ℝ) :
    x ⬝ᵥ (schurComplement M_XX M_XY M_YY *ᵥ x) ≤ x ⬝ᵥ (M_XX *ᵥ x) := by
  rw [schur_quadratic_identity]
  have hinv : M_YY⁻¹.PosDef := hYY.inv
  have hnn : 0 ≤ (M_XYᵀ *ᵥ x) ⬝ᵥ (M_YY⁻¹ *ᵥ (M_XYᵀ *ᵥ x)) :=
    hinv.posSemidef.dotProduct_mulVec_nonneg (M_XYᵀ *ᵥ x)
  linarith

theorem schur_complement_strict_softening {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (M_XX : Matrix ι ι ℝ) (M_XY : Matrix ι κ ℝ) {M_YY : Matrix κ κ ℝ}
    (hYY : M_YY.PosDef) {x : ι → ℝ} (hcoupl : M_XYᵀ *ᵥ x ≠ 0) :
    x ⬝ᵥ (schurComplement M_XX M_XY M_YY *ᵥ x) < x ⬝ᵥ (M_XX *ᵥ x) := by
  rw [schur_quadratic_identity]
  have hinv : M_YY⁻¹.PosDef := hYY.inv
  have hpos : 0 < (M_XYᵀ *ᵥ x) ⬝ᵥ (M_YY⁻¹ *ᵥ (M_XYᵀ *ᵥ x)) := by
    simpa using hinv.dotProduct_mulVec_pos hcoupl
  linarith

/-- **Sign-Split Juxtaposition (Slice vs. Container):** Assuming `M_YY.PosDef`, `M_XYᵀ *ᵥ x ≠ 0`,
    and `0 < ρ_eff` with `p_eff = ρ_eff / 3`, juxtaposes negative Schur-complement shift of a
    coupled quadratic block (`xᵀ S x - xᵀ M_XX x < 0`) with strictly positive traceless WEC active
    density `0 < ρ_eff + 3 p_eff` (abstract algebraic comparison on separate objects). -/
theorem slice_vs_container_sign_split {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (M_XX : Matrix ι ι ℝ) (M_XY : Matrix ι κ ℝ) {M_YY : Matrix κ κ ℝ}
    (hYY : M_YY.PosDef) {x : ι → ℝ} (hcoupl : M_XYᵀ *ᵥ x ≠ 0)
    {ρ_eff p_eff : ℝ} (hρ : 0 < ρ_eff) (htrace : p_eff = ρ_eff / 3) :
    (x ⬝ᵥ (schurComplement M_XX M_XY M_YY *ᵥ x) - x ⬝ᵥ (M_XX *ᵥ x) < 0) ∧
    (0 < ρ_eff + 3 * p_eff) := by
  refine ⟨?_, ?_⟩
  · have hlt := schur_complement_strict_softening M_XX M_XY hYY hcoupl
    linarith
  · rw [htrace]
    linarith

/-- **Autonomous 4D Non-Closure:** If unread degrees of freedom couple linearly to the 4D slice
    with `A_XY ≠ 0`, no function `f : (ι → ℝ) → (ι → ℝ)` of the 4D slice state alone reproduces
    the coupled evolution `A_XX *ᵥ x + A_XY *ᵥ y`. -/
theorem coupled_slice_fails_autonomous_closure {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A_XX : Matrix ι ι ℝ) {A_XY : Matrix ι κ ℝ} (hXY : A_XY ≠ 0) :
    ¬ ∃ f : (ι → ℝ) → (ι → ℝ), ∀ x y, A_XX *ᵥ x + A_XY *ᵥ y = f x := by
  rintro ⟨f, hf⟩
  have hex : ∃ i j, A_XY i j ≠ 0 := by
    by_contra h
    push Not at h
    apply hXY
    ext i j
    exact h i j
  rcases hex with ⟨i, j, hij⟩
  have h0 := congrFun (hf 0 0) i
  have h1 := congrFun (hf 0 (Pi.single j 1)) i
  have h00 : (A_XX *ᵥ (0 : ι → ℝ) + A_XY *ᵥ (0 : κ → ℝ)) i = 0 := by simp
  have h10 : (A_XX *ᵥ (0 : ι → ℝ) + A_XY *ᵥ Pi.single j (1 : ℝ)) i = A_XY i j := by
    simp [Matrix.mulVec_single]
  rw [h00] at h0
  rw [h10] at h1
  exact hij (h1.trans h0.symm)

/-! ### Part 3: Causal-Diamond Common-Cause Bound vs. Shared-Whole Slice Correlation -/

/-- Finite conditionally independent mixture distribution on `P₁ × P₂` mediated by a finite
    latent variable `Λ` (`P(x, y) = ∑ l, p(l) q₁(x|l) q₂(y|l)`), used to model two causally
    separated 4D patches sharing a common causal past `Λ`. -/
def commonCauseJoint {Λ P₁ P₂ : Type*} [Fintype Λ] [Fintype P₁] [Fintype P₂]
    (pΛ : Landauer.ProbDist Λ) (q₁ : Λ → Landauer.ProbDist P₁)
    (q₂ : Λ → Landauer.ProbDist P₂) : Landauer.ProbDist (P₁ × P₂) where
  prob xy := ∑ l : Λ, pΛ.prob l * (q₁ l).prob xy.1 * (q₂ l).prob xy.2
  nonneg xy := Finset.sum_nonneg fun l _ =>
    mul_nonneg (mul_nonneg (pΛ.nonneg l) ((q₁ l).nonneg xy.1)) ((q₂ l).nonneg xy.2)
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    calc
      ∑ x : P₁, ∑ y : P₂, ∑ l : Λ, pΛ.prob l * (q₁ l).prob x * (q₂ l).prob y
          = ∑ x : P₁, ∑ l : Λ, ∑ y : P₂, pΛ.prob l * (q₁ l).prob x * (q₂ l).prob y := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ l : Λ, ∑ x : P₁, ∑ y : P₂, pΛ.prob l * (q₁ l).prob x * (q₂ l).prob y :=
            Finset.sum_comm
      _ = ∑ l : Λ, pΛ.prob l * (∑ x : P₁, (q₁ l).prob x * ∑ y : P₂, (q₂ l).prob y) := by
            refine Finset.sum_congr rfl fun l _ => ?_
            simp_rw [mul_assoc, ← Finset.mul_sum]
      _ = ∑ l : Λ, pΛ.prob l * (∑ x : P₁, (q₁ l).prob x * 1) := by
            refine Finset.sum_congr rfl fun l _ => ?_
            congr 1
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [(q₂ l).sum_eq_one]
      _ = ∑ l : Λ, pΛ.prob l := by
            refine Finset.sum_congr rfl fun l _ => ?_
            simp [(q₁ l).sum_eq_one]
      _ = 1 := pΛ.sum_eq_one

-- Cleaner direct proof of sum_eq_one via sum_comm if needed; let's keep helper lemmas tidy.
/-- Modeling "no overlapping causal past" by a singleton finite latent space
    (`[Subsingleton Λ] [Nonempty Λ]`, i.e., `|Λ| = 1`, never empty), any conditionally independent
    mixture `commonCauseJoint pΛ q₁ q₂` is a product distribution and has zero mutual information. -/
theorem commonCause_zero_overlap_info_zero {Λ P₁ P₂ : Type*}
    [Fintype Λ] [Fintype P₁] [Fintype P₂] [Subsingleton Λ] [Nonempty Λ]
    (pΛ : Landauer.ProbDist Λ) (q₁ : Λ → Landauer.ProbDist P₁)
    (q₂ : Λ → Landauer.ProbDist P₂) :
    FeedbackBound.mutualInfo (commonCauseJoint pΛ q₁ q₂) = 0 := by
  obtain ⟨l₀⟩ := ‹Nonempty Λ›
  have huniq : ∀ l : Λ, l = l₀ := fun l => Subsingleton.elim l l₀
  have hp0 : pΛ.prob l₀ = 1 := by
    have hs := pΛ.sum_eq_one
    rw [Fintype.sum_eq_single l₀ fun l hl => absurd (huniq l) hl] at hs
    exact hs
  have heq : commonCauseJoint pΛ q₁ q₂ = (q₁ l₀).prod (q₂ l₀) := by
    ext ⟨x, y⟩
    show (∑ l : Λ, pΛ.prob l * (q₁ l).prob x * (q₂ l).prob y) = (q₁ l₀).prob x * (q₂ l₀).prob y
    rw [Fintype.sum_eq_single l₀ fun l hl => absurd (huniq l) hl, hp0, one_mul]
  rw [heq, FeedbackBound.mutualInfo_prod]

private def joint13 {Λ P₁ : Type*} [Fintype Λ] [Fintype P₁]
    (pΛ : Landauer.ProbDist Λ) (q₁ : Λ → Landauer.ProbDist P₁) :
    Landauer.ProbDist (P₁ × Λ) where
  prob xl := pΛ.prob xl.2 * (q₁ xl.2).prob xl.1
  nonneg xl := mul_nonneg (pΛ.nonneg xl.2) ((q₁ xl.2).nonneg xl.1)
  sum_eq_one := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    have h : ∀ l : Λ, (∑ x : P₁, (q₁ l).prob x) = 1 := fun l => (q₁ l).sum_eq_one
    simp_rw [h, mul_one]
    exact pΛ.sum_eq_one

private theorem fstMarginal_joint13 {Λ P₁ P₂ : Type*} [Fintype Λ] [Fintype P₁] [Fintype P₂]
    (pΛ : Landauer.ProbDist Λ) (q₁ : Λ → Landauer.ProbDist P₁) (q₂ : Λ → Landauer.ProbDist P₂) :
    FeedbackBound.fstMarginal (joint13 pΛ q₁) =
      FeedbackBound.fstMarginal (commonCauseJoint pΛ q₁ q₂) := by
  ext x
  show (∑ l : Λ, pΛ.prob l * (q₁ l).prob x) =
    ∑ y : P₂, ∑ l : Λ, pΛ.prob l * (q₁ l).prob x * (q₂ l).prob y
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp_rw [← Finset.mul_sum, (q₂ l).sum_eq_one, mul_one]

private theorem sndMarginal_joint13 {Λ P₁ : Type*} [Fintype Λ] [Fintype P₁]
    (pΛ : Landauer.ProbDist Λ) (q₁ : Λ → Landauer.ProbDist P₁) :
    FeedbackBound.sndMarginal (joint13 pΛ q₁) = pΛ := by
  ext l
  show (∑ x : P₁, pΛ.prob l * (q₁ l).prob x) = pΛ.prob l
  rw [← Finset.mul_sum, (q₁ l).sum_eq_one, mul_one]

private theorem condDist_joint13_eq {Λ P₁ : Type*} [Fintype Λ] [Fintype P₁]
    (pΛ : Landauer.ProbDist Λ) (q₁ : Λ → Landauer.ProbDist P₁)
    {l : Λ} (hl : pΛ.prob l ≠ 0) :
    FeedbackBound.condDist (joint13 pΛ q₁) l = q₁ l := by
  ext x
  unfold FeedbackBound.condDist
  have hsnd : (FeedbackBound.sndMarginal (joint13 pΛ q₁)).prob l = pΛ.prob l := by
    rw [sndMarginal_joint13]
  dsimp only
  rw [hsnd]
  split_ifs with h0
  · exact absurd h0 hl
  · show (pΛ.prob l * (q₁ l).prob x) / pΛ.prob l = (q₁ l).prob x
    exact mul_div_cancel_left₀ _ hl

private def cond13OfY {Λ P₁ P₂ : Type*} [Fintype Λ] [Fintype P₁] [Fintype P₂]
    (pΛ : Landauer.ProbDist Λ) (q₁ : Λ → Landauer.ProbDist P₁) (q₂ : Λ → Landauer.ProbDist P₂)
    (y : P₂) (hy : (FeedbackBound.sndMarginal (commonCauseJoint pΛ q₁ q₂)).prob y ≠ 0) :
    Landauer.ProbDist (P₁ × Λ) where
  prob xl :=
    pΛ.prob xl.2 * (q₁ xl.2).prob xl.1 * (q₂ xl.2).prob y /
      (FeedbackBound.sndMarginal (commonCauseJoint pΛ q₁ q₂)).prob y
  nonneg xl := div_nonneg
    (mul_nonneg (mul_nonneg (pΛ.nonneg xl.2) ((q₁ xl.2).nonneg xl.1)) ((q₂ xl.2).nonneg y))
    ((FeedbackBound.sndMarginal (commonCauseJoint pΛ q₁ q₂)).nonneg y)
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.sum_div]
    have hnum :
        (∑ x : P₁, ∑ l : Λ, pΛ.prob l * (q₁ l).prob x * (q₂ l).prob y) =
          (FeedbackBound.sndMarginal (commonCauseJoint pΛ q₁ q₂)).prob y := rfl
    rw [hnum, div_self hy]

private theorem fstMarginal_cond13OfY {Λ P₁ P₂ : Type*} [Fintype Λ] [Fintype P₁] [Fintype P₂]
    (pΛ : Landauer.ProbDist Λ) (q₁ : Λ → Landauer.ProbDist P₁) (q₂ : Λ → Landauer.ProbDist P₂)
    (y : P₂) (hy : (FeedbackBound.sndMarginal (commonCauseJoint pΛ q₁ q₂)).prob y ≠ 0) :
    FeedbackBound.fstMarginal (cond13OfY pΛ q₁ q₂ y hy) =
      FeedbackBound.condDist (commonCauseJoint pΛ q₁ q₂) y := by
  ext x
  unfold FeedbackBound.fstMarginal FeedbackBound.condDist cond13OfY
  dsimp only
  split_ifs with h0
  · exact absurd h0 hy
  · rw [← Finset.sum_div]
    rfl

/-- **Conditionally Independent Mixture Ceiling (Data-Processing Bound):**
    Any finite conditionally independent mixture `commonCauseJoint pΛ q₁ q₂` over a nonempty finite
    latent space `Λ` (interpreted as a shared causal past mediating two causally separated patches)
    satisfies `I(P₁; P₂) ≤ S(Λ) ≤ log |Λ|`. -/
theorem commonCause_info_le_log_card {Λ P₁ P₂ : Type*}
    [Fintype Λ] [Fintype P₁] [Fintype P₂] [Nonempty Λ]
    (pΛ : Landauer.ProbDist Λ) (q₁ : Λ → Landauer.ProbDist P₁)
    (q₂ : Λ → Landauer.ProbDist P₂) :
    FeedbackBound.mutualInfo (commonCauseJoint pΛ q₁ q₂) ≤ Landauer.shannonEntropy pΛ ∧
    FeedbackBound.mutualInfo (commonCauseJoint pΛ q₁ q₂) ≤ Real.log (Fintype.card Λ : ℝ) := by
  let p12 := commonCauseJoint pΛ q₁ q₂
  let j13 := joint13 pΛ q₁
  have hterm : ∀ y : P₂,
      (FeedbackBound.sndMarginal p12).prob y *
          Landauer.shannonEntropy (FeedbackBound.condDist p12 y) ≥
        ∑ l : Λ, pΛ.prob l * (q₂ l).prob y * Landauer.shannonEntropy (q₁ l) := by
    intro y
    by_cases hy : (FeedbackBound.sndMarginal p12).prob y = 0
    · have hzero : ∀ l : Λ, pΛ.prob l * (q₂ l).prob y = 0 := by
        intro l
        have hsnd : (FeedbackBound.sndMarginal p12).prob y =
            ∑ l' : Λ, pΛ.prob l' * (q₂ l').prob y := by
          show (∑ x : P₁, ∑ l' : Λ, pΛ.prob l' * (q₁ l').prob x * (q₂ l').prob y) =
            ∑ l' : Λ, pΛ.prob l' * (q₂ l').prob y
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l' _ => ?_
          have heq : ∀ x : P₁, pΛ.prob l' * (q₁ l').prob x * (q₂ l').prob y =
              (pΛ.prob l' * (q₂ l').prob y) * (q₁ l').prob x := fun x => by ring
          simp_rw [heq, ← Finset.mul_sum, (q₁ l').sum_eq_one, mul_one]
        rw [hsnd] at hy
        exact (Finset.sum_eq_zero_iff_of_nonneg fun l' _ =>
          mul_nonneg (pΛ.nonneg l') ((q₂ l').nonneg y)).mp hy l (Finset.mem_univ l)
      have hrhs : (∑ l : Λ, pΛ.prob l * (q₂ l).prob y * Landauer.shannonEntropy (q₁ l)) = 0 :=
        Finset.sum_eq_zero fun l _ => by rw [hzero l, zero_mul]
      rw [hy, zero_mul, hrhs]
    · let c := cond13OfY pΛ q₁ q₂ y hy
      have hmi := FeedbackBound.mutualInfo_nonneg c
      rw [FeedbackBound.mutualInfo_eq_sub_condEntropy, fstMarginal_cond13OfY] at hmi
      have hcond_c :
          (∑ l : Λ, (FeedbackBound.sndMarginal c).prob l *
              Landauer.shannonEntropy (FeedbackBound.condDist c l)) =
            (∑ l : Λ, pΛ.prob l * (q₂ l).prob y * Landauer.shannonEntropy (q₁ l)) /
              (FeedbackBound.sndMarginal p12).prob y := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun l _ => ?_
        have hsnd_c : (FeedbackBound.sndMarginal c).prob l =
            pΛ.prob l * (q₂ l).prob y / (FeedbackBound.sndMarginal p12).prob y := by
          show (∑ x : P₁, pΛ.prob l * (q₁ l).prob x * (q₂ l).prob y /
              (FeedbackBound.sndMarginal p12).prob y) = _
          rw [← Finset.sum_div]
          have heq : ∀ x : P₁, pΛ.prob l * (q₁ l).prob x * (q₂ l).prob y =
              (pΛ.prob l * (q₂ l).prob y) * (q₁ l).prob x := fun x => by ring
          simp_rw [heq, ← Finset.mul_sum, (q₁ l).sum_eq_one, mul_one]
        by_cases hl : (FeedbackBound.sndMarginal c).prob l = 0
        · have hl' : pΛ.prob l * (q₂ l).prob y = 0 := by
            rw [hsnd_c, div_eq_zero_iff] at hl
            exact hl.resolve_right hy
          rw [hl, zero_mul, hl', zero_mul, zero_div]
        · have hc_eq : FeedbackBound.condDist c l = q₁ l := by
            ext x
            unfold FeedbackBound.condDist
            dsimp only
            split_ifs
            rw [hsnd_c]
            have hnum : c.prob (x, l) =
                (pΛ.prob l * (q₂ l).prob y / (FeedbackBound.sndMarginal p12).prob y) *
                  (q₁ l).prob x := by
              change pΛ.prob l * (q₁ l).prob x * (q₂ l).prob y /
                  (FeedbackBound.sndMarginal p12).prob y = _
              ring
            have hl_val : pΛ.prob l * (q₂ l).prob y / (FeedbackBound.sndMarginal p12).prob y ≠ 0 := by
              rwa [← hsnd_c]
            rw [hnum]
            exact mul_div_cancel_left₀ _ hl_val
          rw [hc_eq, hsnd_c]
          ring
      rw [hcond_c] at hmi
      have hpos_y : 0 < (FeedbackBound.sndMarginal p12).prob y :=
        lt_of_le_of_ne ((FeedbackBound.sndMarginal p12).nonneg y) (Ne.symm hy)
      have hle :
          (∑ l : Λ, pΛ.prob l * (q₂ l).prob y * Landauer.shannonEntropy (q₁ l)) /
              (FeedbackBound.sndMarginal p12).prob y ≤
            Landauer.shannonEntropy (FeedbackBound.condDist p12 y) := by
        linarith
      have hmul := (div_le_iff₀ hpos_y).mp hle
      linarith
  have hsum_y :
      (∑ y : P₂, (FeedbackBound.sndMarginal p12).prob y *
          Landauer.shannonEntropy (FeedbackBound.condDist p12 y)) ≥
        ∑ l : Λ, pΛ.prob l * Landauer.shannonEntropy (q₁ l) := by
    calc
      (∑ l : Λ, pΛ.prob l * Landauer.shannonEntropy (q₁ l))
          = ∑ l : Λ, ∑ y : P₂, pΛ.prob l * (q₂ l).prob y * Landauer.shannonEntropy (q₁ l) := by
            refine Finset.sum_congr rfl fun l _ => ?_
            have heq : ∀ y : P₂, pΛ.prob l * (q₂ l).prob y * Landauer.shannonEntropy (q₁ l) =
                (pΛ.prob l * Landauer.shannonEntropy (q₁ l)) * (q₂ l).prob y := fun y => by ring
            simp_rw [heq, ← Finset.mul_sum, (q₂ l).sum_eq_one, mul_one]
      _ = ∑ y : P₂, ∑ l : Λ, pΛ.prob l * (q₂ l).prob y * Landauer.shannonEntropy (q₁ l) :=
            Finset.sum_comm
      _ ≤ ∑ y : P₂, (FeedbackBound.sndMarginal p12).prob y *
            Landauer.shannonEntropy (FeedbackBound.condDist p12 y) :=
            Finset.sum_le_sum fun y _ => hterm y
  have hcond_j13 :
      (∑ l : Λ, (FeedbackBound.sndMarginal j13).prob l *
          Landauer.shannonEntropy (FeedbackBound.condDist j13 l)) =
        ∑ l : Λ, pΛ.prob l * Landauer.shannonEntropy (q₁ l) := by
    refine Finset.sum_congr rfl fun l _ => ?_
    have hsnd : (FeedbackBound.sndMarginal j13).prob l = pΛ.prob l := by
      rw [sndMarginal_joint13]
    by_cases hl : pΛ.prob l = 0
    · rw [hsnd, hl, zero_mul, zero_mul]
    · rw [hsnd, condDist_joint13_eq pΛ q₁ hl]
  have hmi_le : FeedbackBound.mutualInfo p12 ≤ FeedbackBound.mutualInfo j13 := by
    rw [FeedbackBound.mutualInfo_eq_sub_condEntropy, FeedbackBound.mutualInfo_eq_sub_condEntropy,
      fstMarginal_joint13 pΛ q₁ q₂, hcond_j13]
    linarith
  have hle_S : FeedbackBound.mutualInfo p12 ≤ Landauer.shannonEntropy pΛ := by
    have h2 := FeedbackBound.mutualInfo_le_shannonEntropy_snd j13
    rw [sndMarginal_joint13] at h2
    exact hmi_le.trans h2
  exact ⟨hle_S, hle_S.trans (Landauer.shannonEntropy_le_log_card pΛ)⟩

/-- **Copied-Bits Distribution Beats Finite Conditionally Independent Mixture Ceiling:**
    The copied-bits joint distribution `copyDist (uniformBits r)` on `r ≥ 1` uniform bits
    (interpreted as a shared-whole slice) has mutual information `r * log 2 > 0`, strictly
    exceeding `commonCause_info_le_log_card`'s bound for any finite conditionally independent
    mixture `commonCauseJoint pΛ q₁ q₂` over a nonempty finite latent space `Λ` with `|Λ| < 2^r`
    (in particular for a singleton latent space modeling zero overlap). -/
theorem shared_whole_beats_container_diamond {Λ : Type*} [Fintype Λ] [Nonempty Λ]
    (r : ℕ) (hr : 1 ≤ r)
    (pΛ : Landauer.ProbDist Λ)
    (q₁ q₂ : Λ → Landauer.ProbDist (Fin r → Bool)) :
    let sliceJoint := Landauer.ProbDist.copyDist (Landauer.ProbDist.uniformBits r)
    FeedbackBound.mutualInfo sliceJoint = (r : ℝ) * Real.log 2 ∧
    0 < FeedbackBound.mutualInfo sliceJoint ∧
    (Fintype.card Λ < 2 ^ r →
      FeedbackBound.mutualInfo (commonCauseJoint pΛ q₁ q₂) <
        FeedbackBound.mutualInfo sliceJoint) := by
  intro sliceJoint
  have hfst : FeedbackBound.fstMarginal sliceJoint = Landauer.ProbDist.uniformBits r := by
    ext x
    show (∑ y : Fin r → Bool, if y = x then (Landauer.ProbDist.uniformBits r).prob x else 0) = _
    simp
  have hsnd : FeedbackBound.sndMarginal sliceJoint = Landauer.ProbDist.uniformBits r := by
    ext y
    show (∑ x : Fin r → Bool, if y = x then (Landauer.ProbDist.uniformBits r).prob x else 0) = _
    simp
  have hS : Landauer.shannonEntropy (Landauer.ProbDist.uniformBits r) = (r : ℝ) * Real.log 2 :=
    Landauer.shannonEntropy_uniformBits r
  have hmi : FeedbackBound.mutualInfo sliceJoint = (r : ℝ) * Real.log 2 := by
    unfold FeedbackBound.mutualInfo
    rw [hfst, hsnd, Landauer.shannonEntropy_copyDist, hS]
    ring
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hpos : 0 < FeedbackBound.mutualInfo sliceJoint := by
    rw [hmi]
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    exact mul_pos hr_pos hlog
  refine ⟨hmi, hpos, fun hcard => ?_⟩
  have hbound := (commonCause_info_le_log_card pΛ q₁ q₂).2
  have hcard_real : (Fintype.card Λ : ℝ) < ((2 ^ r : ℕ) : ℝ) := by exact_mod_cast hcard
  have hpos_card : (0 : ℝ) < (Fintype.card Λ : ℝ) := by exact_mod_cast Fintype.card_pos
  have hlt_log : Real.log (Fintype.card Λ : ℝ) < (r : ℝ) * Real.log 2 := by
    calc
      Real.log (Fintype.card Λ : ℝ) < Real.log ((2 ^ r : ℕ) : ℝ) :=
        Real.log_lt_log hpos_card hcard_real
      _ = (r : ℝ) * Real.log 2 := by
        rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  rw [hmi]
  exact hbound.trans_lt hlt_log

/-! ### Part 1B: Global All-Epoch Non-Phantom Lock, CPL Exclusion, and Explicit Vacuum-Slice Solution -/

/-- **Global All-Epoch Sign Rule:** Nonnegative irreversible horizon registration
    (`∀ t, 0 ≤ σ_irr t`) with conserved 4D matter (`∀ t, continuityLeak U t = 0`) and
    `0 < effectiveLambda U t` forces `effectiveLambda U` to be globally non-increasing
    (`Antitone`) and forbids phantom dark energy (`w_DE < -1`) at every cosmic time `t`. -/
theorem all_epoch_nonphantom_and_antitone_lambda {Cell : Type*}
    {pc : BlackHole.PhysicalConstants} (U : DiffFLRW pc)
    (reg : ℝ → Registration.Registrar Cell)
    (hTemp : ∀ t : ℝ, (reg t).kT = (Cosmology.apparentBath U.toFLRWHistory t).kT)
    (σ_irr : ℝ → ℝ) (hσ : ∀ t : ℝ, 0 ≤ σ_irr t)
    (hBalance : ∀ t : ℝ,
      (reg t).minHeat (deriv (Cosmology.apparentBits U.toFLRWHistory) t) =
        Cosmology.apparentHeatFlux U.toFLRWHistory t + (reg t).minHeat (σ_irr t))
    (hcont : ∀ t : ℝ, continuityLeak U t = 0)
    (hLam : ∀ t : ℝ, 0 < effectiveLambda U t) :
    Antitone (effectiveLambda U) ∧ ∀ t : ℝ, -1 ≤ effectiveDarkEnergyEOS U t :=
  ⟨antitone_of_deriv_nonpos
    (fun t => (hasDerivAt_effectiveLambda_of_noneq U (reg t) (hTemp t) (σ_irr t)
      (hBalance t)).differentiableAt)
    (fun t => (conserved_matter_forces_thawing_lambda U t (reg t) (hTemp t) (hσ t)
      (hBalance t) (hcont t)).1),
    fun t => (thawing_eos_exact_and_ge_neg_one U t (reg t) (hTemp t) (hσ t)
      (hBalance t) (hcont t) (hLam t)).2.1⟩

/-- **Strict Global Decay & Strictly Non-Phantom EOS:** Under temperature matching `hTemp`,
    the assumed registration balance `hBalance`, strictly positive irreversible horizon registration
    (`∀ t, 0 < σ_irr t`), conserved 4D matter (`∀ t, continuityLeak U t = 0`), and
    `∀ t, 0 < effectiveLambda U t`, `effectiveLambda U` is globally strictly decreasing
    (`StrictAnti`) and `-1 < effectiveDarkEnergyEOS U t` at every epoch (strictly non-phantom; this
    theorem does not assert a positive EOS derivative). -/
theorem all_epoch_strict_antitone_lambda {Cell : Type*}
    {pc : BlackHole.PhysicalConstants} (U : DiffFLRW pc)
    (reg : ℝ → Registration.Registrar Cell)
    (hTemp : ∀ t : ℝ, (reg t).kT = (Cosmology.apparentBath U.toFLRWHistory t).kT)
    (σ_irr : ℝ → ℝ) (hσ : ∀ t : ℝ, 0 < σ_irr t)
    (hBalance : ∀ t : ℝ,
      (reg t).minHeat (deriv (Cosmology.apparentBits U.toFLRWHistory) t) =
        Cosmology.apparentHeatFlux U.toFLRWHistory t + (reg t).minHeat (σ_irr t))
    (hcont : ∀ t : ℝ, continuityLeak U t = 0)
    (hLam : ∀ t : ℝ, 0 < effectiveLambda U t) :
    StrictAnti (effectiveLambda U) ∧ ∀ t : ℝ, -1 < effectiveDarkEnergyEOS U t :=
  ⟨strictAnti_of_deriv_neg fun t =>
      (conserved_matter_forces_thawing_lambda U t (reg t) (hTemp t) (hσ t).le
        (hBalance t) (hcont t)).2 (hσ t),
    fun t => (thawing_eos_exact_and_ge_neg_one U t (reg t) (hTemp t) (hσ t).le
      (hBalance t) (hcont t) (hLam t)).2.2 (hσ t)⟩

/-- **Exact CPL Sign-Rule Exclusion Region:** `w(a) = w₀ + wₐ (1 - a)` remains non-phantom
    (`-1 ≤ w(a)`) across all past expansion factors `a ∈ (0, 1]` iff `-1 ≤ w₀ ∧ -1 ≤ w₀ + wₐ`.
    Contrapositively, any fit with `w₀ + wₐ < -1` forces a phantom epoch `w(a) < -1`. -/
theorem cpl_nonphantom_iff_bounds (w₀ wₐ : ℝ) :
    (∀ a : ℝ, 0 < a → a ≤ 1 → -1 ≤ w₀ + wₐ * (1 - a)) ↔ (-1 ≤ w₀ ∧ -1 ≤ w₀ + wₐ) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · simpa using h 1 one_pos le_rfl
    · by_contra hlt
      push Not at hlt
      have hw0 : -1 ≤ w₀ := by simpa using h 1 one_pos le_rfl
      have hwa_neg : wₐ < 0 := by linarith
      have hneg_wa_pos : 0 < -wₐ := neg_pos.mpr hwa_neg
      have hdef_pos : 0 < -(1 + w₀ + wₐ) := by linarith
      let a0 : ℝ := min (1 / 2) ((-(1 + w₀ + wₐ)) / (2 * (-wₐ)))
      have ha0_pos : 0 < a0 := by
        apply lt_min
        · norm_num
        · positivity
      have ha0_le1 : a0 ≤ 1 := (min_le_left _ _).trans (by norm_num)
      have ha0_le_frac : a0 ≤ (-(1 + w₀ + wₐ)) / (2 * (-wₐ)) := min_le_right _ _
      have ha0_mul : a0 * (2 * (-wₐ)) ≤ -(1 + w₀ + wₐ) :=
        (le_div_iff₀ (by positivity)).mp ha0_le_frac
      have hval := h a0 ha0_pos ha0_le1
      have hbound : w₀ + wₐ * (1 - a0) < -1 := by linarith
      linarith
  · rintro ⟨hw0, hsum⟩ a ha_pos ha_le1
    have h1a : 0 ≤ 1 - a := by linarith
    have hid : w₀ + wₐ * (1 - a) = a * w₀ + (1 - a) * (w₀ + wₐ) := by ring
    rw [hid]
    nlinarith

/-- **Phantom Dark Energy Forces Negative 4D Continuity Residual:** Under temperature matching
    `hTemp`, the assumed registration balance `hBalance`, `0 ≤ σ_irr`, and `0 < Λ_eff(t)`,
    having `w_DE(t) < -1` forces `continuityLeak U t < 0` with the scaled leakage
    `-(8πG / c²) * continuityLeak U t` strictly exceeding the horizon dissipation rate
    `(3 H(t)² / c²) * (σ_irr / N_A(t))`. -/
theorem phantom_requires_4d_matter_leakage {Cell : Type*}
    {pc : BlackHole.PhysicalConstants} (U : DiffFLRW pc) (t : ℝ)
    (reg : Registration.Registrar Cell)
    (hTemp : reg.kT = (Cosmology.apparentBath U.toFLRWHistory t).kT)
    {σ_irr : ℝ} (hσ : 0 ≤ σ_irr)
    (hBalance : reg.minHeat (deriv (Cosmology.apparentBits U.toFLRWHistory) t) =
      Cosmology.apparentHeatFlux U.toFLRWHistory t + reg.minHeat σ_irr)
    (hLam : 0 < effectiveLambda U t)
    (hphantom : effectiveDarkEnergyEOS U t < -1) :
    continuityLeak U t < 0 ∧
      (3 * (U.H t) ^ 2 / pc.c ^ 2) * (σ_irr / Cosmology.apparentBits U.toFLRWHistory t) <
        -(8 * Real.pi * pc.G / pc.c ^ 2) * continuityLeak U t := by
  have hid := horizon_irreversibility_trilemma_identity U t reg hTemp σ_irr hBalance
  have hH_pos := U.hH_pos t
  have hdenom_pos : 0 < 3 * U.H t * effectiveLambda U t := by positivity
  have hdiv_pos : 0 < deriv (effectiveLambda U) t / (3 * U.H t * effectiveLambda U t) := by
    unfold effectiveDarkEnergyEOS at hphantom
    linarith
  have hdLam_pos : 0 < deriv (effectiveLambda U) t := by
    exact (div_pos_iff_of_pos_right hdenom_pos).mp hdiv_pos
  have hc := pc.hc
  have hG := pc.hG
  have hpi := Real.pi_pos
  have hbits_pos := apparentBits_pos U.toFLRWHistory t
  have hcoeff : 0 < 8 * Real.pi * pc.G / pc.c ^ 2 := by positivity
  have hirr_nonneg :
      0 ≤ (3 * (U.H t) ^ 2 / pc.c ^ 2) * (σ_irr / Cosmology.apparentBits U.toFLRWHistory t) := by
    positivity
  have hterm_lt :
      (3 * (U.H t) ^ 2 / pc.c ^ 2) * (σ_irr / Cosmology.apparentBits U.toFLRWHistory t) <
        -(8 * Real.pi * pc.G / pc.c ^ 2) * continuityLeak U t := by
    linarith
  have hcont_neg : continuityLeak U t < 0 := by nlinarith
  exact ⟨hcont_neg, hterm_lt⟩

/-- Explicit closed-form vacuum-slice Hubble rate `H(t) = H₀ / (1 + (ε H₀ / 2) t)`, which solves
    `H'(t) = -(ε / 2) H(t)²` for `H₀ > 0`, `ε > 0`, and `t ≥ 0` (modeling constant dimensionless
    irreversible defect `ε = σ_irr / (H N_A)`). -/
def vacuumSliceHubble (H₀ ε t : ℝ) : ℝ :=
  H₀ / (1 + (ε * H₀ / 2) * t)

/-- Effective cosmological constant `Λ_eff(t) = (3 / c²) H(t)²` along the explicit vacuum-slice
    solution (`ρ = 0`, `p = 0`). -/
def vacuumSliceLambda (pc : BlackHole.PhysicalConstants) (H₀ ε t : ℝ) : ℝ :=
  (3 / pc.c ^ 2) * (vacuumSliceHubble H₀ ε t) ^ 2

theorem hasDerivAt_vacuumSliceHubble {H₀ ε t : ℝ}
    (hH₀ : 0 < H₀) (hε : 0 < ε) (ht : 0 ≤ t) :
    HasDerivAt (vacuumSliceHubble H₀ ε) (-(ε / 2) * (vacuumSliceHubble H₀ ε t) ^ 2) t := by
  have hden_pos : 0 < 1 + (ε * H₀ / 2) * t := by positivity
  have hlin : HasDerivAt (fun s : ℝ => 1 + (ε * H₀ / 2) * s) (ε * H₀ / 2) t := by
    simpa using ((hasDerivAt_id t).const_mul (ε * H₀ / 2)).const_add 1
  have hinv := hlin.inv hden_pos.ne'
  have hmul := hinv.const_mul H₀
  convert hmul using 1
  · ext s
    unfold vacuumSliceHubble
    rw [div_eq_mul_inv]
    rfl
  · unfold vacuumSliceHubble
    field_simp [hden_pos.ne']

theorem hasDerivAt_vacuumSliceLambda (pc : BlackHole.PhysicalConstants) {H₀ ε t : ℝ}
    (hH₀ : 0 < H₀) (hε : 0 < ε) (ht : 0 ≤ t) :
    HasDerivAt (vacuumSliceLambda pc H₀ ε)
      (-(3 * ε / pc.c ^ 2) * (vacuumSliceHubble H₀ ε t) ^ 3) t := by
  have hH := hasDerivAt_vacuumSliceHubble hH₀ hε ht
  have hsq :
      HasDerivAt (fun s : ℝ => (vacuumSliceHubble H₀ ε s) ^ 2)
        (2 * vacuumSliceHubble H₀ ε t * (-(ε / 2) * (vacuumSliceHubble H₀ ε t) ^ 2)) t := by
    convert hH.pow 2 using 1
    ring
  have hmul := hsq.const_mul (3 / pc.c ^ 2)
  have hfun :
      (fun s : ℝ => (3 / pc.c ^ 2) * (vacuumSliceHubble H₀ ε s) ^ 2) =
        vacuumSliceLambda pc H₀ ε := by
    rfl
  rw [hfun] at hmul
  convert hmul using 1
  have hc : pc.c ≠ 0 := pc.hc.ne'
  field_simp [hc]

/-- **Explicit Analytic Vacuum-Slice Solution:** For `H₀ > 0` and `ε > 0`, verifies the following
    identities for `t ≥ 0` and limits as `t → ∞` for the explicit `ρ = 0, p = 0` solution
    (without proving attraction of other trajectories or thawing):
    1. `H(t) > 0` and `Λ_eff(t) > 0` for all `t ≥ 0`;
    2. constant deceleration parameter `q(t) = -1 - H'(t)/H(t)² = -1 + ε/2` for all `t ≥ 0`
       (accelerating iff `ε < 2`);
    3. constant non-phantom EOS `w_DE(t) = -1 - Λ_eff'(t)/(3 H(t) Λ_eff(t)) = -1 + ε/3` (`> -1`)
       for all `t ≥ 0`;
    4. `Λ_eff(t) → 0` as `t → ∞`; and
    5. `maxCosmicRe(Λ_eff(t)) → ∞` as `t → ∞`. -/
theorem vacuumSlice_exact_dynamics (pc : BlackHole.PhysicalConstants)
    {H₀ ε : ℝ} (hH₀ : 0 < H₀) (hε : 0 < ε) :
    (∀ t ≥ 0, 0 < vacuumSliceHubble H₀ ε t ∧ 0 < vacuumSliceLambda pc H₀ ε t) ∧
    (∀ t ≥ 0, -1 - deriv (vacuumSliceHubble H₀ ε) t / (vacuumSliceHubble H₀ ε t) ^ 2 =
      -1 + ε / 2) ∧
    (∀ t ≥ 0, -1 - deriv (vacuumSliceLambda pc H₀ ε) t /
      (3 * vacuumSliceHubble H₀ ε t * vacuumSliceLambda pc H₀ ε t) = -1 + ε / 3) ∧
    Tendsto (vacuumSliceLambda pc H₀ ε) atTop (𝓝 0) ∧
    Tendsto (fun t : ℝ => Cosmology.maxCosmicRe pc (vacuumSliceLambda pc H₀ ε t)) atTop atTop := by
  have hc_pos := pc.hc
  have hc : pc.c ≠ 0 := hc_pos.ne'
  have hG := pc.hG
  have hħ := pc.hħ
  have hpi := Real.pi_pos
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hpos_all : ∀ t ≥ 0, 0 < vacuumSliceHubble H₀ ε t ∧ 0 < vacuumSliceLambda pc H₀ ε t := by
    intro t ht
    unfold vacuumSliceLambda vacuumSliceHubble
    have hden : 0 < 1 + (ε * H₀ / 2) * t := by positivity
    have hH : 0 < H₀ / (1 + (ε * H₀ / 2) * t) := div_pos hH₀ hden
    exact ⟨hH, by positivity⟩
  have hq : ∀ t ≥ 0,
      -1 - deriv (vacuumSliceHubble H₀ ε) t / (vacuumSliceHubble H₀ ε t) ^ 2 = -1 + ε / 2 := by
    intro t ht
    have hH_ne : vacuumSliceHubble H₀ ε t ≠ 0 := (hpos_all t ht).1.ne'
    rw [(hasDerivAt_vacuumSliceHubble hH₀ hε ht).deriv]
    field_simp [hH_ne]
    ring
  have hw : ∀ t ≥ 0,
      -1 - deriv (vacuumSliceLambda pc H₀ ε) t /
        (3 * vacuumSliceHubble H₀ ε t * vacuumSliceLambda pc H₀ ε t) = -1 + ε / 3 := by
    intro t ht
    have hH_ne : vacuumSliceHubble H₀ ε t ≠ 0 := (hpos_all t ht).1.ne'
    rw [(hasDerivAt_vacuumSliceLambda pc hH₀ hε ht).deriv]
    unfold vacuumSliceLambda
    field_simp [hc, hH_ne]
    ring
  have ht_den : Tendsto (fun t : ℝ => 1 + (ε * H₀ / 2) * t) atTop atTop := by
    have hk : 0 < ε * H₀ / 2 := by positivity
    have hmul : Tendsto (fun t : ℝ => (ε * H₀ / 2) * t) atTop atTop :=
      Filter.Tendsto.const_mul_atTop hk tendsto_id
    simpa [add_comm] using hmul.atTop_add tendsto_const_nhds
  have ht_H : Tendsto (vacuumSliceHubble H₀ ε) atTop (𝓝 0) := by
    have hinv : Tendsto (fun t : ℝ => (1 + (ε * H₀ / 2) * t)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp ht_den
    have hmul : Tendsto (fun t : ℝ => H₀ * (1 + (ε * H₀ / 2) * t)⁻¹) atTop (𝓝 0) := by
      simpa [mul_zero] using hinv.const_mul H₀
    refine hmul.congr fun t => ?_
    unfold vacuumSliceHubble
    ring
  have ht_Lam : Tendsto (vacuumSliceLambda pc H₀ ε) atTop (𝓝 0) := by
    have hsq : Tendsto (fun t : ℝ => (3 / pc.c ^ 2) * (vacuumSliceHubble H₀ ε t) ^ 2)
        atTop (𝓝 0) := by
      simpa [mul_zero] using (ht_H.pow 2).const_mul (3 / pc.c ^ 2)
    exact hsq.congr fun _ => rfl
  have ht_Re : Tendsto (fun t : ℝ => Cosmology.maxCosmicRe pc (vacuumSliceLambda pc H₀ ε t))
      atTop atTop := by
    let K : ℝ := 3 * Real.pi * pc.c ^ 3 / (pc.G * pc.ħ * Real.log 2)
    have hK : 0 < K := by dsimp [K]; positivity
    have ht_inv_H : Tendsto (fun t : ℝ => (vacuumSliceHubble H₀ ε t)⁻¹) atTop atTop := by
      have hfun : (fun t : ℝ => (1 + (ε * H₀ / 2) * t) / H₀) =ᶠ[atTop]
          fun t : ℝ => (vacuumSliceHubble H₀ ε t)⁻¹ := by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t _
        unfold vacuumSliceHubble
        rw [inv_div]
      exact (Filter.Tendsto.atTop_div_const hH₀ ht_den).congr' hfun
    have ht_base : Tendsto (fun t : ℝ => K / vacuumSliceLambda pc H₀ ε t) atTop atTop := by
      have hK_H : Tendsto (fun t : ℝ => (K * pc.c ^ 2 / 3) * (vacuumSliceHubble H₀ ε t)⁻¹ ^ 2)
          atTop atTop := by
        have hpos_c : 0 < K * pc.c ^ 2 / 3 := by positivity
        exact Filter.Tendsto.const_mul_atTop hpos_c ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp ht_inv_H)
      refine hK_H.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t _
      unfold vacuumSliceLambda
      field_simp [hc]
    have ht_rpow :
        Tendsto (fun t : ℝ => (K / vacuumSliceLambda pc H₀ ε t) ^ ((4 : ℝ) / 9)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 4 / 9)).comp ht_base
    refine ht_rpow.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hL : 0 < vacuumSliceLambda pc H₀ ε t := (hpos_all t ht).2
    rw [Cosmology.maxCosmicRe_eq pc hL]
    congr 1
    dsimp [K]
    ring
  exact ⟨hpos_all, hq, hw, ht_Lam, ht_Re⟩

/-! ### Part 2B: Gauss–Codazzi Slice Weyl Projection Reversal vs. Green–Wald Container -/

/-- **Sign-Reversal Inequality (Bulk Weyl vs. WEC):** For `ρ_E < 0 ≤ ρ_GW` and traceless
    `p = ρ / 3`, `-(4πG/3)(ρ_GW + 3 p_GW) ≤ 0 < -(4πG/3)(ρ_E + 3 p_E)`. *(Scope note: algebraic sign
    comparison only; does not formalize the Gauss–Codazzi brane projection equations.)* -/
theorem gaussCodazzi_weyl_reverses_greenWald {G ρ_E p_E ρ_GW p_GW : ℝ}
    (hG : 0 < G) (hE_neg : ρ_E < 0) (htrace_E : p_E = ρ_E / 3)
    (hGW_nonneg : 0 ≤ ρ_GW) (htrace_GW : p_GW = ρ_GW / 3) :
    (ρ_E + 3 * p_E = 2 * ρ_E ∧ ρ_E + 3 * p_E < 0) ∧
    0 < -(4 * Real.pi * G / 3) * (ρ_E + 3 * p_E) ∧
    -(4 * Real.pi * G / 3) * (ρ_GW + 3 * p_GW) ≤ 0 ∧
    -(4 * Real.pi * G / 3) * (ρ_GW + 3 * p_GW) < -(4 * Real.pi * G / 3) * (ρ_E + 3 * p_E) := by
  have hpi := Real.pi_pos
  have hE_sum : ρ_E + 3 * p_E = 2 * ρ_E := by rw [htrace_E]; ring
  have hGW_sum : ρ_GW + 3 * p_GW = 2 * ρ_GW := by rw [htrace_GW]; ring
  have hneg_E : 0 < -ρ_E := neg_pos.mpr hE_neg
  have hc_pos : 0 < 4 * Real.pi * G / 3 := by positivity
  have hslice_pos : 0 < -(4 * Real.pi * G / 3) * (ρ_E + 3 * p_E) := by
    rw [hE_sum]
    have hprod : 0 < (4 * Real.pi * G / 3) * (2 * (-ρ_E)) := by positivity
    linarith
  have hgw_nonpos : -(4 * Real.pi * G / 3) * (ρ_GW + 3 * p_GW) ≤ 0 := by
    rw [hGW_sum]
    have hprod : 0 ≤ (4 * Real.pi * G / 3) * (2 * ρ_GW) := by positivity
    linarith
  exact ⟨⟨hE_sum, by linarith⟩, hslice_pos, hgw_nonpos, by linarith⟩

/-! ### Part 1C: Exact Closed-Form Matter + Slice Cosmology (`p = 0`, Conserved Dust, Constant `ε`) -/

/-- Exact closed-form expansion rate `H(a)²` for flat FLRW with conserved dust (`ρ ∝ a⁻³`,
    `p = 0`) and constant dimensionless horizon irreversibility `ε = σ_irr / (H N_A) ≠ 3`:
    `H(a)² = H₀² ( (Ωm₀ / (1 - ε/3)) a⁻³ + (1 - Ωm₀ / (1 - ε/3)) a^(-ε) )`. -/
def matterSliceH2 (H₀ Ωm₀ ε a : ℝ) : ℝ :=
  H₀ ^ 2 * ((Ωm₀ / (1 - ε / 3)) * a ^ (-3 : ℝ) + (1 - Ωm₀ / (1 - ε / 3)) * a ^ (-ε))

/-- Exact effective cosmological term `Λ_eff(a) = (3 / c²)(H(a)² - H₀² Ωm₀ a⁻³)` along
    the Matter + Slice solution. -/
def matterSliceLambda (pc : BlackHole.PhysicalConstants) (H₀ Ωm₀ ε a : ℝ) : ℝ :=
  (3 / pc.c ^ 2) * (matterSliceH2 H₀ Ωm₀ ε a - H₀ ^ 2 * Ωm₀ * a ^ (-3 : ℝ))

/-- Effective dark-energy fraction `Ω_Λ(a) = (H(a)² - H₀² Ωm₀ a⁻³) / H(a)²`. -/
def matterSliceOmegaLambda (H₀ Ωm₀ ε a : ℝ) : ℝ :=
  (matterSliceH2 H₀ Ωm₀ ε a - H₀ ^ 2 * Ωm₀ * a ^ (-3 : ℝ)) / matterSliceH2 H₀ Ωm₀ ε a

/-- Effective dark-energy equation of state `w_DE(a) = -1 + ε / (3 Ω_Λ(a))`. -/
def matterSliceEOS (H₀ Ωm₀ ε a : ℝ) : ℝ :=
  -1 + ε / (3 * matterSliceOmegaLambda H₀ Ωm₀ ε a)

theorem matterSliceH2_at_one (H₀ Ωm₀ ε : ℝ) :
    matterSliceH2 H₀ Ωm₀ ε 1 = H₀ ^ 2 := by
  unfold matterSliceH2
  simp [Real.one_rpow]

theorem matterSliceH2_zero_defect (H₀ Ωm₀ a : ℝ) :
    matterSliceH2 H₀ Ωm₀ 0 a = H₀ ^ 2 * (Ωm₀ * a ^ (-3 : ℝ) + (1 - Ωm₀)) := by
  unfold matterSliceH2
  simp

theorem hasDerivAt_matterSliceH2 {H₀ Ωm₀ ε a : ℝ} (ha : 0 < a) :
    HasDerivAt (matterSliceH2 H₀ Ωm₀ ε)
      (H₀ ^ 2 * ((Ωm₀ / (1 - ε / 3)) * ((-3 : ℝ) * a ^ ((-3 : ℝ) - 1)) +
        (1 - Ωm₀ / (1 - ε / 3)) * ((-ε) * a ^ (-ε - 1)))) a := by
  have h1 : HasDerivAt (fun x : ℝ => x ^ (-3 : ℝ)) ((-3 : ℝ) * a ^ ((-3 : ℝ) - 1)) a := by
    simpa using Real.hasDerivAt_rpow_const (p := (-3 : ℝ)) (Or.inl ha.ne')
  have h2 : HasDerivAt (fun x : ℝ => x ^ (-ε)) ((-ε) * a ^ (-ε - 1)) a := by
    simpa using Real.hasDerivAt_rpow_const (p := (-ε)) (Or.inl ha.ne')
  have hs1 := h1.const_mul (Ωm₀ / (1 - ε / 3))
  have hs2 := h2.const_mul (1 - Ωm₀ / (1 - ε / 3))
  have hsum := (hs1.add hs2).const_mul (H₀ ^ 2)
  exact hsum

/-- Exact ODE verification: `(d/da)(H²) * a + ε H² = -3 H₀² Ωm₀ a⁻³`. -/
theorem matterSliceH2_solves_ode {H₀ Ωm₀ ε a : ℝ} (hε3 : ε ≠ 3) (ha : 0 < a) :
    a * deriv (matterSliceH2 H₀ Ωm₀ ε) a + ε * matterSliceH2 H₀ Ωm₀ ε a =
      -3 * H₀ ^ 2 * Ωm₀ * a ^ (-3 : ℝ) := by
  rw [(hasDerivAt_matterSliceH2 ha).deriv]
  have hr1 : a * a ^ ((-3 : ℝ) - 1) = a ^ (-3 : ℝ) := by
    rw [Real.rpow_sub ha, Real.rpow_one]
    field_simp [ha.ne']
  have hr2 : a * a ^ (-ε - 1) = a ^ (-ε) := by
    rw [Real.rpow_sub ha, Real.rpow_one]
    field_simp [ha.ne']
  have hden : 1 - ε / 3 ≠ 0 := fun h => hε3 (by linarith)
  unfold matterSliceH2
  calc
    a * (H₀ ^ 2 * (Ωm₀ / (1 - ε / 3) * ((-3 : ℝ) * a ^ ((-3 : ℝ) - 1)) +
        (1 - Ωm₀ / (1 - ε / 3)) * (-ε * a ^ (-ε - 1)))) +
        ε * (H₀ ^ 2 * (Ωm₀ / (1 - ε / 3) * a ^ (-3 : ℝ) +
          (1 - Ωm₀ / (1 - ε / 3)) * a ^ (-ε)))
        = H₀ ^ 2 * (Ωm₀ / (1 - ε / 3) * (-3 * (a * a ^ ((-3 : ℝ) - 1))) +
            (1 - Ωm₀ / (1 - ε / 3)) * (-ε * (a * a ^ (-ε - 1))) +
            ε * (Ωm₀ / (1 - ε / 3) * a ^ (-3 : ℝ) +
              (1 - Ωm₀ / (1 - ε / 3)) * a ^ (-ε))) := by ring
    _ = H₀ ^ 2 * (Ωm₀ / (1 - ε / 3) * (-3 + ε) * a ^ (-3 : ℝ)) := by
          rw [hr1, hr2]; ring
    _ = -3 * H₀ ^ 2 * Ωm₀ * a ^ (-3 : ℝ) := by
          field_simp [hden]
          ring

private theorem matterSliceOmegaLambda_eq_one_sub {H₀ Ωm₀ ε a : ℝ}
    (hH₀ : 0 < H₀) (hΩ : 0 < Ωm₀) (hε : 0 < ε) (hsub : ε < 3 * (1 - Ωm₀)) (ha : 0 < a) :
    let A := Ωm₀ / (1 - ε / 3)
    let B := 1 - A
    let r := (B / A) * a ^ (3 - ε)
    matterSliceH2 H₀ Ωm₀ ε a = H₀ ^ 2 * A * a ^ (-3 : ℝ) * (1 + r) ∧
    matterSliceOmegaLambda H₀ Ωm₀ ε a = 1 - (1 - ε / 3) / (1 + r) := by
  intro A B r
  have h1ε : 0 < 1 - ε / 3 := by linarith
  have hA_pos : 0 < A := div_pos hΩ h1ε
  have ha_pow : a ^ (-3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
  have hr_nonneg : 0 ≤ r := by
    have hB_pos : 0 < B := by
      dsimp [B, A]
      rw [sub_pos, div_lt_one h1ε]
      linarith
    have hapow : 0 < a ^ (3 - ε) := Real.rpow_pos_of_pos ha _
    dsimp [r]
    positivity
  have h1r_ne : 1 + r ≠ 0 := by linarith
  have har : a ^ (-3 : ℝ) * r = (B / A) * a ^ (-ε) := by
    dsimp [r]
    have hadd : a ^ (-3 : ℝ) * a ^ (3 - ε) = a ^ (-ε) := by
      rw [← Real.rpow_add ha]
      congr 1
      ring
    calc
      a ^ (-3 : ℝ) * (B / A * a ^ (3 - ε)) = (B / A) * (a ^ (-3 : ℝ) * a ^ (3 - ε)) := by ring
      _ = (B / A) * a ^ (-ε) := by rw [hadd]
  have hH2_eq : matterSliceH2 H₀ Ωm₀ ε a = H₀ ^ 2 * A * a ^ (-3 : ℝ) * (1 + r) := by
    unfold matterSliceH2
    calc
      H₀ ^ 2 * (Ωm₀ / (1 - ε / 3) * a ^ (-3 : ℝ) + (1 - Ωm₀ / (1 - ε / 3)) * a ^ (-ε))
          = H₀ ^ 2 * (A * a ^ (-3 : ℝ) + B * a ^ (-ε)) := rfl
      _ = H₀ ^ 2 * A * a ^ (-3 : ℝ) + H₀ ^ 2 * A * ((B / A) * a ^ (-ε)) := by
            field_simp [hA_pos.ne']
      _ = H₀ ^ 2 * A * a ^ (-3 : ℝ) + H₀ ^ 2 * A * (a ^ (-3 : ℝ) * r) := by rw [← har]
      _ = H₀ ^ 2 * A * a ^ (-3 : ℝ) * (1 + r) := by ring
  have hOm_eq : matterSliceOmegaLambda H₀ Ωm₀ ε a = 1 - (1 - ε / 3) / (1 + r) := by
    unfold matterSliceOmegaLambda
    have hnum : matterSliceH2 H₀ Ωm₀ ε a - H₀ ^ 2 * Ωm₀ * a ^ (-3 : ℝ) =
        H₀ ^ 2 * A * a ^ (-3 : ℝ) * (ε / 3 + r) := by
      rw [hH2_eq]
      have hOm : Ωm₀ = A * (1 - ε / 3) := by
        dsimp [A]
        exact (div_mul_cancel₀ Ωm₀ h1ε.ne').symm
      rw [hOm]
      ring
    rw [hnum, hH2_eq]
    have hpref_ne : H₀ ^ 2 * A * a ^ (-3 : ℝ) ≠ 0 := by positivity
    calc
      H₀ ^ 2 * A * a ^ (-3 : ℝ) * (ε / 3 + r) / (H₀ ^ 2 * A * a ^ (-3 : ℝ) * (1 + r))
          = (ε / 3 + r) / (1 + r) := by field_simp [hpref_ne, h1r_ne]
      _ = (1 + r - (1 - ε / 3)) / (1 + r) := by congr 1; ring
      _ = 1 - (1 - ε / 3) / (1 + r) := by rw [sub_div, div_self h1r_ne]
  exact ⟨hH2_eq, hOm_eq⟩

/-- **Geometric-vs-Clustering Matter Split (Exact Matter + Slice Solution):**
    For `0 < H₀`, `0 < Ωm₀`, and `0 < ε < 3 (1 - Ωm₀)`:
    1. The apparent high-`z` geometric `a⁻³` weight `Ωm₀ / (1 - ε/3)` strictly exceeds true
       4D clustering matter `Ωm₀` (`Ω_m,geom > Ω_m,4D`),
    2. The residual slice power-law amplitude `1 - Ωm₀ / (1 - ε/3)` is strictly positive,
    3. `Λ_eff(a)` decomposes into a tracking `a⁻³` piece plus an `a^(-ε)` dark-energy tail,
    4. For every `a > 0`, `H(a)² > 0`, `Λ_eff(a) > 0`, and `ε / 3 < Ω_Λ(a) < 1`. -/
theorem matterSlice_geom_vs_clustering_split (pc : BlackHole.PhysicalConstants)
    {H₀ Ωm₀ ε : ℝ} (hH₀ : 0 < H₀) (hΩ : 0 < Ωm₀) (hε : 0 < ε) (hsub : ε < 3 * (1 - Ωm₀)) :
    Ωm₀ < Ωm₀ / (1 - ε / 3) ∧
    0 < 1 - Ωm₀ / (1 - ε / 3) ∧
    (∀ a : ℝ, matterSliceLambda pc H₀ Ωm₀ ε a =
      (3 * H₀ ^ 2 / pc.c ^ 2) *
        (((ε / 3) / (1 - ε / 3)) * Ωm₀ * a ^ (-3 : ℝ) +
          (1 - Ωm₀ / (1 - ε / 3)) * a ^ (-ε))) ∧
    (∀ a : ℝ, 0 < a →
      0 < matterSliceH2 H₀ Ωm₀ ε a ∧
      0 < matterSliceLambda pc H₀ Ωm₀ ε a ∧
      ε / 3 < matterSliceOmegaLambda H₀ Ωm₀ ε a ∧
      matterSliceOmegaLambda H₀ Ωm₀ ε a < 1) := by
  have h1ε : 0 < 1 - ε / 3 := by linarith
  have h1ε_lt : 1 - ε / 3 < 1 := by linarith
  have hgeom : Ωm₀ < Ωm₀ / (1 - ε / 3) := (lt_div_iff₀ h1ε).mpr (by nlinarith)
  have hres : 0 < 1 - Ωm₀ / (1 - ε / 3) := by
    rw [sub_pos, div_lt_one h1ε]
    linarith
  have hlam_eq : ∀ a : ℝ, matterSliceLambda pc H₀ Ωm₀ ε a =
      (3 * H₀ ^ 2 / pc.c ^ 2) *
        (((ε / 3) / (1 - ε / 3)) * Ωm₀ * a ^ (-3 : ℝ) +
          (1 - Ωm₀ / (1 - ε / 3)) * a ^ (-ε)) := by
    intro a
    have h3ε : 3 - ε ≠ 0 := by linarith
    have hc : pc.c ≠ 0 := pc.hc.ne'
    unfold matterSliceLambda matterSliceH2
    field_simp [h1ε.ne', h3ε, hc]
    ring
  refine ⟨hgeom, hres, hlam_eq, fun a ha => ?_⟩
  obtain ⟨hH2_eq, hOm_eq⟩ := matterSliceOmegaLambda_eq_one_sub hH₀ hΩ hε hsub ha
  let A := Ωm₀ / (1 - ε / 3)
  let B := 1 - A
  let r := (B / A) * a ^ (3 - ε)
  have hA_pos : 0 < A := div_pos hΩ h1ε
  have hB_pos : 0 < B := hres
  have hr_pos : 0 < r := by
    have hapow : 0 < a ^ (3 - ε) := Real.rpow_pos_of_pos ha _
    dsimp [r]
    positivity
  have hH2_pos : 0 < matterSliceH2 H₀ Ωm₀ ε a := by
    rw [hH2_eq]
    have ha3 : 0 < a ^ (-3 : ℝ) := Real.rpow_pos_of_pos ha _
    positivity
  have hLam_pos : 0 < matterSliceLambda pc H₀ Ωm₀ ε a := by
    rw [hlam_eq]
    have hc := pc.hc
    have ha3 : 0 < a ^ (-3 : ℝ) := Real.rpow_pos_of_pos ha _
    have hae : 0 < a ^ (-ε) := Real.rpow_pos_of_pos ha _
    positivity
  have hOm_gt : ε / 3 < matterSliceOmegaLambda H₀ Ωm₀ ε a := by
    rw [hOm_eq]
    have hdiv : (1 - ε / 3) / (1 + r) < 1 - ε / 3 := by
      rw [div_lt_iff₀ (by linarith)]
      nlinarith
    dsimp [r, B, A] at hdiv
    linarith
  have hOm_lt : matterSliceOmegaLambda H₀ Ωm₀ ε a < 1 := by
    rw [hOm_eq]
    have hdiv_pos : 0 < (1 - ε / 3) / (1 + r) := by positivity
    dsimp [r, B, A] at hdiv_pos
    linarith
  exact ⟨hH2_pos, hLam_pos, hOm_gt, hOm_lt⟩

/-- **Constant-`ε` Monotonicity & Early/Late Limits:**
    For `H₀ > 0`, `Ωm₀ > 0`, and `0 < ε < 3 (1 - Ωm₀)`:
    1. `matterSliceOmegaLambda H₀ Ωm₀ ε` is strictly increasing (`StrictMonoOn`) on `(0, ∞)` and
       `matterSliceEOS H₀ Ωm₀ ε` is strictly decreasing (`StrictAntiOn`) on `(0, ∞)`
       *(strict monotonicity alone does not compute a derivative or fitted CPL coefficient `wₐ`,
       though a strictly decreasing `w_DE(a)` has the opposite qualitative trend from a CPL fit
       with `wₐ < 0`)*;
    2. `-1 + ε/3 < matterSliceEOS H₀ Ωm₀ ε a < 0` for all `a > 0`;
    3. Late-time limit: `Ω_Λ(a) → 1` and `w_DE(a) → -1 + ε/3` as `a → ∞`;
    4. Early-time limit: `Ω_Λ(a) → ε/3` and `w_DE(a) → 0` as `a → 0⁺`. -/
theorem matterSlice_freezing_and_attractors
    {H₀ Ωm₀ ε : ℝ} (hH₀ : 0 < H₀) (hΩ : 0 < Ωm₀) (hε : 0 < ε) (hsub : ε < 3 * (1 - Ωm₀)) :
    StrictMonoOn (matterSliceOmegaLambda H₀ Ωm₀ ε) (Ioi 0) ∧
    StrictAntiOn (matterSliceEOS H₀ Ωm₀ ε) (Ioi 0) ∧
    (∀ a : ℝ, 0 < a → -1 + ε / 3 < matterSliceEOS H₀ Ωm₀ ε a ∧
      matterSliceEOS H₀ Ωm₀ ε a < 0) ∧
    (Tendsto (matterSliceOmegaLambda H₀ Ωm₀ ε) atTop (𝓝 1) ∧
      Tendsto (matterSliceEOS H₀ Ωm₀ ε) atTop (𝓝 (-1 + ε / 3))) ∧
    (Tendsto (matterSliceOmegaLambda H₀ Ωm₀ ε) (𝓝[>] 0) (𝓝 (ε / 3)) ∧
      Tendsto (matterSliceEOS H₀ Ωm₀ ε) (𝓝[>] 0) (𝓝 0)) := by
  have h1ε : 0 < 1 - ε / 3 := by linarith
  have h3ε : 0 < 3 - ε := by linarith
  let A := Ωm₀ / (1 - ε / 3)
  let B := 1 - A
  have hA_pos : 0 < A := div_pos hΩ h1ε
  have hB_pos : 0 < B := by dsimp [B, A]; rw [sub_pos, div_lt_one h1ε]; linarith
  have hBA_pos : 0 < B / A := div_pos hB_pos hA_pos
  let r : ℝ → ℝ := fun a => (B / A) * a ^ (3 - ε)
  have hr_pos : ∀ a : ℝ, 0 < a → 0 < r a := fun a ha => by
    have : 0 < a ^ (3 - ε) := Real.rpow_pos_of_pos ha _
    dsimp [r]; positivity
  have hOm_mono : StrictMonoOn (matterSliceOmegaLambda H₀ Ωm₀ ε) (Ioi 0) := by
    intro a ha b hb hab
    rw [(matterSliceOmegaLambda_eq_one_sub hH₀ hΩ hε hsub ha).2,
        (matterSliceOmegaLambda_eq_one_sub hH₀ hΩ hε hsub hb).2]
    have hrpow : a ^ (3 - ε) < b ^ (3 - ε) := Real.rpow_lt_rpow ha.le hab h3ε
    have hr_lt : r a < r b := mul_lt_mul_of_pos_left hrpow hBA_pos
    have hra_pos := hr_pos a ha
    have hfrac : (1 - ε / 3) / (1 + r b) < (1 - ε / 3) / (1 + r a) :=
      div_lt_div_of_pos_left h1ε (by linarith) (by linarith)
    dsimp [r, B, A] at hfrac
    linarith
  have hOm_range : ∀ a : ℝ, 0 < a → ε / 3 < matterSliceOmegaLambda H₀ Ωm₀ ε a ∧
      matterSliceOmegaLambda H₀ Ωm₀ ε a < 1 := by
    intro a ha
    rw [(matterSliceOmegaLambda_eq_one_sub hH₀ hΩ hε hsub ha).2]
    have hra := hr_pos a ha
    have hdiv : (1 - ε / 3) / (1 + r a) < 1 - ε / 3 := by
      rw [div_lt_iff₀ (by linarith)]; nlinarith
    have hdiv_pos : 0 < (1 - ε / 3) / (1 + r a) := by positivity
    dsimp [r, B, A] at hdiv hdiv_pos
    exact ⟨by linarith, by linarith⟩
  have hw_anti : StrictAntiOn (matterSliceEOS H₀ Ωm₀ ε) (Ioi 0) := by
    intro a ha b hb hab
    unfold matterSliceEOS
    have hOm_lt := hOm_mono ha hb hab
    have hOm_a := (hOm_range a ha).1
    have hdiv : ε / (3 * matterSliceOmegaLambda H₀ Ωm₀ ε b) <
        ε / (3 * matterSliceOmegaLambda H₀ Ωm₀ ε a) :=
      div_lt_div_of_pos_left hε (by linarith) (by linarith)
    linarith
  have hw_range : ∀ a : ℝ, 0 < a → -1 + ε / 3 < matterSliceEOS H₀ Ωm₀ ε a ∧
      matterSliceEOS H₀ Ωm₀ ε a < 0 := by
    intro a ha
    unfold matterSliceEOS
    obtain ⟨hgt, hlt⟩ := hOm_range a ha
    have hlow : ε / 3 < ε / (3 * matterSliceOmegaLambda H₀ Ωm₀ ε a) := by
      calc
        ε / 3 = ε / (3 * 1) := by ring
        _ < ε / (3 * matterSliceOmegaLambda H₀ Ωm₀ ε a) :=
          div_lt_div_of_pos_left hε (by linarith) (by linarith)
    have hhigh : ε / (3 * matterSliceOmegaLambda H₀ Ωm₀ ε a) < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    exact ⟨by linarith, by linarith⟩
  have hOm_atTop : Tendsto (matterSliceOmegaLambda H₀ Ωm₀ ε) atTop (𝓝 1) := by
    have ht_rpow : Tendsto (fun a : ℝ => a ^ (3 - ε)) atTop atTop := tendsto_rpow_atTop h3ε
    have ht_r : Tendsto r atTop atTop := Filter.Tendsto.const_mul_atTop hBA_pos ht_rpow
    have ht_1r : Tendsto (fun a : ℝ => 1 + r a) atTop atTop := by
      simpa [add_comm] using ht_r.atTop_add tendsto_const_nhds
    have ht_inv : Tendsto (fun a : ℝ => (1 - ε / 3) / (1 + r a)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun a : ℝ => (1 - ε / 3) * (1 + r a)⁻¹) atTop (𝓝 0) := by
        simpa [mul_zero] using (tendsto_inv_atTop_zero.comp ht_1r).const_mul (1 - ε / 3)
      exact h0.congr fun a => (div_eq_mul_inv _ _).symm
    have ht_sub : Tendsto (fun a : ℝ => 1 - (1 - ε / 3) / (1 + r a)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ht_inv
    refine ht_sub.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun a ha => ?_)
    exact (matterSliceOmegaLambda_eq_one_sub hH₀ hΩ hε hsub ha).2.symm
  have hw_atTop : Tendsto (matterSliceEOS H₀ Ωm₀ ε) atTop (𝓝 (-1 + ε / 3)) := by
    have ht_den : Tendsto (fun a : ℝ => 3 * matterSliceOmegaLambda H₀ Ωm₀ ε a) atTop (𝓝 3) := by
      simpa using hOm_atTop.const_mul 3
    have ht_div : Tendsto (fun a : ℝ => ε / (3 * matterSliceOmegaLambda H₀ Ωm₀ ε a))
        atTop (𝓝 (ε / 3)) :=
      (tendsto_const_nhds (x := ε)).div ht_den (by norm_num)
    exact ((tendsto_const_nhds (x := (-1 : ℝ))).add ht_div).congr fun _ => rfl
  have hOm_zero : Tendsto (matterSliceOmegaLambda H₀ Ωm₀ ε) (𝓝[>] 0) (𝓝 (ε / 3)) := by
    have ht_rpow0 : Tendsto (fun a : ℝ => a ^ (3 - ε)) (𝓝 0) (𝓝 0) := by
      simpa [Real.zero_rpow h3ε.ne'] using (Real.continuous_rpow_const h3ε.le).tendsto 0
    have ht_rpow : Tendsto (fun a : ℝ => a ^ (3 - ε)) (𝓝[>] 0) (𝓝 0) :=
      ht_rpow0.mono_left nhdsWithin_le_nhds
    have ht_r : Tendsto r (𝓝[>] 0) (𝓝 0) := by
      simpa [r, mul_zero] using ht_rpow.const_mul (B / A)
    have ht_1r : Tendsto (fun a : ℝ => 1 + r a) (𝓝[>] 0) (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add ht_r
    have ht_frac : Tendsto (fun a : ℝ => (1 - ε / 3) / (1 + r a)) (𝓝[>] 0) (𝓝 (1 - ε / 3)) := by
      convert (tendsto_const_nhds (x := 1 - ε / 3)).div ht_1r one_ne_zero using 1
      simp
    have ht_sub : Tendsto (fun a : ℝ => 1 - (1 - ε / 3) / (1 + r a)) (𝓝[>] 0) (𝓝 (ε / 3)) := by
      convert (tendsto_const_nhds (x := (1 : ℝ))).sub ht_frac using 2
      ring
    refine ht_sub.congr' (eventually_mem_nhdsWithin.mono fun a ha => ?_)
    exact (matterSliceOmegaLambda_eq_one_sub hH₀ hΩ hε hsub ha).2.symm
  have hw_zero : Tendsto (matterSliceEOS H₀ Ωm₀ ε) (𝓝[>] 0) (𝓝 0) := by
    have ht_den : Tendsto (fun a : ℝ => 3 * matterSliceOmegaLambda H₀ Ωm₀ ε a) (𝓝[>] 0) (𝓝 ε) := by
      convert hOm_zero.const_mul 3 using 2
      ring
    have ht_div : Tendsto (fun a : ℝ => ε / (3 * matterSliceOmegaLambda H₀ Ωm₀ ε a))
        (𝓝[>] 0) (𝓝 1) := by
      convert (tendsto_const_nhds (x := ε)).div ht_den hε.ne' using 1
      simp [div_self hε.ne']
    have ht_add : Tendsto (fun a : ℝ => -1 + ε / (3 * matterSliceOmegaLambda H₀ Ωm₀ ε a))
        (𝓝[>] 0) (𝓝 (-1 + 1)) :=
      (tendsto_const_nhds (x := (-1 : ℝ))).add ht_div
    have ht_add0 : Tendsto (fun a : ℝ => -1 + ε / (3 * matterSliceOmegaLambda H₀ Ωm₀ ε a))
        (𝓝[>] 0) (𝓝 0) := by
      simpa [neg_add_cancel] using ht_add
    exact ht_add0.congr fun _ => rfl
  exact ⟨hOm_mono, hw_anti, hw_range, ⟨hOm_atTop, hw_atTop⟩, ⟨hOm_zero, hw_zero⟩⟩

/-! ### Part 1D: Dynamic `ε(t)` Thawing Criterion & CPL Phantom-Mirage Theorem -/

/-- **Log-derivative of `Ω_Λ(t)` under non-equilibrium horizon registration (`p = 0`, conserved 4D dust):**
    For `ε := σ_irr / (H(t) N_A(t))`,
    `Ω_Λ'(t) / (H(t) Ω_Λ(t)) = (1 - Ω_Λ(t)) (3 - ε / Ω_Λ(t)) = -3 w_DE(t) (1 - Ω_Λ(t))`. -/
theorem dynamic_omegaLambda_log_deriv {Cell : Type*}
    {pc : BlackHole.PhysicalConstants} (U : DiffFLRW pc) (t : ℝ)
    (reg : Registration.Registrar Cell)
    (hTemp : reg.kT = (Cosmology.apparentBath U.toFLRWHistory t).kT)
    (σ_irr : ℝ)
    (hBalance : reg.minHeat (deriv (Cosmology.apparentBits U.toFLRWHistory) t) =
      Cosmology.apparentHeatFlux U.toFLRWHistory t + reg.minHeat σ_irr)
    (hcont : continuityLeak U t = 0)
    (hp : U.p t = 0)
    (hLam : 0 < effectiveLambda U t) :
    let ε : ℝ := σ_irr / (U.H t * Cosmology.apparentBits U.toFLRWHistory t)
    HasDerivAt (omegaLambda U)
      (U.H t * omegaLambda U t * ((1 - omegaLambda U t) * (3 - ε / omegaLambda U t))) t ∧
    deriv (omegaLambda U) t / (U.H t * omegaLambda U t) =
      (1 - omegaLambda U t) * (3 - ε / omegaLambda U t) ∧
    deriv (omegaLambda U) t / (U.H t * omegaLambda U t) =
      -3 * effectiveDarkEnergyEOS U t * (1 - omegaLambda U t) := by
  intro ε
  have hc : pc.c ≠ 0 := pc.hc.ne'
  have hc_pos := pc.hc
  have hH_pos := U.hH_pos t
  have hH : U.H t ≠ 0 := hH_pos.ne'
  have hbits_pos := apparentBits_pos U.toFLRWHistory t
  have hbits : Cosmology.apparentBits U.toFLRWHistory t ≠ 0 := hbits_pos.ne'
  have hOm_pos : 0 < omegaLambda U t := by
    unfold omegaLambda
    positivity
  have hOm_ne : omegaLambda U t ≠ 0 := hOm_pos.ne'
  have hLam_deriv := hasDerivAt_effectiveLambda_of_noneq U reg hTemp σ_irr hBalance
  have hnum :
      HasDerivAt (fun s : ℝ => effectiveLambda U s * pc.c ^ 2)
        ((-(8 * Real.pi * pc.G / pc.c ^ 2) * continuityLeak U t -
          (3 * (U.H t) ^ 2 / pc.c ^ 2) * (σ_irr / Cosmology.apparentBits U.toFLRWHistory t)) *
          pc.c ^ 2) t :=
    hLam_deriv.mul_const (pc.c ^ 2)
  have hden : HasDerivAt (fun s : ℝ => 3 * (U.H s) ^ 2) (3 * (2 * U.H t * U.H' t)) t := by
    have hsq : HasDerivAt (fun s : ℝ => (U.H s) ^ 2) (2 * U.H t * U.H' t) t := by
      convert (U.hH_deriv t).pow 2 using 1
      ring
    exact hsq.const_mul 3
  have hden_ne : 3 * (U.H t) ^ 2 ≠ 0 := by positivity
  have hdiv := hnum.div hden hden_ne
  have hRay :=
    (noneq_registration_iff_modified_raychaudhuri U.toFLRWHistory t reg hTemp σ_irr).mp hBalance
  have h8ρ : 8 * Real.pi * pc.G / 3 * U.ρ t = (U.H t) ^ 2 * (1 - omegaLambda U t) := by
    unfold omegaLambda effectiveLambda
    field_simp [hc, hH]
    ring
  have hH'_eq :
      U.H' t = -(3 / 2) * (U.H t) ^ 2 * (1 - omegaLambda U t) -
        (1 / 2) * (U.H t) ^ 2 * ε := by
    rw [hRay, hp]
    dsimp [ε]
    have hneg4ρ : -4 * Real.pi * pc.G * (U.ρ t + 0 / pc.c ^ 2) =
        -(3 / 2) * (8 * Real.pi * pc.G / 3 * U.ρ t) := by ring
    rw [hneg4ρ, h8ρ]
    field_simp [hH, hbits]
  have hOm_deriv :
      HasDerivAt (omegaLambda U)
        (U.H t * omegaLambda U t * ((1 - omegaLambda U t) * (3 - ε / omegaLambda U t))) t := by
    convert hdiv using 1
    · ext s; rfl
    · rw [hcont, hH'_eq]
      have hLam_eq : effectiveLambda U t * pc.c ^ 2 = 3 * (U.H t) ^ 2 * omegaLambda U t := by
        unfold omegaLambda
        field_simp [hH]
      rw [hLam_eq]
      dsimp [ε]
      field_simp [hc, hH, hbits, hOm_ne]
      ring
  have hlog1 :
      deriv (omegaLambda U) t / (U.H t * omegaLambda U t) =
        (1 - omegaLambda U t) * (3 - ε / omegaLambda U t) := by
    rw [hOm_deriv.deriv]
    field_simp [hH, hOm_ne]
  have heos :
      effectiveDarkEnergyEOS U t = -1 + ε / (3 * omegaLambda U t) := by
    have hid := horizon_irreversibility_trilemma_identity U t reg hTemp σ_irr hBalance
    rw [hcont, mul_zero, add_zero] at hid
    unfold effectiveDarkEnergyEOS omegaLambda
    rw [hid]
    dsimp [ε]
    field_simp [hc, hH, hbits, hLam.ne']
    ring
  have hlog2 :
      deriv (omegaLambda U) t / (U.H t * omegaLambda U t) =
        -3 * effectiveDarkEnergyEOS U t * (1 - omegaLambda U t) := by
    rw [hlog1, heos]
    ring
  exact ⟨hOm_deriv, hlog1, hlog2⟩

/-- **Dynamic `ε(t)` Thawing Criterion & CPL Phantom-Mirage Theorem (Pointwise Proxy `w_fn`):**
    *(Scope note: Because `hBalance` and `hcont` are assumed here only at a single
    instant `t`, `w_fn s := -1 + ε s / (3 Ω_Λ(s))` agrees with `effectiveDarkEnergyEOS U` at `s = t`
    rather than on a neighborhood `𝓝 t`. See `dynamic_slice_cpl_slope_and_mirage_exact` below for
    the exact neighborhood version differentiating `effectiveDarkEnergyEOS U` itself.)* -/
theorem dynamic_slice_cpl_slope_and_mirage {Cell : Type*}
    {pc : BlackHole.PhysicalConstants} (U : DiffFLRW pc) (t : ℝ)
    (reg : Registration.Registrar Cell)
    (hTemp : reg.kT = (Cosmology.apparentBath U.toFLRWHistory t).kT)
    (ε : ℝ → ℝ) {ε' : ℝ} (hε_deriv : HasDerivAt ε ε' t) (hε_pos : 0 < ε t)
    (hBalance : reg.minHeat (deriv (Cosmology.apparentBits U.toFLRWHistory) t) =
      Cosmology.apparentHeatFlux U.toFLRWHistory t +
        reg.minHeat (ε t * (U.H t * Cosmology.apparentBits U.toFLRWHistory t)))
    (hcont : continuityLeak U t = 0)
    (hp : U.p t = 0)
    (hLam : 0 < effectiveLambda U t) :
    let w_fn : ℝ → ℝ := fun s => -1 + ε s / (3 * omegaLambda U s)
    let w₀ : ℝ := w_fn t
    let wₐ : ℝ := -(deriv w_fn t / U.H t)
    let p_eff : ℝ := ε' / (U.H t * ε t)
    (w₀ = effectiveDarkEnergyEOS U t ∧ -1 < w₀) ∧
    wₐ = -(1 + w₀) * (p_eff + 3 * w₀ * (1 - omegaLambda U t)) ∧
    (wₐ < 0 ↔ -3 * w₀ * (1 - omegaLambda U t) < p_eff) ∧
    (w₀ + wₐ < -1 ↔ 1 - 3 * w₀ * (1 - omegaLambda U t) < p_eff) ∧
    (1 - 3 * w₀ * (1 - omegaLambda U t) < p_eff → -1 < w₀ ∧ wₐ < 0 ∧ w₀ + wₐ < -1) := by
  intro w_fn w₀ wₐ p_eff
  have hc_pos := pc.hc
  have hH_pos := U.hH_pos t
  have hH : U.H t ≠ 0 := hH_pos.ne'
  have hbits_pos := apparentBits_pos U.toFLRWHistory t
  have hbits : Cosmology.apparentBits U.toFLRWHistory t ≠ 0 := hbits_pos.ne'
  have hOm_pos : 0 < omegaLambda U t := by
    unfold omegaLambda
    positivity
  have hOm_ne : omegaLambda U t ≠ 0 := hOm_pos.ne'
  let σ_irr := ε t * (U.H t * Cosmology.apparentBits U.toFLRWHistory t)
  have hσ_pos : 0 < σ_irr := by dsimp [σ_irr]; positivity
  obtain ⟨hOm_deriv, hlog1, hlog2⟩ :=
    dynamic_omegaLambda_log_deriv U t reg hTemp σ_irr hBalance hcont hp hLam
  have hε_eq : σ_irr / (U.H t * Cosmology.apparentBits U.toFLRWHistory t) = ε t := by
    dsimp [σ_irr]
    field_simp [hH, hbits]
  have hw0_eos : w₀ = effectiveDarkEnergyEOS U t := by
    have heos := (thawing_eos_exact_and_ge_neg_one U t reg hTemp hσ_pos.le hBalance hcont hLam).1
    rw [heos, hε_eq]
  have hw0_gt : -1 < w₀ := by
    dsimp [w₀, w_fn]
    have hfrac : 0 < ε t / (3 * omegaLambda U t) := by positivity
    linarith
  have hw_deriv :
      HasDerivAt w_fn
        ((ε' * (3 * omegaLambda U t) -
          ε t * (3 * (U.H t * omegaLambda U t * ((1 - omegaLambda U t) * (3 - ε t / omegaLambda U t))))) /
          (3 * omegaLambda U t) ^ 2) t := by
    have hden_deriv :
        HasDerivAt (fun s : ℝ => 3 * omegaLambda U s)
          (3 * (U.H t * omegaLambda U t * ((1 - omegaLambda U t) * (3 - ε t / omegaLambda U t)))) t := by
      have hOm' := hOm_deriv
      rw [hε_eq] at hOm'
      exact hOm'.const_mul 3
    have hquot := hε_deriv.div hden_deriv (by positivity)
    have hadd := hquot.const_add (-1 : ℝ)
    exact hadd
  have hwa_eq : wₐ = -(1 + w₀) * (p_eff + 3 * w₀ * (1 - omegaLambda U t)) := by
    dsimp [wₐ, p_eff, w₀, w_fn]
    rw [hw_deriv.deriv]
    have h1w0 : 1 + (-1 + ε t / (3 * omegaLambda U t)) = ε t / (3 * omegaLambda U t) := by ring
    rw [h1w0]
    field_simp [hH, hOm_ne, hε_pos.ne']
    ring
  have h1w0_pos : 0 < 1 + w₀ := by linarith
  have hthaw_iff : wₐ < 0 ↔ -3 * w₀ * (1 - omegaLambda U t) < p_eff := by
    rw [hwa_eq]
    have heq :
        -(1 + w₀) * (p_eff + 3 * w₀ * (1 - omegaLambda U t)) < 0 ↔
          0 < (1 + w₀) * (p_eff + 3 * w₀ * (1 - omegaLambda U t)) := by
      constructor <;> intro h <;> linarith
    rw [heq, mul_pos_iff_of_pos_left h1w0_pos]
    constructor <;> intro h <;> linarith
  have hmirage_iff : w₀ + wₐ < -1 ↔ 1 - 3 * w₀ * (1 - omegaLambda U t) < p_eff := by
    rw [hwa_eq]
    have heq :
        w₀ + -(1 + w₀) * (p_eff + 3 * w₀ * (1 - omegaLambda U t)) < -1 ↔
          1 + w₀ < (1 + w₀) * (p_eff + 3 * w₀ * (1 - omegaLambda U t)) := by
      constructor <;> intro h <;> linarith
    rw [heq]
    calc
      1 + w₀ < (1 + w₀) * (p_eff + 3 * w₀ * (1 - omegaLambda U t))
          ↔ 1 * (1 + w₀) < (p_eff + 3 * w₀ * (1 - omegaLambda U t)) * (1 + w₀) := by
            simp [mul_comm]
      _ ↔ 1 < p_eff + 3 * w₀ * (1 - omegaLambda U t) := mul_lt_mul_iff_left₀ h1w0_pos
      _ ↔ 1 - 3 * w₀ * (1 - omegaLambda U t) < p_eff := by
            constructor <;> intro h <;> linarith
  refine ⟨⟨hw0_eos, hw0_gt⟩, hwa_eq, hthaw_iff, hmirage_iff, fun hmir => ?_⟩
  refine ⟨hw0_gt, ?_, hmirage_iff.mpr hmir⟩
  exact hthaw_iff.mpr (by linarith)

/-- **Exact Neighborhood Dynamic `ε(t)` Thawing & CPL Mirage (`dynamic_slice_cpl_slope_and_mirage_exact`):**
When the horizon balance, temperature matching, and matter conservation hold in a neighborhood `𝓝 t`
(with `ε > 0`, `Λ_eff > 0`, and `p = 0` at `t`), `effectiveDarkEnergyEOS U =ᶠ[𝓝 t] w_fn`, so
`deriv (effectiveDarkEnergyEOS U) t = deriv w_fn t`, and `wₐ = -(deriv (effectiveDarkEnergyEOS U) t / H(t))`
differentiates the actual effective equation of state `effectiveDarkEnergyEOS U` itself. -/
theorem dynamic_slice_cpl_slope_and_mirage_exact {Cell : Type*}
    {pc : BlackHole.PhysicalConstants} (U : DiffFLRW pc) (t : ℝ)
    (reg : ℝ → Registration.Registrar Cell)
    (hTempLocal : ∀ᶠ s in 𝓝 t, (reg s).kT = (Cosmology.apparentBath U.toFLRWHistory s).kT)
    (ε : ℝ → ℝ) {ε' : ℝ} (hε_deriv : HasDerivAt ε ε' t) (hε_pos : 0 < ε t)
    (hBalanceLocal : ∀ᶠ s in 𝓝 t,
      (reg s).minHeat (deriv (Cosmology.apparentBits U.toFLRWHistory) s) =
        Cosmology.apparentHeatFlux U.toFLRWHistory s +
          (reg s).minHeat (ε s * (U.H s * Cosmology.apparentBits U.toFLRWHistory s)))
    (hcontLocal : ∀ᶠ s in 𝓝 t, continuityLeak U s = 0)
    (hp : U.p t = 0)
    (hLam : 0 < effectiveLambda U t) :
    let w₀ : ℝ := effectiveDarkEnergyEOS U t
    let wₐ : ℝ := -(deriv (effectiveDarkEnergyEOS U) t / U.H t)
    let p_eff : ℝ := ε' / (U.H t * ε t)
    (-1 < w₀) ∧
    wₐ = -(1 + w₀) * (p_eff + 3 * w₀ * (1 - omegaLambda U t)) ∧
    (wₐ < 0 ↔ -3 * w₀ * (1 - omegaLambda U t) < p_eff) ∧
    (w₀ + wₐ < -1 ↔ 1 - 3 * w₀ * (1 - omegaLambda U t) < p_eff) ∧
    (1 - 3 * w₀ * (1 - omegaLambda U t) < p_eff → -1 < w₀ ∧ wₐ < 0 ∧ w₀ + wₐ < -1) := by
  have hε_cont : ContinuousAt ε t := hε_deriv.continuousAt
  have hε_ev : ∀ᶠ s in 𝓝 t, 0 < ε s := hε_cont.eventually (Ioi_mem_nhds hε_pos)
  have hLam_cont : ContinuousAt (effectiveLambda U) t := by
    have hH : DifferentiableAt ℝ U.H t := (U.hH_deriv t).differentiableAt
    have hρ : DifferentiableAt ℝ U.ρ t := (U.hρ_deriv t).differentiableAt
    have hdiff : DifferentiableAt ℝ (effectiveLambda U) t := by
      unfold effectiveLambda
      exact (((hH.pow 2).sub (hρ.const_mul _)).const_mul _)
    exact hdiff.continuousAt
  have hLam_ev : ∀ᶠ s in 𝓝 t, 0 < effectiveLambda U s :=
    hLam_cont.eventually (Ioi_mem_nhds hLam)
  have hEq : effectiveDarkEnergyEOS U =ᶠ[𝓝 t]
      (fun s => -1 + ε s / (3 * omegaLambda U s)) := by
    filter_upwards [hTempLocal, hBalanceLocal, hcontLocal, hε_ev, hLam_ev] with s hTs hBs hCs hεs hLs
    have hσs : 0 ≤ ε s * (U.H s * Cosmology.apparentBits U.toFLRWHistory s) := by
      have hH := U.hH_pos s
      have hb := apparentBits_pos U.toFLRWHistory s
      positivity
    have heos := (thawing_eos_exact_and_ge_neg_one U s (reg s) hTs hσs hBs hCs hLs).1
    have hHne : U.H s ≠ 0 := (U.hH_pos s).ne'
    have hbne : Cosmology.apparentBits U.toFLRWHistory s ≠ 0 :=
      (apparentBits_pos U.toFLRWHistory s).ne'
    rw [heos]
    field_simp [hHne, hbne]
  have hderiv_eq :
      deriv (effectiveDarkEnergyEOS U) t =
        deriv (fun s => -1 + ε s / (3 * omegaLambda U s)) t :=
    hEq.deriv_eq
  have hT_t : (reg t).kT = (Cosmology.apparentBath U.toFLRWHistory t).kT := hTempLocal.self_of_nhds
  have hB_t :
      (reg t).minHeat (deriv (Cosmology.apparentBits U.toFLRWHistory) t) =
        Cosmology.apparentHeatFlux U.toFLRWHistory t +
          (reg t).minHeat (ε t * (U.H t * Cosmology.apparentBits U.toFLRWHistory t)) :=
    hBalanceLocal.self_of_nhds
  have hC_t : continuityLeak U t = 0 := hcontLocal.self_of_nhds
  have hbase :=
    dynamic_slice_cpl_slope_and_mirage U t (reg t) hT_t ε hε_deriv hε_pos hB_t hC_t hp hLam
  have hw0_eq : effectiveDarkEnergyEOS U t = -1 + ε t / (3 * omegaLambda U t) :=
    hbase.1.1.symm
  dsimp only at hbase ⊢
  rw [hw0_eq, hderiv_eq]
  exact ⟨hbase.1.2, hbase.2⟩

end

end Unification.SliceVsContainerDelta

#print axioms Unification.SliceVsContainerDelta.apparentBits_pos
#print axioms Unification.SliceVsContainerDelta.noneq_registration_iff_modified_raychaudhuri
#print axioms Unification.SliceVsContainerDelta.hasDerivAt_effectiveLambda_of_noneq
#print axioms Unification.SliceVsContainerDelta.horizon_irreversibility_trilemma_identity
#print axioms Unification.SliceVsContainerDelta.horizon_trilemma_no_go
#print axioms Unification.SliceVsContainerDelta.conserved_matter_forces_thawing_lambda
#print axioms Unification.SliceVsContainerDelta.thawing_eos_exact_and_ge_neg_one
#print axioms Unification.SliceVsContainerDelta.fixed_lambda_forces_4d_energy_leak
#print axioms Unification.SliceVsContainerDelta.ckn_bulk_to_horizon_vanishes
#print axioms Unification.SliceVsContainerDelta.green_wald_container_decelerates
#print axioms Unification.SliceVsContainerDelta.schur_complement_softening
#print axioms Unification.SliceVsContainerDelta.schur_complement_strict_softening
#print axioms Unification.SliceVsContainerDelta.slice_vs_container_sign_split
#print axioms Unification.SliceVsContainerDelta.coupled_slice_fails_autonomous_closure
#print axioms Unification.SliceVsContainerDelta.commonCause_zero_overlap_info_zero
#print axioms Unification.SliceVsContainerDelta.commonCause_info_le_log_card
#print axioms Unification.SliceVsContainerDelta.shared_whole_beats_container_diamond
#print axioms Unification.SliceVsContainerDelta.all_epoch_nonphantom_and_antitone_lambda
#print axioms Unification.SliceVsContainerDelta.all_epoch_strict_antitone_lambda
#print axioms Unification.SliceVsContainerDelta.cpl_nonphantom_iff_bounds
#print axioms Unification.SliceVsContainerDelta.phantom_requires_4d_matter_leakage
#print axioms Unification.SliceVsContainerDelta.hasDerivAt_vacuumSliceHubble
#print axioms Unification.SliceVsContainerDelta.hasDerivAt_vacuumSliceLambda
#print axioms Unification.SliceVsContainerDelta.vacuumSlice_exact_dynamics
#print axioms Unification.SliceVsContainerDelta.gaussCodazzi_weyl_reverses_greenWald
#print axioms Unification.SliceVsContainerDelta.matterSliceH2_at_one
#print axioms Unification.SliceVsContainerDelta.matterSliceH2_zero_defect
#print axioms Unification.SliceVsContainerDelta.hasDerivAt_matterSliceH2
#print axioms Unification.SliceVsContainerDelta.matterSliceH2_solves_ode
#print axioms Unification.SliceVsContainerDelta.matterSlice_geom_vs_clustering_split
#print axioms Unification.SliceVsContainerDelta.matterSlice_freezing_and_attractors
#print axioms Unification.SliceVsContainerDelta.dynamic_omegaLambda_log_deriv
#print axioms Unification.SliceVsContainerDelta.dynamic_slice_cpl_slope_and_mirage
#print axioms Unification.SliceVsContainerDelta.dynamic_slice_cpl_slope_and_mirage_exact
