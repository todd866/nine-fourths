import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NeuroImaging.Ontology

/-!
# Molecular Diffusion, Restricted Geometry, and Extracellular Tortuosity

This module formalizes Fick's laws, the free-diffusion Gaussian propagator and its exact
`2 d D t` mean squared displacement, the Einstein–Stokes relation, restricted diffusion
(exact finite-compartment model with proved short-time and long-time limits, plus the named
continuum hypothesis for parallel plates and spheres), and extracellular tortuosity and volume
fraction.

## Ontology reading

* **Flat vs restricted/branching geometry:** free diffusion in flat Euclidean `ℝ^d` spreads
  without bound (`MSD = 2 d D t`), whereas confining boundaries (membranes, parallel plates,
  spheres, and tortuous extracellular sheets) cap the long-time displacement so that a finite-time
  diffusion MRI measurement registers an apparent diffusivity `D_app(t) = MSD(t) / (2 d t)` that
  decays to zero at long diffusion times (`twoCompartmentApparentD_tendsto_zero`).
* **Coarse-grained ADC as a lossy record:** an apparent diffusion coefficient (ADC) voxel readout
  is a registration (`NeuroImaging.Ontology.ImageRegistration`) that collapses distinct
  `(D_free, λ)` microstructural pairs with the same ratio `D_free / λ²` into identical scalar
  records (`adc_not_injective_on_microstructure`).

## Standard sources (verified)

* A. Fick (1855), *Ueber Diffusion*, Annalen der Physik 170:59–86,
  DOI `10.1002/andp.18551700105`.
* A. Einstein (1905), *Über die von der molekularkinetischen Theorie der Wärme geforderte
  Bewegung von in ruhenden Flüssigkeiten suspendierten Teilchen*,
  Annalen der Physik 322:549–560, DOI `10.1002/andp.19053220806`.
* P. T. Callaghan (1991), *Principles of Nuclear Magnetic Resonance Microscopy*,
  Oxford University Press, ISBN `978-0-19-853944-5`,
  DOI `10.1093/oso/9780198539445.001.0001`.
* C. Nicholson and E. Syková (1998), *Extracellular space structure revealed by diffusion
  analysis*, Trends in Neurosciences 21:207–215, DOI `10.1016/S0166-2236(98)01261-2`.
* E. Syková and C. Nicholson (2008), *Diffusion in brain extracellular space*,
  Physiological Reviews 88:1277–1340, DOI `10.1152/physrev.00027.2007`.
-/

namespace NeuroImaging.Bio.Diffusion

open Filter MeasureTheory Topology
open scoped BigOperators
open NeuroImaging.Ontology

/-! ### 1. Fick's laws -/

/-- Fick's first law in 1D: diffusive flux `J = -D ∂c/∂x` (Fick 1855). -/
def fickFlux1D (D gradC : ℝ) : ℝ := -D * gradC

/-- Fick's first law in `d` dimensions: `J_i = -D (∇c)_i`. -/
def fickFluxND {d : ℕ} (D : ℝ) (gradC : Fin d → ℝ) : Fin d → ℝ :=
  fun i => -D * gradC i

/-- Fick's second law (1D diffusion PDE): `∂c/∂t = D ∂²c/∂x²` for `t > 0`. -/
def SatisfiesDiffusion1D (D : ℝ) (c : ℝ → ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ∀ x : ℝ,
    deriv (fun s => c s x) t = D * deriv (fun y => deriv (c t) y) x

/-! ### 2. Free-diffusion Gaussian propagator solves the diffusion equation -/

/-- 1D free-diffusion Gaussian propagator (fundamental solution of the heat/diffusion equation):
`G(D, t, x) = (4 π D t)^(-1/2) exp(-x² / (4 D t))`. -/
noncomputable def gaussianPropagator1D (D t x : ℝ) : ℝ :=
  (1 / Real.sqrt (4 * Real.pi * D * t)) * Real.exp (-(x ^ 2) / (4 * D * t))

theorem gaussianPropagator1D_pos {D t : ℝ} (hD : 0 < D) (ht : 0 < t) (x : ℝ) :
    0 < gaussianPropagator1D D t x := by
  unfold gaussianPropagator1D
  have h4 : 0 < 4 * Real.pi * D * t := by positivity
  have hsq : 0 < Real.sqrt (4 * Real.pi * D * t) := Real.sqrt_pos.mpr h4
  positivity

/-- First spatial derivative of the 1D Gaussian propagator:
`∂G/∂x = -(x / (2 D t)) G(D, t, x)`. -/
theorem gaussianPropagator1D_hasDerivAt_x {D t : ℝ} (hD : 0 < D) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (gaussianPropagator1D D t)
      (-(x / (2 * D * t)) * gaussianPropagator1D D t x) x := by
  have h4Dt : 4 * D * t ≠ 0 := by positivity
  have hpow : HasDerivAt (fun y : ℝ => -(y ^ 2) / (4 * D * t)) (-(2 * x) / (4 * D * t)) x := by
    have h1 := ((hasDerivAt_pow 2 x).neg).div_const (4 * D * t)
    simpa [pow_one] using h1
  have hexp := hpow.exp
  refine (hexp.const_mul (1 / Real.sqrt (4 * Real.pi * D * t))).congr_deriv ?_
  unfold gaussianPropagator1D
  field_simp [h4Dt]
  ring

/-- Second spatial derivative of the 1D Gaussian propagator:
`∂²G/∂x² = (x² / (4 D² t²) - 1 / (2 D t)) G(D, t, x)`. -/
theorem gaussianPropagator1D_hasSecondDerivAt_x {D t : ℝ} (hD : 0 < D) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun y => deriv (gaussianPropagator1D D t) y)
      ((x ^ 2 / (4 * D ^ 2 * t ^ 2) - 1 / (2 * D * t)) * gaussianPropagator1D D t x) x := by
  have hderiv : (fun y => deriv (gaussianPropagator1D D t) y) =
      fun y => -(y / (2 * D * t)) * gaussianPropagator1D D t y := by
    funext y
    exact (gaussianPropagator1D_hasDerivAt_x hD ht y).deriv
  rw [hderiv]
  have hfac : HasDerivAt (fun y : ℝ => -(y / (2 * D * t))) (-(1 / (2 * D * t))) x := by
    have h0 : HasDerivAt (fun y : ℝ => (-(1 / (2 * D * t))) * y) (-(1 / (2 * D * t)) * 1) x :=
      (hasDerivAt_id x).const_mul (-(1 / (2 * D * t)))
    refine h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by ring) |>.congr_deriv
      (by ring)
  have hprod := hfac.mul (gaussianPropagator1D_hasDerivAt_x hD ht x)
  refine hprod.congr_deriv ?_
  have hD0 : D ≠ 0 := hD.ne'
  have ht0 : t ≠ 0 := ht.ne'
  field_simp [hD0, ht0]
  ring

/-- Time derivative of the 1D Gaussian propagator:
`∂G/∂t = (x² / (4 D t²) - 1 / (2 t)) G(D, t, x)`. -/
theorem gaussianPropagator1D_hasDerivAt_t {D t : ℝ} (hD : 0 < D) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s => gaussianPropagator1D D s x)
      ((x ^ 2 / (4 * D * t ^ 2) - 1 / (2 * t)) * gaussianPropagator1D D t x) t := by
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hD0 : D ≠ 0 := hD.ne'
  have ht0 : t ≠ 0 := ht.ne'
  have h4piDt : 0 < 4 * Real.pi * D * t := by positivity
  have hsq : Real.sqrt (4 * Real.pi * D * t) ≠ 0 := (Real.sqrt_pos.mpr h4piDt).ne'
  have hlin1 : HasDerivAt (fun s : ℝ => 4 * Real.pi * D * s) (4 * Real.pi * D) t := by
    simpa [mul_one] using (hasDerivAt_id t).const_mul (4 * Real.pi * D)
  have hsqrt : HasDerivAt (fun s : ℝ => Real.sqrt (4 * Real.pi * D * s))
      ((4 * Real.pi * D) / (2 * Real.sqrt (4 * Real.pi * D * t))) t :=
    hlin1.sqrt h4piDt.ne'
  have hpre : HasDerivAt (fun s : ℝ => 1 / Real.sqrt (4 * Real.pi * D * s))
      (-((4 * Real.pi * D) / (2 * Real.sqrt (4 * Real.pi * D * t))) /
        (Real.sqrt (4 * Real.pi * D * t)) ^ 2) t := by
    have hinv := hsqrt.inv hsq
    exact hinv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by simp [one_div])
  have harg : HasDerivAt (fun s : ℝ => -(x ^ 2) / (4 * D * s))
      (x ^ 2 / (4 * D * t ^ 2)) t := by
    have hden : HasDerivAt (fun s : ℝ => 4 * D * s) (4 * D) t := by
      simpa [mul_one] using (hasDerivAt_id t).const_mul (4 * D)
    have hq := (hasDerivAt_const t (-(x ^ 2))).div hden (by positivity)
    refine hq.congr_deriv ?_
    field_simp [hD0, ht0]
    ring
  have hexp := harg.exp
  have hprod := hpre.mul hexp
  refine hprod.congr_deriv ?_
  unfold gaussianPropagator1D
  rw [Real.sq_sqrt h4piDt.le]
  field_simp [hpi, hD0, ht0, hsq]
  ring

/-- **Main diffusion PDE theorem:** for every `D > 0`, `gaussianPropagator1D D` solves
Fick's second law `∂G/∂t = D ∂²G/∂x²` identically for all `t > 0` and `x : ℝ`. -/
theorem gaussianPropagator1D_solves_diffusion {D : ℝ} (hD : 0 < D) :
    SatisfiesDiffusion1D D (gaussianPropagator1D D) := by
  intro t ht x
  rw [(gaussianPropagator1D_hasDerivAt_t hD ht x).deriv,
    (gaussianPropagator1D_hasSecondDerivAt_x hD ht x).deriv]
  have hD0 : D ≠ 0 := hD.ne'
  have ht0 : t ≠ 0 := ht.ne'
  field_simp [hD0, ht0]

/-! ### 3. Normalization and exact mean squared displacement `2 d D t` -/

/-- Exact Gaussian normalization: `∫ x : ℝ, gaussianPropagator1D D t x = 1`. -/
theorem gaussianPropagator1D_integral_eq_one {D t : ℝ} (hD : 0 < D) (ht : 0 < t) :
    ∫ x : ℝ, gaussianPropagator1D D t x = 1 := by
  have hb : 0 < (4 * D * t)⁻¹ := by positivity
  have h4piDt : 0 < 4 * Real.pi * D * t := by positivity
  have hsq : Real.sqrt (4 * Real.pi * D * t) ≠ 0 := (Real.sqrt_pos.mpr h4piDt).ne'
  have hrewrite : ∀ x : ℝ, gaussianPropagator1D D t x =
      (1 / Real.sqrt (4 * Real.pi * D * t)) * Real.exp (-(4 * D * t)⁻¹ * x ^ 2) := by
    intro x
    unfold gaussianPropagator1D
    congr 2
    ring
  simp_rw [hrewrite]
  rw [integral_const_mul, integral_gaussian (4 * D * t)⁻¹]
  have hdiv : Real.pi / (4 * D * t)⁻¹ = 4 * Real.pi * D * t := by
    field_simp [hb.ne']
  rw [hdiv]
  field_simp [hsq]

/-- Helper Gaussian second-moment identity via integration by parts on `ℝ`:
`∫ x : ℝ, x² exp(-b x²) = √(π / b) / (2 b)` for every `b > 0`. -/
theorem integral_sq_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2) = Real.sqrt (Real.pi / b) / (2 * b) := by
  have hderiv : ∀ x : ℝ, HasDerivAt (fun y : ℝ => -y * Real.exp (-b * y ^ 2))
      ((2 * b * x ^ 2 - 1) * Real.exp (-b * x ^ 2)) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => -y) (-1) x := (hasDerivAt_id x).neg
    have h2 : HasDerivAt (fun y : ℝ => -b * y ^ 2) (-b * (2 * x)) x := by
      simpa [pow_one] using (hasDerivAt_pow 2 x).const_mul (-b)
    refine (h1.mul h2.exp).congr_deriv ?_
    ring
  have hint_sq : Integrable (fun x : ℝ => x ^ 2 * Real.exp (-b * x ^ 2)) := by
    simpa [Real.rpow_two] using integrable_rpow_mul_exp_neg_mul_sq hb (by norm_num : (-1 : ℝ) < 2)
  have hint_0 : Integrable (fun x : ℝ => Real.exp (-b * x ^ 2)) :=
    integrable_exp_neg_mul_sq hb
  have hint_deriv : Integrable (fun x : ℝ => (2 * b * x ^ 2 - 1) * Real.exp (-b * x ^ 2)) := by
    have heq : (fun x : ℝ => (2 * b * x ^ 2 - 1) * Real.exp (-b * x ^ 2)) =
        fun x : ℝ => (2 * b) * (x ^ 2 * Real.exp (-b * x ^ 2)) - Real.exp (-b * x ^ 2) := by
      funext x; ring
    rw [heq]
    exact (hint_sq.const_mul (2 * b)).sub hint_0
  have htend_top : Tendsto (fun x : ℝ => -x * Real.exp (-b * x ^ 2)) atTop (𝓝 0) := by
    have hlo := (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg hb (1 : ℝ))
    have hexp0 : Tendsto (fun x : ℝ => Real.exp (-(1 / 2) * x)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-(1 / 2) : ℝ) < 0))
    have hpos0 : Tendsto (fun x : ℝ => x * Real.exp (-b * x ^ 2)) atTop (𝓝 0) := by
      have h0 := hlo.tendsto_div_nhds_zero
      have hmul := h0.mul hexp0
      rw [zero_mul] at hmul
      refine hmul.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have he : Real.exp (-(1 / 2) * x) ≠ 0 := Real.exp_ne_zero _
      rw [Real.rpow_one]
      field_simp [he]
    simpa [neg_mul] using hpos0.neg
  have htend_bot : Tendsto (fun x : ℝ => -x * Real.exp (-b * x ^ 2)) atBot (𝓝 0) := by
    have hpos0 : Tendsto (fun x : ℝ => x * Real.exp (-b * x ^ 2)) atTop (𝓝 0) := by
      have hneg := htend_top.neg
      simpa [neg_mul] using hneg
    have hcomp := hpos0.comp tendsto_neg_atBot_atTop
    refine hcomp.congr fun x => ?_
    simp
  have hzero : ∫ x : ℝ, (2 * b * x ^ 2 - 1) * Real.exp (-b * x ^ 2) = 0 := by
    have hftc := integral_of_hasDerivAt_of_tendsto hderiv hint_deriv htend_bot htend_top
    simpa using hftc
  have hsplit : ∫ x : ℝ, (2 * b * x ^ 2 - 1) * Real.exp (-b * x ^ 2) =
      (2 * b) * (∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2)) -
        ∫ x : ℝ, Real.exp (-b * x ^ 2) := by
    have heq : (fun x : ℝ => (2 * b * x ^ 2 - 1) * Real.exp (-b * x ^ 2)) =
        fun x : ℝ => (2 * b) * (x ^ 2 * Real.exp (-b * x ^ 2)) - Real.exp (-b * x ^ 2) := by
      funext x; ring
    rw [heq, integral_sub (hint_sq.const_mul (2 * b)) hint_0, integral_const_mul]
  rw [hsplit, integral_gaussian b] at hzero
  have h2b : 2 * b ≠ 0 := by positivity
  have heq_mul : (2 * b) * (∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2)) = Real.sqrt (Real.pi / b) := by
    linarith
  exact (eq_div_iff h2b).mpr (by rw [mul_comm]; exact heq_mul)

/-- **1D Mean Squared Displacement (`2 D t`):**
`∫ x : ℝ, x² G(D, t, x) = 2 D t` for all `D > 0` and `t > 0`. -/
theorem gaussianPropagator1D_msd {D t : ℝ} (hD : 0 < D) (ht : 0 < t) :
    ∫ x : ℝ, x ^ 2 * gaussianPropagator1D D t x = 2 * D * t := by
  have hb : 0 < (4 * D * t)⁻¹ := by positivity
  have h4piDt : 0 < 4 * Real.pi * D * t := by positivity
  have hsq : Real.sqrt (4 * Real.pi * D * t) ≠ 0 := (Real.sqrt_pos.mpr h4piDt).ne'
  have hrewrite : ∀ x : ℝ, x ^ 2 * gaussianPropagator1D D t x =
      (1 / Real.sqrt (4 * Real.pi * D * t)) * (x ^ 2 * Real.exp (-(4 * D * t)⁻¹ * x ^ 2)) := by
    intro x
    unfold gaussianPropagator1D
    ring_nf
  simp_rw [hrewrite]
  rw [integral_const_mul, integral_sq_mul_exp_neg_mul_sq hb]
  have hdiv : Real.pi / (4 * D * t)⁻¹ = 4 * Real.pi * D * t := by
    field_simp [hb.ne']
  rw [hdiv]
  have hD0 : D ≠ 0 := hD.ne'
  have ht0 : t ≠ 0 := ht.ne'
  field_simp [hsq, hD0, ht0]
  ring

/-- **d-Dimensional Mean Squared Displacement (`2 d D t`):**
summing the independent coordinate variances over `Fin d` yields `2 d D t`. -/
theorem msd_nd (d : ℕ) {D t : ℝ} (hD : 0 < D) (ht : 0 < t) :
    (∑ _i : Fin d, ∫ x : ℝ, x ^ 2 * gaussianPropagator1D D t x) = 2 * (d : ℝ) * D * t := by
  simp only [gaussianPropagator1D_msd hD ht, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

/-- Computable rational MSD formula `2 d D t`. -/
def msdQ (d : ℕ) (D t : ℚ) : ℚ := 2 * (d : ℚ) * D * t

theorem msdQ_cast (d : ℕ) (D t : ℚ) :
    ((msdQ d D t : ℚ) : ℝ) = 2 * (d : ℝ) * (D : ℝ) * (t : ℝ) := by
  simp [msdQ]

/-! ### 4. Einstein–Stokes diffusivity -/

/-- Einstein–Stokes diffusivity `D = k_B T / (6 π η r)` for a spherical particle of radius `r`
in a fluid of dynamic viscosity `η` at temperature `T` (Einstein 1905). -/
noncomputable def einsteinStokesD (kB T η r : ℝ) : ℝ :=
  kB * T / (6 * Real.pi * η * r)

theorem einsteinStokesD_pos {kB T η r : ℝ} (hk : 0 < kB) (hT : 0 < T) (hη : 0 < η) (hr : 0 < r) :
    0 < einsteinStokesD kB T η r := by
  unfold einsteinStokesD
  positivity

/-- Larger hydrodynamic radius gives strictly smaller Einstein–Stokes diffusivity. -/
theorem einsteinStokesD_anti_radius {kB T η r₁ r₂ : ℝ}
    (hk : 0 < kB) (hT : 0 < T) (hη : 0 < η) (hr₁ : 0 < r₁) (h : r₁ < r₂) :
    einsteinStokesD kB T η r₂ < einsteinStokesD kB T η r₁ := by
  unfold einsteinStokesD
  have hnum : 0 < kB * T := mul_pos hk hT
  have hd1 : 0 < 6 * Real.pi * η * r₁ := by positivity
  have hdlt : 6 * Real.pi * η * r₁ < 6 * Real.pi * η * r₂ := by
    have hc : 0 < 6 * Real.pi * η := by positivity
    exact mul_lt_mul_of_pos_left h hc
  exact div_lt_div_of_pos_left hnum hd1 hdlt

/-! ### 5. Restricted diffusion: exact finite-compartment model and continuum limits -/

/-- Exact mean squared displacement of a symmetric two-compartment exchange model with
inter-compartment separation `a` and exchange rate `k > 0`:
starting in either compartment, the jump probability by time `t ≥ 0` is `(1 - exp(-2 k t)) / 2`,
so `MSD(t) = (a² / 2)(1 - exp(-2 k t))`. -/
noncomputable def twoCompartmentMSD (a k t : ℝ) : ℝ :=
  (a ^ 2 / 2) * (1 - Real.exp (-2 * k * t))

/-- Apparent 1D diffusivity `D_app(t) = MSD(t) / (2 t)` in the two-compartment restricted model. -/
noncomputable def twoCompartmentApparentD (a k t : ℝ) : ℝ :=
  twoCompartmentMSD a k t / (2 * t)

/-- **Finite-compartment short-time limit:** as `t → 0⁺`, `MSD(t) / t → k a²`
(linear diffusive regime with effective short-time diffusivity `D₀ = k a² / 2`). -/
theorem twoCompartmentMSD_short_time (a k : ℝ) :
    Tendsto (fun t : ℝ => twoCompartmentMSD a k t / t)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 (k * a ^ 2)) := by
  have hderiv : HasDerivAt (twoCompartmentMSD a k) (k * a ^ 2) 0 := by
    have hlin : HasDerivAt (fun t : ℝ => -2 * k * t) (-2 * k) 0 := by
      simpa [mul_one] using (hasDerivAt_id (0 : ℝ)).const_mul (-2 * k)
    have hexp : HasDerivAt (fun t : ℝ => Real.exp (-2 * k * t)) (1 * (-2 * k)) 0 := by
      simpa using hlin.exp
    have hsub : HasDerivAt (fun t : ℝ => 1 - Real.exp (-2 * k * t)) (0 - 1 * (-2 * k)) 0 :=
      (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hexp
    refine (hsub.const_mul (a ^ 2 / 2)).congr_deriv ?_
    ring
  have h0 : twoCompartmentMSD a k 0 = 0 := by simp [twoCompartmentMSD]
  have hslope := hderiv.tendsto_slope_zero_right
  refine hslope.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [smul_eq_mul, zero_add, h0, sub_zero, div_eq_inv_mul]

/-- **Finite-compartment long-time ceiling:** as `t → +∞`, `MSD(t) → a² / 2` (geometric ceiling). -/
theorem twoCompartmentMSD_long_time (a : ℝ) {k : ℝ} (hk : 0 < k) :
    Tendsto (twoCompartmentMSD a k) atTop (𝓝 (a ^ 2 / 2)) := by
  have hlin : Tendsto (fun t : ℝ => -2 * k * t) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg (by linarith)
  have hexp : Tendsto (fun t : ℝ => Real.exp (-2 * k * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hlin
  have hsub : Tendsto (fun t : ℝ => 1 - Real.exp (-2 * k * t)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub hexp
  have hmul : Tendsto (fun t : ℝ => (a ^ 2 / 2) * (1 - Real.exp (-2 * k * t)))
      atTop (𝓝 ((a ^ 2 / 2) * (1 - 0))) :=
    hsub.const_mul (a ^ 2 / 2)
  unfold twoCompartmentMSD
  simpa only [sub_zero, mul_one] using hmul

/-- **Finite-compartment long-time apparent diffusivity vanishes:**
`D_app(t) = MSD(t) / (2 t) → 0` as `t → +∞`. -/
theorem twoCompartmentApparentD_tendsto_zero (a : ℝ) {k : ℝ} (hk : 0 < k) :
    Tendsto (twoCompartmentApparentD a k) atTop (𝓝 0) := by
  have hden : Tendsto (fun t : ℝ => 2 * t) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
  exact (twoCompartmentMSD_long_time a hk).div_atTop hden

/-- Named continuum hypothesis structure for restricted diffusion between parallel plates of
separation `L > 0` and inside a sphere of radius `R > 0` (Callaghan 1991, Ch. 6):
short-time MSD matches free diffusion (`2 D₀ t` in 1D / `6 D₀ t` in 3D), while long-time MSD
converges to the uniform-equilibrium geometric ceilings `L² / 6` (plates) and `(6 / 5) R²`
(sphere). -/
structure RestrictedDiffusionContinuum where
  D₀ : ℝ
  L : ℝ
  R : ℝ
  D₀_pos : 0 < D₀
  L_pos : 0 < L
  R_pos : 0 < R
  /-- 1D MSD between reflecting parallel plates separated by `L`. -/
  plateMSD : ℝ → ℝ
  /-- 3D MSD inside a reflecting sphere of radius `R`. -/
  sphereMSD : ℝ → ℝ
  plate_short_time : Tendsto (fun t => plateMSD t / t) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (2 * D₀))
  plate_long_time : Tendsto plateMSD atTop (𝓝 (L ^ 2 / 6))
  sphere_short_time : Tendsto (fun t => sphereMSD t / t) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (6 * D₀))
  sphere_long_time : Tendsto sphereMSD atTop (𝓝 ((6 / 5 : ℝ) * R ^ 2))

/-- Computable rational geometric ceilings for plates (`L² / 6`) and spheres (`6 R² / 5`). -/
def plateLongTimeMSDQ (L : ℚ) : ℚ := L ^ 2 / 6
def sphereLongTimeMSDQ (R : ℚ) : ℚ := (6 / 5 : ℚ) * R ^ 2

theorem plateLongTimeMSDQ_cast (L : ℚ) :
    ((plateLongTimeMSDQ L : ℚ) : ℝ) = (L : ℝ) ^ 2 / 6 := by
  simp [plateLongTimeMSDQ]

theorem sphereLongTimeMSDQ_cast (R : ℚ) :
    ((sphereLongTimeMSDQ R : ℚ) : ℝ) = (6 / 5 : ℝ) * (R : ℝ) ^ 2 := by
  simp [sphereLongTimeMSDQ]

/-! ### 6. Tortuosity and extracellular volume fraction (Nicholson & Syková 1998, 2008) -/

/-- Effective diffusivity `D* = D_free / λ²` in a tortuous extracellular medium with tortuosity `λ`
(Nicholson & Syková 1998; Syková & Nicholson 2008). -/
noncomputable def effectiveDiffusivity (D_free tortuosity : ℝ) : ℝ :=
  D_free / tortuosity ^ 2

/-- Tortuosity `λ = √(D_free / D*)`. -/
noncomputable def tortuosityOf (D_free D_eff : ℝ) : ℝ :=
  Real.sqrt (D_free / D_eff)

/-- Extracellular volume fraction `α = V_ECS / V_total`. -/
noncomputable def volumeFraction (V_ecs V_total : ℝ) : ℝ :=
  V_ecs / V_total

/-- Computable rational versions of effective diffusivity and volume fraction. -/
def effectiveDiffusivityQ (D_free tortSq : ℚ) : ℚ := D_free / tortSq
def volumeFractionQ (V_ecs V_total : ℚ) : ℚ := V_ecs / V_total

theorem effectiveDiffusivityQ_cast (D_free tort : ℚ) :
    ((effectiveDiffusivityQ D_free (tort ^ 2) : ℚ) : ℝ) =
      effectiveDiffusivity D_free tort := by
  simp [effectiveDiffusivityQ, effectiveDiffusivity]

theorem volumeFractionQ_cast (V_ecs V_total : ℚ) :
    ((volumeFractionQ V_ecs V_total : ℚ) : ℝ) = volumeFraction V_ecs V_total := by
  simp [volumeFractionQ, volumeFraction]

/-- Tortuosity is at least `1` iff effective diffusivity is at most free diffusivity. -/
theorem tortuosity_ge_one_iff {D_free lam : ℝ} (hD : 0 < D_free) (hlam : 0 < lam) :
    1 ≤ lam ↔ effectiveDiffusivity D_free lam ≤ D_free := by
  unfold effectiveDiffusivity
  rw [div_le_iff₀ (pow_pos hlam 2)]
  constructor
  · intro h
    have hsq : 1 ≤ lam ^ 2 := by nlinarith
    nlinarith
  · intro h
    have hsq : 1 ≤ lam ^ 2 := by nlinarith
    nlinarith

/-- Volume fraction lies in `(0, 1)` whenever `0 < V_ecs < V_total`. -/
theorem volumeFraction_mem_Ioo {V_ecs V_total : ℝ} (h0 : 0 < V_ecs) (hlt : V_ecs < V_total) :
    0 < volumeFraction V_ecs V_total ∧ volumeFraction V_ecs V_total < 1 := by
  unfold volumeFraction
  have htot : 0 < V_total := lt_trans h0 hlt
  exact ⟨div_pos h0 htot, (div_lt_one htot).mpr hlt⟩

/-! ### 7. Ontology reading: coarse-grained ADC readout as a non-injective registration -/

/-- Microstructural diffusion state `(D_free, λ)` registered into a single voxel ADC cell
`{D_free / λ²}` via `NeuroImaging.Ontology.ImageRegistration`
(`Unification.Registration.RecordMap`). -/
noncomputable def adcRecordMap : ImageRegistration (ℝ × ℝ) ℝ where
  toRecord state := {effectiveDiffusivity state.1 state.2}

/-- **Lossy microstructural registration:** distinct `(D_free, λ)` microstructural states (e.g.
`(D, 1)` vs `(4 D, 2)`) map to the exact same scalar ADC record, proving that a single-`b`-value
ADC readout cannot invert the upstream microstructural geometry. -/
theorem adc_not_injective_on_microstructure (D : ℝ) (hD : D ≠ 0) :
    (D, (1 : ℝ)) ≠ (4 * D, (2 : ℝ)) ∧
      adcRecordMap.toRecord (D, 1) = adcRecordMap.toRecord (4 * D, 2) := by
  constructor
  · intro h
    have h1 : D = 4 * D := congrArg Prod.fst h
    exact hD (by linarith)
  · show ({effectiveDiffusivity D 1} : Finset ℝ) = {effectiveDiffusivity (4 * D) 2}
    congr 1
    unfold effectiveDiffusivity
    ring

end NeuroImaging.Bio.Diffusion

#print axioms NeuroImaging.Bio.Diffusion.gaussianPropagator1D_pos
#print axioms NeuroImaging.Bio.Diffusion.gaussianPropagator1D_hasDerivAt_x
#print axioms NeuroImaging.Bio.Diffusion.gaussianPropagator1D_hasSecondDerivAt_x
#print axioms NeuroImaging.Bio.Diffusion.gaussianPropagator1D_hasDerivAt_t
#print axioms NeuroImaging.Bio.Diffusion.gaussianPropagator1D_solves_diffusion
#print axioms NeuroImaging.Bio.Diffusion.gaussianPropagator1D_integral_eq_one
#print axioms NeuroImaging.Bio.Diffusion.integral_sq_mul_exp_neg_mul_sq
#print axioms NeuroImaging.Bio.Diffusion.gaussianPropagator1D_msd
#print axioms NeuroImaging.Bio.Diffusion.msd_nd
#print axioms NeuroImaging.Bio.Diffusion.msdQ_cast
#print axioms NeuroImaging.Bio.Diffusion.einsteinStokesD_pos
#print axioms NeuroImaging.Bio.Diffusion.einsteinStokesD_anti_radius
#print axioms NeuroImaging.Bio.Diffusion.twoCompartmentMSD_short_time
#print axioms NeuroImaging.Bio.Diffusion.twoCompartmentMSD_long_time
#print axioms NeuroImaging.Bio.Diffusion.twoCompartmentApparentD_tendsto_zero
#print axioms NeuroImaging.Bio.Diffusion.plateLongTimeMSDQ_cast
#print axioms NeuroImaging.Bio.Diffusion.sphereLongTimeMSDQ_cast
#print axioms NeuroImaging.Bio.Diffusion.effectiveDiffusivityQ_cast
#print axioms NeuroImaging.Bio.Diffusion.volumeFractionQ_cast
#print axioms NeuroImaging.Bio.Diffusion.tortuosity_ge_one_iff
#print axioms NeuroImaging.Bio.Diffusion.volumeFraction_mem_Ioo
#print axioms NeuroImaging.Bio.Diffusion.adc_not_injective_on_microstructure
