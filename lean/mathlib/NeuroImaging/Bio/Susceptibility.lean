import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NeuroImaging.Ontology

/-!
# Blood Magnetic Susceptibility, Cylindrical Field Perturbations, and Static Dephasing

This module formalizes the magnetic susceptibility difference between oxy- and
deoxy-haemoglobin, the 2D magnetostatic exterior field offset around an infinite blood-vessel
cylinder in a uniform field `B₀`, and the Yablonskiy–Haacke (1994) static dephasing regime in
which `R₂* = R₂ + R₂'` increases linearly with deoxyhaemoglobin fraction, blood volume fraction,
and field strength.

## Ontology reading

* **Static dephasing is a reversible re-labelling of the spin whole, not a record:** static
  magnetic field offsets `ω_i` around deoxyhaemoglobin vessels act on each spin-1/2 density matrix
  as a unitary phase rotation (`susceptibility_phase_is_reversible_whole` via
  `NeuroImaging.Ontology.phaseRotationUnitary_reversible`, preserving purity with a two-sided CPTP
  inverse) and evolve a finite spin ensemble by an injective phase map
  (`staticDephase_carry_forward`, `NeuroImaging.Ontology.CarryForward`). A spin echo reverses the
  accumulated static phase exactly (`spin_echo_refocuses_static`), restoring full coherent sum `N`.
* **Gradient-echo BOLD as a filtered record:** a gradient-echo readout (`greRecordMap :
  NeuroImaging.Ontology.ImageRegistration`) does not refocus static dephasing; it registers only
  the summed magnitude `‖∑ exp(i ω_i TE)‖ ≤ N`, which can vanish even when every spin retains unit
  magnitude (`spin_echo_recovers_canceled_gre`). Thus `R₂'` is reversible upstream of detection
  and becomes an irreversible attenuation rate only in the unrefocused gradient-echo record
  (see `NeuroImaging.Ontology.Conjecture_TransverseCoherenceIsWhole` and
  `NeuroImaging.Ontology.Conjecture_BOLDFilteredRecord`).

## Standard sources (verified)

* L. Pauling and C. D. Coryell (1936), *The magnetic properties and structure of hemoglobin,
  oxyhemoglobin and carbonmonoxyhemoglobin*, PNAS 22:210–216, DOI `10.1073/pnas.22.4.210`.
* R. M. Weisskoff and S. Kiihne (1992), *MRI susceptometry: image-based measurement of absolute
  susceptibility of MR contrast agents and human blood*, Magnetic Resonance in Medicine
  24:375–383, DOI `10.1002/mrm.1910240219`.
* W. M. Spees, D. A. Yablonskiy, M. C. Oswood, and J. J. H. Ackerman (2001), *Water proton MR
  properties of human blood at 1.5 Tesla: magnetic susceptibility, T₁, T₂, T₂*, and
  non-Lorentzian signal behavior*, Magnetic Resonance in Medicine 45:533–542,
  DOI `10.1002/mrm.1072`.
* D. A. Yablonskiy and E. M. Haacke (1994), *Theory of NMR signal behavior in magnetically
  inhomogeneous tissues: the static dephasing regime*, Magnetic Resonance in Medicine
  32:749–763, DOI `10.1002/mrm.1910320610`.
* R. W. Brown, Y.-C. N. Cheng, E. M. Haacke, M. R. Thompson, and R. Venkatesan (2014),
  *Magnetic Resonance Imaging: Physical Principles and Sequence Design*, 2nd ed., Wiley,
  ISBN `978-0-471-72085-0`, DOI `10.1002/9781118633953`.
-/

namespace NeuroImaging.Bio.Susceptibility

open MeasureTheory
open scoped BigOperators
open NeuroImaging.Ontology

/-! ### 1. Susceptibility of oxy- vs deoxy-haemoglobin -/

/-- Conversion from CGS (Gaussian) volume magnetic susceptibility to SI volume susceptibility:
`χ_SI = 4 π χ_CGS`. -/
noncomputable def cgsToSI (chi_cgs : ℝ) : ℝ := 4 * Real.pi * chi_cgs

/-- Cited CGS susceptibility difference `Δχ_do = 0.18 ppm = 1.8 × 10⁻⁷` between fully
deoxygenated and fully oxygenated red blood cells (Weisskoff & Kiihne 1992). -/
def deltaChiDoWeisskoff1992CGSQ : ℚ := 18 / 100000000

/-- Cited CGS susceptibility difference `Δχ_do = 0.27 ppm = 2.7 × 10⁻⁷` between fully
deoxygenated and fully oxygenated red blood cells (Spees et al. 2001). -/
def deltaChiDoSpees2001CGSQ : ℚ := 27 / 100000000

/-- Blood-to-tissue volume susceptibility difference `Δχ_blood = Hct · (1 - Y) · Δχ_do`,
where `Hct` is haematocrit, `Y` is fractional oxyhaemoglobin saturation, and `1 - Y` is the
deoxyhaemoglobin fraction. -/
def deltaChiBlood (Hct Y deltaChi_do : ℝ) : ℝ :=
  Hct * (1 - Y) * deltaChi_do

/-- Computable rational blood susceptibility difference. -/
def deltaChiBloodQ (Hct Y deltaChi_do : ℚ) : ℚ :=
  Hct * (1 - Y) * deltaChi_do

theorem deltaChiBloodQ_cast (Hct Y deltaChi_do : ℚ) :
    ((deltaChiBloodQ Hct Y deltaChi_do : ℚ) : ℝ) = deltaChiBlood Hct Y deltaChi_do := by
  simp [deltaChiBloodQ, deltaChiBlood]

/-- Fully oxygenated blood (`Y = 1`) has zero deoxyhaemoglobin susceptibility offset. -/
theorem deltaChiBlood_fully_oxygenated (Hct deltaChi_do : ℝ) :
    deltaChiBlood Hct 1 deltaChi_do = 0 := by
  simp [deltaChiBlood]

/-- For positive `Hct` and `Δχ_do`, blood susceptibility rises strictly linearly in the
deoxyhaemoglobin fraction `dHb = 1 - Y`. -/
theorem deltaChiBlood_strictMono_deoxy {Hct deltaChi_do : ℝ}
    (hHct : 0 < Hct) (hchi : 0 < deltaChi_do) :
    StrictMono (fun dHb : ℝ => Hct * dHb * deltaChi_do) := by
  intro d₁ d₂ hlt
  have h1 : Hct * d₁ < Hct * d₂ := mul_lt_mul_of_pos_left hlt hHct
  exact mul_lt_mul_of_pos_right h1 hchi

/-! ### 2. Exterior magnetic field offset around an infinite cylinder -/

/-- Exterior static field perturbation (SI units) at cylindrical radius `r ≥ R` outside an
infinite blood-vessel cylinder of radius `R` tilted at angle `θ` to `B₀`, at transverse
azimuthal angle `φ` from the projection of `B₀`:
`ΔB_SI(r, θ, φ) = (Δχ_SI / 2) B₀ (R / r)² sin²θ cos(2 φ)` (Brown et al. 2014). -/
noncomputable def cylinderFieldOffsetSI (Δχ_SI B₀ R r θ φ : ℝ) : ℝ :=
  (Δχ_SI / 2) * B₀ * (R / r) ^ 2 * Real.sin θ ^ 2 * Real.cos (2 * φ)

/-- Exterior static field perturbation in CGS units:
`ΔB_CGS(r, θ, φ) = 2 π Δχ_CGS B₀ (R / r)² sin²θ cos(2 φ)`. -/
noncomputable def cylinderFieldOffsetCGS (Δχ_cgs B₀ R r θ φ : ℝ) : ℝ :=
  2 * Real.pi * Δχ_cgs * B₀ * (R / r) ^ 2 * Real.sin θ ^ 2 * Real.cos (2 * φ)

/-- Exact SI–CGS consistency under `Δχ_SI = 4 π Δχ_CGS`. -/
theorem cylinderFieldOffset_cgs_eq_si (Δχ_cgs B₀ R r θ φ : ℝ) :
    cylinderFieldOffsetSI (cgsToSI Δχ_cgs) B₀ R r θ φ =
      cylinderFieldOffsetCGS Δχ_cgs B₀ R r θ φ := by
  unfold cylinderFieldOffsetSI cylinderFieldOffsetCGS cgsToSI
  ring

/-- A vessel parallel to `B₀` (`θ = 0`) produces zero exterior field perturbation. -/
theorem cylinderFieldOffset_parallel_zero (Δχ_SI B₀ R r φ : ℝ) :
    cylinderFieldOffsetSI Δχ_SI B₀ R r 0 φ = 0 := by
  simp [cylinderFieldOffsetSI]

/-- A vessel perpendicular to `B₀` (`θ = π / 2`) attains the full factor `sin²(π/2) = 1`. -/
theorem cylinderFieldOffset_perp (Δχ_SI B₀ R r φ : ℝ) :
    cylinderFieldOffsetSI Δχ_SI B₀ R r (Real.pi / 2) φ =
      (Δχ_SI / 2) * B₀ * (R / r) ^ 2 * Real.cos (2 * φ) := by
  simp [cylinderFieldOffsetSI, Real.sin_pi_div_two]

/-- Azimuthal quadrupole symmetry: rotating `φ ↦ φ + π` leaves `ΔB` invariant. -/
theorem cylinderFieldOffset_azimuthal_pi_periodic (Δχ_SI B₀ R r θ φ : ℝ) :
    cylinderFieldOffsetSI Δχ_SI B₀ R r θ (φ + Real.pi) =
      cylinderFieldOffsetSI Δχ_SI B₀ R r θ φ := by
  unfold cylinderFieldOffsetSI
  rw [show 2 * (φ + Real.pi) = 2 * φ + 2 * Real.pi by ring, Real.cos_add_two_pi]

/-- Azimuthal quadrupole sign reversal: rotating `φ ↦ φ + π / 2` negates `ΔB`. -/
theorem cylinderFieldOffset_azimuthal_quadrupole_flip (Δχ_SI B₀ R r θ φ : ℝ) :
    cylinderFieldOffsetSI Δχ_SI B₀ R r θ (φ + Real.pi / 2) =
      -cylinderFieldOffsetSI Δχ_SI B₀ R r θ φ := by
  unfold cylinderFieldOffsetSI
  rw [show 2 * (φ + Real.pi / 2) = 2 * φ + Real.pi by ring, Real.cos_add_pi]
  ring

/-- Zero azimuthal average of the exterior quadrupole field around any concentric ring `r ≥ R`:
`∫_{0}^{2π} ΔB(r, θ, φ) dφ = 0`. -/
theorem cylinderFieldOffset_azimuthal_mean_zero (Δχ_SI B₀ R r θ : ℝ) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), cylinderFieldOffsetSI Δχ_SI B₀ R r θ φ = 0 := by
  set C : ℝ := (Δχ_SI / 2) * B₀ * (R / r) ^ 2 * Real.sin θ ^ 2
  have hrew : (fun φ => cylinderFieldOffsetSI Δχ_SI B₀ R r θ φ) =
      fun φ => C * Real.cos (2 * φ) := by
    funext φ
    rfl
  rw [hrew]
  let F : ℝ → ℝ := fun φ => (C / 2) * Real.sin (2 * φ)
  have hderiv : ∀ φ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt F (C * Real.cos (2 * φ)) φ := by
    intro φ _
    have h2 : HasDerivAt (fun x : ℝ => 2 * x) 2 φ := by
      simpa [mul_one] using (hasDerivAt_id φ).const_mul (2 : ℝ)
    have hsin : HasDerivAt (fun x : ℝ => Real.sin (2 * x)) (Real.cos (2 * φ) * 2) φ := h2.sin
    refine (hsin.const_mul (C / 2)).congr_deriv ?_
    ring
  have hint : IntervalIntegrable (fun φ => C * Real.cos (2 * φ)) volume 0 (2 * Real.pi) :=
    (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [F]
  rw [show 2 * (2 * Real.pi) = 2 * (2 * Real.pi) by rfl,
    show Real.sin (2 * (2 * Real.pi)) = 0 by
      rw [show (2 : ℝ) * (2 * Real.pi) = (4 : ℕ) * Real.pi by norm_num; ring]
      exact Real.sin_nat_mul_pi 4]
  simp

/-- Solid-angle isotropic orientation average of `sin²θ` over the sphere:
`(1 / 2) ∫_{0}^{π} sin²θ · sin θ dθ = 2 / 3`, which converts the perpendicular cylinder
prefactor `(1/2) Δχ_SI` (or `2 π Δχ_CGS`) into the Yablonskiy–Haacke (1994) random-cylinder
prefactor `(1/3) Δχ_SI` (or `(4/3) π Δχ_CGS`). -/
theorem isotropic_sin_sq_average :
    (1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 * Real.sin θ = 2 / 3 := by
  let F : ℝ → ℝ := fun θ => -Real.cos θ + Real.cos θ ^ 3 / 3
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt F (Real.sin θ ^ 2 * Real.sin θ) θ := by
    intro θ _
    have h1 : HasDerivAt (fun x => -Real.cos x) (Real.sin θ) θ := by
      have h0 := (Real.hasDerivAt_cos θ).neg
      exact (h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv
        (by ring)
    have h2 : HasDerivAt (fun x => Real.cos x ^ 3 / 3)
        ((3 * Real.cos θ ^ 2 * (-Real.sin θ)) / 3) θ := by
      have hc0 := (Real.hasDerivAt_cos θ).pow 3
      have hc : HasDerivAt (fun x => Real.cos x ^ 3) (3 * Real.cos θ ^ 2 * (-Real.sin θ)) θ :=
        (hc0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv
          (by ring)
      exact hc.div_const 3
    have hadd : HasDerivAt F (Real.sin θ + (3 * Real.cos θ ^ 2 * (-Real.sin θ)) / 3) θ :=
      (h1.add h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
    refine hadd.congr_deriv ?_
    have hsc : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
    rw [hsc]
    ring
  have hint : IntervalIntegrable (fun θ => Real.sin θ ^ 2 * Real.sin θ) volume 0 Real.pi :=
    Continuous.intervalIntegrable (by fun_prop) 0 Real.pi
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [F]
  rw [Real.cos_pi, Real.cos_zero]
  norm_num

/-- Named continuum magnetostatic hypothesis for the 2D exterior boundary-value solution
around a magnetized infinite cylinder in a uniform external field `B₀` (Brown et al. 2014). -/
structure InfiniteCylinderMagnetostatics where
  Δχ_SI : ℝ
  B₀ : ℝ
  R : ℝ
  R_pos : 0 < R
  exteriorField : ℝ → ℝ → ℝ → ℝ
  solves_exterior : ∀ r θ φ, R ≤ r →
    exteriorField r θ φ = cylinderFieldOffsetSI Δχ_SI B₀ R r θ φ

/-! ### 3. Static dephasing regime (Yablonskiy & Haacke 1994) -/

/-- Named static dephasing model (Yablonskiy & Haacke 1994, DOI `10.1002/mrm.1910320610`):
valid when echo time `TE` exceeds the characteristic dephasing time `t_c = 1 / δω` and
diffusive averaging over the vessel radius is negligible (`D TE ≪ R²`).
In SI units for randomly oriented cylinders, `k_geom = 1 / 3` (equivalently `(4 / 3) π` in CGS
units with `Δχ_SI = 4 π Δχ_CGS`). -/
structure StaticDephasingModel where
  /-- Intrinsic irreversible transverse relaxation rate `R₂,₀ ≥ 0` (`s⁻¹`). -/
  R2_0 : ℝ
  R2_0_nonneg : 0 ≤ R2_0
  /-- Geometric orientation factor `k_geom > 0` (`1 / 3` in SI for randomly oriented cylinders). -/
  k_geom : ℝ
  k_geom_pos : 0 < k_geom
  /-- Venous/microvascular blood volume fraction `ζ = CBV > 0`. -/
  v : ℝ
  v_pos : 0 < v
  /-- Proton gyromagnetic ratio `γ > 0` (`rad · s⁻¹ · T⁻¹`). -/
  γ : ℝ
  γ_pos : 0 < γ
  /-- Static magnetic field `B₀ > 0` (`T`). -/
  B₀ : ℝ
  B₀_pos : 0 < B₀
  /-- Haematocrit `Hct > 0`. -/
  Hct : ℝ
  Hct_pos : 0 < Hct
  /-- Fully deoxygenated vs oxygenated RBC susceptibility difference `Δχ_do > 0` (SI). -/
  deltaChi_do : ℝ
  deltaChi_do_pos : 0 < deltaChi_do

namespace StaticDephasingModel

/-- Reversible static dephasing rate `R₂'(dHb) = k_geom · v · γ · B₀ · Hct · dHb · Δχ_do`. -/
def r2prime (M : StaticDephasingModel) (dHb : ℝ) : ℝ :=
  M.k_geom * M.v * M.γ * M.B₀ * (M.Hct * dHb * M.deltaChi_do)

/-- Total gradient-echo transverse relaxation rate `R₂*(dHb) = R₂,₀ + R₂'(dHb)`. -/
def r2star (M : StaticDephasingModel) (dHb : ℝ) : ℝ :=
  M.R2_0 + M.r2prime dHb

/-- Positive linear slope `∂R₂* / ∂(dHb) = k_geom · v · γ · B₀ · Hct · Δχ_do`. -/
def deoxySlope (M : StaticDephasingModel) : ℝ :=
  M.k_geom * M.v * M.γ * M.B₀ * M.Hct * M.deltaChi_do

theorem deoxySlope_pos (M : StaticDephasingModel) : 0 < M.deoxySlope := by
  unfold deoxySlope
  have := M.k_geom_pos
  have := M.v_pos
  have := M.γ_pos
  have := M.B₀_pos
  have := M.Hct_pos
  have := M.deltaChi_do_pos
  positivity

/-- Exact affine representation `R₂*(dHb) = R₂,₀ + slope · dHb`. -/
theorem r2star_eq_affine (M : StaticDephasingModel) (dHb : ℝ) :
    M.r2star dHb = M.R2_0 + M.deoxySlope * dHb := by
  unfold r2star r2prime deoxySlope
  ring

/-- **Linear rise of `R₂*` in deoxyhaemoglobin fraction (proved under the model):**
`R₂*` is strictly increasing with constant positive slope `deoxySlope` in `dHb = 1 - Y`. -/
theorem r2star_strictMono_deoxy (M : StaticDephasingModel) :
    StrictMono M.r2star := by
  intro d₁ d₂ hlt
  rw [M.r2star_eq_affine d₁, M.r2star_eq_affine d₂]
  have hmul : M.deoxySlope * d₁ < M.deoxySlope * d₂ :=
    mul_lt_mul_of_pos_left hlt M.deoxySlope_pos
  linarith

/-- Equivalently, `R₂*(1 - Y)` strictly decreases as blood oxygenation `Y` increases. -/
theorem r2star_strictAnti_oxygenation (M : StaticDephasingModel) :
    StrictAnti (fun Y : ℝ => M.r2star (1 - Y)) := by
  intro Y₁ Y₂ hlt
  exact M.r2star_strictMono_deoxy (by linarith)

end StaticDephasingModel

/-- Exact SI–CGS identity for the Yablonskiy–Haacke (1994) randomly oriented cylinder rate:
`(1 / 3) · (4 π Δχ_CGS) = (4 / 3) π Δχ_CGS`. -/
theorem yablonskiy_haacke_si_cgs_prefactor (Δχ_cgs : ℝ) :
    (1 / 3 : ℝ) * cgsToSI Δχ_cgs = (4 / 3 : ℝ) * Real.pi * Δχ_cgs := by
  unfold cgsToSI
  ring

/-- Computable rational `R₂'` and `R₂*` in SI units (`k_geom = 1 / 3` for random cylinders). -/
def r2primeQ (k_geom v γ B₀ Hct dHb deltaChi_do : ℚ) : ℚ :=
  k_geom * v * γ * B₀ * (Hct * dHb * deltaChi_do)

def r2starQ (R2_0 k_geom v γ B₀ Hct dHb deltaChi_do : ℚ) : ℚ :=
  R2_0 + r2primeQ k_geom v γ B₀ Hct dHb deltaChi_do

theorem r2starQ_cast (R2_0 k_geom v γ B₀ Hct dHb deltaChi_do : ℚ) :
    ((r2starQ R2_0 k_geom v γ B₀ Hct dHb deltaChi_do : ℚ) : ℝ) =
      (R2_0 : ℝ) + (k_geom : ℝ) * (v : ℝ) * (γ : ℝ) * (B₀ : ℝ) *
        ((Hct : ℝ) * (dHb : ℝ) * (deltaChi_do : ℝ)) := by
  simp [r2starQ, r2primeQ]

/-! ### 4. Ontology reading: reversible static dephasing vs gradient-echo record -/

/-- Static dephasing evolution on a finite ensemble of `N` transverse spins with static
susceptibility frequency offsets `ω : Fin N → ℝ` over duration `t`. -/
noncomputable def staticDephase {N : ℕ} (ω : Fin N → ℝ) (t : ℝ) (ψ : Fin N → ℂ) : Fin N → ℂ :=
  fun i => Complex.exp (Complex.I * ((ω i * t : ℝ) : ℂ)) * ψ i

/-- **Single-spin susceptibility phase accumulation is a reversible whole operation:**
for any exterior vessel field perturbation `ΔB = cylinderFieldOffsetSI Δχ_SI B₀ R r θ φ`,
gyromagnetic ratio `γ`, and duration `t`, the resulting unitary phase rotation
`Ontology.phaseRotationUnitary (γ * ΔB * t)` admits a two-sided CPTP inverse and preserves
density-matrix purity (directly reusing `NeuroImaging.Ontology.phaseRotationUnitary_reversible`). -/
theorem susceptibility_phase_is_reversible_whole (Δχ_SI B₀ R r θ φ γ t : ℝ) :
    let φ_sus := γ * cylinderFieldOffsetSI Δχ_SI B₀ R r θ φ * t
    (∃ Ψ : Unification.Physlib.CPTPMap (Fin 2) (Fin 2),
      (∀ X, Ψ.map ((Unification.Physlib.CPTPMap.ofUnitary (phaseRotationUnitary φ_sus)).map X) = X) ∧
      (∀ Y, (Unification.Physlib.CPTPMap.ofUnitary (phaseRotationUnitary φ_sus)).map (Ψ.map Y) = Y)) ∧
    (∀ ρ : Unification.DephasingChannel.QubitMatrix,
      Unification.Correspondence.ViscousZeitlinFluid.purity
        ((Unification.Physlib.CPTPMap.ofUnitary (phaseRotationUnitary φ_sus)).map ρ) =
      Unification.Correspondence.ViscousZeitlinFluid.purity ρ) :=
  phaseRotationUnitary_reversible _

/-- **Static dephasing is a carry-forward re-labelling of the spin whole:**
for every offset field `ω` and duration `t`, `staticDephase ω t` is injective
(`NeuroImaging.Ontology.CarryForward` / `Unification.Restoring.IsCarryForward`), so no
irreversible cut has occurred. -/
theorem staticDephase_carry_forward {N : ℕ} (ω : Fin N → ℝ) (t : ℝ) :
    CarryForward (staticDephase ω t) := by
  intro ψ₁ ψ₂ h
  funext i
  have hi := congrFun h i
  unfold staticDephase at hi
  exact mul_left_cancel₀ (Complex.exp_ne_zero _) hi

/-- Spin-echo sequence on a finite ensemble: evolve for `TE / 2`, apply ideal 180° phase
conjugation (`starRingEnd ℂ`), then evolve for another `TE / 2`. -/
noncomputable def spinEcho {N : ℕ} (ω : Fin N → ℝ) (TE : ℝ) (ψ : Fin N → ℂ) : Fin N → ℂ :=
  staticDephase ω (TE / 2) (fun i => star (staticDephase ω (TE / 2) ψ i))

/-- **A spin echo runs static dephasing completely back:** starting from a uniform transverse
ensemble `ψ_i = 1`, the spin echo at `TE` cancels every static frequency offset `ω_i` and
restores coherent sum `N`. -/
theorem spin_echo_refocuses_static {N : ℕ} (ω : Fin N → ℝ) (TE : ℝ) :
    (∑ i : Fin N, spinEcho ω TE (fun _ => (1 : ℂ)) i) = (N : ℂ) := by
  have hterm : ∀ i : Fin N, spinEcho ω TE (fun _ => (1 : ℂ)) i = 1 := by
    intro i
    unfold spinEcho staticDephase
    dsimp only
    rw [mul_one, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    have hconj : (starRingEnd ℂ) (Complex.I * ((ω i * (TE / 2) : ℝ) : ℂ)) =
        -(Complex.I * ((ω i * (TE / 2) : ℝ) : ℂ)) := by
      rw [map_mul, Complex.conj_I, Complex.conj_ofReal]
      ring
    rw [hconj, add_neg_cancel, Complex.exp_zero]
  simp [hterm]

/-- Unrefocused gradient-echo scalar magnitude record `‖∑ exp(i ω_i TE)‖`. -/
noncomputable def greMagnitude {N : ℕ} (ω : Fin N → ℝ) (TE : ℝ) : ℝ :=
  ‖∑ i : Fin N, staticDephase ω TE (fun _ => (1 : ℂ)) i‖

/-- Gradient-echo BOLD magnitude readout packaged as a finite imaging registration
`NeuroImaging.Ontology.ImageRegistration` (`Unification.Registration.RecordMap`). -/
noncomputable def greRecordMap {N : ℕ} (TE : ℝ) : ImageRegistration (Fin N → ℝ) ℝ where
  toRecord ω := {greMagnitude ω TE}

/-- Gradient-echo magnitude is bounded above by the coherent spin count `N`. -/
theorem greMagnitude_le_card {N : ℕ} (ω : Fin N → ℝ) (TE : ℝ) :
    greMagnitude ω TE ≤ (N : ℝ) := by
  unfold greMagnitude staticDephase
  calc
    ‖∑ i : Fin N, Complex.exp (Complex.I * ((ω i * TE : ℝ) : ℂ)) * 1‖
      ≤ ∑ i : Fin N, ‖Complex.exp (Complex.I * ((ω i * TE : ℝ) : ℂ)) * 1‖ :=
        norm_sum_le _ _
    _ = ∑ _i : Fin N, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_one, mul_comm, Complex.norm_exp_ofReal_mul_I]
    _ = (N : ℝ) := by simp

/-- **Separation between reversible dephasing and unrefocused GRE record:** on a 2-spin
ensemble with offsets `![0, π / TE]` (`TE > 0`), the gradient-echo record collapses completely
to `0`, while the spin echo restores the full coherent amplitude `2`. -/
theorem spin_echo_recovers_canceled_gre {TE : ℝ} (hTE : TE ≠ 0) :
    let ω : Fin 2 → ℝ := ![0, Real.pi / TE]
    greMagnitude ω TE = 0 ∧
      ‖∑ i : Fin 2, spinEcho ω TE (fun _ => (1 : ℂ)) i‖ = 2 := by
  intro ω
  constructor
  · unfold greMagnitude staticDephase
    rw [Fin.sum_univ_two]
    simp only [ω, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, mul_zero,
      Complex.ofReal_zero, Complex.exp_zero, mul_one]
    have hpi : Real.pi / TE * TE = Real.pi := div_mul_cancel₀ Real.pi hTE
    rw [hpi, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]
    norm_num
  · rw [spin_echo_refocuses_static]
    norm_num

end NeuroImaging.Bio.Susceptibility

#print axioms NeuroImaging.Bio.Susceptibility.deltaChiBloodQ_cast
#print axioms NeuroImaging.Bio.Susceptibility.deltaChiBlood_fully_oxygenated
#print axioms NeuroImaging.Bio.Susceptibility.deltaChiBlood_strictMono_deoxy
#print axioms NeuroImaging.Bio.Susceptibility.cylinderFieldOffset_cgs_eq_si
#print axioms NeuroImaging.Bio.Susceptibility.cylinderFieldOffset_parallel_zero
#print axioms NeuroImaging.Bio.Susceptibility.cylinderFieldOffset_perp
#print axioms NeuroImaging.Bio.Susceptibility.cylinderFieldOffset_azimuthal_pi_periodic
#print axioms NeuroImaging.Bio.Susceptibility.cylinderFieldOffset_azimuthal_quadrupole_flip
#print axioms NeuroImaging.Bio.Susceptibility.cylinderFieldOffset_azimuthal_mean_zero
#print axioms NeuroImaging.Bio.Susceptibility.isotropic_sin_sq_average
#print axioms NeuroImaging.Bio.Susceptibility.StaticDephasingModel.deoxySlope_pos
#print axioms NeuroImaging.Bio.Susceptibility.StaticDephasingModel.r2star_eq_affine
#print axioms NeuroImaging.Bio.Susceptibility.StaticDephasingModel.r2star_strictMono_deoxy
#print axioms NeuroImaging.Bio.Susceptibility.StaticDephasingModel.r2star_strictAnti_oxygenation
#print axioms NeuroImaging.Bio.Susceptibility.yablonskiy_haacke_si_cgs_prefactor
#print axioms NeuroImaging.Bio.Susceptibility.r2starQ_cast
#print axioms NeuroImaging.Bio.Susceptibility.susceptibility_phase_is_reversible_whole
#print axioms NeuroImaging.Bio.Susceptibility.staticDephase_carry_forward
#print axioms NeuroImaging.Bio.Susceptibility.spin_echo_refocuses_static
#print axioms NeuroImaging.Bio.Susceptibility.greMagnitude_le_card
#print axioms NeuroImaging.Bio.Susceptibility.spin_echo_recovers_canceled_gre
