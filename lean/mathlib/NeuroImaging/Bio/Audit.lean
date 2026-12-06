import NeuroImaging.Bio.Membrane
import NeuroImaging.Bio.Cable
import NeuroImaging.Bio.Diffusion
import NeuroImaging.Bio.Haemodynamics
import NeuroImaging.Bio.Susceptibility
import NeuroImaging.Bio.NeurovascularCoupling
import NeuroImaging.Bio.Astrocyte

/-!
# NeuroImaging.Bio Golden-Vector Checks and Foundation Audit

Exact computable rational (`ℚ`) golden vectors proved by kernel reduction (`rfl` / `norm_num`)
for future cross-verification against a Rust implementation, together with `#print axioms`
checks across all seven biological physics modules.
-/

namespace NeuroImaging.Bio.Audit

open NeuroImaging.Bio.Membrane
open NeuroImaging.Bio.Cable
open NeuroImaging.Bio.Diffusion
open NeuroImaging.Bio.Haemodynamics
open NeuroImaging.Bio.Susceptibility
open NeuroImaging.Bio.NeurovascularCoupling
open NeuroImaging.Bio.Astrocyte

/-! ### 1. Exact rational golden vectors (proved in the kernel) -/

/-- Mammalian resting neuron GHK permeability-weighted ratio
(`P_K : P_Na : P_Cl = 1 : 0.04 : 0.45`, `[K]_o=5, [K]_i=140, [Na]_o=145, [Na]_i=12, [Cl]_o=120, [Cl]_i=4`). -/
theorem golden_ghkRatio :
    ghkRatioQ 1 (1 / 25) (9 / 20) 5 140 145 12 120 4 = 315 / 4862 := by
  norm_num [ghkRatioQ]

/-- Passive membrane time constant (`100 MΩ · 100 pF = 10 ms = 1 / 100 s`). -/
theorem golden_membraneTau :
    MembraneRC.tauQ 100000000 (1 / 10000000000) = 1 / 100 := by
  norm_num [MembraneRC.tauQ]

/-- Asymmetric 3-way Rall branch (`3³ + 4³ + 5³ = 6³`, diameters `9, 16, 25` matching `36`). -/
theorem golden_rall345 :
    rallSqrtCheckQ 6 [3, 4, 5] = true := by
  norm_num [rallSqrtCheckQ]

/-- Finite cable segment conductance step (`G_∞ = 2, tanh l = 1/2, G_load = 1 ⇒ G_in = 8/5`). -/
theorem golden_cableStep :
    cableSegmentConductanceQ 2 (1 / 2) 1 = 8 / 5 := by
  norm_num [cableSegmentConductanceQ]

/-- 3D free-water MSD (`D = 3 × 10⁻³ mm²/s`, `t = 1 s ⇒ MSD = 9 / 500 mm²`) and
tortuous extracellular diffusivity (`λ = 8 / 5 = 1.6 ⇒ D* = 3 / 2560 mm²/s`). -/
theorem golden_diffusion :
    msdQ 3 (3 / 1000) 1 = 9 / 500 ∧
      effectiveDiffusivityQ (3 / 1000) ((8 / 5) ^ 2) = 3 / 2560 ∧
      plateLongTimeMSDQ 12 = 24 ∧
      sphereLongTimeMSDQ 5 = 30 := by
  norm_num [msdQ, effectiveDiffusivityQ, plateLongTimeMSDQ, sphereLongTimeMSDQ]

/-- Haemodynamics golden values: Hill half-saturation, resting OEF `40%`, Fick `CMRO₂`, and
Poiseuille `Q / π`. -/
theorem golden_haemodynamics :
    hillSaturationQ 27 27 3 = 1 / 2 ∧
      oefQ 20 12 = 2 / 5 ∧
      cmro2Q (2 / 5) 50 20 = 400 ∧
      poiseuilleFlowDivPiQ 16 2 1 2 = 16 := by
  norm_num [hillSaturationQ, oefQ, cmro2Q, poiseuilleFlowDivPiQ]

/-- Blood susceptibility difference (`Hct = 0.4, Y = 0.6, Δχ_do = 0.27 ppm CGS`). -/
theorem golden_susceptibility :
    deltaChiBloodQ (2 / 5) (3 / 5) deltaChiDoSpees2001CGSQ = 27 / 625000000 := by
  norm_num [deltaChiBloodQ, deltaChiDoSpees2001CGSQ]

/-- Balloon baseline eigenvalues (`α = 2/5, τ₀ = 2, τ_v = 0 ⇒ (-5/4, -1/2)`) and Obata BOLD. -/
theorem golden_nvc :
    balloonEigenvaluesQ (2 / 5) 2 0 = (-5 / 4, -1 / 2) ∧
      boldObataQ (3 / 100) 7 2 2 (6 / 5) (4 / 5) = 1 / 20 ∧
      boldLinearApproxQ (3 / 100) (-1) = 3 / 100 := by
  norm_num [balloonEigenvaluesQ, boldObataQ, boldLinearApproxQ]

/-- 3-astrocyte linear chain with weights `w₀₁ = 2`, `w₁₂ = 3` and state `x = ![1, 0, -1]`:
exact Dirichlet quadratic form `xᵀ L x = 2(1 - 0)² + 3(0 - (-1))² = 5`. -/
def chain3Weights (i j : Fin 3) : ℚ :=
  if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) then 2
  else if (i.val = 1 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 1) then 3
  else 0

theorem golden_astrocyteQuadForm :
    quadFormQ chain3Weights ![1, 0, -1] = 5 := by
  norm_num [quadFormQ, laplacianQ, chain3Weights, dotProduct, Matrix.mulVec, Fin.sum_univ_three]

end NeuroImaging.Bio.Audit

/-! ### 2. Cross-module foundation audit (`#print axioms`) -/

#print axioms NeuroImaging.Bio.Membrane.nernst_iff_boltzmann_equilibrium
#print axioms NeuroImaging.Bio.Membrane.ghk_reduces_to_nernst_K
#print axioms NeuroImaging.Bio.Membrane.rc_subthreshold_carry_forward
#print axioms NeuroImaging.Bio.Membrane.membrane_cut_heat_ge_landauer
#print axioms NeuroImaging.Bio.Cable.steadyDecay_solves_cable_ode
#print axioms NeuroImaging.Bio.Cable.DendriteTree.rall_tree_equivalent_cylinder
#print axioms NeuroImaging.Bio.Diffusion.gaussianPropagator1D_solves_diffusion
#print axioms NeuroImaging.Bio.Diffusion.msd_nd
#print axioms NeuroImaging.Bio.Diffusion.twoCompartmentMSD_short_time
#print axioms NeuroImaging.Bio.Diffusion.twoCompartmentMSD_long_time
#print axioms NeuroImaging.Bio.Haemodynamics.hillSaturation_strictMono
#print axioms NeuroImaging.Bio.Haemodynamics.fick_principle
#print axioms NeuroImaging.Bio.Haemodynamics.poiseuille_flow_from_profile
#print axioms NeuroImaging.Bio.Susceptibility.cylinderFieldOffset_azimuthal_mean_zero
#print axioms NeuroImaging.Bio.Susceptibility.StaticDephasingModel.r2star_strictMono_deoxy
#print axioms NeuroImaging.Bio.Susceptibility.susceptibility_phase_is_reversible_whole
#print axioms NeuroImaging.Bio.Susceptibility.spin_echo_refocuses_static
#print axioms NeuroImaging.Bio.NeurovascularCoupling.BalloonParams.steady_state_iff
#print axioms NeuroImaging.Bio.NeurovascularCoupling.BalloonParams.jacobian_stable
#print axioms NeuroImaging.Bio.NeurovascularCoupling.bold_linearisation_error_bound
#print axioms NeuroImaging.Bio.NeurovascularCoupling.discreteConvolve_shift
#print axioms NeuroImaging.Bio.Astrocyte.SyncytiumGraph.laplacian_eigenvalues_mono
#print axioms NeuroImaging.Bio.Astrocyte.SyncytiumGraph.finrank_ker_laplacian_eq_card_components
#print axioms NeuroImaging.Bio.Audit.golden_ghkRatio
#print axioms NeuroImaging.Bio.Audit.golden_membraneTau
#print axioms NeuroImaging.Bio.Audit.golden_rall345
#print axioms NeuroImaging.Bio.Audit.golden_cableStep
#print axioms NeuroImaging.Bio.Audit.golden_diffusion
#print axioms NeuroImaging.Bio.Audit.golden_haemodynamics
#print axioms NeuroImaging.Bio.Audit.golden_susceptibility
#print axioms NeuroImaging.Bio.Audit.golden_nvc
#print axioms NeuroImaging.Bio.Audit.golden_astrocyteQuadForm
