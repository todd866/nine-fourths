import NeuroImaging.Ontology
import NeuroImaging.Spin
import NeuroImaging.Bloch
import NeuroImaging.Echo
import NeuroImaging.KSpace
import NeuroImaging.Sequences

/-!
# Axiom Audit and Exact Rational Golden Vectors for NeuroImaging

This module verifies:
1. **Exact rational golden vectors** (checked by kernel reduction / `norm_num`, purely
   kernel-verified) for every computable `ℚ` definition across `Ontology`, `Spin`, `Bloch`,
   `Echo`, `KSpace`, and `Sequences`, providing reference outputs for external numerical
   implementations.
2. **Central `#print axioms` checks** across the library's headline theorems (supplementing
   the per-module `#print axioms` blocks and the automated audit in `verify.sh`).
-/

namespace NeuroImaging.Axioms

open NeuroImaging.Ontology
open NeuroImaging.Spin
open NeuroImaging.Bloch
open NeuroImaging.Echo
open NeuroImaging.KSpace
open NeuroImaging.Sequences

/-! ## 1. Exact rational golden vectors (for cross-language numerical verification) -/

/-- Pure transverse state `(1, 0, 0)` has purity `1`; fully dephased `(0, 0, 0)` has purity `1/2`. -/
theorem golden_blochPurityQ :
    blochPurityQ 1 0 0 = 1 ∧
    blochPurityQ 0 0 0 = 1 / 2 ∧
    blochPurityQ (1 / 2) 0 0 = 5 / 8 := by
  norm_num [blochPurityQ]

/-- Larmor frequencies at `B₀ = 3 T` for `¹H`, `¹³C`, `²³Na`, `³¹P`, `¹⁹F`, and `¹²⁹Xe`
(in `MHz`, exact rationals from Harris et al. IUPAC 2001 / Bernstein et al. 2004). -/
theorem golden_larmorFreqMHzQ_3T :
    larmorFreqMHzQ .H1 3 = 127732434 / 1000000 ∧
    larmorFreqMHzQ .C13 3 = 321252 / 10000 ∧
    larmorFreqMHzQ .Na23 3 = 33786 / 1000 ∧
    larmorFreqMHzQ .P31 3 = 51705 / 1000 ∧
    larmorFreqMHzQ .F19 3 = 120234 / 1000 ∧
    larmorFreqMHzQ .Xe129 3 = -35331 / 1000 := by
  norm_num [larmorFreqMHzQ, gammaBarMHzPerT, nucleusSpec]

/-- Curie-law magnetisation golden vector: `curieM0Q 1 2 3 4 5 = 36 / 5`. -/
theorem golden_curieM0Q :
    curieM0Q 1 2 3 4 5 = 36 / 5 := by
  norm_num [curieM0Q]

/-- RF pulse flip angle golden vector: `flipAngleQ 42 5 (1/100) = 21 / 10`. -/
theorem golden_flipAngleQ :
    flipAngleQ 42 5 (1 / 100) = 21 / 10 := by
  norm_num [flipAngleQ]

/-- Spoiled steady-state golden vector at `M₀ = 1`, `E₁ = 3/5`, `cos α = 3/5`, `sin α = 4/5`
(exact Ernst angle on the 3–4–5 Pythagorean triple!):
`M_z,ss = 5/8`, `M_xy,ss = 1/2`. -/
theorem golden_spoiledSteady_ernst345 :
    spoiledSteadyMzQ 1 (3 / 5) (3 / 5) = 5 / 8 ∧
    spoiledSteadyTransverseQ 1 (3 / 5) (4 / 5) (3 / 5) = 1 / 2 := by
  norm_num [spoiledSteadyMzQ, spoiledSteadyTransverseQ]

/-- `T₂*` golden vector: `T₂ = 1/10` s (`100 ms`), `γ ΔB₀ = 15 s⁻¹` gives `T₂* = 1/25` s (`40 ms`). -/
theorem golden_T2StarQ :
    T2StarQ (1 / 10) 3 5 = 1 / 25 := by
  norm_num [T2StarQ]

/-- k-space FOV, resolution, and step golden vectors: `Δk = 4 m⁻¹` gives `FOV = 1/4 m` (`250 mm`),
`k_max = 512 m⁻¹` gives `Δx = 1/1024 m` (`≈ 0.977 mm`). -/
theorem golden_kSpaceQ :
    fovQ 4 = 1 / 4 ∧
    resolutionQ 512 = 1 / 1024 ∧
    kStepQ 42 (1 / 100) (1 / 1000) = 21 / 50000 := by
  norm_num [fovQ, resolutionQ, kStepQ]

/-- Squared SNR golden vector: doubling voxel volume quadruples `SNR²`; quadrupling acquisition
time quadruples `SNR²`. -/
theorem golden_snrSqQ :
    snrSqQ 1 2 1 1 = 4 ∧
    snrSqQ 1 1 4 1 = 4 := by
  norm_num [snrSqQ]

/-- Pulse sequence golden vectors: SPGR, spin echo, and inversion recovery at null (`E_TI = 1/2`). -/
theorem golden_sequencesQ :
    spgrSignalQ 1 (4 / 5) (3 / 5) (3 / 5) (1 / 2) = 1 / 4 ∧
    spinEchoSignalQ 1 (1 / 4) (1 / 2) = 3 / 8 ∧
    inversionRecoveryMzQ 1 (1 / 2) = 0 := by
  norm_num [spgrSignalQ, spoiledSteadyTransverseQ, spinEchoSignalQ, inversionRecoveryMzQ]

end NeuroImaging.Axioms

/-! ## 2. Central axioms audit across NeuroImaging -/

-- Ontology
#print axioms NeuroImaging.Ontology.blochDensity_posSemidef
#print axioms NeuroImaging.Ontology.blochDensity_defines_record
#print axioms NeuroImaging.Ontology.phaseRotationUnitary_reversible
#print axioms NeuroImaging.Ontology.t2Dephasing_solves_gksl
#print axioms NeuroImaging.Ontology.t2Dephasing_irreversible
#print axioms NeuroImaging.Ontology.completeDephasing_blockDiagonalises
#print axioms NeuroImaging.Ontology.thresholdCut_is_restoring
#print axioms NeuroImaging.Ontology.imageRecord_landauer_floor
#print axioms NeuroImaging.Ontology.finite_voxel_channel_lower
#print axioms NeuroImaging.Ontology.voxel_diagonal_is_partByPart

-- Spin
#print axioms NeuroImaging.Spin.precession_expectation_is_rotZ
#print axioms NeuroImaging.Spin.larmor_precession_is_reversible_whole
#print axioms NeuroImaging.Spin.boltzmann_polarisation_eq_tanh
#print axioms NeuroImaging.Spin.tanh_high_temp_error
#print axioms NeuroImaging.Spin.equilibriumM0_curie_error
#print axioms NeuroImaging.Spin.thermalEquilibrium_isDiag_and_psd

-- Bloch
#print axioms NeuroImaging.Bloch.isBlochSolution_iff_rotating
#print axioms NeuroImaging.Bloch.freeRelaxation_solves
#print axioms NeuroImaging.Bloch.freeRelaxation_unique
#print axioms NeuroImaging.Bloch.rfPulseX_blochDensity
#print axioms NeuroImaging.Bloch.rfPulseX_is_reversible_whole
#print axioms NeuroImaging.Bloch.spoiledSteadyMz_unique_fixed_point
#print axioms NeuroImaging.Bloch.ernstAngle_maximises_spoiledSignal

-- Echo
#print axioms NeuroImaging.Echo.fid_norm_le_t2_envelope
#print axioms NeuroImaging.Echo.T2Star_le_T2
#print axioms NeuroImaging.Echo.spinEcho_refocuses_static_offsets
#print axioms NeuroImaging.Echo.spinEcho_pure_static_perfect_recovery
#print axioms NeuroImaging.Echo.randomPhase_strict_decay
#print axioms NeuroImaging.Echo.independentRandomPhase_echo_decays
#print axioms NeuroImaging.Echo.no_pulse_restores_irreversible_dephasing
#print axioms NeuroImaging.Echo.cpmgEcho_refocuses_all_n
#print axioms NeuroImaging.Echo.stimulatedEcho_exact_decomposition

-- KSpace
#print axioms NeuroImaging.KSpace.continuumKSpace_constant_gradient
#print axioms NeuroImaging.KSpace.fov_eq_N_mul_resolution
#print axioms NeuroImaging.KSpace.dft1D_inversion
#print axioms NeuroImaging.KSpace.kSpace3D_inversion
#print axioms NeuroImaging.KSpace.aliasing_wrapAround
#print axioms NeuroImaging.KSpace.nyquist_no_aliasing
#print axioms NeuroImaging.KSpace.aliasing_creates_record_collision
#print axioms NeuroImaging.KSpace.kSpace1D_hermitian_symmetry
#print axioms NeuroImaging.KSpace.kSpace3D_hermitian_symmetry
#print axioms NeuroImaging.KSpace.partialFourier_reconstructs_real_object
#print axioms NeuroImaging.KSpace.snr_scales_voxelVolume_and_sqrt_time
#print axioms NeuroImaging.KSpace.kSpace_registration_landauer_floor
#print axioms NeuroImaging.KSpace.kSpace_channel_rank_lower

-- Sequences
#print axioms NeuroImaging.Sequences.spgrSignal_from_bloch
#print axioms NeuroImaging.Sequences.spgrSignal_maximised_at_ernst
#print axioms NeuroImaging.Sequences.spinEchoSignal_from_bloch
#print axioms NeuroImaging.Sequences.spinEchoSignalExact_from_bloch
#print axioms NeuroImaging.Sequences.inversionRecovery_from_bloch
#print axioms NeuroImaging.Sequences.inversionRecovery_null_point_iff
#print axioms NeuroImaging.Sequences.t1w_shorter_T1_brighter
#print axioms NeuroImaging.Sequences.t2w_longer_T2_brighter
#print axioms NeuroImaging.Sequences.pdw_long_TR_limit
#print axioms NeuroImaging.Sequences.inversion_nulling_in_record_kernel

-- Golden vectors
#print axioms NeuroImaging.Axioms.golden_blochPurityQ
#print axioms NeuroImaging.Axioms.golden_larmorFreqMHzQ_3T
#print axioms NeuroImaging.Axioms.golden_curieM0Q
#print axioms NeuroImaging.Axioms.golden_flipAngleQ
#print axioms NeuroImaging.Axioms.golden_spoiledSteady_ernst345
#print axioms NeuroImaging.Axioms.golden_T2StarQ
#print axioms NeuroImaging.Axioms.golden_kSpaceQ
#print axioms NeuroImaging.Axioms.golden_snrSqQ
#print axioms NeuroImaging.Axioms.golden_sequencesQ
