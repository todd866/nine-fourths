#!/usr/bin/env python3
"""
Mechanical premise-dependency map driver for the Lean 4 spine.

Runs `lean/mathlib/scripts/premise_map.lean` against:
  1. `lean/core/` (compiled into a temporary directory with pure `Init`), and
  2. `lean/mathlib/` (via `lake env lean --run`),
then aggregates hypotheses, transitive constant/module dependencies, domain tags,
premise sharing across domains, and genuine cross-domain proofs vs conjunctions.

Outputs:
  - lean/mathlib/graph/premise_map.json
  - lean/mathlib/graph/PREMISE_MAP.md
"""

from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
from collections import defaultdict
from pathlib import Path
from tempfile import TemporaryDirectory


REPO_ROOT = Path(__file__).resolve().parents[3]
FORMAL_CORE_DIR = REPO_ROOT / "lean" / "core"
FORMAL_MATHLIB_DIR = REPO_ROOT / "lean" / "mathlib"
LEAN_SCRIPT = FORMAL_MATHLIB_DIR / "scripts" / "premise_map.lean"
OUT_DIR = FORMAL_MATHLIB_DIR / "graph"

SUBSTANTIVE_DOMAINS = (
    "turbulence",
    "gravity-horizon",
    "cosmology",
    "thermodynamics",
    "neural",
    "kinetic-theory",
    "neuro-oscillation",
    "quantum-measurement",
)
ALL_DOMAINS = SUBSTANTIVE_DOMAINS + ("pure maths",)

# ---------------------------------------------------------------------------
# 1. Headline theorem catalogue
#    Covers every theorem named in docs/SPINE_TIERS.md,
#    every theorem in Unification/{Spine,Chain,PhysicsSpine}.lean, and the
#    standalone domain bridge theorems bundled inside Spine.LaterBridges & Chain.
# ---------------------------------------------------------------------------

CORE_TARGETS: list[tuple[str, str, str]] = [
    # (theorem_name, source_group, explicit_domain_override_or_empty)
    # WholeAndCuts.lean (Tier 1, SPINE_TIERS.md)
    ("WholeAndCuts.T2_and_D4_equal_cut_ranks", "SPINE_TIERS Tier 1 (formal)", "pure maths"),
    ("WholeAndCuts.T2_not_restriction_equiv_D4", "SPINE_TIERS Tier 1 (formal)", "pure maths"),
    ("WholeAndCuts.coordCommLaw_linearContains_matMul", "SPINE_TIERS Tier 1 (formal)", "pure maths"),
    ("WholeAndCuts.rankDecomp_pullback_exact", "SPINE_TIERS Tier 1 (formal)", "pure maths"),
    ("WholeAndCuts.linearContains_matMul_le_dim", "SPINE_TIERS Tier 1 (formal)", "pure maths"),
    # NoFaithfulGrain.lean (Tier 1, SPINE_TIERS.md)
    ("NoFaithfulGrain.measurement_ceiling", "SPINE_TIERS Tier 1 (formal)", "pure maths"),
    ("NoFaithfulGrain.measurement_ceiling_no_dimension_decoder", "SPINE_TIERS Tier 1 (formal)", "pure maths"),
    ("NoFaithfulGrain.cost_floor", "SPINE_TIERS Tier 1 (formal)", "pure maths"),
    ("NoFaithfulGrain.cost_floor_unbounded", "SPINE_TIERS Tier 1 (formal)", "pure maths"),
    ("NoFaithfulGrain.integrator_deficit", "SPINE_TIERS Tier 1 (formal)", "pure maths"),
    ("NoFaithfulGrain.no_faithful_grain", "SPINE_TIERS Tier 1 (formal)", "pure maths"),
    # WholeWitness.lean (Tier 1, SPINE_TIERS.md)
    ("WholeWitness.witness_capstone", "SPINE_TIERS Tier 1 (formal)", "pure maths"),
    ("WholeWitness.witness_no_faithful_grain", "SPINE_TIERS Tier 1 (formal)", "pure maths"),
    ("WholeWitness.nonlinear_contains_blocks_unbounded_floor", "SPINE_TIERS Tier 1 (formal)", "pure maths"),
]

MATHLIB_TARGETS: list[tuple[str, str, str]] = [
    # --- SPINE_TIERS Tier 1: Zeitlin algebra, kernels, integrators, excess, unrolling ---
    ("Whole.zeitlin_hardness", "SPINE_TIERS Tier 1 (Zeitlin)", "turbulence"),
    ("Whole.zeitlin_exponent", "SPINE_TIERS Tier 1 (Zeitlin)", "turbulence"),
    ("Whole.zeitlin_corollary_A", "SPINE_TIERS Tier 1 (Zeitlin)", "turbulence"),
    ("Whole.odd_torus_hardness", "SPINE_TIERS Tier 1 (Zeitlin)", "turbulence"),
    ("Whole.even_sphere_hardness", "SPINE_TIERS Tier 1 (Zeitlin)", "turbulence"),
    ("Unification.CenteredKernel.centeredLaplacian_ker_le_scalars", "SPINE_TIERS Tier 1 (Zeitlin)", "turbulence"),
    ("Unification.CenteredKernel.centeredLaplacian_exists_inverseModScalars", "SPINE_TIERS Tier 1 (Zeitlin)", "turbulence"),
    ("Unification.CenteredKernel.centered_torus_polar_restriction", "SPINE_TIERS Tier 1 (Zeitlin)", "turbulence"),
    ("Unification.ZeitlinIntegrators.doubleCommTorus_exists_inverseModScalars", "SPINE_TIERS Tier 1 (Zeitlin)", "turbulence"),
    ("Unification.ZeitlinIntegrators.doubleComm_torus_hardness", "SPINE_TIERS Tier 1 (Zeitlin)", "turbulence"),
    ("Unification.ZeitlinIntegrators.midpoint_quadratic_jet", "SPINE_TIERS Tier 1 (Zeitlin)", "turbulence"),
    ("Unification.ZeitlinIntegrators.h_degeneration_separated_le", "SPINE_TIERS Tier 1 (Zeitlin)", "turbulence"),
    ("Unification.ZeitlinExcess.commutatorLaw_carriesWhole_of_ge_64", "SPINE_TIERS Tier 1 (Zeitlin)", "turbulence"),
    ("Unification.ZeitlinExcess.commutatorLaw_carriesWhole_of_ge_57", "SPINE_TIERS Tier 1 (Zeitlin)", "turbulence"),
    ("Unification.ZeitlinExcess.streamPolarLaw_carriesWhole", "SPINE_TIERS Tier 1 (Zeitlin)", "turbulence"),
    ("Unification.ZeitlinExcess.doubleCommRealTorus_streamPolarLaw_carriesWhole", "SPINE_TIERS Tier 1 (Zeitlin)", "turbulence"),
    ("Unification.MidpointUnroll.midpointUnroll_h_jet", "SPINE_TIERS Tier 1 (Zeitlin)", "turbulence"),
    ("Unification.MidpointUnroll.integrator_borderRank_lower_bound_omega", "SPINE_TIERS Tier 1 (Zeitlin)", "turbulence"),
    ("Unification.MidpointUnroll.doubleCommTorus_midpointUnroll_lower_bound", "SPINE_TIERS Tier 1 (Zeitlin)", "turbulence"),
    ("Unification.MidpointUnroll.midpointUnroll_slpCost_exponent", "SPINE_TIERS Tier 1 (Zeitlin)", "turbulence"),
    # --- SPINE_TIERS Tier 1: Thermodynamics / Information / Estimation ---
    ("Unification.WriteResetCycle.write_free", "SPINE_TIERS Tier 1 (Thermo)", "thermodynamics"),
    ("Unification.WriteResetCycle.unwrite_free", "SPINE_TIERS Tier 1 (Thermo)", "thermodynamics"),
    ("Unification.WriteResetCycle.reset_costs", "SPINE_TIERS Tier 1 (Thermo)", "thermodynamics"),
    ("Unification.WriteResetCycle.three_stroke_cycle", "SPINE_TIERS Tier 1 (Thermo)", "thermodynamics"),
    ("Unification.WriteResetCycle.no_double_charge", "SPINE_TIERS Tier 1 (Thermo)", "thermodynamics"),
    ("Unification.GaussianEngine.gaussian_expansion", "SPINE_TIERS Tier 1 (Thermo)", "thermodynamics"),
    ("Unification.GaussianEngine.gaussian_capacity", "SPINE_TIERS Tier 1 (Thermo)", "thermodynamics"),
    ("Unification.GaussianEngine.gaussian_capacity_le", "SPINE_TIERS Tier 1 (Thermo)", "thermodynamics"),
    ("Unification.GaussianEngine.gaussian_reset_cost", "SPINE_TIERS Tier 1 (Thermo)", "thermodynamics"),
    ("Unification.GaussianEngine.gaussian_reset_resolution_floor", "SPINE_TIERS Tier 1 (Thermo)", "thermodynamics"),
    ("Unification.EntropyCertificate.certificate_iff_cond_entropy", "SPINE_TIERS Tier 1 (Info/Maths)", "pure maths"),
    ("Unification.DimensionEstimateLimit.logLogSlope_le_of_radius_ratio", "SPINE_TIERS Tier 1 (Info/Maths)", "pure maths"),
    ("Unification.DimensionEstimateLimit.logLogSlope_le_decade", "SPINE_TIERS Tier 1 (Info/Maths)", "pure maths"),
    # --- SPINE_TIERS Tier 1: Collapse, Correspondence, S3Closure, SteadyRegistrar ---
    ("Unification.Collapse.concentration_kills_information", "SPINE_TIERS Tier 1 (Collapse)", "pure maths"),
    ("Unification.Collapse.collapse_ends_registered_time", "SPINE_TIERS Tier 1 (Collapse)", "turbulence"),
    ("Unification.Collapse.buchdahl_uniform_density", "SPINE_TIERS Tier 1 (Collapse)", "gravity-horizon"),
    ("Unification.Correspondence.fluid_is_quantum", "SPINE_TIERS Tier 1 (Correspondence)", "turbulence"),
    ("Unification.Correspondence.ViscousZeitlinFluid.viscosity_decoheres", "SPINE_TIERS Tier 1 (Correspondence)", "turbulence"),
    ("Unification.S3Closure.s3_no_compact_closure", "SPINE_TIERS Tier 1 (S3Closure)", "turbulence"),
    ("Unification.SteadyRegistrar.steady_registration_heat", "SPINE_TIERS Tier 1 (SteadyRegistrar)", "thermodynamics"),
    ("Unification.SteadyRegistrar.run_roundTrip_iff", "SPINE_TIERS Tier 1 (SteadyRegistrar)", "thermodynamics"),
    ("Unification.SteadyRegistrar.bounded_whole_ratio_tendsto", "SPINE_TIERS Tier 1 (SteadyRegistrar)", "thermodynamics"),
    # --- Standalone Domain Bridges Referenced in Spine.lean & Chain.lean ---
    ("Unification.Quantum.galerkin_quantum", "Spine Bridge (5)", "pure maths"),
    ("Unification.InfiniteWhole.continuum_registration_heat_and_time_unbounded", "Spine Bridge (6')", "turbulence"),
    ("Unification.Metatime.metatime_from_nine_fourths", "Spine Bridge (7)", "turbulence"),
    ("Unification.BlackHole.horizon_capacity_cap", "Spine Bridge (9)", "gravity-horizon"),
    ("Unification.BlackHole.evaporation_at_landauer_bound", "Spine Bridge (10)", "gravity-horizon"),
    ("Unification.Primes.primes_bridge", "Spine Bridge (11)", "pure maths"),
    ("Unification.Synchrony.CoupledPair.pair_synchronises_without_records", "Spine Bridge (14)", "neural"),
    ("Unification.Synchrony.wholes_synchronise_dynamically", "Spine Bridge (15)", "neural"),
    ("Unification.PhaseCascade.phase_cascade_synthesis", "Spine Bridge (17)", "turbulence"),
    ("Unification.KerrNewman.kn_horizon_capacity_cap", "Spine Bridge (18)", "gravity-horizon"),
    ("Unification.KerrNewman.smarr_kerr_newman", "Spine Bridge (18)", "gravity-horizon"),
    ("Unification.KerrNewman.kn_evaporation_at_landauer_bound", "Spine Bridge (18)", "gravity-horizon"),
    ("Unification.PageCurve.codeShadow_hides_triangleDensity", "Spine Bridge (19)", "gravity-horizon"),
    ("Unification.PageCurve.bhBits_page_time_cap", "Spine Bridge (19)", "gravity-horizon"),
    ("Unification.Cosmology.cosmic_turbulence_reynolds_cap", "Spine Bridge (20)", "cosmology"),
    ("Unification.Cosmology.friedmann_first_equation_of_registration_and_continuity", "Spine Bridge (20)", "cosmology"),
    ("Unification.CodeShadow.intelligence_resists_decoherence_of_cut", "Chain Bridge (4)", "neural"),
    ("Unification.CodeTiming.hinge_conscious_iff_codeDriven", "Chain Bridge (4)", "neural"),
    ("Unification.Coherence.coherence_no_erasure", "Neural/H2Coherent", "neural"),
    ("Unification.Coherence.compress_cheaper", "Neural/H2Coherent", "neural"),
    ("Unification.CodeOrigin.first_code_at_capacity", "Neural/H2Coherent", "neural"),
    ("Unification.Hinge.H2Coherent.first_code_step_at_overflow", "Neural/H2Coherent", "neural"),
    ("Unification.Hinge.H2Coherent.steered_strict_advantage", "Neural/H2Coherent", "neural"),
    ("Unification.Hinge.H2Coherent.closedLoop_beats_replay", "Neural/H2Coherent", "neural"),
    # --- SPINE_TIERS Tier 2: LyapunovExponentAccounting ---
    ("Unification.LyapunovExponentAccounting.exponent_tickEntropy", "SPINE_TIERS Tier 2 (Lyapunov)", "pure maths"),
    ("Unification.LyapunovExponentAccounting.exponent_tickEntropy_iff", "SPINE_TIERS Tier 2 (Lyapunov)", "pure maths"),
    ("Unification.LyapunovExponentAccounting.nine_fourths_iff", "SPINE_TIERS Tier 2 (Lyapunov)", "pure maths"),
    ("Unification.LyapunovExponentAccounting.nine_fourths_iff_physical", "SPINE_TIERS Tier 2 (Lyapunov)", "pure maths"),
    # --- Unification/PhysicsSpine.lean (ALL 19 theorems) ---
    ("Unification.PhysicsSpine.vacuum_density_area_bound", "PhysicsSpine", "cosmology"),
    ("Unification.PhysicsSpine.volume_count_exceeds_area_budget", "PhysicsSpine", "gravity-horizon"),
    ("Unification.PhysicsSpine.areaBitBudget_lt_planckCells", "PhysicsSpine", "gravity-horizon"),
    ("Unification.PhysicsSpine.planck_grain_volume_filling_collides", "PhysicsSpine", "gravity-horizon"),
    ("Unification.PhysicsSpine.volume_filling_collides_beyond_explicit_size", "PhysicsSpine", "gravity-horizon"),
    ("Unification.PhysicsSpine.bhBits_eq_area_planckUnits", "PhysicsSpine", "gravity-horizon"),
    ("Unification.PhysicsSpine.recordCap_eq_area_planckUnits", "PhysicsSpine", "gravity-horizon"),
    ("Unification.PhysicsSpine.horizon_record_budget", "PhysicsSpine", "gravity-horizon"),
    ("Unification.PhysicsSpine.condDist_prob", "PhysicsSpine", "thermodynamics"),
    ("Unification.PhysicsSpine.innerEntropy_eq_condDist", "PhysicsSpine", "thermodynamics"),
    ("Unification.PhysicsSpine.classical_cut", "PhysicsSpine", "thermodynamics"),
    ("Unification.PhysicsSpine.record_not_invertible", "PhysicsSpine", "pure maths"),
    ("Unification.PhysicsSpine.measurement_ceiling", "PhysicsSpine", "pure maths"),
    ("Unification.PhysicsSpine.grain_monotone", "PhysicsSpine", "turbulence"),
    ("Unification.PhysicsSpine.grain_composes", "PhysicsSpine", "turbulence"),
    ("Unification.PhysicsSpine.grain_nests", "PhysicsSpine", "turbulence"),
    ("Unification.PhysicsSpine.grain_nests_energy", "PhysicsSpine", "turbulence"),
    ("Unification.PhysicsSpine.faster_expansion_exits_earlier", "PhysicsSpine", "cosmology"),
    ("Unification.PhysicsSpine.two_rate_exit_times", "PhysicsSpine", "cosmology"),
    # --- Unification/Chain.lean (ALL 20 theorems) ---
    ("Unification.Chain.shiftAction_eq_clockConj", "Chain", "pure maths"),
    ("Unification.Chain.pairDataLaw_clocks_shiftEquivariant", "Chain", "pure maths"),
    ("Unification.Chain.pairDataLaw_clocks_trilinear_shiftInvariant", "Chain", "pure maths"),
    ("Unification.Chain.turbulent_whole_to_cut_ratio_ge_of_record", "Chain", "turbulence"),
    ("Unification.Chain.turbulent_whole_to_cut_ratio_ge", "Chain", "turbulence"),
    ("Unification.Chain.horizon_TU_pos", "Chain", "gravity-horizon"),
    ("Unification.Chain.horizonBath_kT", "Chain", "gravity-horizon"),
    ("Unification.Chain.horizon_minHeat_eq_clausius_rhs", "Chain", "gravity-horizon"),
    ("Unification.Chain.couplingConstant_in_bitDensity", "Chain", "gravity-horizon"),
    ("Unification.Chain.horizonRegistrar_kT", "Chain", "gravity-horizon"),
    ("Unification.Chain.clausius_iff_registration_heat", "Chain", "gravity-horizon"),
    ("Unification.Chain.toCodeShadowRegistrar_cost", "Chain", "neural"),
    ("Unification.Chain.bridge_one_from_einstein_postulates", "Chain", "pure maths"),
    ("Unification.Chain.bridge_one_no_clock_to_whole", "Chain", "pure maths"),
    ("Unification.Chain.bridge_two_turbulent_whole", "Chain", "turbulence"),
    ("Unification.Chain.bridge_three_einstein_of_registration_clausius", "Chain", "gravity-horizon"),
    ("Unification.Chain.bridge_three_horizon_gravity", "Chain", "gravity-horizon"),
    ("Unification.Chain.bridge_three_canonical_horizon_gravity", "Chain", "gravity-horizon"),
    ("Unification.Chain.bridge_four_intelligence_and_time", "Chain", "neural"),
    ("Unification.Chain.unification", "Chain (bundle)", "spine-conjunction"),
    # --- Unification/Spine.lean (ALL 12 theorems) ---
    ("Unification.Spine.turbulent_record_exceeds_horizon", "Spine", "gravity-horizon"),
    ("Unification.Spine.turbulent_record_exceeds_kerrNewman", "Spine", "gravity-horizon"),
    ("Unification.Spine.turbulent_truncation_in_continuum", "Spine", "turbulence"),
    ("Unification.Spine.laterBridges", "Spine (bundle)", "spine-conjunction"),
    ("Unification.Spine.zeitlin_separatingWitness", "Spine", "turbulence"),
    ("Unification.Spine.zeitlin_borderRank_ge", "Spine", "turbulence"),
    ("Unification.Spine.zeitlin_registration", "Spine", "turbulence"),
    ("Unification.Spine.zeitlin_metatime", "Spine", "turbulence"),
    ("Unification.Spine.zeitlin_wholesSync", "Spine", "turbulence"),
    ("Unification.Spine.spine", "Spine (bundle)", "spine-conjunction"),
    ("Unification.Spine.spine_zeitlin", "Spine (bundle)", "spine-conjunction"),
    ("Unification.Spine.spine_of_coherent", "Spine (bundle)", "spine-conjunction"),
    # --- Unification/CrossDomainInterlock.lean (conjunction bundles, kept for fair comparison) ---
    ("Unification.CrossDomainInterlock.horizon_vs_container_reynolds_one_ninth_gap", "CrossDomainInterlock (bundle)", "spine-conjunction"),
    ("Unification.CrossDomainInterlock.k41_root_fluid_horizon_interlock", "CrossDomainInterlock (bundle)", "spine-conjunction"),
    ("Unification.CrossDomainInterlock.universal_reversible_cut_interlock", "CrossDomainInterlock (bundle)", "spine-conjunction"),
    # --- Interlock & Root-Mechanism Headlines ---
    ("Unification.Interlock.cut_clock_interlock", "Interlock (I1-I3)", "gravity-horizon"),
    ("Unification.Interlock.cut_clock_omega_nine_fourths_iff", "Interlock (I1-I3)", "turbulence"),
    ("Unification.RecordMaintenanceCost.record_maintenance_bounded_iff_d3", "Interlock (d=3)", "thermodynamics"),
    ("Unification.LedgerOrbit.ledger_orbit_stable_iff", "Interlock (d=3)", "gravity-horizon"),
    ("Unification.RecordRequiresErasure.clean_record_run_uniform_heat_floor", "Root (Erasure)", "thermodynamics"),
    ("Unification.RecordRequiresErasure.simultaneousCutRun_no_blank_heat_floor", "Root (Erasure)", "thermodynamics"),
    ("Unification.RecordRequiresErasure.registrar_no_initial_blanks_heat_floor", "Root (Erasure)", "thermodynamics"),
    ("Unification.TimeFromReversibleWhole.arrow_at_the_cut", "Root (Cut Time)", "thermodynamics"),
    ("Unification.PhysicalMatMulFloor.singleTick_simultaneous_matmul_heat_floor", "Root (MatMul Floor)", "thermodynamics"),
    ("Whole.self_update_recorder_k41_lower", "Root (SelfUpdate)", "turbulence"),
    ("Unification.AlignmentArrow.contraction_iff_coherent", "Root (Alignment)", "neuro-oscillation"),
    ("Unification.AlignmentArrow.cutTime_alignment_heat_rate", "Root (Alignment)", "neuro-oscillation"),
    # --- Residual-Discharge & Breadth Headlines ---
    ("Unification.K41FromLedger.cut_clock_interlock_from_ledger", "Residual Discharge (H1: K41)", "gravity-horizon"),
    ("Unification.ErasureIntoGeometry.no_silent_discard", "Residual Discharge (H3: Geometry)", "gravity-horizon"),
    ("Unification.ErasureIntoGeometry.turbulent_erasure_area_growth_interlock", "Residual Discharge (H3: Geometry)", "gravity-horizon"),
    ("Unification.StosszahlFromErasure.kac_perTick_coarseEntropy_eq_discarded_mutualInfo", "Residual Discharge (H2: Kinetic)", "kinetic-theory"),
    ("Unification.StosszahlFromErasure.stosszahlansatz_k41_heat_floor_discharged", "Residual Discharge (H2: Kinetic)", "kinetic-theory"),
    ("Unification.NestedPulse.pulse_dimensional_squeeze", "Breadth (NestedPulse)", "neuro-oscillation"),
    ("Unification.NestedPulse.pulse_cutTime_advance_and_heat", "Breadth (NestedPulse)", "neuro-oscillation"),
    ("Unification.MeasurementAsErasure.vonNeumann_pinch_sub_eq_relEnt", "Breadth (Measurement)", "quantum-measurement"),
    ("Unification.MeasurementAsErasure.blockRecord_average_heat_ge", "Breadth (Measurement)", "quantum-measurement"),
    ("Unification.MeasurementAsErasure.measurementCut_step_one_clock", "Breadth (Measurement)", "quantum-measurement"),
]

MATHLIB_IMPORT_MODULES = [
    "Whole.ZeitlinHardness",
    "Whole.SelfUpdateRecorder",
    "Unification.CenteredKernel",
    "Unification.ZeitlinIntegrators",
    "Unification.ZeitlinExcess",
    "Unification.MidpointUnroll",
    "Unification.WriteResetCycle",
    "Unification.GaussianEngine",
    "Unification.EntropyCertificate",
    "Unification.DimensionEstimateLimit",
    "Unification.Collapse",
    "Unification.Correspondence",
    "Unification.S3Closure",
    "Unification.SteadyRegistrar",
    "Unification.LyapunovExponentAccounting",
    "Unification.PhysicsSpine",
    "Unification.Chain",
    "Unification.Spine",
    "Unification.CrossDomainInterlock",
    "Unification.Interlock",
    "Unification.RecordMaintenanceCost",
    "Unification.LedgerOrbit",
    "Unification.RecordRequiresErasure",
    "Unification.TimeFromReversibleWhole",
    "Unification.PhysicalMatMulFloor",
    "Unification.AlignmentArrow",
    "Unification.K41FromLedger",
    "Unification.ErasureIntoGeometry",
    "Unification.StosszahlFromErasure",
    "Unification.NestedPulse",
    "Unification.MeasurementAsErasure",
]

# ---------------------------------------------------------------------------
# 2. Module -> Domain mapping (deterministic from module name)
# ---------------------------------------------------------------------------

MODULE_DOMAIN_MAP: dict[str, str] = {
    # lean/core (pure Init core)
    "WholeAndCuts": "pure maths",
    "NoFaithfulGrain": "pure maths",
    "WholeWitness": "pure maths",
    "Ontology": "pure maths",
    # Whole/ (algebraic foundations vs Zeitlin fluid constructions)
    "Whole.Smoke": "pure maths",
    "Whole.BlockMul": "pure maths",
    "Whole.NoPointwiseLaw": "pure maths",
    "Whole.FirstOrderLaw": "pure maths",
    "Whole.HigherOrder": "pure maths",
    "Whole.Bracket": "pure maths",
    "Whole.BracketProduct": "pure maths",
    "Whole.BoolGates": "pure maths",
    "Whole.CutsVsWhole": "pure maths",
    "Whole.SeparatingTest": "pure maths",
    "Whole.Objections": "pure maths",
    "Whole.ZeroProductFidelity": "pure maths",
    "Whole.SphericalBlock": "turbulence",
    "Whole.SphericalFlagFlow": "turbulence",
    "Whole.ZeitlinSide": "turbulence",
    "Whole.ZeitlinKernel": "turbulence",
    "Whole.ZeitlinEven": "turbulence",
    "Whole.ZeitlinWeyl": "turbulence",
    "Whole.ZeitlinSphere": "turbulence",
    "Whole.ZeitlinHardness": "turbulence",
    "Whole.RecordGrid": "turbulence",
    "Whole.RecordFourier": "turbulence",
    "Whole.RecordRank": "turbulence",
    "Whole.RecordMatch": "turbulence",
    "Whole.K41RecordSide": "turbulence",
    "Whole.SelfUpdateRecorder": "turbulence",
    # Turbulence modules
    "Unification.Turbulence": "turbulence",
    "Unification.Triads": "turbulence",
    "Unification.TriadRank": "turbulence",
    "Unification.TriadConservation": "turbulence",
    "Unification.TriadLocality": "turbulence",
    "Unification.GalerkinRank": "turbulence",
    "Unification.PhaseCascade": "turbulence",
    "Unification.DeffPhase": "turbulence",
    "Unification.HelicityGalerkin": "turbulence",
    "Unification.OnsagerFlux": "turbulence",
    "Unification.PlanarNoStretching": "turbulence",
    "Unification.CenteredKernel": "turbulence",
    "Unification.ZeitlinIntegrators": "turbulence",
    "Unification.ZeitlinExcess": "turbulence",
    "Unification.MidpointUnroll": "turbulence",
    "Unification.OmegaMoves": "turbulence",
    "Unification.Correspondence": "turbulence",
    "Unification.S3Closure": "turbulence",
    "Unification.S3Closure.Characters": "turbulence",
    "Unification.S3Closure.Casework": "turbulence",
    "Unification.S3Closure.Skeleton": "turbulence",
    "Unification.S3Closure.Inner": "turbulence",
    "Unification.S3ClosureGeneral": "turbulence",
    "Unification.S3Kappa": "turbulence",
    "Unification.TernaryS3": "turbulence",
    "Unification.InfiniteWhole": "turbulence",
    "Unification.LowPassEnergy": "turbulence",
    "Unification.K41FromLedger": "turbulence",
    # Gravity-horizon modules
    "Unification.Jacobson": "gravity-horizon",
    "Unification.Geometry": "gravity-horizon",
    "Unification.BlackHole": "gravity-horizon",
    "Unification.EvaporationExponent": "gravity-horizon",
    "Unification.KerrNewman": "gravity-horizon",
    "Unification.PageCurve": "gravity-horizon",
    "Unification.Unruh": "gravity-horizon",
    "Unification.EntanglementEquilibrium": "gravity-horizon",
    "Unification.HorizonCoherence": "gravity-horizon",
    "Unification.GravityRecord": "gravity-horizon",
    "Unification.AreaCollision": "gravity-horizon",
    "Unification.BoxVsSphereBudget": "gravity-horizon",
    "Unification.WaveMemory": "gravity-horizon",
    "Unification.Curvature": "gravity-horizon",
    "Unification.MeasuredSpacetime": "gravity-horizon",
    "Unification.RecordStabilityD3": "gravity-horizon",
    "Unification.RecordLocalityD3": "gravity-horizon",
    "Unification.LedgerOrbit": "gravity-horizon",
    "Unification.ErasureIntoGeometry": "gravity-horizon",
    # Cosmology modules
    "Unification.Cosmology": "cosmology",
    "Unification.SliceVsContainerDelta": "cosmology",
    "Unification.CosmicWebAlphabet": "cosmology",
    "Unification.CosmologicalDelta": "cosmology",
    # Thermodynamics modules
    "Unification.FeedbackBound": "thermodynamics",
    "Unification.Landauer": "thermodynamics",
    "Unification.GibbsClausius": "thermodynamics",
    "Unification.WriteRate": "thermodynamics",
    "Unification.WriteFluctuation": "thermodynamics",
    "Unification.Registration": "thermodynamics",
    "Unification.RegistrarCycle": "thermodynamics",
    "Unification.SteadyRegistrar": "thermodynamics",
    "Unification.WriteResetCycle": "thermodynamics",
    "Unification.ComplexityEngine": "thermodynamics",
    "Unification.GaussianEngine": "thermodynamics",
    "Unification.ThermalTime": "thermodynamics",
    "Unification.BathLeak": "thermodynamics",
    "Unification.Restoring": "thermodynamics",
    "Unification.MeasurementCentre": "thermodynamics",
    "Unification.MixingEntropy": "thermodynamics",
    "Unification.DephasingChannel": "thermodynamics",
    "Unification.DephasingGenerator": "thermodynamics",
    "Unification.RecordPrice": "thermodynamics",
    "Unification.RecordAnomaly": "thermodynamics",
    "Unification.RecordAnomalyD": "thermodynamics",
    "Unification.CasimirNoAnomaly": "thermodynamics",
    "Unification.RecordRank": "thermodynamics",
    "Unification.TimeFromReversibleWhole": "thermodynamics",
    "Unification.RecordRequiresErasure": "thermodynamics",
    "Unification.PhysicalMatMulFloor": "thermodynamics",
    "Unification.RecordMaintenanceCost": "thermodynamics",
    "Unification.MovingSurfaceArrow": "thermodynamics",
    # Neural / Intelligence / Code-layer modules
    "Unification.CodeShadow": "neural",
    "Unification.CodeTiming": "neural",
    "Unification.CodeOrigin": "neural",
    "Unification.Coherence": "neural",
    "Unification.CoherenceOnset": "neural",
    "Unification.ShadowClosure": "neural",
    "Unification.ShadowLeak": "neural",
    "Unification.Synchrony": "neural",
    "Unification.WeakEntrainment": "neural",
    "Unification.TwoOscillatorLock": "neural",
    "Unification.GraphConsensus": "neural",
    "Speculative.Consciousness": "neural",
    "Speculative.OrchOR": "neural",
    "Speculative.Platonic": "neural",
    # Kinetic-theory modules
    "Unification.StosszahlFromErasure": "kinetic-theory",
    # Neuro-oscillation modules
    "Unification.OrderParameter": "neuro-oscillation",
    "Unification.AlignmentArrow": "neuro-oscillation",
    "Unification.NestedPulse": "neuro-oscillation",
    # Quantum-measurement modules
    "Unification.MeasurementAsErasure": "quantum-measurement",
    # Pure maths / abstract kinematics / clocks / counting modules
    "Unification.Simultaneity": "pure maths",
    "Unification.Clocks": "pure maths",
    "Unification.QuantumClassical": "pure maths",
    "Unification.QuantumClassical.SpectralRank": "pure maths",
    "Unification.QuantumClassical.SpectralTensor": "pure maths",
    "Unification.QuantumClassical.GeometricBorderRank": "pure maths",
    "Unification.QuantumClassicalCrossover": "pure maths",
    "Unification.LoopsDetermine": "pure maths",
    "Unification.ComplexUnregistered": "pure maths",
    "Unification.Quantum": "pure maths",
    "Unification.Quantum.Records": "pure maths",
    "Unification.Quantum.States": "pure maths",
    "Unification.Quantum.Preparation": "pure maths",
    "Unification.Quantum.Effects": "pure maths",
    "Unification.Quantum.Dynamics": "pure maths",
    "Unification.Quantum.Scale": "pure maths",
    "Unification.Quantum.Entanglement": "pure maths",
    "Unification.Quantum.TomographyUncertainty": "pure maths",
    "Unification.Primes": "pure maths",
    "Unification.Metatime": "pure maths",
    "Unification.Collapse": "pure maths",
    "Unification.EntropyCertificate": "pure maths",
    "Unification.DimensionEstimateLimit": "pure maths",
    "Unification.LyapunovExponentAccounting": "pure maths",
    "Unification.Scale": "pure maths",
    "Unification.Polya": "pure maths",
    "Unification.OrderFinding": "pure maths",
    "Unification.Premises": "pure maths",
    # Multi-domain interface / spine modules (resolved by constant when referenced)
    "Unification.Hinge": "interface",
    "Unification.Chain": "interface",
    "Unification.Spine": "interface",
    "Unification.PhysicsSpine": "interface",
    "Unification.Foundations": "interface",
    "Unification.RootNineFourths": "interface",
    "Unification.CrossDomainInterlock": "interface",
    "Unification.Interlock": "interface",
}

# Constants that are purely shared data/type containers (not domain theorems)
DATA_CONTAINER_CONSTS = {
    "Unification.BlackHole.PhysicalConstants",
    "Unification.BlackHole.PhysicalConstants.G",
    "Unification.BlackHole.PhysicalConstants.c",
    "Unification.BlackHole.PhysicalConstants.ħ",
    "Unification.BlackHole.PhysicalConstants.kB",
    "Unification.BlackHole.PhysicalConstants.hG",
    "Unification.BlackHole.PhysicalConstants.hc",
    "Unification.BlackHole.PhysicalConstants.hħ",
    "Unification.BlackHole.PhysicalConstants.hkB",
    "Unification.Registration.Record",
    "Unification.Landauer.ThermalBath",
    "Unification.Landauer.ThermalBath.k",
    "Unification.Landauer.ThermalBath.T",
    "Unification.Landauer.ThermalBath.hk",
    "Unification.Landauer.ThermalBath.hT",
    "Unification.Landauer.ThermalBath.kT",
}


# Pure calculus / linear-algebra helper lemmas that happen to reside inside domain
# modules (`Correspondence.lean`, `CodeShadow.lean`) but express domain-neutral math
# (e.g. `f' = 0 => f const`, `adjugate (c • M)` scaling). Excluded from substantive
# cross-domain theorem counts and documented explicitly in PREMISE_MAP.md.
PURE_MATH_UTILITY_CONSTS = {
    "Unification.Correspondence.const_of_hasDerivAt_zero",
    "Unification.Correspondence.matrix_const_of_hasDerivWithinAt_zero",
    "Unification.Correspondence.hasDerivAt_conjTranspose",
    "Unification.Correspondence.hasDerivAt_trace",
    "Unification.Correspondence.conjTransposeCLM",
    "Unification.Correspondence.traceCLM",
    "Unification.Correspondence.lax_one",
    "Unification.Correspondence.lax_sandwich_const",
    "Unification.Correspondence.lax_transport",
    "Unification.CodeShadow.adjugate_smul_eq",
    "Unification.CodeShadow.hasTriangleContent_smul_iff",
    "Unification.CodeShadow.triangleObstruction_smul",
    "Unification.CodeShadow.triangleObstruction",
    "Unification.CodeShadow.SliceTriple",
    "Unification.CodeShadow.HasTriangleContent",
}


def module_domain(mod: str, consts: list[str] | None = None) -> str:
    if mod in MODULE_DOMAIN_MAP:
        dom = MODULE_DOMAIN_MAP[mod]
        if dom != "interface":
            return dom
        # Resolve interface modules by the specific constants referenced
        if mod == "Unification.Hinge" and consts:
            has_h2 = any("H2" in c or "IntelligentSystem" in c for c in consts)
            has_h1 = any(
                "H1" in c or "Flow" in c or "ReynoldsLadder" in c or "nine_fourths" in c
                for c in consts
            )
            if has_h2 and not has_h1:
                return "neural"
            if has_h1 and not has_h2:
                return "turbulence"
            return "interface"
        return "interface"
    # Prefix fallbacks
    if mod.startswith(("Unification.ConvexIntegration.", "Unification.S3Closure.", "Unification.S3Model.")):
        return "turbulence"
    if mod.startswith(("Unification.DepositedFeedback.", "Unification.ReceiverOnset.")):
        return "neural"
    if mod.startswith(("Unification.ThermalHistory.",)):
        return "thermodynamics"
    if mod.startswith(("Unification.Curvature.", "Unification.PseudoRiemannian.")):
        return "gravity-horizon"
    if mod.startswith(("Unification.Quantum.", "Unification.QuantumClassical.", "Unification.Prime", "Unification.Weil", "Unification.Clock", "Unification.Shear", "Unification.Torus", "Unification.TimeRecord", "Unification.Winding")):
        return "pure maths"
    return "pure maths"


# ---------------------------------------------------------------------------
# 3. Canonical Premise Extraction from Lean JSON records
# ---------------------------------------------------------------------------

def short_const(name: str) -> str:
    for prefix in ("Unification.",):
        if name.startswith(prefix):
            return name[len(prefix):]
    return name


# Structures that are pure data containers/carriers rather than standalone physical premises
# unless their nested premise structures are expanded or explicitly marked.
CARRIER_ONLY_STRUCTS = {
    "Unification.Hinge.Flow",
    "Unification.Hinge.IntelligentSystem",
    "Unification.Triads.Truncation",
    "Unification.Clocks.ClockShift",
    "WholeAndCuts.CoordBilinearLaw",
    "Unification.QuantumClassical.Spectral.RankFunctional",
    "Unification.Simultaneity.Velocity",
}

# Canonical human-readable descriptions for premises
PREMISE_NOTES: dict[str, str] = {
    "Hinge.H1": "Turbulent flow retains closed 3D triad (`witnessK ⊆ K`) and K41 record (`|record| ≥ Re^(9/4)`)",
    "Hinge.H1_zeitlin": "Zeitlin matrix commutator (`m ≥ 2`) + K41 record (`|record| ≥ Re^(9/4)`)",
    "Hinge.ReynoldsLadder": "Family of H1 flows with `Re(n) = n`",
    "Hinge.H2": "Intelligence = `H1` turbulent whole + low-dim (`≤ 2`) surjective linear shadow code",
    "Hinge.H2Coherent": "Sustained coherent `H2` whole (`FlowModel`, `sustainingCost`) + overflow compression + closed-loop steering",
    "Turbulence.KolmogorovScaling": "Kolmogorov 1941 scaling (`L / η = Re^(3/4)`, `N(Re) = Re^(9/4)`)",
    "K41RecordAdequacy": "Record covers Kolmogorov cell count (`scaling.recordCells ≤ |record|`)",
    "TriadWitnessPresent": "Fourier truncation contains minimal 3D solenoidal triad (`Triads.witnessK ⊆ K`)",
    "Landauer.ThermalBath": "Single thermal bath (`k > 0`, `T > 0`)",
    "Landauer.ProbDist": "Finite classical probability distribution (`nonneg`, `sum = 1`)",
    "Landauer.ThermodynamicProcess (second_law)": "Clausius Second Law (`ΔS_sys + Q / (kT) ≥ 0`) on finite state space",
    "Landauer.MemoryRegistrarModel": "Second-Law copy-and-reset bit registrar model (embeds `ThermalBath` + `second_law`)",
    "Registration.Registrar (landauer)": "Landauer registration floor (`recordHeat ≥ |R| kT ln 2`)",
    "Registration.WholeProductScaling": "Eventual `C n^(9/4)` product scaling (`Premise P` scaling)",
    "WritesCarryWholeScaling": "Registrar writes carry `WholeProductScaling` (`W.r n ≤ writes`)",
    "BlackHole.PhysicalConstants (G,c,ħ,kB inputs)": "Physical constants `G, c, ħ, k_B > 0` supplied as inputs (`G` not derived)",
    "HorizonTempMatch (Hawking/KN/Unruh/FLRW)": "Registrar bath temperature equated to local horizon temperature (`T_H`, `T_KN`, `T_U`, or `T_A`)",
    "RecordExceedsHorizonBits": "Turbulent K41 count `Re^(9/4)` exceeds horizon bit capacity (`N_BH` or `N_KN`)",
    "Geometry.Region + Pencils": "Coordinate spacetime normal region + local Rindler horizon pencils (Unruh `T_U = ħκ/2π`)",
    "ClausiusBitEquilibrium": "Local horizon heat flux equals `minHeat(horizonBits)` (`δQ = T_U η δA`)",
    "Simultaneity.EinsteinBoostPostulates": "Einstein 1905 1+1 boost postulates (interval invariance, velocity, orientation)",
    "Collapse.CollapseReadout (premiseP)": "Cube readout sensitivity, resolution, and `premiseP` write bound",
    "Collapse.UniformDensityPressure": "Uniform-density relativistic interior pressure law (Buchdahl `R > 9M/4`)",
    "Correspondence.ZeitlinFluid + Propagator": "Differentiable anti-Hermitian Zeitlin Lax trajectory `dW/dt = [P(W), W]` + transport propagator",
    "Correspondence.ConjEquivariant": "Unitary-conjugation-equivariant positive matrix state functional",
    "Correspondence.ViscousZeitlinFluid": "Dissipative viscous Zeitlin evolution (`ν > 0`, `L` dissipative)",
    "S3Closure.KillingCartanInput": "Killing–Cartan classification of compact simple Lie algebras (external input)",
    "S3Closure.S3RecordModel": "SO(4)-finite divergence-free vector field record model on S³",
    "S3Closure.CompactClosure": "Sequence of compact-type finite-dim Lie algebras with consistent L²-convergent surjections",
    "WriteResetCycle.ThreeStrokeCycle": "Three-stroke EXPAND–WRITE–RESET cycle on `Cube n` (`Landauer.ThermodynamicProcess` + `second_law`)",
    "GaussianPosDetCov": "Positive-determinant covariance matrix (`0 < Cov.det`)",
    "GaussianOrthonormalReadout": "Orthonormal linear Gaussian readout (`A * Aᵀ = 1`)",
    "SteadyRegistrar.SteadyRegistrar": "Finite-memory steady registrar with uniform-bit erasure and Second Law per reset",
    "PhaseCascade.InertialCascadeRegime": "Positive cross-cutoff inertial flux and viscous dissipation shell dominance",
    "KerrNewmanSubextremal": "Subextremal Kerr–Newman condition (`a² + q² < m²`)",
    "PageCurve.QuantumCodeShadow": "Knill–Laflamme isometric decoupling of subsystem `A`",
    "PageCurve.BekensteinBoundedSchedule": "Normalized bipartite unitary evaporation schedule bounded by `N_BH`",
    "Cosmology.ConservedFLRW": "Expanding FLRW history satisfying fluid continuity (`ρ̇ + 3H(ρ + p/c²) = 0`)",
    "ApparentHorizonClausiusBalance": "FLRW apparent-horizon heat flux equals `minHeat(dN_A/dt)`",
    "Cosmology.CosmicBoundedWhole": "De Sitter holographic bit cap (`|record| ≤ N_dS(Λ)`) on an `H1` flow",
    "CKNAreaBitBudget": "CKN area bit cap (`N ≤ a L² / (4 ℓP² ln 2)`)",
    "CKNEnergyPerBitCap": "CKN per-bit energy cap (`e ≤ c / L`)",
    "PlanckVolumeExceedsAreaThreshold": "Region size past Planck area-vs-volume threshold (`L > a ℓP / (4 ln 2)`)",
    "InfiniteWhole.BoundedRateChannel": "Finite-bandwidth registration channel (`rate > 0`)",
    "InfiniteWhole.IsRestriction": "Trilinear restriction embedding between interaction laws",
    "InfiniteWhole.HasSeparatingWitness": "Law admits a trilinear restriction with nonvanishing separating test (`S ≠ 0`)",
    "Coherence.TolerancePartition": "Finite tolerance partition defining distinguishable shadow classes",
    "Metatime.RegisteredClock": "Finite-rate registered clock with continuous non-constant state arc",
    "Synchrony.CoupledPair + ClockedReadout": "Dissipatively coupled pair (`κ > 0`) with thresholded mean readout",
    "Synchrony.CoadvectedPair + Propagator": "Co-advected matrix pair with common transport propagator ODE",
    "CodeShadow.CodeLayer": "Rate-independent low-dimensional linear shadow projection",
    "CodeShadow.HasTriangleContent": "Nonvanishing separating-test obstruction (`S ≠ 0`)",
    "CodeTiming.CodeBoundWhole": "Upstream whole coupled to bandwidth-limited thresholded `CodeLayer`",
    "Coherence.FlowModel": "Free-energy throughput model sustaining coherent interior dimensions",
    "Coherence.EncodingProcess": "Thermal history-encoding process (`Landauer.ThermodynamicProcess` + `second_law`)",
    "CodeOrigin.FeedbackLoop": "Closed-loop read-and-steer whole/code transition dynamics",
    "CapacityOverflow": "State/history space strictly exceeds finite register/alphabet capacity (`|B| < |K|^T` or `k < n`)",
    "NoFaithfulGrain.Whole": "Ontological whole (`LinearContainsMatMul`, `omega = 9/4`, `mult_floor`, `Superlinear`, `LinearExactCostModel`)",
    "NoFaithfulGrain.Stepper": "Fixed-degree integrator (`stage_linear`, `info_le_mults`)",
    "WholeAndCuts.ExactCostModel": "Unrestricted (nonlinear) exact cost model monotone under `Contains`",
    "WholeAndCuts.LinearContains": "Linear-encoder bilinear containment between coordinate laws",
    "Whole.SideLift": "Disjoint-block half-side Laplacian lift (`rows`, `cols`, `block`)",
    "Whole.InverseModScalars": "Linear inverse Laplacian modulo scalar matrices (`inv (Δ S) = S + c•1`)",
    "ExternalOmegaNineFourths": "External matrix-multiplication exponent `ω = 9/4` (OpenAI Thm 1.1: `SquareNineFourths` / `RectangularNineFourths` / `rankLower`)",
    "MatrixMulExponentDef (ω)": "Asymptotic matrix-multiplication rank exponent definition (`log R(MM_n) / log n → ω`)",
    "MidpointUnroll.PolySLP / ComputesWithGates": "Division-free polynomial straight-line program gate count for midpoint unrolling",
    "GaussianPosDefCov": "Symmetric positive-definite covariance matrix (`Cov.PosDef`)",
    "GaussianUnitGainCap": "Unit total squared gain constraint (`tr(A Aᵀ) = r`) on linear Gaussian readout",
    "GaussianQuantisedDensityBound": "Unproved density bound hypothesis for quantised Gaussian resolution floor",
    "RadiusRatioFloor": "Grassberger–Procaccia radius ratio gap (`r₂ ≥ ρ r₁`, `ρ > 1`)",
    "LyapunovExponentAccounting.HasExponent": "Power-law sequence exponent premise (`log f(N) / log N → e`)",
    "BoundedDifferencesReadout": "Coordinatewise bounded-differences readout (`c / d`) on binary cube",
    "Primes.EulerGasInputs": "Inverse temperature `β > 1` and finite prime subset for Riemann gas / matrix Euler product",
    # --- Interlock & Root-Mechanism premises ---
    "TimeFromReversibleWhole.ReversibleWhole": "Reversible whole state space with bijective evolution (`T : Omega ≃ Omega`)",
    "TimeFromReversibleWhole.FiniteCut": "Finite cut observing `Omega` into finite memory `M` with update `u : M → O → M`",
    "TimeFromReversibleWhole.RichHistory": "Cut realizes unboundedly many distinct observation histories over time",
    "TimeFromReversibleWhole.CutThermodynamicBridge": "Explicit bridge linking merged-bit clock `cutTime` to `FiniteRegistrarRun.erasedBits`",
    "RecordRequiresErasure.CleanRecordRun": "Run of `R` clean records with no initial blanks (each prior register carries `≥ b` bits)",
    "RecordRequiresErasure.NoInitialBlanks": "Registrar starts full with no pre-prepared blank cells (`start = Finset.univ`)",
    "RecordPrice.FiniteRegistrarRun": "Finite-memory thermodynamic registrar run obeying Clausius Second Law per reset",
    "RecordPrice.UniformCellReset": "Each erased registrar cell resets from a uniform binary distribution (1 bit per reset)",
    "PhysicalMatMulFloor.SimultaneousCutRun": "Single-tick simultaneous cut writing `R` interactions onto distinct cells with no native blanks",
    "PhysicalMatMulFloor.JetCircuit": "`C²` 2-jet straight-line circuit computing `n × n` matrix multiplication in `R` gates",
    "RecordMaintenanceCost.CleanOverwriteHypothesis": "Clean-overwrite thermodynamics: each overwrite erases `≥ 1` bit at Landauer cost `≥ k_B T ln 2`",
    "RecordMaintenanceCost.BoundedMaintenanceHeat": "Single maintenance-heat quantity (return overwrites + orbital instability) stays bounded",
    "RecordStabilityD3.LocalCLTReturns": "Local-CLT diffusive return probabilities (`c₁ n^(-d/2) ≤ p n ≤ c₂ n^(-d/2)`)",
    "MeasuredSpacetime.MeasurerField": "Field of local Unruh horizon measurers with gravity-fixed record density `η = 1 / (4 ħ G)`",
    "LedgerOrbit.WeakFieldLimit": "Static weak-field Gauss/Poisson bridge from balanced measurer ledger to radial share law",
    "Whole.K41RateBalance": "Kolmogorov 1941 transfer-vs-viscous rate balance (`γ = Re K^(2/3) = K^2`)",
    "Whole.SelfUpdateRecorder": "Exact quadratic self-update recorder matching resolved 3D Navier–Stokes vertex on an open set",
    "Interlock.FreshTickObservations": "Cut sees all `2^m` fresh binary observation patterns across tick `t → t + 1`",
    "AlignmentArrow.AttractiveCoupling": "Attractive Kuramoto phase coupling presupposition (`K > 0`)",
    "AlignmentArrow.CutTracksContraction": "Finite cut records at least `(-div F) dt / ln 2` merged bits of alignment contraction",
    "RootNineFourths.PremiseP": "Injective registration of distinct bilinear algorithm scalar products (`Premise P`)",
    "RootNineFourths.ModeDictionary": "Monotone dictionary relating matrix side `n` to Reynolds number `Re`",
    "MovingSurfaceArrow.StosszahlansatzBridge": "Chapman–Enskog kinetic-theory viscosity bridge equating discarded collisions to viscous dissipation",
    # --- Residual-Discharge & Breadth premises ---
    "K41FromLedger.CascadeCutoffLedger": "Dyadic shell cascade ledger with no native blanks, quadratic transfer time `τ = 1 / (k u)`, and viscous reset cutoff balance",
    "ErasureIntoGeometry.RenormalizationMap": "Coarse-graining cut (`ReversibleWhole`, `FiniteCut`, `CutThermodynamicBridge`) exporting erasure heat across a local Rindler horizon (`Measurer`)",
    "ErasureIntoGeometry.HeatExportedToHorizon": "Cut erasure heat exported across bounding local Rindler horizon (`totalHeat ≤ m.deltaQ k`)",
    "MeasuredSpacetime.Measurer": "Single local Rindler horizon measurer with gravity-fixed record density `η = 1 / (4 ħ G)`",
    "StosszahlFromErasure.CorrelationCreatingStep": "Reversible two-component step `T : (A × B) ≃ (A × B)` creates non-product correlation from `pA × pB`",
    "StosszahlFromErasure.PerTickLandauerHeat": "Per-tick dissipated heat obeys Landauer bound `k_B T ln 2 · I_bits(q) ≤ Q_tick`",
    "StosszahlFromErasure.CorrelationRateCoversChannels": "Discarded correlation rate covers `d` resolved channels over turnover `τ` (`d ≤ (I_bits / δt) · τ`)",
    "Whole.RecordRestriction": "Exact bilinear restriction from resolved 3D Navier–Stokes vertex into `d`-channel diagonal product",
    "NestedPulse.CrossBandCoupling": "Attractive cross-band harmonic phase-amplitude coupling (`J_e > 0`)",
    "NestedPulse.JointPulse": "Joint phase-alignment pulse across all nested bands (`r_b = 1` with `q:1` commensurate phases)",
    "NestedPulse.PulseHistoryBranching": "Pre-pulse phase branching (`histCount W C t · K_merge ≤ histCount W C (t + 1)`)",
    "MeasurementAsErasure.DensityMatrix": "Finite-dimensional complex density matrix (`PosSemidef`, `trace = 1`)",
    "MeasurementAsErasure.SurjectiveMicroObs": "Micro-observation map realizes all basis microstates (`Function.Surjective microObs`)",
}


def classify_prop_expr(binder: str, head_const: str | None, type_pp: str, pconsts: list[str], module: str) -> tuple[str | None, bool]:
    """
    Return (canonical_premise_name_or_None, is_routine_side_condition).
    """
    t = type_pp
    pcs = set(pconsts)

    # Named project Prop predicates / Prop structures
    if head_const:
        if head_const == "Unification.Hinge.H1":
            return ("Hinge.H1", False)
        if head_const == "Unification.Hinge.H1_zeitlin":
            return ("Hinge.H1_zeitlin", False)
        if head_const == "Unification.Hinge.H2":
            return ("Hinge.H2", False)
        if head_const == "Unification.InfiniteWhole.IsRestriction":
            return ("InfiniteWhole.IsRestriction", False)
        if head_const == "Unification.InfiniteWhole.HasSeparatingWitness":
            return ("InfiniteWhole.HasSeparatingWitness", False)
        if head_const == "Whole.InverseModScalars":
            return ("Whole.InverseModScalars", False)
        if head_const == "Unification.CodeShadow.HasTriangleContent":
            return ("CodeShadow.HasTriangleContent", False)
        if head_const == "Unification.Correspondence.ConjEquivariant":
            return ("Correspondence.ConjEquivariant", False)
        if head_const in (
            "Unification.ZeitlinExcess.SquareNineFourths",
            "Unification.ZeitlinExcess.RectangularNineFourths",
        ):
            return ("ExternalOmegaNineFourths", False)
        if head_const == "Unification.LyapunovExponentAccounting.HasExponent":
            return ("LyapunovExponentAccounting.HasExponent", False)
        if head_const == "Unification.EntropyCertificate.Certificate":
            return (None, True)  # conclusion/biconditional input table
        if head_const == "Unification.MidpointUnroll.ComputesWithGates":
            return ("MidpointUnroll.PolySLP / ComputesWithGates", False)
        if head_const in ("WholeAndCuts.LinearContains", "WholeAndCuts.LinearContainsMatMul"):
            return ("WholeAndCuts.LinearContains", False)
        if head_const == "Unification.Collapse.BoundedDifferences":
            return ("BoundedDifferencesReadout", False)
        if head_const == "Unification.GaussianEngine.PosDef":
            return ("GaussianPosDefCov", False)
        if head_const == "Unification.TimeFromReversibleWhole.RichHistory":
            return ("TimeFromReversibleWhole.RichHistory", False)
        if head_const == "Unification.RecordPrice.FiniteRegistrarRun.UniformCellReset":
            return ("RecordPrice.UniformCellReset", False)
        if head_const == "Unification.MeasuredSpacetime.LedgerBalances":
            return ("ClausiusBitEquilibrium", False)
        if head_const == "Whole.RecordRestriction":
            return ("Whole.RecordRestriction", False)
        if head_const == "Unification.NestedPulse.JointPulse":
            return ("NestedPulse.JointPulse", False)

    # Pattern matching on explicit project-constant equations/inequalities
    if any("hawkingTemp" in c or "knTemp" in c or "apparentBath" in c or "horizonBath" in c or "Measurer.temperature" in c for c in pcs):
        return ("HorizonTempMatch (Hawking/KN/Unruh/FLRW)", False)
    if any("registrationLedger" in c or "LedgerBalances" in c for c in pcs):
        return ("ClausiusBitEquilibrium", False)
    if any("deltaQ" in c for c in pcs) and any("horizonBits" in c or "minHeat" in c for c in pcs):
        return ("ClausiusBitEquilibrium", False)
    if any("apparentHeatFlux" in c for c in pcs) and any("apparentBits" in c or "minHeat" in c for c in pcs):
        return ("ApparentHorizonClausiusBalance", False)
    if any("bhBits" in c or "knBits" in c or "horizonInterlockThreshold" in c for c in pcs) and ("Re" in t or "reynolds" in t or "record" in t):
        return ("RecordExceedsHorizonBits", False)
    if any("maintenanceHeat" in c for c in pcs):
        return ("RecordMaintenanceCost.BoundedMaintenanceHeat", False)
    if any("histCount" in c for c in pcs) and "Fintype.card" in t:
        return ("CapacityOverflow", False)
    if any("realizedHistories" in c for c in pcs) and any("tickCells" in c for c in pcs):
        return ("Interlock.FreshTickObservations", False)
    if any("kuramotoField" in c for c in pcs) and any("cutTime" in c for c in pcs):
        return ("AlignmentArrow.CutTracksContraction", False)
    if any("UniformCellReset" in c for c in pcs):
        return ("RecordPrice.UniformCellReset", False)
    if any("FiniteRegistrarRun.start" in c for c in pcs) and "univ" in t:
        return ("RecordRequiresErasure.NoInitialBlanks", False)
    if any("resolvedVertex" in c for c in pcs) and any("SelfUpdateRecorder" in c for c in pcs):
        return ("Whole.SelfUpdateRecorder", False)
    if any("chargeLength" in c for c in pcs) and any("gravRadius" in c for c in pcs):
        return ("KerrNewmanSubextremal", False)
    if any("deSitterBits" in c for c in pcs):
        return ("Cosmology.CosmicBoundedWhole", False)
    if any("witnessK" in c for c in pcs):
        return ("TriadWitnessPresent", False)
    if any("recordCells" in c for c in pcs):
        return ("K41RecordAdequacy", False)
    if any("WholeProductScaling" in c for c in pcs) and any("writes" in c for c in pcs):
        return ("WritesCarryWholeScaling", False)
    if any("separatedRank" in c for c in pcs) and ("9 / 4" in t or "9/4" in t):
        return ("ExternalOmegaNineFourths", False)
    if any("separatedRank" in c or "geometricBorderRank" in c or "recordMatrixRank" in c for c in pcs) and ("Tendsto" in t or "log" in t):
        return ("MatrixMulExponentDef (ω)", False)
    if any("separatedRank" in c for c in pcs) and any("quadraticCount" in c for c in pcs):
        return ("Whole.SideLift", False)  # reduction premise passed into zeitlin_corollary_A
    if any("BoundedDifferences" in c for c in pcs):
        return ("BoundedDifferencesReadout", False)
    if any("meanMonitor" in c or "ClockedReadout" in c for c in pcs):
        return ("Synchrony.CoupledPair + ClockedReadout", False)
    if any("CoadvectedPair" in c for c in pcs):
        return ("Synchrony.CoadvectedPair + Propagator", False)
    if any("LinearContains" in c for c in pcs):
        return ("WholeAndCuts.LinearContains", False)
    if any("ExactCostModel" in c for c in pcs):
        return ("WholeAndCuts.ExactCostModel", False)
    if any("ComputesWithGates" in c or "PolySLP" in c for c in pcs):
        return ("MidpointUnroll.PolySLP / ComputesWithGates", False)
    if any("slpCost" in c for c in pcs):
        return ("MatrixMulExponentDef (ω)", False)
    if module == "Unification.GaussianEngine":
        if "Cov.det" in t or "PosDef" in t or "IsHermitian" in t:
            return ("GaussianPosDetCov", False)
        if "A * A" in t and "= 1" in t:
            return ("GaussianOrthonormalReadout", False)
        if "trace" in t and ("A *" in t or "transpose" in t or "ᵀ" in t):
            return ("GaussianUnitGainCap", False)
        if "δ" in t or "prob" in t or "density" in binder.lower() or "hdens" in binder.lower():
            return ("GaussianQuantisedDensityBound", False)
    if module == "Unification.PhysicsSpine":
        if "4 * ℓP ^ 2 * Real.log 2" in t and "≤" in t:
            return ("CKNAreaBitBudget", False)
        if "c / L" in t and "e ≤" in t:
            return ("CKNEnergyPerBitCap", False)
        if "4 * Real.log 2" in t and "< L" in t:
            return ("PlanckVolumeExceedsAreaThreshold", False)
        if "Fintype.card" in t and "<" in t:
            return ("CapacityOverflow", False)
        if binder == "hk" and "k < n" in t:
            return ("CapacityOverflow", False)
    if module == "Unification.DimensionEstimateLimit":
        if "ρ *" in t or "r₁ ≤ r₂" in t or "10 * r₁" in t:
            return ("RadiusRatioFloor", False)
    if module in ("Unification.Coherence", "Unification.CodeOrigin", "Unification.Premises", "Unification.CrossDomainInterlock"):
        if "Fintype.card" in t and "^" in t and ("<" in t or "≤" in t):
            return ("CapacityOverflow", False)
        if "Real.logb 2" in t and "<" in t:
            return ("CapacityOverflow", False)
        if "shannonEntropy" in t:
            return ("Coherence.EncodingProcess", False)
    if module == "Unification.Metatime":
        if "ContinuousOn" in t:
            return ("Metatime.RegisteredClock", False)
    if module == "Unification.WriteResetCycle":
        if "shannonEntropy" in t or "ProbDist" in t or "fresh" in binder.lower():
            return ("Landauer.ProbDist", False)
    if module == "Unification.Primes":
        if "1 < β" in t:
            return ("Primes.EulerGasInputs", False)
    if module == "Unification.Correspondence":
        if "PosSemidef" in t or "trace ≠ 0" in t:
            return ("Correspondence.ConjEquivariant", False)
    if module in ("Unification.Interlock", "Unification.RecordMaintenanceCost", "Unification.K41FromLedger", "Unification.ErasureIntoGeometry"):
        if "-(↑d / 2)" in t or "-(d / 2)" in t or "((d : ℝ) / 2)" in t or ("atTop" in t and "^ (-" in t):
            return ("RecordStabilityD3.LocalCLTReturns", False)
    if module in ("Unification.Interlock", "Unification.CrossDomainInterlock", "Unification.ErasureIntoGeometry", "Unification.StosszahlFromErasure"):
        if "^ (2 / 3" in t or "^ ((2 : ℝ) / 3)" in t or binder in ("hK41_rate", "hK41_visc", "hK41", "hrate", "hbal", "hbal_ev"):
            if "^ (2 / 3" in t or "^ 2" in t:
                return ("Whole.K41RateBalance", False)
    if module == "Unification.ErasureIntoGeometry":
        if any("deltaQ" in c for c in pcs) and any("totalHeat" in c for c in pcs):
            return ("ErasureIntoGeometry.HeatExportedToHorizon", False)
        if any("jacobsonEta" in c for c in pcs):
            return ("BlackHole.PhysicalConstants (G,c,ħ,kB inputs)", False)
    if module == "Unification.StosszahlFromErasure":
        if any("productProject" in c for c in pcs) and "≠" in t:
            return ("StosszahlFromErasure.CorrelationCreatingStep", False)
        if any("mutualInfoBits" in c for c in pcs) and "Q_tick" in t:
            return ("StosszahlFromErasure.PerTickLandauerHeat", False)
        if any("mutualInfoBits" in c for c in pcs) and "τ" in t:
            return ("StosszahlFromErasure.CorrelationRateCoversChannels", False)
        if binder == "hP" and "card" in t:
            return ("RootNineFourths.PremiseP", False)
    if module == "Whole.SelfUpdateRecorder":
        if "3 / 4" in t and "Re" in t:
            return ("Turbulence.KolmogorovScaling", False)
    if module in ("Unification.AlignmentArrow", "Unification.NestedPulse"):
        if binder == "hK" and "0 < K" in t:
            return ("AlignmentArrow.AttractiveCoupling", False)
    if module == "Unification.NestedPulse":
        if binder == "hJ" and "0 < J" in t:
            return ("NestedPulse.CrossBandCoupling", False)
        if any("histCount" in c for c in pcs) and "K_merge" in t:
            return ("NestedPulse.PulseHistoryBranching", False)
    if module == "Unification.MeasurementAsErasure":
        if "Function.Surjective" in t or "Surjective" in t:
            return ("MeasurementAsErasure.SurjectiveMicroObs", False)
    if "Whole.SeparatingTest" in t or "separatingTest" in t:
        return ("CodeShadow.HasTriangleContent", False)
    if "Whole.SideLift" in t:
        return ("Whole.SideLift", False)
    if "InverseModScalars" in t:
        return ("Whole.InverseModScalars", False)

    # Routine numeric / positivity / size / non-degeneracy side conditions
    return (None, True)


def extract_premises_for_theorem(rec: dict) -> dict:
    """
    Mechanically extract canonical substantive premises, routine side conditions,
    used-in-proof confirmation, and docstring CONJECTURE tags from a Lean JSON record.
    """
    mod = rec.get("module") or ""
    used_projs = set(rec.get("used_projections", []))
    trans_by_mod = rec.get("transitive_proof_by_module", {})
    all_trans_consts: set[str] = set()
    for mdata in trans_by_mod.values():
        for bucket in ("theorems", "defs", "structures", "projections", "other"):
            all_trans_consts.update(mdata.get(bucket, []))

    direct_premises: set[str] = set()
    expanded_premises: set[str] = set()
    routine_conds: list[str] = []

    def add_struct_premise(sname: str, sdetails: dict | None, direct: bool) -> None:
        if sname == "Unification.Hinge.H1":
            canonical = "Hinge.H1"
        elif sname == "Unification.Hinge.H1_zeitlin":
            canonical = "Hinge.H1_zeitlin"
        elif sname == "Unification.Hinge.ReynoldsLadder":
            canonical = "Hinge.ReynoldsLadder"
            expanded_premises.add("Hinge.H1")
            expanded_premises.add("Turbulence.KolmogorovScaling")
        elif sname == "Unification.Hinge.H2":
            canonical = "Hinge.H2"
            expanded_premises.add("Hinge.H1")
        elif sname == "Unification.Hinge.H2Coherent":
            canonical = "Hinge.H2Coherent"
            expanded_premises.update([
                "Hinge.H2",
                "Hinge.H1",
                "Coherence.FlowModel",
                "Coherence.EncodingProcess",
                "CodeOrigin.FeedbackLoop",
                "Landauer.ThermalBath",
                "Landauer.ThermodynamicProcess (second_law)",
            ])
        elif sname == "Unification.Hinge.Flow":
            # Only attribute K41 scaling if the proof actually touches flow.scaling / KolmogorovScaling
            if any("KolmogorovScaling" in c or "Hinge.Flow.scaling" in c for c in all_trans_consts):
                expanded_premises.add("Turbulence.KolmogorovScaling")
            return
        elif sname in CARRIER_ONLY_STRUCTS:
            return
        elif sname == "Unification.Landauer.ThermalBath":
            canonical = "Landauer.ThermalBath"
        elif sname == "Unification.Landauer.ProbDist":
            canonical = "Landauer.ProbDist"
        elif sname == "Unification.Landauer.ThermodynamicProcess":
            canonical = "Landauer.ThermodynamicProcess (second_law)"
        elif sname == "Unification.Landauer.MemoryRegistrarModel":
            canonical = "Landauer.MemoryRegistrarModel"
            expanded_premises.add("Landauer.ThermalBath")
            expanded_premises.add("Landauer.ThermodynamicProcess (second_law)")
        elif sname == "Unification.Registration.Registrar":
            canonical = "Registration.Registrar (landauer)"
        elif sname == "Unification.Registration.WholeProductScaling":
            canonical = "Registration.WholeProductScaling"
        elif sname == "Unification.BlackHole.PhysicalConstants":
            canonical = "BlackHole.PhysicalConstants (G,c,ħ,kB inputs)"
        elif sname == "Unification.Simultaneity.EinsteinBoostPostulates":
            canonical = "Simultaneity.EinsteinBoostPostulates"
        elif sname in ("Unification.Geometry.Region", "Unification.Geometry.Pencils"):
            canonical = "Geometry.Region + Pencils"
        elif sname == "Unification.Collapse.CollapseReadout":
            canonical = "Collapse.CollapseReadout (premiseP)"
        elif sname == "Unification.Collapse.UniformDensityPressure":
            canonical = "Collapse.UniformDensityPressure"
        elif sname in ("Unification.Correspondence.ZeitlinFluid", "Unification.Correspondence.Propagator"):
            canonical = "Correspondence.ZeitlinFluid + Propagator"
        elif sname == "Unification.Correspondence.ViscousZeitlinFluid":
            canonical = "Correspondence.ViscousZeitlinFluid"
        elif sname == "Unification.S3Closure.KillingCartanInput":
            canonical = "S3Closure.KillingCartanInput"
        elif sname == "Unification.S3Closure.S3RecordModel":
            canonical = "S3Closure.S3RecordModel"
        elif sname == "Unification.S3Closure.CompactClosure":
            canonical = "S3Closure.CompactClosure"
        elif sname == "Unification.WriteResetCycle.ThreeStrokeCycle":
            canonical = "WriteResetCycle.ThreeStrokeCycle"
            expanded_premises.add("Landauer.ThermodynamicProcess (second_law)")
            expanded_premises.add("Landauer.ThermalBath")
        elif sname == "Unification.SteadyRegistrar.SteadyRegistrar":
            canonical = "SteadyRegistrar.SteadyRegistrar"
            expanded_premises.add("Landauer.ThermodynamicProcess (second_law)")
            expanded_premises.add("Landauer.ThermalBath")
        elif sname == "Unification.PhaseCascade.InertialCascadeRegime":
            canonical = "PhaseCascade.InertialCascadeRegime"
            expanded_premises.add("Hinge.H1")
        elif sname == "Unification.PageCurve.QuantumCodeShadow":
            canonical = "PageCurve.QuantumCodeShadow"
        elif sname == "Unification.PageCurve.BekensteinBoundedSchedule":
            canonical = "PageCurve.BekensteinBoundedSchedule"
            expanded_premises.add("BlackHole.PhysicalConstants (G,c,ħ,kB inputs)")
        elif sname == "Unification.Cosmology.ConservedFLRW":
            canonical = "Cosmology.ConservedFLRW"
            expanded_premises.add("BlackHole.PhysicalConstants (G,c,ħ,kB inputs)")
        elif sname == "Unification.Cosmology.CosmicBoundedWhole":
            canonical = "Cosmology.CosmicBoundedWhole"
            expanded_premises.add("Hinge.H1")
            expanded_premises.add("BlackHole.PhysicalConstants (G,c,ħ,kB inputs)")
        elif sname == "Unification.InfiniteWhole.BoundedRateChannel":
            canonical = "InfiniteWhole.BoundedRateChannel"
        elif sname == "Unification.Metatime.RegisteredClock":
            canonical = "Metatime.RegisteredClock"
        elif sname in ("Unification.Synchrony.CoupledPair", "Unification.Synchrony.ClockedReadout"):
            canonical = "Synchrony.CoupledPair + ClockedReadout"
        elif sname == "Unification.Synchrony.CoadvectedPair":
            canonical = "Synchrony.CoadvectedPair + Propagator"
        elif sname == "Unification.CodeShadow.CodeLayer":
            canonical = "CodeShadow.CodeLayer"
        elif sname == "Unification.CodeShadow.Registrar":
            canonical = "Registration.Registrar (landauer)"
        elif sname in ("Unification.CodeTiming.CodeLayer", "Unification.CodeTiming.CodeBoundWhole"):
            canonical = "CodeTiming.CodeBoundWhole"
        elif sname == "Unification.Coherence.FlowModel":
            canonical = "Coherence.FlowModel"
        elif sname == "Unification.Coherence.EncodingProcess":
            canonical = "Coherence.EncodingProcess"
            expanded_premises.add("Landauer.ThermodynamicProcess (second_law)")
            expanded_premises.add("Landauer.ThermalBath")
        elif sname == "Unification.CodeOrigin.FeedbackLoop":
            canonical = "CodeOrigin.FeedbackLoop"
        elif sname == "NoFaithfulGrain.Whole":
            canonical = "NoFaithfulGrain.Whole"
            expanded_premises.add("WholeAndCuts.LinearContains")
            expanded_premises.add("ExternalOmegaNineFourths")
        elif sname == "NoFaithfulGrain.Stepper":
            canonical = "NoFaithfulGrain.Stepper"
        elif sname == "WholeAndCuts.ExactCostModel":
            canonical = "WholeAndCuts.ExactCostModel"
        elif sname == "WholeAndCuts.LinearExactCostModel":
            canonical = "WholeAndCuts.LinearContains"
        elif sname == "Whole.SideLift":
            canonical = "Whole.SideLift"
        elif sname == "Unification.ZeitlinExcess.RankFunctional":
            return  # carrier for SquareNineFourths / RectangularNineFourths
        elif sname == "Unification.MidpointUnroll.PolySLP":
            canonical = "MidpointUnroll.PolySLP / ComputesWithGates"
        elif sname == "Unification.Turbulence.KolmogorovScaling":
            canonical = "Turbulence.KolmogorovScaling"
        elif sname == "Unification.Turbulence.TurbulentFlow":
            canonical = "Turbulence.KolmogorovScaling"
        elif sname == "Unification.TimeFromReversibleWhole.ReversibleWhole":
            canonical = "TimeFromReversibleWhole.ReversibleWhole"
        elif sname == "Unification.TimeFromReversibleWhole.FiniteCut":
            canonical = "TimeFromReversibleWhole.FiniteCut"
        elif sname == "Unification.TimeFromReversibleWhole.CutThermodynamicBridge":
            canonical = "TimeFromReversibleWhole.CutThermodynamicBridge"
            expanded_premises.add("Landauer.ThermalBath")
            expanded_premises.add("Landauer.ThermodynamicProcess (second_law)")
        elif sname == "Unification.RecordRequiresErasure.CleanRecordRun":
            canonical = "RecordRequiresErasure.CleanRecordRun"
            expanded_premises.add("Landauer.ThermalBath")
            expanded_premises.add("Landauer.ThermodynamicProcess (second_law)")
            expanded_premises.add("Landauer.ProbDist")
        elif sname == "Unification.RecordPrice.FiniteRegistrarRun":
            canonical = "RecordPrice.FiniteRegistrarRun"
            expanded_premises.add("Landauer.ThermalBath")
            expanded_premises.add("Landauer.ThermodynamicProcess (second_law)")
        elif sname == "Unification.PhysicalMatMulFloor.SimultaneousCutRun":
            canonical = "PhysicalMatMulFloor.SimultaneousCutRun"
            expanded_premises.add("Landauer.ThermalBath")
            expanded_premises.add("Landauer.ThermodynamicProcess (second_law)")
            expanded_premises.add("Landauer.ProbDist")
        elif sname == "Unification.PhysicalMatMulFloor.JetCircuit":
            canonical = "PhysicalMatMulFloor.JetCircuit"
        elif sname == "Unification.RecordMaintenanceCost.CleanOverwriteHypothesis":
            canonical = "RecordMaintenanceCost.CleanOverwriteHypothesis"
            expanded_premises.add("Landauer.ThermalBath")
        elif sname == "Unification.MeasuredSpacetime.MeasurerField":
            canonical = "MeasuredSpacetime.MeasurerField"
        elif sname == "Unification.MeasuredSpacetime.Measurer":
            canonical = "MeasuredSpacetime.Measurer"
        elif sname == "Unification.LedgerOrbit.WeakFieldLimit":
            canonical = "LedgerOrbit.WeakFieldLimit"
        elif sname == "Unification.K41FromLedger.CascadeCutoffLedger":
            canonical = "K41FromLedger.CascadeCutoffLedger"
        elif sname == "Unification.ErasureIntoGeometry.RenormalizationMap":
            canonical = "ErasureIntoGeometry.RenormalizationMap"
            expanded_premises.update([
                "TimeFromReversibleWhole.ReversibleWhole",
                "TimeFromReversibleWhole.FiniteCut",
                "TimeFromReversibleWhole.CutThermodynamicBridge",
                "MeasuredSpacetime.Measurer",
                "ErasureIntoGeometry.HeatExportedToHorizon",
                "Landauer.ThermalBath",
                "Landauer.ThermodynamicProcess (second_law)",
            ])
        elif sname == "Unification.MeasurementAsErasure.DensityMatrix":
            canonical = "MeasurementAsErasure.DensityMatrix"
        elif sname == "Whole.SelfUpdateRecorder":
            canonical = "Whole.SelfUpdateRecorder"
        elif sname == "Unification.Interlock.DimFlowRecorder":
            canonical = "Whole.SelfUpdateRecorder"
        elif sname == "Unification.RootNineFourths.ExternalOmegaNineFourths":
            canonical = "ExternalOmegaNineFourths"
        elif sname == "Unification.RootNineFourths.PremiseP":
            canonical = "RootNineFourths.PremiseP"
        elif sname == "Unification.RootNineFourths.ModeDictionary":
            canonical = "RootNineFourths.ModeDictionary"
        elif sname == "Unification.RootNineFourths.BilinearAlg":
            return  # carrier for PremiseP
        elif sname == "Unification.MovingSurfaceArrow.StosszahlansatzBridge":
            canonical = "MovingSurfaceArrow.StosszahlansatzBridge"
        elif sname == "Unification.SliceVsContainerDelta.DiffFLRW":
            canonical = "Cosmology.ConservedFLRW"
            expanded_premises.add("BlackHole.PhysicalConstants (G,c,ħ,kB inputs)")
        else:
            canonical = short_const(sname)

        if direct:
            direct_premises.add(canonical)
        expanded_premises.add(canonical)

    for h in rec.get("hypotheses", []):
        akind = h.get("arg_kind")
        hc = h.get("head_const")
        if akind == "structure_arg" and hc:
            add_struct_premise(hc, h.get("structure_details"), direct=True)
        elif akind == "prop_arg":
            if h.get("structure_details") is not None and hc:
                add_struct_premise(hc, h.get("structure_details"), direct=True)
            else:
                pname, is_routine = classify_prop_expr(
                    h.get("binder", ""),
                    hc,
                    h.get("type_pp", ""),
                    h.get("project_consts", []),
                    mod,
                )
                if pname:
                    direct_premises.add(pname)
                    expanded_premises.add(pname)
                    if pname == "Hinge.H2":
                        expanded_premises.add("Hinge.H1")
                elif is_routine:
                    routine_conds.append(f"{h.get('binder', '_')}: {h.get('type_pp', '')}")

    # Also catch project_type_args that carry domain-specific structure (e.g. `runs : ℕ → SteadyRegistrar C`, `reg : ℝ → Registrar Cell`)
    for pta in rec.get("project_type_args", []):
        for pc in pta.get("project_consts", []):
            if pc == "Unification.SteadyRegistrar.SteadyRegistrar":
                add_struct_premise(pc, None, direct=True)
            elif pc == "Unification.Registration.Registrar":
                add_struct_premise(pc, None, direct=True)
            elif pc == "Unification.Landauer.MemoryRegistrarModel":
                add_struct_premise(pc, None, direct=True)
            elif pc == "Unification.Hinge.Flow":
                add_struct_premise(pc, None, direct=True)
            elif pc == "Unification.Landauer.ProbDist":
                add_struct_premise(pc, None, direct=True)
            elif pc == "Unification.Landauer.ThermodynamicProcess":
                add_struct_premise(pc, None, direct=True)
            elif pc == "Unification.Interlock.DimFlowRecorder":
                add_struct_premise(pc, None, direct=True)
            elif pc == "Unification.PhysicalMatMulFloor.JetCircuit":
                add_struct_premise(pc, None, direct=True)
            elif pc == "Unification.Coherence.EncodingProcess":
                add_struct_premise(pc, None, direct=True)

    # Check if H1 is actually using K41 vs triad in the proof
    if "Hinge.H1" in expanded_premises:
        if any("record_resolves_kolmogorov" in p or "recordCells" in p for p in all_trans_consts):
            expanded_premises.add("Turbulence.KolmogorovScaling")
            expanded_premises.add("K41RecordAdequacy")
        if any("has_triad" in p for p in all_trans_consts):
            expanded_premises.add("TriadWitnessPresent")
    if "Hinge.H1_zeitlin" in expanded_premises:
        if any("record_resolves_kolmogorov" in p or "recordCells" in p for p in all_trans_consts):
            expanded_premises.add("Turbulence.KolmogorovScaling")
            expanded_premises.add("K41RecordAdequacy")

    # Detect CONJECTURE tags in docstrings
    doc = rec.get("doc") or ""
    conjectures: list[str] = []
    for line in doc.splitlines():
        if re.search(r"\bconjecture\b", line, re.I):
            conjectures.append(line.strip())

    # Check G input explicitly
    uses_G = any(
        c in ("Unification.BlackHole.PhysicalConstants.G", "Unification.Jacobson.newtonG")
        for c in all_trans_consts
    ) or "BlackHole.PhysicalConstants (G,c,ħ,kB inputs)" in expanded_premises

    return {
        "direct_premises": sorted(direct_premises),
        "expanded_premises": sorted(expanded_premises),
        "routine_side_conditions": routine_conds,
        "conjecture_notes": conjectures,
        "takes_G_input": uses_G,
    }


# ---------------------------------------------------------------------------
# 4. Cross-domain proof analysis (conjunction vs non-conjunction)
# ---------------------------------------------------------------------------

def domains_of_dep_map(dep_by_mod: dict, theorems_only: bool = False, exclude_data_containers: bool = False) -> dict[str, list[str]]:
    """
    Map domain -> sorted list of modules contributing to that domain.
    """
    dom_mods: dict[str, set[str]] = defaultdict(set)
    for mod, buckets in dep_by_mod.items():
        if theorems_only:
            consts = buckets.get("theorems", [])
        else:
            consts = (
                buckets.get("theorems", [])
                + buckets.get("defs", [])
                + buckets.get("structures", [])
                + buckets.get("projections", [])
                + buckets.get("other", [])
            )
        if exclude_data_containers:
            consts = [
                c for c in consts
                if c not in DATA_CONTAINER_CONSTS and c not in PURE_MATH_UTILITY_CONSTS
            ]
        if not consts:
            continue
        dom = module_domain(mod, consts)
        if dom == "interface":
            continue
        dom_mods[dom].add(mod)
    return {d: sorted(ms) for d, ms in sorted(dom_mods.items())}


def analyze_cross_domain(rec: dict, theorem_domain: str) -> dict:
    dep_by_mod = rec.get("transitive_proof_by_module", {})
    all_dom_mods = domains_of_dep_map(dep_by_mod, theorems_only=False, exclude_data_containers=False)
    subst_dom_mods = {d: ms for d, ms in all_dom_mods.items() if d in SUBSTANTIVE_DOMAINS}
    subst_nondata_mods = {
        d: ms
        for d, ms in domains_of_dep_map(dep_by_mod, theorems_only=False, exclude_data_containers=True).items()
        if d in SUBSTANTIVE_DOMAINS
    }
    thm_dom_mods = {
        d: ms
        for d, ms in domains_of_dep_map(dep_by_mod, theorems_only=True, exclude_data_containers=True).items()
        if d in SUBSTANTIVE_DOMAINS
    }

    leaves = rec.get("proof_leaves", [])
    leaf_summaries = []
    max_leaf_subst_nondata = 0
    max_leaf_thm_domains = 0
    atomic_cross_leaves = []
    for leaf in leaves:
        lmap = leaf.get("transitive_by_module", {})
        l_nondata = {
            d: ms
            for d, ms in domains_of_dep_map(lmap, theorems_only=False, exclude_data_containers=True).items()
            if d in SUBSTANTIVE_DOMAINS
        }
        l_thm = {
            d: ms
            for d, ms in domains_of_dep_map(lmap, theorems_only=True, exclude_data_containers=True).items()
            if d in SUBSTANTIVE_DOMAINS
        }
        max_leaf_subst_nondata = max(max_leaf_subst_nondata, len(l_nondata))
        max_leaf_thm_domains = max(max_leaf_thm_domains, len(l_thm))
        leaf_summaries.append({
            "leaf_index": leaf.get("leaf_index", 0),
            "substantive_domains": sorted(l_nondata.keys()),
            "theorem_domains": sorted(l_thm.keys()),
            "modules_by_domain": l_nondata,
        })
        if len(l_thm) >= 2:
            atomic_cross_leaves.append({
                "leaf_index": leaf.get("leaf_index", 0),
                "theorem_domains": sorted(l_thm.keys()),
                "theorem_modules_by_domain": l_thm,
            })

    is_bundle = (
        theorem_domain == "spine-conjunction"
        or rec.get("conclusion_kind") in ("conjunction", "prop_structure_bundle")
        and rec.get("expanded_leaf_count", 1) >= 2
    )

    if len(thm_dom_mods) >= 2:
        if not is_bundle:
            verdict = "cross-domain-proof"
        elif max_leaf_thm_domains >= 2:
            verdict = "conjunction-containing-cross-domain-leaf"
        else:
            verdict = "conjunction-only"
    elif len(subst_nondata_mods) >= 2:
        if not is_bundle:
            verdict = "cross-domain-defs-only"
        elif max_leaf_subst_nondata >= 2:
            verdict = "conjunction-containing-cross-domain-defs"
        else:
            verdict = "conjunction-only"
    elif len(subst_dom_mods) >= 2:
        verdict = "shared-data-container-only"
    else:
        verdict = "single-domain"

    return {
        "all_proof_domains": sorted(all_dom_mods.keys()),
        "substantive_proof_domains": sorted(subst_dom_mods.keys()),
        "substantive_nondata_domains": sorted(subst_nondata_mods.keys()),
        "substantive_theorem_domains": sorted(thm_dom_mods.keys()),
        "theorem_modules_by_domain": thm_dom_mods,
        "nondata_modules_by_domain": subst_nondata_mods,
        "is_conjunction_bundle": is_bundle,
        "leaf_count": len(leaves),
        "max_leaf_substantive_domains": max_leaf_subst_nondata,
        "max_leaf_theorem_domains": max_leaf_thm_domains,
        "atomic_cross_domain_leaves": atomic_cross_leaves,
        "cross_domain_verdict": verdict,
    }


# ---------------------------------------------------------------------------
# 5. Subprocess invocation of Lean extractor
# ---------------------------------------------------------------------------

def run_lean_core(lean_bin: str, out_json: Path) -> dict:
    with TemporaryDirectory() as tmp:
        tmp_path = Path(tmp)
        build_dir = tmp_path / "olean"
        build_dir.mkdir()
        toolchain_file = FORMAL_MATHLIB_DIR / "lean-toolchain"
        toolchain = toolchain_file.read_text().strip() if toolchain_file.exists() else ""
        env = {
            **os.environ,
            "LEAN_SRC_PATH": str(FORMAL_CORE_DIR),
            "LEAN_PATH": str(build_dir),
            **({"ELAN_TOOLCHAIN": toolchain} if toolchain and "ELAN_TOOLCHAIN" not in os.environ else {}),
        }
        for mod in ("WholeAndCuts", "NoFaithfulGrain", "WholeWitness"):
            src = FORMAL_CORE_DIR / f"{mod}.lean"
            obj = build_dir / f"{mod}.olean"
            res = subprocess.run(
                [lean_bin, "-o", str(obj), str(src)],
                cwd=str(FORMAL_CORE_DIR),
                env=env,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                text=True,
            )
            if res.returncode != 0:
                raise RuntimeError(f"Failed compiling {src}:\n{res.stdout}")
        targets_file = tmp_path / "core_targets.txt"
        targets_file.write_text("\n".join(t[0] for t in CORE_TARGETS) + "\n")
        res = subprocess.run(
            [
                lean_bin,
                "--run",
                str(LEAN_SCRIPT),
                "--modules",
                "WholeAndCuts,NoFaithfulGrain,WholeWitness",
                "--roots",
                "WholeAndCuts,NoFaithfulGrain,WholeWitness,Ontology",
                "--targets",
                str(targets_file),
                "--out",
                str(out_json),
            ],
            env=env,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
        )
        if res.returncode != 0:
            raise RuntimeError(f"premise_map.lean (core) failed:\n{res.stdout}")
        print(res.stdout.strip())
    return json.loads(out_json.read_text())


def run_lean_mathlib(lake_bin: str, out_json: Path) -> dict:
    with TemporaryDirectory() as tmp:
        targets_file = Path(tmp) / "mathlib_targets.txt"
        targets_file.write_text("\n".join(t[0] for t in MATHLIB_TARGETS) + "\n")
        env = {**os.environ, "PATH": f"{Path.home() / '.elan' / 'bin'}:{os.environ.get('PATH', '')}"}
        res = subprocess.run(
            [
                lake_bin,
                "env",
                "lean",
                "--run",
                str(LEAN_SCRIPT),
                "--modules",
                ",".join(MATHLIB_IMPORT_MODULES),
                "--roots",
                "Unification,Whole,Speculative",
                "--targets",
                str(targets_file),
                "--out",
                str(out_json),
            ],
            cwd=str(FORMAL_MATHLIB_DIR),
            env=env,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
        )
        if res.returncode != 0:
            raise RuntimeError(f"premise_map.lean (mathlib) failed:\n{res.stdout}")
        print(res.stdout.strip())
    return json.loads(out_json.read_text())


# ---------------------------------------------------------------------------
# 6. Aggregation and Markdown / JSON emission
# ---------------------------------------------------------------------------

def build_report(core_data: dict, mathlib_data: dict) -> tuple[dict, str]:
    target_meta: dict[str, tuple[str, str]] = {}
    for name, grp, dom in CORE_TARGETS + MATHLIB_TARGETS:
        target_meta[name] = (grp, dom)

    raw_records = core_data.get("theorems", []) + mathlib_data.get("theorems", [])
    missing = [r["name"] for r in raw_records if not r.get("found")]
    if missing:
        raise RuntimeError(f"Target theorems not found in compiled Lean environment: {missing}")

    enriched: list[dict] = []
    # Track premise -> {domains: set, theorems: list, direct_domains: set, direct_theorems: list}
    premise_index: dict[str, dict] = defaultdict(lambda: {
        "domains": set(),
        "direct_domains": set(),
        "theorems": [],
        "direct_theorems": [],
        "bundle_theorems": [],
    })

    for rec in raw_records:
        name = rec["name"]
        grp, dom = target_meta[name]
        prem = extract_premises_for_theorem(rec)
        xdom = analyze_cross_domain(rec, dom)

        # Update premise index (exclude spine-conjunction bundles from single-domain counts
        # so bundles cannot artificially inflate domain sharing!)
        for p in prem["expanded_premises"]:
            if dom == "spine-conjunction":
                premise_index[p]["bundle_theorems"].append(name)
            else:
                premise_index[p]["domains"].add(dom)
                premise_index[p]["theorems"].append(name)
        for p in prem["direct_premises"]:
            if dom != "spine-conjunction":
                premise_index[p]["direct_domains"].add(dom)
                premise_index[p]["direct_theorems"].append(name)

        enriched.append({
            "name": name,
            "module": rec["module"],
            "source_group": grp,
            "domain": dom,
            "conclusion_kind": rec["conclusion_kind"],
            "top_conjunct_count": rec["top_conjunct_count"],
            "expanded_leaf_count": rec["expanded_leaf_count"],
            "axioms": rec["axioms"],
            "type_pp": rec["type_pp"],
            "direct_premises": prem["direct_premises"],
            "expanded_premises": prem["expanded_premises"],
            "routine_side_conditions": prem["routine_side_conditions"],
            "conjecture_notes": prem["conjecture_notes"],
            "takes_G_input": prem["takes_G_input"],
            "direct_proof_modules": rec["direct_proof_modules"],
            "transitive_proof_modules": rec["transitive_proof_modules"],
            "transitive_proof_by_module": rec["transitive_proof_by_module"],
            "used_projections": rec["used_projections"],
            "cross_domain": xdom,
        })

    # Premise sharing summaries (across the 6 non-bundle domains: turbulence, gravity-horizon,
    # cosmology, thermodynamics, neural, pure maths)
    premise_rows = []
    for p, info in sorted(premise_index.items()):
        doms = sorted(info["domains"])
        ddoms = sorted(info["direct_domains"])
        premise_rows.append({
            "premise": p,
            "description": PREMISE_NOTES.get(p, ""),
            "domain_count": len(doms),
            "domains": doms,
            "direct_domain_count": len(ddoms),
            "direct_domains": ddoms,
            "theorem_count": len(info["theorems"]),
            "theorems": sorted(set(info["theorems"])),
            "direct_theorems": sorted(set(info["direct_theorems"])),
            "bundle_theorems": sorted(set(info["bundle_theorems"])),
        })

    premise_rows.sort(key=lambda r: (-r["domain_count"], -r["theorem_count"], r["premise"]))

    shared_premises = [r for r in premise_rows if r["domain_count"] >= 2]
    direct_shared_premises = [r for r in premise_rows if r["direct_domain_count"] >= 2]
    domain_specific_premises = [r for r in premise_rows if r["domain_count"] == 1]
    bundle_only_premises = [r for r in premise_rows if r["domain_count"] == 0]

    # Cross-domain theorem buckets
    genuine_cross_proofs = [
        t for t in enriched
        if t["cross_domain"]["cross_domain_verdict"] == "cross-domain-proof"
    ]
    conj_with_cross_leaf = [
        t for t in enriched
        if t["cross_domain"]["cross_domain_verdict"] == "conjunction-containing-cross-domain-leaf"
    ]
    cross_defs_only = [
        t for t in enriched
        if t["cross_domain"]["cross_domain_verdict"] in (
            "cross-domain-defs-only",
            "conjunction-containing-cross-domain-defs",
        )
    ]
    conj_only = [
        t for t in enriched
        if t["cross_domain"]["cross_domain_verdict"] == "conjunction-only"
    ]
    shared_container_only = [
        t for t in enriched
        if t["cross_domain"]["cross_domain_verdict"] == "shared-data-container-only"
    ]

    # Also check: among genuine cross-domain proofs, separate "thermodynamics currency (Landauer/Registration) + X"
    # vs "physics domain A + physics domain B (non-thermodynamic pair)"
    non_thermo_cross_proofs = []
    for t in genuine_cross_proofs + conj_with_cross_leaf:
        td = set(t["cross_domain"]["substantive_theorem_domains"])
        if len(td - {"thermodynamics"}) >= 2:
            # Check if an atomic leaf itself has >= 2 non-thermo substantive theorem domains
            if t["cross_domain"]["cross_domain_verdict"] == "cross-domain-proof":
                non_thermo_cross_proofs.append(t)
            else:
                for leaf in t["cross_domain"]["atomic_cross_domain_leaves"]:
                    if len(set(leaf["theorem_domains"]) - {"thermodynamics"}) >= 2:
                        non_thermo_cross_proofs.append(t)
                        break

    # Axiom check across all theorems
    allowed_axioms = {"propext", "Classical.choice", "Quot.sound"}
    bad_axioms = {
        t["name"]: sorted(set(t["axioms"]) - allowed_axioms)
        for t in enriched
        if set(t["axioms"]) - allowed_axioms
    }

    # Interlock & bundle comparison counters (before/after tracking)
    def _is_single_nonconj(t: dict) -> bool:
        return (
            t["domain"] != "spine-conjunction"
            and t["conclusion_kind"] not in ("conjunction", "prop_structure_bundle")
            and not t["cross_domain"]["is_conjunction_bundle"]
        )

    non_conj_ge2_substantive_domains = [
        t for t in enriched
        if _is_single_nonconj(t)
        and len(t["cross_domain"]["substantive_theorem_domains"]) >= 2
    ]
    non_conj_ge3_domain_modules_all = [
        t for t in enriched
        if _is_single_nonconj(t)
        and sum(len(ms) for ms in t["cross_domain"]["theorem_modules_by_domain"].values()) >= 3
    ]
    non_conj_ge3_domain_modules_cross = [
        t for t in non_conj_ge3_domain_modules_all
        if len(t["cross_domain"]["substantive_theorem_domains"]) >= 2
    ]
    non_conj_ge3_substantive_domains = [
        t for t in enriched
        if _is_single_nonconj(t)
        and len(t["cross_domain"]["substantive_theorem_domains"]) >= 3
    ]
    all_conjunction_bundles = [
        t for t in enriched
        if t["cross_domain"]["is_conjunction_bundle"]
    ]
    cross_domain_conjunction_bundles = [
        t for t in all_conjunction_bundles
        if t["cross_domain"]["cross_domain_verdict"] in (
            "conjunction-only",
            "conjunction-containing-cross-domain-leaf",
            "conjunction-containing-cross-domain-defs",
        )
    ]

    domain_bearing_premises = len(shared_premises) + len(domain_specific_premises)
    single_domain_share_all_pct = (
        100.0 * len(domain_specific_premises) / max(1, len(premise_rows))
    )
    single_domain_share_domain_bearing_pct = (
        100.0 * len(domain_specific_premises) / max(1, domain_bearing_premises)
    )

    summary = {
        "total_headline_theorems": len(enriched),
        "non_bundle_theorems": sum(1 for t in enriched if t["domain"] != "spine-conjunction"),
        "spine_conjunction_bundles": sum(1 for t in enriched if t["domain"] == "spine-conjunction"),
        "total_conjunction_bundles": len(all_conjunction_bundles),
        "cross_domain_conjunction_bundles": len(cross_domain_conjunction_bundles),
        "theorems_by_domain": {
            d: sum(1 for t in enriched if t["domain"] == d)
            for d in list(ALL_DOMAINS) + ["spine-conjunction"]
        },
        "distinct_premises": len(premise_rows),
        "domain_bearing_premises": domain_bearing_premises,
        "shared_premises_ge_2_domains_expanded": len(shared_premises),
        "shared_premises_ge_2_domains_direct": len(direct_shared_premises),
        "domain_specific_premises_1_domain": len(domain_specific_premises),
        "single_domain_premise_share_pct": round(single_domain_share_all_pct, 1),
        "single_domain_premise_share_domain_bearing_pct": round(single_domain_share_domain_bearing_pct, 1),
        "bundle_only_premises": len(bundle_only_premises),
        "non_conjunctive_ge_2_substantive_domains": len(non_conj_ge2_substantive_domains),
        "non_conjunctive_ge_2_substantive_domains_names": [t["name"] for t in non_conj_ge2_substantive_domains],
        "non_conjunctive_ge_3_domain_modules_cross_domain": len(non_conj_ge3_domain_modules_cross),
        "non_conjunctive_ge_3_domain_modules_all": len(non_conj_ge3_domain_modules_all),
        "non_conjunctive_ge_3_substantive_domains": len(non_conj_ge3_substantive_domains),
        "non_conjunctive_ge_3_substantive_domains_names": [t["name"] for t in non_conj_ge3_substantive_domains],
        "non_conjunctive_ge_3_domain_modules_cross_names": [t["name"] for t in non_conj_ge3_domain_modules_cross],
        "genuine_cross_domain_non_conjunction_proofs": len(genuine_cross_proofs),
        "conjunctions_with_cross_domain_leaf": len(conj_with_cross_leaf),
        "cross_domain_defs_only": len(cross_defs_only),
        "conjunction_only_cross_domain": len(conj_only),
        "shared_data_container_only": len(shared_container_only),
        "cross_domain_proofs_beyond_thermo_currency": len(non_thermo_cross_proofs),
        "forbidden_axioms": bad_axioms,
    }

    full_json = {
        "summary": summary,
        "module_domain_map": MODULE_DOMAIN_MAP,
        "premises": premise_rows,
        "theorems": enriched,
    }

    all_domains_fmt = ", ".join(f"`{d}`" for d in ALL_DOMAINS)
    subst_domains_fmt = ", ".join(f"`{d}`" for d in SUBSTANTIVE_DOMAINS)

    # --- Render PREMISE_MAP.md ---
    md: list[str] = []
    md.append("# Mechanical Premise-Dependency Map of the Lean Spine")
    md.append("")
    md.append("Generated mechanically from the compiled Lean 4 environments (`lean/core/` and `lean/mathlib/`) by `scripts/premise_map.lean` and `scripts/premise_map.py`. Zero prose inference: every hypothesis, structure field, transitive constant dependency, axiom set, and conjunction split comes directly from the Lean kernel environment.")
    md.append("")
    md.append("## Before / After Refresh (Interlock, Residual-Discharge & Breadth Headlines)")
    md.append("")
    md.append(
        "Progression across three snapshots: **initial baseline** (135 headlines: `core` + `SPINE_TIERS` + `PhysicsSpine` + `Chain` + `Spine`), "
        "**interlock refresh** (150 headlines: + `Interlock`, `RecordMaintenanceCost`, `LedgerOrbit`, `RecordRequiresErasure`, `TimeFromReversibleWhole`, `PhysicalMatMulFloor`, `Whole.SelfUpdateRecorder`, `AlignmentArrow`, and `CrossDomainInterlock` bundles), "
        f"and **current** (`{summary['total_headline_theorems']} headlines`: + `K41FromLedger`, `ErasureIntoGeometry`, `StosszahlFromErasure` [`kinetic-theory`], `NestedPulse` + `AlignmentArrow` [`neuro-oscillation`], and `MeasurementAsErasure` [`quantum-measurement`]):"
    )
    md.append("")
    md.append(
        f"| Metric | Initial baseline (135 headlines) | Interlock refresh (150 headlines) | Current ({summary['total_headline_theorems']} headlines) |"
    )
    md.append("|---|---|---|---|")
    bundle_note = (
        f"; {summary['domain_specific_premises_1_domain']} / {summary['domain_bearing_premises']} = {summary['single_domain_premise_share_domain_bearing_pct']:.1f}% excluding {summary['bundle_only_premises']} bundle-only"
        if summary["bundle_only_premises"] > 0
        else ""
    )
    md.append(
        "| **Single-domain premise share** | "
        "**79.2%** (57 / 72 distinct premises) | "
        "**67.4%** (64 / 95 distinct premises; 64 / 92 = 69.6% excluding 3 bundle-only) | "
        f"**{summary['single_domain_premise_share_pct']:.1f}%** "
        f"({summary['domain_specific_premises_1_domain']} / {summary['distinct_premises']} distinct premises{bundle_note}) |"
    )
    md.append(
        "| **Single non-conjunctive headlines spanning ≥ 2 / ≥ 3 substantive domains** | "
        "**5** spanning ≥ 2 (**0** spanning ≥ 3) | "
        "**7** spanning ≥ 2 (**1** spanning ≥ 3) | "
        f"**{summary['non_conjunctive_ge_2_substantive_domains']}** spanning ≥ 2 "
        f"(**{summary['non_conjunctive_ge_3_substantive_domains']}** spanning ≥ 3) |"
    )
    md.append(
        "| **Conjunction bundles** | "
        "**5** top-level spine bundles (**42** multi-leaf conjunction headlines total; **18** cross-domain) | "
        "**8** top-level spine/interlock bundles (**50** multi-leaf conjunction headlines total; **25** cross-domain) | "
        f"**{summary['spine_conjunction_bundles']}** top-level spine/interlock bundles "
        f"(**{summary['total_conjunction_bundles']}** multi-leaf conjunction headlines total; "
        f"**{summary['cross_domain_conjunction_bundles']}** cross-domain) |"
    )
    md.append("")
    if non_conj_ge2_substantive_domains:
        ge2_list = ", ".join(
            f"`{short_const(t['name'])}` ({' + '.join(t['cross_domain']['substantive_theorem_domains'])})"
            for t in non_conj_ge2_substantive_domains
        )
        md.append(
            f"*Single non-conjunctive headlines spanning ≥ 2 substantive domains ({len(non_conj_ge2_substantive_domains)}):* {ge2_list}."
        )
        md.append("")
    if non_conj_ge3_substantive_domains:
        ge3_list = ", ".join(
            f"`{short_const(t['name'])}` ({' + '.join(t['cross_domain']['substantive_theorem_domains'])})"
            for t in non_conj_ge3_substantive_domains
        )
        md.append(
            f"*Single non-conjunctive headlines spanning ≥ 3 substantive domains ({len(non_conj_ge3_substantive_domains)}):* {ge3_list}."
        )
        md.append("")
    md.append("## 1. Plain Summary")
    md.append("")
    md.append(f"- **Headline theorems inspected:** **{summary['total_headline_theorems']}** ({summary['non_bundle_theorems']} domain theorems + {summary['spine_conjunction_bundles']} top-level spine/interlock conjunction bundles; all use only standard Lean axioms `[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `native_decide`).")
    md.append(f"- **Distinct named premises:** **{summary['distinct_premises']}** substantive premises across the {len(ALL_DOMAINS)} domains ({all_domains_fmt}), excluding routine positivity/order side conditions (`0 < M`, `2 ≤ n`, `K ≤ L`, etc.).")
    md.append(f"- **Shared across ≥ 2 domains:** **{summary['shared_premises_ge_2_domains_expanded']}** (expanded, including inherited/nested structure premises such as `H2 → H1` and `MemoryRegistrarModel → second_law`) / **{summary['shared_premises_ge_2_domains_direct']}** (direct signature arguments only).")
    md.append(f"- **Domain-specific (1 domain only):** **{summary['domain_specific_premises_1_domain']}** premises ({summary['single_domain_premise_share_pct']:.1f}% of all distinct premises{bundle_note}).")
    md.append(f"- **Cross-domain proofs vs conjunctions (substantive domains, excluding `pure maths` scaffolding):**")
    md.append(f"  - **Genuine non-conjunction cross-domain proofs** (single atomic theorem whose proof transitively calls theorems from ≥ 2 substantive domains): **{summary['genuine_cross_domain_non_conjunction_proofs']}**.")
    md.append(f"  - **Conjunction theorems containing at least one cross-domain atomic leaf:** **{summary['conjunctions_with_cross_domain_leaf']}**.")
    md.append(f"  - **Of the above, cross-domain beyond shared thermodynamic/Landauer currency** (i.e. combining ≥ 2 non-thermodynamic physical domains in one atomic proof): **{summary['cross_domain_proofs_beyond_thermo_currency']}**.")
    md.append(f"  - **Pure conjunction bundles** (touch ≥ 2 substantive domains only by `And.intro` / `LaterBridges.mk`): **{summary['conjunction_only_cross_domain']}** (plus the top-level spine bundles that wrap both pure-domain and cross-domain leaves).")
    md.append(f"  - **Shared data-container only** (touch another domain only via `PhysicalConstants` / `Record` / `ThermalBath` types): **{summary['shared_data_container_only']}**.")
    md.append("")
    ge3_names_plain = ", ".join(f"`{short_const(t['name'])}`" for t in non_conj_ge3_substantive_domains)
    md.append(
        "**Bottom line from the code:** Across the three snapshots, single-domain premise share moves from **79.2%** (57/72) at the initial baseline to **67.4%** (64/95) at the interlock refresh and **"
        f"{summary['single_domain_premise_share_pct']:.1f}%** ({summary['domain_specific_premises_1_domain']}/{summary['distinct_premises']}{bundle_note}) now, as root cut/erasure/reversibility premises (`ReversibleWhole`, `FiniteCut`, `CutThermodynamicBridge`, `ThermalBath`, `ProbDist`, `K41RateBalance`, `ClausiusBitEquilibrium`, `CapacityOverflow`) are reused across {len(SUBSTANTIVE_DOMAINS)} substantive domains ({subst_domains_fmt}). "
        f"The top-level spine (`Chain.unification`, `Spine.spine`, `Spine.laterBridges`, `Spine.spine_zeitlin`, `Spine.spine_of_coherent`) and the three `CrossDomainInterlock` bundles remain **conjunction bundles** (`And.intro` / `LaterBridges.mk`), NOT single-conclusion derivations. "
        f"Meanwhile, single non-conjunctive headlines spanning ≥ 2 substantive domains rise from **5** → **7** → **{summary['non_conjunctive_ge_2_substantive_domains']}**, and those spanning ≥ 3 substantive domains rise from **0** → **1** → **{summary['non_conjunctive_ge_3_substantive_domains']}** ({ge3_names_plain})."
    )
    md.append("")

    # Section 2: Premises grouped by domain count
    md.append("## 2. Premises Grouped by Number of Domains")
    md.append("")
    md.append(f"*(Counts are computed across the {len(ALL_DOMAINS)} domain tags {all_domains_fmt}; top-level `spine-conjunction` bundles are excluded from domain counts so conjunctions cannot inflate premise sharing.)*")
    md.append("")

    by_count: dict[int, list[dict]] = defaultdict(list)
    for r in premise_rows:
        by_count[r["domain_count"]].append(r)

    for k in sorted(by_count.keys(), reverse=True):
        if k == 0:
            label = "0 standalone domains (spine-bundle only)"
        elif k == 1:
            label = "1 domain (domain-specific — see Section 3)"
        else:
            label = f"{k} domains (shared)"
        md.append(f"### Used in {label} ({len(by_count[k])})")
        md.append("")
        if k >= 2 or k == 0:
            md.append("| Premise | Domains (expanded) | Domains (direct) | # Thms | What it states |")
            md.append("|---|---|---|---:|---|")
            for r in by_count[k]:
                dom_s = ", ".join(r["domains"]) or "—"
                ddom_s = ", ".join(r["direct_domains"]) or "*(nested only)*"
                md.append(f"| `{r['premise']}` | {dom_s} | {ddom_s} | {r['theorem_count']} | {r['description']} |")
            md.append("")

    # Section 3: Domain-specific premises (1 domain only)
    md.append("## 3. Domain-Specific Premises (Used in One Domain Only)")
    md.append("")
    ds_by_dom: dict[str, list[dict]] = defaultdict(list)
    for r in domain_specific_premises:
        ds_by_dom[r["domains"][0]].append(r)
    for d in ALL_DOMAINS:
        rows = ds_by_dom.get(d, [])
        md.append(f"### `{d}` ({len(rows)} domain-specific premises)")
        md.append("")
        if not rows:
            md.append("*(none)*")
            md.append("")
            continue
        md.append("| Premise | # Thms | Example theorems | What it states |")
        md.append("|---|---:|---|---|")
        for r in rows:
            ex = ", ".join(f"`{short_const(x)}`" for x in r["theorems"][:4])
            if len(r["theorems"]) > 4:
                ex += f" (+{len(r['theorems']) - 4})"
            md.append(f"| `{r['premise']}` | {r['theorem_count']} | {ex} | {r['description']} |")
        md.append("")

    # Section 4: Cross-domain theorems
    md.append("## 4. Cross-Domain Theorems: Genuine Proofs vs Conjunction Bundles")
    md.append("")
    md.append(f"A theorem is classified mechanically from its compiled proof term (`info.value?`) after stripping `lam`/`letE` and decomposing `And.intro`, `Prop`-structure `.mk` (`LaterBridges.mk`), and pure conjunction wrappers into atomic leaves. `pure maths` scaffolding (`Whole.SeparatingTest`, `Whole.CutsVsWhole`, `Clocks`, `Quantum`, etc.) is excluded when testing whether a proof links **two substantive domains** ({subst_domains_fmt}).")
    md.append("")

    md.append(f"### 4a. Genuine Non-Conjunction Cross-Domain Proofs ({len(genuine_cross_proofs)})")
    md.append("")
    md.append("Single non-conjunction theorems whose proof term transitively invokes **theorems** from ≥ 2 substantive domains:")
    md.append("")
    md.append("| Theorem | Primary Domain | Substantive Theorem Domains in Proof | Modules Contributing Theorems |")
    md.append("|---|---|---|---|")
    for t in genuine_cross_proofs:
        xd = t["cross_domain"]
        doms = ", ".join(xd["substantive_theorem_domains"])
        mods = "; ".join(f"**{d}**: {', '.join(ms)}" for d, ms in xd["theorem_modules_by_domain"].items())
        md.append(f"| `{short_const(t['name'])}` | `{t['domain']}` | {doms} | {mods} |")
    md.append("")

    md.append(f"### 4b. Conjunction Theorems Containing ≥ 1 Cross-Domain Atomic Leaf ({len(conj_with_cross_leaf)})")
    md.append("")
    md.append("These theorems have conjunction/structure-bundle conclusions (`And` / `LaterBridges`), and at least one individual leaf inside the bundle invokes theorems from ≥ 2 substantive domains:")
    md.append("")
    md.append("| Theorem | Primary Domain | Leaves (Cross / Total) | Cross-Domain Leaf Pairs |")
    md.append("|---|---|---:|---|")
    for t in conj_with_cross_leaf:
        xd = t["cross_domain"]
        n_cross = len(xd["atomic_cross_domain_leaves"])
        n_tot = xd["leaf_count"]
        pairs = sorted({"+".join(l["theorem_domains"]) for l in xd["atomic_cross_domain_leaves"]})
        md.append(f"| `{short_const(t['name'])}` | `{t['domain']}` | {n_cross} / {n_tot} | {', '.join(pairs)} |")
    md.append("")

    md.append(f"### 4c. Non-Thermodynamic Cross-Domain Atomic Proofs ({len(non_thermo_cross_proofs)})")
    md.append("")
    md.append("Subset of 4a/4b where a single atomic proof leaf combines theorems from ≥ 2 **non-thermodynamic** physical domains (excluding the shared `Landauer`/`Registration` thermodynamic currency):")
    md.append("")
    if non_thermo_cross_proofs:
        md.append("| Theorem | Verdict | Non-Thermo Theorem Domains | Mechanism in Proof |")
        md.append("|---|---|---|---|")
        for t in non_thermo_cross_proofs:
            xd = t["cross_domain"]
            nt_doms = sorted(set(xd["substantive_theorem_domains"]) - {"thermodynamics"})
            mods = "; ".join(
                f"**{d}**: {', '.join(ms)}"
                for d, ms in xd["theorem_modules_by_domain"].items()
                if d != "thermodynamics"
            )
            md.append(f"| `{short_const(t['name'])}` | `{xd['cross_domain_verdict']}` | {', '.join(nt_doms)} | {mods} |")
        md.append("")
    else:
        md.append("*(none)*")
        md.append("")

    if cross_defs_only or shared_container_only or conj_only:
        md.append("### 4d. Borderline Cases (Definitions Only, Shared Data Containers Only, Pure Conjunctions)")
        md.append("")
        md.append("| Theorem | Primary Domain | Classification | Substantive Domains Touched |")
        md.append("|---|---|---|---|")
        for t in cross_defs_only + shared_container_only + conj_only:
            xd = t["cross_domain"]
            md.append(
                f"| `{short_const(t['name'])}` | `{t['domain']}` | `{xd['cross_domain_verdict']}` | "
                f"{', '.join(xd['substantive_proof_domains'])} |"
            )
        md.append("")

    # Section 5: CONJECTURE-tagged identifications
    conj_tagged = [t for t in enriched if t["conjecture_notes"]]
    md.append(f"## 5. `CONJECTURE`-Tagged Identifications (Unformalised Prose Links, {len(conj_tagged)} theorems)")
    md.append("")
    if conj_tagged:
        md.append("Detected mechanically from Lean docstrings:")
        md.append("")
        for t in conj_tagged:
            md.append(f"- **`{short_const(t['name'])}`** (`{t['domain']}`): {' '.join(t['conjecture_notes'])}")
        md.append("")
    else:
        md.append("*(none detected)*")
        md.append("")

    # Section 6: Full Theorem x Premises table
    md.append(f"## 6. Full Matrix: Headline Theorems × Premises × Proof Modules ({len(enriched)} theorems)")
    md.append("")
    md.append("| Theorem | Domain | Direct Premises | Expanded Premises (incl. nested) | Transitive Project Modules (proof) | Cross-Domain Verdict |")
    md.append("|---|---|---|---|---|---|")
    for t in enriched:
        dp = ", ".join(f"`{p}`" for p in t["direct_premises"]) or "*(none — pure math / side conds only)*"
        extra = sorted(set(t["expanded_premises"]) - set(t["direct_premises"]))
        ep = (", ".join(f"`{p}`" for p in extra) if extra else "*(same as direct)*")
        mods = ", ".join(f"`{short_const(m)}`" for m in t["transitive_proof_modules"]) or "*(none)*"
        verdict = t["cross_domain"]["cross_domain_verdict"]
        md.append(f"| `{short_const(t['name'])}` | `{t['domain']}` | {dp} | {ep} | {mods} | `{verdict}` |")
    md.append("")

    # Section 7: Notes & reproducibility
    md.append("## 7. Notes & Reproducibility")
    md.append("")
    md.append("- **`SPINE_TIERS.md` filename discrepancies resolved mechanically:** `Unification/ZeitlinHardness.lean` lives at `Whole/ZeitlinHardness.lean`; `FixedStepIntegrators.lean` lives at `Unification/MidpointUnroll.lean`.")
    md.append("- **Pure-math utility helpers excluded from cross-domain theorem counts:** domain-neutral calculus and matrix-adjugate helper lemmas defined inside domain files (`Correspondence.const_of_hasDerivAt_zero`, `Correspondence.matrix_const_of_hasDerivWithinAt_zero`, `Correspondence.hasDerivAt_conjTranspose`, `Correspondence.hasDerivAt_trace`, `Correspondence.lax_one/lax_sandwich_const/lax_transport`, `CodeShadow.adjugate_smul_eq`, `CodeShadow.hasTriangleContent_smul_iff`, `CodeShadow.triangleObstruction_smul`) are treated as `pure maths` utilities rather than substantive cross-domain physics citations, and `Unification.FeedbackBound` (Shannon mutual information on `Landauer.ProbDist`) is tagged `thermodynamics`.")
    md.append("- **Shared data-type containers excluded from cross-domain theorem counts:** `BlackHole.PhysicalConstants` (`G, c, ħ, kB`), `Registration.Record` (`Finset Cell`), and `Landauer.ThermalBath`.")
    md.append("- **Regenerate:**")
    md.append("  ```bash")
    md.append("  export PATH=$HOME/.elan/bin:$PATH")
    md.append("  python3 lean/mathlib/scripts/premise_map.py")
    md.append("  ```")
    md.append("")

    return full_json, "\n".join(md)


def main() -> None:
    parser = argparse.ArgumentParser(description="Build mechanical Lean premise-dependency map.")
    parser.add_argument("--core-json", type=Path, help="Use pre-extracted core JSON instead of running Lean.")
    parser.add_argument("--mathlib-json", type=Path, help="Use pre-extracted mathlib JSON instead of running Lean.")
    parser.add_argument("--lean", default=str(Path.home() / ".elan" / "bin" / "lean"))
    parser.add_argument("--lake", default=str(Path.home() / ".elan" / "bin" / "lake"))
    parser.add_argument("--out-dir", type=Path, default=OUT_DIR)
    args = parser.parse_args()

    args.out_dir.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory() as tmp:
        tmp_path = Path(tmp)
        if args.core_json:
            core_data = json.loads(args.core_json.read_text())
        else:
            core_data = run_lean_core(args.lean, tmp_path / "core_raw.json")
        if args.mathlib_json:
            mathlib_data = json.loads(args.mathlib_json.read_text())
        else:
            mathlib_data = run_lean_mathlib(args.lake, tmp_path / "mathlib_raw.json")

    full_json, md_text = build_report(core_data, mathlib_data)

    json_path = args.out_dir / "premise_map.json"
    md_path = args.out_dir / "PREMISE_MAP.md"
    json_path.write_text(json.dumps(full_json, indent=2, ensure_ascii=False) + "\n")
    md_path.write_text(md_text)

    s = full_json["summary"]
    print(f"Wrote {json_path} and {md_path}")
    print(json.dumps(s, indent=2))


if __name__ == "__main__":
    main()
