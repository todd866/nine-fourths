#!/usr/bin/env python3
"""Focused tests for scripts/premise_map.py and the generated premise map."""

from __future__ import annotations

import json
import sys
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parent
GRAPH_DIR = SCRIPTS_DIR.parent / "graph"
sys.path.insert(0, str(SCRIPTS_DIR))

import premise_map as pm


class TestPremiseMapLogic(unittest.TestCase):
    def test_module_domain_coverage(self) -> None:
        # Every import module must map to a valid domain or interface
        valid = set(pm.ALL_DOMAINS) | {"interface"}
        for m in pm.MATHLIB_IMPORT_MODULES:
            self.assertIn(pm.module_domain(m), valid, msg=f"unexpected domain for {m}")
        # Verify explicit domain mappings for refreshed modules
        self.assertEqual(pm.module_domain("Unification.StosszahlFromErasure"), "kinetic-theory")
        self.assertEqual(pm.module_domain("Unification.NestedPulse"), "neuro-oscillation")
        self.assertEqual(pm.module_domain("Unification.AlignmentArrow"), "neuro-oscillation")
        self.assertEqual(pm.module_domain("Unification.OrderParameter"), "neuro-oscillation")
        self.assertEqual(pm.module_domain("Unification.MeasurementAsErasure"), "quantum-measurement")
        self.assertEqual(pm.module_domain("Unification.ErasureIntoGeometry"), "gravity-horizon")
        self.assertEqual(pm.module_domain("Unification.K41FromLedger"), "turbulence")

    def test_hinge_interface_resolution(self) -> None:
        self.assertEqual(
            pm.module_domain("Unification.Hinge", ["Unification.Hinge.H1.has_triad"]),
            "turbulence",
        )
        self.assertEqual(
            pm.module_domain("Unification.Hinge", ["Unification.Hinge.H2.low_dim"]),
            "neural",
        )

    def test_conjunction_vs_genuine_cross_domain(self) -> None:
        # Pure conjunction of turbulence leaf + gravity-horizon leaf
        rec_conj = {
            "conclusion_kind": "conjunction",
            "expanded_leaf_count": 2,
            "transitive_proof_by_module": {
                "Unification.Turbulence": {"theorems": ["T1"], "defs": [], "structures": [], "projections": [], "other": []},
                "Unification.BlackHole": {"theorems": ["B1"], "defs": [], "structures": [], "projections": [], "other": []},
            },
            "proof_leaves": [
                {
                    "leaf_index": 0,
                    "transitive_by_module": {
                        "Unification.Turbulence": {"theorems": ["T1"], "defs": [], "structures": [], "projections": [], "other": []},
                    },
                },
                {
                    "leaf_index": 1,
                    "transitive_by_module": {
                        "Unification.BlackHole": {"theorems": ["B1"], "defs": [], "structures": [], "projections": [], "other": []},
                    },
                },
            ],
        }
        res_conj = pm.analyze_cross_domain(rec_conj, "spine-conjunction")
        self.assertEqual(res_conj["cross_domain_verdict"], "conjunction-only")

        # Single non-conjunction theorem calling theorems from both turbulence and gravity-horizon
        rec_atomic = {
            "conclusion_kind": "atomic",
            "expanded_leaf_count": 1,
            "transitive_proof_by_module": rec_conj["transitive_proof_by_module"],
            "proof_leaves": [
                {
                    "leaf_index": 0,
                    "transitive_by_module": rec_conj["transitive_proof_by_module"],
                }
            ],
        }
        res_atomic = pm.analyze_cross_domain(rec_atomic, "gravity-horizon")
        self.assertEqual(res_atomic["cross_domain_verdict"], "cross-domain-proof")

        # Borrowing only PhysicalConstants (data container) should not count as cross-domain proof
        rec_container = {
            "conclusion_kind": "atomic",
            "expanded_leaf_count": 1,
            "transitive_proof_by_module": {
                "Unification.Cosmology": {"theorems": ["C1"], "defs": [], "structures": [], "projections": [], "other": []},
                "Unification.BlackHole": {
                    "theorems": [],
                    "defs": [],
                    "structures": ["Unification.BlackHole.PhysicalConstants"],
                    "projections": ["Unification.BlackHole.PhysicalConstants.G"],
                    "other": [],
                },
            },
            "proof_leaves": [
                {
                    "leaf_index": 0,
                    "transitive_by_module": {
                        "Unification.Cosmology": {"theorems": ["C1"], "defs": [], "structures": [], "projections": [], "other": []},
                        "Unification.BlackHole": {
                            "theorems": [],
                            "defs": [],
                            "structures": ["Unification.BlackHole.PhysicalConstants"],
                            "projections": ["Unification.BlackHole.PhysicalConstants.G"],
                            "other": [],
                        },
                    },
                }
            ],
        }
        res_container = pm.analyze_cross_domain(rec_container, "cosmology")
        self.assertEqual(res_container["cross_domain_verdict"], "shared-data-container-only")


class TestGeneratedArtifacts(unittest.TestCase):
    def test_generated_outputs_consistent(self) -> None:
        json_path = GRAPH_DIR / "premise_map.json"
        md_path = GRAPH_DIR / "PREMISE_MAP.md"
        if not json_path.exists():
            self.skipTest("premise_map.json not yet generated")
        data = json.loads(json_path.read_text())
        md = md_path.read_text()

        expected_count = len(pm.CORE_TARGETS) + len(pm.MATHLIB_TARGETS)
        self.assertEqual(data["summary"]["total_headline_theorems"], expected_count)
        self.assertEqual(len(data["theorems"]), expected_count)
        self.assertEqual(data["summary"]["forbidden_axioms"], {})

        # Verify every theorem in Spine, Chain, PhysicsSpine is present
        names = {t["name"] for t in data["theorems"]}
        for required in (
            "Unification.Spine.spine",
            "Unification.Spine.laterBridges",
            "Unification.Spine.turbulent_record_exceeds_horizon",
            "Unification.Chain.unification",
            "Unification.PhysicsSpine.vacuum_density_area_bound",
            "Unification.PhysicsSpine.horizon_record_budget",
            "NoFaithfulGrain.no_faithful_grain",
            "WholeAndCuts.coordCommLaw_linearContains_matMul",
            "WholeWitness.nonlinear_contains_blocks_unbounded_floor",
            "Unification.S3Closure.s3_no_compact_closure",
            "Unification.WriteResetCycle.three_stroke_cycle",
            "Unification.GaussianEngine.gaussian_capacity_le",
            "Unification.EntropyCertificate.certificate_iff_cond_entropy",
            "Unification.DimensionEstimateLimit.logLogSlope_le_of_radius_ratio",
            "Unification.LyapunovExponentAccounting.nine_fourths_iff_physical",
            # CrossDomainInterlock bundles kept for fair comparison
            "Unification.CrossDomainInterlock.horizon_vs_container_reynolds_one_ninth_gap",
            "Unification.CrossDomainInterlock.k41_root_fluid_horizon_interlock",
            "Unification.CrossDomainInterlock.universal_reversible_cut_interlock",
            # Interlock & root-mechanism headlines
            "Unification.Interlock.cut_clock_interlock",
            "Unification.Interlock.cut_clock_omega_nine_fourths_iff",
            "Unification.RecordMaintenanceCost.record_maintenance_bounded_iff_d3",
            "Unification.LedgerOrbit.ledger_orbit_stable_iff",
            "Unification.RecordRequiresErasure.clean_record_run_uniform_heat_floor",
            "Unification.RecordRequiresErasure.simultaneousCutRun_no_blank_heat_floor",
            "Unification.RecordRequiresErasure.registrar_no_initial_blanks_heat_floor",
            "Unification.TimeFromReversibleWhole.arrow_at_the_cut",
            "Unification.PhysicalMatMulFloor.singleTick_simultaneous_matmul_heat_floor",
            "Whole.self_update_recorder_k41_lower",
            "Unification.AlignmentArrow.contraction_iff_coherent",
            "Unification.AlignmentArrow.cutTime_alignment_heat_rate",
            # Residual-discharge & breadth headlines
            "Unification.K41FromLedger.cut_clock_interlock_from_ledger",
            "Unification.ErasureIntoGeometry.no_silent_discard",
            "Unification.ErasureIntoGeometry.turbulent_erasure_area_growth_interlock",
            "Unification.StosszahlFromErasure.kac_perTick_coarseEntropy_eq_discarded_mutualInfo",
            "Unification.StosszahlFromErasure.stosszahlansatz_k41_heat_floor_discharged",
            "Unification.NestedPulse.pulse_dimensional_squeeze",
            "Unification.NestedPulse.pulse_cutTime_advance_and_heat",
            "Unification.MeasurementAsErasure.vonNeumann_pinch_sub_eq_relEnt",
            "Unification.MeasurementAsErasure.blockRecord_average_heat_ge",
            "Unification.MeasurementAsErasure.measurementCut_step_one_clock",
        ):
            self.assertIn(required, names)

        # Verify CONJECTURE detection caught PhysicsSpine.vacuum_density_area_bound
        vac = next(t for t in data["theorems"] if t["name"] == "Unification.PhysicsSpine.vacuum_density_area_bound")
        self.assertTrue(vac["conjecture_notes"], "Expected CONJECTURE tag on vacuum_density_area_bound")

        # Verify deep obtain chains inside CrossDomainInterlock bundles split into >= 10 leaves
        univ = next(
            t for t in data["theorems"]
            if t["name"] == "Unification.CrossDomainInterlock.universal_reversible_cut_interlock"
        )
        self.assertGreaterEqual(
            univ["expanded_leaf_count"],
            10,
            "Expected universal_reversible_cut_interlock to split into >= 10 leaves (not 1/1)",
        )

        # Verify premise count accounting adds up
        s = data["summary"]
        self.assertEqual(
            s["distinct_premises"],
            s["shared_premises_ge_2_domains_expanded"]
            + s["domain_specific_premises_1_domain"]
            + s["bundle_only_premises"],
        )
        # Verify >=2 and >=3 substantive-domain single non-conjunctive headline summaries
        self.assertEqual(
            s["non_conjunctive_ge_2_substantive_domains"],
            len(s["non_conjunctive_ge_2_substantive_domains_names"]),
        )
        self.assertEqual(
            s["non_conjunctive_ge_3_substantive_domains"],
            len(s["non_conjunctive_ge_3_substantive_domains_names"]),
        )
        for thm_name in (
            "Unification.Interlock.cut_clock_interlock",
            "Unification.K41FromLedger.cut_clock_interlock_from_ledger",
            "Unification.ErasureIntoGeometry.turbulent_erasure_area_growth_interlock",
        ):
            self.assertIn(thm_name, s["non_conjunctive_ge_3_substantive_domains_names"])

        # Verify Markdown contains key required sections and 3-column Before/After table
        for heading in (
            "## Before / After Refresh",
            "| Metric | Initial baseline (135 headlines) | Interlock refresh (150 headlines) | Current (",
            "## 1. Plain Summary",
            "## 2. Premises Grouped by Number of Domains",
            "## 3. Domain-Specific Premises (Used in One Domain Only)",
            "## 4. Cross-Domain Theorems: Genuine Proofs vs Conjunction Bundles",
            "## 6. Full Matrix:",
        ):
            self.assertIn(heading, md)


if __name__ == "__main__":
    unittest.main()
