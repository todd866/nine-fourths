"""Tests for tools/quad_poincare_cert.py and tools/quad_poincare_results.json."""
from fractions import Fraction
import json
from pathlib import Path
import sys
import unittest

REPO_ROOT = Path(__file__).resolve().parents[1]
TOOLS_DIR = REPO_ROOT / "tools"
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

import quad_poincare_cert as qpc  # noqa: E402


class QuadPoincareCertTest(unittest.TestCase):
    def test_saved_results_json_complete(self):
        path = TOOLS_DIR / "quad_poincare_results.json"
        self.assertTrue(path.exists(), "tools/quad_poincare_results.json must exist")
        data = json.loads(path.read_text(encoding="utf-8"))
        self.assertEqual(data["small_regular_count"], 31)
        self.assertEqual(data["expander_count"], 4)
        self.assertEqual(data["total_certified"], 35)
        self.assertEqual(len(data["graphs"]), 35)
        by_name = {g["name"]: g for g in data["graphs"]}
        expected = {
            "K_3": ("2/3", "2/3", "2/3"),
            "C_4": ("1", "1", "1"),
            "K_4": ("3/4", "3/4", "3/4"),
            "C_5": ("6/5", "6/5", "8/5"),
            "K_{3,3}": ("7/6", "1", "7/6"),
            "Q_3": ("3/2", "3/2", "3/2"),
            "K_{4,4}": ("5/4", "1", "5/4"),
            "Petersen": ("3/2", "3/2", "21/10"),
            "Heawood": ("27/14", None, "47/14"),
            "Clebsch": ("25/16", None, "25/16"),
            "Hoffman-Singleton": ("91/50", None, "133/50"),
        }
        for name, (dbar, gcut, gquad) in expected.items():
            self.assertIn(name, by_name)
            row = by_name[name]
            self.assertTrue(row["certified"])
            self.assertEqual(row["d_bar"], dbar)
            self.assertEqual(row["gamma_cut"], gcut)
            self.assertEqual(row["gamma_quad"], gquad)

    def test_enumeration_counts_small_regular(self):
        expected_counts = {3: 1, 4: 2, 5: 2, 6: 5, 7: 4, 8: 17}
        for n, count in expected_counts.items():
            got = sum(len(qpc.enumerate_connected_regular_graphs(n, d)) for d in range(2, n))
            self.assertEqual(got, count, f"Wrong connected regular count for n={n}")

    def test_exact_primal_dual_small_graphs(self):
        expected = {
            "K_3": Fraction(2, 3),
            "C_4": Fraction(1, 1),
            "K_4": Fraction(3, 4),
            "C_5": Fraction(8, 5),
            "K_{3,3}": Fraction(7, 6),
        }
        seen = {}
        for n in range(3, 7):
            for d in range(2, n):
                for idx, adj in enumerate(qpc.enumerate_connected_regular_graphs(n, d), 1):
                    name = qpc.identify_small_graph(adj, idx)
                    if name in expected:
                        g, D, dual = qpc.solve_quad_lp_cutting_plane(adj)
                        qpc.verify_certificate(name, adj, g, D, dual)
                        seen[name] = g
        self.assertEqual(seen, expected)

    def test_exact_primal_dual_four_expanders(self):
        cases = [
            ("Petersen", qpc.make_petersen(), qpc.solve_distance_transitive_girth5_diam2, Fraction(21, 10)),
            ("Heawood", qpc.make_heawood(), qpc.solve_heawood, Fraction(47, 14)),
            ("Clebsch", qpc.make_clebsch(), qpc.solve_clebsch, Fraction(25, 16)),
            ("Hoffman-Singleton", qpc.make_hoffman_singleton(), qpc.solve_distance_transitive_girth5_diam2, Fraction(133, 50)),
        ]
        for name, adj, solver, target in cases:
            g, D, dual = solver(adj)
            self.assertEqual(g, target, f"Wrong gamma_quad for {name}")
            qpc.verify_certificate(name, adj, g, D, dual)


if __name__ == "__main__":
    unittest.main()
