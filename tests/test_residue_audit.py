"""Tests for tools/residue_audit.py."""
from pathlib import Path
import sys
import unittest

REPO_ROOT = Path(__file__).resolve().parents[1]
TOOLS_DIR = REPO_ROOT / "tools"
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

import residue_audit as ra  # noqa: E402


class ResidueAuditTest(unittest.TestCase):
    def test_parse_theorems_skips_comments_and_privates(self):
        src = (
            "namespace Foo.Bar\n"
            "-- theorem commented : True := trivial\n"
            "/- nested /- lemma inner : True := trivial -/ -/\n"
            "private theorem hidden : True := trivial\n"
            "theorem public_one : True := trivial\n"
            "@[simp]\n"
            "lemma public_two : True := trivial\n"
            "end Foo.Bar\n"
        )
        self.assertEqual(
            ra.parse_module_theorems("Foo.Bar", src),
            ["Foo.Bar.public_one", "Foo.Bar.public_two"],
        )

    def test_parse_structures_and_field_classification(self):
        src = (
            "namespace Demo\n"
            "structure Toy (X : Type*) where\n"
            "  carrier : X → ℝ\n"
            "  nonneg : ∀ x, 0 ≤ carrier x\n"
            "  budget : ℝ\n"
            "  budget_pos : 0 < budget\n"
            "end Demo\n"
        )
        structs = ra.parse_module_structures("Demo", src)
        self.assertEqual(len(structs), 1)
        s = structs[0]
        self.assertEqual(s.full_name, "Demo.Toy")
        by_name = {f.name: f.is_prop for f in s.fields}
        self.assertFalse(by_name["carrier"])
        self.assertTrue(by_name["nonneg"])
        self.assertFalse(by_name["budget"])
        self.assertTrue(by_name["budget_pos"])

    def test_static_audit_covers_all_configured_ontologies(self):
        audits = ra.collect_audit(static_only=True)
        keys = {a.spec.key for a in audits}
        self.assertIn("nine_fourths_premises", keys)
        self.assertIn("rival_hilbert", keys)
        self.assertIn("rival_amplituhedron", keys)
        self.assertIn("multicellular", keys)
        self.assertIn("upstream", keys)
        for a in audits:
            self.assertGreater(len(a.theorems), 0, f"No theorems parsed for {a.spec.key}")


if __name__ == "__main__":
    unittest.main()
