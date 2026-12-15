import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

from check_registry import DEFAULT_LEAN_DIR, DEFAULT_REGISTRY, load_registry, validate_registry


AUDIT_DIR = DEFAULT_REGISTRY.parent


class AuditToolsTests(unittest.TestCase):
    def setUp(self):
        temporary_dir = TemporaryDirectory()
        self.addCleanup(temporary_dir.cleanup)
        self.directory = Path(temporary_dir.name)
        self.report_path = self.directory / "report.json"
        self.entries = load_registry(DEFAULT_REGISTRY)
        self.report = {
            "paper": "Response to a change in conditions",
            "findings": [{
                "registry_id": "group_mean",
                "claim_quote": "Every participant improved.",
                "claim_location": "Summary, opening paragraph",
                "statistic_used": "Mean change",
                "claim_needs_property": True,
                "acknowledgment_quote": "",
                "severity": "decisive",
            }],
        }

    def run_script(self, script, *args):
        return subprocess.run(
            [sys.executable, str(AUDIT_DIR / script), *map(str, args)],
            cwd=self.directory,
            capture_output=True,
            text=True,
        )

    def run_validator(self):
        self.report_path.write_text(json.dumps(self.report), encoding="utf-8")
        return self.run_script("validate_report.py", self.report_path)

    def test_registry_validates(self):
        self.assertEqual(validate_registry(DEFAULT_REGISTRY, DEFAULT_LEAN_DIR), [])

    def test_registry_rejects_invalid_audit_fields(self):
        payload = json.loads(DEFAULT_REGISTRY.read_text(encoding="utf-8"))
        entry = payload["entries"][0]
        del entry["question"]
        entry["applies_when"] = []
        entry["does_not_apply_when"] = " "
        entry["what_would_settle_it"] = " "
        path = self.directory / "registry.json"
        path.write_text(json.dumps(payload), encoding="utf-8")
        errors = validate_registry(path, DEFAULT_LEAN_DIR)
        for field in ("question", "applies_when", "does_not_apply_when", "what_would_settle_it"):
            with self.subTest(field=field):
                self.assertTrue(any(field in error for error in errors), errors)

    def test_worksheet_has_one_section_per_entry(self):
        result = self.run_script(
            "make_worksheet.py", self.report["paper"], "--json-template", self.report_path
        )
        self.assertEqual(result.returncode, 0, result.stderr)
        sections = result.stdout.split("\n## ")
        self.assertEqual(len(sections), len(self.entries) + 1)
        for section, entry in zip(sections[1:], self.entries):
            self.assertEqual(section.splitlines()[0], entry["id"])
            for field in ("question", "what_would_settle_it", "lean_theorem"):
                self.assertIn(entry[field], section)
            for condition in entry["applies_when"] + entry["does_not_apply_when"]:
                self.assertIn(condition, section)

        template = json.loads(self.report_path.read_text(encoding="utf-8"))
        self.assertEqual(template["paper"], self.report["paper"])
        self.assertEqual(
            [finding["registry_id"] for finding in template["findings"]],
            [entry["id"] for entry in self.entries],
        )
        for finding in template["findings"]:
            finding["severity"] = "not_applicable"
        self.report = template
        validated = self.run_validator()
        self.assertEqual(validated.returncode, 0, validated.stderr)
        self.assertIn(f"not_applicable: {len(self.entries)}", validated.stdout)

    def test_good_report_validates_and_counts_findings(self):
        finding = self.report["findings"][0]
        self.report["findings"].extend([
            {**finding, "severity": "material", "claim_location": "Results"},
            {
                **finding,
                "severity": "acknowledged",
                "claim_location": "Discussion",
                "acknowledgment_quote": "The average can hide differences in individual responses.",
            },
            {"registry_id": "proper_marginals", "severity": "not_applicable"},
        ])
        result = self.run_validator()
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout.splitlines(), [
            "decisive: 1",
            "material: 1",
            "acknowledged: 1",
            "not_applicable: 1",
            "findings: 2",
        ])

    def test_rejects_invalid_finding_fields(self):
        original = self.report["findings"][0]
        for changes, error_field in [
            ({"registry_id": "unknown"}, "registry_id"),
            ({"claim_quote": " "}, "claim_quote"),
            ({"claim_location": None}, "claim_location"),
            ({"severity": []}, "severity"),
        ]:
            with self.subTest(field=error_field):
                self.report["findings"][0] = {**original, **changes}
                result = self.run_validator()
                self.assertNotEqual(result.returncode, 0)
                self.assertIn(error_field, result.stderr)
                self.assertEqual(result.stdout, "")

    def test_rejects_finding_without_claim_quote(self):
        del self.report["findings"][0]["claim_quote"]
        result = self.run_validator()
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("claim_quote", result.stderr)

    def test_rejects_acknowledged_entry_without_authors_quote(self):
        finding = self.report["findings"][0]
        finding["severity"] = "acknowledged"
        del finding["acknowledgment_quote"]
        result = self.run_validator()
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("acknowledgment_quote", result.stderr)

    def test_rejects_counting_an_acknowledged_limitation_as_a_finding(self):
        self.report["findings"][0]["acknowledgment_quote"] = "Some participants may have worsened."
        result = self.run_validator()
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("use 'acknowledged'", result.stderr)

    def test_rejects_malformed_report(self):
        self.report = {"findings": {}}
        result = self.run_validator()
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("'findings' list", result.stderr)


if __name__ == "__main__":
    unittest.main()
