"""Tests for tools/stats.py and tools/catalogue.py."""
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

REPO_ROOT = Path(__file__).resolve().parents[1]
STATS = REPO_ROOT / "tools" / "stats.py"
CATALOGUE = REPO_ROOT / "tools" / "catalogue.py"


class StatsAndCatalogueTest(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        self.lean = self.root / "lean"
        (self.lean / "core").mkdir(parents=True)
        (self.lean / "mathlib" / "Unification").mkdir(parents=True)
        (self.lean / "mathlib" / ".lake" / "packages").mkdir(parents=True)

        (self.lean / "core" / "Demo.lean").write_text(
            "/-!\n# Core demo\n\nSimple arithmetic with $\\infty$ and `code_span`.\n-/\n"
            "-- theorem commented_out : True := trivial\n"
            "/- nested /- theorem also_commented : True := trivial -/ -/\n"
            "theorem real_one : True := trivial\n"
            "@[simp]\n"
            "private lemma real_two : True := trivial\n",
            encoding="utf-8",
        )
        (self.lean / "mathlib" / "Unification" / "Bridge.lean").write_text(
            "/-!\n# Bridge module\n\nConnects two quantities without stray `\\,` or $x$.\n-/\n"
            "noncomputable theorem bridge_ok : True := trivial\n",
            encoding="utf-8",
        )
        (self.lean / "mathlib" / ".lake" / "packages" / "Ignored.lean").write_text(
            "theorem ignored : True := trivial\n",
            encoding="utf-8",
        )
        self.readme = self.root / "README.md"
        self.readme.write_text(
            "# Demo\n\n<!-- stats -->\nstale\n<!-- /stats -->\n",
            encoding="utf-8",
        )
        self.catalogue = self.root / "docs" / "CATALOGUE.md"

    def run_tool(self, script: Path, *args: str) -> subprocess.CompletedProcess[str]:
        return subprocess.run(
            [sys.executable, str(script), *args],
            capture_output=True,
            text=True,
        )

    def test_stats_update_and_check(self):
        stale = self.run_tool(
            STATS, "--lean-dir", str(self.lean), "--readme", str(self.readme), "--check"
        )
        self.assertNotEqual(stale.returncode, 0)

        updated = self.run_tool(
            STATS, "--lean-dir", str(self.lean), "--readme", str(self.readme), "--update"
        )
        self.assertEqual(updated.returncode, 0, updated.stderr)
        text = self.readme.read_text(encoding="utf-8")
        self.assertIn("2 Lean files, 3 theorems and lemmas", text)
        self.assertNotIn("Ignored", text)

        fresh = self.run_tool(
            STATS, "--lean-dir", str(self.lean), "--readme", str(self.readme), "--check"
        )
        self.assertEqual(fresh.returncode, 0, fresh.stderr)

    def test_catalogue_update_check_and_sanitization(self):
        missing = self.run_tool(
            CATALOGUE, "--lean-dir", str(self.lean), "--output", str(self.catalogue), "--check"
        )
        self.assertNotEqual(missing.returncode, 0)

        updated = self.run_tool(
            CATALOGUE, "--lean-dir", str(self.lean), "--output", str(self.catalogue), "--update"
        )
        self.assertEqual(updated.returncode, 0, updated.stderr)
        body = self.catalogue.read_text(encoding="utf-8")
        self.assertIn("Demo.lean", body)
        self.assertIn("Bridge.lean", body)
        self.assertNotIn("Ignored.lean", body)
        self.assertNotIn("$", body)
        self.assertNotIn(r"\,", body)
        for line in body.splitlines():
            self.assertEqual(line.count("`") % 2, 0, f"Unbalanced backticks: {line}")

        fresh = self.run_tool(
            CATALOGUE, "--lean-dir", str(self.lean), "--output", str(self.catalogue), "--check"
        )
        self.assertEqual(fresh.returncode, 0, fresh.stderr)

    def test_live_repository_is_in_sync(self):
        self.assertEqual(self.run_tool(STATS, "--check").returncode, 0)
        self.assertEqual(self.run_tool(CATALOGUE, "--check").returncode, 0)


if __name__ == "__main__":
    unittest.main()
