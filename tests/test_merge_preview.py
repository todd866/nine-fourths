"""Exercise the integration preview with real three-way merges and local refs."""

from pathlib import Path
import os
import subprocess
import sys
import tempfile
import unittest

TOOLS = Path(__file__).resolve().parents[1] / "tools"


class MergePreviewTest(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.parent = Path(folder.name)
        self.repo = self.parent / "local repo"
        self.repo.mkdir()
        self.git("init", "-b", "main")
        (self.repo / "lean/core").mkdir(parents=True)
        self.readme = self.repo / "README.md"
        self.readme.write_text("Opening\n\nA separate paragraph.\n\nMetadata follows.\n\n<!-- stats -->\nold\n<!-- /stats -->\n\nEnding\n")
        self.add_module("Common")
        self.commit("base")
        self.git("branch", "feature")

    def git(self, *args, cwd=None):
        return subprocess.check_output(
            ["git", "-c", "user.name=Test", "-c", "user.email=test@example.invalid",
             "-c", "commit.gpgSign=false", "-C", str(cwd or self.repo), *args],
            text=True, stderr=subprocess.PIPE,
        ).strip()

    def add_module(self, name, extra=""):
        (self.repo / f"lean/core/{name}.lean").write_text(
            f"theorem {name} : True := trivial\n" + extra
        )

    def commit(self, title):
        self.generate(self.repo, "--update")
        self.git("add", ".")
        self.git("commit", "-m", title)

    def generate(self, repo, action):
        for script, opt, doc in (("stats.py", "--readme", "README.md"),
                                 ("catalogue.py", "--output", "docs/CATALOGUE.md")):
            subprocess.run([sys.executable, "-B", str(TOOLS / script), action, "--lean-dir",
                            str(repo / "lean"), opt, str(repo / doc)],
                           check=True, capture_output=True)

    def check(self, *refs, keep=False):
        return subprocess.run(
            [sys.executable, "-B", str(TOOLS / "merge_preview.py"), "--repo", str(self.repo),
             "--base", "main", *(["--keep"] if keep else []), *refs],
            env={**os.environ, "TMPDIR": str(self.parent)}, capture_output=True, text=True,
        )

    def diverge(self):
        self.add_module("One")
        self.readme.write_text(self.readme.read_text().replace("Opening", "Main opening"))
        self.commit("main work")
        self.git("checkout", "feature")
        self.add_module("Two", "-- a different line count\n")
        self.readme.write_text(self.readme.read_text().replace("Ending", "Feature ending"))

    def test_stack_keeps_both_sources_and_prose_without_touching_dirty_checkout(self):
        self.diverge()
        self.commit("feature work")
        self.git("checkout", "-b", "next")
        self.add_module("Three")
        self.commit("next")
        self.readme.write_text("local changes\n")
        self.git("add", "README.md")
        self.readme.write_text("also unstaged\n")
        index = self.repo / ".git/index"
        before = self.git("show-ref"), index.read_bytes(), self.readme.read_bytes()
        result = self.check("main", "feature", "next", keep=True)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("already included", result.stdout)
        self.assertIn("refreshed README.md, docs/CATALOGUE.md", result.stdout)
        self.assertEqual(before, (self.git("show-ref"), index.read_bytes(), self.readme.read_bytes()))
        trial, = self.parent.glob("merge-preview-*/candidate")
        self.assertEqual(self.git("remote", cwd=trial), "")
        self.assertEqual(self.git("status", "--porcelain", cwd=trial), "")
        text = (trial / "README.md").read_text()
        self.assertIn("Main opening", text)
        self.assertIn("Feature ending", text)
        self.assertEqual(len(list((trial / "lean/core").glob("*.lean"))), 4)
        self.generate(trial, "--check")

    def test_readme_prose_conflict_stops(self):
        self.diverge()
        self.readme.write_text(self.readme.read_text().replace("Opening", "Other opening"))
        self.commit("prose conflict")
        result = self.check("feature")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("outside README stats", result.stderr)
        self.assertFalse(list(self.parent.glob("merge-preview-*")))

    def test_duplicate_stats_markers_stop(self):
        self.git("checkout", "feature")
        self.readme.write_text(self.readme.read_text() + "<!-- stats -->\n")
        self.git("commit", "-am", "duplicate marker")
        result = self.check("feature")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("ambiguous README stats markers", result.stderr)

    def test_real_conflict_stops_before_later_branch(self):
        self.add_module("Common", "-- main\n")
        self.commit("main")
        self.git("checkout", "feature")
        self.add_module("Common", "-- feature\n")
        self.commit("other")
        result = self.check("feature", "main")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("lean/core/Common.lean", result.stderr)
        self.assertNotIn("Testing main", result.stdout)

    def test_missing_ref_fails_before_trial(self):
        result = self.check("feature", "no-such-tip")
        self.assertNotEqual(result.returncode, 0)
        self.assertNotIn("Testing feature", result.stdout)
        self.assertFalse(list(self.parent.glob("merge-preview-*")))

    def test_changed_generator_is_not_run(self):
        self.git("checkout", "feature")
        (self.repo / "tools").mkdir()
        (self.repo / "tools/stats.py").write_text("raise SystemExit('candidate ran')\n")
        self.commit("new generator")
        result = self.check("feature")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("generator changed", result.stderr)

    def test_symbolic_link_is_not_followed(self):
        self.git("checkout", "feature")
        target = self.parent / "outside"
        target.write_text("unchanged")
        self.readme.unlink()
        self.readme.symlink_to(target)
        self.git("commit", "-am", "link")
        result = self.check("feature")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("refusing symlink", result.stderr)
        self.assertEqual(target.read_text(), "unchanged")


if __name__ == "__main__":
    unittest.main()
