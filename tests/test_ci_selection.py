"""Exercise the Verify selector against real main and pull-request histories."""
from pathlib import Path
import subprocess
import tempfile
import unittest


SELECTOR = Path(__file__).resolve().parents[1] / ".github/scripts/select-checks.sh"
ALL = {"core", "mathlib", "pulse", "hangs", "rust", "python", "workboard"}


class SelectionTest(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.repo = Path(self.tmp.name) / "checkout"
        self.repo.mkdir()
        self.git("init", "-b", "main")
        self.start = self.commit("README.md")

    def git(self, *args):
        return subprocess.run(
            ["git", "-c", "user.name=CI test", "-c", "user.email=ci@example.invalid",
             "-c", "commit.gpgsign=false", *args], cwd=self.repo,
            capture_output=True, text=True, check=True,
        ).stdout.strip()

    def commit(self, *paths):
        for name in paths:
            path = self.repo / name
            path.parent.mkdir(parents=True, exist_ok=True)
            with path.open("a") as stream:
                stream.write("change\n")
        self.git("add", "--", *paths)
        self.git("commit", "-m", "change files")
        return self.git("rev-parse", "HEAD")

    def selected(self, successes, event="push", anchor="HEAD"):
        candidates = self.repo.parent / "successful-main-pushes"
        candidates.write_text("".join(sha + "\n" for sha in successes))
        output = subprocess.run(
            ["bash", str(SELECTOR), event, anchor, str(candidates)], cwd=self.repo,
            capture_output=True, text=True, check=True,
        ).stdout
        flags = dict(line.split("=") for line in output.splitlines())
        self.assertEqual(set(flags), ALL)
        self.assertTrue(set(flags.values()) <= {"true", "false"})
        return {name for name, flag in flags.items() if flag == "true"}

    def test_docs_push_retries_outstanding_changes_until_success(self):
        self.commit("lean/core/NewProof.lean")  # failed Verify
        completed_later = self.commit("lean/mathlib/Whole/Another.lean")  # cancelled Verify
        self.commit("guide.md")
        self.assertEqual(self.selected([self.start]), {"core", "mathlib"})
        self.assertEqual(self.selected([completed_later, self.start]), set())

    def test_pr_merge_includes_unverified_base_and_pr_changes(self):
        self.git("switch", "-c", "proof")
        unrelated_to_base = self.commit("rust/src/new.rs")
        self.git("switch", "main")
        pr_base = self.commit("lean/core/new_audit.py")
        self.git("merge", "--no-edit", "proof")
        self.assertEqual(self.selected([unrelated_to_base, self.start], "pull_request", pr_base),
                         {"rust", "core"})

    def test_absent_unknown_or_manual_baseline_checks_everything(self):
        self.commit("docs.md")
        self.assertEqual(self.selected([]), ALL)
        self.assertEqual(self.selected(["0" * 40, "unknown"]), ALL)
        self.assertEqual(self.selected([self.start], "workflow_dispatch"), ALL)

    def test_selector_or_workflow_change_checks_everything(self):
        self.commit(".github/scripts/select-checks.sh")
        self.assertEqual(self.selected([self.start]), ALL)
        previous = self.git("rev-parse", "HEAD")
        self.commit(".github/workflows/verify.yml")
        self.assertEqual(self.selected([previous]), ALL)

    def test_pinned_lean_and_unusual_paths(self):
        self.commit("lean/mathlib/lean-toolchain", "tests/x.py", "checks/new\ncheck.py")
        self.assertEqual(self.selected([self.start]), {"core", "mathlib", "workboard", "python"})

    def test_tools_scripts_trigger_tooling_tests(self):
        self.commit("tools/stats.py")
        self.assertEqual(self.selected([self.start]), {"workboard"})


if __name__ == "__main__":
    unittest.main()
