from pathlib import Path
import subprocess
import sys
import tempfile
import unittest


TOOL = Path(__file__).resolve().parents[1] / "tools" / "workboard.py"


def git(repo, *args):
    subprocess.run(
        ["git", "-c", "user.name=Test", "-c", "user.email=test@example.invalid",
         "-c", "commit.gpgSign=false", "-C", str(repo), *args],
        check=True, capture_output=True,
    )


class WorkboardTest(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.repo = Path(temp.name, "main checkout")
        self.repo.mkdir()
        git(self.repo, "init", "-b", "main")
        (self.repo / "track me").write_text("base\n")
        git(self.repo, "add", ".")
        git(self.repo, "commit", "-m", "base")
        git(self.repo, "update-ref", "refs/remotes/origin/main", "HEAD")
        self.second = self.repo / "linked checkout"
        git(self.repo, "worktree", "add", "-b", "proof", str(self.second))

    def board(self, *args):
        return subprocess.run([sys.executable, str(TOOL), "--repo", str(self.repo), *args],
                              capture_output=True, text=True, check=False)

    def test_overlap_with_commits_untracked_and_unusual_names(self):
        (self.second / "track me").write_text("committed\n")
        git(self.second, "commit", "-am", "proof")
        (self.repo / "track me").write_text("dirty\n")
        # NUL-delimited output keeps tabs/newlines inside a single filename.
        name = "new\nfile\tA"
        (self.second / name).touch()
        (self.repo / name).touch()
        result = self.board()
        self.assertEqual(result.returncode, 0, result.stderr)
        worktrees, overlaps = result.stdout.split("\nOverlapping paths\n")
        self.assertIn("committed", worktrees)
        self.assertIn("working  M", worktrees)
        self.assertIn("working ??", worktrees)
        self.assertIn("track me\n", overlaps)
        self.assertIn(ascii(name), overlaps)
        self.assertIn("main @ ", overlaps)
        self.assertIn("proof @ ", overlaps)
        self.assertNotIn("linked checkout/\n", worktrees)

    def test_ref_and_component_scoped_path(self):
        for filename in ("proof/a", "proofs/b"):
            for root in (self.repo, self.second):
                (root / filename).parent.mkdir()
                (root / filename).touch()
        result = self.board("--base", "main", "--path", "proof/")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("proof/a", result.stdout)
        self.assertNotIn("proofs/b", result.stdout)

    def test_missing_base_keeps_dirty_data_and_index_unchanged(self):
        (self.repo / "track me").write_text("different content\n")
        index = self.repo / ".git" / "index"
        stamp = index.stat().st_mtime_ns
        content = index.read_bytes()
        result = self.board("--base", "missing-ref")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("missing-ref unavailable", result.stdout)
        self.assertIn("track me", result.stdout)
        self.assertEqual(index.read_bytes(), content)
        self.assertEqual(index.stat().st_mtime_ns, stamp)

    def test_peer_translates_commits_and_dirty_paths_across_clones(self):
        peer = self.repo.parent / "other repo"
        peer.mkdir()
        git(peer, "init", "-b", "upstream")
        git(peer, "commit", "--allow-empty", "-m", "peer base")
        git(peer, "branch", "baseline")
        peer_link = peer.parent / "peer linked"
        git(peer, "worktree", "add", "-b", "experiment", str(peer_link))
        here = "proofs/model"
        there = "source/lab[1]"
        for root, names in (
            (self.repo, [here + "/shared", here + "/only-here", "ignore/file"]),
            (peer_link, [there + "/shared", "source/lab1/only-here", here + "/only-here"]),
        ):
            for name in names:
                path = root / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.touch()
        git(peer_link, "add", ".")
        git(peer_link, "commit", "-m", "peer proofs")
        result = self.board("--peer", str(peer), "--peer-base", "baseline",
                            "--map", there + "=" + here, "--path", here)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        trees, overlaps = result.stdout.split("\nOverlapping paths\n")
        self.assertIn("committed", trees)
        self.assertIn(here + "/shared", overlaps)
        self.assertIn("experiment @ ", overlaps)
        self.assertIn("main @ ", overlaps)
        self.assertNotIn("only-here", overlaps)
        self.assertNotIn("ignore/file", trees)
        self.assertNotIn("proof @ ", trees)
        self.assertNotIn("upstream @ ", trees)
        self.assertIn("Scanned 2 worktree(s)", trees)

    def test_peer_unavailable_keeps_primary_findings(self):
        (self.repo / "track me").touch()
        (self.repo / "changed").touch()
        peer = self.repo.parent / "absent clone"
        result = self.board("--peer", str(peer), "--map", "source=build")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("changed", result.stdout)
        self.assertIn("Peer unavailable", result.stdout)
        self.assertIn("Coverage incomplete", result.stdout)

    def test_unrelated_history_does_not_hide_working_changes(self):
        git(self.second, "switch", "--orphan", "unrelated")
        git(self.second, "commit", "--allow-empty", "-m", "other root")
        (self.second / "untracked").touch()
        result = self.board()
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("Branch comparison unavailable", result.stdout)
        self.assertIn("untracked", result.stdout)


if __name__ == "__main__":
    unittest.main()
