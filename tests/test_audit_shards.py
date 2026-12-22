"""Check that the axiom audit's shards cover every file once, using a stand-in for Lean."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import os
import re
import subprocess
import tempfile
import unittest


SCRIPT = Path(__file__).resolve().parents[1] / "lean/mathlib/verify.sh"
TIERS = ["Unification", "Speculative", "NeuroImaging", "Games", "Meteorology"]
# Answers each audit command, and records the theorem names it was asked about.
LAKE = """#!/usr/bin/env python3
import os, re, sys
if sys.argv[1:2] == ["build"]:
    open(os.environ["LOG"], "a").write("BUILD\\n")
    sys.exit()
text = sys.stdin.read() if "--stdin" in sys.argv else open(sys.argv[-1]).read()
for name in re.findall(r"^#print axioms (\\S+)$", text, re.M):
    axioms = "sorryAx" if name == os.environ.get("BAD") else "propext"
    print(f"'{name}' depends on axioms: [{axioms}]")
    open(os.environ["LOG"], "a").write(name + "\\n")
"""


class ShardTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        lake = self.root / "home/.elan/bin/lake"
        lake.parent.mkdir(parents=True)
        lake.write_text(LAKE)
        lake.chmod(0o755)
        self.lib = self.root / "lean/mathlib"
        self.lib.mkdir(parents=True)
        (self.root / "tools").mkdir()
        (self.root / "tools/scoreboard.py").write_text("")  # the size check has nothing to measure here
        (self.lib / "verify.sh").write_text(SCRIPT.read_text())
        self.names = {"whole"}
        self.write("Whole.lean", "whole")
        self.write("Audit.lean")
        (self.lib / "Audit.lean").write_text("#print axioms whole\n")
        (self.lib / "Whole").mkdir()
        for tier in TIERS + ["Vendor/Harfe"]:
            if "/" not in tier:
                self.write(f"{tier}.lean")
            for i in range(5):
                name = f"{tier.replace('/', '_')}_{i}"
                self.write(f"{tier}/M{i}.lean", name)
                self.names.add(name)

    def write(self, path, name=None):
        path = self.lib / path
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(f"theorem {name} : True := trivial\n" if name else "")

    def run_script(self, **env):
        log = self.root / ("log" + re.sub(r"\W", "_", str(sorted(env.items()))))
        log.write_text("")
        result = subprocess.run(
            ["bash", str(self.lib / "verify.sh")], capture_output=True, text=True,
            env={"PATH": os.environ["PATH"], "HOME": str(self.root / "home"), "LOG": str(log), **env})
        return result, log.read_text().split()

    def test_shards_cover_every_theorem_once(self):
        with ThreadPoolExecutor() as pool:
            runs = list(pool.map(lambda i: self.run_script(VERIFY_PART="audit", AUDIT_SHARD=f"{i}/4"), range(4)))
        for result, _ in runs:
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual(sorted(n for _, names in runs for n in names), sorted(self.names))

    def test_default_run_builds_and_audits_everything(self):
        result, names = self.run_script()
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual(sorted(names), sorted(self.names | {"BUILD"}))

    def test_build_part_scans_sources_without_auditing(self):
        self.assertEqual(self.run_script(VERIFY_PART="build")[1], ["BUILD"])
        self.write("Games/M0.lean", "cheat")
        with (self.lib / "Games/M0.lean").open("a") as stream:
            stream.write("example : False := by sorry\n")
        self.assertNotEqual(self.run_script(VERIFY_PART="build")[0].returncode, 0)

    def test_forbidden_axiom_fails_exactly_one_shard(self):
        codes = [self.run_script(VERIFY_PART="audit", AUDIT_SHARD=f"{i}/4", BAD="Games_3")[0].returncode
                 for i in range(4)]
        self.assertEqual(sum(code != 0 for code in codes), 1)

    def test_bad_settings_are_rejected(self):
        for env in ({"VERIFY_PART": "audti"}, {"VERIFY_PART": "audit", "AUDIT_SHARD": "4/4"},
                    {"VERIFY_PART": "audit", "AUDIT_SHARD": "x"}):
            self.assertNotEqual(self.run_script(**env)[0].returncode, 0)


if __name__ == "__main__":
    unittest.main()
