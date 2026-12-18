#!/usr/bin/env python3
"""Compile the actual 3D record law against an existing OpenAI Lean build."""

from pathlib import Path
import argparse
import os
import re
import shutil
import subprocess
import sys
import tempfile


HERE = Path(__file__).resolve().parent
PINS = {
    "231fff3d84657fd4e36282e32c099d048bbe6b68",
    "0a7d702ba75db81ba09de7600adeefcd637588c1",
}
MODULES = (
    "Whole/RecordGrid", "Whole/RecordFourier", "Whole/RecordRank", "Whole/RecordMatch",
    "OmegaBridge/GrainSqueeze", "OmegaBridge/Lower", "OmegaBridge/Discharge", "ResolvedSide",
)
REPORTS = {"OmegaBridge.record_rank_agrees", "OmegaBridge.resolved_side_exponent"}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def check_reports(log):
    names = set()
    for name, axioms in re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]", log, re.M):
        if name in names or set(axioms.split(", ")) - ALLOWED:
            raise SystemExit(f"Unexpected axiom report for {name}: {axioms}")
        names.add(name)
    if names != REPORTS:
        raise SystemExit(f"Unexpected report set: {sorted(names)}")


def replay(upstream):
    repo = upstream.resolve()
    lean = repo / "lean"
    pin = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=repo, text=True).strip()
    if pin not in PINS:
        raise SystemExit(f"Unrecognized openai/math revision {pin}")
    subprocess.run(["git", "diff", "--quiet", "HEAD", "--", "lean/OAI", "lean/lean-toolchain",
                    "lean/lake-manifest.json", "lean/lakefile.lean"], cwd=repo, check=True)
    toolchain = (lean / "lean-toolchain").read_text().strip()
    if toolchain != "leanprover/lean4:v4.34.1":
        raise SystemExit(f"Unexpected toolchain {toolchain}")
    subprocess.run([sys.executable, HERE / "check_sync.py"], check=True)
    env = dict(os.environ, ELAN_TOOLCHAIN=toolchain)
    env.pop("LEAN_PATH", None)
    path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"],
                                   env=env, cwd=lean, text=True).strip()
    paths = [str((lean / part).resolve()) for part in path.split(os.pathsep) if part]
    print(f"Using openai/math {pin} with its prebuilt dependencies", flush=True)
    with tempfile.TemporaryDirectory() as tmp:
        env["LEAN_PATH"] = os.pathsep.join([tmp, *paths])
        for module in MODULES:
            rel = Path(module + ".lean")
            directory = HERE.parent / "mathlib" if module.startswith("Whole/") else HERE
            target = Path(tmp) / rel
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(directory / rel, target)
            print(f"Checking {module}", flush=True)
            run = subprocess.run(["lean", "-o", rel.with_suffix(".olean"), rel],
                                 cwd=tmp, env=env, text=True,
                                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if run.stdout:
                print(run.stdout, end="", flush=True)
            run.check_returncode()
        check_reports(run.stdout)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("upstream", type=Path, help="Root of the prebuilt openai/math checkout")
    replay(parser.parse_args().upstream)
