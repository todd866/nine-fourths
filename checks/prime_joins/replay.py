#!/usr/bin/env python3
"""Build the small upstream slice and the four prime-clock checks with Lean 4.34.1."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

REV = "0a7d702ba75db81ba09de7600adeefcd637588c1"
TOOLCHAIN = "leanprover/lean4:v4.34.1"
HERE = Path(__file__).resolve().parent

# Topological order. These are solution files, never challenge statements.
TRANS = "OAI.NumberTheory.Transcendence."
ERH = "OAI.NumberTheory.ExtendedRiemannHypothesis."
UPSTREAM = [TRANS + name for name in (
    "Basic", "Exponential.Headline", "Shared.Logs", "Exponential.Numerical.OverLog",
    "Shared.TatePeriod", "Shared.PrimeLogs", "Shared.TatePi", "Fields.Core",
    "Fields.Option", "Fields.Pair", "Exponential.Numerical.Independence",
)] + [ERH + name for name in (
    "Primes.Gaussian.Spec", "Primes.Dirichlet", "Primes.DirichletAPI",
    "Primes.Gaussian.Kernel", "Primes.Gaussian.Bounds", "Primes.Gaussian.Mellin",
    "Rectangle", "Primes.Gaussian.Contour", "Primes.Gaussian.Smoothing", "Primes.Gaussian.Proof",
)]

CLOCKS = {
    "TranscendenceIsDimension": "7c2afb9bc6583a93991c0bc19dedf25d3a125550132234e4514db217feefa2c4",
    "PrimeZeroModes": "c2aac012040755b71175590056e9acf59fe2ccf7793838e56bcf50ba3e9b7e6a",
    "ClockRecordTransfer": "1d15acb4f60be728c4dd33207a95b7ea06a580a64312c940951f26c895d79d25",
}

LINK = """import PrimeJoins
import ZeroResponse
import OAI.NumberTheory.ExtendedRiemannHypothesis.Main
import OAI.NumberTheory.Transcendence.Proofs.ExponentialAndLogarithmIndependence

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Exponential
theorem joined_clocks (p : Nat.Primes) :
    AlgebraicIndependent qbar
      (fun i : Option (Option Nat.Primes) => i.elim (Complex.exp 1) (PrimeJoins.axes p)) :=
  PrimeJoins.from_logarithms LogAI.assembled.{0} ExpOverLog.assembled p

theorem zero_band {ρ : ℂ} (hz : Unification.PrimeZeroModes.NontrivialZero ρ)
    {x k : ℝ} (hx : 0 < x) (hk : 1 < k) :
    0 < k ^ (-(1 / 2 : ℝ)) - 1 / k ∧
    PrimeJoins.scaled k x ρ ∈ Set.Icc (k ^ (-(1 / 2 : ℝ)) - 1 / k) (k ^ (-(1 / 2 : ℝ)) + 1 / k) :=
  PrimeJoins.band OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis hz hx hk

#print axioms joined_clocks
#print axioms zero_band
"""


def git(repo, *args):
    return subprocess.check_output(["git", "-C", repo, *args])


def script_env(repo, out):
    if git(repo, "rev-parse", "HEAD").decode().strip() != REV:
        raise ValueError("Expected openai/math at " + REV)
    if git(repo, "show", REV + ":lean/lean-toolchain").decode().strip() != TOOLCHAIN:
        raise ValueError("Unexpected toolchain in pinned source")
    deps = json.loads(git(repo, "show", REV + ":lean/lake-manifest.json"))["packages"]
    pkgs = {item["name"]: item for item in deps}
    paths = []
    for name in ("mathlib", "batteries", "Qq", "aesop", "proofwidgets",
                 "importGraph", "LeanSearchClient", "plausible"):
        folder = repo / "lean/.lake/packages" / name
        lib = folder / ".lake/build/lib/lean"
        if not lib.is_dir() or git(folder, "rev-parse", "HEAD").decode().strip() != pkgs[name]["rev"]:
            raise ValueError(f"Missing or mismatched dependency in {folder}")
        paths.append(lib)
    return dict(os.environ, ELAN_TOOLCHAIN=TOOLCHAIN, LEAN_NUM_THREADS="1",
                LEAN_PATH=os.pathsep.join(map(str, [out, *paths])))


def build(root, env, name, data):
    path = Path(*name.split(".")).with_suffix(".lean")
    dest = root / path
    dest.parent.mkdir(parents=True, exist_ok=True)
    dest.write_bytes(data)
    print("Building", name, flush=True)
    result = subprocess.run(["lean", "-o", str(path.with_suffix(".olean")), str(path)],
                            cwd=root, env=env, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
    if result.returncode or "sorryAx" in result.stdout or "warning:" in result.stdout:
        raise RuntimeError(result.stdout)
    prints = re.findall(rb"^#print axioms (\S+)", data, re.M)
    reports = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", result.stdout)
    if [k.decode() for k in prints] != [k for k, _ in reports]:
        raise RuntimeError(f"Unexpected reports for {name}\n{result.stdout}")
    for theorem, axioms in reports:
        if set(re.split(r",\s*", axioms)) - {"propext", "Classical.choice", "Quot.sound"}:
            raise RuntimeError(f"Unexpected axiom in {theorem}")
    return len(reports)


def clocks(nine_fourths):
    for mod, checksum in CLOCKS.items():
        source = nine_fourths / "lean/mathlib/Unification" / (mod + ".lean")
        data = source.read_bytes()
        if hashlib.sha256(data).hexdigest() != checksum:
            raise ValueError(f"Review updated {mod} before using the pinned compatibility check")
        # The 4.34 theorem uses pointwise function multiplication. The 4.36
        # helper states the definitionally equal lambda version.
        if mod == "ClockRecordTransfer":
            data = data.replace(b"analyticOrderAt_fun_mul", b"analyticOrderAt_mul")
        # The 4.34 linter requests ordinary proof bindings at these two sites.
        if mod == "TranscendenceIsDimension":
            data = data.replace(b"haveI ", b"have ")
        yield "Unification." + mod, data


def replay(repo, nine_fourths, linked=False):
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        env = script_env(repo, root)
        for mod in UPSTREAM:
            path = mod.replace(".", "/") + ".lean"
            build(root, env, mod, git(repo, "show", REV + ":lean/" + path))
        n = sum(build(root, env, mod, data) for mod, data in clocks(nine_fourths))
        n += sum(build(root, env, mod, (HERE / (mod + ".lean")).read_bytes())
                for mod in ("PrimeJoins", "ClockFields", "GaussianReadout", "ZeroResponse"))
        if n != 28:
            raise RuntimeError(f"Expected 28 named reports, got {n}")
        print(f"Passed {len(UPSTREAM)} upstream modules and {n} axiom reports. "
              "Transcendence and RH inputs are parameters.", flush=True)
        if linked:
            lib = repo / "lean/.lake/build/lib/lean"
            endpoint = lib / "OAI/NumberTheory/Transcendence/Proofs/ExponentialAndLogarithmIndependence.olean"
            erh = lib / "OAI/NumberTheory/ExtendedRiemannHypothesis/Main.olean"
            if not (endpoint.is_file() and erh.is_file()):
                raise ValueError("Linked mode needs full upstream objects for both proof families")
            # Use the full upstream OAI tree here, keeping the local bridges available.
            env["LEAN_PATH"] = str(lib) + os.pathsep + env["LEAN_PATH"]
            build(root, env, "Linked", LINK.encode())
            print("Linked theorem checked against prebuilt upstream solution objects.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repo", type=Path, help="pinned openai/math checkout with compiled Mathlib")
    parser.add_argument("--nine-fourths", type=Path, default=HERE.parents[1],
                        help="nine-fourths checkout containing the pinned Lean clock sources")
    parser.add_argument("--linked", action="store_true", help="also use the full upstream proof build")
    args = parser.parse_args()
    replay(args.repo.resolve(), args.nine_fourths.resolve(), args.linked)
