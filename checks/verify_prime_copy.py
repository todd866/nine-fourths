"""Check the geometry of an extra oscillator site, independently of any tensor rate."""

from cmath import exp
from itertools import combinations
from math import isclose, log, pi, sin


import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess

REVISION = "0a7d702ba75db81ba09de7600adeefcd637588c1"
INPUTS = "ec512aae2f434ddafce8e570e69147f05395b42565fd2cc4b4cecba261c0d509"
SNIPPETS = "82fef463ff70a122ea34f307af0091f6d26d3901fa7cbc20016a09e77b08e306"
NAMES = ("CopyChords", "CopyWindow", "CopyRate")
GUIDE = Path(__file__).resolve().parents[1] / "docs" / "PRIME_COPY_GEOMETRY.md"
LAKE = b'''name = "placement"
defaultTargets = ["CopyRate"]
[[require]]
name = "mathlib"
git = "https://github.com/leanprover-community/mathlib4.git"
rev = "d13f23b723b8a846827a245b89c10fc7d3f11612"
[[lean_lib]]
name = "OAI"
[[lean_lib]]
name = "CopyRate"
roots = ["CopyChords", "CopyWindow", "CopyRate"]
'''


def digest(files):
    hashes = {name: sha256(data).hexdigest() for name, data in files.items()}
    return sha256(json.dumps(hashes, sort_keys=True).encode()).hexdigest()


def snippets(guide):
    blocks = re.findall(r"^### (Copy\w+\.lean)\n\n```lean\n(.*?)^```$", guide, re.S | re.M)
    files = {name: code.encode() for name, code in blocks}
    if [name for name, _ in blocks] != [name + ".lean" for name in NAMES] or digest(files) != SNIPPETS:
        raise ValueError("The Lean blocks differ from the checked sources")
    return files


def project(repo, files):
    """Read immutable Git blobs. The aggregate check pins the exact import closure."""
    def get(path):
        return subprocess.check_output(["git", "-C", str(repo), "show", REVISION + ":lean/" + path])

    def visit(data):
        code = re.sub(r"--[^\n]*", "", data.decode())
        while re.search(r"/-(?:(?!/-|-/).)*-/", code, re.S):
            code = re.sub(r"/-(?:(?!/-|-/).)*-/", " ", code, flags=re.S)
        for line in re.findall(r"^\s*(?:public\s+)?(?:meta\s+)?import\s+([^\n]+)", code, re.M):
            for mod in line.split():
                if re.fullmatch(r"OAI(?:\.\w+)+", mod):
                    path = mod.replace(".", "/") + ".lean"
                    if path not in result:
                        result[path] = get(path)
                        visit(result[path])

    result = files.copy()
    for data in files.values():
        visit(data)
    manifest = json.loads(get("lake-manifest.json"))
    packages = {"mathlib", "batteries", "Qq", "aesop", "proofwidgets", "importGraph",
                "LeanSearchClient", "plausible", "Cli"}
    manifest["packages"] = [p for p in manifest["packages"] if p["name"] in packages]
    manifest["name"] = "placement"
    result.update({"lake-manifest.json": json.dumps(manifest).encode(),
                   "lean-toolchain": get("lean-toolchain"), "lakefile.toml": LAKE})
    if digest(result) != INPUTS:
        raise ValueError("The project differs from the verified build inputs")
    return result


def prepare(repo, dest, files):
    inputs = project(repo, files)
    dest.mkdir(exist_ok=False)
    for name, data in inputs.items():
        target = dest / name
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(data)
    print(len(inputs), "pinned inputs prepared in", dest)


def excess(u, v, w, t):
    """Half the triangle perimeter minus the distance between the original sites."""
    a, b, c = (exp(1j * t * z) for z in (u, v, w))
    return (abs(a - b) + abs(b - c) - abs(a - c)) / 2


def factored(x, y, t):
    return 4 * sin(x * t / 4) * sin(y * t / 4) * sin((x + y) * t / 4)


def check():
    count = 0
    for labels in combinations((2, 3, 5, 7, 11, 13, 17, 19), 3):
        u, v, w = map(log, labels)
        x, y = v - u, w - v
        period = 2 * pi / (w - u)
        coefficient = x * y * (x + y) / 16
        for j in range(129):
            t = period * j / 128
            delta = excess(u, v, w, t)
            assert isclose(delta, factored(x, y, t), abs_tol=2e-14, rel_tol=1e-12)
            assert isclose(delta, excess(u, v, w, -t), abs_tol=1e-14)
            assert -1e-14 <= delta <= coefficient * t**3 + 2e-14
            count += 1
        small = period / 10000
        assert isclose(factored(x, y, small) / small**3, coefficient, rel_tol=2e-8)
        assert isclose(excess(v, u, w, small) / small, x, rel_tol=2e-7)
        assert excess(u, v, w, period) > 0
        # Beyond the arc, a signed sine need not equal half the chord.
        assert factored(x, y, 1.01 * period) > excess(u, v, w, 1.01 * period)
    assert excess(0, 0, 1, 0.2) == 0
    assert excess(0, 1, 1, 0.2) == 0
    return count


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prepare", nargs=2, type=Path, metavar=("OPENAI_MATH", "NEW_DIRECTORY"),
                        help="write the standalone pinned Lean project into a new directory")
    args = parser.parse_args()
    files = snippets(GUIDE.read_text(encoding="utf-8"))
    if args.prepare:
        prepare(*args.prepare, files)
    print(check(), "ordered phase triangles checked on their first arcs")
    u, v, w = map(log, (2, 3, 5))
    x, y = v - u, w - v
    print("time   extra width bound    bound / time^3    outer bound    outer bound / time")
    for t in (1, 0.5, 0.25, 0.125, 0.0625):
        delta = factored(x, y, t)
        outer = excess(v, u, w, t)
        print(f"{t:<6} {delta:.10g} {delta / t**3:.10g} {outer:.10g} {outer / t:.10g}")
    print("limiting coefficients", x * y * (x + y) / 16, x)
