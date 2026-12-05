"""Index the declarations audited by the two independently built Lean packages."""

from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
INDEX = ROOT / "graph" / "rh-companions.json"


def main():
    declarations = []
    inputs = {}
    for package, source in (("current", "ZeroModes"), ("bound", "Bound")):
        project = HERE / package
        bridge = HERE / (source + ".lean")
        names = re.findall(r"^#print axioms ([\w.]+)$", bridge.read_text(), re.M)
        if not names or len(names) != len(set(names)):
            sys.exit(f"{bridge.name} needs unique downstream audit names")
        subprocess.run(["lake", "build"], cwd=project, check=True)
        query = f"import Bridges.RH.{source}\n" + "".join(f"#print axioms {name}\n" for name in names)
        result = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=project, input=query,
                                capture_output=True, text=True)
        if result.returncode:
            sys.exit(result.stdout + result.stderr)
        printed = re.findall(r"'([\w.]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
                             result.stdout)
        if [name for name, _ in printed] != names:
            sys.exit(f"Unexpected downstream audit output for {package}: {result.stdout}")
        for name, values in printed:
            axioms = [v.strip() for v in values.split(",") if v.strip()]
            if set(axioms) - {"propext", "Classical.choice", "Quot.sound"}:
                sys.exit(f"{name} has unexpected axioms {axioms}")
            declarations.append({"id": name, "ax": axioms, "package": package})
        # Hash the local imports as well as the pins used for each elaboration.
        files = {project / f for f in ("lakefile.toml", "lake-manifest.json", "lean-toolchain")}
        pending = [bridge]
        while pending:
            path = pending.pop()
            if path in files:
                continue
            files.add(path)
            for module in re.findall(r"^import ([\w.]+)$", path.read_text(), re.M):
                imported = ROOT / (module.replace(".", "/") + ".lean")
                if imported.is_file():
                    pending.append(imported)
        for path in files:
            inputs[str(path.relative_to(ROOT))] = sha256(path.read_bytes()).hexdigest()
    data = {"decls": declarations, "inputs": dict(sorted(inputs.items()))}
    INDEX.write_text(json.dumps(data, indent=2) + "\n")
    print(f"Verified {len(declarations)} companion declarations")


if __name__ == "__main__":
    main()
