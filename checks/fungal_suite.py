"""Replay every fungal comparison offline and check CellBio import coverage."""
import argparse
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
LEAN = HERE.parent / "lean" / "mathlib"
ROOT = "Unification.CellBio"
PREFIX = ROOT + ".Fungi."


def coverage():
    files = (LEAN / "Unification/CellBio/Fungi").glob("*.lean")
    expected = {PREFIX + path.stem for path in files}
    pending, seen = [ROOT], set()
    while pending:
        name = pending.pop()
        if name in seen:
            continue
        seen.add(name)
        source = LEAN.joinpath(*name.split(".")).with_suffix(".lean").read_text()
        pending.extend(m for m in re.findall(r"^import\s+(\S+)", source, re.M)
                       if m.startswith(PREFIX))
    if not expected or expected - seen:
        raise RuntimeError(f"Check fungal imports in CellBio: {sorted(expected - seen)}")
    print(len(expected), "fungal modules reachable through the CellBio fungal imports")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("workbook", type=Path, help="Figure 1 source data (.xlsx)")
    parser.add_argument("phases", type=Path, help="folder with the three Figure 4 MAT files")
    args = parser.parse_args()
    if not args.workbook.is_file() or not args.phases.is_dir():
        parser.error("Supply the source workbook and the phase directory for offline use")
    coverage()
    scripts = sorted(HERE.glob("verify_fungal_*.py"))
    if not scripts:
        raise RuntimeError("No checks found")
    for script in scripts:
        case = script.stem.removeprefix("verify_fungal_")
        inputs = []
        if case in {"contrast", "yields"}:
            inputs = [args.workbook]
        elif case in {"harmonics", "forecast", "turnover"}:
            inputs = [args.phases]
        print(f"Running {script.name}", flush=True)
        subprocess.run([sys.executable, "-B", script, *inputs], check=True)
    print(len(scripts), "fungal checks passed")


if __name__ == "__main__":
    main()
