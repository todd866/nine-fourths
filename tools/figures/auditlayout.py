#!/usr/bin/env python3
"""Run a guide's figure script and audit every figure as it is saved.

`figcheck.py` reads finished PDFs, where a collision is invisible: two labels
on top of one another are just two legal strings. The audit in
`guides/scripts/ninefourths_style.py` sees the figure while it is still a
matplotlib object, but only `guides/blackholes/make_figures.py` calls it.

Rather than edit every guide's script, this runs each one with
`Figure.savefig` wrapped: audit the figure, then write it to a scratch
directory instead of the repository, so a check never rewrites a tracked
figure. Animation writing is stubbed out; this is about stills.

    python3 tools/figures/auditlayout.py                 # every guide
    python3 tools/figures/auditlayout.py guides/metatime # one of them

Needs matplotlib, so run it the way the figure scripts are run:

    uv run --no-project --with matplotlib --with scipy --with pillow \
        python3 tools/figures/auditlayout.py
"""
from __future__ import annotations

import argparse
import os
import runpy
import subprocess
import sys
import tempfile
import traceback
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]


def scripts_under(targets: list[str]) -> list[Path]:
    found: list[Path] = []
    for target in targets:
        path = (ROOT / target) if not Path(target).is_absolute() else Path(target)
        if path.is_file():
            found.append(path)
        else:
            found.extend(sorted(path.glob("make*.py")))
    return found


def audit_script(script: Path, out_dir: Path) -> list[str]:
    """Run `script` with every savefig audited. Returns the problems found."""
    # A figure script expects to be run from its own directory, so both its
    # own folder and the shared style module have to be importable.
    for extra in (str(script.parent), str(ROOT / "guides" / "scripts")):
        if extra not in sys.path:
            sys.path.insert(0, extra)
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.animation
    import matplotlib.pyplot as plt
    from ninefourths_style import audit

    problems: list[str] = []
    seen: set[int] = set()
    original = matplotlib.figure.Figure.savefig

    def redirected(fname):
        """Send a write inside the repository to the scratch directory.

        Anything else -- a buffer an animation writer hands us, a scratch file
        the script made itself and reads back -- is left exactly alone. Both
        were broken by redirecting everything: the writer got a path where it
        wanted a buffer, and the script looked for its own stills where it had
        put them and found that we had moved them.
        """
        if not isinstance(fname, (str, os.PathLike)):
            return fname
        path = Path(str(fname))
        try:
            inside = path.resolve().is_relative_to(ROOT)
        except OSError:
            inside = False
        return (out_dir / path.name) if inside else fname

    def savefig(self, fname, *args, **kwargs):
        stem = Path(str(fname)).stem if isinstance(fname, (str, os.PathLike)) else "figure"
        if id(self) not in seen:          # a figure is often saved twice, pdf and png
            seen.add(id(self))
            tight = kwargs.get("bbox_inches") == "tight"
            problems.extend(f"{script.parent.name}/{stem}: {p}"
                            for p in audit(self, f"{script.parent.name}/{stem}",
                                           tight=tight))
        return original(self, redirected(fname), *args, **kwargs)

    matplotlib.figure.Figure.savefig = savefig
    matplotlib.animation.Animation.save = lambda *a, **k: None
    # Some scripts build their animation frame by frame with Pillow, which the
    # stub above does not cover. Send those writes to the scratch directory too,
    # so auditing a guide never rewrites a tracked figure.
    import PIL.Image
    pil_save = PIL.Image.Image.save

    def image_save(self, fp, *a, **k):
        return pil_save(self, redirected(fp), *a, **k)

    PIL.Image.Image.save = image_save
    here = Path.cwd()
    try:
        os.chdir(script.parent)
        sys.argv = [str(script)]
        runpy.run_path(str(script), run_name="__main__")
    except SystemExit:
        pass
    except Exception:
        problems.append(f"{script.parent.name}/{script.name}: script failed")
        traceback.print_exc()
    finally:
        os.chdir(here)
        matplotlib.figure.Figure.savefig = original
        plt.close("all")
    return problems


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("targets", nargs="*", default=["guides"],
                        help="guide directories or scripts (default: every guide)")
    parser.add_argument("--one", help=argparse.SUPPRESS)
    parser.add_argument("--out", help=argparse.SUPPRESS)
    args = parser.parse_args()

    # The child: one script, in a process of its own.
    if args.one:
        found = audit_script(Path(args.one), Path(args.out))
        for problem in found:
            print(f"PROBLEM {problem}")
        return 1 if found else 0

    targets = args.targets or ["guides"]
    if targets == ["guides"]:
        targets = [str(p) for p in sorted((ROOT / "guides").iterdir())
                   if p.is_dir() and p.name != "scripts"]

    scripts = scripts_under(targets)
    if not scripts:
        print("no figure scripts found", file=sys.stderr)
        return 2

    # A figure script sets rcParams globally and does not put them back, so
    # running two in one process measures the second one's text in the first
    # one's font. Each script gets its own process. (Found the hard way: a
    # guide reported an overlap in the batch that it does not report alone.)
    problems: list[str] = []
    with tempfile.TemporaryDirectory(prefix="auditlayout-") as tmp:
        for script in scripts:
            print(f"== {script.relative_to(ROOT)}", flush=True)
            result = subprocess.run(
                [sys.executable, __file__, "--one", str(script), "--out", tmp],
                capture_output=True, text=True)
            sys.stdout.write(result.stdout)
            sys.stderr.write(result.stderr)
            problems.extend(line[len("PROBLEM "):]
                            for line in result.stdout.splitlines()
                            if line.startswith("PROBLEM "))

    if problems:
        print()
        for problem in problems:
            print(f"  {problem}")
        print(f"\n{len(problems)} layout problem(s)")
        return 1
    print(f"\nOK: no layout problems in {len(scripts)} figure script(s)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
