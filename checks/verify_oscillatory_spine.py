"""Check the single Hilbert hydrodynamics entry point and its local import graph."""

import argparse
from graphlib import CycleError, TopologicalSorter
from pathlib import Path
import re


ROOT = "Unification.HilbertHydrodynamics"
SPINE = ROOT + ".OscillatorySpine"


def in_family(name):
    return name == ROOT or name.startswith(ROOT + ".")


def imports(path):
    """Read the project's plain dotted import names, skipping nested Lean comments."""
    text = path.read_text(encoding="utf-8-sig")
    depth = 0
    pending = False
    tokens = (m[0] for m in re.finditer(r"/-|-/|--|[\w.']+|\n|\S", text))
    for token in tokens:
        if depth:
            depth += (token == "/-") - (token == "-/")
        elif token == "/-":
            depth = 1
        elif token == "--":
            # Skip the rest of the line, including any block-comment markers.
            for rest in tokens:
                if rest == "\n":
                    break
        elif token == "\n":
            continue
        elif pending:
            if token != "all":
                if not re.fullmatch(r"[\w']+(?:\.[\w']+)*", token):
                    raise ValueError(f"unsupported import in {path}: {token}")
                yield token
                pending = False
        elif token == "import":
            pending = True
        elif token not in {"module", "prelude", "public", "private", "meta"}:
            return
    if depth or pending:
        raise ValueError(f"unfinished import header in {path}")


def verify(mathlib):
    def source(name):
        return mathlib.joinpath(*name.split(".")).with_suffix(".lean")

    direct = [name for name in imports(source("Unification")) if in_family(name)]
    if direct != [SPINE]:
        raise ValueError(f"expected only {SPINE} once in Unification.lean, got {direct}")
    expected = {ROOT}
    for path in source(ROOT).with_suffix("").rglob("*.lean"):
        expected.add(".".join(path.relative_to(mathlib).with_suffix("").parts))

    graph = {}
    todo = [SPINE]
    while todo:
        name = todo.pop()
        if name in graph:
            continue
        # Follow project imports even when the path leaves and re-enters this family.
        graph[name] = [dep for dep in imports(source(name))
                       if in_family(dep) or source(dep).is_file()]
        todo.extend(graph[name])
    try:
        TopologicalSorter(graph).prepare()
    except CycleError as error:
        raise ValueError("import cycle: " + " -> ".join(error.args[1])) from error
    missing = expected.difference(graph)
    if missing:
        raise ValueError("unreachable from OscillatorySpine: " + ", ".join(sorted(missing)))
    print(f"{SPINE} reaches all {len(expected)} family modules with no local import cycles.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mathlib", nargs="?", type=Path,
                        default=Path(__file__).resolve().parents[1] / "lean" / "mathlib")
    try:
        verify(parser.parse_args().mathlib)
    except (OSError, ValueError) as error:
        parser.error(str(error))
