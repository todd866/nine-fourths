#!/usr/bin/env python3
"""Free side-channel capacity and the robustness frontier of a genetic code.

A genetic code is a readout `obs : codon -> amino acid`. Single-base substitution
makes the sense codons a graph; a substitution inside a fibre of `obs` is silent.
A second code carried on the same codons -- any signal in synonymous choice -- spends
that silence, except where it is constant on the connected components of the fibres.
`Unification.CodeFibreCost.zeroCost_iff_constant_on_components` proves that is
exactly the condition, so a code's free capacity is

    prod over amino acids of (number of connected components of its codon class),

measured here in bits. This script computes that, and the exact Pareto frontier
between retained silent substitutions and capacity used, for any NCBI translation
table.

    python3 tools/conjectures/code_frontier.py             # standard code, full report
    python3 tools/conjectures/code_frontier.py --all       # every NCBI table
    python3 tools/conjectures/code_frontier.py --table 2    # one table by id

Input is NCBI's own table file, cached outside the repository (default
~/.local/state/conjectures/gc.prt, override with CONJECTURES_STATE). With
--offline the cache is required; otherwise it is fetched once from
https://ftp.ncbi.nlm.nih.gov/entrez/misc/data/gc.prt

Codon-family connectivity and its evolutionary consequences are studied
independently by Clayworth and Kornilov, doi 10.64898/2026.04.25.720843, who show
that natural reassignments are depleted for family-topology-breaking moves. This
script measures the conjugate quantity: the capacity that the same topology makes
available for free. See docs/CONJECTURES.md.
"""
from __future__ import annotations

import argparse
import functools
import itertools
import math
import os
import re
import sys
import urllib.request
from collections import defaultdict
from pathlib import Path

STATE = Path(os.environ.get("CONJECTURES_STATE", Path.home() / ".local/state/conjectures"))
GC_URL = "https://ftp.ncbi.nlm.nih.gov/entrez/misc/data/gc.prt"
BASES = "TCAG"  # NCBI's gc.prt column order


def load_tables(offline: bool = False) -> dict[int, tuple[str, dict[str, str]]]:
    """Parse gc.prt into {id: (name, {codon: aa})}, with '*' for stop."""
    path = STATE / "gc.prt"
    if not path.exists():
        if offline:
            print(f"no {path}; run once without --offline", file=sys.stderr)
            sys.exit(1)
        STATE.mkdir(parents=True, exist_ok=True)
        with urllib.request.urlopen(GC_URL, timeout=60) as r:
            path.write_bytes(r.read())
    text = path.read_text()
    # Codons are listed in a fixed order: base1 slowest, base3 fastest, over TCAG.
    order = [b1 + b2 + b3 for b1 in BASES for b2 in BASES for b3 in BASES]
    tables: dict[int, tuple[str, dict[str, str]]] = {}
    for block in text.split("{")[1:]:
        mid = re.search(r"\bid\s+(\d+)", block)
        mname = re.search(r'name\s+"([^"]+)"', block, re.S)
        mncbi = re.search(r'ncbieaa\s+"([^"]+)"', block, re.S)
        if not (mid and mncbi):
            continue
        aas = re.sub(r"\s+", "", mncbi.group(1))
        if len(aas) != 64:
            continue
        name = re.sub(r"\s+", " ", mname.group(1)).strip() if mname else f"table {mid.group(1)}"
        tables[int(mid.group(1))] = (name, dict(zip(order, aas)))
    return tables


def ham1(a: str, b: str) -> bool:
    return sum(x != y for x, y in zip(a, b)) == 1


def components(codons: list[str]) -> list[list[str]]:
    """Connected components of a codon set under single-base substitution."""
    rest, out = set(codons), []
    while rest:
        seed = rest.pop()
        comp, stack = {seed}, [seed]
        while stack:
            x = stack.pop()
            for y in list(rest):
                if ham1(x, y):
                    rest.discard(y)
                    comp.add(y)
                    stack.append(y)
        out.append(sorted(comp))
    return out


def set_partitions(items: list[str]):
    if not items:
        yield []
        return
    first, rest = items[0], items[1:]
    for p in set_partitions(rest):
        for i in range(len(p)):
            yield p[:i] + [[first] + p[i]] + p[i + 1:]
        yield [[first]] + p


def analyse(code: dict[str, str]) -> dict:
    sense = [c for c in code if code[c] != "*"]
    fibres: dict[str, list[str]] = defaultdict(list)
    for c in sense:
        fibres[code[c]].append(c)
    silent_edges = {
        aa: [(a, b) for a, b in itertools.combinations(cs, 2) if ham1(a, b)]
        for aa, cs in fibres.items()
    }
    comps = {aa: components(cs) for aa, cs in fibres.items()}
    free_bits = sum(math.log2(len(v)) for v in comps.values())
    total_silent = sum(len(v) for v in silent_edges.values())

    # Per-fibre frontier: for each number of parts m, the most silent edges any
    # partition into m parts can keep.
    frontier: dict[str, list[tuple[int, int]]] = {}
    for aa, cs in fibres.items():
        E = silent_edges[aa]
        best: dict[int, int] = defaultdict(int)
        for p in set_partitions(sorted(cs)):
            blk = {c: i for i, b in enumerate(p) for c in b}
            best[len(p)] = max(best[len(p)], sum(1 for a, b in E if blk[a] == blk[b]))
        frontier[aa] = sorted(best.items())
    return {
        "sense": len(sense), "fibres": fibres, "comps": comps,
        "silent_edges": silent_edges, "total_silent": total_silent,
        "free_bits": free_bits, "frontier": frontier,
        "disconnected": {aa: v for aa, v in comps.items() if len(v) > 1},
    }


def pareto(frontier: dict[str, list[tuple[int, int]]], scale: int = 1000):
    aas = sorted(frontier)

    @functools.lru_cache(maxsize=None)
    def best(i: int, need: int) -> int:
        if i == len(aas):
            return 0 if need <= 0 else -(10 ** 9)
        return max(mono + best(i + 1, need - round(math.log2(m) * scale))
                   for m, mono in frontier[aas[i]])

    return lambda bits: best(0, round(bits * scale))


def census(code: dict[str, str]) -> dict[str, int]:
    """Every single-base change from a sense codon, by what it does to the readout."""
    out = {"total": 0, "synonymous": 0, "nonsense": 0, "missense": 0}
    for c, aa in code.items():
        if aa == "*":
            continue
        for i in range(3):
            for b in BASES:
                if b == c[i]:
                    continue
                out["total"] += 1
                d = code[c[:i] + b + c[i + 1:]]
                out["nonsense" if d == "*" else
                    "synonymous" if d == aa else "missense"] += 1
    return out


def report(tid: int, name: str, code: dict[str, str], verbose: bool) -> None:
    a = analyse(code)
    print(f"\n=== table {tid}: {name}")
    print(f"  sense codons {a['sense']}, amino acids {len(a['fibres'])}, "
          f"silent single-base substitutions {a['total_silent']}")
    if a["disconnected"]:
        for aa, cs in sorted(a["disconnected"].items()):
            print(f"  DISCONNECTED class {aa}: {' | '.join('.'.join(c) for c in cs)}")
    else:
        print("  every synonymous class is connected")
    print(f"  free capacity {a['free_bits']:.2f} bits "
          f"(product of component counts = {round(2 ** a['free_bits'])})")
    if verbose:
        n = census(code)
        print("  single-base changes from a sense codon: {total}; synonymous {synonymous}"
              " ({sp:.1f}%), nonsense {nonsense} ({np:.1f}%), missense {missense}"
              " ({mp:.1f}%)".format(
                  sp=100 * n["synonymous"] / n["total"],
                  np=100 * n["nonsense"] / n["total"],
                  mp=100 * n["missense"] / n["total"], **n))
        f = pareto(a["frontier"])
        maxcap = sum(math.log2(max(m for m, _ in v)) for v in a["frontier"].values())
        print(f"  total capacity if the fibre is spent in full: {maxcap:.2f} bits")

        print("\n  the price of the first bit out of each amino acid, cheapest first")
        rows = []
        for aa, fr in a["frontier"].items():
            d = dict(fr)
            e = len(a["silent_edges"][aa])
            full = math.log2(max(d))
            rows.append((e - d[2] if 2 in d else None, aa, len(a["fibres"][aa]), e, full))
        for cost, aa, ncod, e, full in sorted(rows, key=lambda r: (r[0] is None, r[0], r[1])):
            price = "n/a" if cost is None else f"{cost} silent change(s)"
            print(f"   {aa}  codons {ncod}  silent {e}  holds {full:.2f} bits  "
                  f"first bit costs {price}")

        print("\n   bits used   silent kept        retained")
        for C in [0, 1, 2, 4, 8, 12, 16, 20, 24, 28]:
            if C > maxcap:
                break
            r = f(C)
            print(f"   {C:>6.1f}      {r:>4d} / {a['total_silent']:<4d}      "
                  f"{100 * r / a['total_silent']:5.1f}%")


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--all", action="store_true")
    ap.add_argument("--table", type=int, default=1)
    ap.add_argument("--offline", action="store_true")
    args = ap.parse_args()
    tables = load_tables(args.offline)
    if not tables:
        print("no tables parsed", file=sys.stderr)
        return 1
    if args.all:
        std = tables[1][1]
        rows = []
        for tid in sorted(tables):
            name, code = tables[tid]
            a = analyse(code)
            rows.append((tid, name, a, code))
            dis = ", ".join(sorted(a["disconnected"])) or "-"
            print(f"{tid:>3}  free {a['free_bits']:>4.2f} bits  "
                  f"silent {a['total_silent']:>3}  disconnected: {dis:<12}  {name[:46]}")
        silent = [a["total_silent"] for _, _, a, _ in rows]
        free = [a["free_bits"] for _, _, a, _ in rows]
        print(f"\n{len(rows)} tables. Silent substitutions range {min(silent)}-{max(silent)}; "
              f"free capacity ranges {min(free):.2f}-{max(free):.2f} bits, and is exactly "
              f"one bit in {sum(1 for f in free if f == 1.0)} of them.")
        print("Above one bit, with the reassignments that produced it:")
        for tid, name, a, code in rows:
            if a["free_bits"] <= 1.0:
                continue
            diffs = ", ".join(f"{c} {std[c]}->{code[c]}"
                              for c in sorted(std) if std[c] != code[c])
            print(f"  {tid:>3} {name[:40]}: {diffs}")
            for aa, cs in sorted(a["disconnected"].items()):
                print(f"       {aa} = " + " | ".join(".".join(c) for c in cs))
        return 0
    name, code = tables[args.table]
    report(args.table, name, code, verbose=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
