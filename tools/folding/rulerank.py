#!/usr/bin/env python3
"""Count the rules a native structure imposes, and how many of them are free.

The model is the one in `docs/FOLD_RULES.md`. A chain's modes are its rotatable
backbone bonds: the phases run as `omega t`, and a native contact is a relation
among them. Linearised at the native structure, that relation is one row of the
contact Jacobian -- how the distance between the two residues changes under each
bond rotation:

    d(|x_j - x_i|) / d(theta_k) = u . (a_k x (x_j - x_qk)),  u = (x_j - x_i)/|..|

for each bond `k` lying between `i` and `j` along the chain, and zero otherwise.
Stack one row per contact and the registered cost of the fold is the **rank** of
that matrix: the number of independent dimensions the contacts remove. The
contacts beyond the rank are forced by the others, so by `cost_insert_of_mem`
they register nothing.

Reported per chain:

    contacts   how many native contacts there are
    modes      how many rotatable backbone bonds (phi, psi) there are
    rank       how many registrations the whole set costs
    free       contacts - rank: the contacts the others already force
    depth      registrations that cannot be made at the same moment, because
               their rules share a mode: the longest run of overlapping ones
    local_frac how much of the rank is reachable within eight residues
    reach50/90 the reach, over chain length, at which half and nine tenths of
               the registrations have been made
    co         relative contact order, recomputed here, for comparison

Usage, from the repository root:

    uv run --no-project --with numpy python3 -I tools/folding/rulerank.py \\
        --table <csv> --cache <dir> --out <csv>

The table is any CSV with `PDB Id` and `Chain` columns: it says which chains to
measure, and nothing of it is copied into the output. Structures are downloaded
from RCSB into the cache directory once. Both are untrusted inputs: this script
only reads them.
"""
from __future__ import annotations

import argparse
import csv
import sys
import urllib.request
from pathlib import Path

import numpy as np

BACKBONE = ("N", "CA", "C")


def fetch(pdb_id: str, cache: Path) -> Path:
    """Download a structure once; return where it sits."""
    path = cache / f"{pdb_id.lower()}.pdb"
    if path.exists() and path.stat().st_size > 0:
        return path
    url = f"https://files.rcsb.org/download/{pdb_id.upper()}.pdb"
    with urllib.request.urlopen(url, timeout=60) as response:
        data = response.read()
    path.write_bytes(data)
    return path


def read_chain(path: Path, chain: str):
    """Backbone coordinates of one chain: a list of (resseq, {atom: xyz})."""
    residues: dict[tuple[str, str], dict[str, np.ndarray]] = {}
    order: list[tuple[str, str]] = []
    seen_model = False
    for line in path.read_text(errors="replace").splitlines():
        if line.startswith("ENDMDL"):
            break                      # NMR ensembles: the first model only
        if line.startswith("MODEL"):
            seen_model = True
        if not line.startswith("ATOM"):
            continue
        if line[21] != chain and chain not in ("", " "):
            continue
        altloc = line[16]
        if altloc not in (" ", "A"):
            continue
        name = line[12:16].strip()
        key = (line[22:27].strip(), line[17:20].strip())
        if key not in residues:
            residues[key] = {}
            order.append(key)
        residues[key][name] = np.array(
            [float(line[30:38]), float(line[38:46]), float(line[46:54])])
    del seen_model
    return [(key, residues[key]) for key in order]


def model(path: Path, chain: str, cutoff: float, separation: int):
    """Build the contact Jacobian of one chain. Returns (rows, modes, contacts)."""
    residues = read_chain(path, chain)
    kept = [(key, atoms) for key, atoms in residues
            if all(name in atoms for name in BACKBONE)]
    n = len(kept)
    if n < 10:
        raise ValueError(f"only {n} complete backbone residues")

    ca = np.array([atoms["CA"] for _, atoms in kept])
    heavy = [np.array([xyz for name, xyz in atoms.items() if not name.startswith("H")])
             for _, atoms in kept]

    # The rotatable bonds, in chain order: phi (N->CA) and psi (CA->C) of each
    # residue. Each carries the residue it belongs to, so a contact can tell
    # which bonds lie between its two ends.
    bonds: list[tuple[int, np.ndarray, np.ndarray]] = []
    for index, (_, atoms) in enumerate(kept):
        for tail, head in (("N", "CA"), ("CA", "C")):
            axis = atoms[head] - atoms[tail]
            length = np.linalg.norm(axis)
            if length < 1e-6:
                continue
            bonds.append((index, axis / length, atoms[head]))

    # Native contacts: any pair of residues with heavy atoms within the cutoff,
    # at least `separation` apart along the chain.
    contacts: list[tuple[int, int]] = []
    for i in range(n):
        for j in range(i + separation, n):
            gap = heavy[i][:, None, :] - heavy[j][None, :, :]
            if np.min(np.einsum("abc,abc->ab", gap, gap)) <= cutoff * cutoff:
                contacts.append((i, j))

    rows = np.zeros((len(contacts), len(bonds)))
    for row, (i, j) in enumerate(contacts):
        separation_vector = ca[j] - ca[i]
        distance = np.linalg.norm(separation_vector)
        unit = separation_vector / distance
        for column, (residue, axis, origin) in enumerate(bonds):
            if not (i <= residue <= j):
                continue
            # A rotation about this bond moves the far end only; the near end
            # is upstream of it and does not move.
            rows[row, column] = np.dot(unit, np.cross(axis, ca[j] - origin))
    return rows, len(bonds), contacts, n


def summarise(rows: np.ndarray, modes: int, contacts, n: int, tolerance: float,
              local: int = 8):
    """Walk the contacts in reach order, keeping the ones that register.

    The rank of the *whole* native set saturates -- a folded protein's contacts
    take away every rotatable mode, so the total is a function of length and
    nothing else. What differs between chains is how the registrations are
    arranged, so the walk matters more than the total.

    Contacts are taken in order of their reach along the chain, shortest first,
    which is the order a chain can actually make them in. A contact is kept when
    its rule is independent of the rules already in force (`cost_insert_of_notMem`)
    and dropped when it is not (`cost_insert_of_mem`): the kept ones are a basis,
    and the dropped ones are free.

    Two kept contacts can register at the same moment only if they share no mode.
    Their supports are intervals along the chain, so contacts whose intervals
    overlap have to be ordered one after another. `depth` is the largest number
    of kept contacts whose intervals all cover one bond: the registrations that
    cannot be made at once, whatever else happens in parallel.
    """
    total = len(contacts)
    separations = np.array([j - i for i, j in contacts]) if total else np.zeros(0)
    order = np.argsort(separations, kind="stable")

    basis: list[np.ndarray] = []
    kept: list[tuple[int, int]] = []
    curve: list[tuple[int, int]] = []          # (reach, rank once that reach is done)
    for index in order:
        row = rows[index]
        norm = float(np.linalg.norm(row))
        if norm <= tolerance:
            continue
        residual = row.copy()
        for vector in basis:
            residual -= np.dot(residual, vector) * vector
        if float(np.linalg.norm(residual)) > tolerance * norm:
            basis.append(residual / float(np.linalg.norm(residual)))
            kept.append(contacts[index])
        curve.append((int(separations[index]), len(basis)))

    rank = len(basis)
    span = int(separations.sum()) if total else 0
    co = (span / (total * n)) if total and n else float("nan")

    def rank_within(reach: int) -> int:
        within = [value for sep, value in curve if sep <= reach]
        return max(within) if within else 0

    def reach_for(fraction: float) -> float:
        want = fraction * rank
        for sep, value in curve:
            if value >= want:
                return sep / n
        return float("nan")

    # Known structural predictors, recomputed on the same contacts, so that a
    # new quantity is compared with its rivals and not only with its own foil.
    long_range = int((separations > 12).sum()) if total else 0
    lro = long_range / n if n else float("nan")
    aco = (span / total) if total else float("nan")

    coverage = np.zeros(n + 1, dtype=int)
    for i, j in kept:
        coverage[i:j] += 1
    depth = int(coverage.max()) if rank else 0

    # The same count without the independence test, so that the part of the
    # claim that is specific to this ontology -- that a contact the others
    # already force registers nothing -- can be told apart from plain overlap
    # counting. If `depth_all` does as well, the rank machinery earns nothing.
    coverage_all = np.zeros(n + 1, dtype=int)
    for i, j in contacts:
        coverage_all[i:j] += 1
    depth_all = int(coverage_all.max()) if total else 0

    return {"residues": n, "modes": modes, "contacts": total, "rank": rank,
            "free": total - rank, "co": co,
            "local_frac": (rank_within(local) / rank) if rank else float("nan"),
            "reach50": reach_for(0.5), "reach90": reach_for(0.9),
            "depth": depth, "depth_frac": (depth / rank) if rank else float("nan"),
            "long_range": long_range, "lro": lro, "aco_own": aco,
            "depth_all": depth_all}


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--table", required=True, type=Path)
    parser.add_argument("--cache", required=True, type=Path)
    parser.add_argument("--out", required=True, type=Path)
    parser.add_argument("--cutoff", type=float, default=6.0,
                        help="heavy-atom contact cutoff, angstroms")
    parser.add_argument("--separation", type=int, default=3,
                        help="least separation along the chain for a contact")
    parser.add_argument("--tolerance", type=float, default=1e-8,
                        help="singular values below this count as zero")
    parser.add_argument("--limit", type=int, default=0)
    args = parser.parse_args()

    args.cache.mkdir(parents=True, exist_ok=True)
    with args.table.open(newline="", encoding="utf-8", errors="replace") as handle:
        entries = list(csv.DictReader(handle))
    if args.limit:
        entries = entries[:args.limit]

    results = []
    for entry in entries:
        pdb_id = (entry.get("PDB Id") or "").strip()
        chain = (entry.get("Chain") or "A").strip() or "A"
        if not pdb_id:
            continue
        try:
            path = fetch(pdb_id, args.cache)
            rows, modes, contacts, n = model(path, chain, args.cutoff, args.separation)
            summary = summarise(rows, modes, contacts, n, args.tolerance)
        except Exception as error:                      # a chain we cannot read
            print(f"{pdb_id}{chain}: skipped ({error})", file=sys.stderr)
            continue
        # Only our own measurements of a public structure go in our table. The
        # measured rates stay in whoever published them; `compare.py` joins the
        # two at the moment of use.
        summary.update({"pdb": pdb_id, "chain": chain})
        results.append(summary)
        print(f"{pdb_id}{chain}: {summary['contacts']} contacts, rank {summary['rank']}, "
              f"{summary['free']} free, {summary['modes']} modes, "
              f"local {summary['local_frac']:.2f}, reach50 {summary['reach50']:.3f}, "
              f"depth {summary['depth']}",
              flush=True)

    fields = ["pdb", "chain", "residues", "modes", "contacts", "rank", "free",
              "co", "local_frac", "reach50", "reach90", "depth", "depth_frac",
              "depth_all", "long_range", "lro", "aco_own"]
    with args.out.open("w", newline="", encoding="utf-8") as handle:
        writer = csv.DictWriter(handle, fieldnames=fields)
        writer.writeheader()
        writer.writerows(results)
    print(f"wrote {args.out} ({len(results)} chains)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
