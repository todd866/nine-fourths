#!/usr/bin/env python3
"""Do the triples a pairwise model cannot reproduce sit at structural contacts?

`triplet_order.py` finds residue triples whose connected third-order correlation a
fitted pairwise maximum-entropy model cannot account for. That is a statement about
sequence. This asks the structural question it raises, which is the one that decides
whether `Unification.CellBio.Folding.ContactOrder` describes anything real:

* are high-discrepancy triples enriched for structural contacts, and
* are they enriched for the contacts that the same model's **pairwise** score ranks
  badly -- the false negatives the theorem says a pairwise method must have?

Inputs are the three files `triplet_order.py --save` writes, the family alignment
they came from, and a PDB identifier of a family member. Alignment columns are mapped
to residues by aligning the structure's own sequence to the profile of the match
columns, and the mapping is scored by how often the mapped residue is the column's
consensus, which is printed so a bad mapping is visible rather than silent.

    tools/folding/triplet_order.py ... --save ~/.local/state/folding/runs/PF00014
    tools/folding/triplet_structure.py ~/.local/state/folding/PF00014_full.sto.gz \\
        ~/.local/state/folding/runs/PF00014 5PTI

Plain Python, no numpy. Structures are cached outside the repository in their own
directory (`$FOLDING_STATE/pdb`, default `~/.local/state/folding/pdb`) and are read
only through paths given here.

Contacts follow the usual convention of the coupling-analysis literature: C-beta to
C-beta within 8 angstroms (C-alpha for glycine), between residues at least five
apart in sequence. Significance comes from permuting the discrepancy scores across
triples, which keeps the contact map and the triple set fixed and destroys only the
association between them.
"""
from __future__ import annotations

import argparse
import math
import os
import random
import sys
import urllib.request
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from triplet_order import keep_columns, consensus, parse_stockholm  # noqa: E402

STATE = Path(os.environ.get("FOLDING_STATE", Path.home() / ".local/state/folding"))
PDB_DIR = STATE / "pdb"

THREE_TO_ONE = {
    "ALA": "A", "ARG": "R", "ASN": "N", "ASP": "D", "CYS": "C", "GLN": "Q",
    "GLU": "E", "GLY": "G", "HIS": "H", "ILE": "I", "LEU": "L", "LYS": "K",
    "MET": "M", "PHE": "F", "PRO": "P", "SER": "S", "THR": "T", "TRP": "W",
    "TYR": "Y", "VAL": "V", "MSE": "M", "SEC": "U", "PYL": "O",
}
AAS = "ACDEFGHIKLMNPQRSTVWY"
# Robinson and Robinson background amino acid frequencies, normalised here.
BG = {
    "A": .0787, "C": .0157, "D": .0530, "E": .0656, "F": .0400, "G": .0697,
    "H": .0228, "I": .0593, "K": .0595, "L": .0963, "M": .0238, "N": .0414,
    "P": .0471, "Q": .0394, "R": .0527, "S": .0683, "T": .0545, "V": .0672,
    "W": .0118, "Y": .0303,
}


# ------------------------------------------------------------------ structures

def fetch_pdb(pdb_id: str, offline: bool = False) -> Path:
    pdb_id = pdb_id.lower()
    PDB_DIR.mkdir(parents=True, exist_ok=True)
    path = PDB_DIR / f"{pdb_id}.pdb"
    if not path.exists():
        if offline:
            raise SystemExit(f"no cached structure at {path}")
        url = f"https://files.rcsb.org/download/{pdb_id.upper()}.pdb"
        with urllib.request.urlopen(url, timeout=120) as r:
            path.write_bytes(r.read())
    return path


def parse_structure(path: Path, chain: str | None):
    """Per residue of one chain: (residue number, one-letter code, C-beta point).

    The first model only, standard residues only, highest-occupancy altloc.
    """
    best: dict[tuple[str, int, str], dict] = {}
    with open(path) as fh:
        for line in fh:
            if line.startswith("ENDMDL"):
                break
            if not (line.startswith("ATOM") or line.startswith("HETATM")):
                continue
            resname = line[17:20].strip()
            if resname not in THREE_TO_ONE:
                continue
            ch = line[21]
            if chain is not None and ch != chain:
                continue
            atom = line[12:16].strip()
            altloc = line[16]
            if altloc not in (" ", "A"):
                continue
            if atom not in ("CA", "CB"):
                continue
            try:
                key = (ch, int(line[22:26]), line[26])
                xyz = (float(line[30:38]), float(line[38:46]), float(line[46:54]))
            except ValueError:
                continue
            rec = best.setdefault(key, {"name": resname})
            rec[atom] = xyz
    chains: dict[str, list] = {}
    for (ch, num, icode), rec in sorted(best.items(), key=lambda kv: (kv[0][0], kv[0][1],
                                                                     kv[0][2])):
        point = rec.get("CB") or rec.get("CA")
        if point is None:
            continue
        chains.setdefault(ch, []).append((num, THREE_TO_ONE[rec["name"]], point))
    if not chains:
        raise SystemExit(f"no standard residues parsed from {path}")
    pick = chain if chain is not None else max(chains, key=lambda c: len(chains[c]))
    return pick, chains[pick]


def contact_map(residues, cutoff: float, min_sep: int) -> set[tuple[int, int]]:
    out = set()
    for a in range(len(residues)):
        for b in range(a + 1, len(residues)):
            if abs(residues[b][0] - residues[a][0]) < min_sep:
                continue
            pa, pb = residues[a][2], residues[b][2]
            d2 = sum((x - y) ** 2 for x, y in zip(pa, pb))
            if d2 < cutoff * cutoff:
                out.add((a, b))
    return out


# ------------------------------------------------------------------- alignment

def match_columns(raw: list[str], sample: int = 20000) -> list[int]:
    """Columns that Pfam writes as match states: upper case residues and `-` only.

    Decided on the first `sample` sequences, because scanning a few hundred thousand
    of them in Python costs more than it is worth. A column that only some later
    sequence writes in lower case is then missed, which the caller reports and which
    costs at most that column's mapping.
    """
    probe = raw[:sample]
    width = len(raw[0])
    return [c for c in range(width)
            if all(not (s[c].islower() or s[c] == ".") for s in probe)]


def column_profile(seqs: list[str], cols: list[int], pseudo: float = 0.2):
    """Per column, log-odds of each amino acid against the background."""
    out = []
    for c in cols:
        counts = {a: 0 for a in AAS}
        total = 0
        for s in seqs:
            ch = s[c].upper()
            if ch in counts:
                counts[ch] += 1
                total += 1
        row = {}
        for a in AAS:
            f = (counts[a] + pseudo * BG[a] * max(total, 1)) / (total + pseudo * max(total, 1)) \
                if total else BG[a]
            row[a] = math.log2(f / BG[a])
        out.append(row)
    return out


def align_profile(prof, seq: str, gap_open: float = 6.0, gap_extend: float = 0.5):
    """Needleman and Wunsch with affine gaps, profile against sequence.

    Returns a list as long as `prof`: the index into `seq` each column maps to, or
    None where the column is aligned to a gap.
    """
    n, m = len(prof), len(seq)
    neg = -1e9
    M = [[neg] * (m + 1) for _ in range(n + 1)]
    X = [[neg] * (m + 1) for _ in range(n + 1)]   # gap in the sequence
    Y = [[neg] * (m + 1) for _ in range(n + 1)]   # gap in the profile
    pM = [[None] * (m + 1) for _ in range(n + 1)]
    pX = [[None] * (m + 1) for _ in range(n + 1)]
    pY = [[None] * (m + 1) for _ in range(n + 1)]
    M[0][0] = 0.0
    for i in range(1, n + 1):
        X[i][0] = -gap_open - gap_extend * (i - 1)
        pX[i][0] = "X"
    for j in range(1, m + 1):
        Y[0][j] = -gap_open - gap_extend * (j - 1)
        pY[0][j] = "Y"
    for i in range(1, n + 1):
        row = prof[i - 1]
        for j in range(1, m + 1):
            s = row.get(seq[j - 1], -2.0)
            cands = ((M[i - 1][j - 1], "M"), (X[i - 1][j - 1], "X"), (Y[i - 1][j - 1], "Y"))
            best, src = max(cands)
            M[i][j] = best + s
            pM[i][j] = src
            cands = ((M[i - 1][j] - gap_open, "M"), (X[i - 1][j] - gap_extend, "X"),
                     (Y[i - 1][j] - gap_open, "Y"))
            X[i][j], pX[i][j] = max(cands)
            cands = ((M[i][j - 1] - gap_open, "M"), (Y[i][j - 1] - gap_extend, "Y"),
                     (X[i][j - 1] - gap_open, "X"))
            Y[i][j], pY[i][j] = max(cands)
    state = max((M[n][m], "M"), (X[n][m], "X"), (Y[n][m], "Y"))[1]
    i, j = n, m
    mapping: list[int | None] = [None] * n
    back = {"M": pM, "X": pX, "Y": pY}
    while i > 0 or j > 0:
        if state == "M":
            mapping[i - 1] = j - 1
            nxt = back["M"][i][j]
            i, j = i - 1, j - 1
        elif state == "X":
            nxt = back["X"][i][j]
            i -= 1
        else:
            nxt = back["Y"][i][j]
            j -= 1
        if i == 0 and j == 0:
            break
        state = nxt if nxt is not None else ("X" if j == 0 else "Y")
    return mapping


# ------------------------------------------------------------------ statistics

def read_tsv(path: str):
    with open(path) as fh:
        header = fh.readline().rstrip("\n").split("\t")
        for line in fh:
            parts = line.rstrip("\n").split("\t")
            if len(parts) == len(header):
                yield dict(zip(header, parts))


def enrichment(flagged: list[bool], scores: list[float], top: int, draws: int,
               rng: random.Random) -> tuple[float, float, float]:
    """Share of the `top` highest scores that are flagged, the base rate, and a
    permutation p-value from shuffling the scores across items."""
    n = len(scores)
    order = sorted(range(n), key=lambda i: -scores[i])[:top]
    hit = sum(1 for i in order if flagged[i]) / top
    base = sum(flagged) / n
    idx = list(range(n))
    worse = 0
    for _ in range(draws):
        rng.shuffle(idx)
        s = sum(1 for i in idx[:top] if flagged[i]) / top
        if s >= hit:
            worse += 1
    return hit, base, (worse + 1) / (draws + 1)


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("alignment")
    ap.add_argument("prefix", help="the --save prefix triplet_order.py was given")
    ap.add_argument("pdb")
    ap.add_argument("--chain", default=None)
    ap.add_argument("--cutoff", type=float, default=8.0)
    ap.add_argument("--contact-sep", type=int, default=5)
    ap.add_argument("--top", type=int, default=None,
                    help="how many top-scoring items to score; default is the number "
                         "of mapped columns, the usual L")
    ap.add_argument("--draws", type=int, default=5000)
    ap.add_argument("--profile-seqs", type=int, default=4000)
    ap.add_argument("--seed", type=int, default=5)
    ap.add_argument("--show-mapping", action="store_true",
                    help="print each analysed column with the residue it maps to, "
                         "which is the way to see whether the mapping is sound")
    ap.add_argument("--offline", action="store_true")
    args = ap.parse_args()
    rng = random.Random(args.seed)

    _, raw = parse_stockholm(args.alignment, upper=False)
    mcols = match_columns(raw)
    upper = [s.upper() for s in raw]
    kept = [int(r["alignment_column"]) for r in read_tsv(f"{args.prefix}.cols.tsv")]
    cons = [r["consensus"] for r in read_tsv(f"{args.prefix}.cols.tsv")]
    print(f"=== {Path(args.alignment).name}: width {len(raw[0])}, "
          f"{len(mcols)} match columns, {len(kept)} analysed")
    if not set(kept) <= set(mcols):
        print("    warning: some analysed columns are not match columns")

    path = fetch_pdb(args.pdb, args.offline)
    chain, residues = parse_structure(path, args.chain)
    seq = "".join(r[1] for r in residues)
    print(f"    {args.pdb.upper()} chain {chain}: {len(residues)} residues")

    prof = column_profile(upper[:args.profile_seqs], mcols)
    mapping = align_profile(prof, seq)
    col_to_res = {mcols[a]: mapping[a] for a in range(len(mcols)) if mapping[a] is not None}
    idx = {}           # analysed column index -> residue index
    agree = 0
    for a, c in enumerate(kept):
        r = col_to_res.get(c)
        if r is not None:
            idx[a] = r
            if seq[r] == cons[a]:
                agree += 1
    print(f"    mapped {len(idx)} of {len(kept)} analysed columns; the mapped residue "
          f"is the column consensus in {agree} of them "
          f"({100 * agree / max(len(idx), 1):.0f}%)")
    if len(idx) < 0.8 * len(kept) or agree < 0.4 * max(len(idx), 1):
        print("    the mapping is poor; the numbers below are not worth reading")
    if args.show_mapping:
        cells = []
        for a, c in enumerate(kept):
            r = idx.get(a)
            cells.append(f"{a}:{cons[a]}>{residues[r][0]}{seq[r]}" if r is not None
                         else f"{a}:{cons[a]}>-")
        print("    " + " ".join(cells))

    cm = contact_map(residues, args.cutoff, args.contact_sep)
    print(f"    {len(cm)} contacts at {args.cutoff:.0f} angstroms, "
          f"separation {args.contact_sep}+")

    def is_contact(a: int, b: int) -> bool:
        ra, rb = idx.get(a), idx.get(b)
        if ra is None or rb is None:
            return False
        return (min(ra, rb), max(ra, rb)) in cm

    # ---- pairs: the model's own contact score, and the triple discrepancy
    pair_rows = list(read_tsv(f"{args.prefix}.pairs.tsv"))
    apc = {(int(r["i"]), int(r["j"])): float(r["apc_score"]) for r in pair_rows}
    zmax: dict[tuple[int, int], float] = {k: 0.0 for k in apc}
    trips = []
    for r in read_tsv(f"{args.prefix}.triples.tsv"):
        i, j, k, z = int(r["i"]), int(r["j"]), int(r["k"]), abs(float(r["z"]))
        if not (i in idx and j in idx and k in idx):
            continue
        trips.append((i, j, k, z))
        for u, v in ((i, j), (i, k), (j, k)):
            key = (min(u, v), max(u, v))
            if z > zmax.get(key, 0.0):
                zmax[key] = z
    print(f"    {len(trips)} triples have all three columns mapped")
    if not trips:
        return 1

    L = len(idx)
    top = args.top or L

    print("\n  (1) are high-discrepancy triples enriched for contacts?")
    for need in (1, 2, 3):
        flagged = [sum(is_contact(a, b) for a, b in
                       ((t[0], t[1]), (t[0], t[2]), (t[1], t[2]))) >= need
                   for t in trips]
        scores = [t[3] for t in trips]
        hit, base, p = enrichment(flagged, scores, min(top, len(trips)), args.draws, rng)
        print(f"      at least {need} of the 3 pairs in contact: top {min(top, len(trips))} "
              f"triples {hit * 100:5.1f}%, all triples {base * 100:5.1f}%, p = {p:.4f}")

    print("\n  (2) do they mark the contacts the pairwise score ranks badly?")
    pairs = [k for k in apc if k[0] in idx and k[1] in idx]
    apc_order = sorted(pairs, key=lambda k: -apc[k])
    well = set(apc_order[:top])
    contacts = [k for k in pairs if is_contact(*k)]
    missed = [k for k in contacts if k not in well]
    print(f"      {len(contacts)} mapped contacts; the pairwise score's top {top} "
          f"pairs contain {len(contacts) - len(missed)} of them, "
          f"so {len(missed)} are missed")
    if missed:
        flagged = [k in set(missed) for k in pairs]
        scores = [zmax[k] for k in pairs]
        hit, base, p = enrichment(flagged, scores, top, args.draws, rng)
        print(f"      of the top {top} pairs by triple discrepancy, {hit * 100:5.1f}% "
              f"are missed contacts, against {base * 100:5.1f}% of all pairs, "
              f"p = {p:.4f}")
        flagged_any = [k in set(contacts) for k in pairs]
        hit2, base2, p2 = enrichment(flagged_any, scores, top, args.draws, rng)
        print(f"      of the same pairs, {hit2 * 100:5.1f}% are contacts of any kind, "
              f"against {base2 * 100:5.1f}%, p = {p2:.4f}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
