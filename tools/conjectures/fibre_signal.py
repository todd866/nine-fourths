#!/usr/bin/env python3
"""Does a genetic code's free bit carry more signal than its paid bits?

`code_frontier.py` prices every one-bit side channel a genetic code offers: the
serine `AGY` | `UCN` boundary costs no silent substitution, every other one-bit
choice costs at least one. If the fibre of translation really carries second codes,
the free boundary should carry more of them per bit than the paid ones.

This measures that, on real coding sequence, with the control the theory says has
power: the **within-gene synonymous shuffle**, which holds the protein and the
gene's entire codon composition fixed and destroys only position. The statistic is
the lag-one correlation of the one-bit choice along the gene -- how much the choice
clusters -- reported as the excess over that shuffle, which is comparable across
choices with different base rates and different numbers of sites.

Serine supplies its own control. `S block` is the free bit; `S within AGY` and
`S within UCN` are paid bits in the same amino acid, the same genes, and the same
tRNA pool, so a difference between them cannot be gene-level codon bias.
`S block, Y only` restricts to `AGY` against `UCY`, which matches G+C at all three
positions, so it cannot be local base composition either.

    python3 tools/conjectures/fibre_signal.py CDS.fna.gz [CDS.fna.gz ...]
    python3 tools/conjectures/fibre_signal.py --lags 12 CDS.fna.gz

Takes NCBI `*_cds_from_genomic.fna(.gz)` files, or any FASTA of coding sequences.
It downloads nothing: genomes stay outside the repository. Standard-code classes
only, which also covers the bacterial table, since table 11 differs from table 1
in no sense codon.

A positive result here says the free boundary carries position-dependent structure
that the paid boundaries do not. It does not say what that structure is: a DNA-level
second code and a translational one would both show it, and the serine blocks are
read by different tRNAs. See docs/CONJECTURES.md.
"""
from __future__ import annotations

import argparse
import gzip
import random
import statistics as st
import sys

STOPS = {"TAA", "TAG", "TGA"}

#: name -> (codon -> 0/1, silent substitutions that carrying this bit costs)
CLASSES: dict[str, tuple[dict[str, int], int]] = {
    "S block AGY|UCN": ({"AGC": 1, "AGT": 1,
                         "TCA": 0, "TCC": 0, "TCG": 0, "TCT": 0}, 0),
    "S block, Y only": ({"AGC": 1, "AGT": 1, "TCC": 0, "TCT": 0}, 0),
    "S within AGY": ({"AGC": 1, "AGT": 0}, 1),
    "S within UCN": ({"TCC": 1, "TCT": 0}, 1),
    "L block UUR|CUN": ({"TTA": 1, "TTG": 1,
                         "CTA": 0, "CTC": 0, "CTG": 0, "CTT": 0}, 2),
    "R block AGR|CGN": ({"AGA": 1, "AGG": 1,
                         "CGA": 0, "CGC": 0, "CGG": 0, "CGT": 0}, 2),
    "I block AUA|AUY": ({"ATA": 1, "ATC": 0, "ATT": 0}, 2),
}
for _aa, (_one, _zero) in {
    "C": ("TGC", "TGT"), "D": ("GAC", "GAT"), "E": ("GAA", "GAG"),
    "F": ("TTC", "TTT"), "H": ("CAC", "CAT"), "K": ("AAA", "AAG"),
    "N": ("AAC", "AAT"), "Q": ("CAA", "CAG"), "Y": ("TAC", "TAT"),
}.items():
    CLASSES[f"{_aa} two-codon"] = ({_one: 1, _zero: 0}, 1)


def sequences(path: str):
    op = gzip.open if path.endswith(".gz") else open
    seq: list[str] = []
    with op(path, "rt") as fh:
        for line in fh:
            if line.startswith(">"):
                if seq:
                    yield "".join(seq).upper()
                seq = []
            else:
                seq.append(line.strip())
    if seq:
        yield "".join(seq).upper()


def codons(g: str) -> list[str] | None:
    """The sense codons of a clean coding sequence, or None if it is not one."""
    if len(g) < 90 or len(g) % 3 or set(g) - set("ACGT"):
        return None
    cs = [g[i:i + 3] for i in range(0, len(g), 3)]
    if cs[-1] not in STOPS:
        return None
    cs = cs[:-1]
    return None if any(c in STOPS for c in cs) else cs


def lag_corr(tracks: list[list[int]], lag: int = 1,
             pos: list[list[int]] | None = None, min_gap: int = 1) -> tuple[float, int]:
    """Pooled correlation of the 0/1 choice with itself `lag` sites later.

    With `pos` and `min_gap`, a pair counts only when the two sites are at least
    `min_gap` residues apart in the protein, which drops neighbouring residues of
    the same kind and with them any contribution from low-complexity runs.
    """
    n = sxy = sx = sy = 0
    for gi, v in enumerate(tracks):
        for i in range(len(v) - lag):
            if pos is not None and pos[gi][i + lag] - pos[gi][i] < min_gap:
                continue
            n += 1
            sxy += v[i] * v[i + lag]
            sx += v[i]
            sy += v[i + lag]
    if not n:
        return 0.0, 0
    mx, my = sx / n, sy / n
    den = (mx * (1 - mx) * my * (1 - my)) ** 0.5
    return ((sxy / n - mx * my) / den if den else 0.0), n


def shuffled(tracks: list[list[int]], rng: random.Random) -> list[list[int]]:
    out = []
    for v in tracks:
        w = v[:]
        rng.shuffle(w)
        out.append(w)
    return out


def collect(path: str):
    """Per class, the ordered 0/1 choices of each gene and the residue positions."""
    tracks: dict[str, list[list[int]]] = {k: [] for k in CLASSES}
    where: dict[str, list[list[int]]] = {k: [] for k in CLASSES}
    total = kept = 0
    for g in sequences(path):
        total += 1
        cs = codons(g)
        if cs is None:
            continue
        kept += 1
        for k, (m, _) in CLASSES.items():
            v = [m[c] for c in cs if c in m]
            if len(v) >= 2:
                tracks[k].append(v)
                where[k].append([i for i, c in enumerate(cs) if c in m])
    return tracks, where, kept, total


def run(path: str, perms: int, lags: int, seed: int, min_gap: int) -> None:
    rng = random.Random(seed)
    tracks, where, kept, total = collect(path)
    print(f"\n=== {path.split('/')[-1]}: {kept} of {total} coding sequences used")
    if min_gap > 1:
        print(f"    pairs counted only when the two residues are {min_gap} or more "
              "apart, so runs of the same residue contribute nothing")
    print(f"{'choice':<18} {'cost':>4} {'sites':>8} {'p(1)':>6} {'r':>8} "
          f"{'shuffled':>9} {'excess':>8} {'z':>7}")
    rows = []
    for k, (_m, cost) in CLASSES.items():
        tr = tracks[k]
        n = sum(len(v) for v in tr)
        if n < 2:
            continue
        r, npair = lag_corr(tr, 1, where[k], min_gap)
        if npair < 2:
            continue
        null = [lag_corr(shuffled(tr, rng), 1, where[k], min_gap)[0]
                for _ in range(perms)]
        mu, sd = st.fmean(null), st.pstdev(null)
        excess = r - mu
        z = excess / sd if sd else float("nan")
        p1 = sum(sum(v) for v in tr) / n
        rows.append((excess, k, cost, z))
        print(f"{k:<18} {cost:>4} {n:>8} {p1:>6.3f} {r:>8.4f} {mu:>9.4f} "
              f"{excess:>8.4f} {z:>7.1f}")
    print("\n  ranked by excess clustering over the within-gene synonymous shuffle:")
    for excess, k, cost, z in sorted(rows, reverse=True):
        print(f"   {excess:>8.4f}  z {z:>6.1f}  cost {cost}  {k}")
    if lags > 1:
        print(f"\n  excess correlation by lag (sites of the same class apart):")
        print("   " + "choice".ljust(18) + "".join(f"{i:>8}" for i in range(1, lags + 1)))
        for k in ("S block AGY|UCN", "S within AGY", "S within UCN", "N two-codon"):
            tr = tracks[k]
            cells = []
            for lag in range(1, lags + 1):
                r, _ = lag_corr(tr, lag, where[k], min_gap)
                mu = st.fmean(lag_corr(shuffled(tr, rng), lag, where[k], min_gap)[0]
                              for _ in range(max(20, perms // 5)))
                cells.append(f"{r - mu:>8.4f}")
            print("   " + k.ljust(18) + "".join(cells))


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("cds", nargs="+", help="FASTA of coding sequences, .gz allowed")
    ap.add_argument("--perms", type=int, default=200)
    ap.add_argument("--lags", type=int, default=1, help="also print a lag profile")
    ap.add_argument("--seed", type=int, default=11)
    ap.add_argument("--min-gap", type=int, default=1,
                    help="ignore pairs of residues closer than this, to rule out "
                         "low-complexity runs (1 keeps every pair)")
    args = ap.parse_args()
    for path in args.cds:
        run(path, args.perms, args.lags, args.seed, args.min_gap)
    return 0


if __name__ == "__main__":
    sys.exit(main())
