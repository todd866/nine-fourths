#!/usr/bin/env python3
"""Do protein families carry residue coupling above order two?

`Unification.CellBio.Folding.ContactOrder` proves that a contact can hide from every
sequence statistic below its own order: an ensemble in which every pair of residues
is coupled can share all of its one- and two-site frequencies with one in which no
pair is. That is an existence result. Whether real families sit anywhere near it is
an empirical question, and this measures it.

The measurement, for one Pfam alignment:

1. parse the Stockholm alignment, drop gappy columns and gappy sequences;
2. reweight sequences at an identity threshold, the usual correction for the fact
   that an alignment is a phylogeny and not a sample;
2a. by default keep only sequences with no gap at all in the kept columns. An indel
   removes a block of columns at once, so gap structure is higher-order correlated
   by construction; coding a gap as "not the consensus residue" would hand that
   straight to the statistic. `--gap-seq` relaxes this and the first run showed why
   it should not be relaxed: at 0.2 the strongest triples all sat in one
   glutamate-rich variable loop;
3. reduce each column to one bit -- consensus residue or not -- so that a pairwise
   model is an Ising model and third moments are affordable;
4. fit the pairwise maximum-entropy model that reproduces the observed one- and
   two-site statistics, by Boltzmann-machine learning with Gibbs sampling;
5. compare the observed third-order **connected** correlation of every residue
   triple against that model's, which is the whole point: a pairwise model already
   produces apparent three-body correlation through chains of pair couplings, and
   that is the confound a local triplet test cannot control.

The scale for "how much is too much" comes from the model itself. Replicate data
sets of the data's own effective size are drawn from the fitted model, and their
spread around the model's own value is the null. `--control` runs the entire
pipeline on data drawn from the fitted model instead of the real alignment, which
is the test that the machinery reports nothing when there is nothing to report.

    tools/folding/fetch_pfam.sh PF00014            # alignment into the cache
    uv run --no-project --with numpy python3 \\
        tools/folding/triplet_order.py ~/.local/state/folding/PF00014_full.sto.gz

Needs numpy, which is the only thing in this repository that does; everything the
tests cover is plain Python. Alignments are cached outside the repository (default
`~/.local/state/folding`, override with `FOLDING_STATE`).

A positive result says a pairwise model cannot reproduce the triple statistics of a
real family, which is the premise the theorem needs to bite. It does not identify
which triples are contacts, and it does not show that any particular contact
prediction failed for this reason. See docs/BIOLOGY.md.
"""
from __future__ import annotations

import argparse
import gzip
import math
import os
import sys
from pathlib import Path

GAPS = set("-.")
STATE = Path(os.environ.get("FOLDING_STATE", Path.home() / ".local/state/folding"))


# --------------------------------------------------------------------------- IO

def parse_stockholm(path: str, upper: bool = True) -> tuple[list[str], list[str]]:
    """Sequence names and aligned sequences of a Stockholm file, gzipped or not.

    With `upper` false the case is kept, which matters because Pfam writes match
    states in upper case with `-` for a gap and insert states in lower case with
    `.`: that is how `tools/folding/triplet_structure.py` finds the match columns.
    """
    op = gzip.open if str(path).endswith(".gz") else open
    rows: dict[str, list[str]] = {}
    order: list[str] = []
    with op(path, "rt") as fh:
        for line in fh:
            line = line.rstrip("\n")
            if not line or line[0] == "#" or line.startswith("//"):
                continue
            parts = line.split(None, 1)
            if len(parts) != 2:
                continue
            name, seq = parts
            if name not in rows:
                rows[name] = []
                order.append(name)
            rows[name].append(seq.strip())
    joined = ["".join(rows[n]) for n in order]
    return order, [s.upper() for s in joined] if upper else joined


# ------------------------------------------------------------------- filtering

def keep_columns(seqs: list[str], max_gap: float) -> list[int]:
    """Columns whose gap fraction is below `max_gap`."""
    n = len(seqs)
    width = len(seqs[0])
    out = []
    for c in range(width):
        gaps = sum(1 for s in seqs if s[c] in GAPS)
        if gaps / n < max_gap:
            out.append(c)
    return out


def consensus(seqs: list[str], cols: list[int]) -> list[str]:
    """The most common non-gap residue of each kept column."""
    out = []
    for c in cols:
        counts: dict[str, int] = {}
        for s in seqs:
            ch = s[c]
            if ch not in GAPS:
                counts[ch] = counts.get(ch, 0) + 1
        out.append(max(counts, key=lambda k: (counts[k], k)) if counts else "X")
    return out


def interaction_information(p: dict[tuple[int, int, int], float],
                            iters: int = 200, tol: float = 1e-12) -> float:
    """Kullback-Leibler divergence of an eight-cell table from the pairwise model
    that matches its three pair margins, found by iterative proportional fitting.

    This is the *local* three-site test. It is reported for reference only: it
    cannot tell a genuine three-body term from a chain of pair couplings running
    through the rest of the chain, which is why the main statistic compares against
    a model fitted to the whole alignment.
    """
    cells = [(a, b, c) for a in (0, 1) for b in (0, 1) for c in (0, 1)]
    q = {k: 0.125 for k in cells}
    pairs = ((0, 1), (0, 2), (1, 2))
    for _ in range(iters):
        delta = 0.0
        for u, v in pairs:
            margin_p: dict[tuple[int, int], float] = {}
            margin_q: dict[tuple[int, int], float] = {}
            for k in cells:
                key = (k[u], k[v])
                margin_p[key] = margin_p.get(key, 0.0) + p.get(k, 0.0)
                margin_q[key] = margin_q.get(key, 0.0) + q[k]
            for k in cells:
                key = (k[u], k[v])
                if margin_q[key] > 0:
                    new = q[k] * margin_p[key] / margin_q[key]
                    delta = max(delta, abs(new - q[k]))
                    q[k] = new
        if delta < tol:
            break
    total = 0.0
    for k in cells:
        pk = p.get(k, 0.0)
        if pk > 0 and q[k] > 0:
            total += pk * math.log2(pk / q[k])
    return total


# ------------------------------------------------------------ the numpy portion

def require_numpy():
    try:
        import numpy as np
    except ModuleNotFoundError:
        print("this tool needs numpy; run it as\n"
              "  uv run --no-project --with numpy python3 "
              "tools/folding/triplet_order.py ...", file=sys.stderr)
        raise SystemExit(2)
    return np


def sequence_weights(np, codes, threshold: float, chunk: int = 256):
    """1 / (number of sequences within `threshold` identity), the usual reweighting."""
    n, width = codes.shape
    counts = np.zeros(n, dtype=np.int32)
    need = int(math.ceil(threshold * width))
    for start in range(0, n, chunk):
        block = codes[start:start + chunk]
        same = (block[:, None, :] == codes[None, :, :]).sum(axis=2)
        counts[start:start + chunk] = (same >= need).sum(axis=1)
    return 1.0 / np.maximum(counts, 1)


def moments(np, spins, w):
    """Weighted first and second moments of plus-or-minus-one spins."""
    wn = w / w.sum()
    m = wn @ spins
    C = (spins * wn[:, None]).T @ spins
    return m, C


def third_connected(np, spins, w, batch: int = 4096):
    """Connected third-order correlation of every triple, as an L by L by L array."""
    wn = (w / w.sum()).astype(np.float64)
    m, C = moments(np, spins, w)
    L = spins.shape[1]
    T = np.zeros((L, L, L), dtype=np.float64)
    for i in range(L):
        acc = np.zeros((L, L), dtype=np.float64)
        for s in range(0, spins.shape[0], batch):
            sl = spins[s:s + batch]
            ws = wn[s:s + batch] * sl[:, i]
            acc += (sl * ws[:, None]).T @ sl
        T[i] = acc
    out = T.copy()
    out -= C[:, :, None] * m[None, None, :]
    out -= C[:, None, :] * m[None, :, None]
    out -= C[None, :, :] * m[:, None, None]
    out += 2.0 * m[:, None, None] * m[None, :, None] * m[None, None, :]
    return out


def gibbs(np, h, J, chains: int, sweeps: int, rng, state=None, collect: int = 0):
    """Gibbs sampling of an Ising model on plus-or-minus-one spins."""
    L = h.shape[0]
    if state is None:
        state = rng.integers(0, 2, size=(chains, L)).astype(np.float64) * 2 - 1
    kept = []
    for sweep in range(sweeps):
        for i in range(L):
            field = h[i] + state @ J[i]
            p = 1.0 / (1.0 + np.exp(-2.0 * field))
            state[:, i] = np.where(rng.random(chains) < p, 1.0, -1.0)
        if collect and sweep >= sweeps - collect:
            kept.append(state.copy())
    return (state, np.concatenate(kept, axis=0) if kept else state)


def fit_pairwise(np, m_data, C_data, rng, steps: int, chains: int,
                 sweeps: int, lr: float, verbose: bool, tol: float = 0.03):
    """Boltzmann-machine learning of the pairwise model matching the given moments.

    Started from the independent model, not from the mean-field inverse: for a
    nearly singular covariance that inverse has couplings large enough to freeze
    every Gibbs chain, after which no gradient step recovers. Learning rates decay
    and the chains persist between steps, so each gradient is taken near
    equilibrium.
    """
    L = m_data.shape[0]
    J = np.zeros((L, L), dtype=np.float64)
    h = np.arctanh(np.clip(m_data, -0.99, 0.99))
    state = None
    dh = dJ = None
    for step in range(steps):
        rate = lr / (1.0 + step / 50.0)
        state, samples = gibbs(np, h, J, chains, sweeps, rng, state, collect=10)
        m_mod, C_mod = moments(np, samples, np.ones(samples.shape[0]))
        dh, dJ = m_data - m_mod, C_data - C_mod
        np.fill_diagonal(dJ, 0.0)
        h += rate * dh
        J += rate * dJ
        np.fill_diagonal(J, 0.0)
        if verbose and (step % 50 == 0 or step == steps - 1):
            print(f"   step {step:>4}  max |dm| {np.abs(dh).max():.4f}  "
                  f"max |dC| {np.abs(dJ).max():.4f}  rms |dC| "
                  f"{float(np.sqrt((dJ ** 2).mean())):.4f}  "
                  f"max |J| {np.abs(J).max():.3f}", flush=True)
        if max(np.abs(dh).max(), np.abs(dJ).max()) < tol and step > 50:
            if verbose:
                print(f"   converged at step {step}", flush=True)
            break
    return h, J, float(np.abs(dh).max()), float(np.abs(dJ).max())


# ------------------------------------------------------------------------- main

def analyse(path: str, args) -> None:
    np = require_numpy()
    rng = np.random.default_rng(args.seed)
    names, seqs = parse_stockholm(path)
    if not seqs:
        raise SystemExit(f"no sequences in {path}")
    print(f"=== {Path(path).name}: {len(seqs)} sequences, width {len(seqs[0])}")

    cols = keep_columns(seqs, args.gap_col)
    cons = consensus(seqs, cols)
    rows = []
    for s in seqs:
        sub = [s[c] for c in cols]
        if sum(1 for ch in sub if ch in GAPS) / len(sub) <= args.gap_seq:
            rows.append(sub)
    print(f"    kept {len(cols)} columns and {len(rows)} sequences")
    if len(rows) > args.max_seqs:
        idx = rng.choice(len(rows), size=args.max_seqs, replace=False)
        rows = [rows[i] for i in sorted(idx)]
        print(f"    subsampled to {len(rows)} sequences")

    codes = np.array([[ord(ch) for ch in r] for r in rows], dtype=np.uint8)
    w = sequence_weights(np, codes, args.reweight_id)
    neff = float(w.sum())
    print(f"    effective sample size {neff:.0f} at {args.reweight_id:.2f} identity")

    consarr = np.array([ord(ch) for ch in cons], dtype=np.uint8)
    spins = np.where(codes == consarr[None, :], 1.0, -1.0)

    m_data, C_data = moments(np, spins, w)
    print(f"    mean consensus fraction {float((m_data + 1).mean() / 2):.3f}")

    if args.control:
        print("    CONTROL: replacing the data with a draw from the model fitted to it")
        h0, J0, _, _ = fit_pairwise(np, m_data, C_data, rng, args.steps, args.chains,
                                    args.sweeps, args.lr, args.verbose)
        _, drawn = gibbs(np, h0, J0, args.chains, args.sweeps + 40, rng,
                         collect=max(1, int(math.ceil(neff / args.chains))))
        spins = drawn[:int(neff)]
        w = np.ones(spins.shape[0])
        neff = float(w.sum())
        m_data, C_data = moments(np, spins, w)

    print("    fitting the pairwise maximum-entropy model")
    h, J, dm, dC = fit_pairwise(np, m_data, C_data, rng, args.steps, args.chains,
                                args.sweeps, args.lr, args.verbose)
    print(f"    fit residual: max |moment gap| {dm:.4f} on singles, {dC:.4f} on pairs")

    print("    sampling the fitted model")
    _, big = gibbs(np, h, J, args.chains, args.sweeps + 60, rng,
                   collect=max(1, args.samples // args.chains))
    wm = np.ones(big.shape[0])
    c_model = third_connected(np, big, wm)
    c_data = third_connected(np, spins, w)

    L = len(cols)
    sep = args.min_sep
    trip = [(i, j, k) for i in range(L) for j in range(i + sep, L)
            for k in range(j + sep, L)]
    if not trip:
        raise SystemExit("no triples left at this separation")
    ti = np.array([t[0] for t in trip]); tj = np.array([t[1] for t in trip])
    tk = np.array([t[2] for t in trip])
    d = c_data[ti, tj, tk]
    mo = c_model[ti, tj, tk]

    print(f"    drawing {args.reps} replicate data sets of size {int(neff)} "
          "from the model, for the null")
    reps = np.zeros((args.reps, len(trip)))
    for r in range(args.reps):
        _, rep = gibbs(np, h, J, args.chains, args.sweeps + 20, rng,
                       collect=max(1, int(math.ceil(neff / args.chains))))
        rep = rep[:int(neff)]
        cr = third_connected(np, rep, np.ones(rep.shape[0]))
        reps[r] = cr[ti, tj, tk]
    # Per-triple spread, shrunk halfway toward the pooled value: with a few dozen
    # replicates a single triple's standard deviation is itself noisy, and an
    # underestimate of it would manufacture a large z.
    sd_raw = reps.std(axis=0, ddof=1)
    pooled = float(np.sqrt(np.mean(sd_raw ** 2)))
    null_sd = np.sqrt(0.5 * sd_raw ** 2 + 0.5 * pooled ** 2)

    z = (d - mo) / null_sd
    rms_data = float(np.sqrt(np.mean((d - mo) ** 2)))
    rms_null = float(np.sqrt(np.mean((reps - mo[None, :]) ** 2)))
    print()
    print(f"  triples: {len(trip)}")
    print(f"  RMS third-order gap, data against model : {rms_data:.5f}")
    print(f"  RMS third-order gap, model replicates   : {rms_null:.5f}")
    print(f"  ratio                                   : {rms_data / rms_null:.2f}")
    for thr in (3.0, 5.0, 8.0):
        frac = float((np.abs(z) > thr).mean())
        exp = float((np.abs(reps - mo[None, :]) / null_sd[None, :] > thr).mean())
        print(f"  |z| > {thr:>3.0f}: {frac * 100:6.2f}% of triples "
              f"(model replicates give {exp * 100:6.2f}%)")
    if args.save:
        # APC-corrected pairwise coupling score, the usual contact score of a fitted
        # pairwise model: |J| with its row and column means divided out.
        S = np.abs(J)
        np.fill_diagonal(S, 0.0)
        mean_all = S.sum() / (L * (L - 1))
        row = S.sum(axis=1) / (L - 1)
        apc = np.outer(row, row) / max(mean_all, 1e-12)
        score = S - apc
        stem = Path(args.save)
        stem.parent.mkdir(parents=True, exist_ok=True)
        with open(f"{stem}.cols.tsv", "w") as fh:
            fh.write("kept_index\talignment_column\tconsensus\n")
            for a, c in enumerate(cols):
                fh.write(f"{a}\t{c}\t{cons[a]}\n")
        with open(f"{stem}.pairs.tsv", "w") as fh:
            fh.write("i\tj\tJ\tapc_score\n")
            for i in range(L):
                for j in range(i + 1, L):
                    fh.write(f"{i}\t{j}\t{J[i, j]:.6f}\t{score[i, j]:.6f}\n")
        with open(f"{stem}.triples.tsv", "w") as fh:
            fh.write("i\tj\tk\tc_data\tc_model\tz\n")
            for a in range(len(trip)):
                i, j, k = trip[a]
                fh.write(f"{i}\t{j}\t{k}\t{d[a]:.6f}\t{mo[a]:.6f}\t{z[a]:.4f}\n")
        print(f"\n  wrote {stem}.cols.tsv, {stem}.pairs.tsv, {stem}.triples.tsv")

    order = np.argsort(-np.abs(z))[:args.top]
    print("\n  strongest triples (alignment column indices, 0-based within kept columns)")
    for t in order:
        print(f"   {trip[t]}  data {d[t]:+.4f}  model {mo[t]:+.4f}  z {z[t]:+8.1f}")


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("alignment", help="Stockholm alignment, .gz allowed")
    ap.add_argument("--max-seqs", type=int, default=6000)
    ap.add_argument("--gap-col", type=float, default=0.2)
    ap.add_argument("--gap-seq", type=float, default=0.0,
                    help="largest gap fraction a sequence may carry over the kept "
                         "columns; 0 keeps only ungapped sequences, which is the "
                         "control against indel structure masquerading as "
                         "higher-order coupling")
    ap.add_argument("--reweight-id", type=float, default=0.8)
    ap.add_argument("--steps", type=int, default=800)
    ap.add_argument("--chains", type=int, default=1024)
    ap.add_argument("--sweeps", type=int, default=25)
    ap.add_argument("--lr", type=float, default=0.1)
    ap.add_argument("--samples", type=int, default=60000)
    ap.add_argument("--reps", type=int, default=30)
    ap.add_argument("--min-sep", type=int, default=1,
                    help="least separation in alignment columns between the members "
                         "of a triple; raise it to drop neighbouring residues, whose "
                         "correlation local structure and a one-residue alignment "
                         "shift both produce")
    ap.add_argument("--top", type=int, default=12)
    ap.add_argument("--seed", type=int, default=7)
    ap.add_argument("--control", action="store_true",
                    help="run on data drawn from the fitted model, which must report "
                         "no excess")
    ap.add_argument("--save", default=None,
                    help="write PREFIX.cols.tsv, PREFIX.pairs.tsv and "
                         "PREFIX.triples.tsv for tools/folding/triplet_structure.py")
    ap.add_argument("--verbose", action="store_true")
    args = ap.parse_args()
    analyse(args.alignment, args)
    return 0


if __name__ == "__main__":
    sys.exit(main())
