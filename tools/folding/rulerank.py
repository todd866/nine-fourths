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
measure, and nothing of it is copied into the output. A chain it lists twice is
measured once: one structure is one row of ours. Structures are downloaded
from RCSB into the cache directory once. Both are untrusted inputs: this script
only reads them.
"""
from __future__ import annotations

import argparse
import csv
import math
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

    # The same contacts as rows in the 3N coordinate space, which is where the
    # chain's oscillations live: the gradient of the pair distance is +u at one
    # end and -u at the other.
    cartesian = np.zeros((len(contacts), 3 * n))
    for row, (i, j) in enumerate(contacts):
        unit = (ca[j] - ca[i]) / np.linalg.norm(ca[j] - ca[i])
        cartesian[row, 3 * i:3 * i + 3] = -unit
        cartesian[row, 3 * j:3 * j + 3] = unit
    return rows, len(bonds), contacts, n, ca, cartesian


def slow_modes(ca: np.ndarray, count: int, cutoff: float = 13.0):
    """The slowest oscillations of the chain, as an elastic network.

    Springs between every pair of alpha carbons within `cutoff`, unit constant:
    the standard anisotropic network model. Its Hessian's lowest nonzero
    eigenvectors are the global, slow modes -- the ones a fold has to kill if it
    is to stop moving as a whole. Six zero modes (rigid translation and
    rotation) are dropped.

    Returns the modes as rows in the 3N coordinate space.
    """
    n = len(ca)
    hessian = np.zeros((3 * n, 3 * n))
    for i in range(n):
        for j in range(i + 1, n):
            gap = ca[j] - ca[i]
            distance = float(np.linalg.norm(gap))
            if distance > cutoff or distance < 1e-6:
                continue
            block = np.outer(gap, gap) / (distance * distance)
            for a, b, sign in ((i, j, -1.0), (j, i, -1.0)):
                hessian[3 * a:3 * a + 3, 3 * b:3 * b + 3] += sign * block
                del b, sign
            hessian[3 * i:3 * i + 3, 3 * i:3 * i + 3] += block
            hessian[3 * j:3 * j + 3, 3 * j:3 * j + 3] += block
    values, vectors = np.linalg.eigh(hessian)
    keep = slice(6, 6 + count)
    return vectors[:, keep].T, values[keep], values


def collapse_price(values: np.ndarray, skip: int = 6):
    """What it costs to register the chain's oscillations, from the ontology.

    A registration is a dimensional collapse: degrees of freedom that were
    distinct are identified. Its price is the log of how many distinguishable
    states it merges -- not one, and not the same for every collapse.

    A mode of stiffness `lambda` has thermal amplitude `sqrt(kT/lambda)`, so
    registering it to a resolution `delta` merges `sqrt(kT/lambda)/delta` states
    and costs `(1/2) log(kT / (lambda delta^2))`. A soft mode costs more than a
    stiff one, and the price is finite only because registration has a
    resolution.

    Summed over the chain's modes that is `-(1/2) sum log lambda` plus a term in
    the resolution that counts the modes and so is fixed by length. The part
    that depends on the structure, and not on how long it is, is the mean log
    stiffness; `price` is the sum and `price_mean` the mean.
    """
    live = values[skip:]
    live = live[live > 1e-12]
    if live.size == 0:
        return float("nan"), float("nan"), float("nan")
    logs = np.log(live)
    return float(-0.5 * logs.sum()), float(-0.5 * logs.mean()), float(logs.std())


def path_price(rows: np.ndarray, order: np.ndarray, stiffness: float = 1.0,
               delta: float = 0.5, temperature: float = 1.0,
               record: list[float] | None = None):
    """The collapse price of a fold, paid along its own path.

    `CollapsePrice.modePrice_eq` says registering a coordinate whose thermal
    amplitude is `sqrt(T/k)` to resolution `delta` costs `(1/2) log(T/(k d^2))`.
    The amplitude that matters is the one the coordinate has **at the moment it
    is registered**, not in the finished structure: a contact closed while the
    chain is still floppy merges many more states than the same contact closed
    last. So the stiffness is recomputed at every step.

    In torsion space the free chain has no restoring force but a finite range --
    a torsion cannot turn more than about a radian before the chain is somewhere
    else -- so the substrate itself contributes `stiffness * I`, and each
    registered contact `g` adds `g g^T` (a unit spring on its own distance).
    The compliance along the next contact is then `g^T H^-1 g`, kept by
    Sherman-Morrison in `O(m^2)` a step rather than a solve.

    A contact whose compliance has already fallen below `delta^2` is one the
    contacts in place already hold to tolerance: its price is zero, and it is
    `cost_insert_of_mem` with a resolution instead of an exact test. The count of
    contacts that still cost something is a graded rank.

    Returns a dict: the summed price, the price per paid registration, how many
    were paid, and the waiting times `WaitTime` derives from the amplitudes that
    arrive at each coordinate -- their log-sum-exp (`wait_total`, the fold's own
    time), the largest single one (`wait_max`, the registration that sets the
    rate), their mean, and the gap between the first two.
    """
    m = rows.shape[1]
    if m == 0:
        return {}
    inverse = np.eye(m) / stiffness
    total = 0.0
    paid = 0
    waits: list[float] = []
    clocks: list[float] = []
    align_waits: list[float] = []
    locked = 0
    slipped = 0
    locked_unpaid = 0
    unpaid = 0
    margins: list[float] = []
    slip_logs: list[float] = []
    detunings: list[float] = []
    for index in order:
        row = rows[index]
        moved = inverse @ row
        compliance = float(row @ moved) * temperature
        # --- the locking threshold (PhaseLock) -------------------------------
        # A contact has to bring the modes inside its own support to a common
        # rate. Mode k's own rate in the structure as it stands now is
        # `1 / sqrt((H^-1)_kk)` at unit mass, so the relation's detuning is the
        # spread of those rates across the support, and the contact's own spring
        # supplies the coupling `K = stiffness`. `PhaseLock.locks_iff`: the
        # relation locks exactly when `|detuning| <= 2K`, and then it makes no
        # registration at all; above that it slips, once per
        # `2*pi / sqrt(detuning^2 - 4K^2)` (`slip_period`), which
        # `slipPeriod_strictAnti_of_gt` makes longest at the smallest positive
        # margin. Note what this is NOT: the detuning is not `1/sqrt(g^T H^-1 g)`,
        # the rate of the contact's own direction. That reading sends an implied
        # contact -- compliance going to zero -- to infinite detuning, where
        # `implied_locks_without_coupling` proves its detuning is exactly zero.
        # The spread across the support has the right limit: modes already tied
        # together run at the same rate and the relation has nothing to bridge.
        support_all = np.flatnonzero(row)
        if support_all.size:
            diag = np.diagonal(inverse)[support_all]
            diag = diag[diag > 0.0]
            if diag.size:
                rates = 1.0 / np.sqrt(diag)
                detuning = float(rates.max() - rates.min())
                detunings.append(detuning)
                margin = detuning - 2.0 * stiffness
                if margin <= 0.0:
                    locked += 1
                else:
                    slipped += 1
                    margins.append(margin)
                    slip_logs.append(math.log(2.0 * math.pi)
                                     - 0.5 * math.log(detuning * detuning
                                                      - 4.0 * stiffness * stiffness))
                if compliance <= delta * delta:
                    unpaid += 1
                    if margin <= 0.0:
                        locked_unpaid += 1
        # The compliance sequence does not depend on `delta`: every contact
        # updates the Hessian below, whether or not this `delta` charges for it.
        # So recording it once gives the price at *every* resolution exactly,
        # `price(delta) = sum over {c > delta^2} of (1/2) log(c / delta^2)`,
        # instead of extrapolating one resolution's price to another -- which is
        # wrong as soon as the resolution crosses a contact's compliance.
        if record is not None:
            record.append(compliance)
        if compliance > delta * delta:
            total += 0.5 * math.log(compliance / (delta * delta))
            paid += 1
            # What pays for the registration: the waves arriving from the modes
            # that project onto this coordinate. Taking the amplitudes to be
            # thermal, with unit masses, the arriving speed is `T * ||g||^2`,
            # whatever the stiffnesses. That substitution is an assumption, which
            # `WaitTime` lists under "Not claimed"; the lemma
            # `logWait_eq_log_compliance` is only the log identity it is fed into
            # and says nothing itself about amplitudes, masses or stiffnesses.
            # Under it the log wait is
            # log(compliance) - log(delta) - 0.5*log(T*||g||^2).
            speed = float(row @ row) * temperature
            if speed > 0.0:
                waits.append(math.log(compliance) - math.log(delta)
                             - 0.5 * math.log(speed))
            # How many clocks this registration has to bring into alignment:
            # the free degrees of freedom still left inside its own support.
            # `stiffness * H⁻¹` is a *regularised* projector onto what is still
            # free: with H = stiffness*I + sum(g g^T) a singly-registered unit
            # direction still contributes 1/2 rather than 0, so its trace over
            # the support overstates how much is free. `Unification.JointPeriod`
            # is why the wait is multiplicative in this count rather than
            # additive, with its hypothesis: `jointPeriod n` is the LCM of
            # 1..n -- not the product of the periods, which it is strictly below
            # unless they are pairwise coprime -- and `2 ^ n <= jointPeriod n` is
            # proved only for `n >= 7` (Nair 1982). It is false at n = 1, 2, 3, 4
            # and again at n = 6, where lcm(1..6) = 60 < 64.
            support = np.flatnonzero(row)
            if support.size:
                count = float(stiffness * np.diagonal(inverse)[support].sum())
                clocks.append(count)
                # The alignment law (BioSystems R1, Appendix C.1; proved there,
                # not in this repository -- no Lean module here states the exact
                # fraction, and `AlignmentRare` proves an upper bound on the
                # density of alignment, which is a different statement): the
                # long-run fraction of the evolution parameter in which every one
                # of `M` free rhythms lies within an angle `eta` of a reference
                # is exactly `(eta/pi)^(M-1)`, so a registration needing that
                # alignment waits at least `D * (pi/eta)^(M-1)`. Here `M` is the
                # count above and the angle is the resolution the registration
                # needs, turned into a phase: `x = g . theta`, so holding `x`
                # inside `delta` holds the phase combination inside
                # `delta / ||g||`. The dwell `D` sets the intercept, not the
                # slope. This is the one quantity carrying both of the things
                # that differ between oscillators -- how many must agree, and how
                # hard each one's wave lands on this coordinate.
                angle = delta / math.sqrt(float(row @ row))
                if count > 1.0 and angle < math.pi:
                    align_waits.append((count - 1.0)
                                       * math.log(math.pi / angle))
        # Register it either way: it is a contact the native structure holds.
        if compliance > 0.0:
            inverse -= np.outer(moved, moved) / (1.0 + float(row @ moved))

    if not waits:
        return {"walk_price": float("nan"), "walk_price_mean": float("nan"),
                "walk_paid": 0, "wait_max": float("nan"),
                "wait_total": float("nan"), "wait_mean": float("nan"),
                "wait_gap": float("nan"), "align_max": float("nan"),
                "align_mean": float("nan"), "align_at_peak": float("nan"),
                "alignwait_max": float("nan"), "alignwait_total": float("nan"),
                "alignwait_mean": float("nan"), "lock_count": 0,
                "slip_count": 0, "lock_frac": float("nan"),
                "margin_min": float("nan"), "slip_log_max": float("nan"),
                "slip_log_total": float("nan"), "locked_unpaid": 0,
                "unpaid": 0, "detuning_max": float("nan"),
                "detuning_mean": float("nan"), "detuning_at_peak": float("nan")}
    # The fold's time is the sum of the waiting times, so its log is a
    # log-sum-exp of the per-step logs, and `log_total_sub_log_max_le_log_card`
    # says that sits within `log (number of steps)` of the largest one.
    peak = max(waits)
    wait_total = peak + math.log(sum(math.exp(value - peak) for value in waits))
    at_peak = (clocks[waits.index(peak)] if clocks and len(clocks) == len(waits)
               else float("nan"))
    if align_waits:
        align_peak = max(align_waits)
        alignwait_total = align_peak + math.log(
            sum(math.exp(value - align_peak) for value in align_waits))
        alignwait_mean = sum(align_waits) / len(align_waits)
    else:
        align_peak = alignwait_total = alignwait_mean = float("nan")
    steps = locked + slipped
    if slip_logs:
        slip_peak = max(slip_logs)
        slip_total = slip_peak + math.log(
            sum(math.exp(value - slip_peak) for value in slip_logs))
    else:
        slip_peak = slip_total = float("nan")
    return {"walk_price": total,
            "walk_price_mean": total / paid,
            "walk_paid": paid,
            "lock_count": locked,
            "slip_count": slipped,
            "lock_frac": (locked / steps) if steps else float("nan"),
            "margin_min": min(margins) if margins else float("nan"),
            "slip_log_max": slip_peak,
            "slip_log_total": slip_total,
            "locked_unpaid": locked_unpaid,
            "unpaid": unpaid,
            "detuning_max": max(detunings) if detunings else float("nan"),
            "detuning_mean": ((sum(detunings) / len(detunings)) if detunings
                             else float("nan")),
            "detuning_at_peak": (detunings[waits.index(peak)]
                                 if detunings and len(detunings) == len(waits)
                                 else float("nan")),
            "align_max": max(clocks) if clocks else float("nan"),
            "align_mean": (sum(clocks) / len(clocks)) if clocks else float("nan"),
            "align_at_peak": at_peak,
            "alignwait_max": align_peak,
            "alignwait_total": alignwait_total,
            "alignwait_mean": alignwait_mean,
            "wait_max": peak,
            "wait_total": wait_total,
            "wait_mean": sum(waits) / len(waits),
            "wait_gap": wait_total - peak}


def summarise(rows: np.ndarray, modes: int, contacts, n: int, tolerance: float,
              local: int = 8, cartesian: np.ndarray | None = None,
              slow: np.ndarray | None = None,
              compliance: np.ndarray | None = None,
              delta: float = 0.5, record: list[float] | None = None):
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
    walk = path_price(rows, order, delta=delta, record=record)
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

    # How many registrations it takes to kill the chain's slow oscillations.
    #
    # Spanning is the wrong test: any ten generic rows span a ten-dimensional
    # subspace, so "how many contacts until the slow subspace is spanned" is
    # always the number of slow modes. What matters is how much of each slow
    # oscillation a contact actually takes away. A contact's grip on mode `k` is
    # the squared overlap of its (normalised) row with that mode, and a soft
    # mode is worth more than a stiff one, so each is weighted by its compliance
    # `1 / lambda_k`.
    #
    # `slow_half` is how many registrations, walked in reach order and counting
    # only the ones that register, it takes to collect half of the compliance
    # the whole native set ever collects. It is a count of registrations, like
    # `depth`, but it counts them in mode space: it asks when the chain stops
    # moving as a whole, not when a bond stops turning.
    slow_half, slow_basis_frac = 0, float("nan")
    if cartesian is not None and slow is not None and len(slow) and total:
        norms = np.linalg.norm(cartesian, axis=1)
        norms[norms < tolerance] = 1.0
        overlap = ((cartesian / norms[:, None]) @ slow.T) ** 2    # contacts x modes
        grip = overlap @ compliance                               # contacts
        kept_set = set(map(tuple, kept))
        running, collected = 0.0, []
        for index in order:
            if tuple(contacts[index]) in kept_set:
                running += float(grip[index])
                collected.append(running)
        if collected and collected[-1] > 0:
            half = 0.5 * collected[-1]
            slow_half = next(k + 1 for k, value in enumerate(collected) if value >= half)
            slow_basis_frac = float(collected[-1] / grip.sum())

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
            "slow_half": slow_half, "slow_basis_frac": slow_basis_frac,
            "free": total - rank, "co": co,
            "local_frac": (rank_within(local) / rank) if rank else float("nan"),
            "reach50": reach_for(0.5), "reach90": reach_for(0.9),
            "depth": depth, "depth_frac": (depth / rank) if rank else float("nan"),
            "long_range": long_range, "lro": lro, "aco_own": aco,
            "depth_all": depth_all,
            **walk,
            "walk_paid_frac": (walk.get("walk_paid", 0) / total) if total
                              else float("nan")}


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
    parser.add_argument("--slow", type=int, default=10,
                        help="how many of the chain's slowest modes must be locked")
    parser.add_argument("--delta", type=float, default=0.5,
                        help="the resolution a registration needs, angstroms: the one "
                             "scale the collapse price depends on")
    parser.add_argument("--compliances", type=Path, default=None,
                        help="also write each chain's compliance sequence here, "
                             "which fixes the price at every resolution")
    parser.add_argument("--limit", type=int, default=0)
    args = parser.parse_args()

    args.cache.mkdir(parents=True, exist_ok=True)
    with args.table.open(newline="", encoding="utf-8", errors="replace") as handle:
        entries = list(csv.DictReader(handle))
    if args.limit:
        entries = entries[:args.limit]

    results = []
    sequences: list[tuple[str, str, int, list[float]]] = []
    seen: set[tuple[str, str]] = set()
    for entry in entries:
        pdb_id = (entry.get("PDB Id") or "").strip()
        chain = (entry.get("Chain") or "A").strip() or "A"
        if not pdb_id:
            continue
        if (pdb_id.upper(), chain) in seen:
            print(f"{pdb_id}{chain}: listed again, already measured", file=sys.stderr)
            continue
        seen.add((pdb_id.upper(), chain))
        try:
            path = fetch(pdb_id, args.cache)
            rows, modes, contacts, n, ca, cartesian = model(
                path, chain, args.cutoff, args.separation)
            slow, eigenvalues, spectrum = slow_modes(ca, args.slow)
            price, price_mean, price_spread = collapse_price(spectrum)
            compliance = 1.0 / np.clip(eigenvalues, 1e-9, None)
            record: list[float] | None = [] if args.compliances else None
            summary = summarise(rows, modes, contacts, n, args.tolerance,
                                cartesian=cartesian, slow=slow,
                                compliance=compliance, delta=args.delta,
                                record=record)
            if record is not None:
                sequences.append((pdb_id, chain, summary["residues"], record))
            summary.update({"price": price, "price_mean": price_mean,
                            "price_spread": price_spread})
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
              f"depth {summary['depth']}, price/mode {summary['price_mean']:.3f}, "
              f"walk {summary['walk_price']:.0f} over {summary['walk_paid']} paid, "
              f"wait {summary['wait_total']:.2f} peak {summary['wait_max']:.2f}, "
              f"clocks {summary['align_max']:.1f}, "
              f"align wait {summary['alignwait_total']:.1f}",
              flush=True)

    fields = ["pdb", "chain", "residues", "modes", "contacts", "rank", "free",
              "co", "local_frac", "reach50", "reach90", "depth", "depth_frac",
              "depth_all", "slow_half", "slow_basis_frac", "price",
              "price_mean", "price_spread", "walk_price", "walk_price_mean",
              "walk_paid", "walk_paid_frac", "wait_max", "wait_total",
              "wait_mean", "wait_gap", "align_max", "align_mean",
              "align_at_peak", "alignwait_max", "alignwait_total",
              "alignwait_mean", "lock_count", "slip_count", "lock_frac",
              "margin_min", "slip_log_max", "slip_log_total", "locked_unpaid",
              "unpaid", "detuning_max", "detuning_mean", "detuning_at_peak",
              "long_range", "lro", "aco_own"]
    with args.out.open("w", newline="", encoding="utf-8") as handle:
        writer = csv.DictWriter(handle, fieldnames=fields)
        writer.writeheader()
        writer.writerows(results)
    if args.compliances:
        with args.compliances.open("w", encoding="utf-8") as handle:
            for pdb_id, chain, residues, record in sequences:
                values = " ".join(f"{value:.6g}" for value in record)
                handle.write(f"{pdb_id},{chain},{residues},{values}\n")
        print(f"wrote {args.compliances} ({len(sequences)} chains)")
    print(f"wrote {args.out} ({len(results)} chains)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
