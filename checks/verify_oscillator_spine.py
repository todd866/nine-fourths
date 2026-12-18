"""Finite regression for the same orbit, projections, populations and memory."""

from decimal import MIN_EMIN, Decimal as D, Underflow, localcontext

from verify_boundary_readout import energies, require, total, trajectory, weighted_population
from verify_harmonic_cascade import gate, prefixes, step


def memory(samples):
    """An order-sensitive 19-state register, seeded at 5."""
    m = 5
    for reading in samples:
        m = (3*m + round(1024*reading)) % 19
    return m


def check_orbit(signed):
    k = 8
    tol = D("1e-90")
    data = [D(1), D(-3 if signed else 3)/4, D(1)/4, D(1)/8]
    # Even including the backward and replay legs, each cycle can extend
    # support by at most two sites. Keep another full empty cell at the end.
    initial = data + [D(0)] * (2*(3*k+2))
    states = trajectory(initial, k+1)
    record = energies(states)
    energy = total(initial)
    require(record[1] > record[0] if signed else record[1] < record[0], ("direction", signed))
    for t, state in enumerate(states):
        require(not any(state[len(data)+2*t:]), ("support", t))
        cuts = [D(0), *prefixes(state)]
        require(abs(cuts[-1] - energy) < tol, ("energy", t))
        pairs = list(zip(state[::2], state[1::2], strict=True))
        before = scaled = D(0)
        for j, (a, b) in enumerate(pairs):
            require(abs(cuts[2*j] - before) < tol, ("even projection", t, j))
            require(abs(cuts[2*j+1] - (before+a*a)) < tol, ("odd projection", t, j))
            before += a*a + b*b
            scaled += (a*a + b*b/2) / D(4)**j
        require(abs(before - energy) < tol, ("paired energy", t))
        for p in (2, 3, 5):
            pop = weighted_population(state, p)
            require(abs((scaled/pop).exp() - p) < tol, ("calibration", t, p))
        if not signed and t:
            require(min(state) >= 0 and all(x <= y+tol for x, y in zip(cuts, previous, strict=True)),
                    ("aligned projections", t))
        previous = cuts

    # Recompute the history using only the present state and the window length.
    present = states[k]
    past = present
    for t in range(k-1, -1, -1):
        past = step(past, reverse=True)
        require(max(abs(a-b) for a, b in zip(past, states[t], strict=True)) < tol, ("inverse", t))
    error = max(abs(a-b) for a, b in zip(past, initial, strict=True))
    require(error < tol, ("reversal", error))
    replay = [past]
    for _ in range(k+1):
        replay.append(step(replay[-1]))
    require(all(not any(row[-2:]) for row in replay), "Reached far endpoint")
    readings = energies(replay)
    require(max(abs(a-b) for a, b in zip(record, readings, strict=True)) < tol, "Replay mismatch")
    m = memory(record[:k+1])
    require(m == memory(readings[:k+1]), "Lookback memory mismatch")
    require(m not in (memory(record[:k]), memory(record), memory(reversed(record[:k+1]))),
            "The register should detect a shifted or reversed test window")
    # The second layer fixes site zero. Its next energy is the commit.
    commit = gate(*present[:2])[0]**2
    require(commit == record[k+1] and abs(commit-readings[k+1]) < tol, "Commit mismatch")
    print(f"{'signed' if signed else 'aligned'}  E={energy}  memory={m}  "
          f"commit={commit:.9E}  reversal error={error:.2E}")


if __name__ == "__main__":
    with localcontext() as ctx:
        ctx.prec = 120
        ctx.Emin = MIN_EMIN
        ctx.traps[Underflow] = True
        for signed in (False, True):
            check_orbit(signed)
