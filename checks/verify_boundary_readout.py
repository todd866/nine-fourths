"""Reconstruct a signed harmonic ladder from exact-model boundary energies.

The Decimal runs test finite prefixes at controlled precision. One cycle
moves dependence by at most one two-site cell, so the free right endpoint
lies outside the dependency cone of every reported sample.
"""

from decimal import MIN_EMIN, Decimal as D, Underflow, localcontext
from math import hypot


def require(condition, detail):
    if not condition:
        raise AssertionError(detail)


def gate(a, b):
    radius = (1 + a*a + b*b).sqrt() if isinstance(a, D) else hypot(1, a, b)
    d = (1 + a*a) / (radius - b) if b < 0 else radius + b
    return a / d, b + a*a / d


def cycle(state):
    out = list(state)
    for shift in (0, 1):
        for j in range(shift, len(out) - 1, 2):
            out[j], out[j + 1] = gate(out[j], out[j + 1])
    return out


def trajectory(state, steps):
    states = [list(state)]
    for _ in range(steps):
        states.append(cycle(states[-1]))
    return states


def energies(states):
    return [row[0]*row[0] for row in states]


def infer(a, lower):
    """Recover the two signed upper amplitudes from the lower ones."""
    if a == 0 or lower == 0:
        raise ValueError("A zero lower amplitude does not probe its partner")
    if (a < 0) != (lower < 0):
        raise ValueError("The lower amplitude cannot change sign within a gate")
    # The ratio is the positive square root of the ratio of the energies.
    d = a / lower
    b = (d*d - 1 - a*a) / (2*d)
    return b, b + a*a/d


def reconstruct(record):
    """N readings give N amplitudes at time floor((N-1)/2), positive root branch."""
    if not record or any(e < 0 for e in record):
        raise ValueError("Expected a nonempty record of nonnegative scalar energies")
    center = (len(record) - 1) // 2
    a = [e.sqrt() for e in record]
    lower = a[1:]
    result = []
    # In cell j, a starts at t=j. Its within-cell output ends one tick sooner.
    while True:
        result.append(a[center])
        if not lower:
            break
        inside = [infer(x, y) for x, y in zip(a[:-1], lower, strict=True)]
        result.append(inside[center][0])
        if len(inside) == 1:
            break
        # Across the cell boundary the pair is (upper_j(t), lower_{j+1}(t)).
        # Its first output is b_j(t+1), and its second is a_{j+1}(t+1).
        across = [infer(left[1], right[0])
                  for left, right in zip(inside[:-1], inside[1:], strict=True)]
        a = [y for _, y in across]
        lower = [x for x, _ in across[1:]]
        center -= 1
    return result


def aligned(depth, flip=False):
    # Only cells 0 through depth are needed at time depth+1. Keep one extra.
    state = [D(2)**(-j) for j in range(depth+2) for _ in range(2)]
    if flip:
        state[2*depth+1] *= -1
    return state


def forecast(depth, binary=False):
    records = []
    for flip in (False, True):
        data = aligned(depth, flip)
        if binary:
            data = list(map(float, data))
        records.append(energies(trajectory(data, depth+1)))
    left, right = records
    require(left[:-1] == right[:-1], ("early difference", depth, binary))
    return left[-1], right[-1]


def check_reconstruction():
    length = 30
    # A signed dyadic preparation, with both signs still present at the center.
    data = [D((1 if i == 0 or 7*i % 11 >= 5 else -1) * (13*i % 7 + 1)) / 256
            for i in range(2*(length+1))]
    direct = trajectory(data, length-1)
    record = energies(direct)
    worst = D(0)
    for n in range(1, length+1):
        actual = direct[(n-1)//2][:n]
        estimate = reconstruct(record[:n])
        error = max(abs(a-b) for a, b in zip(actual, estimate, strict=True))
        require(error < D("1e-85"), ("signed reconstruction", n, error))
        worst = max(worst, error)
    require(any(x < 0 for x in estimate[1::2]), "Missing negative odd test amplitude")
    require(any(x < 0 for x in estimate[2::2]), "Missing negative even test amplitude")
    opposite = trajectory([-data[0], *data[1:]], length-1)
    require(energies(opposite) == record, "Boundary sign symmetry")
    require(all(x[0] == -y[0] and x[1:] == y[1:]
                for x, y in zip(direct, opposite, strict=True)), "Unexpected sign effect")
    return worst


def check_degeneracy():
    # Exactly G(3/5,-9/20)=(3/4,0). The next bond has a zero lower
    # input, so its lower output carries no information about its partner.
    rows = [trajectory([D("0.6"), D("-0.45"), D(s), *([D(0)] * 5)], 2)
            for s in ("0.3", "-0.3")]
    record = energies(rows[0])
    require(record == energies(rows[1]) == [D("0.36"), D("0.5625"), D("0.36")],
            ("zero probe records", record))
    require(rows[0][1][2] > 0 > rows[1][1][2], "Hidden signs must differ at the center")
    try:
        reconstruct(record)
    except ValueError as error:
        require("zero lower" in str(error), error)
    else:
        raise AssertionError("A silent probe should prevent reconstruction")


def check_forecasts():
    print("depth  first differing tick  energy gap (160 digits)  binary64 gap")
    lost = []
    previous = D(2)
    for k in range(15):
        left, right = forecast(k)
        gap = abs(left - right)
        with localcontext() as ctx:
            ctx.prec = 120
            x, y = forecast(k)
            check_gap = abs(x-y)
        require(0 < gap < previous, ("attenuation on tested grid", k, gap))
        require(abs(gap - check_gap) < gap * D("1e-45"), ("precision check", k))
        previous = gap
        a, b = forecast(k, binary=True)
        float_gap = abs(a-b)
        if float_gap == 0:
            lost.append(k)
        print(f"{k:5d}  {k+1:20d}  {gap:22.9E}  {float_gap:.9g}")
    require(14 in lost, "Expected binary64 to miss the deepest difference")
    require(float(left) == float(right), "Even rounding only the final reading should lose the gap")
    print("First missed difference in the binary64 simulation at depth", lost[0])


def total(state):
    return sum(x*x for x in state)


def swap_gap(k):
    """Swap b_k and b_{k+1} while preserving every sign and total energy."""
    base = aligned(k)
    twin = base.copy()
    i = 2*k + 1
    twin[i], twin[i+2] = twin[i+2], twin[i]
    require(min(base) > 0 and min(twin) > 0 and total(base) == total(twin),
            ("aligned swap", k))
    first = energies(trajectory(base, k+1))
    second = energies(trajectory(twin, k+1))
    require(first[:-1] == second[:-1], ("early swap difference", k))
    return second[-1] - first[-1]


def check_swaps():
    print("Aligned upper-mode swap, depth and energy gap at tick depth+1")
    for k in range(13):
        gap = swap_gap(k)
        with localcontext() as ctx:
            ctx.prec = 120
            repeated = swap_gap(k)
        require(gap > 0 and abs(gap - repeated) < gap * D("1e-45"),
                ("swap precision", k, gap, repeated))
        print(f"{k:5d}  {gap:.9E}")


def censored_run(precision):
    """Below the floor all readings return the same missing-value marker."""
    with localcontext() as ctx:
        ctx.prec = precision
        # The distant leading edge repeatedly squares tiny amplitudes.
        ctx.Emin = MIN_EMIN
        ctx.traps[Underflow] = True
        floor = D("0.01")
        seed = energies(trajectory([D(1)] + [D(0)] * 35, 16))
        k = next(i for i, e in enumerate(seed) if e < floor)
        require(k == 7 and seed[k-1] >= floor, ("floor crossing", k))
        horizon = 2*k + 10
        records = []
        for j in (k+1, k+2):
            state = [D(1)] + [D(0)] * (2*(horizon+k+4) - 1)
            state[2*j+1] = D(1)
            require(total(state) == 2, ("pulse energy", j))
            states = trajectory(state, horizon)
            for tick, row in enumerate(states):
                require(min(row) >= 0 and abs(total(row) - 2) < D("1e-145"),
                        ("pulse trajectory", j, tick))
            record = energies(states)
            require(record[:k+1] == seed[:k+1], ("unexpected early influence", j))
            require(all(u >= v for u, v in zip(record, record[1:])),
                    ("increasing boundary energy", j))
            records.append(record)
        left, right = records
        masked = [[e if e >= floor else None for e in values] for values in records]
        require(masked[0] == masked[1] == seed[:k] + [None] * (horizon+1-k),
                "Different censored histories")
        # Compare at a fixed late tick. A rounded equality at an earlier
        # tick does not locate the first exact influence of either pulse.
        return k, seed[k], horizon, abs(left[-1] - right[-1])


def check_censoring():
    k, reading, horizon, gap = censored_run(160)
    repeated = censored_run(240)[-1]
    require(gap > 0 and abs(gap - repeated) < gap * D("1e-100"),
            ("censoring precision", gap, repeated))
    print(f"First seed reading below 0.01 at tick {k}: {reading:.9E}")
    print(f"Unit pulses at modes {2*k+3} and {2*k+5}, total energy 2 each")
    print(f"Same censored history through tick {horizon}, raw gap then {gap:.9E}")


def bend_record(s, horizon):
    if not 0 <= s <= 1 or horizon < 1:
        raise ValueError("Require 0 <= s <= 1 and at least one cycle")
    with localcontext() as ctx:
        ctx.Emin = MIN_EMIN
        ctx.traps[Underflow] = True
        state = [D(1), s, (1-s*s).sqrt()] + [D(0)] * (2*horizon+3)
        require(abs(total(state) - 2) < D(10)**(4-ctx.prec), ("initial energy", s))
        return energies(trajectory(state, horizon))


def check_jump():
    horizon = 20
    half = D("0.5")
    reference = bend_record(D(0), horizon)
    # At the threshold use the exact value from the identity 1/sqrt(2)^2 = 1/2.
    # A rounded square root can put this sample on either side of the floor.
    require(abs(reference[1] - half) < D("1e-145"), "Endpoint mismatch")
    last = D(1)
    for digits in (2, 4, 8, 16, 32):
        s = D(10)**(-digits)
        record = bend_record(s, horizon)
        gap = max(abs(u-v) for u, v in zip(record, reference, strict=True))
        require(record[0] == reference[0] == 1 and record[1] < half and 0 < gap < last,
                ("threshold path", s, record[1], gap))
        last = gap
    print(f"s={s:.1E}, max raw gap through tick {horizon} {gap:.8E}, reported gap 0.5")
    # Moving the threshold moves the jump to a predictable preparation.
    for floor in map(D, ("0.4", "0.3", "0.2")):
        crossing = (1 - 2*floor) / (2*floor.sqrt())
        offset = D("1e-30")
        above = bend_record(crossing-offset, 1)[1]
        below = bend_record(crossing+offset, 1)[1]
        require(above > floor > below, ("moving threshold", floor, crossing))
        print(f"floor {floor}, crossing s={crossing:.10f}")


def weighted_population(data, p):
    # Form the frequency by doubling. Materializing p**(2**j) can overflow
    # even when its logarithm and the population are both well conditioned.
    omega = D(p).ln()
    amount = D(0)
    for x in data:
        amount += x*x / omega
        omega *= 2
    return amount


def check_scale():
    # For an exact finite support, recover the base from one independent
    # population reading and the normalized energy amplitudes.
    data = aligned(4)
    alt = aligned(4, True)
    numerator = sum(x*x / D(2)**j for j, x in enumerate(data))
    for p in (2, 3, 5, 11, 97):
        observed = weighted_population(data, p)
        require(observed == weighted_population(alt, p), ("sign changed population", p))
        recovered = (numerator / observed).exp()
        require(abs(recovered - p) < D("1e-140"), ("prime calibration", p, recovered))
        print(f"base {p:2d}  population {observed:.10f}  recovered {recovered:.8f}")


if __name__ == "__main__":
    with localcontext() as ctx:
        ctx.prec = 160
        print("Worst signed error for 1 through 30 readings", f"{check_reconstruction():.3E}")
        check_degeneracy()
        check_forecasts()
        check_swaps()
        check_censoring()
        check_jump()
        check_scale()
