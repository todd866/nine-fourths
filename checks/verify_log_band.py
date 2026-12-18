#!/usr/bin/env python3
"""Matched finite-log-band controls for the resonant bath mixer."""

from cmath import exp
from math import log, pi, sqrt

from verify_resonant_bath import mix, preparation, read, require, turn

T = 2.0 * pi / log(2.0)
PRIMES = (2, 3, 5)


def inner(ns, u, v):
    return sum(log(n) * a.conjugate() * b for n, a, b in zip(ns, u, v, strict=True)) / log(2.0)


def metric_norm(ns, u):
    return sqrt(max(0.0, inner(ns, u, u).real))


def psi(ns, j):
    return [exp(-1j * j * T * log(n)) / sqrt(n * log(n)) for n in ns]


def free(ns, b, direction=1):
    return [v * exp(-1j * direction * T * log(n)) for n, v in zip(ns, b, strict=True)]


def normalized(ns, v):
    q = metric_norm(ns, v)
    return [x / q for x in v]


def detector_clock(steps):
    clock = preparation(PRIMES)
    result = []
    for _ in range(steps):
        result.append(read(PRIMES, clock))
        clock = turn(PRIMES, clock, 1)
    return result


def ideal_cavity(steps, pulse_at=None, pulse_sign=1.0):
    x = 1.0 + 0j
    xs = []
    for k, z in enumerate(detector_clock(steps)):
        incoming = pulse_sign + 0j if k == pulse_at else 0.0j
        x, _ = mix(x, incoming, z)
        xs.append(x)
    return xs


def closed_run(m, steps=16, pulse_at=None, pulse_sign=1.0):
    """Entry k is the cavity after collision k, i.e. Lean time k + 1."""
    N = 2**m
    ns = list(range(N + 1, 2 * N + 1))
    q = normalized(ns, psi(ns, 0))
    b = [pulse_sign * v for v in normalized(ns, psi(ns, -pulse_at))] if pulse_at is not None else [0j] * len(ns)
    initial_b = list(b)
    x = 1.0 + 0j
    zs = detector_clock(steps)
    rows = []
    total = abs(x) ** 2 + metric_norm(ns, b) ** 2
    for z in zs:
        y = inner(ns, q, b)
        x, y1 = mix(x, y, z)
        b = [v + (y1 - y) * qv for v, qv in zip(b, q, strict=True)]
        b = free(ns, b)
        rows.append((x, abs(x) ** 2 + metric_norm(ns, b) ** 2))
    for z in reversed(zs):
        b = free(ns, b, -1)
        y1 = inner(ns, q, b)
        x, y = mix(x, y1, -z)
        b = [v + (y - y1) * qv for v, qv in zip(b, q, strict=True)]
    require(abs(total - (1 if pulse_at is None else 2)) < 3e-11, ("initial", m))
    require(all(abs(row[1] - total) < 3e-11 for row in rows), ("energy", m))
    error = metric_norm(ns, [a - b0 for a, b0 in zip(b, initial_b, strict=True)])
    require(abs(x - 1.0) < 3e-11 and error < 3e-11, ("reverse", m, x, error))
    return [x_t for x_t, _ in rows]


def gram_error(m, max_j=12):
    N = 2**m
    ns = list(range(N + 1, 2 * N + 1))
    vectors = [normalized(ns, psi(ns, j)) for j in range(max_j + 1)]
    return max(abs(inner(ns, vectors[j], vectors[k]) - (1.0 if j == k else 0.0))
               for j in range(max_j + 1) for k in range(max_j + 1))


def history_error(xs, ys):
    return max(abs(x - y) for x, y in zip(xs, ys, strict=True))


def run():
    steps, a = 16, 5
    blank = ideal_cavity(steps)
    plus = ideal_cavity(steps, a)
    minus = ideal_cavity(steps, a, -1.0)
    late = ideal_cavity(steps, a + 1)
    sign, early = max(((1.0, plus), (-1.0, minus)), key=lambda pair: abs(pair[1][a]))
    ideal_gap = abs(early[a])**2 - abs(late[a])**2
    z = detector_clock(a+1)[a]
    require(early[:a] == late[:a], "ideal histories")
    require(ideal_gap + 1e-13 >= abs(z)**2 / (1 + abs(z)**2) > 0, "ideal gap")

    rows = []
    for m in (5, 7, 9, 11, 13):
        ns = list(range(2**m + 1, 2**(m+1) + 1))
        q = normalized(ns, psi(ns, 0))
        pop = sum(abs(v)**2 for v in q)
        require(0 < pop <= 1.0 / m, ("population", m, pop))
        zero = closed_run(m, steps)
        packet = closed_run(m, steps, a)
        first = packet if sign == 1.0 else closed_run(m, steps, a, sign)
        second = closed_run(m, steps, a + 1)
        past = history_error(first[:a], second[:a])
        gap = abs(first[a])**2 - abs(second[a])**2
        rows.append((m, history_error(zero, blank), history_error(packet, plus),
                     gram_error(m), pop, past, gap))
    for prev, cur in zip(rows, rows[1:]):
        require(all(cur[i] < prev[i] for i in range(1, 6)), ("refinement", prev, cur))
    require(abs(rows[-1][-1] - ideal_gap) < 0.001, ("arrival", rows[-1], ideal_gap))

    ns = list(range(2**11 + 1, 2**12 + 1))
    p0, p1 = psi(ns, 0), psi(ns, 1)
    residual = [a - b for a, b in zip(free(ns, p0), p1, strict=True)]
    require(metric_norm(ns, residual) < 2e-14, "free propagation")
    flat = normalized(ns, [1.0 / sqrt(log(n)) for n in ns])
    flat_overlap = abs(inner(ns, flat, free(ns, flat)))
    q = normalized(ns, p0)
    overlap = abs(inner(ns, q, free(ns, q)))
    target = 1.0 / sqrt(1.0 + T*T)
    require(abs(flat_overlap - target) < 1e-6, ("flat overlap", flat_overlap, target))
    require(overlap < 0.001, ("calibrated overlap", overlap))
    return rows, sign, ideal_gap, flat_overlap, target, overlap


if __name__ == "__main__":
    rows, sign, gap, flat, target, overlap = run()
    print("m, blank error, pulse error, Gram error, squared norm, past error, next gap")
    for row in rows:
        print(*row)
    print("arrival sign, ideal next population gap", sign, gap)
    print("flat overlap, limit", flat, target)
    print("harmonic overlap at m=11", overlap)
