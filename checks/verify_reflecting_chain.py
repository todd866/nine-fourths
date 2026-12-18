#!/usr/bin/env python3
"""Compare a reflecting wall with the same chain padded beyond causal reach."""
from cmath import exp
from functools import cache
from math import log, pi, sqrt

from verify_resonant_bath import close, mix, preparation, read, require, turn


@cache
def phase(label, flat=False):
    if flat:
        return 1
    return exp(-2j * pi * log(label) / log(2))


def gap(j):
    return 1 / (j + 1) - 1 / (j + 2)


def loaded(size):
    require(size > 0, "Empty chain")
    return 1 + 0j, [0j] * size, [0j] * size


def tick(state, z, flat=False):
    x, outgoing, incoming = state
    size = len(outgoing)
    require(size == len(incoming) > 0, "Mismatched streams")
    a, b = [0j] * size, [0j] * size
    x, pulse = mix(x, incoming[0], z)
    a[0] = phase(3, flat) * pulse
    for j in range(size - 1):
        u, v = mix(outgoing[j], incoming[j + 1], gap(j) / 12)
        a[j + 1] = phase(2*j + 5, flat) * u
        b[j] = phase(2*j + 4, flat) * v
    # A finite chain must keep the last output. Return it at the far end.
    b[-1] = phase(2*size + 2, flat) * outgoing[-1]
    return x, a, b


def untick(state, z, flat=False):
    x, a, b = state
    size = len(a)
    require(size == len(b) > 0, "Mismatched streams")
    outgoing, incoming = [0j] * size, [0j] * size
    outgoing[-1] = b[-1] / phase(2*size + 2, flat)
    for j in range(size - 1):
        u = a[j + 1] / phase(2*j + 5, flat)
        v = b[j] / phase(2*j + 4, flat)
        outgoing[j], incoming[j + 1] = mix(u, v, -gap(j) / 12)
    x, incoming[0] = mix(x, a[0] / phase(3, flat), -z)
    return x, outgoing, incoming


def cut(state, depth=None):
    x, a, b = state
    return abs(x)**2 + sum(abs(u)**2 + abs(v)**2
                           for u, v in zip(a[:depth], b[:depth], strict=True))


def physical(state):
    """Return the unweighted population and its log-weighted energy."""
    x, a, b = state
    population = energy = 0
    for n, amplitude in enumerate([x, *(v for pair in zip(a, b, strict=True) for v in pair)], 2):
        squared = abs(amplitude / sqrt(log(n)))**2
        population += squared
        energy += log(n) * squared
    return population, energy


def potential(state):
    x, a, b = state
    return abs(x)**2 + sum(abs(u)**2 / (j + 1) + (3 - 1 / (j + 1)) * abs(v)**2
                           for j, (u, v) in enumerate(zip(a, b, strict=True)))


def traffic(state):
    _, a, b = state
    return abs(b[0])**2 + sum(gap(j) / 2 * (abs(a[j])**2 + abs(b[j + 1])**2)
                              for j in range(len(a) - 1))


def trajectory(initial, primes, steps, padded=False):
    clock = start = preparation(primes)
    state = initial
    rows = []
    cost = sum(log(p) * abs(c)**2 for p, c in zip(primes, start, strict=True))
    for t in range(steps + 1):
        population, weighted = physical(state)
        close(weighted, cut(initial))
        close(cut(state), weighted)
        close(sum(log(p) * abs(c)**2 for p, c in zip(primes, clock, strict=True)), cost)
        rows.append((state[0], cut(state, 2), population, weighted))
        if t == steps:
            break
        after = tick(state, read(primes, clock))
        if padded:
            require(state[1][-1] == 0, "Wall reached")
            require(potential(state) - potential(after) + 2e-11 >= traffic(state), t)
        state = after
        clock = turn(primes, clock, 1)
    # Recover each control from the running inverse clock alone.
    for _ in range(steps):
        clock = turn(primes, clock, -1)
        state = untick(state, read(primes, clock))
    close(state[0], initial[0])
    for now, then in ((clock, start), (state[1], initial[1]), (state[2], initial[2])):
        for u, v in zip(now, then, strict=True):
            close(u, v)
    return rows


def echo():
    z = read((2,), preparation((2,)))
    close(z, 1 / sqrt(2))
    results = []
    for flat in (False, True):
        state = loaded(4)
        for _ in range(3):
            state = tick(state, z, flat)
        scale, h = sqrt(1 + z*z), gap(0) / 12
        reflected = z*z * h * phase(3, flat) * phase(4, flat) / (scale * sqrt(1 + h*h))
        close(state[0], (1 / scale**2 - reflected) / scale)
        results.append(abs(state[0])**2)
    require(results[0] > results[1], results)
    return tuple(results)


def wall(size=4):
    primes, steps = (2, 3, 5), 2*size + 6
    small = trajectory(loaded(size), primes, steps)
    padded = trajectory(loaded(steps + 4), primes, steps, padded=True)
    for t in range(2*size + 1):
        close(small[t][0], padded[t][0])
    t = 2*size + 1
    require(abs(small[t][0] - padded[t][0]) > 1e-9, "No returning pulse")
    before = abs(small[t - 1][0])**2
    peak = max(abs(row[0])**2 for row in small[t:])
    require(peak > before, "No refill")
    return t, before, peak


if __name__ == "__main__":
    print("Third tick cavity energy, log phases and flat phases", *echo())
    print("First wall signal, cavity energy before it and later peak", *wall())
    steps = 256
    _, a, b = loaded(steps + 4)
    a[:2] = [0.1 - 0.3j, -0.2 + 0.1j]
    b[2] = 0.1j
    rows = trajectory((0.7 + 0.2j, a, b), (2, 3, 5), steps, padded=True)
    print("tick   cut(2)   total population   chain energy")
    for t in (0, 64, 128, 256):
        print(t, *rows[t][1:])
