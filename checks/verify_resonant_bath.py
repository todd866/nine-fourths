#!/usr/bin/env python3
"""Compare an open line to a finite return loop with the same clock and mixer."""
from cmath import exp
from collections import deque
from math import log, pi, sqrt


def require(ok, detail):
    if not ok:
        raise AssertionError(detail)


def close(a, b):
    require(abs(a - b) <= 2e-11 * max(1, abs(a), abs(b)), (a, b))


def preparation(primes):
    factor = sqrt(2 / sum(1 / p**2 for p in primes))
    return tuple(factor / p for p in primes)


def read(primes, clock):
    return sum(c / p for p, c in zip(primes, clock, strict=True))


def turn(primes, clock, direction):
    return tuple(c * exp(-direction * 2j * pi * log(p) / log(2))
                 for p, c in zip(primes, clock, strict=True))


def mix(x, y, z):
    u = sqrt(1 + abs(z)**2)
    return (x - z.conjugate() * y) / u, (z * x + y) / u


def energy(primes, clock, cavity, channel):
    return sum(log(p) * abs(c)**2 for p, c in zip(primes, clock, strict=True)) + (
        log(2) * (abs(cavity)**2 + sum(abs(t)**2 for t in channel)))


def compare(primes, delay, steps=80):
    """In a loop of length d the first output returns as input at tick d."""
    clock = initial = preparation(primes)
    close(sum(abs(c)**2 for c in clock), 2)
    x = loop_x = 1 + 0j
    emitted = []
    loop = deque([0j] * delay)
    total = energy(primes, clock, x, emitted)
    rows = []
    for k in range(steps + 1):
        z = read(primes, clock)
        close(clock[0], initial[0])
        close(energy(primes, clock, x, emitted), total)
        close(energy(primes, clock, loop_x, loop), total)
        if k <= delay:
            close(x, loop_x)
        rows.append((k, abs(z / read(primes, initial))**2, abs(x)**2, abs(loop_x)**2))
        if k == steps:
            break
        before = x
        x, out = mix(x, 0, z)
        close(out, z * x)
        close(abs(x)**2, abs(before)**2 / (1 + abs(z)**2))
        emitted.append(out)
        loop_x, feedback = mix(loop_x, loop.popleft(), z)
        loop.append(feedback)
        clock = turn(primes, clock, 1)

    # Return the actual outputs in reverse order. Recover the gate from
    # the reversed clock without storing any past readings or cavity states.
    for _ in range(steps):
        clock = turn(primes, clock, -1)
        z = read(primes, clock)
        x, old_input = mix(x, emitted.pop(), -z)
        close(old_input, 0)
        loop_x, stored = mix(loop_x, loop.pop(), -z)
        loop.appendleft(stored)
    for now, then in zip(clock, initial, strict=True):
        close(now, then)
    close(x, 1)
    close(loop_x, 1)
    for cell in loop:
        close(cell, 0)
    return rows


def run():
    primes = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for size in (1, 3, 6, 12):
        for delay in (1, 8, 32, 81):
            rows = compare(primes[:size], delay)
            if size == 3 and delay == 8:
                example = rows
    require(example[53][1] > 0.98 and example[53][2] < 1e-7, example[53])
    require(example[57][3] > 0.60 and example[57][2] < 2e-8, example[57])
    # Equal energy and equal current reading, opposite incoming phases.
    z = read(primes, preparation(primes))
    a, b = mix(0.8, 0.6, z), mix(0.8, -0.6, z)
    for x, y in (a, b):
        close(abs(x)**2 + abs(y)**2, 1)
    require(abs(a[0]) < 0.4 and abs(b[0]) > 0.9, (a, b))
    # Changing the outgoing bare frequency gives exactly this energy defect.
    x, y = mix(1, 0, z)
    gap = log(2) * abs(x)**2 + log(3) * abs(y)**2 - log(2)
    close(gap, (log(3) - log(2)) * abs(y)**2)
    require(gap > 0, gap)
    return example


if __name__ == "__main__":
    result = run()
    print("tick | normalized detector intensity | open cavity | 8-step loop cavity")
    for index in (0, 1, 8, 9, 53, 57, 80):
        print(index, *(f"{x:.9g}" for x in result[index][1:]), sep=" | ")
