#!/usr/bin/env python3
"""Signed reversal, phase sensitivity and finite propagation for the octave ladder."""
from cmath import exp as cexp
from decimal import Decimal, localcontext
from itertools import accumulate
from math import asinh, cosh, exp, fsum, hypot, ldexp, log, sinh


def require(ok, detail):
    if not ok:
        raise AssertionError(detail)


def close(x, y):
    require(abs(x - y) <= 3e-12 * max(1, abs(x), abs(y)), (x, y))


def gate(a, b):
    s = (1 + a*a + b*b).sqrt() if isinstance(a, Decimal) else hypot(1, a, b)
    # Rationalize the denominator for negative upper amplitudes.
    d = (1 + a*a) / (s - b) if b < 0 else s + b
    return a / d, b + a*a / d


def reverse_gate(a, b):
    x, y = gate(a, -b)
    return x, -y


def ode_sample(a, b):
    r = hypot(a, b)
    if not r:
        return a, b
    t = asinh(r) / r
    c, s = cosh(r*t), sinh(r*t)
    d = c + (b/r)*s
    return a / d, (b*c + r*s) / d


def energy(values):
    return fsum(x*x for x in values)


def prefixes(values):
    return list(accumulate(x*x for x in values))


def active_flux(a, b):
    return gate(a, b)[1]**2 - b*b


def step(values, *, reverse=False, audit=False):
    """Two disjoint layers. A missing last partner leaves that site fixed."""
    result = list(values)
    update = reverse_gate if reverse else gate
    shifts = (1, 0) if reverse else (0, 1)
    for offset in shifts:
        for j in range(offset, len(result) - 1, 2):
            a, b = result[j:j+2]
            x, y = update(a, b)
            result[j], result[j+1] = x, y
            if audit:
                close(x*x + y*y, a*a + b*b)
                if not reverse and b >= 0:
                    require(a**4 <= 4*(1+a*a+b*b) * (a*a - x*x) + 1e-13, (j, a, b))
    if audit:
        close(energy(values), energy(result))
        if not reverse and min(values) >= 0:
            require(min(result) >= 0, "Lost alignment")
            for k, (before, after) in enumerate(zip(prefixes(values), prefixes(result), strict=True)):
                require(after <= before + 1e-13, (k, before, after))
    return result


def mirror(values):
    """An involution for even lengths, including the across-cell half step."""
    require(len(values) >= 2 and len(values) % 2 == 0, "Expected complete cells")
    x = [values[0], *(-v for v in values[1:])]
    for j in range(1, len(x) - 1, 2):
        x[j], x[j+1] = gate(x[j], x[j+1])
    return x


def check_mirror():
    data = [0.4, -0.3, 0.8, 0.07, -0.2, -0.1]
    for x, y in zip(mirror(mirror(data)), data, strict=True):
        close(x, y)
    for x, y in zip(mirror(step(data)), step(mirror(data), reverse=True), strict=True):
        close(x, y)
    future = past = [1.0] + [0.0] * 35
    for _ in range(16):
        following = step(past, reverse=True)
        f, p, q = prefixes(future), prefixes(past), prefixes(following)
        for k in range(len(f)):
            close(f[k], p[k] if k % 2 == 0 else q[k])
        future, past = step(future), following


def population(values, p):
    return fsum(ldexp(x*x, -j) for j, x in enumerate(values)) / log(p)


def generator(a, b, g):
    return -g.conjugate() * a.conjugate() * b, g * a*a


def check_phases():
    a, b, g = 0.35 + 0.7j, -0.6 + 0.32j, 1.1 - 0.45j
    da, db = generator(a, b, g)
    close((a.conjugate()*da + b.conjugate()*db).real, 0)
    for p in (2, 3, 5):
        for j in range(6):
            w = 2**j * log(p)
            for t in (-2.3, 0.0, 0.4, 2.2):
                u, v = cexp(-1j*t*w), cexp(-1j*t*2*w)
                x, y = generator(u*a, v*b, g)
                close(x, u*da)
                close(y, v*db)
    up, down = active_flux(1, 1), active_flux(1, -1)
    close(up, -down)
    require(up > 0 > down, (up, down))
    return up, down


def check_local():
    for a, b in ((0, 0), (0, -1), (1, 0), (1, 0.5), (2, -0.3), (-0.7, 0.9)):
        x, y = gate(a, b)
        close(x*x + y*y, a*a + b*b)
        for u, v in zip((x, y), ode_sample(a, b), strict=True):
            close(u, v)
        for u, v in zip((a, b), reverse_gate(x, y), strict=True):
            close(u, v)
    for initial in ([0.7, -0.2, 0.4, -0.1, 0.06, 0, -0.03, 0.01], [1, -1, 0, 0.2, -0.2]):
        values = initial
        for _ in range(20):
            values = step(values, audit=True)
        for _ in range(20):
            values = step(values, reverse=True, audit=True)
        err = max(abs(u - v) for u, v in zip(values, initial, strict=True))
        require(err < 1e-8, ("binary64 round trip", err))
        with localcontext() as ctx:
            ctx.prec = 70
            exact_input = [Decimal.from_float(float(v)) for v in initial]
            precise = exact_input
            for _ in range(20):
                precise = step(precise)
            for _ in range(20):
                precise = step(precise, reverse=True)
            high_err = max(abs(u - v) for u, v in zip(precise, exact_input, strict=True))
            require(high_err < Decimal("1e-58"), ("decimal round trip", high_err))
    return err, high_err


def inverse_resolution(n):
    """The single-bond orbit approaches (0, 1) but never hits it."""
    a, b = 1.0, 0.0
    for _ in range(n):
        a, b = gate(a, b)
    r = hypot(a, b - 1)
    close(a, 1 / cosh(n * asinh(1)))
    close(r, 2 / hypot(1, exp(n * asinh(1))))
    require(r > 0, "Resolution underflow")
    return r


def experiment(steps):
    # One full cycle can increase the largest occupied index by at most two.
    # Consequently the padded end cannot affect the data at these horizons.
    values = [1.0] + [0.0] * (2*steps + 3)
    small = values[:8]
    rows = []
    for t in range(steps + 1):
        require(all(x == 0 for x in values[2*t+1:]), "Outside light cone")
        close(energy(values), 1)
        close(energy(small), 1)
        if 2*t < len(small):
            for u, v in zip(small, values[:len(small)], strict=True):
                close(u, v)
        pop2, pop3 = population(values, 2), population(values, 3)
        close(log(2)*pop2, log(3)*pop3)
        rows.append((t, energy(values[:2]), energy(values[:8]), pop2, pop3))
        if t < steps:
            values, small = step(values, audit=True), step(small, audit=True)
    return rows


if __name__ == "__main__":
    check_mirror()
    print("20-cycle return error, binary64 and 70 decimal digits", *check_local())
    distances = [inverse_resolution(n) for n in (4, 8, 16)]
    print("Distance to the fixed harmonic at steps 4, 8 and 16", *distances)
    print("Transfer into the upper mode at signs + and -", *check_phases())
    rows = experiment(256)
    print("cycle   first two   first eight   population(2)   population(3)")
    for t in (0, 1, 4, 16, 64, 256):
        print(*rows[t])
