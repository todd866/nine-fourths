"""Finite control for two directly coupled ladders in their rotating frame.

Advance both physical states together. The comparison separately evolves
the half-difference. The last site has no outgoing flux. All reported
numbers are finite observations at the specified times.
"""
from math import fsum, hypot
from verify_continuous_transfer import distance, energy, field, require, rk4


def split(z):
    k = len(z)//2
    return z[:k], z[k:]


def rate(z):
    u, v = split(z)
    d = [(a-b)/2 for a, b in zip(u, v, strict=True)]
    r = field(d)
    return r + [-a for a in r]


def advance(z, h):
    def move(r, dt):
        return [a+dt*b for a, b in zip(z, r, strict=True)]
    a = rate(z)
    b = rate(move(a, h/2))
    c = rate(move(b, h/2))
    d = rate(move(c, h))
    return move([i+2*j+2*k+l for i, j, k, l in zip(a, b, c, d, strict=True)], h/6)


def encounter(w, j, duration=4, per_unit=256):
    u = w.copy()
    u[j] += 2.0
    z = u + w
    initial = energy(z)
    h = 1/per_unit
    ref = [float(i == j) for i in range(len(w))]
    for _ in range(duration*per_unit):
        z = advance(z, h)
        ref = rk4(ref, h)
        a, b = split(z)
        require(a[:j] == b[:j] == w[:j], "A lower coordinate changed")
        require(abs(energy(z)-initial) < 1e-9, "Joint energy drift")
        require(abs(distance(a, b)-2) < 1e-9, "Distance drift")
    residual = hypot(*((x-y)/2-r for x, y, r in zip(a, b, ref, strict=True)))
    require(residual < 1e-11, "Direct evolution disagrees with the relative mode")
    return a, b


def experiment():
    w = [2.0**(-j) for j in range(24)]
    k = 4
    x, y = encounter(w, k)
    v, z = encounter(w, k+1)
    gap = y[k]-z[k]
    require(0.5 < gap < 1, "Unobserved response")
    print(f"first {k} modes unchanged in both runs  partner gap at site {k} and t=4  {gap:.8f}")
    # The two runs here have zero initial partner and equal initial energy.
    blank = [0.0]*len(w)
    for j in (k, k+1):
        a, b = encounter(blank, j)
        require(0 < energy(b) < 2 and abs(energy(a)+energy(b)-4) < 1e-9, "Transfer")
        print(f"site {j}  source energy {energy(a):.8f}  partner energy {energy(b):.8f}")
    # Exchange of the roles also reverses the direction of time.
    for a, b in ((x, y), (v, z)):
        forward = advance(a+b, 1/128)
        back_a, back_b = split(advance(b+a, -1/128))
        require(distance(forward, back_b+back_a) < 1e-12, "Swap reversal")
        work = fsum(c*d for c, d in zip(a+b, rate(a+b), strict=True))
        require(abs(work) < 1e-12, "Non-tangent joint velocity")


if __name__ == "__main__":
    experiment()
