"""Compare simultaneous transfer and a two-layer gate on one finite chain.

Both schemes use 20 sites, zero exterior and final time 1. The last
site retains energy. These binary64 checks concern only this finite
problem and the displayed step sizes. They give no infinite-chain or
convergence theorem.
"""

from itertools import accumulate
from math import fsum, hypot, log2


def require(ok, detail):
    if not ok:
        raise AssertionError(detail)


def distance(x, y):
    return hypot(*(a-b for a, b in zip(x, y, strict=True)))


def field(x):
    return [a*a - b*c for a, b, c in zip([0.0]+x[:-1], x, x[1:]+[0.0], strict=True)]


def rk4(x, h):
    def stage(v, dt):
        return [a + dt*b for a, b in zip(x, v, strict=True)]

    k1 = field(x)
    k2 = field(stage(k1, h/2))
    k3 = field(stage(k2, h/2))
    k4 = field(stage(k3, h))
    return [a + h*(b+2*c+2*d+e)/6
            for a, b, c, d, e in zip(x, k1, k2, k3, k4, strict=True)]


def split(x, h, reverse=False):
    """Apply cycle(h*x)/h. Inversion also reverses the layer order."""
    if reverse:
        h = -h
    y = [h*a for a in x]
    for offset in ((1, 0) if reverse else (0, 1)):
        for i in range(offset, len(x)-1, 2):
            a, b = y[i], y[i+1]
            r = hypot(1, a, b)
            d = r+b if b >= 0 else (1+a*a)/(r-b)
            y[i], y[i+1] = a/d, b+a*a/d
    return [a/h for a in y]


def reflect(x):
    return [x[0], *(-a for a in x[1:])]


def energy(x):
    return fsum(a*a for a in x)


def audit(x, y, aligned):
    # d/dt of the energy through site j is -2*x[j]^2*x[j+1].
    rate = 0.0
    for a, v, b in zip(x, field(x), x[1:]+[0.0], strict=True):
        rate += 2*a*v
        require(abs(rate + 2*a*a*b) < 1e-13, ("flux", rate, a, b))
    if aligned:
        require(min(y) >= 0, "Lost nonnegativity")
        changes = accumulate(b*b-a*a for a, b in zip(x, y, strict=True))
        require(max(changes) < 1e-13, "Increasing aligned prefix")


def evolve(step, x, n, check=False):
    initial = energy(x)
    aligned = min(x) >= 0
    drift = 0.0
    for _ in range(n):
        y = step(x, 1/n)
        if check:
            audit(x, y, aligned)
        drift = max(drift, abs(energy(y)-initial))
        x = y
    return x, drift


def experiment(name, x):
    # Three independent RK4 grids measure refinement before roundoff dominates.
    coarse, mid, fine = (evolve(rk4, x, n)[0] for n in (16, 32, 64))
    order = log2(distance(coarse, mid)/distance(mid, fine))
    require(3.75 < order < 4.25, ("RK4 order", name, order))
    ref, drift = evolve(rk4, x, 1024, True)
    delta = distance(ref, evolve(rk4, x, 512)[0])
    reversal = distance(x, reflect(evolve(rk4, reflect(ref), 1024)[0]))
    require(max(drift, delta, reversal) < 3e-12, ("reference", drift, delta, reversal))
    require(field(reflect(x)) == [-a for a in reflect(field(x))], "Reversal sign")
    for one_step in (rk4, split):
        change = one_step(x, 1/1024)[0]**2 - x[0]**2
        require(change*x[1] < 0, "Initial flux direction")
    print(f"{name}  RK4 order {order:.4f}  grid gap {delta:.3e}  "
          f"energy drift {drift:.3e}  reversal {reversal:.3e}")
    # The first gap compares (cycle(h*x)/h - x)/h with the vector field.
    # The second compares n such steps with the RK4 state at time 1.
    print("steps  generator gap  endpoint gap  maximum energy drift")
    gaps = []
    for n in (1, 8, 64, 128, 256, 512):
        v = [n*(b-a) for a, b in zip(x, split(x, 1/n), strict=True)]
        y, loss = evolve(split, x, n, True)
        back = evolve(lambda z, h: split(z, h, reverse=True), y, n)[0]
        require(max(loss, distance(back, x)) < 2e-12, ("split invariant", n))
        gaps.append((distance(v, field(x)), distance(y, ref)))
        print(f"{n:5d}  {gaps[-1][0]:.6e}   {gaps[-1][1]:.6e}  {loss:.3e}")
    require(gaps[0][1] > 0.01, "Single tick unexpectedly matched simultaneous flow")
    for i in (0, 1):
        rates = [log2(a[i]/b[i]) for a, b in zip(gaps[-4:-1], gaps[-3:], strict=True)]
        require(all(0.94 < p < 1.06 for p in rates), ("observed orders", i, rates))
        print(("generator", "endpoint")[i], "orders", *(f"{p:.4f}" for p in rates))


def pulse_test():
    x = [1.0] + [0.0]*19
    one = split(x, 1.0)
    state, _ = evolve(rk4, x, 1024, True)
    backward, _ = evolve(lambda v, h: rk4(v, -h), x, 1024)
    require(one[3] == 0.0 and state[3] > 0.0, "Mode three separates the two evolutions")
    require(distance(reflect(state), backward) < 2e-12, "Pulse reflection")
    print(f"unit pulse  mode 3  one tick {one[3]:.3g}  simultaneous at t=1 {state[3]:.8g}")


if __name__ == "__main__":
    pulse_test()
    for label, sign in (("aligned", 1), ("signed", -1)):
        experiment(label, [1.0, sign*0.75, 0.375, sign*0.25, 0.125] + [0.0]*15)
