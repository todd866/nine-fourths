"""Finite Galerkin shear coupled to a reciprocal harmonic detector.

Run with python3 verify_reciprocal.py. Only the standard library is needed.
Fourier convention and packet follow ShearSector and ShearPrediction.
Each signed wave contributes half its squared norm to kinetic energy.
The drive is a global Fourier coefficient. A local biological sensor,
a distinguished prime frequency and a continuum limit are not assumed.
At release the two signs have the same F = 2 Re(u_x(0,1,2)).
Their F derivatives differ by -4b, giving the detector its t² and t³ gaps.
Since q' = p, a sign change of the momentum gap is a displacement extremum.

The vector solver projects every ordered convolution onto a fixed 3D ball.
It skips exact zeros only. The independent reduced solver advances a real
chain including negative transverse indices, with zero exterior neighbors.
Both use RK4. The detector receives power g*p*F. In a one-way comparison
that power must be supplied externally and is recorded as signed work.
"""

from dataclasses import dataclass, replace
from itertools import product
from math import fsum, log


@dataclass(frozen=True)
class Model:
    cutoff: int = 16
    g: float = 0.75
    omega: float = log(2)
    nu: float = 0.02
    gamma: float = 0.12
    reciprocal: bool = True


LOW = (0, 1, 2)
CARRIER = (0, 0, 2)


def check(observed, expected, label, tol=2e-11):
    if not abs(observed - expected) <= tol * (1 + abs(expected)):
        raise AssertionError((label, observed, expected))


def require(ok, label):
    if not ok:
        raise AssertionError(label)


def neg(k):
    return tuple(-v for v in k)


def norm2(k):
    return sum(v * v for v in k)


def ball(n):
    # All nonzero integer waves through the entire shell of (0,1,n).
    return {k: norm2(k) for k in product(range(-n, n + 1), repeat=3)
            if 0 < norm2(k) <= 1 + n * n}


def packet(a, b):
    state = {"q": 0., "p": 0., "loss": 0., "work": 0.}
    for k, axis, value in ((CARRIER, 1, 1j*b), (LOW, 0, 1.), ((0, 1, 4), 0, a)):
        state[k, axis] = value
        state[neg(k), axis] = value.conjugate()
    return state


def vector_rhs(model, waves, s):
    modes = {}
    for key, value in s.items():
        if isinstance(key, tuple) and value:
            k, axis = key
            modes.setdefault(k, [0j, 0j, 0j])[axis] = value
    raw = {}
    for k, u in modes.items():
        for l, v in modes.items():
            out = (k[0]+l[0], k[1]+l[1], k[2]+l[2])
            if out not in waves:
                continue
            factor = -1j * (l[0]*u[0] + l[1]*u[1] + l[2]*u[2])
            if factor:
                force = raw.setdefault(out, [0j, 0j, 0j])
                for j in range(3):
                    force[j] += factor * v[j]
    rhs = {}
    for k, force in raw.items():
        pressure = sum(k[j] * force[j] for j in range(3)) / waves[k]
        for j in range(3):
            z = force[j] - k[j] * pressure
            if z:
                rhs[k, j] = z
    loss = model.gamma * s["p"]**2
    for k, u in modes.items():
        coeff = model.nu * waves[k]
        for j, z in enumerate(u):
            if z:
                rhs[k, j] = rhs.get((k, j), 0j) - coeff * z
                loss += coeff * abs(z)**2
    if model.reciprocal:
        for k in (LOW, neg(LOW)):
            rhs[k, 0] = rhs.get((k, 0), 0j) - model.g * s["p"]
    drive = model.g * 2 * s[LOW, 0].real
    rhs["q"] = s["p"]
    rhs["p"] = drive - model.omega**2 * s["q"] - model.gamma * s["p"]
    rhs["loss"] = loss
    rhs["work"] = 0. if model.reciprocal else drive * s["p"]
    return rhs


def chain(a, b, model):
    x = {n: 0. for n in range(-model.cutoff, model.cutoff + 1, 2)}
    x.update({2: 1., 4: a, "b": b, "q": 0., "p": 0., "loss": 0., "work": 0.})
    return x


def chain_rhs(model, x):
    b, p = x["b"], x["p"]
    dx = {"b": -4 * model.nu * b, "q": p,
          "p": 2 * model.g * x[2] - model.omega**2 * x["q"] - model.gamma * p,
          "work": 0. if model.reciprocal else 2 * model.g * x[2] * p}
    norm = 4 * b*b
    for n in range(-model.cutoff, model.cutoff + 1, 2):
        dx[n] = b * (x.get(n-2, 0.) - x.get(n+2, 0.)) - model.nu * (1+n*n) * x[n]
        norm += (1+n*n) * x[n]**2
    if model.reciprocal:
        dx[2] -= model.g * p
    dx["loss"] = 2 * model.nu * norm + model.gamma * p*p
    return dx


def add(x, f, step):
    result = x.copy()
    for k, v in f.items():
        result[k] = result.get(k, 0.) + step * v
    return result


def rk4(x, rhs, h):
    # The union of stage supports can be larger than the initial packet.
    k1 = rhs(x)
    k2 = rhs(add(x, k1, h/2))
    k3 = rhs(add(x, k2, h/2))
    k4 = rhs(add(x, k3, h))
    for k, scale in ((k1, h/6), (k2, h/3), (k3, h/3), (k4, h/6)):
        x = add(x, k, scale)
    return x


def audit(model, a, b, steps):
    """Compare the whole field and the instantaneous and integrated power laws."""
    waves = ball(model.cutoff)
    s, x = packet(a, b), chain(a, b, model)
    initial = 2 + b*b
    error = 0.
    for i in range(steps + 1):
        ds = vector_rhs(model, waves, s)
        kinetic = fsum(abs(v)**2 / 2 for k, v in s.items() if isinstance(k, tuple))
        total = kinetic + (s["p"]**2 + model.omega**2 * s["q"]**2) / 2
        error = max(error, abs(total + s["loss"] - s["work"] - initial))
        power = fsum((v.conjugate() * ds.get(k, 0.)).real
                     for k, v in s.items() if isinstance(k, tuple))
        rate = power + s["p"] * ds["p"] + model.omega**2 * s["q"] * ds["q"]
        check(rate + ds["loss"] - ds["work"], 0, "instantaneous balance")
        expected = {(CARRIER, 1): 1j*x["b"], (neg(CARRIER), 1): -1j*x["b"]}
        for n in range(-model.cutoff, model.cutoff + 1, 2):
            expected[(0, 1, n), 0] = expected[(0, -1, -n), 0] = x[n]
        for key in ("q", "p", "loss", "work"):
            expected[key] = x[key]
        for key in s.keys() | expected.keys():
            check(s.get(key, 0.), expected.get(key, 0.), ("vector vs chain", i, key))
        if i < steps:
            s = rk4(s, lambda u: vector_rhs(model, waves, u), 1/steps)
            x = rk4(x, lambda u: chain_rhs(model, u), 1/steps)
    if b:
        require(abs(x[-2]) > 0.001, "negative ray must be dynamically populated")
        if model.cutoff >= 6:
            require(abs(x[6]) > 0.001, "upper exterior neighbor should be present")
    return x, error


def trace(model, a, b, steps, horizon=8):
    x = chain(a, b, model)
    values = []
    for i in range(horizon * steps + 1):
        values.append((x["p"], x["q"]))
        if i < horizon * steps:
            x = rk4(x, lambda u: chain_rhs(model, u), 1/steps)
    return values


def difference(model, b, steps):
    plus, minus = (trace(model, a, b, steps) for a in (1, -1))
    return [(p-r, q-s) for (p, q), (r, s) in zip(plus, minus)]


def onset(model, b):
    """Eliminate the first-order remainder in the two scaled differences."""
    estimates = []
    for h in (0.001, 0.0005):
        plus, minus = (rk4(chain(a, b, model), lambda x: chain_rhs(model, x), h)
                       for a in (1, -1))
        estimates.append(((plus["p"] - minus["p"]) / h**2,
                          (plus["q"] - minus["q"]) / h**3))
    p, q = (2*y - x for x, y in zip(*estimates))
    check(p, -2 * model.g * b, "quadratic momentum gap", 1e-6)
    check(q, -2 * model.g * b / 3, "cubic displacement gap", 1e-6)


def distance(left, right):
    require(len(left) == len(right), "mismatched grids")
    return max(abs(x-y) for u, v in zip(left, right) for x, y in zip(u, v))


def compare_feedback(base):
    undamped = replace(base, cutoff=4, nu=0., gamma=0.)
    one_way = replace(base, reciprocal=False)
    disconnected = replace(base, g=0.)
    worst = 0.
    for a in (1, -1):
        samples = []
        for model in (base, undamped, one_way):
            coarse, err0 = audit(model, a, 1., 32)
            fine, err1 = audit(model, a, 1., 64)
            require(err1 < 1e-8 and err1 < err0 / 10, ("balance convergence", err0, err1))
            worst = max(worst, err1)
            for k in fine:
                check(coarse[k], fine[k], ("step refinement", k), 5e-7)
            require((fine["loss"] > 0) == (model != undamped), "unexpected loss")
            require((fine["work"] != 0) == (model == one_way), "unexpected external work")
            samples.append(fine)
        coupled, _, driven = samples
        off, _ = audit(disconnected, a, 1., 64)
        reverse, _ = audit(base, -a, -1., 64)
        for key in ("p", "q"):
            check(coupled[key], reverse[key], "opposite packet and drift in vector solver")
        for k in range(-base.cutoff, base.cutoff + 1, 2):
            check(driven[k], off[k], "one-way flow must match uncoupled flow")
        check(off["p"], 0, "disconnected momentum")
        check(off["q"], 0, "disconnected displacement")
        require(abs(coupled[2] - driven[2]) > 0.1, "backreaction was absent")
        require(abs(coupled["p"] - driven["p"]) > 0.1, "detector missed backreaction")
        print(f"a={a:+d} at t=1, low amplitude reciprocal {coupled[2]:+.6f}, "
              f"one-way and g=0 {driven[2]:+.6f}, one-way work {driven['work']:+.6f}")
    print(f"Maximum energy balance residual through t=1 at h=1/64 is {worst:.2e}.")


def first_crossing(values, axis, steps):
    # Linear interpolation estimates a sign change after the common zero at t=0.
    for i in range(2, len(values)):
        before, after = values[i-1][axis], values[i][axis]
        if before * after < 0:
            return (i - 1 + before / (before - after)) / steps
    return None


def sweep(base):
    steps = 128
    print("Absolute gap peaks on [0,8] at h=1/128, followed by first sign changes.")
    print("omega      |dp|max   t_peak   |dq|max   t_peak     p_zero    q_zero")
    peaks = {}
    for omega in (0.35, log(2), 1.4, 3.):
        model = replace(base, omega=omega)
        for b in (-1., 1.):
            onset(model, b)
        values = difference(model, 1., steps)
        coarser = difference(model, 1., steps // 2)
        larger = difference(replace(model, cutoff=24), 1., steps)
        step_error = distance(values[::2], coarser)
        shell_error = distance(values, larger)
        require(step_error < 4e-7 and shell_error < 2e-7, (omega, step_error, shell_error))
        peaks[omega] = []
        desc = []
        zeros = []
        for j in (0, 1):
            i = max(range(len(values)), key=lambda k: abs(values[k][j]))
            peak = abs(values[i][j])
            peaks[omega].append(peak)
            desc.append(f"{peak:9.6f} {i/steps:8.4f}")
            root = first_crossing(values, j, steps)
            zeros.append(f"{root:9.4f}" if root is not None else "     none")
        print(f"{omega:8.6f} " + " ".join(desc + zeros))
        if omega == base.omega:
            print(f"  log(2) max p or q gap change under step halving {step_error:.2e}, "
                  f"cutoff 16 to 24 {shell_error:.2e}")
            root = first_crossing(values, 0, steps)
            require(root is not None and abs(values[round(root*steps)][1]) > 1.3,
                    "momentum crossing should coexist with separated positions")
    require(peaks[0.35][1] > peaks[base.omega][1], "detuning comparison changed")


def run():
    base = Model()
    print("Ball |k|² ≤ 1+N². N=16, g=0.75, nu=0.02, gamma=0.12, b=1 unless varied.")
    print("Full vector checks also cover an inviscid undamped N=4 ball.")
    compare_feedback(base)
    for model, b in ((base, 0.), (replace(base, g=0.), 1.)):
        require(all(p == q == 0 for p, q in difference(model, b, 64)), "blind control")
    # Changing b to -b and x_n to (-1)^(n/2-1) x_n preserves x_2 and
    # flips x_4. The entire detector record then agrees for opposite signs.
    for a in (1., -1.):
        left = trace(base, a, 1., 64)
        right = trace(base, -a, -1., 64)
        check(distance(left, right), 0, "drift ambiguity")
    print("Zero gap for b=0 or g=0. Simultaneously flipping a and b preserves p and q.")
    sweep(base)
    print("All frequencies passed onset checks for dp/t² → -2gb and dq/t³ → -2gb/3.")


if __name__ == "__main__":
    run()
