"""Numerical checks for one channel of the two prescribed prime matchings.

Run with python3 -B verify_prime_exchange.py. We assign consecutive primes to
folded sites 0, -1, 1, -2, 2, ... and leave unmatched ends fixed at each
pulse. This finite example uses only the active primes. Static gauge factors
drop out of actions, and the origin gauge is one. The two-port Hamiltonian,
the sum of actions and the log-weighted bare energy are separate quantities.
The estimator assumes exact timing and calibration and additive error on
squared amplitude. These checks address the stipulated model only.
"""
from cmath import rect
from math import acos, cos, fsum, log, pi, sin, sqrt

SIGMA = 1.5
HALF = pi / 2


def check(ok, label):
    if not ok:
        raise AssertionError(label)


def weight(p):
    return log(p) / p**SIGMA


def record(j):
    return 0.48 + 0.44 * sin(1.39 * j + 0.18)


def primes(count):
    out, n = [], 2
    while len(out) < count:
        if all(n % p for p in out if p * p <= n):
            out.append(n)
        n += 1
    return out


def pulse(q, c, steps):
    """Classical RK4 for q' = J/c and J' = -c q, starting with J = 0."""
    check(steps > 0 and steps % 2 == 0 and c > 0, "pulse parameters")
    h, J, energy = pi / steps, 0.0, c * q**2 / 2
    for k in range(1, steps + 1):
        q1, j1 = J / c, -c * q
        q2, j2 = (J + h * j1 / 2) / c, -c * (q + h * q1 / 2)
        q3, j3 = (J + h * j2 / 2) / c, -c * (q + h * q2 / 2)
        q4, j4 = (J + h * j3) / c, -c * (q + h * q3)
        q += h * (q1 + 2 * q2 + 2 * q3 + q4) / 6
        J += h * (j1 + 2 * j2 + 2 * j3 + j4) / 6
        if k == steps // 2:
            middle = q, J
    return middle, (q, J), abs(J**2 / (2 * c) + c * q**2 / 2 - energy)


def simulate(radius, cycles, steps):
    sites = [0] + [j for k in range(1, radius + 1) for j in (-k, k)]
    prime = dict(zip(sites, primes(len(sites))))
    base = {j: weight(prime[j]) for j in sites}
    freq = {j: log(prime[j]) for j in sites}
    angles = {j: acos(record(j)) for j in sites}
    mass, rows = base.copy(), []
    errors = dict(reset=0., action=0., ledger=0., hamiltonian=0., forecast=0., shift=0.)

    def bare(m):
        return fsum(freq[j] * m[j] for j in sites)

    for k in range(1, cycles + 1):
        current = rect(sqrt(mass[0]), angles[0]).real / sqrt(base[0])
        for start in (1, 0):
            mid, expected = mass.copy(), []
            before = bare(mass)
            for idx in range(start, len(sites) - 1, 2):
                j, r = sites[idx:idx + 2]
                theta, phi = angles[j], angles[r]
                c, mean = min(base[j], base[r]) / pi, (theta + phi) / 2
                (qm, Jm), (q, J), loss = pulse(theta - phi, c, steps)
                errors["hamiltonian"] = max(errors["hamiltonian"], loss)
                mid[j] += Jm
                mid[r] -= Jm
                expected.append((freq[j] - freq[r]) * c * (phi - theta))
                if j == 0:  # t = 3π/2 in the cycle
                    sample = abs(rect(sqrt(mid[j]), mean + qm / 2))**2
                    predict = cos(acos(current) + (sample - base[j]) / c)
                angles[j], angles[r] = mean + q / 2, mean - q / 2
                mass[j] += J
                mass[r] -= J
            check(min(mid.values()) > 0, "positive midpoint actions")
            errors["ledger"] = max(errors["ledger"], abs(bare(mid) - before - fsum(expected)),
                                   abs(bare(mass) - bare(base)))
            for m in (mid, mass):
                errors["action"] = max(errors["action"], abs(fsum(m.values()) - fsum(base.values())))
            errors["reset"] = max(errors["reset"], max(abs(mass[j] - base[j]) for j in sites))
        row = {j: rect(sqrt(mass[j]), angles[j]).real / sqrt(base[j]) for j in sites}
        rows.append(row)
        errors["forecast"] = max(errors["forecast"], abs(predict - row[0]), abs(predict - record(k)))
        errors["shift"] = max(errors["shift"], max(abs(row[j] - record(j + k))
                                                    for j in sites if j + k <= radius))
    return rows, errors


def midrange(A, c, theta, eps, measurement):
    centre = theta + (measurement - A) / c
    lo, hi = max(0., centre - eps / c), min(HALF, centre + eps / c)
    return (cos(lo) + cos(hi)) / 2


def noise_test(A, B):
    c, theta = min(A, B) / pi, acos(record(0))
    threshold = min(A, B) / 4
    # Exact aligned angle and action, read through the complex port amplitude.
    def observe(phi):
        return abs(rect(sqrt(A + c * (phi - theta)), (theta + phi) / 2))**2

    print(f"noise threshold={threshold:.10f} (additive action error)")
    print("eps/threshold        grid  sharp pair       bound")
    for ratio in (0., .25, .5, 1., 1.5):
        eps = ratio * threshold
        span = min(2 * eps / c, HALF)
        bound = sin(span) / 2
        worst = max(abs(midrange(A, c, theta, eps, observe(phi) + eps * e / 8) - cos(phi))
                    for phi in (HALF * i / 64 for i in range(65)) for e in range(-8, 9))
        pair = HALF, HALF - span
        shared = fsum(map(observe, pair)) / 2
        check(all(abs(shared - observe(v)) <= eps + 1e-14 for v in pair), "common noisy sample")
        estimate = midrange(A, c, theta, eps, shared)
        sharp = max(abs(estimate - cos(phi)) for phi in pair)
        check(abs(worst - bound) < 1e-12 and abs(sharp - bound) < 1e-12, "minimax error")
        check(abs((cos(pair[1]) - cos(pair[0])) / 2 - bound) < 1e-12, "half-gap")
        print(f"{ratio:13.2f}  {worst:.8f}  {sharp:.8f}  {bound:.8f}")


def main():
    R, K = 12, 6
    small, coarse = simulate(R, K, 128)
    fine, errors = simulate(R, K, 256)
    wide, control = simulate(R + K, K, 256)
    check(max(errors.values()) < 1e-8 and max(control.values()) < 1e-8, "fine integration")
    check(errors["reset"] < coarse["reset"] / 10, "step halving")
    check(max(abs(small[k][0] - fine[k][0]) for k in range(K)) < 1e-6, "origin convergence")
    safe = max(abs(row[j] - wide[k][j]) for k, row in enumerate(fine)
               for j in row if j + k + 1 <= R)
    reflected = max(abs(row[j] - wide[k][j]) for k, row in enumerate(fine)
                    for j in row if j + k + 1 > R)
    check(safe < 1e-8 and reflected > .1, "reflected boundary control")
    print(f"{K} cycles, {2*R+1} vs {2*(R+K)+1} ports, 256 RK4 steps/pulse")
    print("max errors:", " ".join(f"{key}={v:.3e}" for key, v in errors.items()))
    print(f"reset at 128 steps={coarse['reset']:.3e}  safe={safe:.3e}  reflected={reflected:.6f}")
    A, B = weight(2), weight(3)
    (_, J), _, _ = pulse(-HALF, min(A, B) / pi, 256)
    change = (A + J) + (B - J) - (A + B)
    energy = log(2) * (A + J) + log(3) * (B - J) - (log(2) * A + log(3) * B)
    check(abs(change) < 1e-14 and abs(energy) > .01, "distinct ledgers")
    check(abs(energy - (log(2) - log(3)) * min(A, B) / 2) < 1e-10, "energy signature")
    print(f"p=2,3 midpoint: action change={change:.3e}  bare energy change={energy:.10f}")
    noise_test(A, B)


if __name__ == "__main__":
    main()
