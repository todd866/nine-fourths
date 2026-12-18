"""Test four finite-time position readings of a projected prime-clock preparation.

Use Python 3.10+ with no dependencies. The bilateral chain retains |j| <= 5,
with exterior zeros, b=1, g=.75, omega=log(2), gamma=.12, no fluid viscosity.
Only the initial amplitudes at 2,3,4,5 can be nonzero. Preparation time s
sets x_j = sqrt(Lambda(j)/j^2) sin(s log j). The observation clock then
starts at t=0 with q=p=0. At 4, Lambda(4) = log(2).

Condition numbers describe the linear inversion of four independent inputs
from q at t=H/4, H/2, 3H/4, H. They do not measure the conditioning of the
nonlinear inverse from amplitudes to s. These numerical controls concern
the finite projection and these sample times only.
"""

from argparse import ArgumentParser
from decimal import Decimal as D, localcontext
from fractions import Fraction as F
from math import cos, factorial, log, pi, sin

B, G, GAMMA = D(1), D(".75"), D(".12")
SITES = (2, 3, 4, 5)
PI = D("3.1415926535897932384626433832795028841971693993751058209749445923")


def check(condition, detail):
    if not condition:
        raise AssertionError(detail)


def maxabs(v):
    return max(abs(z) for z in v)


def norm_inf(matrix):
    return max(sum(abs(z) for z in row) for row in matrix)


def multiply(matrix, v):
    return [sum(a*b for a, b in zip(row, v, strict=True)) for row in matrix]


def inverse(matrix):
    """Gauss-Jordan with partial pivoting and explicit residual checks."""
    n = len(matrix)
    identity = [[D(i == j) for j in range(n)] for i in range(n)]
    a = [row + eye for row, eye in zip(matrix, identity, strict=True)]
    for i in range(n):
        pivot = max(range(i, n), key=lambda j: abs(a[j][i]))
        a[i], a[pivot] = a[pivot], a[i]
        check(a[i][i] != 0, "singular sample matrix")
        a[i] = [v/a[i][i] for v in a[i]]
        for j in range(n):
            if j != i:
                a[j] = [v - a[j][i]*u for v, u in zip(a[j], a[i], strict=True)]
    result = [row[n:] for row in a]
    for col, target in zip(zip(*result), identity, strict=True):
        error = maxabs(u-v for u, v in zip(multiply(matrix, col), target, strict=True))
        check(error < D("1e-42"), ("inverse residual", error))
    return result


def generator(v, n, omega_sq):
    """State order x[-n] through x[n], followed by position and momentum."""
    x, q, p = v[:-2], v[-2], v[-1]
    left = [D(0)] + x[:-1]
    right = x[1:] + [D(0)]
    dx = [B*(a-b) for a, b in zip(left, right, strict=True)]
    dx[n+1] -= G*p
    return dx + [p, 2*G*x[n+1] - omega_sq*q - GAMMA*p]


def initial(amplitudes, n):
    v = [D(0)] * (2*n + 3)
    for site, value in zip(SITES, amplitudes, strict=True):
        if site <= n:
            v[n+site] = value
    return v


def sample(amplitudes, n, horizon, omega_sq, *, fine=True):
    """Exponentiate by repeated Taylor steps with a second discretization."""
    steps_per_interval = 2 * horizon if fine else horizon
    dt = D(horizon) / (4 * steps_per_interval)
    order = 36 if fine else 26
    v = initial(amplitudes, n)
    readings = []
    for _ in range(4):
        for _ in range(steps_per_interval):
            term = v
            for k in range(1, order+1):
                term = [z * dt / k for z in generator(term, n, omega_sq)]
                v = [z + w for z, w in zip(v, term, strict=True)]
        readings.append(v[-2])
    return readings


def response(horizon, omega_sq):
    columns = []
    for j in SITES:
        basis = [D(i == j) for i in SITES]
        # Independent leading derivative check against the exact clock jet.
        v = initial(basis, 5)
        for _ in range(j+1):
            check(v[-2] == 0, "early response before the sensor front")
            v = generator(v, 5, omega_sq)
        check(v[-2] == 2*G*(-B)**(j-1), ("front coefficient", j))
        fine = sample(basis, 5, horizon, omega_sq)
        coarse = sample(basis, 5, horizon, omega_sq, fine=False)
        check(maxabs(u-v for u, v in zip(fine, coarse)) < D("1e-27"), "Taylor refinement")
        columns.append(fine)
    return [list(row) for row in zip(*columns)]


# Exact, outward bounds for the two concrete schedules. The Decimal inverse
# merely proposes a decoder. Only integer and rational arithmetic is used
# to accept it. A unit here means 1/SCALE, including for the error radii.
SCALE = 10**64
ORDER = 160


def frequency_floor():
    """Bracket SCALE * log(2)^2 in [w,w+1] by the atanh(1/3) series."""
    n = 80
    lo = sum(F(2, (2*j+1)*3**(2*j+1)) for j in range(n))
    hi = lo + F(2, (2*n+1)*3**(2*n+1)) * F(9, 8)
    w = int(SCALE * lo**2)
    check(0 < w < SCALE and SCALE * hi**2 < w+1, "frequency enclosure")
    return w


def ceildiv(a, b):
    return -(-a // b)


def enclosed_position(site, t, w):
    """Bound one entry of the true sample matrix at t in (0,8]."""
    check(site in SITES and 0 < t <= 8, "outside certified regime")
    # The 13 rows represent j=-5,...,5 followed by q and p.
    # For the true generator A, ||A||_inf <= 3. The only approximated
    # coefficient is -omega^2 in the last row, with error <= 1/SCALE.
    u = [0]*13
    u[5+site] = SCALE
    qsum = radius = err = 0
    for k in range(1, ORDER+1):
        x, q, p = u[:11], u[11], u[12]
        du = [SCALE*(a-b) for a, b in zip([0]+x[:-1], x[1:]+[0], strict=True)]
        du[6] -= (3*SCALE//4)*p
        du += [SCALE*p, (3*SCALE//2)*x[6] - w*q - (3*SCALE//25)*p]
        # u approximates SCALE*(t*A)^(k-1)/(k-1)! applied to the basis.
        # Propagate the old radius, the coefficient error, and floor error.
        err = 1 + ceildiv(t.numerator * (3*SCALE*err + abs(q)),
                          t.denominator * k * SCALE)
        u = [(t.numerator*z)//(t.denominator*k*SCALE) for z in du]
        qsum += u[11]
        radius += err
    # Consecutive tail terms in norm are bounded by the scalar exponential
    # series with ratio <= 24/(ORDER+2) < 1/2 after the first omitted term.
    check(48 < ORDER+2, "invalid geometric tail bound")
    tail = ceildiv(2*SCALE*24**(ORDER+1), factorial(ORDER+1))
    return F(qsum, SCALE), F(radius+tail, SCALE)


def certify(horizon, proposal):
    """Certify the noise gain for the inverse of the true matrix A."""
    w = frequency_floor()
    boxes = [[enclosed_position(j, F(i*horizon, 4), w) for j in SITES]
             for i in range(1, 5)]
    check(len(proposal) == 4 and all(len(row) == 4 for row in proposal), "decoder size")
    C = [[F(z) for z in row] for row in proposal]
    # Enclose ||I - C A||_inf by summing absolute residuals plus radii.
    residuals = []
    for i, row in enumerate(C):
        r = F(0)
        for j in range(4):
            centre = sum(row[k]*boxes[k][j][0] for k in range(4))
            radius = sum(abs(row[k])*boxes[k][j][1] for k in range(4))
            r += abs(int(i == j)-centre) + radius
        residuals.append(r)
    r = max(residuals)
    check(r < F(1, 10**20), "decoder residual too large")
    # r < 1 implies invertibility. Since C=(I-E) A^-1, the inverse
    # norm lies between ||C||/(1+r) and ||C||/(1-r).
    lower, upper = norm_inf(C)/(1+r), norm_inf(C)/(1-r)
    lo, hi = {1: (447654, 447655), 8: (38, 39)}[horizon]
    check(lo < lower <= upper < hi, "inverse gain out of bounds")
    return lo, hi, max(residuals), [sum(abs(c) for c in row) for row in C]


def sine(angle):
    """Range reduction and sine at Decimal precision for the two reported pairs."""
    x = angle.remainder_near(2*PI)
    term = total = x
    for k in range(1, 42):
        term *= -x*x / ((2*k)*(2*k+1))
        total += term
    check(abs(term) < D("1e-54"), "sine series")
    return total


def prepare(s, weights, logs):
    return [w*sine(s*freq) for w, freq in zip(weights, logs, strict=True)]


def alias_pair(k, logs):
    # Difference is k full turns for 2 and 2k turns for 4. The sum is an
    # odd number of half turns for 3. Both times are positive for k >= 1.
    difference = 2*PI*k / logs[0]
    total = (4*k+1)*PI / logs[1]
    return (total-difference)/2, (total+difference)/2


def find_near_alias():
    """Screen distant pairs in binary64. Re-evaluate the candidate in Decimal."""
    u = pi * log(5) / (2*log(3))
    v = pi * log(5) / log(2)
    return min(range(100000, 200001), key=lambda k: abs(cos((4*k+1)*u)*sin(k*v)))


def check_pair(k, logs, weights, matrices):
    s, t = alias_pair(k, logs)
    check(0 < s < t, "preparation order")
    left = prepare(s, weights, logs)
    right = prepare(t, weights, logs)
    delta = [y-x for x, y in zip(left, right)]
    check(maxabs(delta[:3]) < D("1e-45"), "alias through index four")
    check(abs(delta[3]) > D("1e-14"), "site five must separate the pair")
    omega_sq = logs[0]**2
    low = [sample(a, 4, 8, omega_sq) for a in (left, right)]
    check(maxabs(x-y for x, y in zip(*low)) < D("1e-44"), "four-site alias")
    print(f"k={k}, s={s:.9f}, t={t:.9f}, |gap at 5|={abs(delta[3]):.8E}")
    # For this linear model the difference itself evolves under the same
    # dynamics. Its energy sum(dx_j^2) + (dp^2 + omega^2*dq^2)/2 is
    # nonincreasing for gamma >= 0. This uses only the retained coordinates.
    bound = (2 * sum(x*x for x in delta) / omega_sq).sqrt()
    print(f"  Forward position gap bound from initial energy {bound:.8E}")
    gaps = {}
    for horizon, matrix in matrices.items():
        direct = [sample(a, 5, horizon, omega_sq) for a in (left, right)]
        difference = [y-x for x, y in zip(*direct)]
        predicted = multiply(matrix, delta)
        check(maxabs(x-y for x, y in zip(predicted, difference)) < D("1e-44"),
              "superposition")
        gaps[horizon] = maxabs(difference)
        check(0 < gaps[horizon] <= bound, "finite sample violates energy bound")
        print(f"  H={horizon} max sampled |q gap| {gaps[horizon]:.8E}")
    return gaps


def run(show_matrices=False):
    with localcontext() as ctx:
        ctx.prec = 55
        logs = [D(j).ln() for j in SITES]
        weights = [D(2 if j == 4 else j).ln().sqrt()/j for j in SITES]
        matrices = {}
        conditions = []
        print("H    cond_inf(x to q)     cond_inf(sines to q)    ||inverse(x to q)||_inf")
        for horizon in (1, 2, 4, 8):
            matrix = response(horizon, logs[0]**2)
            matrices[horizon] = matrix
            weighted = [[z*w for z, w in zip(row, weights)] for row in matrix]
            gain = norm_inf(inverse(matrix))
            conditions.append(norm_inf(matrix)*gain)
            print(f"{horizon}   {conditions[-1]:18.7f} "
                  f"{norm_inf(weighted)*norm_inf(inverse(weighted)):21.7f} {gain:24.7f}")
        check(conditions[0] > 1000 * conditions[-1], "horizon sensitivity changed")
        for horizon in (1, 8):
            decoder = inverse(matrices[horizon])
            lo, hi, _, rows = certify(horizon, decoder)
            print(f"H={horizon} certified {lo} < inverse gain < {hi}, "
                  f"decoder residual < 1e-20, row gains below "
                  f"{[ceildiv(x.numerator, x.denominator) for x in rows]}")
            if show_matrices:
                print("Decoder rows for sites 2,3,4,5 (use all printed digits)")
                for row in decoder:
                    print(" ".join(map(str, row)))
        if show_matrices:
            for horizon, matrix in matrices.items():
                print(f"H={horizon}, unit amplitude columns j=2,3,4,5 and q rows at multiples of H/4")
                for row in matrix:
                    print(" ".join(f"{v:+.12E}" for v in row))
        ordinary = check_pair(1, logs, weights, matrices)
        near = check_pair(find_near_alias(), logs, weights, matrices)
        check(all(near[h] < ordinary[h] / 100000 for h in matrices),
              "distant pair should be much closer")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--matrices", action="store_true", help="print the unit response columns")
    run(parser.parse_args().matrices)
