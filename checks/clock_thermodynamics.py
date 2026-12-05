"""Exact stationary-flux comparison for the two-stage phase mixer on Z_30 squared.

The four coordinate jumps model a phase-preparation mechanism. Optional jumps
in the 15-element kernel model an additional driven mechanism. All rates are
constant and in the same inverse-time units. Treat the preparation labels as
even under time reversal. Local detailed balance with one isothermal bath and
an external drive gives the steady power delivered to the bath as T times the
entropy-production rate. The calculation concerns these chosen mechanisms.

Run with python3 clock_thermodynamics.py or python3 -O clock_thermodynamics.py.
"""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import fsum, log, log2


MODULUS = 30
COORDINATE_JUMPS = ((1, 0), (-1, 0), (0, 1), (0, -1))
KERNEL_JUMP = (6, 16)
STATES = tuple(product(range(MODULUS), repeat=2))


def check(condition, message):
    if not condition:
        raise ValueError(message)


def add_mod(state, jump):
    return tuple((a + b) % MODULUS for a, b in zip(state, jump))


def record(state):
    a, b = state
    return ((2 * a + 3 * b) % MODULUS, (-a + 6 * b) % MODULUS)


def nonzero(mapping):
    return {key: value for key, value in mapping.items() if value}


def generator(visible_rates, hidden_rates):
    jumps = COORDINATE_JUMPS + (KERNEL_JUMP, tuple(-j for j in KERNEL_JUMP))
    result = {}
    for state in STATES:
        row = defaultdict(Fraction)
        for jump, rate in zip(jumps, visible_rates + hidden_rates):
            check(rate >= 0, "A transition rate is negative")
            row[add_mod(state, jump)] += rate
            row[state] -= rate
        result[state] = nonzero(row)
    return result


def project_generator(microscopic):
    """Check strong lumpability against every representative of each fiber."""
    quotient = {}
    for state, row in microscopic.items():
        recorded = record(state)
        rates = defaultdict(Fraction)
        for target, rate in row.items():
            rates[record(target)] += rate  # Includes the negative diagonal.
        projected = nonzero(rates)
        if recorded in quotient:
            check(projected == quotient[recorded], "Rates depend on the hidden sheet")
        else:
            quotient[recorded] = projected
    return quotient


def check_uniform_stationarity(matrix):
    columns = defaultdict(Fraction)
    for state, row in matrix.items():
        check(sum(row.values()) == 0, "Generator row fails to conserve probability")
        for target, rate in row.items():
            check(target in matrix, "A transition leaves the state space")
            check(state == target or rate > 0, "Invalid off-diagonal rate")
            columns[target] += rate
    check(not nonzero(columns), "Uniform distribution is not stationary")


@lru_cache(maxsize=None)
def prime_factors(n):
    """Factor small positive numerators and denominators used in the calibrations."""
    result = {}
    p = 2
    while p * p <= n:
        while n % p == 0:
            result[p] = result.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        result[n] = 1
    return result


def add_log_ratio(terms, coefficient, ratio):
    """Accumulate coefficient * log(ratio) as rational coefficients of log primes."""
    for prime, exponent in prime_factors(ratio.numerator).items():
        terms[prime] += coefficient * exponent
    for prime, exponent in prime_factors(ratio.denominator).items():
        terms[prime] -= coefficient * exponent


def entropy_production(matrix):
    """Sum J_xy log(J_xy/J_yx) over directed jumps with uniform stationary law."""
    check_uniform_stationarity(matrix)
    probability = Fraction(1, len(matrix))
    terms = defaultdict(Fraction)
    for state, row in matrix.items():
        for target, rate in row.items():
            if state == target:
                continue
            reverse = matrix[target].get(state, 0)
            check(reverse > 0, "One-way transition has no finite reverse flux")
            add_log_ratio(terms, probability * rate, rate / reverse)
    return nonzero(terms)


def pair_contribution(pairs):
    terms = defaultdict(Fraction)
    for forward, backward in pairs:
        if forward == backward:
            continue
        check(min(forward, backward) > 0, "Require finite local detailed-balance affinity")
        add_log_ratio(terms, forward - backward, forward / backward)
    return nonzero(terms)


def value(terms):
    return fsum(float(coefficient) * log(p) for p, coefficient in terms.items())


def check_geometry():
    fibers = Counter(record(x) for x in STATES)
    check(len(fibers) == 60 and set(fibers.values()) == {15}, "Wrong winding fibers")
    kernel_orbit = {tuple(j * a % MODULUS for a in KERNEL_JUMP) for j in range(15)}
    actual_kernel = {x for x in STATES if record(x) == (0, 0)}
    check(kernel_orbit == actual_kernel, "Proposed hidden cycle does not generate the kernel")
    visible_steps = {record(jump) for jump in COORDINATE_JUMPS}
    check(len(visible_steps) == 4 and (0, 0) not in visible_steps,
          "Observed jumps fail to identify the coordinate jumps")


def compare(visible_rates, cases):
    visible = tuple(Fraction(x) for x in visible_rates)
    baseline = project_generator(generator(visible, (Fraction(0), Fraction(0))))
    observed = entropy_production(baseline)
    check(observed == pair_contribution((visible[:2], visible[2:])),
          "Projected stationary-flux expression disagrees with the two coordinate pairs")
    for label, (u, v) in cases.items():
        hidden_rates = (Fraction(u), Fraction(v))
        microscopic = generator(visible, hidden_rates)
        projected = project_generator(microscopic)
        check(projected == baseline, f"{label}: the hidden drive changes the projected generator")
        full = entropy_production(microscopic)
        difference = defaultdict(Fraction, full)
        for prime, coefficient in observed.items():
            difference[prime] -= coefficient
        hidden = pair_contribution((hidden_rates,))
        check(nonzero(difference) == hidden,
              f"{label}: the stationary-flux difference disagrees with (u-v) log(u/v)")
        print(f"{label:26s} {value(observed):11.6f} {value(full):11.6f} {value(hidden):11.6f}")


def solve_first_step(distance, right, left, source, right_boundary):
    """Solve f_i = source + left*f_(i-1) + right*f_(i+1), with left boundary 0."""
    size = 2 * distance - 1
    diagonal = [Fraction(1)] * size
    rhs = [Fraction(source)] * size
    rhs[-1] += right * right_boundary
    for i in range(1, size):
        multiplier = -left / diagonal[i - 1]
        diagonal[i] -= multiplier * -right
        rhs[i] -= multiplier * rhs[i - 1]
    solution = [Fraction(0)] * size
    solution[-1] = rhs[-1] / diagonal[-1]
    for i in range(size - 2, -1, -1):
        solution[i] = (rhs[i] + right * solution[i + 1]) / diagonal[i]
    values = [Fraction(0), *solution, Fraction(right_boundary)]
    for i in range(1, len(values) - 1):
        check(values[i] == source + left * values[i - 1] + right * values[i + 1],
              "Dirichlet solver failed a first-step equation")
    return values[distance]


def check_first_hit_horizons(distance, right, left, odds, limit):
    """Propagate survivor probabilities, collecting first hits after exactly n jumps."""
    live = {0: Fraction(1)}
    total_plus = total_minus = Fraction(0)
    for n in range(1, limit + 1):
        moved = defaultdict(Fraction)
        for position, probability in live.items():
            moved[position + 1] += probability * right
            moved[position - 1] += probability * left
        plus = moved.pop(distance, Fraction(0))
        minus = moved.pop(-distance, Fraction(0))
        attainable = n >= distance and (n - distance) % 2 == 0
        check((plus > 0) == attainable and (minus > 0) == attainable,
              f"Unexpected first-hit parity at jump {n}")
        # Negating every step reflects first-hit paths and preserves their length.
        check(plus == odds * minus, f"Direction odds changed at jump {n}")
        total_plus += plus
        total_minus += minus
        check(total_plus == odds * total_minus, f"Cumulative odds changed by jump {n}")
        check(sum(moved.values()) + total_plus + total_minus == 1,
              f"First-passage probabilities lost mass at jump {n}")
        live = moved


def check_tick_directions():
    distance, limit = 15, 75
    print("Second counter: first-passage direction after 15 net hidden steps")
    print(f"{'rates (+,-)':22s} {'forward odds':>13s} {'P(backward)':>13s}"
          f" {'entropy (bits)':>15s} {'mean tick time':>15s}")
    for u, v in [(Fraction(1, 100), Fraction(1, 100)), (Fraction(101, 100), Fraction(1)),
                 (Fraction(6), Fraction(5)), (Fraction(5), Fraction(6))]:
        right, left = u / (u + v), v / (u + v)
        plus = solve_first_step(distance, right, left, source=0, right_boundary=1)
        mean_time = solve_first_step(distance, right, left, source=1 / (u + v), right_boundary=0)
        minus = 1 - plus
        odds = (u / v) ** distance
        check(plus == odds * minus, "Solved first-passage odds disagree with the cycle affinity")
        if u == v:
            check(plus == Fraction(1, 2), "An equilibrium counter favors one direction")
            check(mean_time == distance**2 / (u + v), "Equilibrium tick waiting time differs")
        # The signed ticks' KL rate is this coefficient times log(u/v).
        # The same coefficient appears in the full hidden-jump entropy production.
        check((plus - minus) * distance / mean_time == u - v,
              "Signed ticks fail to recover the microscopic current")
        check_first_hit_horizons(distance, right, left, odds, limit)
        uncertainty = -sum(float(prob) * log2(float(prob)) for prob in (plus, minus))
        label = f"({u},{v})"
        print(f"{label:22s} {float(odds):13.6f} {float(minus):13.6f}"
              f" {uncertainty:15.6f} {float(mean_time):15.6f}")
    print(f"Exact absorption and mean-time equations, stationary current, and all jump-count"
          f" horizons through {limit} passed.")


def main():
    check_geometry()
    print("900 preparations, 60 records, 15 sheets, four identifiable coordinate jumps")
    print("Stationary dissipated powers in k_B T per time unit under local detailed balance")
    print(f"{'preparation dynamics':26s} {'observed':>11s} {'full':>11s} {'hidden':>11s}")
    cases = {
        "no hidden jumps": (0, 0),
        "balanced hidden cycle": (Fraction(5, 2), Fraction(5, 2)),
        "driven hidden cycle": (4, 1),
        "reversed hidden cycle": (1, 4),
    }
    print("Reversible visible rates (+x,-x,+y,-y) = (2,2,1,1)")
    compare((2, 2, 1, 1), cases)
    print("Driven visible rates (+x,-x,+y,-y) = (2,1,3/2,1/2)")
    compare((2, 1, Fraction(3, 2), Fraction(1, 2)), cases)
    print("All generator and stationary-flux comparisons passed exactly.")
    check_tick_directions()


if __name__ == "__main__":
    main()
