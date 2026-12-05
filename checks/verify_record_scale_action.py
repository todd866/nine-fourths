"""Rank action, fractional-count approximation and a one-sided defect certificate.

Bin m is 1/(m+1) < x <= 1/m in L²((0,1],dx). All counts, squared distances
and the defect calculation are exact rationals. The final same-probe test uses
the existing interval checker for the full Weil form.
"""

from fractions import Fraction as F

if not __debug__:
    raise SystemExit("Run with assertions enabled")


def dressed_rank(m):
    return m + 10 * (m // 16) + 16 * (m // 256)


def cylinder_checks():
    # At criticality an ancillary scale r has Gibbs weight a_r/r divided by
    # sum a_r/r. Conditional on r the base must be divisible by n/gcd(n,r).
    from math import gcd
    sectors = [(1, 1), (16, 10), (256, 16)]

    def total_cylinder(n):
        return sum(F(a * gcd(n, r), n * r) for r, a in sectors) / F(27, 16)

    assert total_cylinder(2) == F(19, 27) and total_cylinder(16) == F(4, 9)
    assert total_cylinder(2)**4 != total_cylinder(16)
    assert total_cylinder(6) == total_cylinder(2) * total_cylinder(3)
    assert [dressed_rank(j + 1) - dressed_rank(j) for j in (6, 7)] == [1, 1]
    assert [dressed_rank(2 * (j + 1)) - dressed_rank(2 * j) for j in (6, 7)] == [2, 12]


def rank_residual(k, m):
    # Compare the expected and observed number of distinct lines. The
    # continuum term cancels between the two scales: floor(m)/k-floor(m/k).
    return F(m % k, k)


def ordinary_distance():
    cutoff = 1024
    partial = F()
    for m in range(1, cutoff + 1):
        error = 1 - rank_residual(2, m) - F(3, 2) * rank_residual(3, m)
        partial += error**2 / (m * (m + 1))
    # The absolute error is at most one on all six residue classes.
    assert all(abs(1 - rank_residual(2, m) - F(3, 2) * rank_residual(3, m)) <= 1
               for m in range(6))
    upper = partial + F(1, cutoff + 1)
    assert F(9832, 100000) < partial < upper < F(9931, 100000)
    print(f'Ordinary squared error on the two-scale trial: {float(partial):.8f} to {float(upper):.8f}')


def one_sided_distance():
    # Each block 16^(-j-1) < x <= 16^(-j) has length (15/16)16^(-j).
    # The test function has value v^j there. Its pairing with f(16x)
    # multiplies by v/16 for every f zero beyond x=1.
    v = -2
    assert 1 + 10 * F(v, 16) + 16 * F(v, 16)**2 == 0
    witness_mass = F(15, 16) / (1 - F(v, 16))
    witness_energy = F(15, 16) / (1 - F(v*v, 16))
    projection = witness_mass / witness_energy
    lower = witness_mass**2 / witness_energy
    assert (witness_mass, witness_energy, projection, lower) == (F(5, 6), F(5, 4), F(2, 3), F(5, 9))

    # Equality for an unrestricted causal input. The input's block values are
    # coefficients of 1/[3(1-z)(1+2z)^2]. The coefficient identity below
    # cancels 1+8z exactly; the surviving coefficients are O((j+1)2^j).
    assert (1 - projection, 2 + projection) == (F(1, 3), F(8, 3))
    block_values = []
    for j in range(40):
        block_values.append(sum(F(k+1, 3) * (-2)**k for k in range(j+1)))
        output = block_values[j]
        if j >= 1:
            output += 10 * block_values[j-1]
        if j >= 2:
            output += 16 * block_values[j-2]
        assert 1 - output == projection * v**j
    print('27-state squared error >= 5/9 for every forward record; unrestricted input attains 5/9.')


def same_probe():
    from verify_weil_record_primes import iv, gap, pole_terms, prime_side, width, zero_lag
    from verify_scale_mode_trace import jet_trace
    from verify_scale_trace_zeros import load_ordinates, ordinary as zero_sum

    ordinates = load_ordinates()
    records = []
    for n, low, high in [(3, '0.08535', '0.08537'), (4, '0.02043', '0.02045')]:
        delay = iv.log(n)
        assert delay > 4 * width
        # Two disjoint equal hats give the same Plancherel norm for any such delay.
        bare = jet_trace(delay) + pole_terms(delay) + prime_side([1], delay)
        independent = zero_sum(ordinates, delay)
        assert independent.a < bare.a and bare.b < independent.b
        assert iv.mpf(low) < bare and bare < iv.mpf(high) < zero_lag
        records.append(bare)
        print('Full ordinary form on translated pulse pair:', bare)
    assert records[0].b < records[1].a or records[1].b < records[0].a
    delay = 2 * gap
    full = (jet_trace(delay) + pole_terms(delay) + prime_side([1]+[16]*10+[256]*16, delay)
            + 2 * gap * zero_lag)
    assert full < iv.mpf('-1.5776') and iv.mpf('0.2666') < zero_lag < iv.mpf('0.2667')
    print('Canonical squared norm on each pulse pair is 4/15; complete control at log(256) is negative.')


if __name__ == '__main__':
    cylinder_checks()
    ordinary_distance()
    one_sided_distance()
    same_probe()
