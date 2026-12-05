"""Compare write histories with the same beat spectrum and the same calibrated primes."""

from math import isclose

import numpy as np

from verify_forward_record_pulses import count
from verify_inverse_clock_response import energies, inverse_control, inverse_count


def calibrated_phases(limit, prefix):
    """Fix every prime and the low-rank reference, then alternate by factor count."""
    smallest = np.arange(limit + 1)
    for p in range(2, int(limit**0.5) + 1):
        if smallest[p] == p:
            view = smallest[p*p::p]
            indices = np.arange(p*p, limit + 1, p)
            view[view == indices] = p
    liouville = np.ones(limit + 1, dtype=np.int8)
    for n in range(2, limit + 1):
        liouville[n] = -liouville[n // smallest[n]]
    primes = (smallest == np.arange(limit + 1))
    primes[:2] = False
    phases = liouville.copy()
    phases[:prefix + 1] = 1
    phases[primes] = 1
    return phases, primes


def port_probabilities(left, right, marker_overlap, phase=1):
    cross = (phase * left * right.conjugate() * marker_overlap).real
    return (1 + cross) / 2, (1 - cross) / 2


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    limit, prefix = 2**16, 32
    phases, primes = calibrated_phases(limit, prefix)

    def edge(p, n):
        return int(phases[p*n]) * int(phases[n])

    def history(p, q, n):
        return edge(q, p*n) * edge(p, n)

    for p in np.flatnonzero(primes[:32]):
        for q in np.flatnonzero(primes[:32]):
            n = np.arange(1, limit // (p*q) + 1)
            left = phases[p*q*n] * phases[p*n] * phases[p*n] * phases[n]
            right = phases[p*q*n] * phases[q*n] * phases[q*n] * phases[n]
            assert np.array_equal(left, right)
    assert all(edge(p, 1) == 1 for p in np.flatnonzero(primes))
    left, right = history(2, 3, 1), history(3, 2, 1)
    for label, ports, expected in (
        ("indistinguishable", port_probabilities(left, right, 1), (1, 0)),
        ("orthogonal markers", port_probabilities(left, right, 0), (0.5, 0.5)),
        ("pi on one arm", port_probabilities(left, right, 1, -1), (0, 1)),
    ):
        assert np.allclose(ports, expected)
        print(f"winding 6, {label}: {ports}")

    # A persistent, norm-preserving tick can carry at most the smallest future fiber.
    ranks = np.arange(1, 514)
    dimensions = np.array([count(n, True) - count(n-1, True) for n in ranks])
    future_minimum = np.minimum.accumulate(dimensions[::-1])[::-1]
    assert np.all(future_minimum == 1)
    for n, expected in [(16, 11), (256, 27)]:
        before, after = dimensions[n-1:n+1]
        assert (before, after) == (expected, 1)
        common = np.ones(before) / np.sqrt(before)
        tick = common.reshape(1, -1)
        assert np.linalg.matrix_rank(tick) == 1
        assert np.allclose(tick @ common, 1)
        assert np.allclose(tick.T @ tick, np.outer(common, common))
        print(f"Persistent tick {n} to {n+1}: {before} to {after} raw states, "
              f"one common amplitude transmitted, {before-1} orthogonal directions lost")

    ordinary = inverse_count(limit)
    control = inverse_control(ordinary)
    measured = phases * ordinary
    first = int(np.flatnonzero(measured != ordinary)[0])
    assert first == 42
    assert history(2, 3, 7) == history(3, 2, 7) == -1
    for signal, ports in [(ordinary, (0, 1)), (measured, (1, 0))]:
        assert port_probabilities(int(signal[1]), int(signal[first]), 1) == ports
    print("Balanced inverse readout of ranks 1 and 42: ordinary (0, 1), fixed reference (1, 0)")

    # S advances the record by one rank. Compare U_p S with S^p U_p.
    for label, write_phases, expected in (
        ("ordinary", np.ones_like(phases), (1, 0)),
        ("prime-calibrated", phases, (0, 1)),
    ):
        n, p = 20, 2
        first_path = int(write_phases[p*(n+1)] * write_phases[n+1])
        second_path = int(write_phases[p*n] * write_phases[n])
        ports = port_probabilities(first_path, second_path, 1)
        assert ports == expected
        # If S also transforms, the endpoint phases telescope on both paths.
        next_tick = int(write_phases[n+1] * write_phases[n])
        final_ticks = int(write_phases[p*(n+1)] * write_phases[p*n])
        assert next_tick * first_path == second_path * final_ticks
        print(f"20 to 42, one tick then double vs double then two ticks ({label}): {ports}")
    assert np.array_equal(np.abs(measured), np.abs(ordinary))
    assert np.array_equal(phases[:prefix+1] * ordinary[:prefix+1], ordinary[:prefix+1])
    # Test the promised squarefree count identity at every cutoff beyond the calibrated prefix.
    squarefree = np.cumsum(np.abs(ordinary))
    prime_count = np.cumsum(primes)
    predicted = squarefree - 2*prime_count
    constant = measured[:prefix+1].sum() - predicted[prefix]
    assert np.array_equal(np.cumsum(measured)[prefix:], predicted[prefix:] + constant)
    assert (control[16], control[256]) == (-10, 84)
    assert np.array_equal(phases * measured, ordinary)  # co-transform the readout reference
    print("cutoff  ordinary sum   fixed-reference sum   diagonal energy   coherent energies (ordinary, fixed)")
    for cutoff in (256, 4096, limit):
        diagonal, baseline = energies(ordinary, cutoff)
        other_diagonal, fixed = energies(measured, cutoff)
        assert isclose(diagonal, other_diagonal)
        print(f"{cutoff:6} {ordinary[:cutoff+1].sum():12} {measured[:cutoff+1].sum():21} "
              f"{diagonal:17.7f} {baseline:13.7f} {fixed:13.7f}")


if __name__ == "__main__":
    main()
