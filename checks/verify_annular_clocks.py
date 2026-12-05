#!/usr/bin/env python3
"""Check ideal, nonloading voltage taps on conducting slabs and radial shells.

Unit conductivity and areas proportional to r^(d-1) give a series chain of
finite-volume resistors. Boundary potentials at radii 1 and 8 are zero and
one. Identical ideal Josephson converters multiply each voltage by κ=6 in
normalized angular-frequency units. Requires NumPy and test_prime_clock_time.py.
"""

from math import log

import numpy as np

from test_prime_clock_time import SAMPLE_COUNT, SAMPLE_DT, analyze_signal, contains


TAPS = (2, 3, 4, 6)
KAPPA = 6.0


def tap_rates(dimension, cells_per_unit):
    """Solve the series network by constant current; return angular rates by tap."""
    edge_count = 7 * cells_per_unit
    h = 1.0 / cells_per_unit
    midpoint = 1.0 + (np.arange(edge_count) + 0.5) * h
    conductance = midpoint**(dimension - 1) / h
    cumulative_resistance = np.concatenate(([0.0], np.cumsum(1.0 / conductance)))
    current = 1.0 / cumulative_resistance[-1]
    voltage = current * cumulative_resistance
    np.testing.assert_allclose(conductance * np.diff(voltage), current, rtol=2e-12)
    return {r: KAPPA * voltage[(r - 1) * cells_per_unit] for r in TAPS}


def check_detector(name, rates, target_ratios):
    """Observe two equal-critical-current junctions at taps 2 and 3."""
    times = np.arange(SAMPLE_COUNT) * SAMPLE_DT
    signal = np.sin(rates[2] * times) + np.sin(rates[3] * times)
    for half, peaks in enumerate(analyze_signal(signal), start=1):
        if peaks is None:
            raise AssertionError(f"{name}, half {half}: missing frequency pair")
        interval = peaks["ratio_allowance"]
        for candidate, expected in target_ratios.items():
            if contains(interval, expected) != (candidate == name):
                raise AssertionError(f"{name}, half {half}: {interval} vs. {candidate}={expected}")
        print(f"{name:9s} half {half}: bins {peaks['bins']}  ratio [{interval[0]:.6f}, {interval[1]:.6f}]")


def main():
    dimensions = {"planar": 1, "annular": 2, "spherical": 3}
    target_ratios = {"planar": 2, "annular": log(3) / log(2), "spherical": 4/3}
    print("Geometry    h     Omega2       Omega3       Omega4       Omega6       Omega3/Omega2")
    final = {}
    annular_errors = []
    spherical_errors = []
    for cells_per_unit in (16, 32, 64, 128):
        for name, dimension in dimensions.items():
            rates = tap_rates(dimension, cells_per_unit)
            final[name] = rates
            ratio = rates[3] / rates[2]
            print(f"{name:9s} 1/{cells_per_unit:<3} "
                  + " ".join(f"{rates[r]:11.8f}" for r in TAPS)
                  + f"  {ratio:.9f}")
            if name == "annular":
                annular_errors.append([
                    abs(ratio - target_ratios[name]),
                    abs(rates[4] - 2 * rates[2]),
                    abs(rates[6] - rates[2] - rates[3]),
                ])
            elif name == "spherical":
                spherical_errors.append(abs(ratio - target_ratios[name]))
            else:
                np.testing.assert_allclose([rates[r] for r in TAPS],
                                           [KAPPA*(r-1)/7 for r in TAPS], rtol=1e-12)

    # A midpoint approximation to the integrated shell resistance has O(h²)
    # error. Each halving should improve all three annular predictions by ~4.
    for errors in (np.asarray(annular_errors), np.asarray(spherical_errors)):
        np.testing.assert_allclose(errors[:-1] / errors[1:], 4, rtol=0.01)
    print("Annular residuals at h=1/128: ratio, Omega4-2*Omega2, Omega6-Omega2-Omega3")
    print(" ".join(f"{error:.3e}" for error in annular_errors[-1]))

    # All four taps provide a separate check of the full voltage profile,
    # including the absolute normalization fixed by the two boundaries.
    continuum = {
        "annular": [KAPPA * log(r) / log(8) for r in TAPS],
        "spherical": [KAPPA * (1-1/r) / (1-1/8) for r in TAPS],
    }
    for name, expected in continuum.items():
        np.testing.assert_allclose([final[name][r] for r in TAPS], expected, rtol=1e-5)
    for name, rates in final.items():
        check_detector(name, rates, target_ratios)


if __name__ == "__main__":
    main()
