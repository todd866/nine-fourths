#!/usr/bin/env python3
"""Compare the overlap with numerical slopes of the softened force and circular orbit."""
from cmath import exp
from math import log, sqrt

from prime_potential_control import log_energies


def radial_check(strength, width, mass, radius):
    """Finite differences of physical derivatives at fixed angular momentum."""
    def slope(x):
        return strength * x / (width*width + x*x)**1.5

    angular_momentum = sqrt(mass * radius**3 * slope(radius))

    def effective_slope(x):
        return slope(x) - angular_momentum**2 / (mass*x**3)

    step = 1e-5 * radius
    exponent = (log(slope(radius + step)) - log(slope(radius - step))) / (
        log(radius + step) - log(radius - step))
    curvature = (effective_slope(radius + step) - effective_slope(radius - step)) / (2*step)
    return 1 - exponent, curvature * radius / slope(radius)


def run():
    rows = []
    n = 4000
    energy = [u - log(n) for u in log_energies(n)]
    for ratio in (0.125, 0.5, 1/sqrt(2), 1., 2., 8.):
        signal = 1/(1+ratio**2)
        occupied = abs(sum(exp(-1j*ratio*w) for w in energy) / n)**2
        target = 3*(1-signal), 1+3*signal
        for strength, width, mass in ((1., 1., 1.), (0.3, 7., 4.), (12., 0.1, 0.4)):
            d, curvature = radial_check(strength, width, mass, ratio*width)
            if max(abs(d-target[0]), abs(curvature-target[1])) > 1e-7:
                raise AssertionError((d, curvature, target))
            if not 0 < d < 3 or not 1 < curvature < 4:
                raise AssertionError("Unexpected range for the softened model")
        if abs(signal-occupied) > 0.001:
            raise AssertionError((ratio, signal, occupied))
        rows.append((ratio, signal, occupied, *target))
    return rows


if __name__ == "__main__":
    print("r/a, intensity, occupation estimate, local force dimension, normalized radial curvature")
    for row in run():
        print(*(f"{x:.7f}" for x in row))
