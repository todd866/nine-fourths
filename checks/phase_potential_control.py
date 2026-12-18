#!/usr/bin/env python3
"""Integrate the oscillator phases directly and compare to Plummer gravity."""
from math import cos, exp, fsum, isclose, pi, sin, sqrt


def phase_sum(mu, a, r, n=160):
    """Use both even symmetries and substitute u = a*s in the scale integral."""
    if not a > 0 or n <= 0:
        raise ValueError("positive core width and sample count required")
    h = 7 / n
    nodes = [(i + 0.5)*h for i in range(n)]
    weights = [2*h*exp(-x*x)/sqrt(pi) for x in nodes]
    potential, radial, tide, stretch = [], [], [], []
    for u, wu in zip(nodes, weights):
        for x, wx in zip(nodes, weights):
            w = 2*u*x/a
            factor = -mu*wu*wx/a
            c = factor*cos(w*r)
            potential.append(c)
            radial.append(factor*w*sin(w*r))
            tide.append(c*w*w)
            if c > 0:
                stretch.append(c*w*w)
    return tuple(fsum(values) for values in (potential, radial, tide, stretch))


def run():
    worst = 0.0
    rows = []
    for mu, a in ((1.0, 1.0), (1.6, 0.55), (0.7, 2.0)):
        for ratio in (0., 0.3, sqrt(0.5), 1., 2., 4.):
            r = ratio*a
            d = sqrt(a*a+r*r)
            exact = (-mu/d, -mu*r/d**3, mu*(2*r*r-a*a)/d**5)
            p, f, t, stretch = phase_sum(mu, a, r)
            for j, (observed, reference) in enumerate(zip((p, f, t), exact)):
                residual = abs(observed-reference)*a**(j+1)/mu
                worst = max(worst, residual)
                if residual > 2e-9:
                    raise AssertionError((mu, a, r, observed, reference, residual))
            if r > 0:
                if not isclose(t+2*f/r, -3*mu*a*a/d**5, rel_tol=2e-8, abs_tol=2e-9):
                    raise AssertionError("radial divergence")
            elif stretch != 0:
                raise AssertionError("aligned phases must all restore")
            if ratio >= 1 and not (stretch >= t > 0 and f < 0):
                raise AssertionError("inward force with radial stretching")
            if mu == a == 1:
                rows.append((ratio, f, t, stretch))
    return {"max_scaled_error": worst, "radius_force_tide_positive_part": rows}


if __name__ == "__main__":
    print(run())
