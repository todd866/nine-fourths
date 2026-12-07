#!/usr/bin/env python3
"""Cross-check the state-formation JSON CLI with independent NumPy calculations."""

import argparse
from itertools import permutations
import json
from pathlib import Path
import subprocess

import numpy as np


def run(binary, *args):
    return json.loads(subprocess.check_output([binary, *map(str, args)], text=True))


def rhs(stocks, tightness):
    complexity, extracting, monument = stocks
    # Use the stated parameter values and write the response as a saturation deficit.
    draw = tightness * (1 - 1 / (1 + complexity)) * extracting
    return np.array(
        [complexity - complexity**2 / 4 - draw, (draw - extracting) / 2, (draw - monument) / 4]
    )


def rk4(tightness, dt, steps):
    trajectory = np.empty((steps + 1, 3))
    trajectory[0] = [4, 0.5, 0]
    offsets = [0, 0.5, 0.5, 1]
    weights = np.array([1, 2, 2, 1]) / 6
    stages = np.zeros((4, 3))
    for index in range(steps):
        state = trajectory[index]
        slope = np.zeros(3)
        for stage, offset in enumerate(offsets):
            slope = rhs(state + dt * offset * slope, tightness)
            stages[stage] = slope
        trajectory[index + 1] = state + dt * (weights @ stages)
    return trajectory


def equilibrium(tightness):
    if tightness <= 1.25:
        return np.array([4, 0, 0])
    complexity = 1 / (tightness - 1)
    draw = complexity - complexity**2 / 4
    return np.array([complexity, draw, draw])


def jacobian(tightness, at):
    step = 1e-25
    # Complex-step differentiation of the vector field avoids cancellation from
    # subtracting two nearly equal real derivatives.
    return np.column_stack([rhs(at + step * direction * 1j, tightness).imag / step
                            for direction in np.eye(3)])


def stocks(state):
    return np.array([state[key] for key in ("c", "e", "m")])


def integrator_check(binary):
    errors = []
    cases = (0, 1, 1.25, 1.3, 1.4, 1.5, 5 / 3, 1.668, 2, 4)
    for tightness in cases:
        trace = run(binary, "trace", tightness, 0.02, 2000)
        actual = np.array([stocks(state) for state in trace["states"]])
        reference = rk4(tightness, 0.02, 2000)
        np.testing.assert_allclose(actual, reference, atol=2e-12, rtol=0)
        errors.append(np.max(np.abs(actual - reference)))
    print(f"RK4 full traces: {len(cases) * 2001 * 3} stock values, max absolute error {max(errors):.3e}")

    # Compare endpoint error against a fine reference, testing order as well as parity
    # with the NumPy RK4 implementation.
    for tightness in (1.5, 2.5, 4.0):
        reference = rk4(tightness, 0.001, 12_000)[-1]
        endpoint_errors = []
        for dt in (0.08, 0.04, 0.02):
            trace = run(binary, "trace", tightness, dt, round(12 / dt))
            endpoint_errors.append(np.max(np.abs(stocks(trace["states"][-1]) - reference)))
        ratio = np.array(endpoint_errors[:-1]) / endpoint_errors[1:]
        assert np.all((13 < ratio) & (ratio < 19)), ratio
        print(f"RK4 convergence at tau={tightness:g}: ratios {ratio[0]:.2f}, {ratio[1]:.2f}")


def equilibrium_check(sweep):
    stock_error = []
    spectrum_error = []
    for row in sweep["rows"]:
        tightness = row["tightness"]
        reference = equilibrium(tightness)
        matrix = jacobian(tightness, reference)
        eigenvalues = np.linalg.eigvals(matrix)
        actual = np.array([complex(pair["re"], pair["im"])
                           for pair in row["equilibrium"]["eigenvalues"]])
        stock_error.append(np.max(np.abs(stocks(row["equilibrium"]["state"]) - reference)))
        spectrum_error.append(min(np.max(np.abs(actual - permuted))
                                  for permuted in permutations(eigenvalues)))
        leading = max(eigenvalues.real)
        stability = "critical" if abs(leading) < 1e-14 else ("stable" if leading < 0 else "unstable")
        assert row["equilibrium"]["stability"] == stability
    assert max(stock_error) < 2e-14
    assert max(spectrum_error) < 2e-14
    print(f"Equilibria: {len(stock_error) * 3} stock values, max absolute error {max(stock_error):.3e}")
    print(f"Spectra: {len(spectrum_error) * 3} eigenvalues, max complex error {max(spectrum_error):.3e}")
    assert abs(sweep["hopf_numeric"] - 5 / 3) < 2e-14


def refinement_check(sweep, refined):
    errors = dict.fromkeys(("short_monument", "peak_monument", "long_run_monument", "long_run_draw",
                            "depletion_time", "period", "amplitude", "cycle_extrema"), 0.0)
    for left, right in zip(sweep["rows"], refined["rows"], strict=True):
        assert left["tightness"] == right["tightness"]
        for name in ("short_monument", "peak_monument", "long_run_monument", "long_run_draw",
                     "depletion_time"):
            if left[name] is None:
                assert right[name] is None
            else:
                errors[name] = max(errors[name], abs(left[name] - right[name]))
        if left["cycle"] is None:
            assert right["cycle"] is None
            continue
        cycle, fine = left["cycle"], right["cycle"]
        errors["period"] = max(errors["period"], abs(cycle["period"] - fine["period"]))
        for name in ("amplitude", "minimum", "maximum"):
            key = "amplitude" if name == "amplitude" else "cycle_extrema"
            errors[key] = max(errors[key], np.max(np.abs(stocks(cycle[name]) - stocks(fine[name]))))
    for name, error in errors.items():
        assert error < 2e-4, (name, error)
        print(f"Sweep half-step {name}: max absolute change {error:.3e}")


def warning_check(warnings):
    errors = np.zeros(3)
    for row in warnings["rows"]:
        tightness = row["tightness"]
        matrix = jacobian(tightness, equilibrium(tightness))[:2, :2]
        eigenvalues, vectors = np.linalg.eig(matrix)
        transition = ((vectors * np.exp(warnings["sample_interval"] * eigenvalues))
                      @ np.linalg.inv(vectors)).real
        kick_covariance = np.array([warnings["kick"] ** 2, 0, 0, 0])
        stationary = np.linalg.solve(np.eye(4) - np.kron(transition, transition),
                                     kick_covariance).reshape(2, 2)
        reference = np.array([-1 / max(eigenvalues.real), (transition @ stationary)[0, 0]
                              / stationary[0, 0], stationary[0, 0]])
        actual = np.array([row["linear_return_time"], row["autocorrelation"], row["variance"]])
        np.testing.assert_allclose(actual, reference, rtol=5e-12, atol=0)
        errors = np.maximum(errors, np.abs(actual - reference))
    for name, error in zip(("return time", "lag-1 autocorrelation", "variance"), errors, strict=True):
        print(f"Stationary warning {name}: max absolute error {error:.3e}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path, help="path to the built state-formation CLI")
    binary = parser.parse_args().binary.resolve()
    print(f"NumPy {np.__version__}")
    integrator_check(binary)
    sweep = run(binary, "sweep")
    equilibrium_check(sweep)
    refinement_check(sweep, run(binary, "sweep", 2))
    warning_check(run(binary, "warnings", 20261207))


if __name__ == "__main__":
    main()
