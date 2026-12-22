"""Retrospective forecasts of squared coherence from recorded phase estimates.

Uses the data and optional directory argument of verify_fungal_harmonics.py.
All lags refer to frames. Normalisation and fitting use training rows alone.
"""
from pathlib import Path
import sys

import numpy as np

from verify_fungal_harmonics import FILES, frames


def trace(name, folder):
    rows = []
    for tick, theta in frames(name, folder):
        z = np.exp(1j*theta)
        first = z.mean()
        second = (z*z).mean()
        projected = first.conjugate()**2 * second
        r = abs(first)**2
        # Independently evaluate the instantaneous field at unit coupling.
        velocity = (first*z.conjugate()).imag
        slope = 2*(first.conjugate()*(1j*z*velocity).mean()).real
        assert abs(slope - (r-projected.real)) < 1e-12
        rows.append([tick, r, np.log(len(theta)), abs(second), projected.real, projected.imag])
    rows = np.array(rows)
    assert len(rows) == 450 and np.all(np.diff(rows[:, 0]) == 1)
    return rows


def examples(data, horizon, clock, min_count):
    i = np.arange(5, len(data)-horizon)
    i = i[data[i, 2] >= np.log(min_count)]
    baseline = [data[i, 1], data[i-1, 1], data[i-5, 1], data[i, 2]]
    if clock:
        baseline.append(data[i, 0])
    features = np.column_stack(baseline + [data[i, 3:]])
    return i, features, data[i+horizon, 1] - data[i, 1]


def predict(train, test, strength):
    x, y = train
    u, v = test
    scale = x.std(axis=0)
    assert np.all(scale > 0)
    a = (x-x.mean(axis=0))/scale
    b = (u-x.mean(axis=0))/scale
    errors = [v]
    for extra in (None, -3, -2, -1):
        cols = list(range(x.shape[1]-3))
        if extra is not None:
            cols.append(extra)
        design = a[:, cols]
        beta = np.linalg.solve(design.T@design + strength*np.eye(len(cols)),
                               design.T@(y-y.mean()))
        errors.append(v-(y.mean()+b[:, cols]@beta))
    return np.sqrt(np.mean(np.square(errors), axis=1))


def evaluate(data, horizon, transfer, strength, min_count=1, clock=False):
    records = [examples(d, horizon, clock, min_count) for d in data]
    for j, (i, x, y) in enumerate(records):
        if transfer:
            train = tuple(np.concatenate([r[k] for l, r in enumerate(records) if l != j])
                          for k in (1, 2))
            test = x, y
        else:
            early = i+horizon < 300
            late = i >= 300
            assert max(i[early]+horizon) < min(i[late])
            train = x[early], y[early]
            test = x[late], y[late]
        scores = predict(train, test, strength)
        assert np.isfinite(scores).all()
        yield len(train[1]), len(test[1]), scores


def equal_magnitudes():
    # Exact Cartesian phases on the four axes, independent of the recordings.
    for counts, target in [((4, 2, 1, 1), 1/32), ((2, 0, 3, 3), 3/32)]:
        z = np.repeat([1, -1, 1j, -1j], counts)
        first = z.mean()
        second = (z*z).mean()
        assert first == 1/4 and abs(second) == 1/2
        slope = 2*(first.conjugate()*(1j*z*(first*z.conjugate()).imag).mean()).real
        assert slope == target == abs(first)**2-(first.conjugate()**2*second).real


def main(folder):
    equal_magnitudes()
    data = [trace(name, folder) for name in FILES]
    for name, d in zip(FILES, data, strict=True):
        diff = np.diff(d[:, 1])
        same = np.diff(d[:, 2]) == 0
        print(name, "down", np.sum(diff < -1e-12), len(diff),
              "unchanged count", np.sum((diff < -1e-12) & same), np.sum(same), file=sys.stderr)
    print("split, horizon, ridge, trace, min_count, train, test, persistence, baseline, magnitude, projection, quadrature")
    for split, transfer, clock in [("later", False, True), ("transfer", True, False),
                                   ("later-no-time", False, False)]:
        for h, penalty, minimum in [(5, 1, 1), (1, 1, 1), (10, 1, 1),
                                    (5, 0.1, 1), (5, 10, 1), (5, 1, 20)]:
            for j, (ntrain, ntest, scores) in enumerate(evaluate(data, h, transfer, penalty, minimum, clock)):
                print(split, h, penalty, "FKP"[j], minimum, ntrain, ntest,
                      *(f"{s:.7f}" for s in scores), sep=", ")


if __name__ == "__main__":
    main(Path(sys.argv[1]) if len(sys.argv) > 1 else None)
