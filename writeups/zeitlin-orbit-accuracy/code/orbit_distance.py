"""Compute best unitary-orbit errors and the continuum cubic trace coefficient."""

import argparse
import csv
from fractions import Fraction
from itertools import product
import json
from pathlib import Path
import platform

import numpy as np


SIZES = (15, 23, 31, 47, 63, 95, 127)
TIME = 0.08
REFERENCE_RUNS = ((195, 80), (225, 160))
WITNESS = ((1, 0), (0, 1), (1, 2))
STATIONARY = ((1, 0), (0, 1))
DEFAULT_RESULTS = Path(__file__).resolve().parents[1] / "results"


def exact_witness():
    modes = WITNESS + tuple((-x, -y) for x, y in WITNESS)
    tendency, hessian_sum, pair_count = {}, {}, {}
    for p, q in product(modes, repeat=2):
        d = p[0]*q[1] - p[1]*q[0]
        k = p[0]+q[0], p[1]+q[1]
        tendency[k] = tendency.get(k, 0) + Fraction(d, p[0]**2+p[1]**2)
        hessian_sum[k] = hessian_sum.get(k, 0) + d**2
        pair_count[k] = pair_count.get(k, 0) + 1
    slope = 3*sum(v*hessian_sum.get((-x, -y), 0) for (x, y), v in tendency.items())
    moment2 = pair_count[0, 0]
    moment4 = sum(v*pair_count[-x, -y] for (x, y), v in pair_count.items())
    if (slope, moment2, moment4) != (Fraction(48, 5), 6, 114):
        raise AssertionError("exact Fourier witness has changed")
    return {"J_prime_at_zero": str(slope), "moment2": moment2, "moment4": moment4,
            "variance_of_squared_vorticity": moment4-moment2**2}


def initial(grid, positive_modes):
    w = np.zeros((grid, grid), dtype=np.complex128)
    for x, y in positive_modes:
        w[x, y] = w[-x, -y] = 1.0
    return w


def wave_numbers(grid):
    freq = np.rint(np.fft.fftfreq(grid)*grid).astype(int)
    return freq[:, None], freq[None, :]


def reference(grid, steps, modes):
    x, y = wave_numbers(grid)
    radius = x*x + y*y
    inv = np.divide(1.0, radius, where=radius > 0, out=np.zeros_like(radius, dtype=float))
    mask = np.maximum(abs(x), abs(y)) <= (grid-1)//3

    def derivative(w):
        psi = inv*w
        kernels = np.stack((1j*x*psi, 1j*y*psi, 1j*x*w, 1j*y*w))
        px, py, wx, wy = np.fft.ifft2(kernels, axes=(-2, -1), norm="forward").real
        return mask*np.fft.fft2(py*wx - px*wy, norm="forward")

    w = initial(grid, modes)
    step = TIME/steps
    for _ in range(steps):
        k1 = derivative(w)
        k2 = derivative(w + (step/2)*k1)
        k3 = derivative(w + (step/2)*k2)
        k4 = derivative(w + step*k3)
        w += (step/6)*(k1+2*k2+2*k3+k4)
    return w


def project(w, n):
    half = n//2
    if n % 2 == 0 or len(w) < n:
        raise ValueError("projection requires an odd target side no larger than the reference grid")
    keys = np.arange(-half, half+1)
    target = np.empty((n, n), dtype=w.dtype)
    target[np.ix_(keys, keys)] = w[np.ix_(keys, keys)]
    return target


def eigenvalues(w, n):
    """Columns of D_(a,b)=exp(-2*pi*i*a*b/n) U^(2a) V^b, summed over a by FFT."""
    cols = np.arange(n)
    series = np.fft.ifft(project(w, n), axis=0, norm="forward")
    matrix = np.empty((n, n), dtype=np.complex128)
    for b in range(n):
        matrix[(cols+b) % n, cols] = series[(2*cols+b) % n, b]
    if np.max(np.abs(matrix-matrix.conj().T)) > 2e-12:
        raise AssertionError("Weyl matrix lost Hermitian symmetry")
    return np.linalg.eigvalsh(matrix)


def cubic_correction(w):
    """2 mean(w det Hess(w)); the retained bandwidth gives an exact cubic mean on this grid."""
    x, y = wave_numbers(len(w))
    fields = np.stack((w, -x*x*w, -y*y*w, -x*y*w))
    v, xx, yy, xy = np.fft.ifft2(fields, axes=(-2, -1), norm="forward").real
    return 2*np.mean(v*(xx*yy-xy*xy))


def compute():
    meta = {"exact": exact_witness(), "time": TIME, "reference_runs": REFERENCE_RUNS,
            "python": platform.python_version(), "numpy": np.__version__}
    (coarse_grid, coarse_steps), (fine_grid, fine_steps) = REFERENCE_RUNS
    if (coarse_grid-1)//3 < max(SIZES)//2:
        raise AssertionError("coarse reference does not cover the largest projection")
    coarse = reference(coarse_grid, coarse_steps, WITNESS)
    fine = reference(fine_grid, fine_steps, WITNESS)
    stationary = reference(fine_grid, fine_steps, STATIONARY)
    start = initial(fine_grid, WITNESS)
    control_start = initial(fine_grid, STATIONARY)
    meta["cubic_limit"] = float(-(cubic_correction(fine)-cubic_correction(start))/2)
    meta["coarse_cubic_limit"] = float(-(cubic_correction(coarse) -
                                         cubic_correction(initial(coarse_grid, WITNESS)))/2)
    rows = []
    for n in SIZES:
        h = 2*np.pi/n
        lam0, lam = eigenvalues(start, n), eigenvalues(fine, n)
        delta = lam-lam0
        distance = np.linalg.norm(delta)/np.sqrt(n)
        # Difference of cubes without subtracting two nearly equal cubes.
        drift = np.mean(delta*(lam*lam + lam*lam0 + lam0*lam0))
        difference = np.linalg.norm(project(fine, n)-project(coarse, n))
        control = np.linalg.norm(eigenvalues(stationary, n)-eigenvalues(control_start, n))/np.sqrt(n)
        rows.append({"N": n, "h": h, "orbit_distance": distance, "orbit_over_h2": distance/h**2,
                     "cubic_drift_over_h2": drift/h**2, "reference_difference_l2": difference,
                     "stationary_orbit_distance": control})
    if max(row["reference_difference_l2"] for row in rows) > 2e-9:
        raise AssertionError("Euler refinement discrepancy exceeds the reporting tolerance")
    if max(row["stationary_orbit_distance"] for row in rows) > 2e-12:
        raise AssertionError("single-shell stationary control moved")
    return rows, meta


def write_data(directory, rows, meta):
    with (directory/"orbit_distance.csv").open("w", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=rows[0].keys(), lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
    (directory/"experiment.json").write_text(json.dumps(meta, indent=2)+"\n")


def render(directory):
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    from matplotlib.ticker import ScalarFormatter

    with (directory/"orbit_distance.csv").open(newline="") as stream:
        rows = [{key: float(v) for key, v in row.items()} for row in csv.DictReader(stream)]
    meta = json.loads((directory/"experiment.json").read_text())
    n = np.array([row["N"] for row in rows])
    d = np.array([row["orbit_distance"] for row in rows])
    trace = np.array([row["cubic_drift_over_h2"] for row in rows])

    plt.rcParams.update({"font.family": "DejaVu Serif", "font.size": 8,
                         "mathtext.fontset": "dejavuserif", "pdf.fonttype": 42,
                         "axes.spines.top": False, "axes.spines.right": False})
    fig, (left, right) = plt.subplots(1, 2, figsize=(5.8, 2.35), layout="constrained")
    # Slope guide anchored at the last distance. It is not a regression.
    left.loglog(n, d[-1]*(n[-1]/n)**2, "--", color="0.48", label=r"$N^{-2}$ guide")
    left.loglog(n, d, "o-", color="#225985", lw=1.2, ms=3.4, label="Orbit distance")
    left.set_ylabel("Normalized orbit distance")
    left.legend(frameon=False, fontsize=7, loc="lower left")
    right.axhline(meta["cubic_limit"], color="0.4", ls="--", lw=1.2, label="Continuum coefficient")
    right.semilogx(n, trace, "s-", color="#9b462d", lw=1.2, ms=3.3, label="Matrix moment")
    right.set_ylabel(r"Signed cubic defect divided by $h^2$")
    right.legend(frameon=False, fontsize=7, loc="upper right")
    for ax in (left, right):
        ax.set_xlabel("Matrix side $N$")
        ax.set_xticks([15, 31, 63, 127])
        ax.xaxis.set_major_formatter(ScalarFormatter())
        ax.tick_params(which="minor", labelbottom=False)
    fig.savefig(directory/"orbit_diagnostics.pdf",
                metadata={"CreationDate": None, "ModDate": None, "Title": "Orbit distance and cubic trace defect"})
    plt.close(fig)
    with (directory/"orbit_rows.tex").open("w") as out:
        out.write(r"""\begin{tabular}{r r r r}
\hline
\(N\) & \(d_N\) & \(d_N/h^2\) & \(c_N/h^2\)\\
\hline
""")
        for row in rows:
            mantissa, exponent = format(row["orbit_distance"], ".5e").split("e")
            out.write(f'{int(row["N"])} & ${mantissa}\\times 10^{{{int(exponent)}}}$ & '
                      f'{row["orbit_over_h2"]:.6f} & {row["cubic_drift_over_h2"]:.6f} '
                      + r"\\" + "\n")
        out.write("\\hline\n\\end{tabular}\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--results", type=Path, default=DEFAULT_RESULTS)
    parser.add_argument("--plot-only", action="store_true", help="regenerate table and PDF from archived data")
    args = parser.parse_args()
    args.results.mkdir(exist_ok=True, parents=True)
    if not args.plot_only:
        rows, metadata = compute()
        import matplotlib
        metadata["matplotlib"] = matplotlib.__version__
        write_data(args.results, rows, metadata)
    render(args.results)
