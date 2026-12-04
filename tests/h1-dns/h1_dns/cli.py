"""Command-line entrypoint for running the pre-registered H1 separating-test assay on a 3D field.

Supports ``.npz`` (expects array key ``u`` or ``velocity`` of shape ``(N, N, N, 3)``),
``.npy`` (shape ``(N, N, N, 3)``), and HDF5 ``.h5`` cutouts (if ``h5py`` is installed,
including JHTDB ``Velocity_XXXX`` datasets of shape ``(N, N, N, 3)``).
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
from typing import Tuple

import numpy as np
from scipy.signal.windows import tukey

from .stats import H1TestConfig, evaluate_h1_test


def load_velocity_field(path: Path, dataset_key: str | None = None) -> Tuple[np.ndarray, bool]:
    """Load a 3D velocity field of shape ``(N, N, N, 3)``.

    Returns ``(array, is_fourier)``.
    """
    suffix = path.suffix.lower()
    if suffix == ".npy":
        arr = np.load(path)
        return np.asarray(arr), False

    if suffix == ".npz":
        with np.load(path) as data:
            if dataset_key is not None:
                arr = data[dataset_key]
                is_f = dataset_key == "u_hat"
            elif "u" in data:
                arr = data["u"]
                is_f = False
                if "dataset" in data and "axes" not in data:
                    # Saved by fetch_jhtdb.py before it reordered axes: still JHTDB's (z, y, x, 3).
                    from .axes import to_xyz

                    print(f"{path}: legacy JHTDB cutout in (z, y, x) order; reordering to (x, y, z).")
                    arr = to_xyz(arr)
            elif "velocity" in data:
                arr = data["velocity"]
                is_f = False
            elif "u_hat" in data:
                arr = data["u_hat"]
                is_f = True
            else:
                keys = list(data.keys())
                raise KeyError(f"Could not find 'u', 'velocity', or 'u_hat' in {path}; keys={keys}")
            return np.asarray(arr), is_f

    if suffix in (".h5", ".hdf5"):
        try:
            import h5py  # type: ignore
        except ImportError as exc:
            raise ImportError(
                "Loading HDF5 (.h5) files requires 'h5py'; convert to .npz or install h5py."
            ) from exc
        with h5py.File(path, "r") as f:
            if dataset_key is not None:
                arr = f[dataset_key][...]
            else:
                vel_keys = [k for k in f.keys() if k.lower().startswith("velocity")]
                if not vel_keys:
                    raise KeyError(
                        f"No Velocity* dataset found in {path}; available keys={list(f.keys())}. "
                        "Specify --key explicitly."
                    )
                arr = f[vel_keys[0]][...]
        # The analysis takes array axis a as coordinate a, with components (ux, uy, uz). HDF5 files are
        # returned as stored: a raw JHTDB array is (z, y, x, 3) and must be reordered with
        # h1_dns.axes.to_xyz first (fetch_jhtdb.py output is already reordered). In the wrong order a
        # field looks ~90% compressible (run 1 check; h1_dns.axes.low_k_relative_divergence).
        arr = np.asarray(arr, dtype=np.float64)
        if arr.ndim == 5 and arr.shape[0] == 1:
            arr = arr[0]
        return arr, False

    raise ValueError(f"Unsupported input format '{suffix}' for {path}; expected .npz, .npy, or .h5")


def apply_3d_tukey_window(u_phys: np.ndarray, alpha: float) -> np.ndarray:
    """Apply a smooth 3D separable Tukey taper for non-periodic sub-cube cutouts."""
    if alpha <= 0.0:
        return u_phys
    N = u_phys.shape[0]
    w1d = tukey(N, alpha=alpha)
    w3d = w1d[:, None, None] * w1d[None, :, None] * w1d[None, None, :]
    # Zero mean before tapering to avoid injecting spurious low-k energy
    u0 = u_phys - np.mean(u_phys, axis=(0, 1, 2), keepdims=True)
    return u0 * w3d[..., None]


def build_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(
        description="Run the pre-registered H1 separating-test & bicoherence assay on a 3D velocity field."
    )
    p.add_argument("input_path", type=Path, help="Path to 3D velocity field (.npz, .npy, or .h5)")
    p.add_argument("--key", type=str, default=None, help="Optional dataset key inside .npz or .h5")
    p.add_argument("--k-min", type=float, default=4.0, help="Lower wavenumber band edge (default: 4.0)")
    p.add_argument("--k-max", type=float, default=24.0, help="Upper wavenumber band edge (default: 24.0)")
    p.add_argument("--n-triads", type=int, default=2000, help="Number of canonical closed triads (default: 2000)")
    p.add_argument("--n-surrogates", type=int, default=500, help="Surrogates per null ensemble (default: 500)")
    p.add_argument("--alpha", type=float, default=0.01, help="Pre-registered significance level (default: 0.01)")
    p.add_argument("--z-floor", type=float, default=3.0, help="Minimum |z| effect-size floor (default: 3.0)")
    p.add_argument("--triad-seed", type=int, default=20261204, help="RNG seed for triad selection")
    p.add_argument("--phase-seed", type=int, default=100001, help="RNG seed for phase-randomised surrogates")
    p.add_argument("--sign-seed", type=int, default=200001, help="RNG seed for sign-symmetric surrogates")
    p.add_argument(
        "--tukey-alpha",
        type=float,
        default=0.0,
        help="Optional 3D Tukey taper alpha in (0, 1] for non-periodic sub-cubes (default: 0.0, off)",
    )
    p.add_argument(
        "--skip-scale-flux",
        action="store_true",
        help="Skip full-grid FFT scale-flux diagnostic (faster on 256^3 grids)",
    )
    p.add_argument("--json-out", type=Path, default=None, help="Optional path to write full JSON result")
    return p


def main(argv: list[str] | None = None) -> int:
    args = build_parser().parse_args(argv)
    arr, is_fourier = load_velocity_field(args.input_path, dataset_key=args.key)
    if args.tukey_alpha > 0.0:
        if is_fourier:
            raise ValueError("--tukey-alpha cannot be applied to Fourier-space input")
        arr = apply_3d_tukey_window(arr, alpha=args.tukey_alpha)

    cfg = H1TestConfig(
        k_min=args.k_min,
        k_max=args.k_max,
        n_triads=args.n_triads,
        n_surrogates=args.n_surrogates,
        alpha=args.alpha,
        z_floor=args.z_floor,
        triad_seed=args.triad_seed,
        phase_seed=args.phase_seed,
        sign_seed=args.sign_seed,
        compute_scale_flux=not args.skip_scale_flux,
    )
    result = evaluate_h1_test(arr, cfg, is_fourier=is_fourier)
    print(result.format_summary(label=str(args.input_path)))
    if args.json_out is not None:
        args.json_out.parent.mkdir(parents=True, exist_ok=True)
        args.json_out.write_text(json.dumps(result.to_dict(), indent=2) + "\n", encoding="utf-8")
        print(f"\nWrote JSON result to {args.json_out}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
