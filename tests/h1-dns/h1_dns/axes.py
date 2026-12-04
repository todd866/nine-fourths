"""Axis order for JHTDB cutouts, and the divergence check that verifies it.

JHTDB (givernylocal) returns a velocity cutout as an array of shape (z, y, x, 3) whose last axis holds
the components (ux, uy, uz). The analysis indexes array axis a as coordinate a. `to_xyz` reorders the
three spatial axes to (x, y, z) and leaves the component axis as it is, so component a is still the
velocity along coordinate a.

The check (PREREGISTRATION.md, amendment 2; VALIDATION_RESULTS.md, run 1 data-format correction) is the
low-k relative divergence: for an incompressible field in the right order it is near 0; in the wrong order
it is of order 1 (run 1: 0.90 as fetched, 0.007 reordered). A frame above 0.02 is excluded.
"""
from __future__ import annotations

import numpy as np

DIVERGENCE_LIMIT = 0.02
DIVERGENCE_KMAX = 24


def to_xyz(u_zyx: np.ndarray) -> np.ndarray:
    """Reorder a (z, y, x, 3) cutout to (x, y, z, 3); components stay (ux, uy, uz)."""
    u = np.asarray(u_zyx)
    if u.ndim != 4 or u.shape[-1] != 3:
        raise ValueError(f"expected shape (Nz, Ny, Nx, 3), got {u.shape}")
    return np.ascontiguousarray(u.transpose(2, 1, 0, 3))


def low_k_relative_divergence(u_xyz: np.ndarray, kmax: float = DIVERGENCE_KMAX) -> float:
    """sqrt(sum |k . u_hat|^2) / sqrt(sum |k|^2 |u_hat|^2) over 0 < |k| <= kmax (integer wavenumbers).

    For a field indexed (x, y, z, component) on a periodic cube. 0 for an exactly divergence-free
    field, at most 1.
    """
    u = np.asarray(u_xyz, dtype=np.float64)
    if u.ndim != 4 or u.shape[-1] != 3:
        raise ValueError(f"expected shape (Nx, Ny, Nz, 3), got {u.shape}")
    ks = [np.fft.fftfreq(n, d=1.0 / n) for n in u.shape[:3]]
    kx, ky, kz = np.meshgrid(*ks, indexing="ij")
    uh = [np.fft.fftn(u[..., a]) for a in range(3)]
    k2 = kx**2 + ky**2 + kz**2
    band = (k2 > 0) & (k2 <= kmax**2)
    div = kx * uh[0] + ky * uh[1] + kz * uh[2]
    num = np.sum(np.abs(div[band]) ** 2)
    den = np.sum(k2[band] * (np.abs(uh[0][band]) ** 2 + np.abs(uh[1][band]) ** 2 + np.abs(uh[2][band]) ** 2))
    if den == 0:
        return 0.0
    return float(np.sqrt(num / den))
