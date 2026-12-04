"""Axis order of JHTDB cutouts: the reorder the validation report describes, and its divergence check."""

from __future__ import annotations

import numpy as np

from h1_dns.axes import DIVERGENCE_LIMIT, low_k_relative_divergence, to_xyz
from h1_dns.cli import load_velocity_field


def _solenoidal_xyz(n: int = 32, seed: int = 0) -> np.ndarray:
    """A random divergence-free field indexed (x, y, z, component), anisotropic so axis order matters."""
    rng = np.random.default_rng(seed)
    k = np.fft.fftfreq(n, d=1.0 / n)
    kx, ky, kz = np.meshgrid(k, k, k, indexing="ij")
    k2 = kx**2 + ky**2 + kz**2
    k2[0, 0, 0] = 1.0
    # Unequal spectra per component break the symmetry between orderings.
    uh = [np.fft.fftn(rng.standard_normal((n, n, n)) * s) for s in (1.0, 0.3, 2.0)]
    div = (kx * uh[0] + ky * uh[1] + kz * uh[2]) / k2
    keep = (np.abs(kx) < n / 2) & (np.abs(ky) < n / 2) & (np.abs(kz) < n / 2)  # drop Nyquist planes
    uh = [(uh[0] - kx * div) * keep, (uh[1] - ky * div) * keep, (uh[2] - kz * div) * keep]
    return np.stack([np.real(np.fft.ifftn(c)) for c in uh], axis=-1)


def test_solenoidal_field_passes_in_xyz_order():
    u = _solenoidal_xyz()
    assert low_k_relative_divergence(u) < 1e-10


def test_jhtdb_order_fails_until_reordered():
    u_xyz = _solenoidal_xyz()
    u_zyx = u_xyz.transpose(2, 1, 0, 3)  # how JHTDB delivers it
    assert low_k_relative_divergence(u_zyx) > DIVERGENCE_LIMIT
    back = to_xyz(u_zyx)
    np.testing.assert_array_equal(back, u_xyz)
    assert low_k_relative_divergence(back) < DIVERGENCE_LIMIT


def test_loader_reorders_legacy_fetcher_files(tmp_path):
    u_xyz = _solenoidal_xyz(16, seed=1)
    legacy = tmp_path / "legacy.npz"
    np.savez(legacy, u=u_xyz.transpose(2, 1, 0, 3), dataset="isotropic1024coarse")
    arr, is_f = load_velocity_field(legacy)
    assert not is_f
    np.testing.assert_allclose(arr, u_xyz)

    current = tmp_path / "current.npz"
    np.savez(current, u=u_xyz, dataset="isotropic1024coarse", axes="xyz")
    arr2, _ = load_velocity_field(current)
    np.testing.assert_allclose(arr2, u_xyz)
