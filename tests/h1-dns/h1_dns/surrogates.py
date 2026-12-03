"""Spectrum-preserving null ensembles matching ``Unification/PhaseCascade.lean``.

Implements:
1. ``phase_surrogate_field`` — Continuous Hermitian half-space phase randomisation
   (``PhaseCascade.phaseSurrogate``), preserving ``IsIncomp``, ``IsReal``, every mode's
   squared norm ``modeNormSq``, and ``fieldEnergy``, while annihilating expected cascade
   flux and expected triad separating commutator.
2. ``rademacher_surrogate_field`` — Rademacher half-space ``+-1`` sign-flip surrogate
   (``PhaseCascade.rademacherSurrogate``).
3. ``two_point_sign_symmetric`` — Exact two-point sign-symmetric ensemble ``{+u, -u}``
   (``PhaseCascade.twoPointSymmetricEnsemble`` / ``PhaseCascade.SignSymmetricEnsemble``).
4. ``gaussian_spectrum_matched_field`` — Centered Gaussian solenoidal sign-symmetric
   surrogate matching the exact shell energy spectrum ``E(k)``.
5. ``translate_field`` — Exact periodic spatial translation ``u_hat(k) -> exp(i k . s) u_hat(k)``
   (``Triads.translate``).
6. ``TriadSurrogateSampler`` — Fast exact triad-restricted sampler mathematically identical to
   applying ``phaseSurrogate`` or ``rademacherSurrogate`` to the entire ``N^3`` grid.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Tuple

import numpy as np

from .triads import (
    TriadSet,
    grid_wavevectors,
    is_pos_wave_array,
    leray_project_field,
    pos_rep,
    wave_sign,
)


def _nyquist_mask(N: int) -> np.ndarray:
    """Boolean mask of self-conjugate modes (``k == -k mod N``) on an ``N^3`` FFT grid."""
    kx, ky, kz, _ = grid_wavevectors(N)
    if N % 2 == 1:
        return (kx == 0) & (ky == 0) & (kz == 0)
    half = -(N // 2)
    sx = (kx == 0) | (kx == half)
    sy = (ky == 0) | (ky == half)
    sz = (kz == 0) | (kz == half)
    return sx & sy & sz


def translate_field(u_hat: np.ndarray, shift: Tuple[float, float, float] | np.ndarray) -> np.ndarray:
    """Apply spatial translation ``u_hat(k) -> exp(+i k . s) u_hat(k)``.

    Matches ``Unification.Triads.translate`` and ``Triads.phaseFactor``.
    Preserves ``IsIncomp``, ``IsReal`` (on non-Nyquist modes), ``fieldEnergy``,
    ``scaleFlux``, and every closed-triad response slice ``M_r(t)``.
    """
    u_hat = np.asarray(u_hat, dtype=np.complex128)
    s = np.asarray(shift, dtype=np.float64)
    if s.shape != (3,):
        raise ValueError(f"Expected 3-vector shift, got shape {s.shape}")
    N = u_hat.shape[0]
    kx, ky, kz, _ = grid_wavevectors(N)
    phase = kx * s[0] + ky * s[1] + kz * s[2]
    factor = np.exp(1j * phase)
    # Keep self-conjugate Nyquist modes real
    self_conj = _nyquist_mask(N)
    factor = np.where(self_conj, 1.0 + 0.0j, factor)
    return u_hat * factor[..., None]


def phase_surrogate_field(
    u_hat: np.ndarray, rng: np.random.Generator
) -> np.ndarray:
    """Continuous Hermitian phase-randomised surrogate on an ``N^3`` Fourier grid.

    Matches ``Unification.PhaseCascade.phaseSurrogate``:
    draws independent ``xi(k) ~ Uniform[0, 2*pi)`` on ``isPosWave(k)``, multiplies
    ``u_hat(k)`` by ``exp(+i xi(k))``, ``u_hat(-k)`` by ``exp(-i xi(k))``, and keeps
    ``k = 0`` (and self-conjugate Nyquist planes on even grids) multiplied by ``1``.

    Preserves ``Triads.IsIncomp`` (``phaseSurrogate_isIncomp``), ``Triads.IsReal``
    (``phaseSurrogate_isReal``), ``PhaseCascade.modeNormSq`` (``phaseSurrogate_modeNormSq``),
    and ``PhaseCascade.fieldEnergy`` (``phaseSurrogate_fieldEnergy``).
    """
    u_hat = np.asarray(u_hat, dtype=np.complex128)
    N = u_hat.shape[0]
    kx, ky, kz, _ = grid_wavevectors(N)
    ks = np.stack([kx, ky, kz], axis=-1)
    pos = is_pos_wave_array(ks)
    self_conj = _nyquist_mask(N)

    # Sample independent phase angles on the positive half-space
    xi = np.zeros((N, N, N), dtype=np.float64)
    active_pos = pos & (~self_conj)
    xi[active_pos] = rng.uniform(0.0, 2.0 * np.pi, size=int(np.sum(active_pos)))

    # Map -k indices via (-i) % N
    idx = np.arange(N)
    neg_idx = (-idx) % N
    xi_neg = xi[np.ix_(neg_idx, neg_idx, neg_idx)]

    factor = np.ones((N, N, N), dtype=np.complex128)
    factor[active_pos] = np.exp(1j * xi[active_pos])
    active_neg = (~pos) & (~self_conj)
    factor[active_neg] = np.exp(-1j * xi_neg[active_neg])
    return u_hat * factor[..., None]


def rademacher_surrogate_field(
    u_hat: np.ndarray, rng: np.random.Generator
) -> np.ndarray:
    """Rademacher half-space sign-flip surrogate on an ``N^3`` Fourier grid.

    Matches ``Unification.PhaseCascade.rademacherSurrogate``:
    special case of ``phaseSurrogate`` with ``xi(k) in {0, pi}`` (multiplying each antipodal
    pair ``{k, -k}`` by an independent uniform ``+1`` or ``-1``; ``k = 0`` unchanged).
    Preserves ``IsIncomp``, ``IsReal``, ``modeNormSq``, and ``fieldEnergy``.
    """
    u_hat = np.asarray(u_hat, dtype=np.complex128)
    N = u_hat.shape[0]
    kx, ky, kz, _ = grid_wavevectors(N)
    ks = np.stack([kx, ky, kz], axis=-1)
    pos = is_pos_wave_array(ks)
    self_conj = _nyquist_mask(N)

    signs = np.ones((N, N, N), dtype=np.float64)
    active_pos = pos & (~self_conj)
    signs[active_pos] = rng.choice(np.array([-1.0, 1.0]), size=int(np.sum(active_pos)))

    idx = np.arange(N)
    neg_idx = (-idx) % N
    signs_neg = signs[np.ix_(neg_idx, neg_idx, neg_idx)]

    active_neg = (~pos) & (~self_conj)
    signs[active_neg] = signs_neg[active_neg]
    # Note: for k = 0, self_conj is True so sign stays +1.
    return u_hat * signs[..., None]


def two_point_sign_symmetric(u_hat: np.ndarray) -> Tuple[Tuple[float, np.ndarray], Tuple[float, np.ndarray]]:
    """Exact two-point sign-symmetric ensemble ``{(1/2, +u), (1/2, -u)}``.

    Matches ``Unification.PhaseCascade.twoPointSymmetricEnsemble`` (an instance of
    ``PhaseCascade.SignSymmetricEnsemble``). Any odd functional — including ``scaleFlux``,
    ``M_r(t)``, and ``S(t)`` — has identically zero expectation under this ensemble while
    every mode's energy ``|u_hat(k)|^2`` is preserved identically.
    """
    u_arr = np.asarray(u_hat, dtype=np.complex128)
    return ((0.5, u_arr.copy()), (0.5, -u_arr.copy()))


def gaussian_spectrum_matched_field(
    u_hat: np.ndarray, rng: np.random.Generator
) -> np.ndarray:
    """Generate a centered Gaussian solenoidal real field with the same shell spectrum ``E(k)``.

    Models the centered Gaussian sign-symmetric ensemble of Kraichnan (1959) and
    ``Unification.PhaseCascade.SignSymmetricEnsemble``: zero-mean complex Gaussian
    amplitudes projected onto ``k . u = 0``, Hermitian-symmetrised, and rescaled per integer
    wavenumber shell to match ``u_hat``'s exact shell energy ``E(k)``.
    """
    u_hat = np.asarray(u_hat, dtype=np.complex128)
    N = u_hat.shape[0]
    _, _, _, k_sq = grid_wavevectors(N)
    kmag = np.rint(np.sqrt(k_sq)).astype(np.int64)

    # Real-space white Gaussian noise -> exact Hermitian symmetry upon FFT
    g_phys = rng.standard_normal((N, N, N, 3))
    g_hat = leray_project_field(np.fft.ifftn(g_phys, axes=(0, 1, 2)), zero_mean=True)

    e_target = np.bincount(
        kmag.ravel(), weights=np.sum(np.abs(u_hat) ** 2, axis=-1).ravel()
    )
    e_curr = np.bincount(
        kmag.ravel(), weights=np.sum(np.abs(g_hat) ** 2, axis=-1).ravel(), minlength=len(e_target)
    )
    scale_shell = np.where(e_curr > 0.0, np.sqrt(e_target / np.where(e_curr > 0.0, e_curr, 1.0)), 0.0)
    return g_hat * scale_shell[kmag][..., None]


@dataclass
class TriadSurrogateSampler:
    """Exact fast surrogate sampler restricted to the unique modes of a ``TriadSet``.

    Because ``PhaseCascade.phaseSurrogate`` and ``PhaseCascade.rademacherSurrogate`` act
    pointwise on each antipodal pair ``{k, -k}`` via ``exp(i * waveSign(k) * xi(posRep(k)))``,
    sampling ``xi`` on the ``M`` distinct canonical half-space representatives ``posRep(k)``
    appearing in ``triads`` yields the **exact same joint distribution** of surrogate triad
    modes as transforming the full ``N^3`` grid, in ``O(N_T)`` time even for ``N = 256``.
    """

    n_unique: int
    rep1: np.ndarray  # (N_T,) int64 index into unique posRep table
    rep2: np.ndarray
    rep3: np.ndarray
    sgn1: np.ndarray  # (N_T,) int8 in {-1, +1}
    sgn2: np.ndarray
    sgn3: np.ndarray

    @classmethod
    def from_triads(cls, triads: TriadSet) -> "TriadSurrogateSampler":
        rep_map: dict[Tuple[int, int, int], int] = {}

        def encode(k_arr: np.ndarray) -> Tuple[np.ndarray, np.ndarray]:
            reps = np.empty(k_arr.shape[0], dtype=np.int64)
            sgns = np.empty(k_arr.shape[0], dtype=np.int8)
            for i in range(k_arr.shape[0]):
                kt = (int(k_arr[i, 0]), int(k_arr[i, 1]), int(k_arr[i, 2]))
                pr = pos_rep(kt)
                idx = rep_map.get(pr)
                if idx is None:
                    idx = len(rep_map)
                    rep_map[pr] = idx
                reps[i] = idx
                sgns[i] = wave_sign(kt)
            return reps, sgns

        rep1, sgn1 = encode(triads.k1)
        rep2, sgn2 = encode(triads.k2)
        rep3, sgn3 = encode(triads.k3)
        return cls(
            n_unique=len(rep_map),
            rep1=rep1,
            rep2=rep2,
            rep3=rep3,
            sgn1=sgn1,
            sgn2=sgn2,
            sgn3=sgn3,
        )

    def sample_phase_triad_factors(
        self, rng: np.random.Generator, n_surrogates: int
    ) -> np.ndarray:
        """Sample complex triad phase multipliers ``exp(i (s1 xi1 + s2 xi2 + s3 xi3))``.

        Returns shape ``(n_surrogates, N_T)`` complex128.
        Matches ``PhaseCascade.phaseSurrogate`` exactly.
        """
        xi = rng.uniform(0.0, 2.0 * np.pi, size=(n_surrogates, self.n_unique))
        theta = (
            xi[:, self.rep1] * self.sgn1[None, :]
            + xi[:, self.rep2] * self.sgn2[None, :]
            + xi[:, self.rep3] * self.sgn3[None, :]
        )
        return np.exp(1j * theta)

    def sample_rademacher_triad_factors(
        self, rng: np.random.Generator, n_surrogates: int
    ) -> np.ndarray:
        """Sample Rademacher triad sign multipliers ``sigma1 * sigma2 * sigma3 in {-1, +1}``.

        Returns shape ``(n_surrogates, N_T)`` float64.
        Matches ``PhaseCascade.rademacherSurrogate`` exactly.
        """
        sigma = rng.choice(
            np.array([-1.0, 1.0], dtype=np.float64),
            size=(n_surrogates, self.n_unique),
        )
        return sigma[:, self.rep1] * sigma[:, self.rep2] * sigma[:, self.rep3]
