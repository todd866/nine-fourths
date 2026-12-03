"""Fourier triad algebra, response slices, separating test, bicoherence, and scale flux.

Every definition in this module mirrors the Lean 4 formalisations in:
- ``lean/mathlib/Whole/SeparatingTest.lean``
- ``lean/mathlib/Unification/Triads.lean``
- ``lean/mathlib/Unification/PhaseCascade.lean``

Fourier Convention (matching ``Unification.Triads`` and ``Unification.PhaseCascade``):
On a periodic ``N^3`` grid over ``[0, 2*pi)^3`` with ``x_j = 2*pi*n_j / N``:
    u_hat(k) = (1 / N^3) sum_n u(x_n) exp(+i k . x_n) = np.fft.ifftn(u, axes=(0, 1, 2))
    u(x_n)   = sum_k u_hat(k) exp(-i k . x_n)         = np.fft.fftn(u_hat, axes=(0, 1, 2))

Under this convention:
- Reality condition (``Triads.IsReal``): ``u_hat(-k) = conj(u_hat(k))``.
- Incompressibility (``Triads.IsIncomp``): ``k . u_hat(k) = 0``.
- Spatial translation ``u'(x) = u(x - s)`` gives ``u_hat'(k) = exp(+i k . s) u_hat(k)``
  (``Triads.translate``).
- The incompressible 3D Navier-Stokes PDE ``du/dt + (u . grad)u = -grad p + nu lap u`` becomes
  ``du_hat(k)/dt = P_k(sum_{p+q=k} i (u_hat(p) . q) u_hat(q)) - nu |k|^2 u_hat(k)``
  matching ``Triads.navierQuad``, ``Triads.viscousTerm``, and ``PhaseCascade.highScalePower``
  with identical signs.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Iterable, Tuple

import numpy as np


# ---------------------------------------------------------------------------
# Half-space orientation predicates (Unification.PhaseCascade)
# ---------------------------------------------------------------------------


def is_pos_wave(k: Tuple[int, int, int] | np.ndarray) -> bool:
    """Canonical lexicographic positive half-space predicate on Z^3 \\ {0}.

    Matches ``Unification.PhaseCascade.isPosWave``:
        ``0 < k_0`` or (``k_0 = 0`` and (``0 < k_1`` or (``k_1 = 0`` and ``0 < k_2``))).
    """
    k0, k1, k2 = int(k[0]), int(k[1]), int(k[2])
    return (k0 > 0) or (k0 == 0 and (k1 > 0 or (k1 == 0 and k2 > 0)))


def wave_sign(k: Tuple[int, int, int] | np.ndarray) -> int:
    """Orientation sign ``+1``, ``-1``, or ``0`` relative to the positive half-space.

    Matches ``Unification.PhaseCascade.waveSign``.
    """
    k0, k1, k2 = int(k[0]), int(k[1]), int(k[2])
    if k0 == 0 and k1 == 0 and k2 == 0:
        return 0
    return 1 if is_pos_wave((k0, k1, k2)) else -1


def pos_rep(k: Tuple[int, int, int] | np.ndarray) -> Tuple[int, int, int]:
    """Canonical positive half-space representative of the antipodal pair ``{k, -k}``.

    Matches ``Unification.PhaseCascade.posRep``.
    """
    k0, k1, k2 = int(k[0]), int(k[1]), int(k[2])
    if is_pos_wave((k0, k1, k2)):
        return (k0, k1, k2)
    return (-k0, -k1, -k2)


def is_pos_wave_array(ks: np.ndarray) -> np.ndarray:
    """Vectorised version of ``Unification.PhaseCascade.isPosWave`` for shape ``(..., 3)``."""
    k0 = ks[..., 0]
    k1 = ks[..., 1]
    k2 = ks[..., 2]
    return (k0 > 0) | ((k0 == 0) & ((k1 > 0) | ((k1 == 0) & (k2 > 0))))


def wave_sign_array(ks: np.ndarray) -> np.ndarray:
    """Vectorised version of ``Unification.PhaseCascade.waveSign`` for shape ``(..., 3)``."""
    pos = is_pos_wave_array(ks)
    neg = is_pos_wave_array(-ks)
    return pos.astype(np.int8) - neg.astype(np.int8)


def pos_rep_array(ks: np.ndarray) -> np.ndarray:
    """Vectorised version of ``Unification.PhaseCascade.posRep`` for shape ``(..., 3)``."""
    pos = is_pos_wave_array(ks)[..., None]
    return np.where(pos, ks, -ks)


# ---------------------------------------------------------------------------
# 3D Periodic Fourier Transforms & Grid Wavenumbers
# ---------------------------------------------------------------------------


def grid_wavevectors(N: int) -> Tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    """Integer wavevector grids ``(kx, ky, kz, k_sq)`` for an ``N^3`` periodic box.

    Uses standard FFT ordering ``0, 1, ..., N//2 - 1, -N//2, ..., -1`` for even ``N``.
    """
    k1d = np.fft.fftfreq(N, d=1.0 / N).astype(np.int64)
    kx, ky, kz = np.meshgrid(k1d, k1d, k1d, indexing="ij")
    k_sq = kx * kx + ky * ky + kz * kz
    return kx, ky, kz, k_sq


def to_fourier(u_phys: np.ndarray) -> np.ndarray:
    """Transform a 3D periodic velocity field ``u(x)`` of shape ``(N, N, N, 3)`` to Fourier modes.

    Uses the exact ``Unification.Triads`` convention:
        ``u_hat(k) = (1 / N^3) sum_n u(x_n) exp(+i k . x_n) = ifftn(u)``.
    """
    u_phys = np.asarray(u_phys, dtype=np.float64)
    if u_phys.ndim != 4 or u_phys.shape[3] != 3 or not (
        u_phys.shape[0] == u_phys.shape[1] == u_phys.shape[2]
    ):
        raise ValueError(f"Expected velocity field shape (N, N, N, 3), got {u_phys.shape}")
    return np.fft.ifftn(u_phys, axes=(0, 1, 2))


def to_physical(u_hat: np.ndarray) -> np.ndarray:
    """Inverse transform Fourier modes ``u_hat(k)`` of shape ``(N, N, N, 3)`` to real space.

    Uses the exact ``Unification.Triads`` convention:
        ``u(x_n) = sum_k u_hat(k) exp(-i k . x_n) = Re(fftn(u_hat))``.
    """
    u_hat = np.asarray(u_hat, dtype=np.complex128)
    return np.fft.fftn(u_hat, axes=(0, 1, 2)).real


def enforce_hermitian_symmetry(u_hat: np.ndarray) -> np.ndarray:
    """Project a Fourier mode array onto exact ``Triads.IsReal`` (``u_hat(-k) = conj(u_hat(k))``).

    Equivalent to taking the real part in physical space and transforming back, which
    handles Nyquist planes automatically on even grids.
    """
    return to_fourier(to_physical(u_hat))


def leray_project_vec(k: np.ndarray, v: np.ndarray) -> np.ndarray:
    """Single-wavevector Leray projection ``P_k(v) = v - ((k . v) / |k|^2) k``.

    Matches ``Unification.Triads.leray`` (with ``P_0(v) = v``).
    """
    k_arr = np.asarray(k, dtype=np.float64)
    v_arr = np.asarray(v, dtype=np.complex128)
    ksq = float(np.dot(k_arr, k_arr))
    if ksq == 0.0:
        return v_arr.copy()
    return v_arr - (np.dot(k_arr, v_arr) / ksq) * k_arr


def leray_project_field(u_hat: np.ndarray, zero_mean: bool = True) -> np.ndarray:
    """Apply exact Fourier-space Leray projection ``Triads.leray`` to a full ``(N, N, N, 3)`` field."""
    u_hat = np.asarray(u_hat, dtype=np.complex128)
    N = u_hat.shape[0]
    kx, ky, kz, k_sq = grid_wavevectors(N)
    k_dot_u = kx * u_hat[..., 0] + ky * u_hat[..., 1] + kz * u_hat[..., 2]
    inv_ksq = np.where(k_sq > 0, 1.0 / np.where(k_sq > 0, k_sq, 1), 0.0)
    factor = k_dot_u * inv_ksq
    out = u_hat.copy()
    out[..., 0] -= factor * kx
    out[..., 1] -= factor * ky
    out[..., 2] -= factor * kz
    if zero_mean:
        out[0, 0, 0, :] = 0.0
    return out


def field_energy(u_hat: np.ndarray) -> float:
    """Kinetic energy ``(1/2) sum_k |u_hat(k)|^2``.

    Matches ``Unification.PhaseCascade.fieldEnergy`` and ``modeNormSq``.
    """
    return 0.5 * float(np.sum(np.abs(u_hat) ** 2))


def shell_spectrum(u_hat: np.ndarray) -> Tuple[np.ndarray, np.ndarray]:
    """Isotropic shell energy spectrum ``E(k_bin)`` for integer shells ``round(|k|)``."""
    N = u_hat.shape[0]
    _, _, _, k_sq = grid_wavevectors(N)
    kmag = np.rint(np.sqrt(k_sq)).astype(np.int64)
    e_mode = 0.5 * np.sum(np.abs(u_hat) ** 2, axis=-1)
    k_max = int(kmag.max())
    bins = np.arange(k_max + 1, dtype=np.int64)
    spec = np.bincount(kmag.ravel(), weights=e_mode.ravel(), minlength=k_max + 1)
    return bins, spec


# ---------------------------------------------------------------------------
# Pseudo-spectral Navier-Stokes Nonlinearity & Scale Flux
# (Unification.Triads.navierQuad, Unification.PhaseCascade.scaleFlux)
# ---------------------------------------------------------------------------


def dealias_mask(N: int) -> np.ndarray:
    """Spherical 2/3-rule dealiasing mask ``|k| < N / 3``."""
    _, _, _, k_sq = grid_wavevectors(N)
    k_cut_sq = (N / 3.0) ** 2
    return k_sq < k_cut_sq - 1e-12


def navier_quad_pseudospectral(
    a_hat: np.ndarray,
    b_hat: np.ndarray,
    dealias: bool = True,
) -> np.ndarray:
    """Compute ``Triads.navierQuad`` ``N_k(a, b) = P_k(sum_{p+q=k} i (a(p) . q) b(q))``.

    Evaluated in ``O(N^3 log N)`` via FFTs using the exact Lean sign convention
    ``u(x) = sum_k u_hat(k) exp(-i k . x)``, where ``grad b(x)`` has Fourier modes
    ``-i q b_hat(q)``, so ``-(a . grad) b`` has Fourier modes ``+i (a(p) . q) b(q)``.
    """
    N = a_hat.shape[0]
    kx, ky, kz, _ = grid_wavevectors(N)
    if dealias:
        mask = dealias_mask(N)[..., None]
        a_use = a_hat * mask
        b_use = b_hat * mask
    else:
        a_use = a_hat
        b_use = b_hat

    a_phys = to_physical(a_use)  # (N, N, N, 3)
    # -(a . grad) b_j = -sum_m a_m d_m b_j; in Fourier space d_m b_j -> -i k_m b_hat_j
    # Therefore -(a . grad) b_j -> sum_m a_m * (i k_m b_hat_j)_phys
    adv_phys = np.zeros_like(a_phys)
    k_comps = (kx, ky, kz)
    for m in range(3):
        km = k_comps[m][..., None]
        # Fourier modes of -d_m b = +i k_m b_hat
        neg_dm_b_phys = to_physical(1j * km * b_use)
        adv_phys += a_phys[..., m : m + 1] * neg_dm_b_phys

    adv_hat = to_fourier(adv_phys)
    if dealias:
        adv_hat = adv_hat * dealias_mask(N)[..., None]
    return leray_project_field(adv_hat, zero_mean=True)


def scale_flux(u_hat: np.ndarray, k_sq_cut: int, dealias: bool = True) -> float:
    """Nonlinear scale-to-scale energy flux out of ``{|k|^2 <= k_sq_cut}``.

    Matches ``Unification.PhaseCascade.scaleFlux``:
        ``Pi(Ksq) = -Re(triForm T u u (lowPass T Ksq u))``.
    Positive values correspond to a forward energy cascade from low to high wavenumbers.
    """
    N = u_hat.shape[0]
    _, _, _, k_sq = grid_wavevectors(N)
    u_use = u_hat * dealias_mask(N)[..., None] if dealias else u_hat
    n_uu = navier_quad_pseudospectral(u_use, u_use, dealias=dealias)
    low_mask = k_sq <= k_sq_cut
    # triForm(u, u, lowPass(u)) = sum_{|k|^2 <= Ksq} conj(u(k)) . N_k(u, u)
    val = np.sum(np.conj(u_use[low_mask]) * n_uu[low_mask])
    return float(-np.real(val))


# ---------------------------------------------------------------------------
# Exact 2x2 Adjugate & Separating Test (Whole/SeparatingTest.lean)
# ---------------------------------------------------------------------------


def adjugate_2x2(M: np.ndarray) -> np.ndarray:
    """Exact classical adjugate ``adj(M)`` for a ``2x2`` matrix (or batch ``(..., 2, 2)``).

    Matches ``Matrix.adjugate_fin_two`` used in ``Whole.SeparatingTest`` and
    ``Unification.Triads.nsSlicesR_separatingTest_eq``:
        ``adj([[a, b], [c, d]]) = [[d, -b], [-c, a]]``.
    """
    M = np.asarray(M)
    if M.shape[-2:] != (2, 2):
        raise ValueError(f"Expected (..., 2, 2) matrix, got shape {M.shape}")
    out = np.empty_like(M)
    out[..., 0, 0] = M[..., 1, 1]
    out[..., 0, 1] = -M[..., 0, 1]
    out[..., 1, 0] = -M[..., 1, 0]
    out[..., 1, 1] = M[..., 0, 0]
    return out


def separating_test_2x2(
    M0: np.ndarray, M1: np.ndarray, M2: np.ndarray
) -> np.ndarray:
    """Separating commutator ``S(M0, M1, M2) = M1 adj(M0) M2 - M2 adj(M0) M1``.

    Matches ``Whole.separatingTest`` (``Whole/SeparatingTest.lean``) on ``2x2`` matrices
    (supports both single ``(2, 2)`` arrays and batched ``(..., 2, 2)`` arrays).
    Vanishes identically on every simultaneously diagonalisable triple ``M_i = U D_i V``
    (``Whole.separatingTest_simultaneous_diagonal``) and entrywise limits thereof
    (``Whole.separatingTest_limit_real``).
    """
    adj0 = adjugate_2x2(M0)
    return M1 @ adj0 @ M2 - M2 @ adj0 @ M1


# ---------------------------------------------------------------------------
# Exact Per-Triad Trilinear Form & Lean Witness (Unification/Triads.lean)
# ---------------------------------------------------------------------------


def tri_form_on_triad(
    a_k1: np.ndarray,
    a_k3: np.ndarray,
    b_k1: np.ndarray,
    b_k3: np.ndarray,
    c_k2: np.ndarray,
    k1: np.ndarray,
    k2: np.ndarray,
    k3: np.ndarray,
) -> complex:
    """Exact ``Unification.Triads.triForm`` restricted to a 6-wavevector triad ``{+-k1, +-k2, +-k3}``.

    Matches ``Unification.Triads.triForm_witness_formula`` for solenoidal real fields
    with ``a, b`` supported on ``{+-k1, +-k3}`` and ``c`` supported on ``{+-k2}``,
    where ``k1 + k2 + k3 = 0``:
        ``T(a, b, c) = i (a(k1) . k3)(b(k3) . c(k2)) + i (a(k3) . k1)(b(k1) . c(k2))``
        ``           + i (a(-k1) . (-k3))(b(-k3) . c(-k2)) + i (a(-k3) . (-k1))(b(-k1) . c(-k2))``.
    Uses ``Triads.cDot`` (complex bilinear, non-conjugated dot product) and ``Triads.kDot``.
    """
    k1f = np.asarray(k1, dtype=np.float64)
    k3f = np.asarray(k3, dtype=np.float64)
    if not np.allclose(np.asarray(k1) + np.asarray(k2) + np.asarray(k3), 0):
        raise ValueError("Wavevectors must satisfy closed triad condition k1 + k2 + k3 = 0")

    t_pos = (
        1j * np.dot(k3f, a_k1) * np.dot(b_k3, c_k2)
        + 1j * np.dot(k1f, a_k3) * np.dot(b_k1, c_k2)
    )
    # By reality: f(-k) = conj(f(k)), and (-k) . conj(v) = -conj(k . v), so the negative
    # triad contributes conj(t_pos). We compute it explicitly to match Lean line-for-line.
    t_neg = (
        1j * np.dot(-k3f, np.conj(a_k1)) * np.dot(np.conj(b_k3), np.conj(c_k2))
        + 1j * np.dot(-k1f, np.conj(a_k3)) * np.dot(np.conj(b_k1), np.conj(c_k2))
    )
    return complex(t_pos + t_neg)


def sym_tri_form_on_triad(
    a_k1: np.ndarray,
    a_k3: np.ndarray,
    b_k1: np.ndarray,
    b_k3: np.ndarray,
    c_k2: np.ndarray,
    k1: np.ndarray,
    k2: np.ndarray,
    k3: np.ndarray,
) -> complex:
    """Symmetrised (polarised) Navier-Stokes trilinear form on a closed triad.

    Matches ``Unification.Triads.symTriForm``:
        ``symTriForm(a, b, c) = (1/2) (triForm(a, b, c) + triForm(b, a, c))``.
    """
    return 0.5 * (
        tri_form_on_triad(a_k1, a_k3, b_k1, b_k3, c_k2, k1, k2, k3)
        + tri_form_on_triad(b_k1, b_k3, a_k1, a_k3, c_k2, k1, k2, k3)
    )


def witness_field_values() -> Tuple[
    Tuple[np.ndarray, np.ndarray, np.ndarray],
    Tuple[np.ndarray, np.ndarray, np.ndarray],
]:
    """Canonical Lean witness triad ``Triads.witnessK`` and velocity modes.

    Returns ``((k1, k2, k3), (u_k1, u_k2, u_k3))`` whose in-plane / out-of-plane /
    quadrature projections reproduce ``Triads.wBasisVal 0``, ``Triads.wBasisVal 1``,
    ``Triads.wProbeVal 0``, ``Triads.wProbeVal 1``, and ``Triads.wProbeVal 2`` identically,
    yielding ``Triads.nsSlicesR = ([[-2,0],[0,-2]], [[-2,0],[0,0]], [[0,-1],[-1,0]])``
    and ``Whole.separatingTest = [[0, -4], [4, 0]]`` (``Triads.nsSlicesR_separatingTest_eq``).
    """
    k1 = np.array([1, 0, 0], dtype=np.int64)
    k2 = np.array([0, 1, 0], dtype=np.int64)
    k3 = np.array([-1, -1, 0], dtype=np.int64)
    u_k1 = np.array([0.0, 1.0, 0.0], dtype=np.complex128)
    u_k2 = np.array([-1j, 0.0, 1.0], dtype=np.complex128)
    u_k3 = np.array([1.0, -1.0, 1.0], dtype=np.complex128)
    return (k1, k2, k3), (u_k1, u_k2, u_k3)


def triad_solenoidal_frame(
    k1: np.ndarray, k2: np.ndarray, k3: np.ndarray
) -> Tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    """Canonical orthonormal solenoidal frame ``(e1_par, e2_par, e3_par, n_hat)`` for a triad.

    For non-collinear ``k1 + k2 + k3 = 0``:
        ``n_hat = (k1 x k2) / |k1 x k2|`` (out-of-plane unit vector ``e_a^perp``)
        ``e_a^par = (n_hat x k_a) / |k_a|`` (in-plane unit vector perpendicular to ``k_a``).
    """
    k1f = np.asarray(k1, dtype=np.float64)
    k2f = np.asarray(k2, dtype=np.float64)
    k3f = np.asarray(k3, dtype=np.float64)
    cross = np.cross(k1f, k2f)
    area2 = float(np.linalg.norm(cross))
    if area2 <= 1e-12:
        raise ValueError("Collinear triad: k1 x k2 = 0")
    n_hat = cross / area2
    e1_par = np.cross(n_hat, k1f) / np.linalg.norm(k1f)
    e2_par = np.cross(n_hat, k2f) / np.linalg.norm(k2f)
    e3_par = np.cross(n_hat, k3f) / np.linalg.norm(k3f)
    return e1_par, e2_par, e3_par, n_hat


def compute_triad_slices_exact(
    u_k1: np.ndarray,
    u_k2: np.ndarray,
    u_k3: np.ndarray,
    k1: np.ndarray,
    k2: np.ndarray,
    k3: np.ndarray,
    normalize: bool = False,
) -> Tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Compute the three ``2x2`` real symmetric response slices ``(M0, M1, M2)`` via ``Triads.symTriForm``.

    Constructs the five field-realised solenoidal basis and probe modes matching
    ``Triads.wBasisVal`` and ``Triads.wProbeVal`` directly from the observed Fourier modes
    ``u_k1, u_k2, u_k3``:
        ``e0(k1) = u1_par e1_par``, ``e0(k3) = u3_par e3_par``
        ``e1(k1) = -i u1_par e1_par``, ``e1(k3) = u3_perp n_hat``
        ``p0(k2) = u2_par e2_par + u2_perp n_hat = u_k2``
        ``p1(k2) = u2_par e2_par``
        ``p2(k2) = -i u2_perp n_hat``
    and evaluates ``M_r[i, j] = Re(symTriForm(e_i, e_j, p_r))`` (``Triads.nsSlicesR``).

    If ``normalize=True``, divides each slice by the strictly phase- and sign-invariant
    scale ``W = |k2| |u(k1)| |u(k2)| |u(k3)|`` (returning zeros when ``W == 0``).
    """
    e1_par, e2_par, e3_par, n_hat = triad_solenoidal_frame(k1, k2, k3)
    u1_par = np.dot(u_k1, e1_par)
    u2_par = np.dot(u_k2, e2_par)
    u2_perp = np.dot(u_k2, n_hat)
    u3_par = np.dot(u_k3, e3_par)
    u3_perp = np.dot(u_k3, n_hat)

    basis_k1 = [u1_par * e1_par, -1j * u1_par * e1_par]
    basis_k3 = [u3_par * e3_par, u3_perp * n_hat]
    probes_k2 = [
        u2_par * e2_par + u2_perp * n_hat,
        u2_par * e2_par,
        -1j * u2_perp * n_hat,
    ]

    slices = []
    for r in range(3):
        M = np.empty((2, 2), dtype=np.float64)
        for i in range(2):
            for j in range(2):
                val = sym_tri_form_on_triad(
                    basis_k1[i],
                    basis_k3[i],
                    basis_k1[j],
                    basis_k3[j],
                    probes_k2[r],
                    k1,
                    k2,
                    k3,
                )
                M[i, j] = float(np.real(val))
        slices.append(M)

    if normalize:
        w = (
            float(np.linalg.norm(k2))
            * float(np.linalg.norm(u_k1))
            * float(np.linalg.norm(u_k2))
            * float(np.linalg.norm(u_k3))
        )
        if w > 0.0:
            slices = [M / w for M in slices]
        else:
            slices = [np.zeros((2, 2), dtype=np.float64) for _ in range(3)]

    return slices[0], slices[1], slices[2]


def compute_triad_slices_extended_exact(
    u_k1: np.ndarray,
    u_k2: np.ndarray,
    u_k3: np.ndarray,
    k1: np.ndarray,
    k2: np.ndarray,
    k3: np.ndarray,
    normalize: bool = False,
) -> Tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    """Compute ``(M0, M1, M2, M3)`` via literal ``Triads.symTriForm`` on ``(e0, e1)``.

    ``M0, M1, M2`` match ``compute_triad_slices_exact`` (``Triads.wProbeVal 0, 1, 2``).
    ``M3`` adds the in-plane quadrature probe ``p3(k2) = -i u2_par e2_par`` (the exact
    in-plane counterpart to ``p2(k2) = -i u2_perp n_hat`` = ``Triads.wProbeVal 2``), giving
        ``M3 = [[2 t_I, -t_R], [-t_R, 0]]``
    so that the dual 3D separating commutator
        ``S_perp = Whole.separatingTest(M2, M1, M3) = [[0, -4 y_I |T_par|^2], [4 y_I |T_par|^2, 0]]``
    carries the sign of the 3D out-of-plane energy transfer ``-2 y_I`` into ``k2``.
    """
    e1_par, e2_par, e3_par, n_hat = triad_solenoidal_frame(k1, k2, k3)
    u1_par = np.dot(u_k1, e1_par)
    u2_par = np.dot(u_k2, e2_par)
    u2_perp = np.dot(u_k2, n_hat)
    u3_par = np.dot(u_k3, e3_par)
    u3_perp = np.dot(u_k3, n_hat)

    basis_k1 = [u1_par * e1_par, -1j * u1_par * e1_par]
    basis_k3 = [u3_par * e3_par, u3_perp * n_hat]
    probes_k2 = [
        u2_par * e2_par + u2_perp * n_hat,
        u2_par * e2_par,
        -1j * u2_perp * n_hat,
        -1j * u2_par * e2_par,
    ]

    slices = []
    for r in range(4):
        M = np.empty((2, 2), dtype=np.float64)
        for i in range(2):
            for j in range(2):
                val = sym_tri_form_on_triad(
                    basis_k1[i],
                    basis_k3[i],
                    basis_k1[j],
                    basis_k3[j],
                    probes_k2[r],
                    k1,
                    k2,
                    k3,
                )
                M[i, j] = float(np.real(val))
        slices.append(M)

    if normalize:
        w = (
            float(np.linalg.norm(k2))
            * float(np.linalg.norm(u_k1))
            * float(np.linalg.norm(u_k2))
            * float(np.linalg.norm(u_k3))
        )
        if w > 0.0:
            slices = [M / w for M in slices]
        else:
            slices = [np.zeros((2, 2), dtype=np.float64) for _ in range(4)]

    return slices[0], slices[1], slices[2], slices[3]


# ---------------------------------------------------------------------------
# Closed-Triad Selection in a Wavenumber Shell Band & Vectorised Batch Assay
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class TriadSet:
    """Precomputed geometry and FFT-index lookup for ``N_T`` closed triads ``k1 + k2 + k3 = 0``.

    Canonical orientation:
    - ``k_min <= |k1| < |k3| < |k2| <= k_max`` (strict ordering so ``G_par != 0`` and ``k2`` is
      the highest-wavenumber probe/sink leg).
    - Non-collinear: ``|k1 x k2| / (|k1| |k2|) >= min_sin_angle``.
    - Deduplicated antipodally via ``PhaseCascade.isPosWave(k2) == True``.
    """

    N: int
    k_min: float
    k_max: float
    k1: np.ndarray  # (N_T, 3) int64
    k2: np.ndarray  # (N_T, 3) int64
    k3: np.ndarray  # (N_T, 3) int64
    idx1: Tuple[np.ndarray, np.ndarray, np.ndarray]
    idx2: Tuple[np.ndarray, np.ndarray, np.ndarray]
    idx3: Tuple[np.ndarray, np.ndarray, np.ndarray]
    e1_par: np.ndarray  # (N_T, 3) float64
    e2_par: np.ndarray  # (N_T, 3) float64
    e3_par: np.ndarray  # (N_T, 3) float64
    n_hat: np.ndarray  # (N_T, 3) float64
    g_par: np.ndarray  # (N_T,) float64
    c13: np.ndarray  # (N_T,) float64
    c31: np.ndarray  # (N_T,) float64
    k2_norm: np.ndarray  # (N_T,) float64

    @property
    def n_triads(self) -> int:
        return int(self.k1.shape[0])


def build_triad_set(
    N: int,
    k1_arr: np.ndarray,
    k2_arr: np.ndarray,
    k3_arr: np.ndarray,
    k_min: float = 0.0,
    k_max: float = 0.0,
) -> TriadSet:
    """Construct a ``TriadSet`` with precomputed solenoidal frames and geometric factors."""
    k1 = np.asarray(k1_arr, dtype=np.int64)
    k2 = np.asarray(k2_arr, dtype=np.int64)
    k3 = np.asarray(k3_arr, dtype=np.int64)
    if k1.ndim != 2 or k1.shape[1] != 3:
        raise ValueError(f"Expected triad array of shape (N_T, 3), got {k1.shape}")
    if not np.all(k1 + k2 + k3 == 0):
        raise ValueError("All triads must satisfy k1 + k2 + k3 = 0")

    k1f = k1.astype(np.float64)
    k2f = k2.astype(np.float64)
    k3f = k3.astype(np.float64)

    k1_norm = np.linalg.norm(k1f, axis=1)
    k2_norm = np.linalg.norm(k2f, axis=1)
    k3_norm = np.linalg.norm(k3f, axis=1)

    cross = np.cross(k1f, k2f)
    area2 = np.linalg.norm(cross, axis=1)
    if np.any(area2 <= 1e-12):
        raise ValueError("TriadSet cannot contain collinear triads (k1 x k2 = 0)")

    n_hat = cross / area2[:, None]
    e1_par = np.cross(n_hat, k1f) / k1_norm[:, None]
    e2_par = np.cross(n_hat, k2f) / k2_norm[:, None]
    e3_par = np.cross(n_hat, k3f) / k3_norm[:, None]

    # Geometric coupling constants matching Triads.triForm_witness_formula:
    #   c13 = e1_par . k3 = -|k1 x k2| / |k1|
    #   g_par = (e1_par . k3)(e3_par . e2_par) + (e3_par . k1)(e1_par . e2_par)
    #         = |k1 x k2| (|k3|^2 - |k1|^2) / (|k1| |k2| |k3|)
    c13 = np.einsum("ij,ij->i", e1_par, k3f)
    c31 = np.einsum("ij,ij->i", e3_par, k1f)
    d32 = np.einsum("ij,ij->i", e3_par, e2_par)
    d12 = np.einsum("ij,ij->i", e1_par, e2_par)
    g_par = c13 * d32 + c31 * d12

    idx1 = tuple((k1[:, d] % N) for d in range(3))
    idx2 = tuple((k2[:, d] % N) for d in range(3))
    idx3 = tuple((k3[:, d] % N) for d in range(3))

    return TriadSet(
        N=N,
        k_min=float(k_min),
        k_max=float(k_max),
        k1=k1,
        k2=k2,
        k3=k3,
        idx1=idx1,
        idx2=idx2,
        idx3=idx3,
        e1_par=e1_par,
        e2_par=e2_par,
        e3_par=e3_par,
        n_hat=n_hat,
        g_par=g_par,
        c13=c13,
        c31=c31,
        k2_norm=k2_norm,
    )


def select_band_triads(
    N: int,
    k_min: float,
    k_max: float,
    n_triads: int = 2000,
    min_sin_angle: float = 0.25,
    seed: int = 20261204,
) -> TriadSet:
    """Select canonical closed triads ``k1 + k2 + k3 = 0`` inside wavenumber shell ``[k_min, k_max]``.

    Selection rules (matching ``PREREGISTRATION.md`` §3.1–3.2):
    - All three wavevectors satisfy ``k_min <= |k_a| <= k_max`` and ``|k_a| < N / 2``.
    - Strict wavenumber ordering ``|k1| < |k3| < |k2|`` (so ``k2`` is the highest-wavenumber
      probe/sink leg and ``G_par != 0``).
    - Non-collinearity ``|k1 x k2| / (|k1| |k2|) >= min_sin_angle``.
    - Canonical half-space representative ``PhaseCascade.isPosWave(k2) == True`` so each
      antipodal pair ``{t, -t}`` is counted at most once.

    For modest shells (where total pairs are small), enumerates exhaustively and samples
    uniformly without replacement; for wide shells (e.g. ``[4, 24]`` with ~58k modes),
    uses uniform rejection sampling over band mode pairs without replacement to stay fast
    and memory-light.
    """
    if k_max >= N / 2.0:
        raise ValueError(f"k_max={k_max} must be strictly below Nyquist N/2={N / 2.0}")
    if k_min <= 0 or k_min >= k_max:
        raise ValueError(f"Require 0 < k_min < k_max, got [{k_min}, {k_max}]")

    rng = np.random.default_rng(seed)
    k_int_max = int(np.floor(k_max))
    coords = np.arange(-k_int_max, k_int_max + 1, dtype=np.int64)
    gx, gy, gz = np.meshgrid(coords, coords, coords, indexing="ij")
    all_k = np.stack([gx.ravel(), gy.ravel(), gz.ravel()], axis=1)
    k_sq = np.sum(all_k * all_k, axis=1)
    in_band = (k_sq >= k_min * k_min - 1e-12) & (k_sq <= k_max * k_max + 1e-12)
    band_k = all_k[in_band]
    band_ksq = k_sq[in_band]
    n_modes = band_k.shape[0]
    if n_modes < 3:
        raise ValueError(f"Too few modes ({n_modes}) in band [{k_min}, {k_max}]")

    k_min_sq = k_min * k_min - 1e-12
    k_max_sq = k_max * k_max + 1e-12
    min_sin_sq = min_sin_angle * min_sin_angle

    # Exhaustive path when n_modes <= 1800 (at most ~1.6M pairs, < 0.2 s)
    if n_modes <= 1800:
        # Restrict k2 to positive half-space directly
        pos_mask = is_pos_wave_array(band_k)
        k2_pool = band_k[pos_mask]
        k2_ksq = band_ksq[pos_mask]

        # Sort band modes by k_sq so k1 < k3 < k2 pruning is fast
        order = np.argsort(band_ksq)
        b_k = band_k[order]
        b_ksq = band_ksq[order]

        k1_list = []
        k2_list = []
        k3_list = []
        for idx2 in range(k2_pool.shape[0]):
            kv2 = k2_pool[idx2]
            ksq2 = k2_ksq[idx2]
            # Candidates for k1 must have |k1|^2 < |k2|^2
            lim = int(np.searchsorted(b_ksq, ksq2, side="left"))
            if lim < 2:
                continue
            cand1 = b_k[:lim]
            cand1_sq = b_ksq[:lim]
            cand3 = -kv2 - cand1
            cand3_sq = np.sum(cand3 * cand3, axis=1)
            # Need k_min^2 <= |k3|^2 <= k_max^2 and |k1|^2 < |k3|^2 < |k2|^2
            valid = (
                (cand3_sq >= k_min_sq)
                & (cand3_sq <= k_max_sq)
                & (cand1_sq < cand3_sq)
                & (cand3_sq < ksq2)
            )
            if not np.any(valid):
                continue
            c1 = cand1[valid]
            c3 = cand3[valid]
            c1_sq = cand1_sq[valid]
            cross = np.cross(c1, kv2)
            cross_sq = np.sum(cross * cross, axis=1)
            good_ang = cross_sq >= min_sin_sq * c1_sq * ksq2
            if not np.any(good_ang):
                continue
            c1 = c1[good_ang]
            c3 = c3[good_ang]
            k1_list.append(c1)
            k2_list.append(np.broadcast_to(kv2, c1.shape).copy())
            k3_list.append(c3)

        if not k1_list:
            raise ValueError(
                f"No eligible closed triads found in band [{k_min}, {k_max}] for N={N}"
            )
        k1_all = np.concatenate(k1_list, axis=0)
        k2_all = np.concatenate(k2_list, axis=0)
        k3_all = np.concatenate(k3_list, axis=0)
        total = k1_all.shape[0]
        if total > n_triads:
            chosen = rng.choice(total, size=n_triads, replace=False)
            chosen.sort()
            k1_all = k1_all[chosen]
            k2_all = k2_all[chosen]
            k3_all = k3_all[chosen]
        return build_triad_set(N, k1_all, k2_all, k3_all, k_min=k_min, k_max=k_max)

    # Large-band path (e.g. [4, 24] on 256^3): vectorised rejection sampling without replacement
    pos_mask = is_pos_wave_array(band_k)
    k2_pool = band_k[pos_mask]
    k2_ksq = band_ksq[pos_mask]
    n_k2 = k2_pool.shape[0]

    seen: set[Tuple[int, int, int, int, int, int]] = set()
    out_k1 = []
    out_k2 = []
    out_k3 = []
    batch = max(16384, n_triads * 8)
    max_rounds = 400
    for _ in range(max_rounds):
        i2 = rng.integers(0, n_k2, size=batch)
        i1 = rng.integers(0, n_modes, size=batch)
        c2 = k2_pool[i2]
        c2_sq = k2_ksq[i2]
        c1 = band_k[i1]
        c1_sq = band_ksq[i1]
        c3 = -c2 - c1
        c3_sq = np.sum(c3 * c3, axis=1)
        valid = (
            (c3_sq >= k_min_sq)
            & (c3_sq <= k_max_sq)
            & (c1_sq < c3_sq)
            & (c3_sq < c2_sq)
        )
        if not np.any(valid):
            continue
        c1 = c1[valid]
        c2 = c2[valid]
        c3 = c3[valid]
        c1_sq = c1_sq[valid]
        c2_sq = c2_sq[valid]
        cross = np.cross(c1, c2)
        cross_sq = np.sum(cross * cross, axis=1)
        good = cross_sq >= min_sin_sq * c1_sq * c2_sq
        for a, b, c in zip(c1[good], c2[good], c3[good]):
            key = (int(a[0]), int(a[1]), int(a[2]), int(b[0]), int(b[1]), int(b[2]))
            if key not in seen:
                seen.add(key)
                out_k1.append(a)
                out_k2.append(b)
                out_k3.append(c)
                if len(out_k1) >= n_triads:
                    break
        if len(out_k1) >= n_triads:
            break

    if not out_k1:
        raise ValueError(f"No eligible closed triads sampled in band [{k_min}, {k_max}]")
    return build_triad_set(
        N,
        np.asarray(out_k1, dtype=np.int64),
        np.asarray(out_k2, dtype=np.int64),
        np.asarray(out_k3, dtype=np.int64),
        k_min=k_min,
        k_max=k_max,
    )


def extract_triad_components(
    u_hat: np.ndarray, triads: TriadSet
) -> Tuple[
    np.ndarray,
    np.ndarray,
    np.ndarray,
    np.ndarray,
    np.ndarray,
    np.ndarray,
]:
    """Project Fourier modes onto the canonical solenoidal triad frames.

    Returns ``(u1_par, u2_par, u2_perp, u3_par, u3_perp, weights)`` each of shape ``(N_T,)``,
    where ``weights = |k2| |u(k1)| |u(k2)| |u(k3)|`` is strictly invariant under spatial
    translation (``Triads.translate``), phase randomisation (``PhaseCascade.phaseSurrogate``),
    and sign flips (``PhaseCascade.rademacherSurrogate``, ``SignSymmetricEnsemble``).
    """
    u1 = u_hat[triads.idx1]  # (N_T, 3)
    u2 = u_hat[triads.idx2]
    u3 = u_hat[triads.idx3]

    u1_par = np.einsum("ij,ij->i", u1, triads.e1_par)
    u2_par = np.einsum("ij,ij->i", u2, triads.e2_par)
    u2_perp = np.einsum("ij,ij->i", u2, triads.n_hat)
    u3_par = np.einsum("ij,ij->i", u3, triads.e3_par)
    u3_perp = np.einsum("ij,ij->i", u3, triads.n_hat)

    w = (
        triads.k2_norm
        * np.linalg.norm(u1, axis=1)
        * np.linalg.norm(u2, axis=1)
        * np.linalg.norm(u3, axis=1)
    )
    return u1_par, u2_par, u2_perp, u3_par, u3_perp, w


def slices_from_components(
    u1_par: np.ndarray,
    u2_par: np.ndarray,
    u2_perp: np.ndarray,
    u3_par: np.ndarray,
    u3_perp: np.ndarray,
    g_par: np.ndarray,
    c13: np.ndarray,
    weights: np.ndarray | None = None,
) -> Tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Build batched ``2x2`` response slices ``(M0, M1, M2)`` of shape ``(N_T, 2, 2)``.

    Algebraically identical to ``compute_triad_slices_exact`` (``Triads.nsSlicesR``):
        ``T_par = i * g_par * (u1_par * u2_par * u3_par) = t_R + i t_I``
        ``Y     = c13 * (u1_par * u2_perp * u3_perp)     = y_R + i y_I``
        ``M0 = [[2 t_R, t_I - y_I], [t_I - y_I, 2 y_R]]``
        ``M1 = [[2 t_R, t_I],       [t_I,       0    ]]``
        ``M2 = [[0,     y_R],       [y_R,       2 y_I]]``
    and therefore ``Whole.separatingTest(M0, M1, M2) = [[0, 4 t_R |Y|^2], [-4 t_R |Y|^2, 0]]``.
    """
    t_par = 1j * g_par * (u1_par * u2_par * u3_par)
    y_val = c13 * (u1_par * u2_perp * u3_perp)

    if weights is not None:
        inv_w = np.where(weights > 0.0, 1.0 / np.where(weights > 0.0, weights, 1.0), 0.0)
        t_par = t_par * inv_w
        y_val = y_val * inv_w

    t_r = t_par.real
    t_i = t_par.imag
    y_r = y_val.real
    y_i = y_val.imag

    n = t_r.shape[0]
    M0 = np.empty((n, 2, 2), dtype=np.float64)
    M1 = np.empty((n, 2, 2), dtype=np.float64)
    M2 = np.empty((n, 2, 2), dtype=np.float64)

    M0[:, 0, 0] = 2.0 * t_r
    M0[:, 0, 1] = t_i - y_i
    M0[:, 1, 0] = t_i - y_i
    M0[:, 1, 1] = 2.0 * y_r

    M1[:, 0, 0] = 2.0 * t_r
    M1[:, 0, 1] = t_i
    M1[:, 1, 0] = t_i
    M1[:, 1, 1] = 0.0

    M2[:, 0, 0] = 0.0
    M2[:, 0, 1] = y_r
    M2[:, 1, 0] = y_r
    M2[:, 1, 1] = 2.0 * y_i

    return M0, M1, M2


def compute_triad_slices_batch(
    u_hat: np.ndarray,
    triads: TriadSet,
    normalize: bool = True,
) -> Tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Compute ``(M0, M1, M2)`` of shape ``(N_T, 2, 2)`` across all selected triads."""
    u1_par, u2_par, u2_perp, u3_par, u3_perp, w = extract_triad_components(u_hat, triads)
    return slices_from_components(
        u1_par,
        u2_par,
        u2_perp,
        u3_par,
        u3_perp,
        triads.g_par,
        triads.c13,
        weights=w if normalize else None,
    )


def slice_m3_from_components(
    u1_par: np.ndarray,
    u2_par: np.ndarray,
    u3_par: np.ndarray,
    g_par: np.ndarray,
    weights: np.ndarray | None = None,
) -> np.ndarray:
    """Build batched ``2x2`` in-plane quadrature response slice ``M3`` of shape ``(N_T, 2, 2)``.

    Algebraically identical to ``compute_triad_slices_extended_exact``'s 4th slice
    (probe ``p3(k2) = -i u2_par e2_par`` on basis ``e0, e1``):
        ``M3 = [[2 t_I, -t_R], [-t_R, 0]]``,
    giving ``Whole.separatingTest(M2, M1, M3) = [[0, -4 y_I |T_par|^2], [4 y_I |T_par|^2, 0]]``.
    """
    t_par = 1j * g_par * (u1_par * u2_par * u3_par)
    if weights is not None:
        inv_w = np.where(weights > 0.0, 1.0 / np.where(weights > 0.0, weights, 1.0), 0.0)
        t_par = t_par * inv_w

    t_r = t_par.real
    t_i = t_par.imag
    n = t_r.shape[0]
    M3 = np.empty((n, 2, 2), dtype=np.float64)
    M3[:, 0, 0] = 2.0 * t_i
    M3[:, 0, 1] = -t_r
    M3[:, 1, 0] = -t_r
    M3[:, 1, 1] = 0.0
    return M3


@dataclass(frozen=True)
class TriadChannels:
    """Per-triad normalised transfer channels and separating-test scalars (Amendment 1).

    Every quantity is strictly invariant under ``O(3)`` rotations/reflections (including
    ``n_hat -> -n_hat``), spatial translations (``Triads.translate``), and triad negation
    ``(k1, k2, k3) -> (-k1, -k2, -k3)``.

    Exact energy transfer into ``{+-k2}`` normalised by ``W = |k2| |u1| |u2| |u3|``:
        ``transfer_full_k2 = Re(triForm(u, u, u_{+-k2})) / W``
        ``                 = 2 t_R - 2 y_I - 2 y31_I``
    where:
    - ``2 t_R`` is the in-plane (2D-like, ``||,|| -> ||``) transfer into ``k2``,
    - ``-2 y_I = -(M2)_{11}`` is the primary 3D out-of-plane (``u1_par u3_perp -> u2_perp``)
      transfer into ``k2`` (matching ``Triads.wBasisVal`` / ``Triads.wProbeVal 2``),
    - ``-2 y31_I`` is the complementary 3D out-of-plane (``u3_par u1_perp -> u2_perp``)
      transfer into ``k2``,
    - ``s_hat = 4 t_R |Y|^2 = Whole.separatingTest(M0, M1, M2)_{01}`` (original primary),
    - ``s_perp = -4 y_I |T_par|^2 = Whole.separatingTest(M2, M1, M3)_{01}`` (Amendment 1
      co-primary 3D out-of-plane separating scalar).
    """

    t_par_norm: np.ndarray  # (N_T,) complex128: T_par / W = t_R + i t_I
    y_val_norm: np.ndarray  # (N_T,) complex128: Y / W = y_R + i y_I
    y31_val_norm: np.ndarray  # (N_T,) complex128: Y_31 / W = y31_R + i y31_I
    t_r: np.ndarray  # (N_T,) float64
    y_i: np.ndarray  # (N_T,) float64
    transfer_inplane: np.ndarray  # (N_T,) float64: 2 t_R
    transfer_outplane: np.ndarray  # (N_T,) float64: -2 y_I
    transfer_outplane_y31: np.ndarray  # (N_T,) float64: -2 y31_I
    transfer_outplane_total: np.ndarray  # (N_T,) float64: -2 (y_I + y31_I)
    transfer_full_k2: np.ndarray  # (N_T,) float64: 2 t_R - 2 y_I - 2 y31_I
    s_hat: np.ndarray  # (N_T,) float64: 4 t_R |Y|^2
    s_perp: np.ndarray  # (N_T,) float64: -4 y_I |T_par|^2
    M3: np.ndarray  # (N_T, 2, 2) float64


def extract_triad_channels(u_hat: np.ndarray, triads: TriadSet) -> TriadChannels:
    """Compute all normalised per-triad transfer channels and separating scalars."""
    u1_par, u2_par, u2_perp, u3_par, u3_perp, w = extract_triad_components(u_hat, triads)
    u1 = u_hat[triads.idx1]
    u1_perp = np.einsum("ij,ij->i", u1, triads.n_hat)

    inv_w = np.where(w > 0.0, 1.0 / np.where(w > 0.0, w, 1.0), 0.0)
    t_par_norm = 1j * triads.g_par * (u1_par * u2_par * u3_par) * inv_w
    y_val_norm = triads.c13 * (u1_par * u2_perp * u3_perp) * inv_w
    y31_val_norm = triads.c31 * (u3_par * u1_perp * u2_perp) * inv_w

    t_r = t_par_norm.real
    y_i = y_val_norm.imag
    y31_i = y31_val_norm.imag

    transfer_inplane = 2.0 * t_r
    transfer_outplane = -2.0 * y_i
    transfer_outplane_y31 = -2.0 * y31_i
    transfer_outplane_total = transfer_outplane + transfer_outplane_y31
    transfer_full_k2 = transfer_inplane + transfer_outplane_total

    s_hat = 4.0 * t_r * (np.abs(y_val_norm) ** 2)
    s_perp = -4.0 * y_i * (np.abs(t_par_norm) ** 2)
    M3 = slice_m3_from_components(u1_par, u2_par, u3_par, triads.g_par, weights=w)

    return TriadChannels(
        t_par_norm=t_par_norm,
        y_val_norm=y_val_norm,
        y31_val_norm=y31_val_norm,
        t_r=t_r,
        y_i=y_i,
        transfer_inplane=transfer_inplane,
        transfer_outplane=transfer_outplane,
        transfer_outplane_y31=transfer_outplane_y31,
        transfer_outplane_total=transfer_outplane_total,
        transfer_full_k2=transfer_full_k2,
        s_hat=s_hat,
        s_perp=s_perp,
        M3=M3,
    )


# ---------------------------------------------------------------------------
# Squared Bicoherence (Unification.PhaseCascade.bicoherenceSq)
# ---------------------------------------------------------------------------


def bicoherence_sq(X: np.ndarray, Y: np.ndarray) -> float:
    """Squared bicoherence ``|sum_m X_m Y_m|^2 / ((sum_m |X_m|^2)(sum_m |Y_m|^2))``.

    Matches ``Unification.PhaseCascade.bicoherenceSq`` verbatim (returning ``0.0`` when the
    denominator vanishes; bounded in ``[0, 1]`` by ``PhaseCascade.bicoherenceSq_le_one``).
    """
    X = np.asarray(X, dtype=np.complex128)
    Y = np.asarray(Y, dtype=np.complex128)
    num = float(np.abs(np.sum(X * Y)) ** 2)
    den = float(np.sum(np.abs(X) ** 2) * np.sum(np.abs(Y) ** 2))
    if den <= 0.0:
        return 0.0
    return min(1.0, max(0.0, num / den))


def bicoherence_triads(
    u_hat: np.ndarray,
    triads: TriadSet,
    unit_normalize: bool = True,
) -> Tuple[float, float]:
    """Compute in-plane ``b2_par`` and out-of-plane ``b2_perp`` squared bicoherence across triads.

    Uses ``sgn(g_par)`` and ``sgn(c13)`` so the triad products are strictly invariant under
    normal-vector flips ``n_hat -> -n_hat`` as well as spatial translations (``Triads.translate``).
    When ``unit_normalize=True``, normalises each mode by ``|u(k_a)|`` (strictly phase-invariant)
    so steep ``E(k)`` spectra do not collapse effective sample size onto the lowest shell.
    """
    u1 = u_hat[triads.idx1]
    u2 = u_hat[triads.idx2]
    u3 = u_hat[triads.idx3]

    if unit_normalize:
        n1 = np.linalg.norm(u1, axis=1, keepdims=True)
        n2 = np.linalg.norm(u2, axis=1, keepdims=True)
        n3 = np.linalg.norm(u3, axis=1, keepdims=True)
        u1 = np.where(n1 > 0.0, u1 / np.where(n1 > 0.0, n1, 1.0), 0.0)
        u2 = np.where(n2 > 0.0, u2 / np.where(n2 > 0.0, n2, 1.0), 0.0)
        u3 = np.where(n3 > 0.0, u3 / np.where(n3 > 0.0, n3, 1.0), 0.0)

    u1_par = np.einsum("ij,ij->i", u1, triads.e1_par)
    u2_par = np.einsum("ij,ij->i", u2, triads.e2_par)
    u2_perp = np.einsum("ij,ij->i", u2, triads.n_hat)
    u3_par = np.einsum("ij,ij->i", u3, triads.e3_par)
    u3_perp = np.einsum("ij,ij->i", u3, triads.n_hat)

    sgn_g = np.sign(triads.g_par)
    sgn_c = np.sign(triads.c13)

    b2_par = bicoherence_sq(sgn_g * u1_par * u3_par, u2_par)
    b2_perp = bicoherence_sq(sgn_c * u1_par * u3_perp, u2_perp)
    return b2_par, b2_perp
