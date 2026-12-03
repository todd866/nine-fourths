"""Synthetic 3D periodic velocity field generators and pseudo-spectral Navier-Stokes DNS.

Provides the three synthetic validation regimes specified in ``PREREGISTRATION.md`` §5:
- (a) ``generate_gaussian_solenoidal_field``: random-phase incompressible Gaussian field
  with prescribed Kolmogorov-like shell spectrum ``E(k) ~ k^{-5/3}``.
- (b) ``generate_coupled_triad_field``: spectrum-preserving field with imposed closed-triad
  phase locking in the target wavenumber band (identical ``|u_hat(k)|`` to (a)).
- (c) ``run_forced_ns_dns``: dealiased 3D pseudo-spectral forced incompressible Navier-Stokes
  solver (RK4 with exact viscous integrating factor, rotational form ``P_k(u x omega)``,
  isotropic constant-power low-wavenumber forcing).
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import List, Tuple

import numpy as np

from .triads import (
    TriadSet,
    dealias_mask,
    field_energy,
    grid_wavevectors,
    leray_project_field,
    scale_flux,
    to_fourier,
    to_physical,
    triad_solenoidal_frame,
)


def generate_gaussian_solenoidal_field(
    N: int,
    k_min: float = 1.0,
    k_max: float | None = None,
    slope: float = -5.0 / 3.0,
    energy: float = 1.0,
    seed: int = 42,
) -> np.ndarray:
    """Generate a random-phase solenoidal real velocity field ``u_hat`` on an ``N^3`` grid.

    Returns Fourier modes ``u_hat`` of shape ``(N, N, N, 3)`` satisfying ``Triads.IsIncomp``,
    ``Triads.IsReal``, zero mean, and isotropic shell energy ``E(k) ~ k^slope`` over
    ``[k_min, k_max]`` normalized to total kinetic energy ``energy``.
    """
    rng = np.random.default_rng(seed)
    if k_max is None:
        k_max = N / 3.0 - 1e-6

    kx, ky, kz, k_sq = grid_wavevectors(N)
    kmag = np.sqrt(k_sq)
    # Start from real-space white noise so Hermitian symmetry is exact
    u_phys = rng.standard_normal((N, N, N, 3))
    u_hat = leray_project_field(to_fourier(u_phys), zero_mean=True)

    # Shape per integer shell so E(k) ~ k^slope
    shell = np.rint(kmag).astype(np.int64)
    active = (kmag >= k_min - 1e-12) & (kmag <= k_max + 1e-12)
    u_hat = u_hat * active[..., None]

    e_mode = 0.5 * np.sum(np.abs(u_hat) ** 2, axis=-1)
    max_shell = int(shell.max())
    e_shell = np.bincount(shell.ravel(), weights=e_mode.ravel(), minlength=max_shell + 1)
    k_bins = np.arange(max_shell + 1, dtype=np.float64)
    target_shell = np.where(
        (k_bins >= k_min - 0.5) & (k_bins <= k_max + 0.5) & (k_bins > 0.0),
        np.power(np.maximum(k_bins, 1.0), slope),
        0.0,
    )
    scale = np.where(
        e_shell > 0.0,
        np.sqrt(target_shell / np.where(e_shell > 0.0, e_shell, 1.0)),
        0.0,
    )
    u_hat = u_hat * scale[shell][..., None]

    e_curr = field_energy(u_hat)
    if e_curr > 0.0:
        u_hat *= np.sqrt(energy / e_curr)
    return u_hat


def generate_coupled_triad_field(
    u_hat_base: np.ndarray,
    triads: TriadSet,
    coupling_strength: float = 0.85,
    lock_fraction: float = 1.0,
    seed: int = 123,
) -> Tuple[np.ndarray, int]:
    """Impose closed-triad phase coupling on a base solenoidal field while preserving ``|u_hat(k)|``.

    Processes candidate triads in ascending order of ``|k2|`` (selecting at most one triad
    per distinct ``k2`` so earlier legs ``k1, k3`` with ``|k1| < |k3| < |k2|`` are never
    overwritten) and steers the complex phases of ``u2_par`` and ``u2_perp`` toward the
    forward-cascade phase relation:
        ``arg(u1_par * u2_par * u3_par) -> -pi / 2``  (positive in-plane transfer ``t_R > 0``)
        ``arg(u1_par * u2_perp * u3_perp) -> -pi / 2`` (positive 3D out-of-plane transfer ``-y_I > 0``)
    blended with ``coupling_strength in [0, 1]`` while preserving ``|u2_par|``, ``|u2_perp|``,
    ``|u_hat(k)|^2``, ``Triads.IsIncomp``, and ``Triads.IsReal`` to machine precision.

    Returns ``(u_hat_coupled, n_locked_k2)``.
    """
    if not (0.0 <= coupling_strength <= 1.0):
        raise ValueError("coupling_strength must lie in [0, 1]")
    if not (0.0 <= lock_fraction <= 1.0):
        raise ValueError("lock_fraction must lie in [0, 1]")

    rng = np.random.default_rng(seed)
    u_hat = np.asarray(u_hat_base, dtype=np.complex128).copy()
    N = u_hat.shape[0]

    # Sort triads by ascending |k2| so setting k2 never disturbs already-read lower legs
    order = np.argsort(triads.k2_norm, kind="stable")
    seen_k2: set[Tuple[int, int, int]] = set()
    n_locked = 0

    for idx in order:
        k2 = triads.k2[idx]
        k2_key = (int(k2[0]), int(k2[1]), int(k2[2]))
        if k2_key in seen_k2:
            continue
        seen_k2.add(k2_key)
        if lock_fraction < 1.0 and rng.random() > lock_fraction:
            continue

        k1 = triads.k1[idx]
        k3 = triads.k3[idx]
        i1 = (int(k1[0]) % N, int(k1[1]) % N, int(k1[2]) % N)
        i2 = (int(k2[0]) % N, int(k2[1]) % N, int(k2[2]) % N)
        i3 = (int(k3[0]) % N, int(k3[1]) % N, int(k3[2]) % N)
        im2 = ((-int(k2[0])) % N, (-int(k2[1])) % N, (-int(k2[2])) % N)

        e1_par, e2_par, e3_par, n_hat = triad_solenoidal_frame(k1, k2, k3)
        u1 = u_hat[i1]
        u2 = u_hat[i2]
        u3 = u_hat[i3]

        u1_par = complex(np.dot(u1, e1_par))
        u2_par = complex(np.dot(u2, e2_par))
        u2_perp = complex(np.dot(u2, n_hat))
        u3_par = complex(np.dot(u3, e3_par))
        u3_perp = complex(np.dot(u3, n_hat))

        if abs(u1_par) < 1e-14 or abs(u2_par) < 1e-14 or abs(u3_par) < 1e-14:
            continue
        if abs(u2_perp) < 1e-14 or abs(u3_perp) < 1e-14:
            continue

        # Desired phases:
        # g_par > 0 -> t_R = Re(i g_par u1_par u2_par u3_par) > 0 when phase sum = -pi/2
        # c13 < 0   -> -y_I = -Im(c13 u1_par u2_perp u3_perp) > 0 when phase sum = +pi/2
        target_phi2_par = -np.angle(u1_par * u3_par) - 0.5 * np.pi
        target_phi2_perp = -np.angle(u1_par * u3_perp) + 0.5 * np.pi

        curr_phi2_par = np.angle(u2_par)
        curr_phi2_perp = np.angle(u2_perp)

        # Shortest wrapped angular shift
        d_par = np.angle(np.exp(1j * (target_phi2_par - curr_phi2_par)))
        d_perp = np.angle(np.exp(1j * (target_phi2_perp - curr_phi2_perp)))

        new_u2_par = abs(u2_par) * np.exp(1j * (curr_phi2_par + coupling_strength * d_par))
        new_u2_perp = abs(u2_perp) * np.exp(1j * (curr_phi2_perp + coupling_strength * d_perp))

        new_u2 = new_u2_par * e2_par + new_u2_perp * n_hat
        u_hat[i2] = new_u2
        u_hat[im2] = np.conj(new_u2)
        n_locked += 1

    return u_hat, n_locked


# ---------------------------------------------------------------------------
# 3D Dealiased Pseudo-Spectral Forced Incompressible Navier-Stokes Solver
# ---------------------------------------------------------------------------


@dataclass
class DNSResult:
    """Outputs and diagnostics from the 3D pseudo-spectral forced Navier-Stokes run."""

    N: int
    nu: float
    eps_force: float
    dt: float
    n_steps: int
    t_final: float
    eddy_turnovers: float
    wall_seconds: float
    u_hat_final: np.ndarray  # (N, N, N, 3) complex128
    snapshots: List[np.ndarray]  # list of stationary u_hat snapshots
    snapshot_times: List[float]
    times: np.ndarray
    energy_history: np.ndarray
    dissipation_history: np.ndarray
    re_lambda_final: float
    kmax_eta_final: float
    scale_flux_history: np.ndarray


def _rotational_rhs_dealiased(
    u_hat: np.ndarray,
    kx: np.ndarray,
    ky: np.ndarray,
    kz: np.ndarray,
    inv_ksq: np.ndarray,
    dmask3: np.ndarray,
) -> np.ndarray:
    """Compute ``Triads.navierQuad(u, u)`` via dealiased rotational form ``P_k(u x omega)``.

    Under the Lean Fourier convention ``u(x) = sum_k u_hat(k) exp(-i k . x)``:
        ``omega_hat(k) = -i (k x u_hat(k))``
        ``P_k(widehat{u x omega}) = P_k(widehat{-(u . grad) u}) = Triads.navierQuad(u, u)``.
    Requires only 6 3D FFTs per call (3 forward for u, 3 for omega -> 3 inverse for u x omega;
    here u -> phys via fftn, omega -> phys via fftn, cross -> fourier via ifftn).
    """
    u_d = u_hat * dmask3
    # omega_hat = -i (k x u_hat)
    w_hat = np.empty_like(u_d)
    w_hat[..., 0] = -1j * (ky * u_d[..., 2] - kz * u_d[..., 1])
    w_hat[..., 1] = -1j * (kz * u_d[..., 0] - kx * u_d[..., 2])
    w_hat[..., 2] = -1j * (kx * u_d[..., 1] - ky * u_d[..., 0])

    u_phys = np.fft.fftn(u_d, axes=(0, 1, 2)).real
    w_phys = np.fft.fftn(w_hat, axes=(0, 1, 2)).real

    # Nonlinear term u x omega in physical space
    nl_phys = np.empty_like(u_phys)
    nl_phys[..., 0] = u_phys[..., 1] * w_phys[..., 2] - u_phys[..., 2] * w_phys[..., 1]
    nl_phys[..., 1] = u_phys[..., 2] * w_phys[..., 0] - u_phys[..., 0] * w_phys[..., 2]
    nl_phys[..., 2] = u_phys[..., 0] * w_phys[..., 1] - u_phys[..., 1] * w_phys[..., 0]

    nl_hat = np.fft.ifftn(nl_phys, axes=(0, 1, 2)) * dmask3
    # Exact Leray projection P_k
    k_dot = kx * nl_hat[..., 0] + ky * nl_hat[..., 1] + kz * nl_hat[..., 2]
    fac = k_dot * inv_ksq
    nl_hat[..., 0] -= fac * kx
    nl_hat[..., 1] -= fac * ky
    nl_hat[..., 2] -= fac * kz
    nl_hat[0, 0, 0, :] = 0.0
    return nl_hat


def run_forced_ns_dns(
    N: int = 48,
    nu: float = 0.015,
    eps_force: float = 0.30,
    k_force_max: float = 2.0,
    dt: float = 0.005,
    n_steps: int = 1200,
    n_snapshots: int = 4,
    spinup_fraction: float = 0.5,
    seed: int = 20261204,
) -> DNSResult:
    """Integrate forced 3D incompressible Navier-Stokes on ``[0, 2*pi)^3`` via dealiased RK4-IF.

    Uses exact exponential integrating factor for viscous damping ``-nu |k|^2 u_hat`` and
    isotropic constant-power low-wavenumber forcing on ``1 <= |k| <= k_force_max``:
        ``f_hat(k) = (eps_force / (2 E_force)) u_hat(k)``,
    which injects exact power ``eps_force`` while preserving solenoidal symmetry and
    imposing zero external triad phase locking.
    """
    import time

    t0 = time.perf_counter()
    kx, ky, kz, k_sq = grid_wavevectors(N)
    kmag = np.sqrt(k_sq)
    dmask = dealias_mask(N)
    dmask3 = dmask[..., None]
    inv_ksq = np.where(k_sq > 0, 1.0 / np.where(k_sq > 0, k_sq, 1), 0.0)
    force_mask = (kmag >= 1.0 - 1e-12) & (kmag <= k_force_max + 1e-12) & dmask

    # Integrating factor multipliers for half and full RK4 step
    e_half = np.exp(-0.5 * nu * k_sq * dt)[..., None]
    e_full = e_half * e_half

    # Smooth low-k solenoidal initial condition (random phases)
    u_hat = generate_gaussian_solenoidal_field(
        N=N, k_min=1.0, k_max=min(4.0, N / 3.0 - 0.5), slope=-2.0, energy=0.5, seed=seed
    )
    u_hat = u_hat * dmask3

    def rhs_total(u_h: np.ndarray) -> np.ndarray:
        nl = _rotational_rhs_dealiased(u_h, kx, ky, kz, inv_ksq, dmask3)
        if eps_force > 0.0:
            e_f = 0.5 * float(np.sum(np.abs(u_h[force_mask]) ** 2))
            if e_f > 1e-12:
                gain = eps_force / (2.0 * e_f)
                nl[force_mask] += gain * u_h[force_mask]
        return nl

    diag_stride = max(1, n_steps // 60)
    times_list: List[float] = []
    energy_list: List[float] = []
    diss_list: List[float] = []
    flux_list: List[float] = []

    k_mid_sq = int(np.floor((N / 6.0) ** 2))
    spinup_step = int(n_steps * spinup_fraction)
    if n_snapshots > 1:
        snap_steps = set(
            np.linspace(spinup_step, n_steps, n_snapshots, dtype=int).tolist()
        )
    else:
        snap_steps = {n_steps}

    snapshots: List[np.ndarray] = []
    snapshot_times: List[float] = []

    for step in range(1, n_steps + 1):
        k1 = rhs_total(u_hat)
        u2 = (u_hat + 0.5 * dt * k1) * e_half
        k2 = rhs_total(u2)
        u3 = u_hat * e_half + 0.5 * dt * k2
        k3 = rhs_total(u3)
        u4 = u_hat * e_full + dt * (k3 * e_half)
        k4 = rhs_total(u4)

        u_hat = (
            u_hat * e_full
            + (dt / 6.0) * (k1 * e_full + 2.0 * (k2 + k3) * e_half + k4)
        ) * dmask3

        if step % diag_stride == 0 or step == n_steps:
            e_now = field_energy(u_hat)
            if not np.isfinite(e_now) or e_now > 1e6:
                raise FloatingPointError(
                    f"DNS diverged at step {step}: E={e_now}; reduce dt={dt}"
                )
            enstrophy = 0.5 * float(np.sum(k_sq * np.sum(np.abs(u_hat) ** 2, axis=-1)))
            diss = 2.0 * nu * enstrophy
            times_list.append(step * dt)
            energy_list.append(e_now)
            diss_list.append(diss)
            flux_list.append(scale_flux(u_hat, k_mid_sq, dealias=True))

        if step in snap_steps:
            snapshots.append(u_hat.copy())
            snapshot_times.append(step * dt)

    # Final turbulence metrics
    e_final = field_energy(u_hat)
    enstrophy_final = 0.5 * float(np.sum(k_sq * np.sum(np.abs(u_hat) ** 2, axis=-1)))
    diss_final = 2.0 * nu * enstrophy_final
    u_rms = np.sqrt(2.0 * e_final / 3.0)
    # Integral length scale L = (3*pi / (4 E)) * sum (E(k) / |k|)
    e_mode = 0.5 * np.sum(np.abs(u_hat) ** 2, axis=-1)
    nonzero = k_sq > 0
    l_int = (
        (3.0 * np.pi / (4.0 * e_final)) * float(np.sum(e_mode[nonzero] / kmag[nonzero]))
        if e_final > 0.0
        else 1.0
    )
    t_eddy = l_int / u_rms if u_rms > 0.0 else 1.0
    t_final = n_steps * dt
    eddy_turnovers = t_final / t_eddy

    # Taylor microscale lambda = sqrt(15 * nu * u_rms^2 / diss)
    if diss_final > 0.0 and nu > 0.0:
        lam = np.sqrt(15.0 * nu * (u_rms ** 2) / diss_final)
        re_lambda = float(u_rms * lam / nu)
        eta = float((nu ** 3 / diss_final) ** 0.25)
    else:
        re_lambda = 0.0
        eta = 0.0
    kmax_dealias = float(np.floor(N / 3.0))
    kmax_eta = kmax_dealias * eta

    wall_seconds = time.perf_counter() - t0
    return DNSResult(
        N=N,
        nu=nu,
        eps_force=eps_force,
        dt=dt,
        n_steps=n_steps,
        t_final=t_final,
        eddy_turnovers=float(eddy_turnovers),
        wall_seconds=float(wall_seconds),
        u_hat_final=u_hat,
        snapshots=snapshots,
        snapshot_times=snapshot_times,
        times=np.asarray(times_list, dtype=np.float64),
        energy_history=np.asarray(energy_list, dtype=np.float64),
        dissipation_history=np.asarray(diss_list, dtype=np.float64),
        re_lambda_final=re_lambda,
        kmax_eta_final=kmax_eta,
        scale_flux_history=np.asarray(flux_list, dtype=np.float64),
    )
