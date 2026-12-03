"""Pre-registered statistical test for Hypothesis H1 against spectrum-preserving surrogates.

Implements the exact decision rule frozen in ``PREREGISTRATION.md`` §4:
- Primary statistic ``T_S``: mean per-triad separating-test scalar ``mean(S_{01}(t))`` from
  ``Whole.separatingTest`` applied to normalised ``2x2`` triad response slices ``M_r(t)``.
- Co-primary statistic ``T_band``: band-averaged separating-test scalar
  ``separatingTest(mean(M0), mean(M1), mean(M2))_{01}``.
- Secondary diagnostics: in-plane and out-of-plane squared bicoherence
  (``PhaseCascade.bicoherenceSq``) and midpoint scale-crossing flux (``PhaseCascade.scaleFlux``).
- Dual null ensembles: continuous Hermitian phase randomisation (``PhaseCascade.phaseSurrogate``)
  and Rademacher half-space sign flips (``PhaseCascade.rademacherSurrogate``), plus exact
  verification of the two-point sign-symmetric ensemble (``PhaseCascade.twoPointSymmetricEnsemble``).
"""

from __future__ import annotations

from dataclasses import dataclass, asdict
from typing import Any, Dict, Optional

import numpy as np

from .surrogates import TriadSurrogateSampler
from .triads import (
    TriadSet,
    bicoherence_sq,
    extract_triad_components,
    field_energy,
    leray_project_field,
    scale_flux,
    select_band_triads,
    separating_test_2x2,
    slices_from_components,
    to_fourier,
)


@dataclass(frozen=True)
class H1TestConfig:
    """Frozen configuration for the pre-registered H1 separating-test assay."""

    k_min: float = 4.0
    k_max: float = 24.0
    n_triads: int = 2000
    min_sin_angle: float = 0.25
    n_surrogates: int = 500
    alpha: float = 0.01
    z_floor: float = 3.0
    triad_seed: int = 20261204
    phase_seed: int = 100001
    sign_seed: int = 200001
    compute_scale_flux: bool = True


@dataclass(frozen=True)
class NullSummary:
    """Summary of one surrogate null distribution against an observed scalar statistic."""

    observed: float
    null_mean: float
    null_std: float
    null_q025: float
    null_q975: float
    z_score: float
    p_value_two_sided: float


@dataclass(frozen=True)
class H1TestResult:
    """Complete output of the pre-registered H1 triad separating-test analysis."""

    grid_n: int
    k_min: float
    k_max: float
    n_triads: int
    n_surrogates: int
    alpha: float
    z_floor: float
    kinetic_energy: float
    scale_flux_mid: Optional[float]
    k_sq_mid: int
    # Observed slice-averaged matrices & separating commutators
    mean_M0: np.ndarray
    mean_M1: np.ndarray
    mean_M2: np.ndarray
    mean_S_matrix: np.ndarray
    band_S_matrix: np.ndarray
    two_point_sign_mean_T_S: float
    # Primary & co-primary null comparisons
    T_S_vs_phase: NullSummary
    T_S_vs_sign: NullSummary
    T_band_vs_phase: NullSummary
    T_band_vs_sign: NullSummary
    # Secondary bicoherence diagnostics
    b2_par_vs_phase: NullSummary
    b2_perp_vs_phase: NullSummary
    # Pre-registered decision verdict: "DETECTED", "PARTIAL", or "NULL"
    verdict: str

    def to_dict(self) -> Dict[str, Any]:
        """JSON-serialisable dictionary representation."""
        d = asdict(self)
        for key in ("mean_M0", "mean_M1", "mean_M2", "mean_S_matrix", "band_S_matrix"):
            d[key] = np.asarray(d[key]).tolist()
        return d

    def format_summary(self, label: str = "Field") -> str:
        """Human-readable multi-line report of observed statistics, nulls, and verdict."""
        lines = [
            f"=== H1 Triad Separating-Test Result: {label} ===",
            f"Grid: {self.grid_n}^3 | Band: k in [{self.k_min:g}, {self.k_max:g}] "
            f"| Triads: {self.n_triads} | Surrogates: {self.n_surrogates} each",
            f"Kinetic energy E = {self.kinetic_energy:.6g}"
            + (
                f" | Scale flux Pi(|k|^2 <= {self.k_sq_mid}) = {self.scale_flux_mid:+.6g}"
                if self.scale_flux_mid is not None
                else ""
            ),
            f"Two-point sign-symmetric exact mean E[T_S] = {self.two_point_sign_mean_T_S:.3e}",
            "",
            "Primary statistic T_S = mean(S_{01}(t)):",
            f"  observed = {self.T_S_vs_phase.observed:+.6e} "
            f"(||mean S||_F = {np.sqrt(2.0) * abs(self.T_S_vs_phase.observed):.6e})",
            f"  vs phase null: mean={self.T_S_vs_phase.null_mean:+.3e}, "
            f"std={self.T_S_vs_phase.null_std:.3e}, z={self.T_S_vs_phase.z_score:+.2f}, "
            f"p={self.T_S_vs_phase.p_value_two_sided:.4f}",
            f"  vs sign  null: mean={self.T_S_vs_sign.null_mean:+.3e}, "
            f"std={self.T_S_vs_sign.null_std:.3e}, z={self.T_S_vs_sign.z_score:+.2f}, "
            f"p={self.T_S_vs_sign.p_value_two_sided:.4f}",
            "",
            "Co-primary statistic T_band = S(mean M0, mean M1, mean M2)_{01}:",
            f"  observed = {self.T_band_vs_phase.observed:+.6e}",
            f"  vs phase null: mean={self.T_band_vs_phase.null_mean:+.3e}, "
            f"std={self.T_band_vs_phase.null_std:.3e}, z={self.T_band_vs_phase.z_score:+.2f}, "
            f"p={self.T_band_vs_phase.p_value_two_sided:.4f}",
            f"  vs sign  null: mean={self.T_band_vs_sign.null_mean:+.3e}, "
            f"std={self.T_band_vs_sign.null_std:.3e}, z={self.T_band_vs_sign.z_score:+.2f}, "
            f"p={self.T_band_vs_sign.p_value_two_sided:.4f}",
            "",
            "Secondary squared bicoherence (PhaseCascade.bicoherenceSq):",
            f"  b2_par  = {self.b2_par_vs_phase.observed:.6e} "
            f"(phase null mean={self.b2_par_vs_phase.null_mean:.3e}, "
            f"z={self.b2_par_vs_phase.z_score:+.2f}, p={self.b2_par_vs_phase.p_value_two_sided:.4f})",
            f"  b2_perp = {self.b2_perp_vs_phase.observed:.6e} "
            f"(phase null mean={self.b2_perp_vs_phase.null_mean:.3e}, "
            f"z={self.b2_perp_vs_phase.z_score:+.2f}, p={self.b2_perp_vs_phase.p_value_two_sided:.4f})",
            "",
            f"VERDICT (alpha={self.alpha}, |z|>={self.z_floor}): {self.verdict}",
        ]
        return "\n".join(lines)


def _summarize_null(observed: float, samples: np.ndarray, one_sided_upper: bool = False) -> NullSummary:
    """Compute mean, std, 95% interval, z-score, and Phipson-Smyth empirical p-value."""
    samples = np.asarray(samples, dtype=np.float64)
    n_b = samples.shape[0]
    mu = float(np.mean(samples))
    sd = float(np.std(samples, ddof=1)) if n_b > 1 else 0.0
    q025, q975 = np.quantile(samples, [0.025, 0.975])
    if sd > 0.0:
        z = (observed - mu) / sd
    else:
        z = float(np.sign(observed - mu) * np.inf) if observed != mu else 0.0
    if one_sided_upper:
        exceed = int(np.sum(samples >= observed))
    else:
        exceed = int(np.sum(np.abs(samples - mu) >= abs(observed - mu)))
    p_val = float((1 + exceed) / (n_b + 1))
    return NullSummary(
        observed=float(observed),
        null_mean=mu,
        null_std=sd,
        null_q025=float(q025),
        null_q975=float(q975),
        z_score=float(z),
        p_value_two_sided=p_val,
    )


def _evaluate_surrogate_batch(
    t_par_norm: np.ndarray,
    y_val_norm: np.ndarray,
    bic_par_prod: np.ndarray,
    bic_par_den: float,
    bic_perp_prod: np.ndarray,
    bic_perp_den: float,
    triad_factors: np.ndarray,
) -> tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    """Vectorised evaluation of ``(T_S, T_band, b2_par, b2_perp)`` over ``B`` surrogate draws.

    Uses the exact identity that multiplying each mode by ``exp(i * waveSign(k) * xi(posRep(k)))``
    multiplies both ``T_par(t)`` and ``Y(t)`` by ``F_t = f_1 f_2 f_3`` while leaving ``|Y(t)|^2``,
    normalisation weights ``W(t)``, and bicoherence denominators strictly invariant.
    """
    # triad_factors has shape (B, N_T), complex128 or float64
    t_surr = triad_factors * t_par_norm[None, :]  # (B, N_T)
    y_surr = triad_factors * y_val_norm[None, :]  # (B, N_T)

    # Per-triad separating scalar s(t) = 4 * Re(T_par(t)) * |Y(t)|^2
    y_abs_sq = np.abs(y_val_norm) ** 2  # (N_T,), strictly invariant under unit-modulus F_t
    t_s_samples = 4.0 * np.mean(t_surr.real * y_abs_sq[None, :], axis=1)

    # Band-averaged slices: T_band = 4 * mean(t_R) * (mean(y_R)^2 + mean(y_I)^2)
    mean_t_r = np.mean(t_surr.real, axis=1)
    mean_y = np.mean(y_surr, axis=1)
    t_band_samples = 4.0 * mean_t_r * (mean_y.real ** 2 + mean_y.imag ** 2)

    # Squared bicoherence
    if bic_par_den > 0.0:
        b2_par_samples = (np.abs(triad_factors @ bic_par_prod) ** 2) / bic_par_den
    else:
        b2_par_samples = np.zeros(triad_factors.shape[0], dtype=np.float64)

    if bic_perp_den > 0.0:
        b2_perp_samples = (np.abs(triad_factors @ bic_perp_prod) ** 2) / bic_perp_den
    else:
        b2_perp_samples = np.zeros(triad_factors.shape[0], dtype=np.float64)

    return t_s_samples, t_band_samples, b2_par_samples, b2_perp_samples


def evaluate_h1_test(
    field: np.ndarray,
    config: H1TestConfig | None = None,
    *,
    is_fourier: bool = False,
    triads: TriadSet | None = None,
    project_incompressible: bool = True,
) -> H1TestResult:
    """Run the complete pre-registered H1 separating-test assay on a 3D velocity field.

    Parameters
    ----------
    field:
        Either physical velocity ``u(x)`` of shape ``(N, N, N, 3)`` (``is_fourier=False``)
        or Fourier velocity ``u_hat(k)`` of shape ``(N, N, N, 3)`` (``is_fourier=True``).
    config:
        Pre-registered test parameters (defaults to ``H1TestConfig()``).
    is_fourier:
        Set ``True`` if ``field`` is already in the ``Unification.Triads`` Fourier representation.
    triads:
        Optional pre-selected ``TriadSet`` (if ``None``, selects via ``select_band_triads``).
    project_incompressible:
        If ``True`` (default), applies exact ``Triads.leray`` projection and zeros ``k = 0``.
    """
    cfg = config if config is not None else H1TestConfig()
    u_hat = np.asarray(field, dtype=np.complex128) if is_fourier else to_fourier(field)
    if project_incompressible:
        u_hat = leray_project_field(u_hat, zero_mean=True)
    N = u_hat.shape[0]

    if triads is None:
        triads = select_band_triads(
            N=N,
            k_min=cfg.k_min,
            k_max=cfg.k_max,
            n_triads=cfg.n_triads,
            min_sin_angle=cfg.min_sin_angle,
            seed=cfg.triad_seed,
        )

    # Extract solenoidal triad components and exact response slices
    u1_par, u2_par, u2_perp, u3_par, u3_perp, weights = extract_triad_components(u_hat, triads)
    M0, M1, M2 = slices_from_components(
        u1_par, u2_par, u2_perp, u3_par, u3_perp, triads.g_par, triads.c13, weights=weights
    )
    S_triads = separating_test_2x2(M0, M1, M2)  # (N_T, 2, 2)

    mean_M0 = np.mean(M0, axis=0)
    mean_M1 = np.mean(M1, axis=0)
    mean_M2 = np.mean(M2, axis=0)
    mean_S_matrix = np.mean(S_triads, axis=0)
    band_S_matrix = separating_test_2x2(mean_M0, mean_M1, mean_M2)

    obs_T_S = float(mean_S_matrix[0, 1])
    obs_T_band = float(band_S_matrix[0, 1])

    # Exact two-point sign-symmetric ensemble {+u, -u}: M_r(-u) = -M_r(u), S(-u) = -S(u)
    S_neg = separating_test_2x2(-M0, -M1, -M2)
    two_point_mean = float(0.5 * (obs_T_S + float(np.mean(S_neg[:, 0, 1]))))

    # Prepare normalised T_par and Y for exact surrogate evaluation
    inv_w = np.where(weights > 0.0, 1.0 / np.where(weights > 0.0, weights, 1.0), 0.0)
    t_par_norm = 1j * triads.g_par * (u1_par * u2_par * u3_par) * inv_w
    y_val_norm = triads.c13 * (u1_par * u2_perp * u3_perp) * inv_w

    # Unit-normalised triad amplitudes for squared bicoherence
    u1_raw = u_hat[triads.idx1]
    u2_raw = u_hat[triads.idx2]
    u3_raw = u_hat[triads.idx3]
    n1 = np.linalg.norm(u1_raw, axis=1)
    n2 = np.linalg.norm(u2_raw, axis=1)
    n3 = np.linalg.norm(u3_raw, axis=1)
    inv_n1 = np.where(n1 > 0.0, 1.0 / np.where(n1 > 0.0, n1, 1.0), 0.0)
    inv_n2 = np.where(n2 > 0.0, 1.0 / np.where(n2 > 0.0, n2, 1.0), 0.0)
    inv_n3 = np.where(n3 > 0.0, 1.0 / np.where(n3 > 0.0, n3, 1.0), 0.0)

    u1p_u = u1_par * inv_n1
    u2p_u = u2_par * inv_n2
    u2o_u = u2_perp * inv_n2
    u3p_u = u3_par * inv_n3
    u3o_u = u3_perp * inv_n3

    sgn_g = np.sign(triads.g_par)
    sgn_c = np.sign(triads.c13)

    X_par = sgn_g * u1p_u * u3p_u
    Y_par = u2p_u
    X_perp = sgn_c * u1p_u * u3o_u
    Y_perp = u2o_u

    obs_b2_par = bicoherence_sq(X_par, Y_par)
    obs_b2_perp = bicoherence_sq(X_perp, Y_perp)

    bic_par_prod = X_par * Y_par
    bic_par_den = float(np.sum(np.abs(X_par) ** 2) * np.sum(np.abs(Y_par) ** 2))
    bic_perp_prod = X_perp * Y_perp
    bic_perp_den = float(np.sum(np.abs(X_perp) ** 2) * np.sum(np.abs(Y_perp) ** 2))

    # Build surrogate sampler & evaluate both null ensembles
    sampler = TriadSurrogateSampler.from_triads(triads)
    rng_phase = np.random.default_rng(cfg.phase_seed)
    rng_sign = np.random.default_rng(cfg.sign_seed)

    phase_factors = sampler.sample_phase_triad_factors(rng_phase, cfg.n_surrogates)
    sign_factors = sampler.sample_rademacher_triad_factors(rng_sign, cfg.n_surrogates)

    ts_ph, tb_ph, b2p_ph, b2o_ph = _evaluate_surrogate_batch(
        t_par_norm, y_val_norm, bic_par_prod, bic_par_den, bic_perp_prod, bic_perp_den, phase_factors
    )
    ts_sg, tb_sg, _, _ = _evaluate_surrogate_batch(
        t_par_norm, y_val_norm, bic_par_prod, bic_par_den, bic_perp_prod, bic_perp_den, sign_factors
    )

    T_S_vs_phase = _summarize_null(obs_T_S, ts_ph, one_sided_upper=False)
    T_S_vs_sign = _summarize_null(obs_T_S, ts_sg, one_sided_upper=False)
    T_band_vs_phase = _summarize_null(obs_T_band, tb_ph, one_sided_upper=False)
    T_band_vs_sign = _summarize_null(obs_T_band, tb_sg, one_sided_upper=False)
    b2_par_vs_phase = _summarize_null(obs_b2_par, b2p_ph, one_sided_upper=True)
    b2_perp_vs_phase = _summarize_null(obs_b2_perp, b2o_ph, one_sided_upper=True)

    # Pre-registered decision rule (PREREGISTRATION.md §4.3)
    primary_pass = (
        (T_S_vs_phase.p_value_two_sided < cfg.alpha)
        and (T_S_vs_sign.p_value_two_sided < cfg.alpha)
        and (abs(T_S_vs_phase.z_score) >= cfg.z_floor)
        and (abs(T_S_vs_sign.z_score) >= cfg.z_floor)
    )
    band_pass = (
        (T_band_vs_phase.p_value_two_sided < cfg.alpha)
        and (T_band_vs_sign.p_value_two_sided < cfg.alpha)
    )
    any_pass = (
        (T_S_vs_phase.p_value_two_sided < cfg.alpha and abs(T_S_vs_phase.z_score) >= cfg.z_floor)
        or (T_S_vs_sign.p_value_two_sided < cfg.alpha and abs(T_S_vs_sign.z_score) >= cfg.z_floor)
        or band_pass
    )

    if primary_pass and band_pass:
        verdict = "DETECTED"
    elif any_pass:
        verdict = "PARTIAL"
    else:
        verdict = "NULL"

    k_sq_mid = int(np.floor(((cfg.k_min + cfg.k_max) / 2.0) ** 2))
    flux_mid = scale_flux(u_hat, k_sq_mid, dealias=True) if cfg.compute_scale_flux else None

    return H1TestResult(
        grid_n=N,
        k_min=cfg.k_min,
        k_max=cfg.k_max,
        n_triads=triads.n_triads,
        n_surrogates=cfg.n_surrogates,
        alpha=cfg.alpha,
        z_floor=cfg.z_floor,
        kinetic_energy=field_energy(u_hat),
        scale_flux_mid=flux_mid,
        k_sq_mid=k_sq_mid,
        mean_M0=mean_M0,
        mean_M1=mean_M1,
        mean_M2=mean_M2,
        mean_S_matrix=mean_S_matrix,
        band_S_matrix=band_S_matrix,
        two_point_sign_mean_T_S=two_point_mean,
        T_S_vs_phase=T_S_vs_phase,
        T_S_vs_sign=T_S_vs_sign,
        T_band_vs_phase=T_band_vs_phase,
        T_band_vs_sign=T_band_vs_sign,
        b2_par_vs_phase=b2_par_vs_phase,
        b2_perp_vs_phase=b2_perp_vs_phase,
        verdict=verdict,
    )
