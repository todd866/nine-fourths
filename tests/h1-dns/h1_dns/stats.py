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
from typing import Any, Dict, Optional, Sequence

import numpy as np

from .surrogates import TriadSurrogateSampler
from .triads import (
    TriadSet,
    bicoherence_sq,
    extract_triad_channels,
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
class DistributionSummary:
    """Per-triad empirical distribution summary across ``N_T`` triads."""

    mean: float
    std: float
    median: float
    q05: float
    q25: float
    q75: float
    q95: float
    skewness: float
    frac_positive: float


@dataclass(frozen=True)
class ChannelAssay:
    """Per-triad distribution and dual-surrogate null comparison for one triad channel."""

    distribution: DistributionSummary
    vs_phase: NullSummary
    vs_sign: NullSummary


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
    # Primary & co-primary null comparisons (original preregistration, unchanged)
    T_S_vs_phase: NullSummary
    T_S_vs_sign: NullSummary
    T_band_vs_phase: NullSummary
    T_band_vs_sign: NullSummary
    # Secondary bicoherence diagnostics
    b2_par_vs_phase: NullSummary
    b2_perp_vs_phase: NullSummary
    # Pre-registered decision verdict (original primary): "DETECTED", "PARTIAL", or "NULL"
    verdict: str
    # Amendment 1 co-primary 3D out-of-plane separating component & channel instrumentation
    mean_M3: np.ndarray
    mean_S_perp_matrix: np.ndarray
    two_point_sign_mean_T_S_perp: float
    T_S_perp_vs_phase: NullSummary
    T_S_perp_vs_sign: NullSummary
    verdict_perp: str
    channels: Dict[str, ChannelAssay]

    def to_dict(self) -> Dict[str, Any]:
        """JSON-serialisable dictionary representation."""
        d = asdict(self)
        for key in (
            "mean_M0",
            "mean_M1",
            "mean_M2",
            "mean_M3",
            "mean_S_matrix",
            "band_S_matrix",
            "mean_S_perp_matrix",
        ):
            d[key] = np.asarray(d[key]).tolist()
        return d

    def format_summary(self, label: str = "Field") -> str:
        """Human-readable multi-line report of observed statistics, nulls, and verdicts."""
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
            f"Two-point sign-symmetric exact mean E[T_S] = {self.two_point_sign_mean_T_S:.3e} | "
            f"E[T_S_perp] = {self.two_point_sign_mean_T_S_perp:.3e}",
            "",
            "Primary statistic T_S = mean(S_{01}(t)) = mean(4 t_R |Y|^2) [unchanged]:",
            f"  observed = {self.T_S_vs_phase.observed:+.6e} "
            f"(||mean S||_F = {np.sqrt(2.0) * abs(self.T_S_vs_phase.observed):.6e})",
            f"  vs phase null: mean={self.T_S_vs_phase.null_mean:+.3e}, "
            f"std={self.T_S_vs_phase.null_std:.3e}, z={self.T_S_vs_phase.z_score:+.2f}, "
            f"p={self.T_S_vs_phase.p_value_two_sided:.4f}",
            f"  vs sign  null: mean={self.T_S_vs_sign.null_mean:+.3e}, "
            f"std={self.T_S_vs_sign.null_std:.3e}, z={self.T_S_vs_sign.z_score:+.2f}, "
            f"p={self.T_S_vs_sign.p_value_two_sided:.4f}",
            "",
            "Co-primary statistic T_band = S(mean M0, mean M1, mean M2)_{01} [unchanged]:",
            f"  observed = {self.T_band_vs_phase.observed:+.6e}",
            f"  vs phase null: mean={self.T_band_vs_phase.null_mean:+.3e}, "
            f"std={self.T_band_vs_phase.null_std:.3e}, z={self.T_band_vs_phase.z_score:+.2f}, "
            f"p={self.T_band_vs_phase.p_value_two_sided:.4f}",
            f"  vs sign  null: mean={self.T_band_vs_sign.null_mean:+.3e}, "
            f"std={self.T_band_vs_sign.null_std:.3e}, z={self.T_band_vs_sign.z_score:+.2f}, "
            f"p={self.T_band_vs_sign.p_value_two_sided:.4f}",
            "",
            "Amendment 1 co-primary 3D statistic T_S_perp = mean(S(M2, M1, M3)_{01}) = mean(-4 y_I |T_par|^2):",
            f"  observed = {self.T_S_perp_vs_phase.observed:+.6e} "
            f"(||mean S_perp||_F = {np.sqrt(2.0) * abs(self.T_S_perp_vs_phase.observed):.6e})",
            f"  vs phase null: mean={self.T_S_perp_vs_phase.null_mean:+.3e}, "
            f"std={self.T_S_perp_vs_phase.null_std:.3e}, z={self.T_S_perp_vs_phase.z_score:+.2f}, "
            f"p={self.T_S_perp_vs_phase.p_value_two_sided:.4f}",
            f"  vs sign  null: mean={self.T_S_perp_vs_sign.null_mean:+.3e}, "
            f"std={self.T_S_perp_vs_sign.null_std:.3e}, z={self.T_S_perp_vs_sign.z_score:+.2f}, "
            f"p={self.T_S_perp_vs_sign.p_value_two_sided:.4f}",
            "",
            "Secondary squared bicoherence (PhaseCascade.bicoherenceSq):",
            f"  b2_par  = {self.b2_par_vs_phase.observed:.6e} "
            f"(phase null mean={self.b2_par_vs_phase.null_mean:.3e}, "
            f"z={self.b2_par_vs_phase.z_score:+.2f}, p={self.b2_par_vs_phase.p_value_two_sided:.4f})",
            f"  b2_perp = {self.b2_perp_vs_phase.observed:.6e} "
            f"(phase null mean={self.b2_perp_vs_phase.null_mean:.3e}, "
            f"z={self.b2_perp_vs_phase.z_score:+.2f}, p={self.b2_perp_vs_phase.p_value_two_sided:.4f})",
            "",
            "Instrumented per-triad channels (distribution & dual-surrogate means):",
        ]
        for ch_name, ch in self.channels.items():
            d = ch.distribution
            lines.append(
                f"  {ch_name:23s}: mean={d.mean:+.4e} std={d.std:.3e} med={d.median:+.3e} "
                f"pos={d.frac_positive:.3f} | "
                f"ph z={ch.vs_phase.z_score:+6.2f} (p={ch.vs_phase.p_value_two_sided:.4f}) | "
                f"sg z={ch.vs_sign.z_score:+6.2f} (p={ch.vs_sign.p_value_two_sided:.4f})"
            )
        lines.extend(
            [
                "",
                f"VERDICT (original primary, alpha={self.alpha}, |z|>={self.z_floor}): {self.verdict}",
                f"VERDICT_PERP (Amendment 1 co-primary T_S_perp, alpha={self.alpha}, |z|>={self.z_floor}): {self.verdict_perp}",
            ]
        )
        return "\n".join(lines)


@dataclass(frozen=True)
class H1EnsembleResult:
    """Multi-snapshot stationary ensemble assay result (Amendment 1)."""

    grid_n: int
    k_min: float
    k_max: float
    n_snapshots: int
    n_triads: int
    n_surrogates: int
    alpha: float
    z_floor: float
    mean_kinetic_energy: float
    mean_scale_flux_mid: Optional[float]
    k_sq_mid: int
    T_S_vs_phase: NullSummary
    T_S_vs_sign: NullSummary
    T_S_snap_se: float
    T_S_perp_vs_phase: NullSummary
    T_S_perp_vs_sign: NullSummary
    T_S_perp_snap_se: float
    verdict_T_S: str
    verdict_perp: str
    channels: Dict[str, ChannelAssay]
    channel_snap_se: Dict[str, float]

    def to_dict(self) -> Dict[str, Any]:
        return asdict(self)

    def format_summary(self, label: str = "Ensemble") -> str:
        lines = [
            f"=== H1 Multi-Snapshot Ensemble Assay: {label} ===",
            f"Grid: {self.grid_n}^3 | Band: k in [{self.k_min:g}, {self.k_max:g}] | "
            f"Snapshots: {self.n_snapshots} | Triads/snap: {self.n_triads} | "
            f"Surrogates: {self.n_surrogates} each",
            f"Mean E = {self.mean_kinetic_energy:.6g}"
            + (
                f" | Mean Pi(|k|^2 <= {self.k_sq_mid}) = {self.mean_scale_flux_mid:+.6g}"
                if self.mean_scale_flux_mid is not None
                else ""
            ),
            "",
            "Original primary T_S = mean(4 t_R |Y|^2):",
            f"  ensemble mean = {self.T_S_vs_phase.observed:+.6e} (snap SE={self.T_S_snap_se:.3e})",
            f"  vs phase null: z={self.T_S_vs_phase.z_score:+.2f}, p={self.T_S_vs_phase.p_value_two_sided:.4f} | "
            f"vs sign null: z={self.T_S_vs_sign.z_score:+.2f}, p={self.T_S_vs_sign.p_value_two_sided:.4f}",
            f"  verdict_T_S = {self.verdict_T_S}",
            "",
            "Amendment 1 co-primary T_S_perp = mean(-4 y_I |T_par|^2):",
            f"  ensemble mean = {self.T_S_perp_vs_phase.observed:+.6e} (snap SE={self.T_S_perp_snap_se:.3e})",
            f"  vs phase null: z={self.T_S_perp_vs_phase.z_score:+.2f}, p={self.T_S_perp_vs_phase.p_value_two_sided:.4f} | "
            f"vs sign null: z={self.T_S_perp_vs_sign.z_score:+.2f}, p={self.T_S_perp_vs_sign.p_value_two_sided:.4f}",
            f"  verdict_perp = {self.verdict_perp}",
            "",
            "Instrumented channels (pooled triad distribution, snapshot SE, dual surrogates):",
        ]
        for ch_name, ch in self.channels.items():
            d = ch.distribution
            se = self.channel_snap_se[ch_name]
            lines.append(
                f"  {ch_name:23s}: mean={d.mean:+.4e} (snap_SE={se:.2e}) std={d.std:.3e} "
                f"med={d.median:+.3e} pos={d.frac_positive:.3f} | "
                f"ph z={ch.vs_phase.z_score:+6.2f} (p={ch.vs_phase.p_value_two_sided:.4f}) | "
                f"sg z={ch.vs_sign.z_score:+6.2f} (p={ch.vs_sign.p_value_two_sided:.4f})"
            )
        return "\n".join(lines)


def _summarize_distribution(values: np.ndarray) -> DistributionSummary:
    """Compute descriptive statistics for a 1D per-triad sample array."""
    arr = np.asarray(values, dtype=np.float64).ravel()
    n = arr.shape[0]
    mu = float(np.mean(arr))
    sd = float(np.std(arr, ddof=1)) if n > 1 else 0.0
    q05, q25, med, q75, q95 = np.quantile(arr, [0.05, 0.25, 0.50, 0.75, 0.95])
    if sd > 0.0:
        skew = float(np.mean(((arr - mu) / sd) ** 3))
    else:
        skew = 0.0
    frac_pos = float(np.mean(arr > 0.0))
    return DistributionSummary(
        mean=mu,
        std=sd,
        median=float(med),
        q05=float(q05),
        q25=float(q25),
        q75=float(q75),
        q95=float(q95),
        skewness=skew,
        frac_positive=frac_pos,
    )


def _single_stat_verdict(vs_phase: NullSummary, vs_sign: NullSummary, alpha: float, z_floor: float) -> str:
    """Pre-registered dual-null decision rule (alpha, |z| >= z_floor against both nulls)."""
    ph_pass = (vs_phase.p_value_two_sided < alpha) and (abs(vs_phase.z_score) >= z_floor)
    sg_pass = (vs_sign.p_value_two_sided < alpha) and (abs(vs_sign.z_score) >= z_floor)
    if ph_pass and sg_pass:
        return "DETECTED"
    if ph_pass or sg_pass:
        return "PARTIAL"
    return "NULL"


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


def _evaluate_channel_surrogates(
    t_par_norm: np.ndarray,
    y_val_norm: np.ndarray,
    y31_val_norm: np.ndarray,
    triad_factors: np.ndarray,
) -> Dict[str, np.ndarray]:
    """Vectorised surrogate means for all Amendment 1 channels and ``s_perp``.

    Under unit-modulus phase/sign triad multipliers ``F_t = f_1 f_2 f_3``:
    - ``T_par(t) -> F_t T_par(t)``, ``Y(t) -> F_t Y(t)``, ``Y_31(t) -> F_t Y_31(t)``,
    - ``|T_par(t)|^2`` and ``|Y(t)|^2`` are strictly invariant.
    """
    t_surr = triad_factors * t_par_norm[None, :]
    y_surr = triad_factors * y_val_norm[None, :]
    y31_surr = triad_factors * y31_val_norm[None, :]

    t_r = t_surr.real
    y_i = y_surr.imag
    y31_i = y31_surr.imag
    y_abs_sq = (np.abs(y_val_norm) ** 2)[None, :]
    t_abs_sq = (np.abs(t_par_norm) ** 2)[None, :]

    return {
        "t_R": np.mean(t_r, axis=1),
        "y_I": np.mean(y_i, axis=1),
        "transfer_outplane": np.mean(-2.0 * y_i, axis=1),
        "transfer_outplane_y31": np.mean(-2.0 * y31_i, axis=1),
        "transfer_outplane_total": np.mean(-2.0 * (y_i + y31_i), axis=1),
        "transfer_full_k2": np.mean(2.0 * t_r - 2.0 * y_i - 2.0 * y31_i, axis=1),
        "s_hat": 4.0 * np.mean(t_r * y_abs_sq, axis=1),
        "s_perp": -4.0 * np.mean(y_i * t_abs_sq, axis=1),
    }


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

    # Extract solenoidal triad components, exact response slices, and Amendment 1 channels
    u1_par, u2_par, u2_perp, u3_par, u3_perp, weights = extract_triad_components(u_hat, triads)
    M0, M1, M2 = slices_from_components(
        u1_par, u2_par, u2_perp, u3_par, u3_perp, triads.g_par, triads.c13, weights=weights
    )
    ch = extract_triad_channels(u_hat, triads)
    M3 = ch.M3
    S_triads = separating_test_2x2(M0, M1, M2)  # (N_T, 2, 2)
    S_perp_triads = separating_test_2x2(M2, M1, M3)  # (N_T, 2, 2)

    mean_M0 = np.mean(M0, axis=0)
    mean_M1 = np.mean(M1, axis=0)
    mean_M2 = np.mean(M2, axis=0)
    mean_M3 = np.mean(M3, axis=0)
    mean_S_matrix = np.mean(S_triads, axis=0)
    band_S_matrix = separating_test_2x2(mean_M0, mean_M1, mean_M2)
    mean_S_perp_matrix = np.mean(S_perp_triads, axis=0)

    obs_T_S = float(mean_S_matrix[0, 1])
    obs_T_band = float(band_S_matrix[0, 1])
    obs_T_S_perp = float(mean_S_perp_matrix[0, 1])

    # Exact two-point sign-symmetric ensemble {+u, -u}: M_r(-u) = -M_r(u), S(-u) = -S(u)
    S_neg = separating_test_2x2(-M0, -M1, -M2)
    two_point_mean = float(0.5 * (obs_T_S + float(np.mean(S_neg[:, 0, 1]))))
    S_perp_neg = separating_test_2x2(-M2, -M1, -M3)
    two_point_mean_perp = float(0.5 * (obs_T_S_perp + float(np.mean(S_perp_neg[:, 0, 1]))))

    # Prepare normalised T_par and Y for exact surrogate evaluation
    t_par_norm = ch.t_par_norm
    y_val_norm = ch.y_val_norm
    y31_val_norm = ch.y31_val_norm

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

    ch_ph = _evaluate_channel_surrogates(t_par_norm, y_val_norm, y31_val_norm, phase_factors)
    ch_sg = _evaluate_channel_surrogates(t_par_norm, y_val_norm, y31_val_norm, sign_factors)

    T_S_vs_phase = _summarize_null(obs_T_S, ts_ph, one_sided_upper=False)
    T_S_vs_sign = _summarize_null(obs_T_S, ts_sg, one_sided_upper=False)
    T_band_vs_phase = _summarize_null(obs_T_band, tb_ph, one_sided_upper=False)
    T_band_vs_sign = _summarize_null(obs_T_band, tb_sg, one_sided_upper=False)
    b2_par_vs_phase = _summarize_null(obs_b2_par, b2p_ph, one_sided_upper=True)
    b2_perp_vs_phase = _summarize_null(obs_b2_perp, b2o_ph, one_sided_upper=True)

    T_S_perp_vs_phase = _summarize_null(obs_T_S_perp, ch_ph["s_perp"], one_sided_upper=False)
    T_S_perp_vs_sign = _summarize_null(obs_T_S_perp, ch_sg["s_perp"], one_sided_upper=False)
    verdict_perp = _single_stat_verdict(T_S_perp_vs_phase, T_S_perp_vs_sign, cfg.alpha, cfg.z_floor)

    obs_channel_arrays = {
        "t_R": ch.t_r,
        "y_I": ch.y_i,
        "transfer_outplane": ch.transfer_outplane,
        "transfer_outplane_y31": ch.transfer_outplane_y31,
        "transfer_outplane_total": ch.transfer_outplane_total,
        "transfer_full_k2": ch.transfer_full_k2,
        "s_hat": ch.s_hat,
        "s_perp": ch.s_perp,
    }
    channels: Dict[str, ChannelAssay] = {}
    for ch_name, arr in obs_channel_arrays.items():
        dist = _summarize_distribution(arr)
        channels[ch_name] = ChannelAssay(
            distribution=dist,
            vs_phase=_summarize_null(dist.mean, ch_ph[ch_name], one_sided_upper=False),
            vs_sign=_summarize_null(dist.mean, ch_sg[ch_name], one_sided_upper=False),
        )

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
        mean_M3=mean_M3,
        mean_S_perp_matrix=mean_S_perp_matrix,
        two_point_sign_mean_T_S_perp=two_point_mean_perp,
        T_S_perp_vs_phase=T_S_perp_vs_phase,
        T_S_perp_vs_sign=T_S_perp_vs_sign,
        verdict_perp=verdict_perp,
        channels=channels,
    )


def evaluate_h1_ensemble(
    fields: Sequence[np.ndarray],
    config: H1TestConfig | None = None,
    *,
    is_fourier: bool = False,
    triads: TriadSet | None = None,
    project_incompressible: bool = True,
) -> H1EnsembleResult:
    """Evaluate original ``T_S``, Amendment 1 ``T_S_perp``, and all channels across multiple snapshots.

    Averages per-snapshot triad means across ``M = len(fields)`` snapshots and constructs
    exact snapshot-averaged phase-randomised and Rademacher sign-symmetric null ensembles
    (drawing independent surrogate realisations per snapshot). Also reports the empirical
    snapshot-to-snapshot standard error ``std(snap_means, ddof=1) / sqrt(M)`` for every
    channel to expose any temporal correlation across snapshots.
    """
    if len(fields) == 0:
        raise ValueError("fields must contain at least one snapshot")

    cfg = config if config is not None else H1TestConfig()
    u_hats = []
    for f in fields:
        uh = np.asarray(f, dtype=np.complex128) if is_fourier else to_fourier(f)
        if project_incompressible:
            uh = leray_project_field(uh, zero_mean=True)
        u_hats.append(uh)

    N = u_hats[0].shape[0]
    if triads is None:
        triads = select_band_triads(
            N=N,
            k_min=cfg.k_min,
            k_max=cfg.k_max,
            n_triads=cfg.n_triads,
            min_sin_angle=cfg.min_sin_angle,
            seed=cfg.triad_seed,
        )

    channel_names = (
        "t_R",
        "y_I",
        "transfer_outplane",
        "transfer_outplane_y31",
        "transfer_outplane_total",
        "transfer_full_k2",
        "s_hat",
        "s_perp",
    )
    snap_means: Dict[str, list[float]] = {k: [] for k in channel_names}
    pooled_vals: Dict[str, list[np.ndarray]] = {k: [] for k in channel_names}
    ph_acc: Dict[str, np.ndarray] = {k: np.zeros(cfg.n_surrogates, dtype=np.float64) for k in channel_names}
    sg_acc: Dict[str, np.ndarray] = {k: np.zeros(cfg.n_surrogates, dtype=np.float64) for k in channel_names}

    sampler = TriadSurrogateSampler.from_triads(triads)
    rng_phase = np.random.default_rng(cfg.phase_seed)
    rng_sign = np.random.default_rng(cfg.sign_seed)

    k_sq_mid = int(np.floor(((cfg.k_min + cfg.k_max) / 2.0) ** 2))
    energies = []
    fluxes = []

    for uh in u_hats:
        energies.append(field_energy(uh))
        if cfg.compute_scale_flux:
            fluxes.append(scale_flux(uh, k_sq_mid, dealias=True))

        ch = extract_triad_channels(uh, triads)
        obs_map = {
            "t_R": ch.t_r,
            "y_I": ch.y_i,
            "transfer_outplane": ch.transfer_outplane,
            "transfer_outplane_y31": ch.transfer_outplane_y31,
            "transfer_outplane_total": ch.transfer_outplane_total,
            "transfer_full_k2": ch.transfer_full_k2,
            "s_hat": ch.s_hat,
            "s_perp": ch.s_perp,
        }
        for k in channel_names:
            snap_means[k].append(float(np.mean(obs_map[k])))
            pooled_vals[k].append(obs_map[k])

        phase_factors = sampler.sample_phase_triad_factors(rng_phase, cfg.n_surrogates)
        sign_factors = sampler.sample_rademacher_triad_factors(rng_sign, cfg.n_surrogates)
        ch_ph = _evaluate_channel_surrogates(ch.t_par_norm, ch.y_val_norm, ch.y31_val_norm, phase_factors)
        ch_sg = _evaluate_channel_surrogates(ch.t_par_norm, ch.y_val_norm, ch.y31_val_norm, sign_factors)
        for k in channel_names:
            ph_acc[k] += ch_ph[k]
            sg_acc[k] += ch_sg[k]

    n_snaps = len(u_hats)
    channels: Dict[str, ChannelAssay] = {}
    channel_snap_se: Dict[str, float] = {}
    for k in channel_names:
        pooled = np.concatenate(pooled_vals[k], axis=0)
        dist = _summarize_distribution(pooled)
        ens_mean = float(np.mean(snap_means[k]))
        se = float(np.std(snap_means[k], ddof=1) / np.sqrt(n_snaps)) if n_snaps > 1 else 0.0
        channel_snap_se[k] = se
        channels[k] = ChannelAssay(
            distribution=dist,
            vs_phase=_summarize_null(ens_mean, ph_acc[k] / n_snaps, one_sided_upper=False),
            vs_sign=_summarize_null(ens_mean, sg_acc[k] / n_snaps, one_sided_upper=False),
        )

    t_s_ph = channels["s_hat"].vs_phase
    t_s_sg = channels["s_hat"].vs_sign
    t_sp_ph = channels["s_perp"].vs_phase
    t_sp_sg = channels["s_perp"].vs_sign

    return H1EnsembleResult(
        grid_n=N,
        k_min=cfg.k_min,
        k_max=cfg.k_max,
        n_snapshots=n_snaps,
        n_triads=triads.n_triads,
        n_surrogates=cfg.n_surrogates,
        alpha=cfg.alpha,
        z_floor=cfg.z_floor,
        mean_kinetic_energy=float(np.mean(energies)),
        mean_scale_flux_mid=float(np.mean(fluxes)) if fluxes else None,
        k_sq_mid=k_sq_mid,
        T_S_vs_phase=t_s_ph,
        T_S_vs_sign=t_s_sg,
        T_S_snap_se=channel_snap_se["s_hat"],
        T_S_perp_vs_phase=t_sp_ph,
        T_S_perp_vs_sign=t_sp_sg,
        T_S_perp_snap_se=channel_snap_se["s_perp"],
        verdict_T_S=_single_stat_verdict(t_s_ph, t_s_sg, cfg.alpha, cfg.z_floor),
        verdict_perp=_single_stat_verdict(t_sp_ph, t_sp_sg, cfg.alpha, cfg.z_floor),
        channels=channels,
        channel_snap_se=channel_snap_se,
    )
