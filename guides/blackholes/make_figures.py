#!/usr/bin/env python3
"""
Generate publication-grade figures, animations, and storyboard stills for:
  "Black Hole Horizons as Registration Boundaries:
   Metatime, Landauer Saturation, and Machine-Checked Thermodynamics"

Every plotted quantity is computed directly from the exact formulas formalised
in `lean/mathlib/Unification/BlackHole.lean` and
`lean/mathlib/Unification/Collapse.lean` (plus standard GR/QFT
relations clearly distinguished in captions and annotations).

Usage:
  .venv/bin/python make_figures.py              # regenerate everything
  .venv/bin/python make_figures.py --stills     # Figures 1-6 + animation stills
  .venv/bin/python make_figures.py --anims      # Animations (GIF + MP4) + stills
  .venv/bin/python make_figures.py --only fig1 fig2
  .venv/bin/python make_figures.py --verify     # run numerical physics checks only
"""

from __future__ import annotations

import argparse
import math
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.patches as patches
from matplotlib.collections import PolyCollection
from matplotlib.lines import Line2D
import numpy as np
from scipy import integrate, special, stats
from scipy.spatial import SphericalVoronoi

# ---------------------------------------------------------------------------
# Paths
# ---------------------------------------------------------------------------
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from ninefourths_style import audit, fit_box  # noqa: E402

ROOT = Path(__file__).resolve().parent
FIG_DIR = ROOT / "figures"
ANIM_DIR = ROOT / "animations"
FIG_DIR.mkdir(exist_ok=True)
ANIM_DIR.mkdir(exist_ok=True)

# ---------------------------------------------------------------------------
# Restrained Editorial Physics Palette (Nature Physics / Quanta inspired)
# ---------------------------------------------------------------------------
PAL = {
    "ink": "#18202B",
    "ink_mid": "#4A5568",
    "ink_soft": "#718096",
    "grid": "#E4E8EF",
    "bg_panel": "#FAFBFD",
    "bg_interior": "#EEF1F6",
    "blue": "#1B4F8A",
    "blue_mid": "#3D78B2",
    "blue_light": "#DDEAF7",
    "teal": "#126B74",
    "teal_mid": "#2B939D",
    "teal_light": "#DEF1F2",
    "vermilion": "#B63A27",
    "vermilion_mid": "#D86248",
    "vermilion_light": "#FBE7E3",
    "ochre": "#B07518",
    "ochre_mid": "#D49B35",
    "ochre_light": "#FCF3DF",
    "plum": "#5B487B",
    "plum_light": "#EDE8F5",
    "slate": "#526071",
    "white": "#FFFFFF",
}

# ---------------------------------------------------------------------------
# Page geometry
# ---------------------------------------------------------------------------
# blackholes.tex places every figure at \textwidth, measured at 480.85 pt =
# 6.654 in wide with a 10.079 in text height by
# `python3 tools/figures/onpage.py --measure guides/blackholes/blackholes.tex`.
#
# A figure drawn wider than that is scaled down by LaTeX, and every label in it
# scales with it: these figures were drawn 11.2 to 12.2 in wide, so their labels
# reached the page near 4 pt. Note that scaling a figure down in shape does not
# fix this -- the text keeps its point size while the panels shrink, so it
# collides with everything. What fixes it is giving each panel the full width,
# which means stacking panels that used to sit side by side. There is room: a
# figure may be 9 in tall and still leave space for a caption.
TEXT_WIDTH_IN = 6.654
TEXT_HEIGHT_IN = 10.079

# A figure is a float, so its caption and the space above it come out of the same
# page. In practice a figure taller than about 8.6 in draws "Float too large for
# page" and is carried to the end of the document; Figures 3 and 5 are sized just
# under that. Check with: tectonic guides/blackholes/blackholes.tex --keep-logs


def configure_style() -> None:
    """Configure crisp editorial serif + STIX math styling."""
    plt.rcParams.update({
        "font.family": "serif",
        "font.serif": ["STIXGeneral", "DejaVu Serif"],
        "mathtext.fontset": "stix",
        "font.size": 9.5,
        "axes.titlesize": 10.5,
        "axes.titleweight": "normal",
        "axes.labelsize": 9.8,
        "axes.edgecolor": PAL["ink"],
        "axes.linewidth": 0.85,
        "axes.labelcolor": PAL["ink"],
        "xtick.color": PAL["ink"],
        "ytick.color": PAL["ink"],
        "xtick.labelsize": 8.6,
        "ytick.labelsize": 8.6,
        "xtick.major.width": 0.75,
        "ytick.major.width": 0.75,
        "xtick.major.size": 3.5,
        "ytick.major.size": 3.5,
        "xtick.minor.size": 2.0,
        "ytick.minor.size": 2.0,
        "legend.frameon": True,
        "legend.facecolor": "#FFFFFF",
        "legend.edgecolor": "#D6DCE5",
        "legend.framealpha": 0.94,
        "legend.fontsize": 8.2,
        "figure.facecolor": "#FFFFFF",
        "axes.facecolor": "#FFFFFF",
        "savefig.facecolor": "#FFFFFF",
        "pdf.fonttype": 42,
        "ps.fonttype": 42,
    })

def style_axes(ax: plt.Axes, grid: str = "both") -> None:
    ax.spines["top"].set_visible(False)
    ax.spines["right"].set_visible(False)
    ax.spines["left"].set_color(PAL["ink"])
    ax.spines["bottom"].set_color(PAL["ink"])
    if grid in ("both", "x", "y"):
        ax.grid(True, axis=grid, color=PAL["grid"], linewidth=0.55, linestyle="-", zorder=0)
    ax.set_axisbelow(True)

def panel_label(ax: plt.Axes, letter: str, title: str, tag: str | None = None, y: float = 1.04) -> None:
    ax.text(
        0.0, y, f"{letter}",
        transform=ax.transAxes, fontsize=11.5, fontweight="bold",
        color=PAL["ink"], va="bottom", ha="left",
    )
    ax.text(
        0.048, y, title,
        transform=ax.transAxes, fontsize=10.2, fontweight="normal",
        color=PAL["ink"], va="bottom", ha="left",
    )
    if tag:
        ax.text(
            1.0, y + 0.002, tag,
            transform=ax.transAxes, fontsize=7.6, color=PAL["ink_mid"],
            va="bottom", ha="right",
            bbox=dict(boxstyle="round,pad=0.22", facecolor="#F4F6FA", edgecolor="#D8DEE8", linewidth=0.6),
        )

LAYOUT_PROBLEMS: list[str] = []


def report_layout() -> None:
    """One line at the end of a run, so a collision cannot pass unnoticed."""
    if LAYOUT_PROBLEMS:
        print(f"layout problems: {len(LAYOUT_PROBLEMS)}")
    else:
        print("layout problems: none")


def save_figure(fig: plt.Figure, stem: str) -> None:
    pdf_path = FIG_DIR / f"{stem}.pdf"
    png_path = FIG_DIR / f"{stem}.png"
    # Audit before writing: a collision is cheaper to find here than in the PDF.
    # tight=True: this save crops to the artists, so figcheck's width rule is
    # what catches a label that has wandered off the canvas.
    LAYOUT_PROBLEMS.extend(f"{stem}: {p}" for p in audit(fig, stem, tight=True))
    fig.savefig(pdf_path, bbox_inches="tight", pad_inches=0.08)
    fig.savefig(png_path, dpi=300, bbox_inches="tight", pad_inches=0.08)
    plt.close(fig)
    print(f"  saved {pdf_path.relative_to(ROOT)} and {png_path.relative_to(ROOT)}")

# ---------------------------------------------------------------------------
# Exact Physics Functions (matching BlackHole.lean & Collapse.lean)
# ---------------------------------------------------------------------------
def redshift_f(r_over_rs: np.ndarray | float) -> np.ndarray | float:
    """f(r) = sqrt(1 - r_s / r) for r >= r_s (BlackHole.lean: redshift)."""
    x = np.asarray(r_over_rs, dtype=float)
    return np.sqrt(np.maximum(0.0, 1.0 - 1.0 / x))

def cycloid_r(eta: np.ndarray | float, r0: float = 4.0) -> np.ndarray | float:
    """r(eta) / r_s = (r0 / 2) * (1 + cos(eta)) (BlackHole.lean: infallRadius)."""
    return 0.5 * r0 * (1.0 + np.cos(eta))

def cycloid_tau(eta: np.ndarray | float, r0: float = 4.0) -> np.ndarray | float:
    """tau(eta) / (r_s / c) = sqrt(r0^3 / 4) * (eta + sin(eta)) (BlackHole.lean: infallProperTime).
    Uses r_s = 2 G M / c^2 so r0^3 / (8 G M) = (r0/r_s)^3 / 4 * (r_s/c)^2."""
    return np.sqrt(r0**3 / 4.0) * (eta + np.sin(eta))

def horizon_eta(r0: float = 4.0) -> float:
    """eta_s = arccos(2 r_s / r0 - 1) (BlackHole.lean: horizonCycloidAngle)."""
    return float(np.arccos(2.0 / r0 - 1.0))

def infall_coord_time_analytic(eta: np.ndarray | float, r0: float = 4.0) -> np.ndarray | float:
    """Exact Schwarzschild coordinate time c*t(eta)/r_s along radial free fall from rest at r0 (MTW §25.5)."""
    s = np.sqrt(r0 - 1.0)
    t_half = np.tan(0.5 * np.asarray(eta, dtype=float))
    term1 = s * (eta + 0.5 * r0 * (eta + np.sin(eta)))
    with np.errstate(divide="ignore", invalid="ignore"):
        term2 = np.log(np.abs((s + t_half) / (s - t_half)))
    return term1 + term2

def infall_ef_time_analytic(eta: np.ndarray | float, r0: float = 4.0) -> np.ndarray | float:
    """Ingoing Eddington-Finkelstein time c*t_tilde/r_s = c*t/r_s + ln|r/r_s - 1|.
    Smooth across r = r_s because the logarithmic singularities cancel identically."""
    eta_arr = np.asarray(eta, dtype=float)
    s = np.sqrt(r0 - 1.0)
    t_half = np.tan(0.5 * eta_arr)
    # Exact algebraic cancellation of (s - tan(eta/2)):
    # r/r_s - 1 = r0 cos^2(eta/2) - 1 = (s^2 - tan^2(eta/2)) / (1 + tan^2(eta/2))
    # => | (s + t)/(s - t) * (r/r_s - 1) | = (s + t)^2 / (1 + t^2) = (s cos(eta/2) + sin(eta/2))^2
    c_half = np.cos(0.5 * eta_arr)
    s_half = np.sin(0.5 * eta_arr)
    smooth_log = 2.0 * np.log(np.abs(s * c_half + s_half))
    term1 = s * (eta_arr + 0.5 * r0 * (eta_arr + np.sin(eta_arr)))
    return term1 + smooth_log

def infall_coord_time_integrand(u: float, r0: float = 4.0) -> float:
    """Exact integrand from BlackHole.lean: infallCoordTimeIntegrand in units r_s = c = 1."""
    return np.sqrt(1.0 - 1.0 / r0) / ((1.0 - 1.0 / u) * np.sqrt(1.0 / u - 1.0 / r0))

def tortoise_integral(r: np.ndarray | float, r1: float) -> np.ndarray | float:
    """Exact tortoise integral int_r^{r1} du / f(u)^2 = (r1 - r) + ln((r1 - 1)/(r - 1))."""
    r_arr = np.asarray(r, dtype=float)
    return (r1 - r_arr) + np.log((r1 - 1.0) / (r_arr - 1.0))

def sphere_coord_pdf(x: np.ndarray, n: int) -> np.ndarray:
    """Exact marginal PDF of a 1-Lipschitz linear readout x_1 on S^{n-1}."""
    x = np.asarray(x, dtype=float)
    log_norm = special.gammaln(0.5 * n) - 0.5 * np.log(np.pi) - special.gammaln(0.5 * (n - 1))
    out = np.zeros_like(x)
    mask = np.abs(x) < 1.0
    if n == 3:
        out[np.abs(x) <= 1.0] = 0.5
    else:
        out[mask] = np.exp(log_norm + 0.5 * (n - 3) * np.log1p(-x[mask] ** 2))
    return out

def sphere_tail_prob(delta: float, n: int) -> float:
    """Exact P(|x_1| >= delta) on S^{n-1} using regularized incomplete beta function."""
    # Since x_1^2 ~ Beta(1/2, (n-1)/2), P(x_1^2 >= delta^2) = 1 - I_{delta^2}(1/2, (n-1)/2)
    # = I_{1 - delta^2}((n-1)/2, 1/2)
    return float(special.betainc(0.5 * (n - 1), 0.5, 1.0 - delta**2))

def binary_entropy_bits(p: np.ndarray | float) -> np.ndarray | float:
    p_arr = np.asarray(p, dtype=float)
    p_c = np.clip(p_arr, 1e-300, 1.0 - 1e-16)
    h = -(p_c * np.log2(p_c) + (1.0 - p_c) * np.log2(1.0 - p_c))
    h = np.where((p_arr <= 0.0) | (p_arr >= 1.0), 0.0, h)
    return h

def buchdahl_pressure_ratio(compactness: np.ndarray | float) -> np.ndarray | float:
    """p_c / (rho c^2) = (1 - f) / (3 f - 1) where f = sqrt(1 - 2 GM/(Rc^2)) (Collapse.lean)."""
    c_val = np.asarray(compactness, dtype=float)
    f = np.sqrt(np.maximum(0.0, 1.0 - 2.0 * c_val))
    return (1.0 - f) / (3.0 * f - 1.0)


# ---------------------------------------------------------------------------
# Numerical Verification Suite
# ---------------------------------------------------------------------------
def run_verification() -> None:
    print("Running numerical verification of all physics formulas...")
    r0 = 4.0
    # 1. Verify cycloid satisfies geodesic ODE: (dr/deta)^2 = r_s * (1/r - 1/r0) * (dtau/deta)^2
    etas = np.linspace(0.05, np.pi - 0.05, 50)
    dr = -0.5 * r0 * np.sin(etas)
    dtau = np.sqrt(r0**3 / 4.0) * (1.0 + np.cos(etas))
    r_val = cycloid_r(etas, r0)
    lhs = dr**2
    rhs = (1.0 / r_val - 1.0 / r0) * dtau**2
    assert np.max(np.abs(lhs - rhs)) < 1e-12, "Geodesic ODE mismatch"

    # 2. Verify analytic coordinate time vs scipy.integrate.quad of BlackHole.lean integrand
    eta_s = horizon_eta(r0)
    assert abs(cycloid_r(eta_s, r0) - 1.0) < 1e-14
    for r_test in [3.0, 2.0, 1.4, 1.1, 1.02]:
        eta_test = np.arccos(2.0 * r_test / r0 - 1.0)
        t_num, _ = integrate.quad(infall_coord_time_integrand, r_test, r0, args=(r0,), epsabs=1e-11, epsrel=1e-11)
        t_ana = infall_coord_time_analytic(eta_test, r0)
        assert abs(t_num - t_ana) < 1e-8, f"Coord time mismatch at r={r_test}: {t_num} vs {t_ana}"
        # Verify EF smooth cancellation matches t + ln(r - 1)
        t_ef_direct = t_ana + np.log(r_test - 1.0)
        t_ef_smooth = infall_ef_time_analytic(eta_test, r0)
        assert abs(t_ef_direct - t_ef_smooth) < 1e-11, f"EF mismatch at r={r_test}"

    # 3. Verify Landauer saturation & Smarr relation in SI units
    G = 6.67430e-11
    c = 2.99792458e8
    hbar = 1.054571817e-34
    kB = 1.380649e-23
    for M in [1e12, 1.98847e30, 1e39]:
        T_H = hbar * c**3 / (8 * np.pi * G * M * kB)
        S = 4 * np.pi * G * M**2 * kB / (hbar * c)
        dE_dM = c**2
        dN_dM = 8 * np.pi * G * M / (hbar * c * np.log(2))
        ratio_landauer = (dE_dM / dN_dM) / (kB * T_H * np.log(2))
        ratio_smarr = (M * c**2) / (2 * T_H * S)
        assert abs(ratio_landauer - 1.0) < 1e-14
        assert abs(ratio_smarr - 1.0) < 1e-14

    # 4. Verify sphere PDF normalization & tail probability
    for n in [3, 10, 100, 1000]:
        xs = np.linspace(-1.0, 1.0, 20001)
        area = np.trapezoid(sphere_coord_pdf(xs, n), xs)
        assert abs(area - 1.0) < 1e-4, f"PDF area for n={n}: {area}"
    assert abs(sphere_tail_prob(0.25, 3) - 0.75) < 1e-12

    # 5. Verify Buchdahl surfaceFactor_gt_third
    assert abs(np.sqrt(1.0 - 2.0 * (4.0 / 9.0)) - 1.0 / 3.0) < 1e-15

    print("  All 5 physics verification checks passed.")


# ---------------------------------------------------------------------------
# Figure 1: Registration Freezing at the Event Horizon
# ---------------------------------------------------------------------------
def make_fig1() -> None:
    print("Generating Figure 1: Registration freezing at the horizon...")
    fig, (ax1, ax2) = plt.subplots(
        2, 1, figsize=(TEXT_WIDTH_IN, 7.1), gridspec_kw={"hspace": 0.34}
    )

    # --- Panel (a): Gravitational redshift f(r) = sqrt(1 - r_s/r) ---
    r_main = np.linspace(1.0, 8.0, 1500)
    f_main = redshift_f(r_main)

    ax1.axvspan(0.28, 1.0, color=PAL["bg_interior"], zorder=0)
    ax1.axvline(1.0, color=PAL["vermilion"], linestyle="--", linewidth=1.15, zorder=3)
    ax1.axhline(1.0, color=PAL["ink_soft"], linestyle=":", linewidth=0.9, zorder=1)
    ax1.plot(r_main, f_main, color=PAL["blue"], linewidth=2.2, zorder=4)
    ax1.fill_between(r_main, 0, f_main, color=PAL["blue_light"], alpha=0.45, zorder=2)

    # Key physical radii
    landmarks = [
        (1.0, 0.0, PAL["vermilion"], r"$r = r_{\mathrm{s}}$" + "\n" + r"$f = 0$", (1.18, 0.09), "left"),
        (1.5, redshift_f(1.5), PAL["ochre"], r"Photon sphere ($1.5\,r_{\mathrm{s}}$)", (1.95, 0.45), "left"),
        (3.0, redshift_f(3.0), PAL["teal"], r"ISCO ($3\,r_{\mathrm{s}}$)", (3.38, 0.72), "left"),
    ]
    for rx, fy, col, lbl, xy_txt, ha in landmarks:
        ax1.scatter([rx], [fy], color=col, s=34, zorder=6, edgecolor="white", linewidth=0.8)
        ax1.annotate(
            lbl, xy=(rx, fy), xytext=xy_txt,
            fontsize=8.0, color=col, ha=ha, va="center",
            arrowprops=dict(arrowstyle="-", color=col, lw=0.75, shrinkA=2, shrinkB=4),
            zorder=6,
        )

    ax1.text(0.64, 0.54, "Interior\n$r < r_{\\mathrm{s}}$\n(no static\nregistrars)",
             ha="center", va="center", fontsize=7.2, color=PAL["ink_mid"], style="italic")
    ax1.text(7.92, 1.015, r"$f(r) \to 1$ as $r \to \infty$", ha="right", va="bottom",
             fontsize=8.0, color=PAL["ink_mid"])

    # Near-horizon zoom inset showing vertical tangent f(r) ~ sqrt(r/r_s - 1)
    ax_in = ax1.inset_axes([0.50, 0.14, 0.45, 0.40])
    r_z = np.linspace(1.0, 1.20, 600)
    ax_in.plot(r_z, redshift_f(r_z), color=PAL["blue"], lw=1.7)
    ax_in.plot(r_z, np.sqrt(r_z - 1.0), color=PAL["ink_soft"], lw=1.0, ls="--",
               label=r"$\sqrt{r/r_{\mathrm{s}}-1}$")
    ax_in.axvline(1.0, color=PAL["vermilion"], lw=0.9, ls="--")
    ax_in.set_xlim(0.99, 1.20)
    ax_in.set_ylim(-0.02, 0.48)
    ax_in.set_xticks([1.0, 1.1, 1.2])
    ax_in.set_yticks([0.0, 0.2, 0.4])
    ax_in.tick_params(labelsize=7.1, length=2.5)
    ax_in.set_title(r"Near-horizon limit $r \to r_{\mathrm{s}}^+$", fontsize=7.6, pad=2.5, color=PAL["ink"])
    ax_in.legend(loc="lower right", fontsize=6.9, frameon=False, handlelength=1.4)
    ax_in.set_facecolor("#FAFBFD")
    for sp in ax_in.spines.values():
        sp.set_color("#B8C2D0")
        sp.set_linewidth(0.7)

    ax1.set_xlim(0.28, 8.0)
    ax1.set_ylim(-0.03, 1.11)
    ax1.set_xlabel(r"Radial coordinate $r / r_{\mathrm{s}}$")
    ax1.set_ylabel(r"Static redshift factor $f(r) = \sqrt{1 - r_{\mathrm{s}}/r}$")
    style_axes(ax1)
    panel_label(ax1, "a", "Gravitational redshift factor", "[Theorem]")

    # --- Panel (b): Accumulated work & integer write count for a family of rate bounds ---
    r_b = np.linspace(1.0002, 6.0, 2500)
    f_b = redshift_f(r_b)

    families = [
        (24, PAL["blue"], 2.0, r"$B\Delta t = 24$"),
        (12, PAL["teal"], 1.8, r"$B\Delta t = 12$"),
        (6, PAL["ochre"], 1.7, r"$B\Delta t = 6$"),
        (3, PAL["plum"], 1.6, r"$B\Delta t = 3$"),
    ]

    ax2.axvline(1.0, color=PAL["vermilion"], linestyle="--", linewidth=1.15, zorder=3)

    # Highlight the eventual-zero zone for B*dt = 6 (cleanly visible)
    r_zero_6 = 1.0 / (1.0 - 1.0 / 6.0**2)
    r_zero_3 = 1.0 / (1.0 - 1.0 / 3.0**2)
    ax2.axvspan(1.0, r_zero_3, color=PAL["vermilion_light"], alpha=0.55, zorder=1)
    ax2.axvline(r_zero_3, color=PAL["plum"], linestyle=":", linewidth=0.95, zorder=2)

    for Bdt, col, lw, lbl in families:
        work_upper = Bdt * f_b
        count_max = np.floor(work_upper)
        # Smooth upper work bound
        ax2.plot(r_b, work_upper, color=col, linestyle="--", linewidth=0.95, alpha=0.55, zorder=3)
        # Exact integer write staircase
        ax2.step(r_b, count_max, where="post", color=col, linewidth=lw, zorder=4)
        # Direct end-of-curve label
        y_end = Bdt * redshift_f(6.0)
        ax2.text(6.08, y_end, lbl, color=col, fontsize=8.1, va="center", ha="left", fontweight="normal")

    # Callout for zero-write region (placed cleanly below the B*dt=3 step y=2)
    ax2.annotate(
        r"$|\mathrm{writes}| \equiv 0$ for $r < r_{\mathrm{stop}}(B\Delta t)$",
        xy=(1.06, 0.25), xytext=(2.20, 0.72),
        fontsize=7.6, color=PAL["vermilion"], ha="left", va="center",
        bbox=dict(boxstyle="round,pad=0.22", facecolor="#FFF9F7", edgecolor=PAL["vermilion_mid"], lw=0.7),
        arrowprops=dict(arrowstyle="->", color=PAL["vermilion"], lw=0.9, connectionstyle="arc3,rad=-0.10"),
        zorder=7,
    )

    # Compact legend explaining solid vs dashed
    legend_handles = [
        Line2D([0], [0], color=PAL["ink"], lw=1.8, label=r"Max integer writes $\lfloor B f(r)\Delta t\rfloor$"),
        Line2D([0], [0], color=PAL["ink_mid"], lw=1.0, ls="--", label=r"Work envelope $B f(r)\Delta t$"),
    ]
    ax2.legend(handles=legend_handles, loc="upper left", bbox_to_anchor=(0.04, 0.98))

    ax2.set_xlim(0.92, 6.95)
    ax2.set_ylim(-0.6, 24.5)
    ax2.set_xticks([1, 2, 3, 4, 5, 6])
    ax2.set_xlabel(r"Static registrar radius $r / r_{\mathrm{s}}$")
    ax2.set_ylabel(r"Writes / work in far interval $\Delta t$")
    style_axes(ax2)
    panel_label(ax2, "b", "Static write count vanishes at $r_{\\mathrm{s}}$", "[Theorem]")

    fig.subplots_adjust(left=0.10, right=0.97, bottom=0.07, top=0.94, hspace=0.34)
    save_figure(fig, "fig1_registration_freezing")


# ---------------------------------------------------------------------------
# Figure 2: Silent Change (Eddington-Finkelstein Spacetime + Time Comparison)
# ---------------------------------------------------------------------------
def make_fig2() -> None:
    print("Generating Figure 2: Silent change on Eddington-Finkelstein axes...")
    fig, (ax1, ax2) = plt.subplots(
        2, 1, figsize=(TEXT_WIDTH_IN, 7.6),
        gridspec_kw={"height_ratios": [1.15, 1.0], "hspace": 0.32}
    )

    r0 = 4.0
    eta_s = horizon_eta(r0)
    tau_H = cycloid_tau(eta_s, r0)
    tau_sing = cycloid_tau(np.pi, r0)

    # --- Panel (a): Ingoing Eddington-Finkelstein spacetime diagram ---
    # Axes: horizontal r/r_s in [0, 4.35], vertical c*t_tilde/r_s in [-2, 19.5]
    r_max = 4.35
    y_min, y_max = -2.2, 19.8

    # Interior shading
    ax1.axvspan(0.0, 1.0, color=PAL["bg_interior"], zorder=0)
    # Horizon line r = r_s (vertical outgoing null generator)
    ax1.axvline(1.0, color=PAL["vermilion"], linestyle="--", linewidth=1.4, zorder=4)

    # Singularity jagged line at r = 0
    y_zig = np.linspace(y_min, y_max, 90)
    x_zig = 0.045 * np.abs(np.sin(np.linspace(0, 32 * np.pi, 90)))
    ax1.plot(x_zig, y_zig, color=PAL["ink"], linewidth=1.35, zorder=5)
    ax1.text(0.14, 19.2, r"$r=0$" + "\nsingularity", fontsize=7.5, color=PAL["ink"],
             ha="left", va="top", fontweight="bold")

    # Ingoing null rays: v = t_tilde + r = const => t_tilde = v - r (slope -1)
    r_null = np.linspace(0.0, r_max, 200)
    for v_c in np.arange(0.0, 26.0, 3.0):
        ax1.plot(r_null, v_c - r_null, color="#C8D3E1", linewidth=0.55, linestyle="-", zorder=1)

    # Outgoing null rays: u = t_tilde - r - 2 ln|r - 1| = const
    r_out_ext = np.linspace(1.008, r_max, 300)
    for u_c in np.arange(-12.0, 18.0, 3.5):
        y_out = u_c + r_out_ext + 2.0 * np.log(r_out_ext - 1.0)
        ax1.plot(r_out_ext, y_out, color="#D8C8C4", linewidth=0.55, linestyle="-", zorder=1)
    r_out_int = np.linspace(0.02, 0.992, 200)
    for u_c in np.arange(0.0, 24.0, 4.0):
        y_out = u_c + r_out_int + 2.0 * np.log(1.0 - r_out_int)
        ax1.plot(r_out_int, y_out, color="#D8C8C4", linewidth=0.55, linestyle="-", zorder=1)

    # Faint slices of constant exterior Schwarzschild coordinate time t = const:
    # t_tilde = t + ln(r - 1)
    r_tslice = np.linspace(1.004, r_max, 300)
    for t_c in [0.0, 6.0, 12.0, 18.0]:
        y_ts = t_c + np.log(r_tslice - 1.0)
        ax1.plot(r_tslice, y_ts, color=PAL["blue_mid"], linewidth=0.85, linestyle=":", alpha=0.65, zorder=2)
        if y_min + 0.5 < t_c + np.log(r_max - 1.0) < y_max - 0.5:
            ax1.text(r_max - 0.06, t_c + np.log(r_max - 1.0) + 0.22,
                     rf"$ct/r_{{\mathrm{{s}}}}={int(t_c)}$",
                     fontsize=7.0, color=PAL["blue"], ha="right", va="bottom", alpha=0.85)

    # Exact tipped future light cones at selected radii
    def draw_light_cone(ax: plt.Axes, rc: float, yc: float, h: float = 1.45) -> None:
        # Ingoing ray: d(t_tilde)/dr = -1 => dr = -h for dy = h
        # Outgoing ray: d(t_tilde)/dr = (rc + 1) / (rc - 1) => dr = h * (rc - 1) / (rc + 1)
        # Keep cone edges capped nicely visually while strictly exact in angle!
        dr_in = -h
        dy_in = h
        if abs(rc - 1.0) < 1e-6:
            dr_out, dy_out = 0.0, h * 1.15
        else:
            # Normalize length of outgoing ray in (r, y) display coordinates
            # Aspect scale: dx ~ 4.35 over width, dy ~ 22 over height -> scale factor ~ 5
            slope_out = (rc + 1.0) / (rc - 1.0)
            if rc > 1.0:
                dy_out = h
                dr_out = dy_out / slope_out
            else:
                # Inside horizon, future outgoing ray has dy > 0 and dr < 0!
                # Check: ds^2 = -(1-1/r)dt_tilde^2 + (2/r)dt_tilde dr + (1+1/r)dr^2 = 0
                # (dt_tilde/dr) = -1 OR +(r+1)/(r-1) < 0. For future-directed (dv > 0):
                # along second null ray: dv = dt_tilde + dr = dr * (2r / (r - 1)) > 0 => dr < 0 and dt_tilde > 0!
                dy_out = h
                dr_out = dy_out / slope_out  # negative, smaller magnitude than -h

        # Cap horizontal extent visually by scaling both components proportionally along exact ray
        max_dr = 0.42
        scale_in = min(1.0, max_dr / max(abs(dr_in), 1e-9))
        scale_out = min(1.0, max_dr / max(abs(dr_out), 1e-9))
        p_in = (rc + dr_in * scale_in, yc + dy_in * scale_in)
        p_out = (rc + dr_out * scale_out, yc + dy_out * scale_out)

        poly = patches.Polygon(
            [(rc, yc), p_in, p_out],
            closed=True, facecolor=PAL["ochre_light"], edgecolor="none", alpha=0.85, zorder=5
        )
        ax.add_patch(poly)
        ax.plot([rc, p_in[0]], [yc, p_in[1]], color=PAL["ochre"], lw=1.0, zorder=6)
        ax.plot([rc, p_out[0]], [yc, p_out[1]], color=PAL["ochre"], lw=1.0, zorder=6)
        ax.scatter([rc], [yc], s=10, color=PAL["ochre"], zorder=7)

    for rc, yc in [(3.45, 2.2), (2.2, 4.8), (1.42, 7.6), (1.0, 10.6), (0.52, 13.8)]:
        draw_light_cone(ax1, rc, yc, h=2.1)

    # Exact radial free-fall worldline from r0 = 4 r_s
    etas = np.linspace(0.0, np.pi, 600)
    r_wl = cycloid_r(etas, r0)
    y_wl = infall_ef_time_analytic(etas, r0)
    # Shift vertical zero so release at eta=0 starts at y = 0 for clean reading
    y_shift = float(infall_ef_time_analytic(0.0, r0))
    y_wl = y_wl - y_shift

    # Split exterior vs interior segments of the worldline
    mask_ext = etas <= eta_s
    mask_int = etas >= eta_s
    ax1.plot(r_wl[mask_ext], y_wl[mask_ext], color=PAL["teal"], linewidth=2.4, zorder=7,
             label=r"Infalling geodesic ($r_0 = 4\,r_{\mathrm{s}}$)")
    ax1.plot(r_wl[mask_int], y_wl[mask_int], color=PAL["teal"], linewidth=2.4, linestyle="-", zorder=7)

    # Equal proper-time beads along worldline every d_tau = 1.5 r_s/c
    tau_grid = np.arange(0.0, tau_sing, 1.5)
    eta_beads = np.interp(tau_grid, cycloid_tau(etas, r0), etas)
    r_beads = cycloid_r(eta_beads, r0)
    y_beads = infall_ef_time_analytic(eta_beads, r0) - y_shift
    ax1.scatter(r_beads, y_beads, s=22, color="#FFFFFF", edgecolor=PAL["teal"], linewidth=1.2, zorder=8)

    # Horizon crossing marker
    y_H = float(infall_ef_time_analytic(eta_s, r0)) - y_shift
    y_sing_pt = float(infall_ef_time_analytic(np.pi, r0)) - y_shift
    ax1.scatter([1.0], [y_H], s=52, color=PAL["vermilion"], edgecolor="#FFFFFF", linewidth=1.1, zorder=9)
    ax1.scatter([0.0], [y_sing_pt], s=44, color=PAL["ink"], marker="X", zorder=9)

    ax1.annotate(
        r"Horizon crossing" + "\n" + rf"$\tau_{{\mathrm{{H}}}} = {tau_H:.2f}\,r_{{\mathrm{{s}}}}/c$"
        + "\n" + r"($t \to +\infty$)",
        xy=(1.0, y_H), xytext=(1.92, y_H + 0.45),
        fontsize=7.9, color=PAL["vermilion"], ha="left", va="center",
        bbox=dict(boxstyle="round,pad=0.25", facecolor="#FFF9F7", edgecolor=PAL["vermilion_mid"], lw=0.7),
        arrowprops=dict(arrowstyle="->", color=PAL["vermilion"], lw=0.95),
        zorder=10,
    )
    ax1.annotate(
        r"Release ($r_0=4\,r_{\mathrm{s}},\,\tau=0$)",
        xy=(4.0, 0.0), xytext=(2.55, -1.45),
        fontsize=7.8, color=PAL["teal"], ha="center", va="center",
        arrowprops=dict(arrowstyle="->", color=PAL["teal"], lw=0.85),
        zorder=9,
    )
    ax1.annotate(
        rf"$r=0$ at $\tau_{{\mathrm{{sing}}}} = {tau_sing:.2f}\,r_{{\mathrm{{s}}}}/c$",
        xy=(0.06, y_sing_pt), xytext=(1.18, 17.55),
        fontsize=7.8, color=PAL["ink"], ha="left", va="center",
        bbox=dict(boxstyle="round,pad=0.20", facecolor="#FFFFFF", edgecolor="#CBD4E1", lw=0.65),
        arrowprops=dict(arrowstyle="->", color=PAL["ink"], lw=0.85, connectionstyle="arc3,rad=-0.10"),
        zorder=9,
    )
    ax1.text(0.50, 1.5, "Trapped\ninterior\n(cones tip\ninward)", fontsize=7.6,
             color=PAL["ink_mid"], ha="center", va="center", style="italic")

    # Legend in clean upper-right space
    ef_handles = [
        Line2D([0], [0], color=PAL["teal"], lw=2.2, marker="o", ms=4.5, mfc="white", mec=PAL["teal"],
               label=r"Geodesic (beads: $\Delta\tau = 1.5\,r_{\mathrm{s}}/c$)"),
        patches.Patch(facecolor=PAL["ochre_light"], edgecolor=PAL["ochre"], lw=0.9,
                      label="Future light cones (exact)"),
        Line2D([0], [0], color=PAL["blue_mid"], lw=0.9, ls=":", label=r"Constant exterior $t$ slices"),
    ]
    ax1.legend(handles=ef_handles, loc="lower left", bbox_to_anchor=(0.24, 0.08), fontsize=7.4)

    ax1.set_xlim(0.0, r_max)
    ax1.set_ylim(y_min, y_max)
    ax1.set_xlabel(r"Radial coordinate $r / r_{\mathrm{s}}$")
    ax1.set_ylabel(r"Ingoing Eddington–Finkelstein time $c\tilde{t} / r_{\mathrm{s}}$")
    style_axes(ax1, grid="none")
    panel_label(ax1, "a", "Ingoing Eddington–Finkelstein infall", "[Standard physics + Theorem]")

    # --- Panel (b): Finite proper time tau(r) vs divergent exterior coordinate time t(r) ---
    ax2.axvspan(0.0, 1.0, color=PAL["bg_interior"], zorder=0)
    ax2.axvline(1.0, color=PAL["vermilion"], linestyle="--", linewidth=1.3, zorder=3)

    # Proper time curve over entire [0, r0]
    tau_wl = cycloid_tau(etas, r0)
    ax2.plot(r_wl, tau_wl, color=PAL["teal"], linewidth=2.3, zorder=5,
             label=r"Infaller proper time $\tau(r)$ (finite)")
    ax2.scatter([1.0], [tau_H], color=PAL["teal"], s=38, edgecolor="white", lw=0.9, zorder=7)
    ax2.scatter([0.0], [tau_sing], color=PAL["ink"], s=36, marker="X", zorder=7)
    ax2.hlines(tau_H, 0.0, 1.0, color=PAL["teal"], linestyle=":", linewidth=1.0, zorder=4)
    ax2.text(0.06, tau_H - 0.65, rf"$\tau_{{\mathrm{{H}}}}={tau_H:.2f}$", fontsize=7.7,
             color=PAL["teal"], va="top", ha="left")
    ax2.text(0.06, tau_sing + 0.55, rf"$\tau_{{\mathrm{{sing}}}}={tau_sing:.2f}$", fontsize=7.7,
             color=PAL["ink"], va="bottom", ha="left")

    # Exact exterior coordinate time t(r) from r0 = 4 down to r -> 1+
    etas_ext = np.linspace(0.0, eta_s - 1e-4, 900)
    r_ext = cycloid_r(etas_ext, r0)
    t_ext = infall_coord_time_analytic(etas_ext, r0)
    ax2.plot(r_ext, t_ext, color=PAL["vermilion"], linewidth=2.2, zorder=5,
             label=r"Exterior coordinate time $t(r) \to +\infty$")

    # Exact Lean lower bound from r1 = 3.0 r_s via tortoise integral
    r1 = 3.0
    eta1 = float(np.arccos(2.0 * r1 / r0 - 1.0))
    t_at_r1 = float(infall_coord_time_analytic(eta1, r0))
    r_tort = np.linspace(1.0005, r1, 600)
    t_tort_bound = t_at_r1 + tortoise_integral(r_tort, r1)
    ax2.plot(r_tort, t_tort_bound, color=PAL["ochre"], linewidth=1.55, linestyle="--", zorder=4,
             label=r"Tortoise bound $t(r_1) + \int_r^{r_1} f^{-2}\,\mathrm{d}u$")
    ax2.scatter([r1], [t_at_r1], color=PAL["ochre"], s=28, edgecolor="white", lw=0.7, zorder=6)

    # Annotate silent change arc (arrow cleanly clear of tau_sing label)
    ax2.annotate(
        "Silent change:\nmetatime continues\nacross $r = r_{\\mathrm{s}}$",
        xy=(0.76, float(cycloid_tau(np.arccos(2.0 * 0.76 / r0 - 1.0), r0))),
        xytext=(0.10, 22.8),
        fontsize=7.8, color=PAL["teal"], ha="left", va="center",
        bbox=dict(boxstyle="round,pad=0.25", facecolor="#F2FAFB", edgecolor=PAL["teal_mid"], lw=0.7),
        arrowprops=dict(arrowstyle="->", color=PAL["teal"], lw=0.9, connectionstyle="arc3,rad=-0.12"),
        zorder=8,
    )

    ax2.set_xlim(0.0, 4.15)
    ax2.set_ylim(-0.5, 29.0)
    ax2.set_xticks([0, 1, 2, 3, 4])
    ax2.set_xlabel(r"Radial coordinate $r / r_{\mathrm{s}}$")
    ax2.set_ylabel(r"Elapsed time (units of $r_{\mathrm{s}} / c$)")
    ax2.legend(loc="upper right", fontsize=7.6)
    style_axes(ax2)
    panel_label(ax2, "b", "Proper time vs. exterior coordinate time", "[Theorem + Reading]")

    fig.subplots_adjust(left=0.10, right=0.97, bottom=0.07, top=0.94, hspace=0.32)
    save_figure(fig, "fig2_silent_change_geodesic")


# ---------------------------------------------------------------------------
# Figure 3: Hawking Evaporation at the Exact Landauer Bound + Smarr Geometry
# ---------------------------------------------------------------------------
def make_fig3() -> None:
    print("Generating Figure 3: Hawking evaporation at the Landauer bound...")
    fig, (ax1, ax2, ax3) = plt.subplots(
        3, 1, figsize=(TEXT_WIDTH_IN, 8.0),
        gridspec_kw={"hspace": 0.34, "height_ratios": [1.15, 1.0, 1.05]}
    )

    # --- Panel (a): Mass, remaining/radiated bits, and temperature over lifetime ---
    tau_frac = np.linspace(0.0, 0.996, 1200)
    one_minus = 1.0 - tau_frac
    M_rel = one_minus ** (1.0 / 3.0)
    N_rem = one_minus ** (2.0 / 3.0)
    N_rad = 1.0 - N_rem
    T_rel = one_minus ** (-1.0 / 3.0)

    ax1.plot(tau_frac, M_rel, color=PAL["blue"], lw=2.1, label=r"Mass $M(t)/M_0$")
    ax1.plot(tau_frac, N_rem, color=PAL["teal"], lw=1.9, label=r"Horizon bits $N_{\mathrm{BH}}/N_0$")
    ax1.plot(tau_frac, N_rad, color=PAL["teal_mid"], lw=1.7, ls="--", label=r"Radiated bits $N_{\mathrm{rad}}/N_0$")

    ax1_r = ax1.twinx()
    ax1_r.spines["top"].set_visible(False)
    ax1_r.spines["right"].set_color(PAL["vermilion"])
    ax1_r.spines["right"].set_linewidth(0.85)
    ax1_r.plot(tau_frac, T_rel, color=PAL["vermilion"], lw=1.9, label=r"$T_{\mathrm{H}}/T_{\mathrm{H},0}$")
    ax1_r.set_ylim(0.5, 6.2)
    ax1_r.set_ylabel(r"Temperature $T_{\mathrm{H}}(t) / T_{\mathrm{H},0}$", color=PAL["vermilion"])
    ax1_r.tick_params(axis="y", colors=PAL["vermilion"])

    ax1.set_xlim(0.0, 1.0)
    ax1.set_ylim(-0.02, 1.08)
    ax1.set_xlabel(r"Normalized lifetime $t / t_{\mathrm{evap}}$")
    ax1.set_ylabel(r"Normalized $M$, $N_{\mathrm{BH}}$, $N_{\mathrm{rad}}$")
    style_axes(ax1)
    # Restore right spine for twinx
    ax1.spines["right"].set_visible(False)

    # Combined clean legend
    h1, l1 = ax1.get_legend_handles_labels()
    h2, l2 = ax1_r.get_legend_handles_labels()
    ax1.legend(h1 + h2, l1 + l2, loc="center left", bbox_to_anchor=(0.02, 0.62), fontsize=7.3)
    panel_label(ax1, "a", "Evaporation trajectory", "[Standard physics]")

    # --- Panel (b): Exact Landauer saturation along the entire curve ---
    # Horizontal: t / t_evap; Left axis: (dE/dN) / (k_B T_H ln 2) == 1 identically
    # Plus inset or overlay of absolute energy per bit (dE/dN)/(k_B T_{H,0} ln 2) = T_H/T_{H,0}
    ax2.axhspan(0.0, 1.0, color=PAL["vermilion_light"], alpha=0.55, zorder=1)
    ax2.fill_between([0.0, 1.0], 0.0, 1.0, facecolor="none", edgecolor=PAL["vermilion_mid"],
                     hatch="///", linewidth=0.0, alpha=0.35, zorder=2)
    ax2.axhspan(1.0, 2.05, color="#F3F7FB", alpha=0.65, zorder=1)

    ax2.plot(tau_frac, np.ones_like(tau_frac), color=PAL["teal"], lw=2.6, zorder=5)
    # Mark dots along evaporation to emphasize point-by-point exactness
    pts = np.array([0.05, 0.25, 0.50, 0.75, 0.92])
    ax2.scatter(pts, np.ones_like(pts), color="#FFFFFF", edgecolor=PAL["teal"], s=28, lw=1.3, zorder=6)

    ax2.text(0.50, 0.48, "Forbidden by Second Law\n" + r"$Q < k_{\mathrm{B}} T_{\mathrm{H}} \ln 2$"
             + "\n(landauer_bit_erasure)",
             ha="center", va="center", fontsize=7.8, color=PAL["vermilion"], zorder=4)
    ax2.text(0.145, 1.62, "Irreversible dissipation\n" + r"$\Delta S_{\mathrm{tot}} > 0$",
             ha="center", va="center", fontsize=7.8, color=PAL["ink_mid"], zorder=4)
    ax2.annotate(
        "Exact Hawking saturation\n" + r"$\mathrm{d}E/\mathrm{d}N_{\mathrm{BH}} = k_{\mathrm{B}} T_{\mathrm{H}} \ln 2$"
        + "\n" + r"($\Delta S_{\mathrm{tot}} = 0$)",
        xy=(0.50, 1.0), xytext=(0.50, 1.22),
        ha="center", va="bottom", fontsize=7.7, color=PAL["teal"], fontweight="bold",
        arrowprops=dict(arrowstyle="->", color=PAL["teal"], lw=0.9),
        zorder=7,
    )

    ax2.set_xlim(0.0, 1.0)
    ax2.set_ylim(0.0, 2.02)
    ax2.set_yticks([0.0, 0.5, 1.0, 1.5, 2.0])
    ax2.set_xlabel(r"Normalized lifetime $t / t_{\mathrm{evap}}$")
    ax2.set_ylabel(r"Landauer ratio $\dfrac{\mathrm{d}E/\mathrm{d}N_{\mathrm{BH}}}{k_{\mathrm{B}} T_{\mathrm{H}} \ln 2}$")
    style_axes(ax2)
    panel_label(ax2, "b", "Exact Landauer saturation", "[Theorem]")

    # --- Panel (c): State equation E(N) = E0 sqrt(N/N0) and geometric Smarr identity ---
    n_grid = np.linspace(0.0, 1.08, 600)
    e_grid = np.sqrt(n_grid)

    ax3.plot(n_grid, e_grid, color=PAL["blue"], lw=2.3, zorder=5,
             label=r"$E(N)/E_0 = \sqrt{N / N_0}$")

    # Tangent at N = N0 (M = M0): E = 1, slope = 1/2 => y = 0.5 + 0.5 * N
    n_tan1 = np.linspace(0.0, 1.06, 200)
    e_tan1 = 0.5 + 0.5 * n_tan1
    ax3.plot(n_tan1, e_tan1, color=PAL["ochre"], lw=1.7, ls="--", zorder=4,
             label=r"Tangent: slope $k_{\mathrm{B}} T_{\mathrm{H}} \ln 2$")
    ax3.scatter([1.0], [1.0], color=PAL["blue"], s=40, edgecolor="white", lw=0.9, zorder=7)
    ax3.scatter([0.0], [0.5], color=PAL["ochre"], s=36, edgecolor="white", lw=0.9, zorder=7)

    # Geometric Smarr bracket at N = 0 and N = 1
    ax3.vlines(1.0, 0.0, 1.0, color=PAL["ink_soft"], ls=":", lw=0.85, zorder=2)
    ax3.hlines(0.5, 0.0, 1.0, color=PAL["ochre"], ls=":", lw=0.9, zorder=3)
    ax3.fill_between([0.0, 1.0], 0.0, 0.5, color=PAL["ochre_light"], alpha=0.45, zorder=1)

    # Second tangent at N = 0.25 (M = 0.5 M0): E = 0.5, slope = 1.0 => y = 0.25 + N
    n_tan2 = np.linspace(0.0, 0.62, 120)
    ax3.plot(n_tan2, 0.25 + 1.0 * n_tan2, color=PAL["teal_mid"], lw=1.25, ls="-.", zorder=4)
    ax3.scatter([0.25], [0.5], color=PAL["teal"], s=30, edgecolor="white", lw=0.8, zorder=7)

    ax3.annotate(
        r"Smarr: $T_{\mathrm{H}} S = \frac{1}{2} M c^2$" + "\n(heat cap for $N_0$ bits)",
        xy=(0.04, 0.50), xytext=(0.24, 0.16),
        fontsize=7.6, color=PAL["ochre"], ha="left", va="center",
        bbox=dict(boxstyle="round,pad=0.22", facecolor="#FFFBF2", edgecolor=PAL["ochre_mid"], lw=0.7),
        arrowprops=dict(arrowstyle="->", color=PAL["ochre"], lw=0.85),
        zorder=8,
    )
    ax3.text(0.57, 0.90, r"slope $= k_{\mathrm{B}} T_{\mathrm{H}}(M_0)\ln 2$",
             fontsize=7.5, color=PAL["ochre"], rotation=23, ha="center", va="bottom")
    ax3.annotate(
        r"$M = \frac{1}{2}M_0$" + "\n(hotter, steeper)",
        xy=(0.25, 0.50), xytext=(0.04, 0.87),
        fontsize=7.3, color=PAL["teal"], ha="left", va="center",
        arrowprops=dict(arrowstyle="->", color=PAL["teal"], lw=0.8),
        zorder=8,
    )

    ax3.set_xlim(-0.02, 1.08)
    ax3.set_ylim(0.0, 1.15)
    ax3.set_xlabel(r"Horizon bit capacity $N / N_{\mathrm{BH}}(M_0)$")
    ax3.set_ylabel(r"Mass-energy $E(N) / (M_0 c^2)$")
    ax3.legend(loc="lower right", fontsize=7.3)
    style_axes(ax3)
    panel_label(ax3, "c", "First law & Smarr geometry", "[Theorem]")

    fig.subplots_adjust(left=0.11, right=0.90, bottom=0.075, top=0.95, hspace=0.34)
    save_figure(fig, "fig3_hawking_landauer")


# ---------------------------------------------------------------------------
# Figure 4: Horizon as Record Capacity (Tiled Sphere) & Jacobson Bridge
# ---------------------------------------------------------------------------
def fibonacci_sphere(n_points: int) -> np.ndarray:
    """Deterministic near-equal-area Fibonacci lattice on S^2."""
    idx = np.arange(n_points, dtype=float) + 0.5
    phi = np.arccos(1.0 - 2.0 * idx / n_points)
    theta = np.pi * (1.0 + 5.0**0.5) * idx
    x = np.sin(phi) * np.cos(theta)
    y = np.sin(phi) * np.sin(theta)
    z = np.cos(phi)
    return np.column_stack([x, y, z])

def make_fig4() -> None:
    print("Generating Figure 4: Horizon record capacity tiled sphere & Jacobson coupling...")
    # Three stacked rows, each the full text width: the sphere keeps its equal
    # aspect and sits in the middle of its row, the capacity plot gets the width
    # its 50 decades of ticks need, and the three bridge boxes get more room than
    # they had in the old right-hand column.
    fig = plt.figure(figsize=(TEXT_WIDTH_IN, 8.4))
    gs = fig.add_gridspec(3, 1, height_ratios=[1.45, 1.05, 0.62], hspace=0.30)
    ax_sph = fig.add_subplot(gs[0, 0])
    ax_scale = fig.add_subplot(gs[1, 0])
    ax_bridge = fig.add_subplot(gs[2, 0])

    # --- Panel (a): 3D equal-area SphericalVoronoi tiled horizon ---
    rng = np.random.default_rng(2026)
    pts = fibonacci_sphere(260)
    sv = SphericalVoronoi(pts, radius=1.0, center=np.array([0.0, 0.0, 0.0]))
    sv.sort_vertices_of_regions()

    # Camera looks along +z; rotate gently for pleasant tilt
    ax_rot_x = np.deg2rad(16.0)
    ax_rot_y = np.deg2rad(-20.0)
    Rx = np.array([[1, 0, 0],
                   [0, np.cos(ax_rot_x), -np.sin(ax_rot_x)],
                   [0, np.sin(ax_rot_x),  np.cos(ax_rot_x)]])
    Ry = np.array([[ np.cos(ax_rot_y), 0, np.sin(ax_rot_y)],
                   [0, 1, 0],
                   [-np.sin(ax_rot_y), 0, np.cos(ax_rot_y)]])
    R = Rx @ Ry

    light_dir = np.array([-0.42, 0.52, 0.74])
    light_dir /= np.linalg.norm(light_dir)

    bits = rng.integers(0, 2, size=len(sv.regions))
    # Pick one prominent front-upper-right cell to highlight as a 1-bit tile
    rot_pts = pts @ R.T
    target_dir = np.array([0.36, 0.34, 0.87])
    target_dir /= np.linalg.norm(target_dir)
    hl_idx = int(np.argmax(rot_pts @ target_dir))

    polys_2d = []
    face_colors = []
    edge_colors = []
    line_widths = []
    depths = []

    base_0 = np.array([0.11, 0.30, 0.52])  # deep slate blue
    base_1 = np.array([0.13, 0.52, 0.56])  # deep teal
    base_hl = np.array([0.85, 0.62, 0.20]) # warm antique gold highlight

    for idx_reg, region in enumerate(sv.regions):
        verts_3d = sv.vertices[region] @ R.T
        center_3d = rot_pts[idx_reg]
        # Keep front hemisphere (with slight margin so horizon rim is clean)
        if center_3d[2] < -0.05:
            continue
        # Subdivide edges slightly onto sphere for smooth curved rim
        poly_xy = verts_3d[:, :2]
        # Lambertian + subtle rim lighting
        lambert = max(0.0, float(np.dot(center_3d, light_dir)))
        ambient = 0.34
        spec = max(0.0, float(np.dot(center_3d, light_dir))) ** 7 * 0.14
        shade = np.clip(ambient + 0.68 * lambert, 0.0, 1.0)

        if idx_reg == hl_idx:
            rgb = np.clip(base_hl * (0.65 + 0.45 * lambert) + spec, 0, 1)
            ec = "#FFFFFF"
            lw = 1.45
        else:
            bcol = base_1 if bits[idx_reg] == 1 else base_0
            rgb = np.clip(bcol * shade + spec, 0, 1)
            ec = "#E8EEF5"
            lw = 0.48

        polys_2d.append(poly_xy)
        face_colors.append(tuple(rgb))
        edge_colors.append(ec)
        line_widths.append(lw)
        depths.append(center_3d[2])

    # Sort back-to-front by z depth
    order = np.argsort(depths)
    polys_2d = [polys_2d[i] for i in order]
    face_colors = [face_colors[i] for i in order]
    edge_colors = [edge_colors[i] for i in order]
    line_widths = [line_widths[i] for i in order]

    # Soft outer halo glow (restrained archival blue-grey)
    for rad, alp in [(1.07, 0.07), (1.035, 0.12), (1.012, 0.18)]:
        ax_sph.add_patch(patches.Circle((0, 0), rad, facecolor=PAL["blue_mid"], edgecolor="none", alpha=alp, zorder=0))
    # Sphere backing disk
    ax_sph.add_patch(patches.Circle((0, 0), 1.0, facecolor="#112233", edgecolor="none", zorder=1))

    pc = PolyCollection(polys_2d, facecolors=face_colors, edgecolors=edge_colors,
                        linewidths=line_widths, zorder=3)
    # Clip cleanly to unit circle
    clip_circle = patches.Circle((0, 0), 1.0, transform=ax_sph.transData)
    pc.set_clip_path(clip_circle)
    ax_sph.add_collection(pc)
    ax_sph.add_patch(patches.Circle((0, 0), 1.0, facecolor="none", edgecolor=PAL["ink"], linewidth=1.1, zorder=5))

    # Magnified 1-bit cell callout box at upper right
    hl_xy = rot_pts[hl_idx, :2]
    box_x, box_y = 0.86, 0.82
    ax_sph.annotate(
        "", xy=(hl_xy[0], hl_xy[1]), xytext=(box_x - 0.14, box_y - 0.04),
        arrowprops=dict(arrowstyle="-", color=PAL["ochre"], lw=1.15, ls="-"),
        zorder=8,
    )
    # Draw crisp 1-bit tile badge (area = 4 ln 2 l_P^2 ~ 2.77 l_P^2)
    tile_box = patches.FancyBboxPatch(
        (0.68, 0.66), 0.72, 0.44,
        boxstyle="round,pad=0.04,rounding_size=0.05",
        facecolor="#FFFDF7", edgecolor=PAL["ochre"], linewidth=1.1, zorder=9
    )
    ax_sph.add_patch(tile_box)
    # Tiny 2x2 Planck-area subgrid icon inside badge (illustrating 4 ln 2 l_P^2)
    gx0, gy0, gs_s = 0.74, 0.78, 0.09
    for ix in range(2):
        for iy in range(2):
            fc = PAL["ochre_light"] if (ix, iy) != (1, 1) else "#F4E2B8"
            grid_icon = ax_sph.add_patch(patches.Rectangle(
                (gx0 + ix * gs_s, gy0 + iy * gs_s), gs_s, gs_s,
                facecolor=fc, edgecolor=PAL["ochre"], lw=0.7, zorder=10
            ))
    callout = [
        ax_sph.text(0.97, 0.96, r"1 bit cell", fontsize=8.2, fontweight="bold", color=PAL["ochre"], ha="left", va="center", zorder=10),
        ax_sph.text(0.97, 0.83, r"$\Delta A = 4\ln 2\,\ell_{\mathrm{P}}^2$", fontsize=7.8, color=PAL["ink"], ha="left", va="center", zorder=10),
        ax_sph.text(0.97, 0.72, r"$\approx 2.773\,\ell_{\mathrm{P}}^2$", fontsize=7.4, color=PAL["ink_mid"], ha="left", va="center", zorder=10),
    ]

    # Bottom caption annotation inside sphere axis
    ax_sph.text(
        0.0, -1.21,
        r"$A = 4\pi r_{\mathrm{s}}^2 \quad\Longrightarrow\quad N_{\mathrm{BH}} = \dfrac{A}{4\ell_{\mathrm{P}}^2\ln 2} = \dfrac{\eta A}{\ln 2}$",
        ha="center", va="center", fontsize=8.8, color=PAL["ink"],
    )
    ax_sph.text(
        0.0, -1.47,
        r"Binary record cells ($\{0,1\}$, equal area): $S = k_{\mathrm{B}} N_{\mathrm{BH}} \ln 2 = \eta A k_{\mathrm{B}}$",
        ha="center", va="center", fontsize=7.7, color=PAL["ink_mid"],
    )

    ax_sph.set_xlim(-1.22, 1.48)
    ax_sph.set_ylim(-1.58, 1.24)
    # `datalim` keeps the axes box the full width of the row and widens the x
    # range instead, so the panel heading has the whole width to sit in; with the
    # default `box` the box shrinks to the sphere and the heading runs into the tag.
    ax_sph.set_aspect("equal", adjustable="datalim")
    ax_sph.axis("off")
    ax_sph.text(0.0, 1.01, "a", transform=ax_sph.transAxes, fontsize=11.5, fontweight="bold", color=PAL["ink"])
    ax_sph.text(0.05, 1.01, "Horizon tiled by 1-bit record cells", transform=ax_sph.transAxes, fontsize=10.2, fontweight="normal", color=PAL["ink"])
    ax_sph.text(1.0, 1.01, "[Theorem + Standard physics]", transform=ax_sph.transAxes, fontsize=7.5, color=PAL["ink_mid"], ha="right",
                bbox=dict(boxstyle="round,pad=0.2", facecolor="#F4F6FA", edgecolor="#D8DEE8", lw=0.6))

    # --- Panel (b, top): Universal Bekenstein-Hawking bit scaling across mass ---
    G = 6.67430e-11
    c = 2.99792458e8
    hbar = 1.054571817e-34
    M_sun = 1.98847e30
    M_P = np.sqrt(hbar * c / G)

    logM = np.linspace(np.log10(M_P), np.log10(1e11 * M_sun), 400)
    M_arr = 10.0 ** logM
    N_arr = 4.0 * np.pi * G * M_arr**2 / (hbar * c * np.log(2.0))

    ax_scale.plot(logM, np.log10(N_arr), color=PAL["blue"], lw=2.2, zorder=4)
    ax_scale.fill_between(logM, 0, np.log10(N_arr), color=PAL["blue_light"], alpha=0.35, zorder=2)

    astrophys = [
        (M_P, r"Planck $M_{\mathrm{P}}$", (2.6, 5.0), "left", PAL["plum"]),
        (5e11, r"PBH ($t_{\mathrm{evap}}\!\sim\!t_0$)", (15.5, 36.0), "left", PAL["teal"]),
        (10 * M_sun, r"$10\,M_\odot$", (23.0, 84.0), "right", PAL["blue"]),
        (4.3e6 * M_sun, r"Sgr A$^*$", (28.5, 96.0), "right", PAL["ochre"]),
        (6.5e9 * M_sun, r"M87$^*$", (35.5, 103.5), "right", PAL["vermilion"]),
    ]
    for m_val, lbl, (tx, ty), ha, col in astrophys:
        nb = 4.0 * np.pi * G * m_val**2 / (hbar * c * np.log(2.0))
        lx, ly = np.log10(m_val), np.log10(nb)
        ax_scale.scatter([lx], [ly], color=col, s=32, edgecolor="white", lw=0.8, zorder=6)
        ax_scale.annotate(
            lbl, xy=(lx, ly), xytext=(tx, ty),
            fontsize=7.6, color=col, ha=ha, va="center",
            arrowprops=dict(arrowstyle="-", color=col, lw=0.75, shrinkA=1, shrinkB=4),
            zorder=7,
        )

    # Below the curve on the right: the only corner of this panel that neither
    # the curve nor a landmark label reaches. The audit checks it stays so.
    ax_scale.text(31.0, 26.0, r"$N_{\mathrm{BH}}(M) = \dfrac{4\pi G M^2}{\hbar c \ln 2} \propto M^2$"
                  + "\nslope = 2, set by " + r"$\eta = \dfrac{c^3}{4G\hbar}$",
                  fontsize=8.0, color=PAL["blue"], ha="center", va="center",
                  bbox=dict(boxstyle="round,pad=0.28", facecolor="#FFFFFF", edgecolor=PAL["blue_mid"], lw=0.7))

    ax_scale.set_xlim(-9.0, 43.0)
    ax_scale.set_ylim(-2.0, 108.0)
    ax_scale.set_xticks([-8, 0, 10, 20, 30, 40])
    ax_scale.set_xticklabels([r"$10^{-8}$", r"$10^{0}$", r"$10^{10}$", r"$10^{20}$", r"$10^{30}$", r"$10^{40}$"])
    ax_scale.set_yticks([0, 25, 50, 75, 100])
    ax_scale.set_yticklabels([r"$10^{0}$", r"$10^{25}$", r"$10^{50}$", r"$10^{75}$", r"$10^{100}$"])
    ax_scale.set_xlabel(r"Black hole mass $M$ (kg)")
    ax_scale.set_ylabel(r"Horizon capacity $N_{\mathrm{BH}}$ (bits)")
    style_axes(ax_scale)
    panel_label(ax_scale, "b", "Horizon capacity across 50 decades", "[Theorem]", y=1.05)

    # --- Panel (b, bottom): Jacobson universal entropy density bridge ---
    ax_bridge.set_xlim(0, 10)
    ax_bridge.set_ylim(0, 3.25)
    ax_bridge.axis("off")

    boxes = [
        (0.05, 0.12, 2.80, 2.55, "#F2FAFB", PAL["teal"],
         "Schwarzschild Horizon",
         [r"$S = \eta A k_{\mathrm{B}}$", r"$N_{\mathrm{BH}} = \eta A / \ln 2$"]),
        (3.55, 0.12, 2.85, 2.55, "#FFFBF0", PAL["ochre"],
         r"Shared Density $\eta$",
         [r"$\eta = c^3 / (4 G \hbar) = 1/(4\ell_{\mathrm{P}}^2)$", r"$G_{\mathrm{N}} = 1/(4\hbar\eta)$  ($c=1$)"]),
        (7.10, 0.12, 2.85, 2.55, "#F3F7FC", PAL["blue"],
         "Jacobson Rindler Field",
         [r"$\delta Q = T_{\mathrm{U}}\,\eta\,\delta A$", r"$\Longleftrightarrow\; G_{ab}+\Lambda g_{ab} = 8\pi G T_{ab}$"]),
    ]
    for bx, by, bw, bh, fc, ec, head, lines in boxes:
        ax_bridge.add_patch(patches.FancyBboxPatch(
            (bx, by), bw, bh, boxstyle="round,pad=0.06,rounding_size=0.14",
            facecolor=fc, edgecolor=ec, linewidth=1.15, zorder=2
        ))
        ax_bridge.text(bx + bw / 2, by + bh - 0.42, head, fontsize=7.9, fontweight="bold",
                       color=ec, ha="center", va="center", zorder=3)
        ax_bridge.text(bx + bw / 2, by + 1.38, lines[0], fontsize=7.6, color=PAL["ink"],
                       ha="center", va="center", zorder=3)
        ax_bridge.text(bx + bw / 2, by + 0.62, lines[1], fontsize=7.4, color=PAL["ink"],
                       ha="center", va="center", zorder=3)

    # Double arrows linking shared density eta
    ax_bridge.annotate("", xy=(3.50, 1.40), xytext=(2.90, 1.40),
                       arrowprops=dict(arrowstyle="<->", color=PAL["ochre"], lw=1.4))
    ax_bridge.annotate("", xy=(7.05, 1.40), xytext=(6.45, 1.40),
                       arrowprops=dict(arrowstyle="<->", color=PAL["ochre"], lw=1.4))
    ax_bridge.text(0.05, 3.04, "c", fontsize=11.0, fontweight="bold", color=PAL["ink"], ha="left", va="center")
    ax_bridge.text(0.42, 3.04, r"Universal $\eta$ consistency (jacobson_field_consistent_with_bh)",
                   ha="left", va="center", fontsize=8.4, color=PAL["ink"])

    # left=0.02 left panel b's tick labels off the canvas; only bbox_inches
    # "tight" was rescuing them, and it widened the saved figure past the text
    # block to do it.
    fig.subplots_adjust(left=0.11, right=0.97, bottom=0.05, top=0.95)
    # The box is in data coordinates and its text is in points, so fit the one
    # to the other now that the axes are final.
    fit_box(fig, tile_box, callout + [grid_icon], pad_pt=5.0)
    save_figure(fig, "fig4_horizon_capacity_jacobson")


# ---------------------------------------------------------------------------
# Figure 5: The Collapse Junction (Collapse.lean) & Measure Concentration
# ---------------------------------------------------------------------------
def make_fig5() -> None:
    print("Generating Figure 5: Collapse junction and Lévy measure concentration...")
    fig, (ax1, ax2, ax3) = plt.subplots(
        3, 1, figsize=(TEXT_WIDTH_IN, 7.75),
        gridspec_kw={"hspace": 0.32, "height_ratios": [0.95, 0.82, 1.0]}
    )

    # --- Panel (a): 3D -> 2D -> 1D dimensional constraint (Collapse.lean) ---
    d_cont = np.linspace(0.6, 3.6, 200)
    exp_cont = 0.75 * d_cont  # 3d/4

    ax1.axhspan(0.0, 2.0, color=PAL["vermilion_light"], alpha=0.35, zorder=0)
    ax1.axhspan(2.0, 2.85, color=PAL["teal_light"], alpha=0.40, zorder=0)
    ax1.axhline(2.0, color=PAL["ink"], ls="--", lw=1.15, zorder=2)
    ax1.axvline(8.0 / 3.0, color=PAL["ink_soft"], ls=":", lw=0.95, zorder=2)

    ax1.plot(d_cont, exp_cont, color=PAL["blue"], lw=2.0, zorder=3,
             label=r"Diffusive exponent $3d/4$")

    # Mark d = 3, 2, 1 with proved excesses
    pts_d = [
        (3, 2.25, PAL["teal"], r"$d=3$" + "\n" + r"excess $+\frac{1}{4}$", (2.98, 2.55)),
        (2, 1.50, PAL["ochre"], r"$d=2$" + "\n" + r"excess $-\frac{1}{2}$", (1.98, 1.06)),
        (1, 0.75, PAL["vermilion"], r"$d=1$" + "\n" + r"excess $-\frac{5}{4}$", (1.18, 0.36)),
    ]
    for dv, ev, col, lbl, (tx, ty) in pts_d:
        ax1.scatter([dv], [ev], color=col, s=55, edgecolor="white", lw=1.0, zorder=6)
        ax1.vlines(dv, 2.0, ev, color=col, lw=1.6, zorder=4)
        ax1.text(tx, ty, lbl, fontsize=7.8, color=col, ha="center", va="center", fontweight="bold")

    # Collapse direction arrow 3 -> 2 -> 1
    ax1.annotate("", xy=(1.05, 0.88), xytext=(2.88, 2.18),
                 arrowprops=dict(arrowstyle="->", color=PAL["vermilion"], lw=1.35,
                                 connectionstyle="arc3,rad=0.22"),
                 zorder=5)
    ax1.text(1.42, 1.72, "Constraint\n3D $\\to$ 2D $\\to$ 1D", fontsize=7.2, color=PAL["vermilion"],
             ha="center", va="center", style="italic",
             bbox=dict(boxstyle="round,pad=0.14", facecolor="#FFF7F6", edgecolor="none", alpha=0.88),
             zorder=6)

    ax1.text(0.72, 2.06, "Matrix cut floor = 2", fontsize=7.6, color=PAL["ink"], ha="left", va="bottom")
    ax1.text(2.69, 0.20, r"$d_c = 8/3$", fontsize=7.5, color=PAL["ink_mid"], ha="left", va="bottom")

    ax1.set_xlim(0.6, 3.45)
    ax1.set_ylim(0.05, 2.85)
    ax1.set_xticks([1, 2, 3])
    ax1.set_xticklabels(["1D", "2D", "3D"])
    ax1.set_xlabel(r"Effective dimension $d$ (Collapse.lean)")
    ax1.set_ylabel(r"Record exponent $\omega(d) = 3d/4$")
    style_axes(ax1)
    panel_label(ax1, "a", "Dimensional constraint", "[Theorem]")

    # --- Panel (b): Explicit Lévy concentration of a 1-Lipschitz readout on S^{n-1} ---
    x_grid = np.linspace(-1.0, 1.0, 2400)
    delta = 0.25

    ax2.axvspan(-delta, delta, color=PAL["ochre_light"], alpha=0.55, zorder=0)
    ax2.axvline(-delta, color=PAL["ochre"], ls="--", lw=0.95, zorder=2)
    ax2.axvline(delta, color=PAL["ochre"], ls="--", lw=0.95, zorder=2)

    dims_cfg = [
        (3, PAL["slate"], 1.6, "--"),
        (10, PAL["blue"], 1.9, "-"),
        (100, PAL["teal"], 2.1, "-"),
        (1000, PAL["vermilion"], 2.2, "-"),
    ]
    for n, col, lw, ls in dims_cfg:
        pdf = sphere_coord_pdf(x_grid, n)
        ptail = sphere_tail_prob(delta, n)
        if ptail >= 1e-3:
            p_str = f"{ptail:.3f}"
        else:
            exp_val = int(math.floor(math.log10(ptail)))
            mant = ptail / (10.0 ** exp_val)
            p_str = rf"{mant:.1f}\times 10^{{{exp_val}}}"
        ax2.plot(x_grid, pdf, color=col, lw=lw, ls=ls, zorder=4,
                 label=rf"$n={n}$ ($P_{{\mathrm{{tail}}}}={p_str}$)")
        if n in (10, 100, 1000):
            ax2.fill_between(x_grid, 0, pdf, color=col, alpha=0.10, zorder=3)

    ax2.annotate(
        "Central bin\n" + r"$|x_1| < \delta$" + "\n" + r"($\delta=0.25$)",
        xy=(-0.25, 11.4), xytext=(-0.66, 11.4),
        ha="center", va="center", fontsize=7.5, color=PAL["ochre"], fontweight="bold",
        arrowprops=dict(arrowstyle="->", color=PAL["ochre"], lw=0.9),
        zorder=6,
    )

    ax2.set_xlim(-1.0, 1.0)
    ax2.set_ylim(0.0, 14.5)
    ax2.set_xlabel(r"1-Lipschitz readout $x_1$ on $S^{n-1}$")
    ax2.set_ylabel(r"Probability density $p_n(x_1)$")
    ax2.legend(loc="upper right", fontsize=7.2, bbox_to_anchor=(0.99, 0.99))
    style_axes(ax2)
    panel_label(ax2, "b", "Lévy concentration on $S^{n-1}$", "[Standard physics]")

    # --- Panel (c): Vanishing readout entropy & Lean binary-cube theorem ---
    d_vals = np.unique(np.round(np.logspace(np.log10(3), np.log10(1000), 80)).astype(int))
    # 1. Sphere S^{d-1} tail record entropy (bits) at delta = 0.25
    p_sph = np.array([sphere_tail_prob(0.25, int(d)) for d in d_vals])
    h_sph = binary_entropy_bits(p_sph)

    # 2. Lean uniform binary cube {0,1}^d normalized sum readout at delta = 0.12
    delta_cube = 0.12
    p_cube_exact = []
    for d in d_vals:
        # |K/d - 1/2| >= delta_cube  <=>  |K - d/2| >= d * delta_cube
        k_low = math.floor(d * (0.5 - delta_cube) + 1e-12)
        k_high = math.ceil(d * (0.5 + delta_cube) - 1e-12)
        p_t = stats.binom.cdf(k_low, d, 0.5) + stats.binom.sf(k_high - 1, d, 0.5)
        p_cube_exact.append(min(1.0, float(p_t)))
    p_cube_exact = np.array(p_cube_exact)
    h_cube = binary_entropy_bits(p_cube_exact)

    # 3. Lean Chebyshev upper bound: P <= 1 / (4 d delta^2) (Collapse.lean: cube_chebyshev)
    p_cheb = np.minimum(1.0, 1.0 / (4.0 * d_vals * delta_cube**2))
    # Entropy bound for p <= 1/2
    h_cheb = np.where(p_cheb < 0.5, binary_entropy_bits(p_cheb), 1.0)

    ax3.semilogx(d_vals, h_sph, color=PAL["vermilion"], lw=2.1, zorder=5,
                 label=r"Sphere $S^{d-1}$ ($\delta=0.25$)")
    ax3.semilogx(d_vals, h_cube, color=PAL["teal"], lw=1.65, zorder=5,
                 label=r"Cube $\{0,1\}^d$ exact ($\delta=0.12$)")
    ax3.semilogx(d_vals, h_cheb, color=PAL["blue_mid"], lw=1.45, ls="--", zorder=4,
                 label=r"Lean Chebyshev bound")

    ax3.annotate(
        "Antipodes differ in all $d$ bits\n" + r"yet register same bin ($P \to 1$)",
        xy=(160, float(h_cube[np.argmin(np.abs(d_vals - 160))])),
        xytext=(3.7, 0.23),
        fontsize=7.3, color=PAL["teal"], ha="left", va="center",
        bbox=dict(boxstyle="round,pad=0.22", facecolor="#F2FAFB", edgecolor=PAL["teal_mid"], lw=0.7),
        arrowprops=dict(arrowstyle="->", color=PAL["teal"], lw=0.85, connectionstyle="arc3,rad=0.12"),
        zorder=7,
    )

    ax3.set_xlim(3, 1000)
    ax3.set_ylim(-0.03, 1.08)
    ax3.set_xlabel(r"State-space dimension $d$ (log scale)")
    ax3.set_ylabel(r"Binary record entropy $H$ (bits)")
    ax3.legend(loc="upper right", fontsize=7.2)
    style_axes(ax3)
    panel_label(ax3, "c", "Readout information vanishes", "[Theorem]")

    fig.subplots_adjust(left=0.10, right=0.95, bottom=0.06, top=0.95, hspace=0.34)
    save_figure(fig, "fig5_collapse_concentration")


# ---------------------------------------------------------------------------
# Figure 6: Buchdahl Bound R > 9GM/(4c^2) & Compactness Landmarks
# ---------------------------------------------------------------------------
def make_fig6() -> None:
    print("Generating Figure 6: Buchdahl bound and compactness landmarks...")
    fig, (ax1, ax2) = plt.subplots(
        2, 1, figsize=(TEXT_WIDTH_IN, 7.3), gridspec_kw={"hspace": 0.40}
    )

    c_buch = 4.0 / 9.0
    c_schw = 0.5
    c_phot = 1.0 / 3.0

    # Helper to add clean top R/r_s axis
    def add_radius_top_axis(ax: plt.Axes) -> None:
        ax_top = ax.twiny()
        ax_top.set_xlim(ax.get_xlim())
        r_ticks_c = [0.1, 0.2, 1.0 / 3.0, 4.0 / 9.0, 0.5]
        r_labels = [r"$5$", r"$2.5$", r"$1.5$", r"$9/8$", r"$1$"]
        ax_top.set_xticks(r_ticks_c)
        ax_top.set_xticklabels(r_labels, fontsize=8.0, color=PAL["ink_mid"])
        ax_top.set_xlabel(r"Surface radius $R / r_{\mathrm{s}}$", fontsize=8.8, color=PAL["ink_mid"], labelpad=5)
        ax_top.spines["right"].set_visible(False)
        ax_top.spines["top"].set_color("#8A95A5")
        ax_top.spines["top"].set_linewidth(0.75)

    # --- Panel (a): Central pressure divergence p_c / (rho c^2) ---
    c_grid = np.linspace(0.0, c_buch - 0.0025, 1200)
    p_ratio = buchdahl_pressure_ratio(c_grid)

    # Regime bands
    ax1.axvspan(0.14, 0.25, color=PAL["teal_light"], alpha=0.45, zorder=0)
    ax1.axvspan(c_buch, c_schw, color=PAL["vermilion_light"], alpha=0.60, zorder=0)
    ax1.axvspan(c_schw, 0.555, color=PAL["bg_interior"], alpha=0.95, zorder=0)

    ax1.axvline(c_phot, color=PAL["ochre"], ls=":", lw=1.15, zorder=2)
    ax1.axvline(c_buch, color=PAL["vermilion"], ls="--", lw=1.35, zorder=3)
    ax1.axvline(c_schw, color=PAL["ink"], ls="-", lw=1.35, zorder=3)

    ax1.plot(c_grid, p_ratio, color=PAL["blue"], lw=2.3, zorder=5,
             label=r"Uniform density $\dfrac{p_c}{\rho c^2} = \dfrac{1-f}{3f-1}$")

    # Mark photon sphere point
    p_phot = float(buchdahl_pressure_ratio(c_phot))
    ax1.scatter([c_phot], [p_phot], color=PAL["ochre"], s=38, edgecolor="white", lw=0.9, zorder=6)

    ax1.text(0.195, 2.25, "Typical\nneutron\nstars", fontsize=7.6, color=PAL["teal"],
             ha="center", va="center", style="italic")
    ax1.text(c_phot - 0.012, 3.65, "Photon sphere\n" + r"$R = \frac{3GM}{c^2}$",
             fontsize=7.6, color=PAL["ochre"], ha="right", va="center")
    ax1.annotate(
        "Buchdahl limit\n" + r"$R = \frac{9GM}{4c^2}$" + "\n" + r"($p_c \to +\infty$)",
        xy=(c_buch, 5.0), xytext=(0.295, 5.45),
        fontsize=7.9, color=PAL["vermilion"], ha="center", va="center",
        bbox=dict(boxstyle="round,pad=0.24", facecolor="#FFF9F7", edgecolor=PAL["vermilion_mid"], lw=0.75),
        arrowprops=dict(arrowstyle="->", color=PAL["vermilion"], lw=0.95),
        zorder=7,
    )
    ax1.text(0.472, 2.35, "No static\nequilibrium", fontsize=7.4, color=PAL["vermilion"],
             ha="center", va="center", rotation=90, fontweight="bold")
    ax1.text(0.527, 2.35, "Horizon\n$R \\leq r_{\\mathrm{s}}$", fontsize=7.4, color=PAL["ink"],
             ha="center", va="center", rotation=90, fontweight="bold")

    ax1.set_xlim(0.0, 0.555)
    ax1.set_ylim(-0.15, 6.4)
    ax1.set_xlabel(r"Compactness $GM / (R c^2)$")
    ax1.set_ylabel(r"Central pressure ratio $p_c / (\rho c^2)$")
    ax1.legend(loc="upper left", fontsize=7.6, bbox_to_anchor=(0.01, 0.98))
    style_axes(ax1)
    add_radius_top_axis(ax1)
    panel_label(ax1, "a", "Central pressure diverges at Buchdahl bound", "[Theorem]", y=1.15)

    # --- Panel (b): Surface lapse f(R) = sqrt(1 - 2GM/(Rc^2)) & 1/3 trigger ---
    c_f = np.linspace(0.0, c_schw, 800)
    f_vals = np.sqrt(np.maximum(0.0, 1.0 - 2.0 * c_f))

    ax2.axvspan(c_buch, c_schw, color=PAL["vermilion_light"], alpha=0.60, zorder=0)
    ax2.axvspan(c_schw, 0.555, color=PAL["bg_interior"], alpha=0.95, zorder=0)
    ax2.axvline(c_phot, color=PAL["ochre"], ls=":", lw=1.15, zorder=2)
    ax2.axvline(c_buch, color=PAL["vermilion"], ls="--", lw=1.35, zorder=3)
    ax2.axvline(c_schw, color=PAL["ink"], ls="-", lw=1.35, zorder=3)
    ax2.axhline(1.0 / 3.0, color=PAL["vermilion_mid"], ls=":", lw=1.0, zorder=2)

    ax2.plot(c_f, f_vals, color=PAL["teal"], lw=2.3, zorder=5)
    ax2.fill_between(c_f, 0, f_vals, where=(c_f <= c_buch), color=PAL["teal_light"], alpha=0.35, zorder=1)

    # Landmark points
    pts_b = [
        (c_phot, np.sqrt(1.0 / 3.0), PAL["ochre"], r"Photon sphere ($f=1/\sqrt{3}$)", (0.20, 0.48)),
        (c_buch, 1.0 / 3.0, PAL["vermilion"], r"Buchdahl: $f(R) = 1/3$" + "\n" + r"$\Longleftrightarrow R = 9GM/(4c^2)$", (0.19, 0.24)),
        (c_schw, 0.0, PAL["ink"], r"Horizon $f(r_{\mathrm{s}})=0$", (0.37, 0.08)),
    ]
    for cx, fy, col, lbl, (tx, ty) in pts_b:
        ax2.scatter([cx], [fy], color=col, s=42, edgecolor="white", lw=0.9, zorder=7)
        ax2.annotate(
            lbl, xy=(cx, fy), xytext=(tx, ty),
            fontsize=7.8, color=col, ha="center", va="center",
            arrowprops=dict(arrowstyle="->", color=col, lw=0.85, shrinkB=4),
            zorder=8,
        )

    ax2.text(
        0.02, 0.04,
        "surfaceFactor_gt_third: " + r"$f(R) > \frac{1}{3} \Longleftrightarrow R > \frac{9GM}{4c^2}$"
        + "\n(no asserted link to turbulence exponent $\\omega=9/4$)",
        transform=ax2.transAxes, fontsize=7.2, color=PAL["ink_mid"],
        ha="left", va="bottom",
        bbox=dict(boxstyle="round,pad=0.22", facecolor="#FFFFFF", edgecolor="#D8DEE8", lw=0.6),
    )

    ax2.set_xlim(0.0, 0.555)
    ax2.set_ylim(-0.03, 1.06)
    ax2.set_yticks([0.0, 1.0 / 3.0, 1.0 / np.sqrt(3.0), 1.0])
    ax2.set_yticklabels(["0", r"$1/3$", r"$1/\sqrt{3}$", "1"])
    ax2.set_xlabel(r"Compactness $GM / (R c^2)$")
    ax2.set_ylabel(r"Surface lapse $f(R) = \sqrt{1 - 2GM/(R c^2)}$")
    style_axes(ax2)
    add_radius_top_axis(ax2)
    panel_label(ax2, "b", "Surface redshift at the compactness landmarks", "[Theorem + Standard physics]", y=1.15)

    fig.subplots_adjust(left=0.11, right=0.96, bottom=0.075, top=0.90, hspace=0.46)
    save_figure(fig, "fig6_buchdahl_compactness")


# ---------------------------------------------------------------------------
# Animation Helpers (ffmpeg palette-optimized GIF < 8 MB + silent MP4)
# ---------------------------------------------------------------------------
def encode_animation(frame_dir: Path, stem: str, fps: int = 20) -> None:
    """Encode PNG frame sequence to palette-optimized GIF (< 8 MB) and silent H.264 MP4."""
    ffmpeg = shutil.which("ffmpeg")
    gif_path = ANIM_DIR / f"{stem}.gif"
    mp4_path = ANIM_DIR / f"{stem}.mp4"
    pattern = str(frame_dir / "frame_%04d.png")

    if ffmpeg:
        palette_path = frame_dir / "palette.png"
        subprocess.run(
            [
                ffmpeg, "-y", "-loglevel", "error",
                "-framerate", str(fps), "-i", pattern,
                "-vf", "palettegen=max_colors=160:stats_mode=diff",
                str(palette_path),
            ],
            check=True,
        )
        subprocess.run(
            [
                ffmpeg, "-y", "-loglevel", "error",
                "-framerate", str(fps), "-i", pattern, "-i", str(palette_path),
                "-lavfi", "paletteuse=dither=sierra2_4a:diff_mode=rectangle",
                str(gif_path),
            ],
            check=True,
        )
        # Silent MP4 (-an guarantees zero audio stream)
        subprocess.run(
            [
                ffmpeg, "-y", "-loglevel", "error",
                "-framerate", str(fps), "-i", pattern,
                "-an", "-c:v", "libx264", "-pix_fmt", "yuv420p",
                "-vf", "scale=trunc(iw/2)*2:trunc(ih/2)*2",
                "-crf", "20", "-movflags", "+faststart",
                str(mp4_path),
            ],
            check=True,
        )
        gif_mb = gif_path.stat().st_size / (1024 * 1024)
        mp4_mb = mp4_path.stat().st_size / (1024 * 1024)
        print(f"  saved {gif_path.relative_to(ROOT)} ({gif_mb:.2f} MB) and {mp4_path.relative_to(ROOT)} ({mp4_mb:.2f} MB)")
        if gif_mb >= 8.0:
            raise RuntimeError(f"{gif_path.name} exceeded 8 MB ({gif_mb:.2f} MB)!")
    else:
        from PIL import Image
        frames = sorted(frame_dir.glob("frame_*.png"))
        imgs = [Image.open(p).convert("P", palette=Image.ADAPTIVE, colors=160) for p in frames]
        imgs[0].save(gif_path, save_all=True, append_images=imgs[1:], duration=int(1000 / fps), loop=0, optimize=True)
        gif_mb = gif_path.stat().st_size / (1024 * 1024)
        print(f"  saved {gif_path.relative_to(ROOT)} ({gif_mb:.2f} MB) [ffmpeg not found, skipped MP4]")


def draw_clock_dial(ax: plt.Axes, cx: float, cy: float, radius: float,
                    angle_rad: float, edge_col: str, hand_col: str,
                    label: str, sublabel: str = "") -> None:
    """Draw a clean editorial analog clock dial inside an axis."""
    ax.add_patch(patches.Circle((cx, cy), radius, facecolor="#FFFFFF", edgecolor=edge_col, lw=1.5, zorder=8))
    for k in range(12):
        th = k * np.pi / 6.0
        r_in = radius * (0.76 if k % 3 == 0 else 0.84)
        ax.plot([cx + r_in * np.sin(th), cx + radius * 0.94 * np.sin(th)],
                [cy + r_in * np.cos(th), cy + radius * 0.94 * np.cos(th)],
                color=PAL["ink_soft"], lw=0.85 if k % 3 == 0 else 0.5, zorder=9)
    # Clock hand (angle_rad = 0 at 12 o'clock, clockwise)
    hx = cx + 0.70 * radius * np.sin(angle_rad)
    hy = cy + 0.70 * radius * np.cos(angle_rad)
    ax.plot([cx, hx], [cy, hy], color=hand_col, lw=1.8, solid_capstyle="round", zorder=10)
    ax.scatter([cx], [cy], s=14, color=hand_col, zorder=11)
    ax.text(cx, cy + radius + 0.14 * radius, label, ha="center", va="bottom",
            fontsize=7.6, fontweight="bold", color=edge_col, zorder=10)
    if sublabel:
        ax.text(cx, cy - radius - 0.14 * radius, sublabel, ha="center", va="top",
                fontsize=7.2, color=PAL["ink_mid"], zorder=10)


# ---------------------------------------------------------------------------
# Animation (a) + Storyboard Still (Fig 7): Infall Clock vs Far-Away Observer
# ---------------------------------------------------------------------------
def infall_received_rate(r_over_rs: np.ndarray | float, r0: float = 4.0) -> np.ndarray | float:
    """Exact received tick rate d(tau_emit)/d(t_obs) for a freely falling clock from rest at r0."""
    r = np.asarray(r_over_rs, dtype=float)
    out = np.zeros_like(r)
    mask = r > 1.0
    rm = r[mask]
    num = 1.0 - 1.0 / rm
    den = np.sqrt(1.0 - 1.0 / r0) + np.sqrt(np.maximum(0.0, 1.0 / rm - 1.0 / r0))
    out[mask] = num / den
    return out if np.ndim(r_over_rs) > 0 else float(out)


def infall_received_time(eta: np.ndarray | float, r0: float = 4.0) -> np.ndarray | float:
    """Far-away observer reception time c*t_obs/r_s = c*t_emit/r_s - r*(r) + r*(r0) (shifted to 0 at eta=0)."""
    r = cycloid_r(eta, r0)
    t_emit = infall_coord_time_analytic(eta, r0)
    r_star = r + np.log(np.maximum(1e-12, r - 1.0))
    r_star_0 = r0 + np.log(r0 - 1.0)
    return t_emit - r_star + r_star_0


def render_infall_frame(eta_now: float, fig: plt.Figure) -> None:
    """Render one frame of Animation (a): infalling clock vs far-away observer."""
    r0 = 4.0
    eta_s = horizon_eta(r0)
    tau_H = cycloid_tau(eta_s, r0)
    tau_sing = cycloid_tau(np.pi, r0)

    r_now = float(cycloid_r(eta_now, r0))
    tau_now = float(cycloid_tau(eta_now, r0))
    rate_now = float(infall_received_rate(r_now, r0))
    crossed = r_now <= 1.0

    # Far-away clock phase: smooth integral of received tick rate over visual elapsed far time
    # Better: show actual proper time of last received pulse! Since animation steps linearly in tau,
    # for r_now > 1 the received clock advances at d(tau_rec)/d(tau_now) = rate_now (relative to far clock)
    # Wait: even clearer physically! Display BOTH clocks over a common elapsed proper-time progress:
    # - Infaller clock shows tau (advancing steadily 1:1 with frame proper time)
    # - Far-away observer's received tick rate gauge drops from f(r0)=0.866 to 0 at r=r_s,
    #   and received-tick counter integrates rate_now d(tau) (saturating smoothly at horizon crossing).
    etas_full = np.linspace(0.0, np.pi, 600)
    taus_full = cycloid_tau(etas_full, r0)
    rs_full = cycloid_r(etas_full, r0)
    rates_full = infall_received_rate(rs_full, r0)

    # Received tick count over infaller's journey (proportional to accumulated received phase)
    # Let's show: Probe clock = tau_now (1 full rev = 4 r_s/c);
    # Far-away received dial = integral_0^{tau_now} rate(tau') d(tau') (freezes cleanly at r = r_s!).
    mask_so_far = etas_full <= eta_now
    etas_p = np.append(etas_full[mask_so_far], eta_now)
    taus_p = cycloid_tau(etas_p, r0)
    rates_p = infall_received_rate(cycloid_r(etas_p, r0), r0)
    tau_obs_visual = float(np.trapezoid(rates_p, taus_p)) if len(taus_p) > 1 else 0.0

    fig.clf()
    gs = fig.add_gridspec(2, 2, width_ratios=[1.18, 1.0], height_ratios=[1.0, 1.0],
                          left=0.04, right=0.97, bottom=0.12, top=0.88, wspace=0.24, hspace=0.44)
    ax_sp = fig.add_subplot(gs[:, 0])
    ax_rate = fig.add_subplot(gs[0, 1])
    ax_time = fig.add_subplot(gs[1, 1])

    # --- Left: Spatial view of black hole + infalling probe + light pulses + clocks ---
    ax_sp.set_xlim(-1.35, 4.75)
    ax_sp.set_ylim(-2.15, 2.35)
    ax_sp.set_aspect("equal")
    ax_sp.axis("off")

    # Subtle radial coordinate axis along y = 0
    ax_sp.axhline(0.0, color="#D8DFE8", lw=0.85, zorder=0)
    for rx in [1.0, 1.5, 2.0, 3.0, 4.0]:
        ax_sp.plot([rx, rx], [-0.08, 0.08], color=PAL["ink_soft"], lw=0.8, zorder=1)
        ax_sp.text(rx, -0.22, rf"${rx:g}\,r_{{\mathrm{{s}}}}$" if rx != 1.5 else "",
                   ha="center", va="top", fontsize=7.5, color=PAL["ink_soft"])

    # Photon sphere ring & Event horizon disk
    ax_sp.add_patch(patches.Circle((0, 0), 1.5, facecolor="none", edgecolor=PAL["ochre_mid"],
                                   lw=0.95, ls=":", zorder=2))
    ax_sp.add_patch(patches.Circle((0, 0), 1.0, facecolor="#1A222E", edgecolor=PAL["vermilion"],
                                   lw=1.7, ls="--", zorder=3))
    ax_sp.scatter([0], [0], s=26, color="#FFFFFF", marker="x", lw=1.0, zorder=4)
    ax_sp.text(0.0, -1.16, r"Horizon $r=r_{\mathrm{s}}$", ha="center", va="top",
               fontsize=7.6, color=PAL["vermilion"], fontweight="bold")
    ax_sp.text(0.0, 1.58, r"Photon sphere ($1.5\,r_{\mathrm{s}}$)", ha="center", va="bottom",
               fontsize=7.3, color=PAL["ochre"])

    # Outgoing light pulses emitted every d_tau = 1.25 r_s/c along the infall
    emit_taus = np.arange(0.5, tau_now + 1e-9, 1.25)
    for te in emit_taus:
        eta_e = float(np.interp(te, taus_full, etas_full))
        r_e = float(cycloid_r(eta_e, r0))
        dt_since = tau_now - te
        if r_e > 1.0:
            # Visual outward propagation speed scales with redshift factor f(r_e) so near-horizon pulses bunch & freeze
            rate_e = float(infall_received_rate(r_e, r0))
            r_pulse = r_e + 0.52 * (0.25 + 0.75 * rate_e) * dt_since
            if r_pulse < 4.55:
                # Color shifts from teal (high rate) -> ochre -> vermilion (redshifted near horizon)
                col_t = np.clip(rate_e / 0.87, 0.0, 1.0)
                col_rgb = (
                    (1 - col_t) * 0.72 + col_t * 0.07,
                    (1 - col_t) * 0.22 + col_t * 0.48,
                    (1 - col_t) * 0.16 + col_t * 0.50,
                )
                ax_sp.add_patch(patches.Arc(
                    (r_e, 0.0), 2 * (r_pulse - r_e), 1.25 * (r_pulse - r_e),
                    angle=0, theta1=-28, theta2=28,
                    edgecolor=col_rgb, lw=1.35, alpha=0.82, zorder=4
                ))
        else:
            # Inside horizon: pulse is trapped and dragged inward toward r = 0
            r_trap = max(0.06, r_e - 0.35 * dt_since)
            ax_sp.scatter([r_trap], [0.0], s=14, color=PAL["vermilion_mid"], alpha=0.65, zorder=5)

    # Probe trajectory trail & current probe marker
    ax_sp.plot([r_now, r0], [0.0, 0.0], color=PAL["teal"], lw=2.3, alpha=0.35, zorder=4)
    ax_sp.scatter([r_now], [0.0], s=85, color=PAL["teal"], edgecolor="#FFFFFF", lw=1.4, zorder=7)

    # Far-away observer marker
    ax_sp.scatter([4.45], [0.0], s=75, marker="^", color=PAL["blue"], edgecolor="#FFFFFF", lw=1.0, zorder=7)
    ax_sp.text(4.45, -0.26, "Far\nobserver", ha="center", va="top", fontsize=7.4, color=PAL["blue"], fontweight="bold")

    # Two analog clocks: Infaller proper clock (top-left/mid) & Far observer received clock (top-right)
    draw_clock_dial(
        ax_sp, 1.85, 1.50, 0.48,
        angle_rad=2.0 * np.pi * (tau_now / 4.0),
        edge_col=PAL["teal"], hand_col=PAL["teal"],
        label="Infaller proper clock",
        sublabel=rf"$\tau = {tau_now:5.2f}\,r_{{\mathrm{{s}}}}/c$",
    )
    draw_clock_dial(
        ax_sp, 3.85, 1.50, 0.48,
        angle_rad=2.0 * np.pi * (tau_obs_visual / 4.0),
        edge_col=PAL["vermilion"], hand_col=PAL["vermilion"],
        label="Received exterior ticks",
        sublabel=(r"rate $\to 0$ (frozen)" if crossed else rf"rate $= {rate_now:.3f}$"),
    )

    # Status readout banner at bottom of left panel
    status_txt = (
        rf"SILENT CHANGE INSIDE HORIZON  |  $r = {r_now:.2f}\,r_{{\mathrm{{s}}}}$  |  exterior rate $= 0.000$"
        if crossed else
        rf"EXTERIOR FREE FALL  |  $r = {r_now:.2f}\,r_{{\mathrm{{s}}}}$  |  received tick rate $= {rate_now:.3f}$"
    )
    ax_sp.text(
        1.70, -1.85, status_txt, ha="center", va="center", fontsize=7.6,
        fontweight="bold",
        color=PAL["vermilion"] if crossed else PAL["ink"],
        bbox=dict(boxstyle="round,pad=0.30",
                  facecolor="#FFF5F3" if crossed else "#F4F7FB",
                  edgecolor=PAL["vermilion_mid"] if crossed else "#CBD5E1", lw=0.8),
    )

    # --- Top-right: Received tick rate vs r/r_s ---
    r_curve = np.linspace(0.0, r0, 500)
    ax_rate.axvspan(0.0, 1.0, color=PAL["bg_interior"], zorder=0)
    ax_rate.axvline(1.0, color=PAL["vermilion"], ls="--", lw=1.1, zorder=2)
    ax_rate.plot(r_curve, infall_received_rate(r_curve, r0), color=PAL["vermilion"], lw=2.0,
                 label=r"Received rate $\mathrm{d}\tau/\mathrm{d}t_{\mathrm{obs}}$", zorder=4)
    ax_rate.plot(r_curve[r_curve >= 1.0], redshift_f(r_curve[r_curve >= 1.0]),
                 color=PAL["blue_mid"], lw=1.25, ls=":", label=r"Static redshift $f(r)$", zorder=3)
    ax_rate.scatter([r_now], [rate_now], color=PAL["vermilion"], s=46, edgecolor="#FFFFFF", lw=1.0, zorder=6)
    ax_rate.set_xlim(0.0, 4.1)
    ax_rate.set_ylim(-0.05, 1.02)
    ax_rate.set_ylabel(r"Tick rate", fontsize=8.6)
    ax_rate.legend(loc="upper left", fontsize=7.0)
    style_axes(ax_rate)
    ax_rate.set_title("Received tick rate vanishes at $r_{\\mathrm{s}}$", fontsize=9.2, pad=5)

    # --- Bottom-right: Proper time tau vs exterior reception time t_obs ---
    etas_ext = np.linspace(0.0, eta_s - 2e-4, 500)
    ax_time.axvspan(0.0, 1.0, color=PAL["bg_interior"], zorder=0)
    ax_time.axvline(1.0, color=PAL["vermilion"], ls="--", lw=1.1, zorder=2)
    ax_time.plot(rs_full, taus_full, color=PAL["teal"], lw=2.0, label=r"Proper time $\tau(r)$", zorder=4)
    ax_time.plot(cycloid_r(etas_ext, r0), infall_received_time(etas_ext, r0),
                 color=PAL["vermilion"], lw=1.9, label=r"Far arrival $t_{\mathrm{obs}}(r) \to \infty$", zorder=4)
    ax_time.scatter([r_now], [tau_now], color=PAL["teal"], s=44, edgecolor="#FFFFFF", lw=1.0, zorder=6)
    if not crossed:
        t_obs_now = float(infall_received_time(eta_now, r0))
        if t_obs_now < 34.0:
            ax_time.scatter([r_now], [t_obs_now], color=PAL["vermilion"], s=42, edgecolor="#FFFFFF", lw=1.0, zorder=6)
    ax_time.set_xlim(0.0, 4.1)
    ax_time.set_ylim(-0.8, 34.0)
    ax_time.set_xlabel(r"Probe radius $r / r_{\mathrm{s}}$", fontsize=8.6)
    ax_time.set_ylabel(r"Time ($r_{\mathrm{s}}/c$)", fontsize=8.6)
    ax_time.legend(loc="upper right", fontsize=7.0)
    style_axes(ax_time)
    ax_time.set_title(rf"Finite $\tau_{{\mathrm{{H}}}}={tau_H:.2f}$ vs. divergent $t_{{\mathrm{{obs}}}}$", fontsize=9.2, pad=5)

    fig.suptitle(
        "Radial Free Fall from $r_0 = 4\\,r_{\\mathrm{s}}$: Proper Clock Ticks On While Exterior Registration Freezes",
        fontsize=10.6, fontweight="bold", color=PAL["ink"], y=0.965,
    )


def make_anim_infall(make_gif: bool = True) -> None:
    print("Generating Animation (a) & Fig 7 stills: Infall clock...")
    r0 = 4.0
    etas_full = np.linspace(0.0, np.pi, 1000)
    taus_full = cycloid_tau(etas_full, r0)
    tau_sing = float(taus_full[-1])

    # Key frames for storyboard still (Fig 7): computed dynamically from exact radii
    key_taus = [3.2, 8.6, 11.45, 12.35]
    key_etas = [float(np.interp(t, taus_full, etas_full)) for t in key_taus]
    key_rs = [float(cycloid_r(ek, r0)) for ek in key_etas]
    key_labels = [
        rf"(i) Early fall ($r = {key_rs[0]:.2f}\,r_{{\mathrm{{s}}}}$)",
        rf"(ii) Strong redshift ($r = {key_rs[1]:.2f}\,r_{{\mathrm{{s}}}}$)",
        rf"(iii) Near horizon ($r = {key_rs[2]:.2f}\,r_{{\mathrm{{s}}}}$)",
        rf"(iv) Silent interior ($r = {key_rs[3]:.2f}\,r_{{\mathrm{{s}}}}$)",
    ]

    # Render high-res storyboard plate (2x2) by compositing 4 clean crisp sub-images
    with tempfile.TemporaryDirectory() as tmp:
        tmp_path = Path(tmp)
        still_imgs = []
        fig_s = plt.figure(figsize=(9.2, 4.35))
        for idx, eta_k in enumerate(key_etas):
            render_infall_frame(eta_k, fig_s)
            p = tmp_path / f"still_{idx}.png"
            fig_s.savefig(p, dpi=220)
            still_imgs.append(plt.imread(p))
        plt.close(fig_s)

        fig_board, axes = plt.subplots(2, 2, figsize=(11.8, 5.75),
                                       gridspec_kw={"wspace": 0.04, "hspace": 0.14})
        for ax, img, lbl in zip(axes.flat, still_imgs, key_labels):
            ax.imshow(img)
            ax.set_xticks([])
            ax.set_yticks([])
            for sp in ax.spines.values():
                sp.set_color("#CBD5E1")
                sp.set_linewidth(0.8)
            ax.set_title(lbl, fontsize=9.2, color=PAL["ink"], pad=4)
        fig_board.subplots_adjust(left=0.01, right=0.99, bottom=0.01, top=0.94)
        save_figure(fig_board, "fig7_anim_infall_stills")

    if not make_gif:
        return

    # Uniform steps in proper time tau + brief hold at end
    n_move = 96
    n_hold = 14
    tau_seq = np.concatenate([
        np.linspace(0.0, tau_sing * 0.995, n_move),
        np.full(n_hold, tau_sing * 0.995),
    ])
    eta_seq = np.interp(tau_seq, taus_full, etas_full)

    with tempfile.TemporaryDirectory() as tmp:
        tmp_path = Path(tmp)
        fig = plt.figure(figsize=(9.0, 4.25))
        for i, eta_i in enumerate(eta_seq):
            render_infall_frame(float(eta_i), fig)
            fig.savefig(tmp_path / f"frame_{i:04d}.png", dpi=110)
        plt.close(fig)
        encode_animation(tmp_path, "anim_infall_clock", fps=20)


# ---------------------------------------------------------------------------
# Animation (b) + Storyboard Still (Fig 8): Hawking Evaporation at Landauer Bound
# ---------------------------------------------------------------------------
_SPHERE_CACHE: dict[str, object] = {}

def _get_evap_sphere_mesh():
    if "mesh" not in _SPHERE_CACHE:
        rng = np.random.default_rng(42)
        pts = fibonacci_sphere(160)
        sv = SphericalVoronoi(pts, radius=1.0, center=np.zeros(3))
        sv.sort_vertices_of_regions()
        ax_x, ax_y = np.deg2rad(15.0), np.deg2rad(-18.0)
        Rx = np.array([[1, 0, 0], [0, np.cos(ax_x), -np.sin(ax_x)], [0, np.sin(ax_x), np.cos(ax_x)]])
        Ry = np.array([[np.cos(ax_y), 0, np.sin(ax_y)], [0, 1, 0], [-np.sin(ax_y), 0, np.cos(ax_y)]])
        R = Rx @ Ry
        light_dir = np.array([-0.4, 0.5, 0.76])
        light_dir /= np.linalg.norm(light_dir)
        bits = rng.integers(0, 2, size=len(sv.regions))
        rot_pts = pts @ R.T
        polys, shades, bflags, depths = [], [], [], []
        for idx_r, reg in enumerate(sv.regions):
            c3 = rot_pts[idx_r]
            if c3[2] < -0.05:
                continue
            v3 = sv.vertices[reg] @ R.T
            lam = max(0.0, float(np.dot(c3, light_dir)))
            polys.append(v3[:, :2])
            shades.append(np.clip(0.35 + 0.65 * lam, 0.0, 1.0))
            bflags.append(int(bits[idx_r]))
            depths.append(float(c3[2]))
        order = np.argsort(depths)
        # Precompute deterministic outward bit-stream angles & phases
        n_packets = 48
        pkt_angles = np.linspace(0, 2 * np.pi, n_packets, endpoint=False) + rng.uniform(-0.08, 0.08, n_packets)
        pkt_phases = rng.uniform(0.0, 1.0, n_packets)
        pkt_bits = rng.integers(0, 2, n_packets)
        _SPHERE_CACHE["mesh"] = (
            [polys[i] for i in order],
            [shades[i] for i in order],
            [bflags[i] for i in order],
            pkt_angles, pkt_phases, pkt_bits,
        )
    return _SPHERE_CACHE["mesh"]


def render_evap_frame(u_now: float, fig: plt.Figure) -> None:
    """Render one frame of Animation (b): shrinking horizon & exact Landauer counter."""
    u_c = float(np.clip(u_now, 0.0, 0.992))
    one_m = 1.0 - u_c
    M_rel = one_m ** (1.0 / 3.0)
    N_rem = one_m ** (2.0 / 3.0)
    N_rad = 1.0 - N_rem
    T_rel = one_m ** (-1.0 / 3.0)

    polys_unit, shades, bflags, pkt_angles, pkt_phases, pkt_bits = _get_evap_sphere_mesh()

    fig.clf()
    gs = fig.add_gridspec(2, 2, width_ratios=[1.05, 1.15], height_ratios=[1.08, 0.92],
                          left=0.03, right=0.94, bottom=0.12, top=0.88, wspace=0.22, hspace=0.40)
    ax_bh = fig.add_subplot(gs[:, 0])
    ax_tr = fig.add_subplot(gs[0, 1])
    ax_lb = fig.add_subplot(gs[1, 1])

    # --- Left: Shrinking horizon sphere + streaming radiated Hawking bits ---
    ax_bh.set_xlim(-2.05, 2.05)
    ax_bh.set_ylim(-2.15, 2.05)
    ax_bh.set_aspect("equal")
    ax_bh.axis("off")

    # Reference initial horizon circle (dashed ghost)
    ax_bh.add_patch(patches.Circle((0, 0), 1.0, facecolor="none", edgecolor="#CBD5E1",
                                   lw=1.0, ls="--", zorder=1))
    ax_bh.text(0.0, 1.07, r"Initial horizon $r_{\mathrm{s}}(0)$", ha="center", va="bottom",
               fontsize=7.3, color=PAL["ink_soft"])

    # Thermal glow halo that intensifies and warms as T_H climbs
    hotness = np.clip((T_rel - 1.0) / 3.5, 0.0, 1.0)
    glow_rgb = (
        0.18 + 0.72 * hotness,
        0.48 + 0.14 * hotness,
        0.58 * (1.0 - 0.78 * hotness),
    )
    for mult, alp in [(1.35, 0.08 + 0.08 * hotness), (1.16, 0.14 + 0.10 * hotness)]:
        ax_bh.add_patch(patches.Circle((0, 0), M_rel * mult, facecolor=glow_rgb, edgecolor="none",
                                       alpha=alp, zorder=1))

    # Streaming Hawking bit quanta radiating outward
    # Speed increases slightly as temperature rises
    stream_phase = u_c * 3.8
    for ang, ph0, bit_v in zip(pkt_angles, pkt_phases, pkt_bits):
        prog = (stream_phase + ph0) % 1.0
        # Only emit once evaporation is underway
        if u_c < 0.005:
            continue
        r_pkt = M_rel * 1.04 + prog * (1.92 - M_rel * 1.04)
        px = r_pkt * np.cos(ang)
        py = r_pkt * np.sin(ang)
        alp = np.sin(np.pi * prog) * (0.45 + 0.50 * min(1.0, u_c * 6.0))
        pcol = glow_rgb if bit_v == 1 else PAL["teal_mid"]
        ax_bh.scatter([px], [py], s=18 + 14 * hotness, color=pcol, alpha=float(alp),
                      edgecolor="none", zorder=2)

    # Scaled Voronoi sphere at radius M_rel
    r_vis = max(0.08, M_rel)
    scaled_polys = [p * r_vis for p in polys_unit]
    base_0 = np.array([0.11, 0.30, 0.52]) * (1 - 0.35 * hotness) + np.array([0.65, 0.24, 0.14]) * (0.35 * hotness)
    base_1 = np.array([0.13, 0.52, 0.56]) * (1 - 0.45 * hotness) + np.array([0.85, 0.55, 0.16]) * (0.45 * hotness)
    fcols = [tuple(np.clip((base_1 if bf else base_0) * sh, 0, 1)) for sh, bf in zip(shades, bflags)]

    ax_bh.add_patch(patches.Circle((0, 0), r_vis, facecolor="#112233", edgecolor="none", zorder=3))
    pc = PolyCollection(scaled_polys, facecolors=fcols, edgecolors="#E8EEF5", linewidths=0.45, zorder=4)
    pc.set_clip_path(patches.Circle((0, 0), r_vis, transform=ax_bh.transData))
    ax_bh.add_collection(pc)
    ax_bh.add_patch(patches.Circle((0, 0), r_vis, facecolor="none", edgecolor=PAL["ink"], lw=1.0, zorder=5))

    # Crisp bottom telemetry pill
    ax_bh.text(
        0.0, -1.78,
        rf"$M/M_0 = {M_rel:.3f}$   |   $T_{{\mathrm{{H}}}}/T_{{\mathrm{{H}},0}} = {T_rel:.2f}$"
        + "\n"
        + rf"Radiated: $N_{{\mathrm{{rad}}}}/N_0 = {N_rad:.3f}$   |   $M c^2 / (2 T_{{\mathrm{{H}}}} S) = 1.0000$",
        ha="center", va="center", fontsize=7.6, color=PAL["ink"],
        bbox=dict(boxstyle="round,pad=0.30", facecolor="#FAFBFD", edgecolor="#CBD5E1", lw=0.8),
        zorder=8,
    )

    # --- Top-right: Mass, bits, and temperature traces ---
    u_grid = np.linspace(0.0, 0.994, 400)
    ax_tr.plot(u_grid, (1 - u_grid) ** (1 / 3), color=PAL["blue"], lw=1.8, label=r"$M/M_0$")
    ax_tr.plot(u_grid, (1 - u_grid) ** (2 / 3), color=PAL["teal"], lw=1.7, label=r"$N_{\mathrm{BH}}/N_0$")
    ax_tr.plot(u_grid, 1 - (1 - u_grid) ** (2 / 3), color=PAL["teal_mid"], lw=1.5, ls="--", label=r"$N_{\mathrm{rad}}/N_0$")
    ax_tr.axvline(u_c, color=PAL["ink_soft"], lw=0.9, ls=":")
    ax_tr.scatter([u_c, u_c, u_c], [M_rel, N_rem, N_rad],
                  color=[PAL["blue"], PAL["teal"], PAL["teal_mid"]], s=36, edgecolor="#FFFFFF", lw=0.8, zorder=6)

    ax_tr_r = ax_tr.twinx()
    ax_tr_r.spines["top"].set_visible(False)
    ax_tr_r.spines["right"].set_color(PAL["vermilion"])
    ax_tr_r.plot(u_grid, (1 - u_grid) ** (-1 / 3), color=PAL["vermilion"], lw=1.8, label=r"$T_{\mathrm{H}}/T_0$")
    ax_tr_r.scatter([u_c], [T_rel], color=PAL["vermilion"], s=38, edgecolor="#FFFFFF", lw=0.8, zorder=6)
    ax_tr_r.set_ylim(0.5, 5.6)
    ax_tr_r.set_ylabel(r"$T_{\mathrm{H}}/T_{\mathrm{H},0}$", color=PAL["vermilion"], fontsize=8.5)
    ax_tr_r.tick_params(axis="y", colors=PAL["vermilion"], labelsize=8.0)

    ax_tr.set_xlim(0.0, 1.0)
    ax_tr.set_ylim(-0.03, 1.08)
    ax_tr.set_ylabel("Normalized $M, N$", fontsize=8.5)
    style_axes(ax_tr)
    ax_tr.spines["right"].set_visible(False)
    h1, l1 = ax_tr.get_legend_handles_labels()
    h2, l2 = ax_tr_r.get_legend_handles_labels()
    ax_tr.legend(h1 + h2, l1 + l2, loc="center left", bbox_to_anchor=(0.01, 0.45), fontsize=6.9)
    ax_tr.set_title(rf"Evaporation lifetime $t / t_{{\mathrm{{evap}}}} = {u_c:.3f}$", fontsize=9.2, pad=5)

    # --- Bottom-right: Exact Landauer counter pinned at 1.0000 ---
    ax_lb.axhspan(0.0, 1.0, color=PAL["vermilion_light"], alpha=0.55, zorder=1)
    ax_lb.fill_between([0.0, 1.0], 0.0, 1.0, facecolor="none", edgecolor=PAL["vermilion_mid"],
                       hatch="///", lw=0.0, alpha=0.35, zorder=2)
    ax_lb.plot(u_grid, np.ones_like(u_grid), color=PAL["teal"], lw=2.3, zorder=4)
    ax_lb.axvline(u_c, color=PAL["ink_soft"], lw=0.9, ls=":")
    ax_lb.scatter([u_c], [1.0], color=PAL["teal"], s=58, edgecolor="#FFFFFF", lw=1.1, zorder=6)

    ax_lb.text(0.50, 0.48, r"Second-Law forbidden ($Q < k_{\mathrm{B}} T_{\mathrm{H}} \ln 2$)",
               ha="center", va="center", fontsize=7.6, color=PAL["vermilion"])
    ax_lb.text(
        0.50, 1.56,
        rf"$\mathrm{{d}}E/\mathrm{{d}}N_{{\mathrm{{BH}}}} = {T_rel:.2f}\,k_{{\mathrm{{B}}}}T_{{\mathrm{{H}},0}}\ln 2"
        + r" = 1.0000 \times k_{\mathrm{B}} T_{\mathrm{H}}(t)\ln 2$",
        ha="center", va="center", fontsize=7.9, fontweight="bold", color=PAL["teal"],
        bbox=dict(boxstyle="round,pad=0.24", facecolor="#F2FAFB", edgecolor=PAL["teal_mid"], lw=0.75),
    )

    ax_lb.set_xlim(0.0, 1.0)
    ax_lb.set_ylim(0.0, 2.0)
    ax_lb.set_yticks([0.0, 1.0, 2.0])
    ax_lb.set_xlabel(r"Normalized lifetime $t / t_{\mathrm{evap}}$", fontsize=8.5)
    ax_lb.set_ylabel(r"$\dfrac{\mathrm{d}E/\mathrm{d}N}{k_{\mathrm{B}} T_{\mathrm{H}} \ln 2}$", fontsize=8.8)
    style_axes(ax_lb)

    fig.suptitle(
        "Hawking Evaporation at Exact Landauer Saturation ($\\mathrm{d}E/\\mathrm{d}N_{\\mathrm{BH}} = k_{\\mathrm{B}} T_{\\mathrm{H}} \\ln 2$, $\\Delta S_{\\mathrm{tot}} = 0$)",
        fontsize=10.3, fontweight="bold", color=PAL["ink"], y=0.965,
    )


def make_anim_evap(make_gif: bool = True) -> None:
    print("Generating Animation (b) & Fig 8 stills: Hawking evaporation...")
    key_us = [0.05, 0.50, 0.85, 0.985]
    key_labels = [
        r"(i) Early horizon ($t/t_{\mathrm{evap}}=0.05$)",
        r"(ii) Half-life ($t/t_{\mathrm{evap}}=0.50$)",
        r"(iii) Warming phase ($t/t_{\mathrm{evap}}=0.85$)",
        r"(iv) Late hot flash ($t/t_{\mathrm{evap}}=0.985$)",
    ]

    with tempfile.TemporaryDirectory() as tmp:
        tmp_path = Path(tmp)
        still_imgs = []
        fig_s = plt.figure(figsize=(9.2, 4.35))
        for idx, uk in enumerate(key_us):
            render_evap_frame(uk, fig_s)
            p = tmp_path / f"still_{idx}.png"
            fig_s.savefig(p, dpi=220)
            still_imgs.append(plt.imread(p))
        plt.close(fig_s)

        fig_board, axes = plt.subplots(2, 2, figsize=(11.8, 5.75),
                                       gridspec_kw={"wspace": 0.04, "hspace": 0.14})
        for ax, img, lbl in zip(axes.flat, still_imgs, key_labels):
            ax.imshow(img)
            ax.set_xticks([])
            ax.set_yticks([])
            for sp in ax.spines.values():
                sp.set_color("#CBD5E1")
                sp.set_linewidth(0.8)
            ax.set_title(lbl, fontsize=9.2, color=PAL["ink"], pad=4)
        fig_board.subplots_adjust(left=0.01, right=0.99, bottom=0.01, top=0.94)
        save_figure(fig_board, "fig8_anim_evap_stills")

    if not make_gif:
        return

    # Slight ease-out near u -> 0.992 so late high-temperature surge is well resolved
    s_lin = np.linspace(0.0, 1.0, 96)
    u_move = 0.992 * (1.0 - (1.0 - s_lin) ** 1.45)
    u_seq = np.concatenate([u_move, np.full(14, 0.992)])

    with tempfile.TemporaryDirectory() as tmp:
        tmp_path = Path(tmp)
        fig = plt.figure(figsize=(9.0, 4.25))
        for i, ui in enumerate(u_seq):
            render_evap_frame(float(ui), fig)
            fig.savefig(tmp_path / f"frame_{i:04d}.png", dpi=110)
        plt.close(fig)
        encode_animation(tmp_path, "anim_hawking_evaporation", fps=20)


# ---------------------------------------------------------------------------
# Animation (c) + Storyboard Still (Fig 9): Measure Concentration as n Climbs
# ---------------------------------------------------------------------------
def render_conc_frame(n_now: int, fig: plt.Figure) -> None:
    """Render one frame of Animation (c): 1-Lipschitz readout on S^{n-1} narrowing."""
    delta = 0.25
    x_grid = np.linspace(-1.0, 1.0, 1600)
    pdf_now = sphere_coord_pdf(x_grid, n_now)
    ptail_now = sphere_tail_prob(delta, n_now)
    h_now = float(binary_entropy_bits(ptail_now))
    p_agree = max(0.0, 1.0 - 2.0 * ptail_now)  # lower bound from union bound on antipodes
    # Exact antipode agreement on symmetric bin [-delta, delta]: |x1|<delta iff |-x1|<delta => ALWAYS agree when in central bin!
    # Wait: for x_1 and -x_1, |x_1| < delta <=> |-x_1| < delta! So central-bin probability IS 1 - ptail_now!
    p_central = 1.0 - ptail_now

    d_curve = np.unique(np.round(np.logspace(np.log10(3), np.log10(1000), 120)).astype(int))
    p_curve = np.array([sphere_tail_prob(delta, int(d)) for d in d_curve])
    h_curve = binary_entropy_bits(p_curve)

    fig.clf()
    gs = fig.add_gridspec(1, 2, width_ratios=[1.12, 1.0],
                          left=0.07, right=0.97, bottom=0.14, top=0.86, wspace=0.25)
    ax_pdf = fig.add_subplot(gs[0, 0])
    ax_dec = fig.add_subplot(gs[0, 1])

    # --- Left: PDF narrowing inside central bin ---
    ax_pdf.axvspan(-delta, delta, color=PAL["ochre_light"], alpha=0.55, zorder=0)
    ax_pdf.axvline(-delta, color=PAL["ochre"], ls="--", lw=1.0, zorder=2)
    ax_pdf.axvline(delta, color=PAL["ochre"], ls="--", lw=1.0, zorder=2)

    # Ghost reference curves for passed milestones
    for n_ref in [3, 10, 100]:
        if n_now > n_ref:
            ax_pdf.plot(x_grid, sphere_coord_pdf(x_grid, n_ref), color="#A0AEC0", lw=1.0, ls=":", zorder=2)

    ax_pdf.plot(x_grid, pdf_now, color=PAL["vermilion"], lw=2.3, zorder=5)
    ax_pdf.fill_between(x_grid, 0, pdf_now, where=(np.abs(x_grid) <= delta),
                        color=PAL["teal"], alpha=0.22, zorder=3, label=r"Inside central bin ($|x_1|<\delta$)")
    ax_pdf.fill_between(x_grid, 0, pdf_now, where=(np.abs(x_grid) >= delta),
                        color=PAL["vermilion"], alpha=0.38, zorder=4, label=r"Overflow tail ($|x_1|\geq\delta$)")

    # Crisp live readout pill in upper-left
    p_fmt = f"{ptail_now:.4f}" if ptail_now >= 1e-4 else f"{ptail_now:.1e}"
    h_fmt = f"{h_now:.4f}" if h_now >= 1e-4 else f"{h_now:.1e}"
    ax_pdf.text(
        0.03, 0.95,
        f"Dimension  n = {n_now}\n"
        + rf"$\sigma = 1/\sqrt{{n}} = {1.0/np.sqrt(n_now):.3f}$" + "\n"
        + f"Tail prob  P = {p_fmt}\n"
        + f"Central bin = {100.0*p_central:.2f}%",
        transform=ax_pdf.transAxes, ha="left", va="top", fontsize=7.8, color=PAL["ink"],
        bbox=dict(boxstyle="round,pad=0.30", facecolor="#FFFFFF", edgecolor="#CBD5E1", lw=0.8),
        zorder=7,
    )

    ax_pdf.set_xlim(-1.0, 1.0)
    ax_pdf.set_ylim(0.0, 14.0)
    ax_pdf.set_xlabel(r"1-Lipschitz readout $x_1$ on $S^{n-1}$")
    ax_pdf.set_ylabel(r"Probability density $p_n(x_1)$")
    ax_pdf.legend(loc="upper right", fontsize=7.2)
    style_axes(ax_pdf)
    ax_pdf.set_title(rf"Readout distribution narrows as $n \to \infty$ ($\delta={delta}$)", fontsize=9.4, pad=6)

    # --- Right: Live decay of tail probability and binary record entropy ---
    ax_dec.semilogx(d_curve, p_curve, color=PAL["blue"], lw=1.9, ls="--",
                    label=r"Overflow probability $P(|x_1|\geq\delta)$", zorder=3)
    ax_dec.semilogx(d_curve, h_curve, color=PAL["vermilion"], lw=2.2,
                    label=r"Binary record entropy $H$ (bits)", zorder=4)
    ax_dec.axvline(n_now, color=PAL["ink_soft"], lw=0.9, ls=":")
    ax_dec.scatter([n_now], [ptail_now], color=PAL["blue"], s=44, edgecolor="#FFFFFF", lw=0.9, zorder=6)
    ax_dec.scatter([n_now], [h_now], color=PAL["vermilion"], s=52, edgecolor="#FFFFFF", lw=1.0, zorder=7)

    ax_dec.text(
        0.97, 0.54,
        f"Current n = {n_now}\n"
        + f"H = {h_fmt} bits\n"
        + ("Readout effectively constant\n(silent change across $S^{n-1}$)"
           if ptail_now < 0.02 else "Readout still resolves\ncentral vs. tail states"),
        transform=ax_dec.transAxes, ha="right", va="center", fontsize=7.6,
        color=PAL["vermilion"] if ptail_now < 0.02 else PAL["ink"],
        bbox=dict(boxstyle="round,pad=0.28",
                  facecolor="#FFF6F4" if ptail_now < 0.02 else "#FAFBFD",
                  edgecolor=PAL["vermilion_mid"] if ptail_now < 0.02 else "#CBD5E1", lw=0.75),
    )

    ax_dec.set_xlim(3, 1000)
    ax_dec.set_ylim(-0.04, 1.08)
    ax_dec.set_xlabel(r"Ambient dimension $n$ (log scale)")
    ax_dec.set_ylabel("Tail probability / Entropy (bits)")
    ax_dec.legend(loc="upper right", fontsize=7.3)
    style_axes(ax_dec)
    ax_dec.set_title("Low-dimensional readout loses all information", fontsize=9.4, pad=6)

    fig.suptitle(
        "Concentration of Measure on $S^{n-1}$: Fixed-Resolution Readouts Collapse to a Single Bin",
        fontsize=10.6, fontweight="bold", color=PAL["ink"], y=0.96,
    )


def make_anim_conc(make_gif: bool = True) -> None:
    print("Generating Animation (c) & Fig 9 stills: Measure concentration...")
    key_ns = [3, 10, 100, 1000]
    key_labels = [
        r"(i) $n = 3$ (uniform on $[-1,1]$)",
        r"(ii) $n = 10$ ($P_{\mathrm{tail}} = 0.458$)",
        r"(iii) $n = 100$ ($P_{\mathrm{tail}} = 0.012$)",
        r"(iv) $n = 1000$ ($P_{\mathrm{tail}} = 9.9\times 10^{-16}$)",
    ]

    with tempfile.TemporaryDirectory() as tmp:
        tmp_path = Path(tmp)
        still_imgs = []
        fig_s = plt.figure(figsize=(9.2, 4.15))
        for idx, nk in enumerate(key_ns):
            render_conc_frame(nk, fig_s)
            p = tmp_path / f"still_{idx}.png"
            fig_s.savefig(p, dpi=220)
            still_imgs.append(plt.imread(p))
        plt.close(fig_s)

        fig_board, axes = plt.subplots(2, 2, figsize=(11.8, 5.50),
                                       gridspec_kw={"wspace": 0.04, "hspace": 0.14})
        for ax, img, lbl in zip(axes.flat, still_imgs, key_labels):
            ax.imshow(img)
            ax.set_xticks([])
            ax.set_yticks([])
            for sp in ax.spines.values():
                sp.set_color("#CBD5E1")
                sp.set_linewidth(0.8)
            ax.set_title(lbl, fontsize=9.2, color=PAL["ink"], pad=4)
        fig_board.subplots_adjust(left=0.01, right=0.99, bottom=0.01, top=0.94)
        save_figure(fig_board, "fig9_anim_conc_stills")

    if not make_gif:
        return

    # Log-spaced integer dimensions from 3 to 1000 + hold at n=3 and n=1000
    n_move = np.round(np.logspace(np.log10(3), np.log10(1000), 92)).astype(int)
    n_seq = np.concatenate([np.full(8, 3), n_move, np.full(14, 1000)])

    with tempfile.TemporaryDirectory() as tmp:
        tmp_path = Path(tmp)
        fig = plt.figure(figsize=(9.0, 4.10))
        for i, ni in enumerate(n_seq):
            render_conc_frame(int(ni), fig)
            fig.savefig(tmp_path / f"frame_{i:04d}.png", dpi=110)
        plt.close(fig)
        encode_animation(tmp_path, "anim_measure_concentration", fps=20)


# ---------------------------------------------------------------------------
# Entry point
# ---------------------------------------------------------------------------
def main() -> None:
    parser = argparse.ArgumentParser(description="Generate black holes paper figures and animations.")
    parser.add_argument("--verify", action="store_true", help="Run numerical physics verification only")
    parser.add_argument("--stills", action="store_true", help="Generate Figures 1-6 and animation stills (skip GIF/MP4)")
    parser.add_argument("--anims", action="store_true", help="Generate only animations (GIF + MP4) and storyboard stills")
    parser.add_argument("--only", nargs="+", help="Specific targets: fig1..fig6 anim_infall anim_evap anim_conc")
    args = parser.parse_args()

    configure_style()
    run_verification()
    if args.verify:
        return

    still_builders = {
        "fig1": make_fig1,
        "fig2": make_fig2,
        "fig3": make_fig3,
        "fig4": make_fig4,
        "fig5": make_fig5,
        "fig6": make_fig6,
    }
    anim_builders = {
        "anim_infall": lambda: make_anim_infall(make_gif=True),
        "anim_evap": lambda: make_anim_evap(make_gif=True),
        "anim_conc": lambda: make_anim_conc(make_gif=True),
    }

    if args.only:
        all_b = {**still_builders, **anim_builders}
        for name in args.only:
            if name not in all_b:
                raise SystemExit(f"Unknown target: {name}. Choose from {list(all_b)}")
            all_b[name]()
        report_layout()
        return

    if args.stills:
        for fn in still_builders.values():
            fn()
        make_anim_infall(make_gif=False)
        make_anim_evap(make_gif=False)
        make_anim_conc(make_gif=False)
        report_layout()
        return

    if args.anims:
        for fn in anim_builders.values():
            fn()
        return

    for fn in still_builders.values():
        fn()
    for fn in anim_builders.values():
        fn()


if __name__ == "__main__":
    main()
