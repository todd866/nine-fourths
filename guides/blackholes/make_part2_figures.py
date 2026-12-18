#!/usr/bin/env python3
"""Generate 2 figures for horizons_part2.tex (Bridges 18-20: Kerr-Newman, PageCurve, Cosmology)."""

from __future__ import annotations

import math
import sys
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

SCRIPTS_DIR = Path(__file__).resolve().parents[1] / "scripts"
sys.path.insert(0, str(SCRIPTS_DIR))
from ninefourths_style import (  # noqa: E402
    add_epistemic_badge, apply_style, width_in)

OUT_DIR = Path(__file__).resolve().parent / "figures"

# horizons_part2.tex places both figures at 0.94\textwidth; drawing them
# any wider only makes LaTeX scale the labels down again.
WIDTH = width_in("blackholes", 0.94)


def make_part2_figures() -> None:
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    pal = apply_style("light")

    # Fig P1: Kerr-Newman Penrose efficiency & ZAMO frame-dragging lock
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(WIDTH, 2.62))
    a_vals = np.linspace(0.0, 0.999, 300)
    # Irreducible mass fraction M_irr / M = sqrt((1 + sqrt(1 - a^2)) / 2) for Q = 0
    m_irr = np.sqrt(0.5 * (1.0 + np.sqrt(1.0 - a_vals ** 2)))
    penrose_max = 1.0 - m_irr
    ax1.plot(a_vals, penrose_max * 100.0, color=pal["accent"], lw=2.2, label=r"Max extractable $(M - M_{\mathrm{irr}})/M$")
    ax1.axhline((1.0 - 1.0 / math.sqrt(2.0)) * 100.0, color=pal["teal"], ls="--", lw=1.2,
                label=r"Kerr extremal $1 - 1/\sqrt{2} \approx 29.3\%$")
    ax1.set_xlabel(r"Spin $a/M$ ($Q=0$)")
    ax1.set_ylabel("Extractable energy (%)")
    ax1.set_title("(a) Penrose work bound under area law")
    ax1.legend(loc="upper left", fontsize=7.5)
    add_epistemic_badge(ax1, "Theorem", loc="lower right", y=0.05)

    # Panel B: ZAMO angular velocity locking to Omega_H as r -> r_+ (a=0.8, q=0.2)
    a, q = 0.8, 0.2
    rp = 1.0 + math.sqrt(1.0 - a ** 2 - q ** 2)
    rs = np.linspace(rp + 0.002, 4.0, 400)
    # Boyer-Lindquist equatorial (sin theta = 1): A = (r^2 + a^2)^2 - a^2 * Delta
    delta = rs ** 2 - 2.0 * rs + a ** 2 + q ** 2
    A_eq = (rs ** 2 + a ** 2) ** 2 - (a ** 2) * delta
    omega_zamo = a * (2.0 * rs - q ** 2) / A_eq
    omega_H = a / (rp ** 2 + a ** 2)
    ax2.plot(rs, omega_zamo / omega_H, color=pal["navy"], lw=2.0, label=r"$\Omega_{\mathrm{ZAMO}}(r) / \Omega_H$")
    ax2.axvline(rp, color=pal["accent"], ls="--", lw=1.1, label=r"$r_+$")
    ax2.axhline(1.0, color=pal["teal"], ls=":", lw=1.1)
    ax2.set_xlabel(r"Radius $r/M$ (equatorial)")
    ax2.set_ylabel(r"$\Omega_{\mathrm{ZAMO}} / \Omega_H$")
    ax2.set_title("(b) ZAMO locking to horizon velocity")
    ax2.legend(loc="upper right", fontsize=8)
    add_epistemic_badge(ax2, "Theorem", loc="center right", y=0.45)

    fig.tight_layout()
    fig.savefig(OUT_DIR / "fig_part2_kn_zamo.pdf")
    fig.savefig(OUT_DIR / "fig_part2_kn_zamo.png")
    plt.close(fig)

    # Fig P2: Bekenstein-bounded Page peak + de Sitter horizon exit
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(WIDTH, 2.62))
    N = 16
    ks = np.arange(0, N + 1)
    s2 = np.minimum(ks, N - ks) * math.log(2)
    ax1.fill_between(ks, 0, s2, color=pal["teal"], alpha=0.18)
    ax1.plot(ks, s2, "o-", color=pal["teal"], lw=2.0, label=r"Page bound $\min(k,N-k)\ln 2$")
    ax1.axhline(0.5 * N * math.log(2), color=pal["accent"], ls="--", lw=1.3,
                label=r"Peak cap $S_{\mathrm{BH}}/2 = (N/2)\ln 2$")
    ax1.set_xlabel("Emitted steps $k$ ($N=16$)")
    ax1.set_ylabel(r"Rényi-2 entropy $S_2$")
    ax1.set_title("(a) Bekenstein-bounded Page peak")
    ax1.legend(loc="lower center", fontsize=7.5)
    add_epistemic_badge(ax1, "Theorem", loc="upper right")

    # Comoving exit vs static-patch horizon tortoise divergence
    ts = np.linspace(0.0, 2.0, 300)
    r0 = 0.25  # r0 / r_H
    H = 1.0
    r_comoving = r0 * np.exp(H * ts)
    t_exit = math.log(1.0 / r0) / H
    ax2.plot(ts, r_comoving, color=pal["navy"], lw=2.0, label=r"Comoving $r_0 e^{Ht}$")
    ax2.axhline(1.0, color=pal["accent"], ls="--", lw=1.2, label=r"Horizon $r_H$")
    ax2.scatter([t_exit], [1.0], color=pal["teal"], s=42, zorder=5)
    # Below the horizon line: the upper left belongs to the legend.
    ax2.annotate(f"Exit $t_{{\\mathrm{{exit}}}} = {t_exit:.2f}$", xy=(t_exit, 1.0), xytext=(0.08, 0.22),
                 arrowprops=dict(arrowstyle="->", color=pal["muted"], lw=0.9), fontsize=8)
    ax2.set_xlabel(r"Comoving time $Ht$")
    ax2.set_ylabel(r"Radius $r / r_H$")
    ax2.set_title("(b) Finite-time de Sitter horizon exit")
    ax2.set_ylim(0, 1.9)
    ax2.legend(loc="upper left", fontsize=7.5)
    add_epistemic_badge(ax2, "Theorem", loc="lower right", y=0.05)

    fig.tight_layout()
    fig.savefig(OUT_DIR / "fig_part2_page_cosmo.pdf")
    fig.savefig(OUT_DIR / "fig_part2_page_cosmo.png")
    plt.close(fig)
    print(f"Wrote 2 part-2 figures to {OUT_DIR}")


if __name__ == "__main__":
    make_part2_figures()
