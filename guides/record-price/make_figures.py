#!/usr/bin/env python3
"""Static figures for the guide paper ``record_price.tex``.

Every curve is drawn from a formula that is a statement in one of the six Lean
modules of the cluster (``Unification.Landauer``, ``SteadyRegistrar``,
``RecordPrice``, ``FeedbackBound``, ``GibbsClausius``, ``WriteRate``).  Nothing is
fitted to data and nothing is a measurement.

Usage, from this folder:

    python3 make_figures.py            # writes figures/*.pdf and figures/*.png
    python3 make_figures.py --verify   # prints the numbers quoted in the paper

Needs numpy and matplotlib.
"""

import argparse
import math
import os

import numpy as np
import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Rectangle

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "figures")

# One palette for all six figures.
INK, MUTED, GRID = "#1f2933", "#6b7280", "#d9dee3"
BLUE, RED, GREEN, AMBER, TEAL, PLUM = (
    "#1b4965", "#c1121f", "#588157", "#e09f3e", "#2a9d8f", "#7a5195")
SERIES = [BLUE, RED, GREEN, AMBER, TEAL, PLUM]
PALE_BLUE = "#dbe7ee"
PALE_GREEN = "#e3ecdf"

plt.rcParams.update({
    "font.size": 8.5,
    "axes.titlesize": 9,
    "axes.labelsize": 8.5,
    "legend.fontsize": 7.5,
    "xtick.labelsize": 7.5,
    "ytick.labelsize": 7.5,
    "axes.edgecolor": INK,
    "axes.labelcolor": INK,
    "text.color": INK,
    "xtick.color": INK,
    "ytick.color": INK,
    "axes.linewidth": 0.7,
    "axes.grid": True,
    "grid.color": GRID,
    "grid.linewidth": 0.6,
    "legend.frameon": False,
    "pdf.fonttype": 42,
    "savefig.dpi": 300,
})

WIDTH = 6.65  # inches: A4 text width at 2.05 cm margins


def panel(ax, title):
    """Left-aligned bold panel letter and title; open axes; grid behind data."""
    ax.set_title(title, loc="left", fontweight="bold")
    for side in ("top", "right"):
        ax.spines[side].set_visible(False)
    ax.set_axisbelow(True)


def save(fig, name):
    os.makedirs(OUT, exist_ok=True)
    for ext in ("pdf", "png"):
        fig.savefig(os.path.join(OUT, name + "." + ext),
                    bbox_inches="tight", pad_inches=0.03)
    plt.close(fig)
    print("wrote figures/" + name + ".pdf and .png")


LN2 = math.log(2.0)


# --------------------------------------------------------------------------
# Figure 1: bounded memory (SteadyRegistrar)
# --------------------------------------------------------------------------

def fig1_registrar():
    fig, axes = plt.subplots(
        1, 2, figsize=(WIDTH, 2.55), gridspec_kw={"width_ratios": [1.3, 1.0]})

    # (a) Least heat per record, (w - C) / w in units of k_B T ln 2
    #     (SteadyRegistrar.exists_tight and per_event_tendsto).
    ax = axes[0]
    w = np.logspace(0, 12, 2401)
    for cells, colour in zip((1, 4, 16, 64), SERIES):
        keep = w >= cells
        ax.plot(w[keep], (w[keep] - cells) / w[keep], color=colour, lw=1.4,
                label="$C = %d$" % cells)
    ax.axhline(1.0, color=INK, lw=0.8, ls=(0, (4, 3)))
    ax.text(1.08, 1.035, "limit $k_{\\mathrm{B}}T\\ln 2$", color=INK, fontsize=7.5)
    ax.set_xscale("log")
    ax.set_xlim(1, 4096)
    ax.set_ylim(-0.04, 1.12)
    ax.set_xlabel("fresh writes $w$")
    ax.set_ylabel("least heat per record $/\\,(k_{\\mathrm{B}}T\\ln 2)$")
    panel(ax, "(a) Least heat per record on $C$ cells")
    ax.legend(loc="lower right", ncol=2, handlelength=1.6, columnspacing=1.0)

    # (b) One tight run on C = 4 cells: 4 writes, then 8 reset-write cycles.
    #     w = 12, resets = 8 = w - C (SteadyRegistrar.exists_tight).
    ax = axes[1]
    cells, cycles = 4, 8
    ops = []  # (kind, cell)
    for c in range(cells):
        ops.append(("W", c))
    for k in range(cycles):
        c = k % cells
        ops.append(("R", c))
        ops.append(("W", c))
    occupied = {c: [] for c in range(cells)}  # cell -> list of (start, stop)
    held = {}
    for n, (kind, c) in enumerate(ops):
        if kind == "W":
            held[c] = n + 1
        else:
            occupied[c].append((held.pop(c), n + 1))
    for c, spans in occupied.items():
        for a, b in spans:
            ax.add_patch(Rectangle((a - 0.5, c - 0.36), b - a + 1.0, 0.72,
                                   facecolor=PALE_BLUE, edgecolor="none"))
    for n, (kind, c) in enumerate(ops):
        colour = BLUE if kind == "W" else RED
        ax.plot(n + 1, c, marker="s", ms=4.6, color=colour, linestyle="none")
        ax.text(n + 1, c, kind, color="white", fontsize=5.6, ha="center",
                va="center", fontweight="bold")
    writes = sum(1 for k, _ in ops if k == "W")
    resets = sum(1 for k, _ in ops if k == "R")
    ax.set_xlim(0.0, len(ops) + 8.5)
    ax.set_ylim(cells - 0.5, -0.5)
    ax.set_yticks(range(cells))
    ax.set_yticklabels(["cell %d" % c for c in range(cells)])
    ax.set_xticks([1, 5, 10, 15, 20])
    ax.set_xlabel("operation")
    ax.grid(False)
    panel(ax, "(b) A tight run: $w = %d$, $C = %d$" % (writes, cells))
    ax.text(len(ops) + 1.3, 0.5,
            "$w = %d$\n$w - C = %d$ resets\nheat $= %d\\,k_{\\mathrm{B}}T\\ln 2$"
            % (writes, resets, resets),
            fontsize=7.4, color=INK, va="center", ha="left", linespacing=1.5)

    fig.tight_layout(w_pad=1.6)
    save(fig, "fig1_steady_registrar")


# --------------------------------------------------------------------------
# Figure 2: record rate (RecordPrice.record_rate_heat, reversible_copy_free)
# --------------------------------------------------------------------------

def fig2_record_rate():
    fig, axes = plt.subplots(1, 2, figsize=(WIDTH, 2.55))

    # (a) Finite-window floor per unit time, (r t - C) q / t in units of r q,
    #     against r t (RecordPrice.record_rate_heat).
    ax = axes[0]
    x = np.linspace(0.02, 200.0, 4000)
    for cells, colour in zip((1, 10, 100), SERIES):
        ax.plot(x, np.maximum(1.0 - cells / x, 0.0), color=colour, lw=1.4,
                label="$C = %d$" % cells)
    ax.axhline(1.0, color=INK, lw=0.8, ls=(0, (4, 3)))
    ax.text(104, 1.03, "limit $r\\,k_{\\mathrm{B}}T\\ln 2$", color=INK, fontsize=7.5)
    ax.set_xlim(0, 200)
    ax.set_ylim(0, 1.16)
    ax.set_xlabel("records written $r\\,t$")
    ax.set_ylabel("heat-rate floor $/\\,(r\\,k_{\\mathrm{B}}T\\ln 2)$")
    panel(ax, "(a) Finite-window heat-rate floor")
    ax.legend(loc="center right", handlelength=1.6)

    # (b) The two floors against w on C = 4 cells, and where zero heat is possible.
    ax = axes[1]
    cells = 4
    w = np.arange(0, 17)
    any_run = np.maximum(w - cells, 0).astype(float)
    ax.axvspan(-0.5, cells + 0.5, color=PALE_GREEN, zorder=0)
    ax.plot(w, any_run, color=BLUE, lw=1.5, marker="o", ms=3.2,
            label="any run: $(w-C)\\,q$")
    keep = w >= 1
    ax.plot(w[keep], w[keep].astype(float), color=RED, lw=1.5, marker="s", ms=3.2,
            label="steady cycle: $w\\,q$")
    ax.text(2.0, 13.4, "zero heat possible\nwhen $w \\leq C$", ha="center",
            va="top", fontsize=7.2, color=INK)
    ax.text(10.6, 0.9, "positive heat forced", ha="center", fontsize=7.2, color=RED)
    ax.set_xlim(-0.5, 16.5)
    ax.set_ylim(-0.6, 16.6)
    ax.set_xticks([0, 4, 8, 12, 16])
    ax.set_yticks([0, 4, 8, 12, 16])
    ax.set_xlabel("fresh writes $w$")
    ax.set_ylabel("heat floor $/\\,q$,  $q = k_{\\mathrm{B}}T\\ln 2$")
    panel(ax, "(b) Two floors on $C = 4$ cells")
    ax.legend(loc="upper left", handlelength=1.6)

    fig.tight_layout(w_pad=1.6)
    save(fig, "fig2_record_rate")


# --------------------------------------------------------------------------
# Figure 3: the turbulent record (Hinge, SteadyRegistrar NineFourths)
# --------------------------------------------------------------------------

def fig3_turbulent_record():
    fig, axes = plt.subplots(1, 2, figsize=(WIDTH, 2.6))

    # (a) Record cells Re^(9/4) = (L/eta)^3 with L/eta = Re^(3/4)
    #     (Turbulence.KolmogorovScaling.recordCells_eq_rpow).
    ax = axes[0]
    re = np.logspace(2, 8, 400)
    ax.loglog(re, re ** 2.25, color=BLUE, lw=1.6, label="$\\mathrm{Re}^{9/4} = (L/\\eta)^3$")
    ax.loglog(re, re ** 2.0, color=MUTED, lw=0.9, ls=(0, (4, 3)),
              label="slope $2$ (a side-$\\mathrm{Re}$ square)")
    ax.set_xlim(1e2, 1e8)
    ax.set_ylim(1e4, 1e19)
    ax.set_xlabel("Reynolds number $\\mathrm{Re}$")
    ax.set_ylabel("record cells")
    panel(ax, "(a) Size of the record")
    ax.legend(loc="upper left", handlelength=1.8)

    # (b) Whole-to-cut heat ratio floor C_w n^(1/4) - |Cell| / n^2
    #     (SteadyRegistrar.bounded_whole_to_cut_ratio_ge).
    ax = axes[1]
    n = np.logspace(0, 12, 2400)
    for cells, colour in zip((1, 16, 256), SERIES):
        ax.plot(n, n ** 0.25 - cells / n ** 2, color=colour, lw=1.4,
                label="$|\\mathrm{Cell}| = %d$" % cells)
    ax.axhline(0.0, color=INK, lw=0.8)
    ax.set_xscale("log")
    ax.set_xlim(1, 4096)
    ax.set_ylim(-1.0, 8.2)
    ax.set_xlabel("side $n$ of the whole")
    ax.set_ylabel("reset heat of the whole $/\\,$cut heat")
    ax.text(4070, 0.9, "$C_{\\omega} = 1$\nfloor $n^{1/4} - |\\mathrm{Cell}|\\,/n^{2}$",
            fontsize=7.5, color=INK, ha="right", va="center", linespacing=1.5)
    panel(ax, "(b) Reset heat of the whole against one cut")
    ax.legend(loc="upper left", handlelength=1.6)

    fig.tight_layout(w_pad=1.6)
    save(fig, "fig3_turbulent_record")


# --------------------------------------------------------------------------
# Figure 4: steering bounded by information (FeedbackBound)
# --------------------------------------------------------------------------

def binary_entropy(p):
    p = np.asarray(p, dtype=float)
    left = np.where(p > 0, p * np.log(np.where(p > 0, p, 1.0)), 0.0)
    right = np.where(p < 1, (1 - p) * np.log(np.where(p < 1, 1 - p, 1.0)), 0.0)
    return -(left + right)


def fig4_steering():
    fig, axes = plt.subplots(1, 3, figsize=(WIDTH, 2.5),
                             gridspec_kw={"width_ratios": [1.0, 1.0, 1.05]})

    # (a) A one-bit code: I = S(code) = H_2(p) (mutualInfo_codeReadoutJoint).
    ax = axes[0]
    p = np.linspace(0.0, 1.0, 1201)
    ax.plot(p, binary_entropy(p) / LN2, color=BLUE, lw=1.5)
    p0 = 1.0 / 3.0
    h0 = binary_entropy(np.array([p0]))[0] / LN2
    ax.plot([p0], [h0], marker="o", ms=5, color=RED, zorder=5)
    ax.annotate("$p = 1/3$: $I = %.3f$ bits" % h0, xy=(p0, h0),
                xytext=(0.14, 0.22), fontsize=7.2,
                arrowprops=dict(arrowstyle="-", color=MUTED, lw=0.7))
    ax.axhline(1.0, color=INK, lw=0.8, ls=(0, (4, 3)))
    ax.text(0.62, 1.02, "codeBits $= 1$", fontsize=7.2, color=INK)
    ax.set_xlim(0, 1)
    ax.set_ylim(0, 1.1)
    ax.set_xlabel("probability of symbol $0$")
    ax.set_ylabel("$k_{\\mathrm{B}}T\\,I\\,/\\,(k_{\\mathrm{B}}T\\ln 2)$ (bits)")
    panel(ax, "(a) Credit of a one-bit code")

    # (b) SteeredCompressionCycle.meanHeat_ge: <Q> >= Q_min - k_B T I,
    #     with I <= codeBits ln 2, for |K| = |B| = 3 at T = 2.
    ax = axes[1]
    qmin = 2.0 * math.log(3.0) - math.log(3.0)  # ln(|K|^T) - ln |B|)
    info = np.linspace(0.0, 3.0 * LN2, 900)
    for bits, colour in zip((1, 2, 3), SERIES):
        ax.plot(info, qmin - info, color=colour, lw=1.5,
                label="codeBits $= %d$" % bits)
        cap = bits * LN2
        floor = qmin - cap
        ax.plot([cap], [floor], marker="o", ms=4.2, color=colour, zorder=5)
    ax.axhline(0.0, color=INK, lw=0.8)
    ax.set_xlim(0, 3.2 * LN2)
    ax.set_ylim(-1.1, 1.25)
    ax.set_xlabel("mutual information $I$ (nats)")
    ax.set_ylabel("least mean heat $\\langle Q\\rangle\\,/\\,k_{\\mathrm{B}}T$")
    panel(ax, "(b) Heat floor a code can lower")
    ax.legend(loc="upper right", handlelength=1.6)

    # (c) lossless_steering_requires_info_capacity: |K|^s <= |B| 2^codeBits.
    ax = axes[2]
    alphabet, interior = 3, 3
    steps = np.arange(1, 9)
    need = (steps - 1) * math.log2(alphabet)
    for s, value in zip(steps, need):
        ax.plot([s, s], [0, value], color=BLUE, lw=1.1)
    ax.plot(steps, need, color=BLUE, lw=0.0, marker="o", ms=4.2,
            label="$\\log_2(|K|^{s}/|B|)$")
    ax.plot(steps, np.ceil(need), color=RED, lw=0.0, marker="s", ms=4.2,
            linestyle="none", label="least integer codeBits")
    for s, value in zip(steps, np.ceil(need)):
        ax.text(s + 0.14, value + 0.3 if value == 0 else value - 0.55,
                "%d" % int(value), fontsize=7, color=RED, va="center")
    ax.axvspan(1.5, 2.5, color=PALE_GREEN, zorder=0)
    ax.text(2.0, 11.6, "overflow step", ha="center", fontsize=7.2, color=INK)
    ax.set_xlim(0.5, 8.5)
    ax.set_ylim(0, 12.5)
    ax.set_yticks(range(0, 13, 2))
    ax.set_xticks(range(1, 9))
    ax.set_xlabel("history length $s$")
    ax.set_ylabel("bits")
    panel(ax, "(c) Zero heat needs capacity")
    ax.legend(loc="lower right", handlelength=1.4)

    fig.tight_layout(w_pad=1.2)
    save(fig, "fig4_steering")


# --------------------------------------------------------------------------
# Figure 5: Clausius for finite Gibbs states (GibbsClausius) and the bridge counts
# --------------------------------------------------------------------------

def fig5_gibbs_clausius():
    fig, axes = plt.subplots(1, 2, figsize=(WIDTH, 2.55),
                             gridspec_kw={"width_ratios": [1.35, 1.0]})

    # (a) Relaxation production k_B D(p || gibbs) for two levels 0 and dE
    #     (GibbsClausius.relaxation_production_eq_kl), in units of k_B.
    ax = axes[0]
    p = np.linspace(0.0, 1.0, 2001)
    for delta, colour in zip((0.5, 2.0, 5.0), SERIES):
        gamma0 = 1.0 / (1.0 + math.exp(-delta))
        gamma1 = 1.0 - gamma0
        div = (np.where(p > 0, p * np.log(np.where(p > 0, p, 1.0) / gamma0), 0.0)
               + np.where(p < 1, (1 - p) * np.log(
                   np.where(p < 1, 1 - p, 1.0) / gamma1), 0.0))
        ax.plot(p, div, color=colour, lw=1.4,
                label="$\\Delta E/k_{\\mathrm{B}}T = %.1f$" % delta)
        ax.plot([gamma0], [0.0], marker="o", ms=4.2, color=colour, zorder=5)
    ax.set_xlim(0, 1)
    ax.set_ylim(0, 2.2)
    ax.set_xlabel("initial weight $p$ of the lower level")
    ax.set_ylabel("entropy production $/\\,k_{\\mathrm{B}}$")
    panel(ax, "(a) Relaxing an arbitrary state to Gibbs")
    ax.legend(loc="upper right", handlelength=1.6)

    # (b) Bridge counts before and after (docs/BRIDGES.md), same 31 rows.
    ax = axes[1]
    before = (13, 16, 2)
    after = (15, 14, 2)
    labels = ("derived\nin Lean", "named\ninput", "ported")
    x = np.arange(3)
    ax.bar(x - 0.19, before, width=0.36, color=MUTED, label="before")
    ax.bar(x + 0.19, after, width=0.36, color=BLUE, label="after")
    for xi, b, a in zip(x, before, after):
        ax.text(xi - 0.19, b + 0.3, str(b), ha="center", fontsize=7.5, color=INK)
        ax.text(xi + 0.19, a + 0.3, str(a), ha="center", fontsize=7.5, color=INK)
    ax.set_xticks(x)
    ax.set_xticklabels(labels)
    ax.set_ylim(0, 18.5)
    ax.set_yticks([0, 5, 10, 15])
    ax.set_ylabel("rows of the bridge table")
    ax.grid(axis="x", visible=False)
    panel(ax, "(b) Same 31 inputs, reclassified")
    ax.legend(loc="upper right", handlelength=1.2)

    fig.tight_layout(w_pad=1.6)
    save(fig, "fig5_gibbs_clausius")


# --------------------------------------------------------------------------
# Figure 6: write rate (WriteRate)
# --------------------------------------------------------------------------

def fig6_write_rate():
    fig, axes = plt.subplots(2, 2, figsize=(WIDTH, 4.9))

    # (a) The Margolus-Levitin chord: cos y >= 1 - (2/pi)(y + sin y), y >= 0
    #     (WriteRate.cos_ml_chord); equality at 0 and pi.
    ax = axes[0][0]
    y = np.linspace(0.0, 2 * math.pi, 1601)
    chord = 1.0 - (2.0 / math.pi) * (y + np.sin(y))
    ax.fill_between(y, chord, np.cos(y), color=PALE_BLUE, lw=0)
    ax.plot(y, np.cos(y), color=BLUE, lw=1.5, label="$\\cos y$")
    ax.plot(y, chord, color=RED, lw=1.2, ls=(0, (5, 3)),
            label="$1 - (2/\\pi)(y + \\sin y)$")
    for root in (0.0, math.pi):
        ax.plot([root], [math.cos(root)], marker="o", ms=4.6, color=INK, zorder=5)
    x0 = 2.0 * math.atan(2.0 / math.pi)
    ax.plot([x0], [math.cos(x0)], marker="o", ms=4.2, mfc="white", mec=INK,
            zorder=5)
    ax.text(math.pi + 0.12, 0.16, "$y = \\pi$", fontsize=7.2, color=INK)
    ax.set_xlim(0, 2 * math.pi)
    ax.set_ylim(-1.15, 1.95)
    ax.set_xticks([0, math.pi / 2, math.pi, 3 * math.pi / 2, 2 * math.pi])
    ax.set_xticklabels(["$0$", "$\\pi/2$", "$\\pi$", "$3\\pi/2$", "$2\\pi$"])
    ax.set_yticks([-1, -0.5, 0, 0.5, 1])
    ax.set_xlabel("$y = (E - E_0)\\,t/\\hbar$")
    panel(ax, "(a) The Margolus--Levitin chord")
    ax.legend(loc="upper left", handlelength=2.0)

    # (b) The controlled rotation g Z (x) Y from |+>|0>: imprint overlap
    #     |cos 2x| and joint overlap |cos x| (WriteRate.pauliZY_*).
    ax = axes[0][1]
    x = np.linspace(0.0, math.pi, 2401)
    ax.plot(x, np.abs(np.cos(x)), color=BLUE, lw=1.5,
            label="joint $|\\cos x|$")
    ax.plot(x, np.abs(np.cos(2 * x)), color=RED, lw=1.5,
            label="imprint $|\\cos 2x|$")
    ax.axvline(math.pi / 4, color=RED, lw=0.7, ls=(0, (2, 2)))
    ax.axvline(math.pi / 2, color=BLUE, lw=0.7, ls=(0, (2, 2)))
    ax.annotate("joint overlap $1/\\sqrt{2}$\nat the first imprint",
                xy=(math.pi / 4, 1 / math.sqrt(2)), xytext=(math.pi - 0.06, 1.17),
                ha="right", va="center", fontsize=7.2, color=INK, linespacing=1.4,
                arrowprops=dict(arrowstyle="-", color=MUTED, lw=0.7))
    ax.plot([math.pi / 4], [1 / math.sqrt(2)], marker="o", ms=4.2, mfc="white",
            mec=INK, zorder=5)
    ax.set_xlim(0, math.pi)
    ax.set_ylim(0, 1.75)
    ax.set_xticks([0, math.pi / 4, math.pi / 2, 3 * math.pi / 4, math.pi])
    ax.set_xticklabels(["$0$", "$\\pi/4$", "$\\pi/2$", "$3\\pi/4$", "$\\pi$"])
    ax.set_yticks([0, 0.5, 1])
    ax.set_xlabel("$x = g\\,t/\\hbar$")
    ax.set_ylabel("modulus of overlap")
    panel(ax, "(b) A controlled rotation attains both bounds")
    ax.legend(loc="upper left", handlelength=1.6)

    # (c) Landauer heat rate against energy spread (WriteRate.landauer_heat_rate_le).
    ax = axes[1][0]
    s = np.linspace(0.0, 6.0, 600)
    ax.plot(s, 2 * s / math.pi, color=BLUE, lw=1.5,
            label="$2\\sigma_E/\\pi\\hbar$ (interior of a window)")
    ax.plot(s, 2 * s / math.pi + 1.0, color=RED, lw=1.2, ls=(0, (5, 3)),
            label="$+\\,1$ (one write already in progress)")
    ax.fill_between(s, 2 * s / math.pi + 1.0, 2 * s / math.pi + 3.6,
                    color=PALE_BLUE, lw=0)
    ax.text(3.3, 2 * 3.3 / math.pi + 2.1, "excluded", fontsize=7.5, color=BLUE)
    ax.set_xlim(0, 6)
    ax.set_ylim(0, 2 * 6.0 / math.pi + 3.6)
    ax.set_yticks([0, 2, 4, 6])
    ax.set_xlabel("energy spread $\\sigma_E/\\hbar$")
    ax.set_ylabel("Landauer budget $/\\,(k_{\\mathrm{B}}T\\ln 2)$ per unit time")
    panel(ax, "(c) Price times rate is capped")
    ax.legend(loc="upper left", handlelength=2.0)

    # (d) Newtonian two-branch times (WriteRate.gravitational_write_time_ge).
    ax = axes[1][1]
    G, hbar, u = 6.67430e-11, 6.62607015e-34 / (2 * math.pi), 1.66053906892e-27
    rows = (
        ("Bose et al. scales", 1.00e-14, 4.50e-4, 2.50e-4),
        ("Ge pair", 72.630 * u, math.sqrt(3) * 5.658e-10 / 4, 5.00e-12),
    )
    ypos = np.arange(len(rows))
    for i, (_, mass, d, dx) in enumerate(rows):
        gap = G * mass ** 2 * dx / (d * (d + dx))
        spread = gap / 2.0
        imprint = math.pi * hbar / (4 * spread)
        joint = math.pi * hbar / (2 * spread)
        ax.plot([imprint, joint], [i + 0.16, i + 0.16], color=MUTED, lw=0.9)
        ax.plot([imprint], [i + 0.16], marker="o", ms=5, color=RED)
        ax.plot([joint], [i + 0.16], marker="s", ms=4.6, color=BLUE)
        ax.text(joint * 1.8, i + 0.16, "%.3g s" % joint, va="center",
                fontsize=7.2, color=BLUE)
    ax.set_yticks(ypos + 0.16)
    ax.set_yticklabels([r[0] for r in rows])
    ax.set_xscale("log")
    ax.set_xlim(10, 1e21)
    ax.set_xticks([1e1, 1e6, 1e11, 1e16, 1e21])
    ax.set_xticklabels(["$10^{1}$", "$10^{6}$", "$10^{11}$", "$10^{16}$", "$10^{21}$"])
    ax.minorticks_off()
    ax.set_ylim(-0.5, len(rows) - 0.5)
    ax.set_xlabel("time to joint orthogonality or first imprint (s)")
    ax.grid(axis="y", visible=False)
    panel(ax, "(d) Two Newtonian branches")
    ax.plot([], [], marker="o", ls="none", color=RED, ms=5,
            label="imprint bound $\\pi\\hbar/4\\sigma_E$")
    ax.plot([], [], marker="s", ls="none", color=BLUE, ms=4.6,
            label="joint orthogonality $\\pi\\hbar/2\\sigma_E$")
    ax.legend(loc="lower right", handlelength=1.0)

    fig.tight_layout(w_pad=1.6, h_pad=1.4)
    save(fig, "fig6_write_rate")


# --------------------------------------------------------------------------
# Numbers quoted in the paper
# --------------------------------------------------------------------------

def verify():
    k_b, T = 1.380649e-23, 300.0
    q = k_b * T * LN2
    print("k_B T ln 2 at %.0f K: %.4e J" % (T, q))
    for re in (1e3, 1e4, 1e6):
        cells = re ** 2.25
        print("Re = %.0e: record cells Re^(9/4) = %.4e, Landauer heat at %.0f K = %.3e J"
              % (re, cells, T, cells * q))
    print("H_2(1/3) = %.4f bits" % (binary_entropy(np.array([1 / 3]))[0] / LN2))
    print("two-level overflow, |K| = |B| = 3: Q_min/k_B T = ln 3 = %.4f; "
          "one-bit credit ln 2 = %.4f; floor left = %.4f"
          % (math.log(3), LN2, math.log(3) - LN2))
    print("least integer codeBits for |K|^s <= |B| 2^codeBits, |K| = |B| = 3:",
          [int(math.ceil((s - 1) * math.log2(3))) for s in range(1, 9)])
    G, hbar, u = 6.67430e-11, 6.62607015e-34 / (2 * math.pi), 1.66053906892e-27
    for label, mass, d, dx in (
            ("Bose et al. scales", 1e-14, 450e-6, 250e-6),
            ("Ge pair", 72.630 * u, math.sqrt(3) * 5.658e-10 / 4, 5e-12)):
        gap = G * mass ** 2 * dx / (d * (d + dx))
        spread = gap / 2
        print(label, *(("%.3g" % v) for v in (
            mass, d, dx, gap, spread,
            math.pi * hbar / (4 * spread), math.pi * hbar / (2 * spread))))


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--verify", action="store_true",
                        help="print the numbers quoted in the paper and exit")
    args = parser.parse_args()
    verify()
    if not args.verify:
        fig1_registrar()
        fig2_record_rate()
        fig3_turbulent_record()
        fig4_steering()
        fig5_gibbs_clausius()
        fig6_write_rate()


if __name__ == "__main__":
    main()
