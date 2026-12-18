"""Generate vector figures and an animated GIF for the Orch OR guide."""

import argparse
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.lines import Line2D
from matplotlib.patches import Polygon
import numpy as np
from PIL import Image, ImageDraw, ImageFont

from check import (
    HBAR, HP_LIFETIME, HP_LIFETIME_ENERGY, HP_N, HP_REPORTED_ENERGY, TEGMARK,
    TEGMARK_CONTEXT, HAGAN_REVISED, HAGAN_PROTECTED,
)

INK = "#1c2d35"
MUTED = "#45606b"
TEAL = "#176a72"
RED = "#9e4635"
GOLD = "#9a600e"
GRID = "#dce3e2"
PAPER = "#f7f8f5"
PF = 13
HELIX_STARTS = 3
LOOP = ((12, 0), (0, 1), (0, 2))

plt.rcParams.update({
    "font.family": "DejaVu Sans", "font.size": 9, "text.color": INK,
    "axes.labelcolor": INK, "axes.edgecolor": MUTED, "axes.spines.top": False,
    "axes.spines.right": False, "xtick.color": MUTED, "ytick.color": MUTED,
    "grid.color": GRID, "grid.linewidth": 0.65, "pdf.fonttype": 42,
    "figure.facecolor": "white", "axes.facecolor": PAPER,
})


def save(fig, directory, filename, close=True):
    """Write the PDF the document uses and the PNG the README links."""
    fig.savefig(directory / f"{filename}.pdf", bbox_inches="tight", pad_inches=0.08)
    fig.savefig(directory / f"{filename}.png", dpi=300, bbox_inches="tight",
                pad_inches=0.08)
    if close:
        plt.close(fig)


def lifetime_figure(directory):
    fig, ax = plt.subplots(figsize=(7.1, 3.05), layout="constrained")
    n = np.geomspace(1e7, 1e13, 240)
    energy = HP_LIFETIME_ENERGY * n / HP_N
    ax.loglog(n, 1e3 * HBAR / energy, color=TEAL, lw=2.5, label=r"Linear energy model, $E_G\propto N$")
    ax.axhline(1e3 * HP_LIFETIME, color=GOLD, ls="--", lw=1)
    ax.scatter(HP_N, 1e3 * HP_LIFETIME, s=45, color=GOLD, zorder=4)
    ax.scatter(HP_N, 1e3 * HBAR / HP_REPORTED_ENERGY, s=40, marker="D",
               facecolor="white", edgecolor=RED, zorder=4)
    ax.annotate("25 ms · 40 Hz gamma-band mark", (HP_N, 1e3 * HP_LIFETIME),
                xytext=(17, 20), textcoords="offset points", color=GOLD,
                arrowprops={"arrowstyle": "-", "color": GOLD})
    ax.annotate("Lifetime from the printed joule estimate", (HP_N, 1e3 * HBAR / HP_REPORTED_ENERGY),
                xytext=(17, 0), textcoords="offset points", color=RED, va="center")
    ax.grid(axis="both")
    ax.set(xlabel=r"Coherently displaced tubulins $N$", ylabel=r"Reduction lifetime $\tau$ (ms)",
           xlim=(1e7, 1e13), ylim=(2e-3, 1e5))
    ax.legend(loc="lower left", frameon=False)
    save(fig, directory, "fig01_lifetime")


def race_figure(directory):
    fig, ax = plt.subplots(figsize=(7.15, 3.8), layout="constrained")
    lower, upper = 1e-35, 1e-12
    rates = np.geomspace(1, 1e21, 400)
    boundary = HBAR * rates
    ax.fill_between(rates, lower, boundary, color="#f1e0d7")
    ax.fill_between(rates, boundary, upper, color="#dcecea")
    ax.loglog(rates, boundary, color=INK, linewidth=1.2)
    ax.text(1.5, 1e-15, "OR threshold first", color=TEAL, weight="bold")
    ax.text(7e13, 3e-29, "Environment first", color=RED, weight="bold")
    ax.text(1.5e7, 1.0e-25, r"$E_G=\hbar\gamma$", rotation=27, color=INK)
    ax.axhline(HP_LIFETIME_ENERGY, color=TEAL, linewidth=0.8, linestyle="--")
    ax.axhline(HP_REPORTED_ENERGY, color=GOLD, linewidth=0.8, linestyle=":")
    for estimate, color, marker in [
        (HAGAN_PROTECTED, "#684a83", "o"), (HAGAN_REVISED, "#254e90", "s"),
        (TEGMARK, RED, "D"),
    ]:
        lo, hi = estimate.rates
        for level in (HP_LIFETIME_ENERGY, HP_REPORTED_ENERGY):
            ax.plot([lo, hi], [level, level], color=color, marker=marker, lw=2,
                    markersize=4, zorder=4)
    ax.plot(TEGMARK_CONTEXT.rates, [HP_LIFETIME_ENERGY] * 2, "--", color=RED, lw=1.15)
    ax.scatter(1 / HP_LIFETIME, HP_LIFETIME_ENERGY, marker="|", s=105, color=INK, zorder=6)
    ax.annotate("25 ms energy", (1.3, HP_LIFETIME_ENERGY), xytext=(0, -8),
                textcoords="offset points", color=TEAL, va="top")
    ax.annotate("Printed joule estimate", (1.3, HP_REPORTED_ENERGY), xytext=(0, 4),
                textcoords="offset points", color=GOLD, va="bottom")
    handles = [
        Line2D([0], [0], color="#684a83", marker="o", label="Hagan proposed shielding"),
        Line2D([0], [0], color="#254e90", marker="s", label="Hagan recalculation"),
        Line2D([0], [0], color=RED, marker="D", ls="", label="Tegmark microtubule"),
        Line2D([0], [0], color=RED, ls="--", label="Tegmark full range"),
    ]
    ax.legend(handles=handles, loc="upper left", bbox_to_anchor=(0.30, 1),
              frameon=False, ncol=2, fontsize=7.5)
    ax.set(xlim=(1, 1e21), ylim=(lower, upper),
           xlabel=r"Environmental decoherence rate $\gamma$ (s$^{-1}$)",
           ylabel=r"Gravitational self-energy $E_G$ (J)")
    ax.set_xticks(10.0 ** np.arange(0, 22, 3))
    ax.set_yticks(10.0 ** np.arange(-34, -11, 3))
    ax.grid()
    ax.set_axisbelow(True)
    save(fig, directory, "fig02_regimes")


def seam_targets(row):
    return tuple((2 * row + subunit + HELIX_STARTS) // 2 for subunit in (0, 1))


def lattice_figure(directory):
    fig, ax = plt.subplots(figsize=(7.2, 3.65), layout="constrained")
    rows = range(-2, 5)

    def center(pf, row):
        # The unrolled repeat column p = 13 is the seam image of PF 0.
        # Translate the axial index by three monomers only for that repeat.
        row_shift = HELIX_STARTS if pf == PF else 0
        return (pf, 2 * row + 0.5 + HELIX_STARTS * pf / PF - row_shift)

    def edge(xy1, xy2, **style):
        ax.plot(*zip(xy1, xy2), **style)

    for pf in range(PF + 1):
        for row in rows:
            pt = center(pf, row)
            if row + 1 in rows:
                edge(pt, center(pf, row + 1), color="#bbc9ca", lw=0.9, zorder=1)
            if pf < PF - 1:
                edge(pt, center(pf + 1, row), color="#bbc9ca", lw=0.75, zorder=1)
            if pf == PF - 1:
                for target in seam_targets(row):
                    if target in rows:
                        edge(pt, center(PF, target), color=GOLD, ls=":", lw=0.9, zorder=2)
    vertices = [center(PF if pf == 0 else pf, row) for pf, row in LOOP]
    assert tuple(r for _, r in LOOP[1:]) == seam_targets(LOOP[0][1])
    ax.add_patch(Polygon(vertices, closed=True, edgecolor=RED, facecolor="#f9dca9",
                         linewidth=2.2, zorder=3))
    for pf in range(PF + 1):
        for row in rows:
            x, y = center(pf, row)
            ax.scatter([x, x], [y - 0.5, y + 0.5], s=18,
                       c=[TEAL, "#80a7b0"], marker="o",
                       edgecolors="white", linewidths=0.3, zorder=4,
                       alpha=0.65 if pf == PF else 1)
    for label, (x, y) in zip(("a", "b", "c"), vertices, strict=True):
        ax.scatter(x, y, s=145, color=RED, edgecolors="white", linewidths=0.5, zorder=5)
        ax.text(x, y, label, color="white", ha="center", va="center", weight="bold", zorder=6)
    ax.axvline(PF - 0.5, color=GOLD, lw=0.9, ls="--")
    ax.text(12.5, 12.35, "A-type seam", color=GOLD, ha="right")
    ax.set(xlim=(-0.5, 13.65), ylim=(-4.1, 12.95), yticks=[],
           xlabel="Protofilament index", xticks=range(PF + 1),
           xticklabels=[str(pf) for pf in range(PF)] + ["0′"])
    ax.spines.left.set_visible(False)
    ax.legend(handles=[
        Line2D([0], [0], color=TEAL, marker="o", ls="", label="α subunit"),
        Line2D([0], [0], color="#80a7b0", marker="o", ls="", label="β subunit"),
        Line2D([0], [0], color=RED, lw=2, label="Closed dimer loop"),
    ], frameon=False, ncol=3, loc="upper left")
    save(fig, directory, "fig03_lattice")


def drift_figure(directory):
    fig, ax = plt.subplots(figsize=(7.1, 2.6), layout="constrained")
    counter = ax.twinx()
    omega = 3 * np.pi / 2
    phase = np.linspace(0, 1, 101, endpoint=False)
    for cycle in range(3):
        ax.plot(cycle + phase, np.cos(omega * phase), color=TEAL, lw=2)
    for event in range(1, 4):
        ax.axvline(event, color=RED, alpha=0.35, ls="--", lw=1)
        ax.scatter([event], [np.cos(omega)], facecolor="white", edgecolor=TEAL, s=26, zorder=4)
        ax.scatter([event], [1], color=TEAL, s=26, zorder=4)
    counter.step([0, 1, 2, 3, 3.1], [0, 1, 2, 3, 3], where="post", color=RED, lw=1.75)
    ax.set(xlim=(0, 3.03), ylim=(-1.2, 1.2), xticks=[0, 1, 2, 3],
           xlabel=r"Continuous parameter $t/\tau$", ylabel=r"Sampled observable $\langle\sigma_z\rangle$")
    counter.set(ylim=(-0.35, 3.5), yticks=[0, 1, 2, 3], ylabel="Completed writes")
    counter.tick_params(axis="y", colors=RED)
    counter.yaxis.label.set_color(RED)
    ax.grid()
    ax.set_axisbelow(True)
    # The animation below draws on this figure's canvas, so it stays open.
    save(fig, directory, "fig04_unitary_drift", close=False)
    fig.canvas.draw()
    background = Image.fromarray(np.asarray(fig.canvas.buffer_rgba())).convert("RGB")
    _, height = background.size
    font = ImageFont.truetype(str(Path(matplotlib.get_data_path()) /
                                  "fonts/ttf/DejaVuSans-Bold.ttf"), 13)

    def point(axis, t, y):
        x_px, y_px = axis.transData.transform((t, y))
        return round(x_px), round(height - y_px)

    frames = []
    samples = 16
    for index in range(3 * samples + 1):
        frame = background.copy()
        draw = ImageDraw.Draw(frame)
        writes, offset = divmod(index, samples)
        t = index / samples
        x, y = point(ax, t, np.cos(omega * offset / samples))
        draw.line([(x, height - ax.bbox.y1), (x, height - ax.bbox.y0)], fill=MUTED)
        draw.ellipse([x - 4, y - 4, x + 4, y + 4], fill=TEAL, outline="white")
        x, y = point(counter, t, writes)
        draw.rectangle([x - 3, y - 3, x + 3, y + 3], fill=RED, outline="white")
        label_x, label_y = point(ax, 0.05, -0.77)
        draw.rectangle([label_x - 2, label_y - 2, label_x + 59, label_y + 14], fill=PAPER)
        draw.text((label_x, label_y), f"Writes {writes}", font=font, fill=RED)
        frames.append(frame)
    frames[0].save(directory / "unitary-drift.gif", save_all=True, append_images=frames[1:],
                   duration=80, loop=0, disposal=2)
    plt.close(fig)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=Path(__file__).resolve().parent / "figures")
    directory = parser.parse_args().out
    directory.mkdir(parents=True, exist_ok=True)
    lifetime_figure(directory)
    race_figure(directory)
    lattice_figure(directory)
    drift_figure(directory)


if __name__ == "__main__":
    main()
