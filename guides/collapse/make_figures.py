#!/usr/bin/env python3
"""Regenerate the guide's vector/raster plates and silent animations."""

import math
import os
import shutil
import subprocess
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
FIGURES = HERE / "figures"
FIGURES.mkdir(exist_ok=True)
os.environ.setdefault("MPLCONFIGDIR", str(FIGURES.parent / ".venv" / "matplotlib"))
os.environ.setdefault("MPLBACKEND", "Agg")

import matplotlib.pyplot as plt
import numpy as np
from matplotlib.animation import PillowWriter
from matplotlib.colors import BoundaryNorm, ListedColormap
from matplotlib.patches import FancyArrowPatch, Polygon
from matplotlib.ticker import FixedLocator, NullLocator
from PIL import Image
from scipy.special import betainc, betaincc, betaln
from scipy.stats import binom

INK = "#202c32"
MUTED = "#516067"
GRID = "#dbe1de"
PAPER = "#f8f7f2"
TEAL = "#166963"
RUST = "#a44932"
BLUE = "#395e81"
PLUM = "#655478"
DELTA = 1 / 8
FPS = 10

plt.rcParams.update({
    "figure.facecolor": PAPER,
    "axes.facecolor": PAPER,
    "axes.edgecolor": MUTED,
    "axes.labelcolor": INK,
    "text.color": INK,
    "xtick.color": MUTED,
    "ytick.color": MUTED,
    "axes.spines.top": False,
    "axes.spines.right": False,
    "axes.axisbelow": True,
    "grid.color": GRID,
    "grid.linewidth": 0.65,
    "font.family": "DejaVu Sans",
    "font.size": 10,
    "mathtext.fontset": "stix",
    "axes.titlesize": 12,
    "axes.titleweight": "semibold",
    "legend.frameon": False,
    "pdf.fonttype": 42,
})


def save_plate(fig, stem):
    fig.savefig(FIGURES / f"{stem}.pdf", metadata={"CreationDate": None})
    # 300 dpi is the floor tools/figures/figcheck.py enforces for print.
    fig.savefig(FIGURES / f"{stem}.png", dpi=300)
    plt.close(fig)


def cell_exponent(d, alpha):
    return 3 * np.asarray(d) / (6 * np.asarray(alpha) - 2)


def dimension_dial():
    fig, ax = plt.subplots(figsize=(7.4, 3.5), layout="constrained")
    d = np.linspace(1, 4, 401)
    alpha = np.linspace(0.5, 2, 401)
    z = cell_exponent(d[None, :], alpha[:, None])
    levels = [0, 0.5, 1, 1.5, 2, 3, 4.5, 6, 9, 12]
    cmap = ListedColormap([
        "#edf1eb", "#dce7df", "#c7dbd1", "#a5c7b8", "#e9d8ad",
        "#e3bd87", "#d99a6d", "#c67454", "#aa513b",
    ])
    bands = ax.contourf(d, alpha, z, levels=levels, cmap=cmap, norm=BoundaryNorm(levels, cmap.N))
    fig.colorbar(bands, ax=ax, ticks=levels, fraction=0.047, pad=0.03,
                 label=r"Cell-count exponent $p(d,\alpha)$")
    ax.plot(d, (3 * d + 4) / 12, color=INK, lw=1.6)
    ax.axhline(1, ls=(0, (4, 3)), lw=1.25, color=MUTED)
    ax.scatter([3], [1], s=42, color=INK, edgecolor=PAPER, zorder=4)
    ax.annotate(r"$(3,1):\ p=9/4$", (3, 1), xytext=(3.16, 0.78),
                arrowprops=dict(arrowstyle="-", color=INK), ha="left")
    ax.text(3.12, 1.15, r"$p=2$", rotation=22, va="bottom", fontsize=10)
    ax.text(1.12, 1.04, r"diffusion  $\alpha=1$", color=INK, fontsize=9)
    ax.set(xlabel=r"Dimension $d$", ylabel=r"Damping order $\alpha$",
           xticks=[1, 2, 3, 4], yticks=[0.5, 1, 1.5, 2],
           xlim=(1, 4), ylim=(0.5, 2))
    ax.set_title("Cell-count scaling under the Kolmogorov balance", loc="left")
    save_plate(fig, "fig01_dimension_dial")


def diffusive_threshold():
    fig, ax = plt.subplots(figsize=(7.4, 2.8), layout="constrained")
    threshold = 8 / 3
    ax.axvspan(0.65, threshold, color="#e4ece6")
    ax.axvspan(threshold, 3.4, color="#f1e3ca")
    ax.axhline(2, color=MUTED, ls=(0, (4, 3)), lw=1.25)
    ax.axvline(threshold, color=MUTED, ls=(0, (2, 3)), lw=1)
    d = np.linspace(0.65, 3.4, 180)
    ax.plot(d, cell_exponent(d, 1), color=INK, lw=1.7)
    ax.scatter([threshold], [2], color=PAPER, edgecolor=INK, s=45, zorder=4)
    for dim, label, offset in [(1, r"$3/4$", (0, 10)),
                               (2, r"$3/2$", (-9, -20)),
                               (3, r"$9/4$", (5, 10))]:
        p = cell_exponent(dim, 1)
        ax.scatter(dim, p, color=TEAL if dim < 3 else RUST, edgecolor=PAPER, s=58, zorder=5)
        ax.annotate(label, (dim, p), xytext=offset, textcoords="offset points", ha="center")
    ax.text(0.79, 2.07, "Matrix-side cut exponent", color=MUTED, fontsize=9)
    ax.set(xlim=(0.65, 3.4), ylim=(0.42, 2.73), xlabel=r"Dimension $d$",
           ylabel=r"Cell-count exponent $3d/4$", yticks=[0.5, 1, 1.5, 2, 2.5],
           xticks=[1, 2, threshold, 3], xticklabels=["1", "2", r"$8/3$", "3"])
    ax.set_title("Diffusive damping and the strict threshold", loc="left")
    save_plate(fig, "fig02_diffusive_threshold")


def sphere_density(n, z):
    """Density of the first coordinate under uniform surface measure on S^(n-1)."""
    if n == 3:
        return np.full_like(z, 0.5)
    return np.exp(-betaln(0.5, (n - 1) / 2)) * (1 - z * z) ** ((n - 3) / 2)


def sphere_tail(n, delta):
    return betaincc(0.5, (n - 1) / 2, np.asarray(delta) ** 2)


def sphere_plate():
    fig, axes = plt.subplots(1, 2, figsize=(7.4, 3.2), layout="constrained")
    z = np.linspace(-1, 1, 1801)
    n_values = np.arange(3, 1001)
    for n, color in [(3, MUTED), (10, BLUE), (100, TEAL), (1000, RUST)]:
        density = sphere_density(n, z)
        axes[0].plot(z, density, color=color, lw=1.7, label=f"{n:,}")
    axes[0].axvspan(-DELTA, DELTA, color="#e2ebe3", zorder=0)
    axes[0].set(xlim=(-1, 1), ylim=(0, 13.5), xlabel=r"Readout $z=x_1$", ylabel="Probability density")
    axes[0].legend(title=r"Ambient $n$", loc="upper right", handlelength=1.4)
    axes[0].set_title("First-coordinate density", loc="left")
    for delta, color in [(DELTA, TEAL), (0.25, RUST)]:
        axes[1].plot(n_values, sphere_tail(n_values, delta), color=color, lw=1.8,
                     label=fr"$\delta={delta:g}$")
    axes[1].set(xscale="log", yscale="log", xlim=(3, 1000), ylim=(2e-16, 1.2),
                xlabel=r"Ambient dimension $n$", ylabel=r"Overflow $\Pr(|x_1|\geq\delta)$")
    axes[1].xaxis.set_major_locator(FixedLocator([3, 10, 100, 1000]))
    axes[1].set_xticklabels(["3", "10", "100", "1,000"])
    axes[1].xaxis.set_minor_locator(NullLocator())
    axes[1].grid(axis="y")
    axes[1].legend(loc="lower left")
    axes[1].set_title("Fixed-resolution tails", loc="left")
    save_plate(fig, "fig04_sphere_concentration")


def loop_arrow(ax, start, end, color, bend=0):
    ax.add_patch(FancyArrowPatch(
        start, end, arrowstyle="-|>", mutation_scale=14, lw=1.8,
        color=color, shrinkA=17, shrinkB=17, connectionstyle=f"arc3,rad={bend}",
    ))


def part_node(ax, point, label):
    ax.scatter(*point, s=525, c=PAPER, edgecolor=INK, linewidth=1.3, zorder=3)
    ax.text(*point, label, ha="center", va="center", fontweight="semibold", zorder=4)


def triangle_plate():
    fig, axes = plt.subplots(1, 2, figsize=(7.4, 2.95), layout="constrained")
    left, right = axes
    a, b, c = (0.18, 0.26), (0.82, 0.26), (0.5, 0.85)
    for ax in axes:
        ax.set(xlim=(0, 1), ylim=(-0.05, 1.02))
        ax.axis("off")

    loop_arrow(left, a, b, BLUE, bend=-0.36)
    loop_arrow(left, b, a, TEAL, bend=-0.36)
    part_node(left, a, r"$i$")
    part_node(left, b, r"$j$")
    left.text(0.50, 0.49, r"$X_{ij}$", color=BLUE, ha="center", va="center")
    left.text(0.50, 0.02, r"$X_{ji}$", color=TEAL, ha="center", va="center")
    left.text(0.50, 0.69, r"$X_{ij}X_{ji}$", fontsize=18, ha="center")
    left.text(0.50, 0.57, "Two-cycle record", fontsize=9, color=MUTED, ha="center")
    left.set_title("Two parts", loc="left")

    right.add_patch(Polygon([a, b, c], facecolor="#e7eee8", edgecolor="none"))
    for start, end, color in [(a, b, BLUE), (b, c, TEAL), (c, a, RUST)]:
        loop_arrow(right, start, end, color)
    for point, label in [(a, r"$i$"), (b, r"$j$"), (c, r"$k$")]:
        part_node(right, point, label)
    for x, y, s, color in [(0.50, 0.17, r"$X_{ij}$", BLUE),
                            (0.76, 0.59, r"$X_{jk}$", TEAL),
                            (0.24, 0.59, r"$X_{ki}$", RUST)]:
        right.text(x, y, s, color=color, ha="center")
    right.text(0.5, 0.39, r"$X_{ij}X_{jk}X_{ki}$", ha="center", fontsize=14)
    right.set_title("Three distinct parts", loc="left")
    save_plate(fig, "fig03_triangle")


def cube_disagreement(n):
    """Overflow for the positive-part cube mean can occur at either endpoint."""
    weights = [math.comb(n, k) for k in range(n // 2 + 1, n + 1)]
    mean_numerator = sum((2 * k - n) * w for k, w in enumerate(weights, n // 2 + 1))
    two_to_n = 2 ** n
    # Integer arithmetic for ceil(n * (1/2 + delta + mean)).
    numerator = 5 * n * two_to_n + 4 * mean_numerator
    denominator = 8 * two_to_n
    assert 4 * mean_numerator < n * two_to_n  # The lower overflow bin is empty.
    minimum_k = (numerator + denominator - 1) // denominator
    return 2 * binom.sf(minimum_k - 1, n, 0.5)


def writes_plate():
    fig, axes = plt.subplots(1, 2, figsize=(7.4, 3.2), layout="constrained")
    dims = np.arange(16, 1025)
    exact = np.array([cube_disagreement(int(n)) for n in dims])
    bound = np.minimum(1, 1 / (2 * dims * DELTA ** 2))
    for ax in axes:
        ax.plot(dims, bound, color=MUTED, lw=1.45, ls=(0, (4, 3)), label="Premise P bound")
        ax.plot(dims, exact, color=TEAL, lw=1.65, label="Example with one write per disagreement")
        ax.set(xlabel=r"Cube dimension $n$")
        ax.grid(axis="y")
    axes[0].set(xlim=(16, 256), ylim=(0, 1.05), ylabel="Expected writes per pair",
                xticks=[16, 64, 128, 192, 256])
    axes[0].set_title("Expected count and upper bound", loc="left")
    axes[0].legend(fontsize=7.5, handlelength=2.6)
    axes[1].set(yscale="log", xlim=(16, 1024), ylim=(1e-18, 2),
                xticks=[16, 256, 512, 768, 1024], xticklabels=["16", "256", "512", "768", "1,024"])
    axes[1].set_title("Same counts on a log scale", loc="left")
    save_plate(fig, "fig05_write_counts")


def render_animation(fig, stem, frames, update):
    """Share the rendered frames between GIF and MP4, with no audio stream."""
    gif_path = FIGURES / f"{stem}.gif"
    ffmpeg = shutil.which("ffmpeg")
    with TemporaryDirectory(prefix="collapse-frames-") as scratch:
        folder = Path(scratch)
        writer = PillowWriter(fps=FPS)
        with writer.saving(fig, gif_path, dpi=100):
            for i, frame in enumerate(frames):
                update(frame)
                writer.grab_frame(facecolor=PAPER)
                if ffmpeg:
                    fig.savefig(folder / f"{i:03d}.png", dpi=100)
        if gif_path.stat().st_size >= 8_000_000:
            raise ValueError(f"{gif_path.name} has exceeded 8 MB")
        if ffmpeg:
            subprocess.run([
                ffmpeg, "-hide_banner", "-loglevel", "error", "-y", "-framerate", str(FPS),
                "-i", str(folder / "%03d.png"), "-an", "-c:v", "libx264", "-pix_fmt",
                "yuv420p", "-movflags", "+faststart", str(FIGURES / f"{stem}.mp4"),
            ], check=True)
    with Image.open(gif_path) as gif:
        assert gif.n_frames > 1
    plt.close(fig)


def narrowing_animation():
    fig, axes = plt.subplots(1, 2, figsize=(7.6, 3.6), layout="constrained",
                             gridspec_kw={"width_ratios": [1.45, 1]})
    left, right = axes
    fig.suptitle(r"A fixed readout on $S^{n-1}$", x=0.03, ha="left", fontsize=16, fontweight="semibold")
    z = np.linspace(-1, 1, 1201)
    left.axvspan(-DELTA, DELTA, color="#e2ebe3")
    left.set(xlim=(-1, 1), ylim=(0, 13.35), xlabel=r"Readout $z=x_1$", ylabel="Probability density")
    right.set(xscale="log", yscale="log", xlim=(2.6, 1120), ylim=(1e-5, 1.15),
              xlabel=r"Ambient dimension $n$", ylabel=r"$\Pr(|x_1|\geq 1/8)$")
    right.xaxis.set_major_locator(FixedLocator([3, 10, 100, 1000]))
    right.set_xticklabels(["3", "10", "100", "1,000"])
    right.xaxis.set_minor_locator(NullLocator())
    right.grid(axis="y")
    dims = np.arange(3, 1001)
    right.plot(dims, sphere_tail(dims, DELTA), color=GRID, lw=2)
    traced, = right.plot([], [], color=TEAL, lw=2)
    marker, = right.plot([], [], "o", color=RUST, ms=5)
    annotations = left.text(0.98, 0.95, "", transform=left.transAxes, ha="right", va="top",
                            linespacing=1.6)
    bounded_density = []

    def update(n):
        for previous in bounded_density:
            previous.remove()
        bounded_density.clear()
        y = sphere_density(n, z)
        bounded_density.append(left.fill_between(z, 0, y, color="#abcfc4", alpha=0.85))
        bounded_density.extend(left.plot(z, y, color=TEAL, lw=1.65))
        traced.set_data(dims[:n - 2], sphere_tail(dims[:n - 2], DELTA))
        marker.set_data([n], [sphere_tail(n, DELTA)])
        annotations.set_text(f"n = {n:,}\nSD = {1 / np.sqrt(n):.3f}")

    sweep = np.unique(np.rint(np.geomspace(3, 1000, 70)).astype(int))
    frames = [3] * 7 + sweep.tolist() + [1000] * 14
    render_animation(fig, "readout_narrowing", frames, update)


# Project the exact nested partition along a fixed orthographic view direction.
# Screen coordinates are a pair of orthonormal vectors orthogonal to the view.
SCREEN = np.array([[2, -3, 0], [3, 2, -6]], dtype=float)
SCREEN /= np.linalg.norm(SCREEN, axis=1)[:, None]
CORNERS = np.array(list(product([-0.5, 0.5], repeat=3)))
EDGES = [(a, b) for a in range(8) for b in range(a + 1, 8)
         if np.count_nonzero(CORNERS[a] != CORNERS[b]) == 1]


def dyadic_projection(side, scale):
    centers = (np.arange(side) + 0.5) / side - 0.5
    points = np.array(list(product(*(centers if s > 0 else [0] for s in scale))))
    return (points * scale) @ SCREEN.T


def cascade_animation():
    fig = plt.figure(figsize=(7.6, 3.9))
    box = fig.add_axes([0.045, 0.095, 0.60, 0.76], aspect="equal")
    key = fig.add_axes([0.67, 0.14, 0.3, 0.65])
    fig.text(0.035, 0.94, "Loss of resolved directions", fontsize=16, fontweight="semibold")
    fig.text(0.035, 0.055, "Geometric projection of nested dyadic partitions", fontsize=9, color=MUTED)
    box.set(xlim=(-0.76, 0.76), ylim=(-0.85, 0.85))
    box.axis("off")
    key.axis("off")
    progress = key.text(0, 1, "", va="top", fontsize=12, fontweight="semibold")
    key.text(0, 0.73, "Retained width", fontsize=9, color=MUTED)
    widths = key.text(0, 0.64, "", va="top", linespacing=1.45)
    key.text(0, 0.34, "Projected cell centres", fontsize=9, color=MUTED)
    totals = []
    dots = []
    levels = [(2, RUST, 31), (4, BLUE, 15), (8, TEAL, 5.5)]
    for i, (side, color, size) in enumerate(levels):
        dots.append(box.scatter([], [], s=size, c=color, alpha=0.78, linewidths=0, zorder=6 - i))
        totals.append(key.text(0, 0.25 - i * 0.105, "", va="top", color=color))
    edges = [box.plot([], [], color=MUTED, lw=0.8, alpha=0.46)[0] for _ in EDGES]

    def update(frame):
        scale, phase = frame
        projected = (CORNERS * scale) @ SCREEN.T
        for artist, indices in zip(edges, EDGES):
            artist.set_data(*projected[list(indices)].T)
        for (side, _, _), artist, label in zip(levels, dots, totals):
            xy = dyadic_projection(side, scale)
            artist.set_offsets(xy)
            label.set_text(f"Level {int(np.log2(side))}    {len(xy):>3}")
        widths.set_text(f"$x$: 1.000\n$y$: {scale[1]:.3f}\n$z$: {scale[2]:.3f}")
        progress.set_text(phase)

    t = np.linspace(0, 1, 30)[1:-1]
    eased = 1 - (3 * t ** 2 - 2 * t ** 3)
    cube = ((1, 1, 1), "3D partition")
    plane = ((1, 1, 0), "2D projection")
    line = ((1, 0, 0), "1D projection")
    frames = [cube] * 10 + [((1, 1, v), "3D to 2D") for v in eased]
    frames += [plane] * 10 + [((1, v, 0), "2D to 1D") for v in eased] + [line] * 15
    render_animation(fig, "cascade_projection", frames, update)


if __name__ == "__main__":
    dimension_dial()
    diffusive_threshold()
    sphere_plate()
    triangle_plate()
    writes_plate()
    narrowing_animation()
    cascade_animation()
