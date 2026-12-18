#!/usr/bin/env python3
"""Regenerate every figure and animation for "Metatime: change without a clock".

Run from anywhere::

    .venv/bin/python make_figures.py          # or: python3 make_figures.py

Outputs, relative to this file:
    figures/fig1_silent_change.{pdf,png}     continuous state, discrete writes
    figures/fig2_write_count.{pdf,png}       write count against Hilbert-Schmidt change
    figures/fig3_write_bound.{pdf,png}       Re^(9/4)/B across Re and B
    figures/fig4_clock_theorem.{pdf,png}     entries move under clock shifts, loops do not
    figures/fig5_no_central_clock.{pdf,png}  the 3/5 boost obstruction to a global clock
    figures/fig6_saturation.{pdf,png}        code-layer rate, dilation ratio, upstream fraction
    figures/anim/anim1_threshold_counter.{gif,mp4}
    figures/anim/anim2_independent_clocks.{gif,mp4}
    figures/anim/anim*_frame_*.png           still frames of each animation, for inspection

Everything is computed from formulas proved in
lean/mathlib/Unification/{Metatime,Clocks,Consciousness,Simultaneity}.lean.
Nothing is drawn by hand and no audio is involved.
"""
from __future__ import annotations

import os
from functools import reduce

import numpy as np
import scipy.linalg as sla
from scipy.integrate import cumulative_trapezoid

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.text
from matplotlib import animation, colors as mcolors
from matplotlib.animation import FFMpegWriter, PillowWriter

HERE = os.path.dirname(os.path.abspath(__file__))
FIG = os.path.join(HERE, "figures")
ANIM = os.path.join(FIG, "anim")

INK = "#1f2a33"    # structure, invariant quantities
TEAL = "#2a7f8f"   # change of the whole
BRICK = "#b5542a"  # records, counts, registered time
OCHRE = "#c39a3a"  # ceilings and bounds
GREY = "#8a949c"   # guides

plt.rcParams.update({
    "font.family": "DejaVu Sans",
    "font.size": 8.5,
    "axes.titlesize": 8.5,
    "axes.labelsize": 8,
    "axes.edgecolor": INK,
    "axes.linewidth": 0.6,
    "axes.labelcolor": INK,
    "axes.titlecolor": INK,
    "axes.grid": True,
    "grid.color": "#d9dee2",
    "grid.linewidth": 0.5,
    "xtick.color": INK,
    "ytick.color": INK,
    "xtick.labelsize": 7.5,
    "ytick.labelsize": 7.5,
    "legend.fontsize": 7.2,
    "legend.frameon": False,
    "lines.linewidth": 1.1,
    "savefig.dpi": 300,
    "savefig.bbox": "tight",
    "savefig.pad_inches": 0.03,
    "pdf.fonttype": 42,
})


# ------------------------------------------------------------------------- helpers
def panel(ax, letter, title):
    ax.set_title(f"{letter}   {title}", loc="left", pad=5)
    ax.spines[["top", "right"]].set_visible(False)


def audit(fig, name):
    """Report text that leaves the canvas or overlaps other text. Returns the problem count."""
    problems = []
    try:
        fig.canvas.draw()
        renderer = fig.canvas.get_renderer()
        width, height = fig.bbox.size
        items = []
        hidden_tick_labels = set()
        for ax in fig.axes:
            for axis in (ax.xaxis, ax.yaxis):
                lo, hi = sorted(axis.get_view_interval())
                for tick in axis.get_major_ticks() + axis.get_minor_ticks():
                    if not lo <= tick.get_loc() <= hi:
                        hidden_tick_labels.update((tick.label1, tick.label2))
        for text in fig.findobj(matplotlib.text.Text):
            label = text.get_text().strip()
            if not label or not text.get_visible() or text in hidden_tick_labels:
                continue
            # An Annotation's own get_window_extent takes in its arrow, so a
            # label on a long leader line would "overlap" everything the arrow
            # crosses. Text's method measures the glyphs alone, which is what a
            # collision is about. (The same fix as in guides/scripts/ninefourths_style.py,
            # where this audit now also lives; it never bit here, but it would.)
            box = matplotlib.text.Text.get_window_extent(text, renderer=renderer)
            if box.width <= 0 or box.height <= 0:
                continue
            items.append((label, box))
        for label, box in items:
            if box.x0 < -0.5 or box.y0 < -0.5 or box.x1 > width + 0.5 or box.y1 > height + 0.5:
                problems.append(f"text outside canvas: {label!r}")
        for i in range(len(items)):
            for j in range(i + 1, len(items)):
                a, b = items[i][1], items[j][1]
                overlap_x = min(a.x1, b.x1) - max(a.x0, b.x0)
                overlap_y = min(a.y1, b.y1) - max(a.y0, b.y0)
                smaller = min(a.width * a.height, b.width * b.height)
                if smaller > 0 and overlap_x > 0 and overlap_y > 0 and overlap_x * overlap_y > 0.3 * smaller:
                    problems.append(f"overlap: {items[i][0]!r} / {items[j][0]!r}")
    except Exception as error:  # the audit must never stop the run
        problems.append(f"audit failed: {error!r}")
    for problem in problems:
        print(f"  [layout] {name}: {problem}")
    return len(problems)


def save(fig, stem):
    problems = audit(fig, stem)
    for ext in ("pdf", "png"):
        fig.savefig(os.path.join(FIG, f"{stem}.{ext}"))
    plt.close(fig)
    print(f"wrote figures/{stem}.pdf and .png")
    return problems


def gue_hermitian(d, rng):
    """Hermitian matrix from the GUE, normalised to Frobenius norm sqrt(d)."""
    a = rng.standard_normal((d, d)) + 1j * rng.standard_normal((d, d))
    h = (a + a.conj().T) / 2
    return h * np.sqrt(d) / np.linalg.norm(h, "fro")


def evolve(h, rho0, ts):
    """rho(t) = e^{-iHt} rho0 e^{iHt} for every t in ts, with hbar = 1."""
    w, v = np.linalg.eigh(h)
    phases = np.exp(-1j * np.outer(ts, w))
    u = (v * phases[:, None, :]) @ v.conj().T
    return u @ rho0 @ u.conj().swapaxes(-1, -2)


def hs_speed(h, rho):
    """||d rho/dt||_HS = ||[H, rho]||_HS along a unitary orbit (rho may be a stack)."""
    return np.linalg.norm(h @ rho - rho @ h, axis=(-2, -1))


def code_layer(ts, v, theta, bandwidth):
    """Consciousness.CodeLayer: rate = min(v/theta, B), work = integral of rate, count = floor(work)."""
    rate = np.minimum(v / theta, bandwidth)
    work = cumulative_trapezoid(rate, ts, initial=0.0)
    return rate, work, np.floor(work + 1e-12).astype(int)


def write_times(ts, count):
    return ts[np.flatnonzero(np.diff(count) > 0) + 1]


def reset_registrar(ts, rho, theta):
    """Writes whenever the state has moved at least theta (Hilbert-Schmidt) from the last registered state."""
    current = rho[0]
    writes = []
    distance = np.zeros(len(ts))
    for k in range(len(ts)):
        distance[k] = np.linalg.norm(rho[k] - current)
        if distance[k] >= theta:
            writes.append(k)
            current = rho[k]
    return np.array(writes, dtype=int), distance


def distance_since_write(rho, count):
    samples = np.arange(len(count))
    write = np.r_[True, np.diff(count) > 0]
    last = np.maximum.accumulate(np.where(write, samples, 0))
    return np.linalg.norm(rho - rho[last], axis=(-2, -1))


def pauli_on(single, qubit, n_qubits):
    eye = np.eye(2)
    return reduce(np.kron, [single if i == qubit else eye for i in range(n_qubits)])


def expectation(operator, rho):
    return np.einsum("ij,tji->t", operator, rho).real


def shift_action(u, x):
    """Clocks.shiftAction with u given by its values: X i j -> u i * X i j / u j."""
    return u[:, None] * x / u[None, :]


def cycle_products(x):
    """Diagonal entries, ordered 2-cycles and ordered triangles (special cases of Clocks.cycleProd)."""
    n = x.shape[0]
    diag = np.diag(x)
    two = np.array([x[i, j] * x[j, i] for i in range(n) for j in range(n) if i != j])
    tri = np.array([x[i, j] * x[j, k] * x[k, i]
                    for i in range(n) for j in range(n) for k in range(n) if len({i, j, k}) == 3])
    return diag, two, tri


# ------------------------------------------------------------------------- figure 1
def fig1_silent_change():
    d, n_qubits, theta, bandwidth = 16, 4, 1.0, 4.0
    rng = np.random.default_rng(9)
    h = gue_hermitian(d, rng)
    psi = np.zeros(d, dtype=complex)
    psi[5] = 1.0
    rho0 = np.outer(psi, np.conj(psi))
    ts = np.linspace(0.0, 12.0, 6001)
    assert np.linalg.norm(h @ rho0 - rho0 @ h) > 1e-3, "the commutator must be nonzero"
    v0 = hs_speed(h, evolve(h, rho0, ts))
    h = h / v0.mean()                      # unit mean speed: one unit of change per unit label
    rho = evolve(h, rho0, ts)
    v = hs_speed(h, rho)
    dt = ts[1] - ts[0]
    finite = np.linalg.norm(np.diff(rho, axis=0), axis=(1, 2)) / dt
    print(f"fig1: ||[H,rho]|| against finite differences, largest relative error "
          f"{np.max(np.abs(finite - v[:-1]) / v[:-1]):.1e} (dt = {dt})")
    rate, work, count = code_layer(ts, v, theta, bandwidth)
    assert np.all(work <= bandwidth * ts + 1e-9) and np.all(rate <= v / theta + 1e-12)
    tw = write_times(ts, count)
    distance = distance_since_write(rho, count)
    z1 = pauli_on(np.diag([1.0, -1.0]), 0, n_qubits)
    x2 = pauli_on(np.array([[0.0, 1.0], [1.0, 0.0]]), 1, n_qubits)
    zz = pauli_on(np.diag([1.0, -1.0]), 2, n_qubits) @ pauli_on(np.diag([1.0, -1.0]), 3, n_qubits)

    fig, axes = plt.subplots(3, 1, figsize=(6.3, 5.5), sharex=True, layout="constrained")
    ax = axes[0]
    ax.plot(ts, expectation(z1, rho), color=TEAL, label=r"$\langle\sigma_z\rangle$, part 1")
    ax.plot(ts, expectation(x2, rho), color=INK, lw=0.8, label=r"$\langle\sigma_x\rangle$, part 2")
    ax.plot(ts, expectation(zz, rho), color=OCHRE, lw=0.8, label=r"$\langle\sigma_z\sigma_z\rangle$, parts 3 and 4")
    for t in tw:
        ax.plot([t, t], [0.95, 1.0], transform=ax.get_xaxis_transform(), color=BRICK, lw=1.5, solid_capstyle="butt")
    k0 = len(tw) // 2
    ax.axvspan(tw[k0], tw[k0 + 1], color=TEAL, alpha=0.12, lw=0)
    # Above the curves, not across them: at 0.60 the teal expectation ran
    # through the label, which is translucent, so it showed.
    ax.annotate("no write,\nstate still changing", xy=(0.5 * (tw[k0] + tw[k0 + 1]), 0.80),
                xycoords=ax.get_xaxis_transform(), ha="center", va="center", fontsize=7, color=TEAL,
                bbox=dict(facecolor="white", edgecolor="none", alpha=0.8, pad=1.5))
    ax.set_ylim(-1.45, 1.1)
    ax.set_yticks([-1, 0, 1])
    ax.set_ylabel("expectation value")
    ax.legend(loc="lower left", ncol=3, handlelength=1.3, columnspacing=0.8)
    panel(ax, "a", "a 16-dimensional state; ticks above the curve mark completed writes")

    ax = axes[1]
    ax.plot(ts, distance, color=TEAL, lw=0.8)
    ax.axhline(theta, color=BRICK, lw=0.9)
    ax.text(ts[-1], theta + 0.06, r"threshold $\theta$", color=BRICK, ha="right", va="bottom", fontsize=7)
    ax.set_ylabel(r"$\|\rho(t)-\rho_{n}\|_{\rm HS}$" + "\nsince the last write")
    panel(ax, "b", "Hilbert-Schmidt change since the last registered state")

    ax = axes[2]
    ax.plot(ts, work, color=INK, lw=0.8, label="cumulative work (real)")
    ax.step(ts, count, where="post", color=BRICK, label="completed writes (integer)")
    ax.set_ylabel("records")
    ax.set_xlabel("label of the trajectory")
    ax.legend(loc="upper left")
    panel(ax, "c", "the record is a step function of a continuous change")
    return save(fig, "fig1_silent_change")


# ------------------------------------------------------------------------- figure 2
def driven_orbit():
    """Unitary orbit with a time-dependent Hamiltonian, so the change rate varies."""
    d, rng = 8, np.random.default_rng(21)
    h0, drive = gue_hermitian(d, rng), gue_hermitian(d, rng)
    psi = np.zeros(d, dtype=complex)
    psi[2] = 1.0
    rho0 = np.outer(psi, np.conj(psi))
    ts = np.linspace(0.0, 30.0, 3001)

    def amplitude(t):
        return 0.25 + 2.25 * (0.5 - 0.5 * np.cos(0.7 * t)) ** 2

    def integrate(scale):
        rho = np.empty((len(ts), d, d), dtype=complex)
        rho[0] = rho0
        for k in range(1, len(ts)):
            hk = scale * (h0 + amplitude(0.5 * (ts[k] + ts[k - 1])) * drive)
            u = sla.expm(-1j * hk * (ts[k] - ts[k - 1]))
            rho[k] = u @ rho[k - 1] @ u.conj().T
        v = np.array([hs_speed(scale * (h0 + amplitude(t) * drive), r) for t, r in zip(ts, rho)])
        return rho, v

    rho, v = integrate(1.0)
    # Rescale both time and its derivative so the measured arc length is preserved.
    mean_speed = v.mean()
    return ts * mean_speed, rho, v / mean_speed


def fig2_write_count():
    ts, rho, v = driven_orbit()
    theta, bandwidth = 1.0, 1.6
    rate, work, count = code_layer(ts, v, theta, bandwidth)
    accumulated = cumulative_trapezoid(v, ts, initial=0.0)
    resets, _ = reset_registrar(ts, rho, theta)
    n_reset = np.searchsorted(resets, np.arange(len(ts)), side="right")
    assert np.all(count <= np.minimum(accumulated / theta, bandwidth * ts) + 1e-9)
    chord_length = np.r_[0, np.cumsum(np.linalg.norm(np.diff(rho, axis=0), axis=(-2, -1)))]
    assert np.all(n_reset * theta <= chord_length + 1e-9)
    assert np.all(rate <= bandwidth) and np.all(rate <= v / theta + 1e-12)
    below = accumulated < theta
    assert np.all(count[below] == 0)
    print(f"fig2: {count[-1]} records by T = {ts[-1]}; A(T) = {accumulated[-1]:.2f}, "
          f"B T = {bandwidth * ts[-1]:.1f}; threshold resets: {len(resets)}; "
          "both ceilings and the sub-threshold statement hold at every step")

    fig, axes = plt.subplots(1, 3, figsize=(7.2, 2.6), layout="constrained")
    ax = axes[0]
    ax.plot(ts, v, color=TEAL, label=r"change rate $v$")
    ax.plot(ts, rate, color=BRICK, label=r"write rate $\min(v/\theta,\,B)$")
    ax.axhline(bandwidth, color=OCHRE, lw=0.9, ls="--")
    ax.text(0.4, bandwidth + 0.08, r"bandwidth $B$", color=OCHRE, fontsize=7, va="bottom")
    ax.set_ylim(0, 4.6)
    ax.set_xlabel("label of the trajectory")
    ax.set_ylabel("rate")
    ax.legend(loc="upper left")
    panel(ax, "a", "change rate and write rate")

    ax = axes[1]
    grid = np.linspace(0.0, accumulated[-1], 400)
    ceiling_time = bandwidth * np.interp(grid, accumulated, ts)
    ax.plot(grid, grid / theta, color=OCHRE, lw=1.0, label=r"ceiling $A/\theta$")
    ax.plot(grid, ceiling_time, color=GREY, lw=1.0, ls="--", label=r"ceiling $B\,T$")
    ax.step(accumulated, count, where="post", color=BRICK, lw=1.4, label="records (code layer)")
    ax.step(accumulated, n_reset, where="post", color=INK, lw=0.8, ls=(0, (4, 2)), label="threshold resets")
    ax.set_xlim(0, accumulated[-1])
    ax.set_ylim(0, 1.05 * max(ceiling_time[-1], accumulated[-1] / theta))
    ax.set_xlabel(r"Hilbert-Schmidt change $A(T)$")
    ax.set_ylabel("records written")
    ax.legend(loc="upper left", handlelength=1.6, frameon=True, facecolor="white", edgecolor="none")
    panel(ax, "b", "records and ceilings")

    ax = axes[2]
    thetas = np.geomspace(0.05, 500, 400)
    for b, color, text in ((0.6, TEAL, "$B=0.6$"), (1.6, OCHRE, "$B=1.6$"), (1e9, INK, r"$B\to\infty$")):
        n = np.floor(cumulative_trapezoid(np.minimum(v[None, :] / thetas[:, None], b), ts, axis=1, initial=0.0)[:, -1])
        ax.plot(thetas, n, color=color, drawstyle="steps-post", label=text)
        if b < 1e8:
            ax.axhline(b * ts[-1], color=color, lw=0.6, ls=":")
    ax.plot(thetas, accumulated[-1] / thetas, color=GREY, lw=0.9, ls="--", label=r"$A(T)/\theta$")
    ax.axvspan(accumulated[-1], 600, color=TEAL, alpha=0.10, lw=0)
    ax.set_xscale("log")
    ax.set_yscale("symlog", linthresh=1)
    ax.set_xlim(0.045, 600)
    ax.set_ylim(0, 150)
    ax.set_yticks([0, 1, 10, 100], ["0", "1", "10", "100"])
    ax.set_xlabel(r"threshold $\theta$")
    ax.set_ylabel(r"records by $T$")
    ax.legend(loc="upper right", ncol=1, handlelength=1.3, frameon=True, facecolor="white", edgecolor="none")
    ax.annotate(r"$A(T)<\theta$" + "\nno record", xy=(accumulated[-1] * 3, 0.2), fontsize=7,
                color=TEAL, ha="center", va="bottom")
    panel(ax, "c", "threshold at fixed horizon")
    return save(fig, "fig2_write_count")


# ------------------------------------------------------------------------- figure 3
def fig3_write_bound():
    reynolds = np.logspace(1, 8, 400)
    fig, axes = plt.subplots(1, 3, figsize=(7.2, 2.65), layout="constrained")
    ax = axes[0]
    for b, color in zip((1e0, 1e3, 1e6, 1e9, 1e12), (INK, TEAL, "#6f9a43", OCHRE, BRICK)):
        ax.plot(reynolds, reynolds ** 2.25 / b, color=color, lw=1.0,
                label="$B = 10^{%d}$" % int(round(np.log10(b))))
    x0, y0 = 2e6, 2e-6                      # slope guide: one decade in Re, 2.25 decades in time
    ax.plot([x0, x0 * 10, x0 * 10], [y0, y0, y0 * 10 ** 2.25], color=INK, lw=0.7)
    ax.text(x0 * 3.16, y0 * 0.5, "1 decade", fontsize=7, ha="center", va="top", color=INK)
    ax.text(x0 * 13, y0 * 10 ** 1.1, "$9/4$", fontsize=7, ha="left", va="center", color=INK)
    ax.set_xscale("log")
    ax.set_yscale("log")
    ax.set_xlim(1e1, 1e8)
    ax.set_ylim(1e-10, 1e19)
    ax.set_xlabel(r"Reynolds number $\mathrm{Re}$")
    ax.set_ylabel("least own time (s)")
    ax.legend(loc="upper left", handlelength=1.3, labelspacing=0.25)
    panel(ax, "a", r"least own time $\mathrm{Re}^{9/4}/B$")

    ax = axes[1]
    x = np.linspace(1, 8, 200)
    y = np.linspace(0, 12, 200)
    xx, yy = np.meshgrid(x, y)
    log_time = 2.25 * xx - yy
    levels = [-9, -6, -3, 0, 3, 6, 9, 12, 15, 18]
    cmap = mcolors.LinearSegmentedColormap.from_list("bound", ["#eef1f2", "#a9c6cb", TEAL, "#1d5964", INK])
    ax.contourf(xx, yy, log_time, levels=levels, cmap=cmap, extend="both")
    lines = ax.contour(xx, yy, log_time, levels=levels, colors=INK, linewidths=0.5)
    labels = ax.clabel(lines, levels=[0, 6, 12, 18], fmt="$10^{%d}$ s", fontsize=6.5)
    for label in labels:
        label.set_bbox(dict(facecolor="white", edgecolor="none", pad=0.7))
    ax.set_xlabel(r"$\log_{10}\mathrm{Re}$")
    ax.set_ylabel(r"$\log_{10}B$   ($B$ in cells per second)")
    ax.grid(False)
    panel(ax, "b", r"write-time contours")

    ax = axes[2]
    ax.plot(reynolds, reynolds ** 0.75, color=INK, lw=1.0, label=r"$L/\eta = \mathrm{Re}^{3/4}$, per direction")
    ax.plot(reynolds, reynolds ** 2.25, color=BRICK, lw=1.0, label=r"$N = (L/\eta)^3 = \mathrm{Re}^{9/4}$, cells")
    ax.plot([1e2, 1e3], [1e2 ** 0.75, 1e3 ** 0.75], color=INK, lw=0.7)
    ax.plot([1e3, 1e3], [1e2 ** 0.75, 1e3 ** 0.75], color=INK, lw=0.7)
    ax.text(316, 12, "$3/4$", fontsize=7, ha="center", va="center", color=INK)
    ax.plot([1e6, 1e7], [1e6 ** 2.25, 1e7 ** 2.25], color=BRICK, lw=0.7)
    ax.plot([1e7, 1e7], [1e6 ** 2.25, 1e7 ** 2.25], color=BRICK, lw=0.7)
    ax.text(2e6, 1e6 ** 2.25 * 0.18, "$9/4$", fontsize=7, ha="center", va="center", color=BRICK)
    ax.scatter([1e4], [1e9], color=BRICK, s=14, zorder=4)
    ax.annotate(r"$\mathrm{Re}=10^{4}$: $10^{9}$ cells", xy=(1e4, 1e9), xytext=(1e2, 1e11),
                fontsize=7, color=BRICK, ha="left", va="center",
                arrowprops=dict(arrowstyle="-", lw=0.6, color=BRICK, shrinkA=0, shrinkB=3))
    ax.set_xscale("log")
    ax.set_yscale("log")
    ax.set_xlim(1e1, 1e8)
    ax.set_ylim(1, 1e19)
    ax.set_xlabel(r"Reynolds number $\mathrm{Re}$")
    ax.set_ylabel("cells")
    ax.legend(loc="upper left", handlelength=1.3, labelspacing=0.25)
    panel(ax, "c", "K41 cell count")
    return save(fig, "fig3_write_bound")


# ------------------------------------------------------------------------- figure 4
def fig4_clock_theorem():
    n = 6
    rng = np.random.default_rng(4)
    x = (0.6 + rng.random((n, n))) * np.exp(1j * rng.uniform(-np.pi, np.pi, (n, n)))
    u = np.exp(1j * rng.uniform(-np.pi, np.pi, n))       # independent clock-origin shifts, one per part
    y = shift_action(u, x)
    diag0, two0, tri0 = cycle_products(x)
    diag1, two1, tri1 = cycle_products(y)
    fixed = shift_action(y[0, :], y)                      # Clocks.masterClockFix, base part 0
    fixed_ref = shift_action(x[0, :], x)
    off = ~np.eye(n, dtype=bool)
    entry_change = np.max(np.abs(np.angle(y / x))[off])
    loop_residual = max(np.max(np.abs(diag1 - diag0)), np.max(np.abs(two1 - two0)), np.max(np.abs(tri1 - tri0)))
    fix_residual = np.max(np.abs(fixed - fixed_ref))
    assert entry_change > 0.5 and loop_residual < 1e-12 and fix_residual < 1e-12
    print(f"fig4: largest phase change of an entry {entry_change:.3f} rad, "
          f"largest loop-product residual {loop_residual:.1e}, "
          f"largest entry residual after the clock fix {fix_residual:.1e}")

    cmap = mcolors.LinearSegmentedColormap.from_list("cycle", ["#2a7f8f", "#e6ebed", "#b5542a", "#e6ebed", "#2a7f8f"])
    fig, axes = plt.subplots(2, 2, figsize=(6.3, 5.9), layout="constrained")
    ticks = np.arange(n) + 0.5
    labels = [str(i + 1) for i in range(n)]
    for ax, z, letter, title in ((axes[0, 0], np.angle(x), "a", "pair data before: phase of $X_{ij}$"),
                                 (axes[0, 1], np.angle(y), "b", "after six independent clock shifts")):
        im = ax.imshow(z, cmap=cmap, vmin=-np.pi, vmax=np.pi, origin="lower", extent=(0, n, 0, n))
        ax.set_xticks(ticks)
        ax.set_yticks(ticks)
        ax.set_xticklabels(labels)
        ax.set_yticklabels(labels)
        ax.set_xlabel("part $j$")
        ax.set_ylabel("part $i$")
        ax.grid(False)
        panel(ax, letter, title)
    cbar = fig.colorbar(im, ax=axes[0, :], fraction=0.03, pad=0.02, ticks=[-np.pi, 0, np.pi])
    cbar.ax.set_yticklabels([r"$-\pi$", "$0$", r"$\pi$"])
    cbar.ax.tick_params(labelsize=7)
    cbar.set_label("phase", fontsize=7.5)
    cbar.outline.set_linewidth(0.4)

    keys = [(-np.pi, r"$-\pi$"), (0.0, "$0$"), (np.pi, r"$\pi$")]
    style = dict(s=13, color=BRICK)
    for ax in axes[1]:
        ax.plot([-np.pi, np.pi], [-np.pi, np.pi], color=GREY, lw=0.7, zorder=1)
        ax.set_xlim(-np.pi, np.pi)
        ax.set_ylim(-np.pi, np.pi)
        ax.set_xticks([k for k, _ in keys])
        ax.set_xticklabels([t for _, t in keys])
        ax.set_yticks([k for k, _ in keys])
        ax.set_yticklabels([t for _, t in keys])
        ax.set_aspect("equal")
        ax.set_xlabel("phase before the shift")
    ax = axes[1, 0]
    ax.set_ylabel("phase after the shift")
    h_entry = ax.scatter(np.angle(x)[off], np.angle(y)[off], zorder=4, label="entries $X_{ij}$, $i\\neq j$", **style)
    h_tri = ax.scatter(np.angle(tri0), np.angle(tri1), s=7, color=TEAL, zorder=2,
                       label="triangles $X_{ij}X_{jk}X_{ki}$")
    h_two = ax.scatter(np.angle(two0), np.angle(two1), s=16, color=OCHRE, marker="s", zorder=3,
                       label="2-cycles $X_{ij}X_{ji}$")
    h_diag = ax.scatter(np.angle(diag0), np.angle(diag1), s=24, color=INK, marker="D", zorder=5,
                        label="diagonal $X_{ii}$")
    del style
    panel(ax, "c", "entries move; loop products do not")

    ax = axes[1, 1]
    ax.set_ylabel("phase after shift and clock fix")
    h_moved = ax.scatter(np.angle(x)[off], np.angle(y)[off], s=13, color=BRICK, alpha=0.3, zorder=2,
                         label="entries, shifted (faded)")
    h_fixed = ax.scatter(np.angle(fixed_ref)[off], np.angle(fixed)[off], s=26, facecolor="none",
                         edgecolor=INK, linewidth=0.7, zorder=4, label="the same entries after the clock fix")
    panel(ax, "d", "entries in the chosen clock convention")
    fig.legend([h_entry, h_tri, h_two, h_diag, h_fixed],
               [h.get_label() for h in (h_entry, h_tri, h_two, h_diag, h_fixed)],
               loc="outside lower center", ncol=3, columnspacing=1.2, handlelength=1.2)
    del h_moved
    return save(fig, "fig4_clock_theorem")


# ------------------------------------------------------------------------- figure 5
def fig5_no_central_clock():
    x0 = 1.0
    def boost(v, event):
        t, x = event
        return np.array([t - v * x, x - v * t]) / np.sqrt(1 - v * v)

    apex = (0.0, 0.8 * x0)
    c = 0.8 * x0
    velocities = np.linspace(-0.9, 0.9, 721)
    orbit = np.array([boost(v, apex) for v in velocities])
    residual = np.max(np.abs(-orbit[:, 0] ** 2 + orbit[:, 1] ** 2 - c * c))
    at_three_fifths = np.array([boost(0.6, apex), boost(-0.6, apex)])
    assert residual < 1e-12 and np.allclose(at_three_fifths, [(-0.6 * x0, x0), (0.6 * x0, x0)], atol=1e-12)
    print(f"fig5: the boost orbit through (0, 4x0/5) meets x = x0 at t = -3x0/5 and +3x0/5 exactly; "
          f"largest residual of -t^2 + x^2 along the orbit {residual:.1e}")

    fig, axes = plt.subplots(1, 2, figsize=(7.0, 3.1), layout="constrained",
                             gridspec_kw=dict(width_ratios=[1.05, 1.0]))
    ax = axes[0]
    s = np.linspace(-2.0, 2.0, 400)
    for frac in (0.2, 0.4, 0.6, 0.8, 0.93, 0.985):
        cc = frac * x0
        for sign in (-1, 1):
            ax.plot(sign * cc * np.cosh(s), cc * np.sinh(s), color=GREY, lw=0.5, zorder=1)
    for sign in (-1, 1):
        ax.plot(s, sign * s, color=GREY, lw=0.5, zorder=1)
    ax.plot(c * np.cosh(s), c * np.sinh(s), color=BRICK, lw=1.3, zorder=3)
    ax.axvline(x0, color=INK, lw=0.8, ls="--", zorder=2)
    ax.scatter([apex[1], x0, x0], [apex[0], -0.6 * x0, 0.6 * x0], color=INK, s=20, zorder=5)
    ax.annotate("$(0,\\;4x_0/5)$", xy=apex[::-1], xytext=(-0.2, 0.22), fontsize=7.5, ha="left", va="center",
                arrowprops=dict(arrowstyle="-", lw=0.6, color=INK, shrinkA=0, shrinkB=3))
    ax.annotate("$(-3x_0/5,\\;x_0)$", xy=(x0, -0.6 * x0), xytext=(0.28, -0.92), fontsize=7.5,
                ha="left", va="top", arrowprops=dict(arrowstyle="-", lw=0.6, color=INK, shrinkA=0, shrinkB=3))
    ax.annotate("$(3x_0/5,\\;x_0)$", xy=(x0, 0.6 * x0), xytext=(0.28, 0.92), fontsize=7.5,
                ha="left", va="bottom", arrowprops=dict(arrowstyle="-", lw=0.6, color=INK, shrinkA=0, shrinkB=3))
    ax.text(x0 + 0.06, -1.5, "$x = x_0$", fontsize=7.5, color=INK, ha="left", va="bottom")
    ax.set_xlim(-1.9, 1.9)
    ax.set_ylim(-1.6, 1.6)
    ax.set_aspect("equal")
    ax.set_xlabel("$x$")
    ax.set_ylabel("$t$")
    ax.set_xticks([-1, 0, 1])
    ax.set_yticks([-1, 0, 1])
    panel(ax, "a", "one boost orbit meets $x=x_0$ twice")

    ax = axes[1]
    ax.plot(velocities, orbit[:, 0], color=TEAL, lw=1.1, label=r"$t'$")
    ax.plot(velocities, orbit[:, 1], color=BRICK, lw=1.1, label=r"$x'$")
    ax.axvline(0.6, color=GREY, lw=0.6, ls=":")
    ax.axvline(-0.6, color=GREY, lw=0.6, ls=":")
    ax.scatter([0.6, -0.6], [x0, x0], color=INK, s=18, zorder=5)
    ax.scatter([0.6, -0.6], [-0.6 * x0, 0.6 * x0], color=INK, s=18, zorder=5)
    ax.text(0.0, x0 + 0.09, r"$x' = x_0$ at $v = \pm 3/5$", fontsize=7.5, ha="center", va="bottom", color=INK)
    ax.text(0.0, -1.0, r"$t' = \mp\,3x_0/5$", fontsize=7.5, ha="center", va="top", color=INK)
    ax.set_xlim(-0.95, 0.95)
    ax.set_ylim(-1.2, 1.45)
    ax.set_xlabel(r"boost velocity $v$")
    ax.set_ylabel("coordinates of the boosted event")
    ax.legend(loc="lower left", handlelength=1.3)
    panel(ax, "b", r"where $v = \pm 3/5$ sends $(0,\;4x_0/5)$")
    return save(fig, "fig5_no_central_clock")


# ------------------------------------------------------------------------- figure 6
def fig6_saturation():
    theta, bandwidth = 1.0, 1.0            # units: one threshold, so that B*theta = 1
    v = np.logspace(-2, 2, 600)
    rate = np.minimum(v / theta, bandwidth)
    ratio = rate / v
    upstream = (v - theta * rate) / v
    assert np.allclose(rate[v <= bandwidth * theta], v[v <= bandwidth * theta] / theta)
    assert np.allclose(rate[v >= bandwidth * theta], bandwidth)
    assert abs(ratio[-1] - bandwidth / v[-1]) < 1e-15 and abs(upstream[-1] - (1 - theta * bandwidth / v[-1])) < 1e-15
    print(f"fig6: at v = {v[-1]:.0f}, rate = {rate[-1]:.3f} (= B), dilation ratio {ratio[-1]:.2e} = B/v, "
          f"upstream fraction {upstream[-1]:.6f}")

    fig, axes = plt.subplots(1, 3, figsize=(7.2, 2.6), layout="constrained")
    ax = axes[0]
    ax.plot(v, v / theta, color=GREY, lw=0.8, ls="--", label=r"$v/\theta$")
    ax.axhline(bandwidth, color=OCHRE, lw=0.8, ls="--", label="$B$")
    ax.plot(v, rate, color=BRICK, lw=1.4, label=r"$\min(v/\theta,\,B)$")
    ax.axvline(bandwidth * theta, color=INK, lw=0.6, ls=":")
    ax.text(bandwidth * theta * 1.15, 0.07, "$v = B\\theta$", fontsize=7, color=INK, ha="left", va="bottom")
    ax.set_xscale("log")
    ax.set_yscale("log")
    ax.set_ylim(0.03, 60)
    ax.set_xlabel(r"change rate $v$ (units of $\theta$)")
    ax.set_ylabel("write rate")
    ax.legend(loc="upper left", handlelength=1.5)
    panel(ax, "a", "registered-time rate")

    ax = axes[1]
    ax.plot(v, np.full_like(v, 1 / theta), color=GREY, lw=0.8, ls="--", label=r"$1/\theta$")
    ax.plot(v, bandwidth / v, color=OCHRE, lw=0.8, ls="--", label="$B/v$")
    ax.plot(v, ratio, color=INK, lw=1.4, label=r"rate$/v$")
    ax.set_xscale("log")
    ax.set_yscale("log")
    ax.set_ylim(3e-3, 3)
    ax.set_xlabel(r"change rate $v$ (units of $\theta$)")
    ax.set_ylabel("registered time per unit change")
    ax.legend(loc="lower left", handlelength=1.5)
    panel(ax, "b", "dilation ratio")

    ax = axes[2]
    ax.plot(v, upstream, color=TEAL, lw=1.4)
    ax.axhline(1.0, color=GREY, lw=0.8, ls="--")
    ax.set_xscale("log")
    ax.set_ylim(0, 1.1)
    ax.set_yticks([0, 0.5, 1])
    ax.set_xlabel(r"change rate $v$ (units of $\theta$)")
    ax.set_ylabel(r"$(v - \theta\,\mathrm{rate})/v$")
    ax.text(0.011, 1.02, "tends to 1", fontsize=7.5, color=GREY, ha="left", va="bottom")
    panel(ax, "c", "upstream fraction")
    return save(fig, "fig6_saturation")


# ------------------------------------------------------------------------- animations
def finish(anim, fig, update, stem, frames):
    """Save a GIF (kept under 8 MB), an MP4 when ffmpeg is present, and still frames for inspection."""
    gif = os.path.join(ANIM, stem + ".gif")
    anim.save(gif, writer=PillowWriter(fps=15))
    size = os.path.getsize(gif)
    print(f"wrote figures/anim/{stem}.gif ({size / 1e6:.2f} MB)")
    if size >= 8_000_000:
        print(f"  [layout] {stem}: GIF exceeds 8 MB")
    if FFMpegWriter.isAvailable():
        mp4 = os.path.join(ANIM, stem + ".mp4")
        anim.save(mp4, writer=FFMpegWriter(fps=30, bitrate=2400, extra_args=["-pix_fmt", "yuv420p"]))
        print(f"wrote figures/anim/{stem}.mp4 ({os.path.getsize(mp4) / 1e6:.2f} MB)")
    else:
        print("ffmpeg not found: no MP4 written")
    last = len(frames) - 1
    update(frames[-1])
    problems = audit(fig, stem)
    for k in sorted({0, last // 4, last // 2, 3 * last // 4, last}):
        update(frames[k])
        fig.savefig(os.path.join(ANIM, f"{stem}_frame_{k:03d}.png"), dpi=110)
    plt.close(fig)
    return problems


def anim1_threshold_counter():
    d, theta, bandwidth, n_frames = 16, 1.0, 4.0, 150
    rng = np.random.default_rng(9)
    h = gue_hermitian(d, rng)
    psi = np.zeros(d, dtype=complex)
    psi[5] = 1.0
    rho0 = np.outer(psi, np.conj(psi))
    ts = np.linspace(0.0, 12.0, 1501)
    h = h / hs_speed(h, evolve(h, rho0, ts)).mean()
    rho = evolve(h, rho0, ts)
    v = hs_speed(h, rho)
    _, work, count = code_layer(ts, v, theta, bandwidth)
    distance = distance_since_write(rho, count)
    writes = np.flatnonzero(np.diff(count) > 0) + 1
    mask = np.arange(len(ts))
    fig, axes = plt.subplots(1, 3, figsize=(7.0, 2.5), dpi=72)
    fig.subplots_adjust(left=0.065, right=0.988, top=0.84, bottom=0.2, wspace=0.42)
    ax = axes[0]
    ax.plot(range(d), np.diag(rho[0]).real, "o-", color=TEAL, ms=2.5, lw=0.8)
    pops, = ax.plot([], [], "o-", color=INK, ms=2.5, lw=0.8)
    ax.set_xlim(-0.7, d - 0.3)
    ax.set_ylim(0, 1.02)
    ax.set_xticks([0, 5, 10, 15])
    ax.set_xlabel("basis state")
    ax.set_ylabel("population")
    ax.set_title("state: 16 populations, continuous", loc="left", fontsize=8)
    ax = axes[1]
    ax.axhline(theta, color=BRICK, lw=0.8)
    ax.text(ts[-1], theta * 1.05, r"$\theta$", color=BRICK, ha="right", va="bottom")
    change, = ax.plot([], [], color=TEAL, lw=0.9)
    cursor1 = ax.axvline(0, color=GREY, lw=0.6)
    ax.set_xlim(0, ts[-1])
    ax.set_ylim(0, 1.5)
    ax.set_xlabel("label of the trajectory")
    ax.set_ylabel(r"$\|\rho-\rho_{n}\|_{\rm HS}$")
    ax.set_title("change since the last write", loc="left", fontsize=8)
    ax = axes[2]
    work_line, = ax.plot(ts, np.full_like(ts, np.nan), color=INK, lw=0.8)
    count_line, = ax.plot(ts, np.full_like(ts, np.nan), color=BRICK, lw=1.3, drawstyle="steps-post")
    for w in writes:
        ax.plot([ts[w], ts[w]], [0.93, 1.0], transform=ax.get_xaxis_transform(), color=BRICK, lw=1.2,
                solid_capstyle="butt")
    cursor2 = ax.axvline(0, color=GREY, lw=0.6)
    counter = ax.text(0.97, 0.95, "", transform=ax.transAxes, ha="right", va="top", fontsize=11, color=BRICK)
    ax.set_xlim(0, ts[-1])
    ax.set_ylim(0, 14)
    ax.set_xlabel("label of the trajectory")
    ax.set_ylabel("records")
    ax.set_title("work and write count", loc="left", fontsize=8)
    frames = np.unique(np.rint(np.linspace(0, len(ts) - 1, n_frames)).astype(int))

    def update(k):
        cursor1.set_xdata([ts[k], ts[k]])
        cursor2.set_xdata([ts[k], ts[k]])
        pops.set_data(np.arange(d), np.diag(rho[k]).real)
        change.set_data(ts[:k + 1], distance[:k + 1])
        work_line.set_data(ts, np.where(mask <= k, work, np.nan))
        count_line.set_data(ts, np.where(mask <= k, count, np.nan))
        counter.set_text(f"{count[k]}")
        return cursor1, cursor2, pops, change, work_line, count_line, counter

    mov = animation.FuncAnimation(fig, update, frames=frames, interval=67, blit=False, cache_frame_data=False)
    print(f"anim1: {len(writes)} writes at threshold crossings; work <= B t holds: "
          f"{bool(np.all(work <= bandwidth * ts + 1e-9))}")
    return finish(mov, fig, update, "anim1_threshold_counter", frames)


def anim2_independent_clocks():
    n, n_frames = 6, 140
    rng = np.random.default_rng(4)
    x = (0.6 + rng.random((n, n))) * np.exp(1j * rng.uniform(-np.pi, np.pi, (n, n)))
    ts = np.arange(n_frames) * 0.25
    frequencies = np.array([1.0, 1.6, 2.3, 2.9, 3.7, 4.4]) / 16.0          # cycles per unit label
    pairs = [(0, 1), (0, 5), (2, 3), (4, 5)]
    loops = [("triangle", (0, 1, 2)), ("triangle", (1, 3, 5)), ("triangle", (2, 4, 5)),
             ("2-cycle", (0, 3)), ("2-cycle", (1, 4))]

    def product(kind, inds, z):
        if kind == "triangle":
            i, j, k = inds
            return z[i, j] * z[j, k] * z[k, i]
        i, j = inds
        return z[i, j] * z[j, i]

    fig, axes = plt.subplots(1, 3, figsize=(7.0, 2.5), dpi=72)
    fig.subplots_adjust(left=0.03, right=0.97, top=0.85, bottom=0.29, wspace=0.38)
    cmap = mcolors.LinearSegmentedColormap.from_list("cycle", ["#2a7f8f", "#e6ebed", "#b5542a", "#e6ebed", "#2a7f8f"])
    ax = axes[0]
    im = ax.imshow(np.angle(x), cmap=cmap, vmin=-np.pi, vmax=np.pi, origin="lower", extent=(0, n, 0, n))
    ax.set_xticks([])
    ax.set_yticks([])
    ax.grid(False)
    ax.set_title("phase of $X_{ij}$", loc="left", fontsize=8)
    ax = axes[1]
    entry_lines = []
    for (i, j), color in zip(pairs, (TEAL, BRICK, OCHRE, INK)):
        phase = np.angle(x[i, j]) + 2 * np.pi * (frequencies[i] - frequencies[j]) * ts
        entry_lines += ax.plot(ts, np.where(ts <= ts[0], phase, np.nan), color=color, lw=0.9,
                               label=f"$X_{{{i + 1}{j + 1}}}$")
    ax.set_xlim(0, ts[-1])
    ax.set_ylim(-np.pi, np.pi)
    ax.set_yticks([-np.pi, 0, np.pi])
    ax.set_yticklabels([r"$-\pi$", "$0$", r"$\pi$"])
    ax.set_xlabel("label")
    ax.set_ylabel("phase")
    ax.legend(loc="upper center", bbox_to_anchor=(0.5, -0.31), ncol=4, handlelength=0.8,
              columnspacing=0.55, fontsize=6.5)
    ax.set_title("entries drift", loc="left", fontsize=8)
    ax = axes[2]
    loop_lines = []
    for kind, inds in loops:
        value = product(kind, inds, x)
        color = TEAL if kind == "triangle" else OCHRE
        loop_lines += ax.plot(ts, np.where(ts <= ts[0], np.angle(value), np.nan), color=color, lw=0.9)
    for kind, inds in loops:
        ax.plot(ts[-1], np.angle(product(kind, inds, x)), "o", ms=3,
                color=TEAL if kind == "triangle" else OCHRE)
    ax.set_xlim(0, ts[-1])
    ax.set_ylim(-np.pi, np.pi)
    ax.set_yticks([-np.pi, 0, np.pi])
    ax.set_yticklabels([r"$-\pi$", "$0$", r"$\pi$"])
    ax.set_xlabel("label")
    ax.set_ylabel("phase")
    ax.set_title("loop products stay", loc="left", fontsize=8)
    residual = ax.text(0.5, -0.31, "", transform=ax.transAxes, ha="center", va="top", fontsize=6.5, color=INK)

    entry_phases = []
    for i, j in pairs:
        phase = np.angle(x[i, j] * np.exp(2j * np.pi * (frequencies[i] - frequencies[j]) * ts))
        phase[np.r_[False, np.abs(np.diff(phase)) > np.pi]] = np.nan
        entry_phases.append(phase)

    def update(k):
        phase = 2 * np.pi * frequencies * ts[k]
        u = np.exp(1j * phase)
        y = shift_action(u, x)
        im.set_array(np.angle(y))
        worst = 0.0
        for line, (kind, inds) in zip(loop_lines, loops):
            value = product(kind, inds, y)
            worst = max(worst, abs(value - product(kind, inds, x)))
            line.set_data(ts[:k + 1], np.angle(value) * np.ones(k + 1))
        for line, phase in zip(entry_lines, entry_phases):
            line.set_data(ts[:k + 1], phase[:k + 1])
        residual.set_text(f"max. loop error: {worst:.1e}")
        return (im, residual, *loop_lines, *entry_lines)

    y_end = shift_action(np.exp(1j * 2 * np.pi * frequencies * ts[-1]), x)
    d0, c0, t0 = cycle_products(x)
    d1, c1, t1 = cycle_products(y_end)
    err = max(np.max(np.abs(d1 - d0)), np.max(np.abs(c1 - c0)), np.max(np.abs(t1 - t0)))
    moved = np.max(np.abs(np.angle(y_end / x)[~np.eye(n, dtype=bool)]))
    assert err < 1e-12 and moved > 0.5
    print(f"anim2: entries change phase by up to {moved:.2f} rad; loop products change by at most {err:.1e}")
    mov = animation.FuncAnimation(fig, update, frames=np.arange(n_frames), interval=67, blit=False,
                                  cache_frame_data=False)
    return finish(mov, fig, update, "anim2_independent_clocks", np.arange(n_frames))


def main():
    os.makedirs(ANIM, exist_ok=True)
    problems = 0
    for make in (fig1_silent_change, fig2_write_count, fig3_write_bound, fig4_clock_theorem,
                 fig5_no_central_clock, fig6_saturation, anim1_threshold_counter, anim2_independent_clocks):
        problems += make()
    print("layout problems reported:", problems)
    return 1 if problems else 0


if __name__ == "__main__":
    raise SystemExit(main())
