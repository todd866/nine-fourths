#!/usr/bin/env python3
"""
Figures and animations for turbulence-ninefourths/entanglement/entanglement.tex.

    .venv/bin/python make_figures.py            # everything
    .venv/bin/python make_figures.py --only rank_vs_ghz,separating_test
    .venv/bin/python make_figures.py --N 128    # Zeitlin run at a larger matrix size

Every panel is computed from the formulas that the paper states:
  fig_rank_vs_ghz        cut n^2, Strassen recursion 7^k, border rank >= 2n^2-1,
                         GHZ cost ceil(log2 rank) against 2k cut qubits
  fig_cell_count         Whole.k41Cutoff, Whole.retainedCount, 6(3K+1)^3, hbar = 2 pi / N
  fig_separating_test    Whole.separatingTest on computed slice triples
  fig_zeitlin_snapshot   Zeitlin su(N) torus model of Unification/Quantum/Dynamics.lean,
                         isospectral midpoint against explicit RK4
  zeitlin_vorticity      the same run as an animation
  triangle_closing       the straight path D_4 -> T_2 in tensor space

The TikZ figure (the EPR triangle for T_2) is drawn in the .tex file itself.
"""
from __future__ import annotations

import argparse
import math
import os
import shutil
import subprocess
import sys
import tempfile
import traceback

import numpy as np
import matplotlib
from scipy.linalg import det

matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402
from matplotlib.colors import LinearSegmentedColormap  # noqa: E402
from PIL import Image  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
FIG = os.path.join(HERE, "figures")

INK = "#1f2a30"
TEAL = "#2a7f7f"
AMBER = "#c8792b"
SLATE = "#5b6b78"
GREY = "#9aa5ad"
PAPER = "#f7f5f0"

VORT = LinearSegmentedColormap.from_list(
    "vort", ["#16324f", "#3a6ea5", "#c9d6de", "#f6f2ea", "#e6c3a1", "#c2603a", "#7a1f14"]
)
EPS = float(np.finfo(float).eps)


def log(msg: str) -> None:
    print(f"[make_figures] {msg}", flush=True)


def style() -> None:
    plt.rcParams.update(
        {
            "font.family": "serif",
            "font.serif": ["DejaVu Serif"],
            "mathtext.fontset": "dejavuserif",
            "font.size": 8.5,
            "axes.titlesize": 9,
            "axes.labelsize": 8.5,
            "xtick.labelsize": 7.5,
            "ytick.labelsize": 7.5,
            "legend.fontsize": 7.2,
            "axes.linewidth": 0.6,
            "axes.edgecolor": INK,
            "axes.labelcolor": INK,
            "xtick.color": INK,
            "ytick.color": INK,
            "text.color": INK,
            "axes.spines.top": False,
            "axes.spines.right": False,
            "legend.frameon": False,
            "figure.dpi": 110,
            "savefig.dpi": 220,
            "pdf.fonttype": 42,
            "ps.fonttype": 42,
            "lines.linewidth": 1.2,
        }
    )


def save(fig, name: str) -> None:
    for ext in ("pdf", "png"):
        fig.savefig(os.path.join(FIG, f"{name}.{ext}"), bbox_inches="tight", pad_inches=0.03)
    plt.close(fig)
    log(f"wrote figures/{name}.pdf and .png")


def log_ticks(axis, ticks) -> None:
    """Major ticks as powers of ten, no minor tick labels."""
    axis.set_ticks(list(ticks))
    axis.set_ticks([], minor=True)
    axis.set_ticklabels([f"$10^{{{int(round(math.log10(t)))}}}$" for t in ticks])


# ----------------------------------------------------------------------------------------
# Figure: tensor rank against GHZ restriction
# ----------------------------------------------------------------------------------------
def fig_rank_vs_ghz() -> None:
    k = np.arange(1, 11)
    n = 2.0 ** k
    cut = n ** 2
    naive = n ** 3
    strassen = 7.0 ** k
    lower = 2 * cut - 1

    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(7.2, 3.0), gridspec_kw={"width_ratios": [1.12, 1.0], "wspace": 0.32}
    )

    ax1.fill_between(n, lower, strassen, color=TEAL, alpha=0.10, lw=0)
    ax1.loglog(n, naive, color=GREY, ls=":", label=r"naive $n^{3}$")
    ax1.loglog(n, strassen, color=TEAL, marker="o", ms=3.5, label=r"Strassen recursion $7^{k}$")
    ax1.loglog(n, lower, color=AMBER, ls="--", label=r"border rank $\geq 2n^{2}-1$")
    ax1.loglog(n, cut, color=SLATE, label=r"each single cut $n^{2}$")
    ax1.loglog([2.0], [7.0], marker="D", color=INK, ms=4.5, ls="none", label=r"$n=2$: rank $7$, exact")
    ax1.set_xlim(1.7, 1600)
    ax1.set_ylim(2.5, 3e9)
    log_ticks(ax1.xaxis, [2, 8, 32, 128, 512])
    log_ticks(ax1.yaxis, [1e0, 1e2, 1e4, 1e6, 1e8])
    ax1.set_xlabel(r"matrix side $n=2^{k}$")
    ax1.set_ylabel("separated products")
    ax1.set_title(r"(a) rank of $T_n$ against its cuts", loc="left")
    ax1.legend(loc="lower right")

    g_up = np.ceil(k * math.log2(7.0))
    g_lo = np.ceil(np.log2(2.0 * 4.0 ** k - 1.0))
    ax2.axhline(1.0, color=SLATE, lw=0.8)
    ax2.axhline(1.125, color=INK, lw=0.8, ls=(0, (5, 3)))
    ax2.axhline(math.log2(7.0) / 2, color=TEAL, lw=0.6, ls=(0, (2, 2)))
    ax2.plot(k, g_up / (2 * k), color=TEAL, marker="o", ms=3.5, label=r"upper: $\lceil k\log_2 7\rceil$")
    ax2.plot(k, g_lo / (2 * k), color=AMBER, ls="--", marker="s", ms=3, label=r"lower: $\lceil\log_2(2n^2-1)\rceil$")
    ax2.text(6.3, 1.15, r"$\omega/2=9/8$  if $\omega=9/4$", fontsize=7.2, va="bottom")
    ax2.text(10.4, math.log2(7.0) / 2 + 0.015, r"$\frac{1}{2}\log_2 7$", fontsize=7.5, va="bottom", color=TEAL)
    ax2.text(10.4, 1.015, "cut", fontsize=7.5, va="bottom", color=SLATE)
    ax2.set_xlim(0.5, 12.6)
    ax2.set_ylim(0.88, 1.80)
    ax2.set_xticks(range(1, 11))
    ax2.set_yticks([1.0, 1.1, 1.2, 1.3, 1.4, 1.5])
    ax2.set_xlabel(r"$k$  (side $n=2^{k}$: $k$ qubit EPR triangles)")
    ax2.set_ylabel("GHZ cost / cut, in qubits")
    ax2.set_title(r"(b) qubit GHZ states needed, per cut qubit", loc="left")
    ax2.legend(loc="upper left")

    save(fig, "fig_rank_vs_ghz")


# ----------------------------------------------------------------------------------------
# Figure: the K41 record and the triangle of side Re
# ----------------------------------------------------------------------------------------
def k41_cutoff(c: float, R: np.ndarray) -> np.ndarray:
    """Whole.k41Cutoff c R = floor (c * R^(3/4))."""
    return np.floor(c * np.power(R, 0.75)).astype(np.int64)


def retained_count(K: np.ndarray) -> np.ndarray:
    """Whole.retainedCount K = (2*((K-1)/4)+1) * (2*(K/2)+1) * (2*(K/2)) with natural subtraction."""
    Km1 = np.maximum(K - 1, 0)
    return (2 * (Km1 // 4) + 1) * (2 * (K // 2) + 1) * (2 * (K // 2))


def vertex_upper(K: np.ndarray) -> np.ndarray:
    """Upper channel count of Whole.record_finite_bounds: 6 (3K+1)^3."""
    return 6 * (3 * K + 1) ** 3


def fig_cell_count() -> None:
    Re = np.logspace(3.0, 9.0, 721)
    cells = Re ** 2.25
    K = k41_cutoff(1.0, Re).astype(object)  # Exact integers beyond int64 at high Re.
    lower = retained_count(K).astype(float)
    upper = vertex_upper(K).astype(float)
    assert np.all((0 < lower) & (lower <= upper))

    fig, (a, b, c) = plt.subplots(1, 3, figsize=(7.2, 2.55), gridspec_kw={"wspace": 0.42})

    a.loglog(Re, cells, color=INK, lw=0.8, label=r"$\mathrm{Re}^{9/4}$")
    a.loglog(Re, Re ** 2, color=SLATE, ls="--", label=r"$\mathrm{Re}^{2}$ (a single cut)")
    a.loglog(Re, Re ** 3, color=GREY, ls=":", label=r"$\mathrm{Re}^{3}$")
    a.loglog(Re, upper, color=TEAL, lw=1.5, label=r"$6(3K+1)^3$ upper")
    a.loglog(Re, lower, color=AMBER, lw=1.5, label=r"$\mathrm{retained}(K)$ lower")
    a.set_xlim(1e3, 1e9)
    a.set_ylim(1e5, 1e24)
    log_ticks(a.xaxis, [1e3, 1e5, 1e7, 1e9])
    log_ticks(a.yaxis, [1e6, 1e10, 1e14, 1e18, 1e22])
    a.set_xlabel(r"Reynolds number $\mathrm{Re}$")
    a.set_ylabel("separated products")
    a.set_title(r"(a) cells against $\mathrm{Re}$", loc="left")
    a.legend(loc="upper left", fontsize=6.6, facecolor="white", frameon=True, framealpha=0.94, edgecolor="none")

    b.semilogx(Re, upper / cells, color=TEAL, lw=1.5, label="upper bound")
    b.semilogx(Re, lower / cells, color=AMBER, lw=1.5, label="lower bound")
    b.axhline(162.0, color=TEAL, lw=0.6, ls=(0, (4, 3)))
    b.axhline(0.5, color=AMBER, lw=0.6, ls=(0, (4, 3)))
    b.text(1.3e3, 162.0, "162", color=TEAL, fontsize=7.2, va="bottom")
    b.text(1.3e3, 0.5, "1/2", color=AMBER, fontsize=7.2, va="bottom")
    b.set_xlim(1e3, 1e9)
    b.set_ylim(0.0, 210.0)
    log_ticks(b.xaxis, [1e3, 1e5, 1e7, 1e9])
    b.set_yticks([0, 50, 100, 150, 200])
    b.set_xlabel(r"$\mathrm{Re}$")
    b.set_ylabel(r"bound $/\,\mathrm{Re}^{9/4}$")
    b.set_title(r"(b) ratio to $\mathrm{Re}^{9/4}$", loc="left")
    b.legend(loc="center right")

    for w, col, ls, lab in ((2.0, SLATE, ":", r"$\omega=2$"), (2.25, INK, "-", r"$\omega=9/4$"), (3.0, GREY, "--", r"$\omega=3$")):
        c.loglog(Re, 2 * math.pi / Re ** (2.25 / w), color=col, ls=ls, label=lab)
    c.set_xlim(1e3, 1e9)
    c.set_ylim(1e-11, 1e1)
    log_ticks(c.xaxis, [1e3, 1e5, 1e7, 1e9])
    log_ticks(c.yaxis, [1e0, 1e-4, 1e-8])
    c.set_xlabel(r"$\mathrm{Re}$")
    c.set_ylabel(r"$\hbar_N$ at the record side $N(\mathrm{Re})$")
    c.set_title(r"(c) deformation, slope $-(9/4)/\omega$", loc="left")
    c.legend(loc="lower left")

    save(fig, "fig_cell_count")


# ----------------------------------------------------------------------------------------
# Figure: separating-test magnitude, wholes against cuts
# ----------------------------------------------------------------------------------------
def left_mul(X: np.ndarray) -> np.ndarray:
    """Whole.leftMulMatrix X in the basis of matrix units (i, j) -> i*d + j."""
    d = X.shape[0]
    L = np.zeros((d * d, d * d))
    for i in range(d):
        for j in range(d):
            for c in range(d):
                L[i * d + j, c * d + j] = X[i, c]
    return L


def adjugate(M: np.ndarray) -> np.ndarray:
    """Classical adjugate, with cofactors for singular slices."""
    n = M.shape[0]
    determinant = det(M)
    if determinant != 0:
        return determinant * np.linalg.solve(M, np.eye(n))
    A = np.zeros_like(M)
    for i in range(n):
        for j in range(n):
            minor = np.delete(np.delete(M, j, axis=0), i, axis=1)
            A[i, j] = (-1.0) ** (i + j) * det(minor)
    return A


def separating_test(M0, M1, M2):
    """Whole.separatingTest M0 M1 M2 = M1 adj(M0) M2 - M2 adj(M0) M1, and the relative size."""
    A = adjugate(M0)
    P = M1 @ A @ M2
    Q = M2 @ A @ M1
    S = P - Q
    scale = np.linalg.norm(P)
    rel = np.linalg.norm(S) / scale if scale > 0 else 0.0
    return S, rel


def unitary(n: int, rng: np.random.Generator) -> np.ndarray:
    z = rng.standard_normal((n, n)) + 1j * rng.standard_normal((n, n))
    q, r = np.linalg.qr(z)
    return q * (np.diag(r) / np.abs(np.diag(r)))


def whole_slices(n: int):
    E12 = np.zeros((n, n))
    E12[0, 1] = 1.0
    E21 = np.zeros((n, n))
    E21[1, 0] = 1.0
    return left_mul(np.eye(n)), left_mul(E12), left_mul(E21)


def block_diag(*blocks) -> np.ndarray:
    n = sum(b.shape[0] for b in blocks)
    out = np.zeros((n, n), dtype=float)
    o = 0
    for b in blocks:
        m = b.shape[0]
        out[o : o + m, o : o + m] = b
        o += m
    return out


def fig_separating_test() -> None:
    rng = np.random.default_rng(20261203)

    # (a) the 2 x 2 witness
    S, _ = separating_test(*whole_slices(2))
    fig = plt.figure(figsize=(7.2, 2.75))
    gs = fig.add_gridspec(1, 3, width_ratios=[0.76, 1.18, 1.1], wspace=0.62)
    ax_a = fig.add_subplot(gs[0, 0])
    ax_a.imshow(S, cmap=LinearSegmentedColormap.from_list("s", [TEAL, PAPER, AMBER]), vmin=-1, vmax=1)
    for i in range(4):
        for j in range(4):
            if S[i, j] != 0:
                ax_a.text(j, i, f"{S[i, j]:+.0f}", ha="center", va="center", fontsize=7.5, color=INK)
    ax_a.set_xticks(range(4))
    ax_a.set_yticks(range(4))
    ax_a.set_xticklabels([r"$11$", r"$12$", r"$21$", r"$22$"], fontsize=6.5)
    ax_a.set_yticklabels([r"$11$", r"$12$", r"$21$", r"$22$"], fontsize=6.5)
    ax_a.set_title(r"(a) $S$ on the $T_2$ slices", loc="left")
    ax_a.set_xlabel(r"$(E_{11},E_{11})$ entry is $1$", fontsize=7)

    # (b) relative magnitude by system
    ax_b = fig.add_subplot(gs[0, 1])
    bank_c = np.array([4, 9, 16, 25, 36, 49, 64])
    bank, noisy = [], []
    for c in bank_c:
        U, V = unitary(c, rng), unitary(c, rng)
        D = [np.diag(1.0 + rng.random(c)) for _ in range(3)]
        M = [U @ d @ V for d in D]
        _, r = separating_test(*M)
        bank.append(r)
        Mn = [m + 1e-8 * rng.standard_normal(m.shape) for m in M]
        _, rn = separating_test(*Mn)
        noisy.append(rn)
    ns = np.arange(2, 9)
    whole = [separating_test(*whole_slices(n))[1] for n in ns]
    ms = np.array([0, 4, 16, 36, 64, 144])
    admix = []
    for m in ms:
        # The added channels occur in the base slice but not in the two probe slices.
        base, probe1, probe2 = whole_slices(2)
        M0 = block_diag(base, np.diag(1.0 + rng.random(m)))
        M1 = block_diag(probe1, np.zeros((m, m)))
        M2 = block_diag(probe2, np.zeros((m, m)))
        admix.append(separating_test(M0, M1, M2)[1])
    assert np.allclose(whole, math.sqrt(2.0)) and np.allclose(admix, math.sqrt(2.0))

    floor = 1e-17
    ax_b.axhline(EPS, color=GREY, lw=0.7, ls=":")
    ax_b.text(330, EPS * 8, r"machine $\varepsilon$", fontsize=6.8, color=SLATE, ha="right")
    ax_b.scatter(bank_c, np.maximum(bank, floor), marker="o", s=18, color=SLATE, label="bank of $c$ channels $U D_k V$")
    ax_b.scatter(bank_c, noisy, marker="v", s=18, color=GREY, label=r"bank $+\,10^{-8}$ noise")
    ax_b.scatter(ns ** 2, whole, marker="D", s=18, color=TEAL, label=r"$T_n$ slices, $n=2,\dots,8$")
    ax_b.scatter(4 + ms, admix, marker="s", s=18, facecolors="none", edgecolors=AMBER, label=r"$T_2\oplus D_m$ slices")
    ax_b.set_xscale("log")
    ax_b.set_yscale("log")
    ax_b.set_xlim(3.0, 420.0)
    ax_b.set_ylim(floor, 30.0)
    ax_b.set_xticks([4, 16, 64, 256])
    ax_b.set_xticklabels(["4", "16", "64", "256"])
    ax_b.set_yticks([1e-16, 1e-12, 1e-8, 1e-4, 1e0])
    ax_b.set_yticklabels([r"$10^{-16}$", r"$10^{-12}$", r"$10^{-8}$", r"$10^{-4}$", "$1$"])
    ax_b.set_xlabel(r"slice side $c$")
    ax_b.set_ylabel(r"relative $\|S\|_F$")
    ax_b.set_title(r"(b) relative obstruction", loc="left")
    ax_b.legend(loc="center left", bbox_to_anchor=(0.0, 0.32), fontsize=6.5)

    # (c) adding channels
    ax_c = fig.add_subplot(gs[0, 2])
    m = np.arange(0, 201)
    c = 4 + m
    ax_c.semilogx(c, (7.0 + m) / c, color=TEAL)
    ax_c.axhline(1.0, color=SLATE, lw=0.6)
    ax_c.set_xlim(3.5, 260.0)
    ax_c.set_ylim(0.9, 1.8)
    ax_c.set_xticks([4, 16, 64, 256])
    ax_c.set_xticklabels(["4", "16", "64", "256"])
    ax_c.set_yticks([1.0, 1.2, 1.4, 1.6, 1.8])
    ax_c.set_xlabel(r"cut size $c=4+m$")
    ax_c.set_ylabel("rank bound $/$ cut")
    ax_c.text(0.97, 0.62, "$S \\neq 0$ for every $m$\n(squares in panel b)", transform=ax_c.transAxes, ha="right", va="top", fontsize=7.5, color=AMBER)
    ax_c.set_title(r"(c) adding diagonal channels", loc="left")

    save(fig, "fig_separating_test")


# ----------------------------------------------------------------------------------------
# Zeitlin su(N) model on the torus, exactly the clock-and-shift model of Dynamics.lean
# ----------------------------------------------------------------------------------------
class ZeitlinTorus:
    """C_ab = clockShiftMode N a b;  Delta diagonal with delta_ab = |1-q^a|^2 + |1-q^{a-b}|^2."""

    def __init__(self, N: int) -> None:
        self.N = N
        a = np.arange(N)
        d = (a[:, None] - a[None, :]) % N
        self.k1 = np.where(2 * a < N, a, a - N)[:, None] * np.ones((1, N), dtype=int)
        self.k2 = np.where(2 * d < N, d, d - N)
        b = self.k1 - self.k2
        self.weyl_phase = np.exp(1j * math.pi / N * self.k1 * b)
        delta = 4.0 - 2.0 * np.cos(2 * math.pi * a / N)[:, None] - 2.0 * np.cos(2 * math.pi * d / N)
        self.delta = delta
        self.inv_delta = np.zeros_like(delta)
        pos = delta > 1e-9
        self.inv_delta[pos] = 1.0 / delta[pos]

    def coeffs(self, W: np.ndarray) -> np.ndarray:
        """omega[a, b] with W = sum omega[a,b] C_ab  (W_{j+b, j} = sum_a omega[a,b] q^{a j})."""
        N = self.N
        j = np.arange(N)
        D = W[(j[None, :] + j[:, None]) % N, j[None, :]]
        return np.fft.fft(D, axis=1).T / N

    def assemble(self, om: np.ndarray) -> np.ndarray:
        N = self.N
        j = np.arange(N)
        D = np.fft.ifft(om.T, axis=1) * N
        W = np.empty((N, N), dtype=complex)
        W[(j[None, :] + j[:, None]) % N, j[None, :]] = D
        return W

    def field(self, om: np.ndarray, ng: int) -> np.ndarray:
        """Evaluate the real Fourier symbol using Weyl coefficients at (a, a-b)."""
        what = np.zeros((ng, ng), dtype=complex)
        what[self.k1 % ng, self.k2 % ng] = om / self.weyl_phase
        return np.real(np.fft.ifft2(what)) * ng * ng

    def gaussians(self, xs, ys, gammas, sigma: float) -> np.ndarray:
        """Fourier coefficients of periodic Gaussian bumps, zero mode removed."""
        om = np.zeros((self.N, self.N), dtype=complex)
        ksq = self.k1 ** 2 + self.k2 ** 2
        for x, y, g in zip(xs, ys, gammas):
            om += g * np.exp(-2 * math.pi ** 2 * sigma ** 2 * ksq) * np.exp(
                -2j * math.pi * (self.k1 * x + self.k2 * y)
            )
        om[0, 0] = 0.0
        return om * self.weyl_phase

    def generator(self, W: np.ndarray) -> np.ndarray:
        """Anti-Hermitian Lax generator for Hermitian vorticity W."""
        P = self.assemble(self.coeffs(W) * self.inv_delta)
        return -1j * (P + P.conj().T) / 2

    def vector_field(self, W: np.ndarray) -> np.ndarray:
        """Hermitian vorticity evolves by a commutator with its Lax generator."""
        B = self.generator(W)
        return B @ W - W @ B

    def energy(self, om: np.ndarray) -> float:
        safe = np.where(self.delta > 1e-9, self.delta, 1.0)
        return float(np.sum(np.abs(om) ** 2 / safe))


def expm_skew(K: np.ndarray) -> np.ndarray:
    """exp of a skew-Hermitian matrix, as a unitary matrix."""
    H = (-1j) * K
    H = 0.5 * (H + H.conj().T)
    d, V = np.linalg.eigh(H)
    return (V * np.exp(1j * d)) @ V.conj().T


def isospectral_step(m: ZeitlinTorus, W: np.ndarray, h: float, max_iter: int = 60, tol: float = 1e-13):
    """Exponential midpoint step; halve h until the midpoint iteration converges."""
    for _ in range(10):
        Om = m.generator(W)
        ok = True
        for _ in range(max_iter):
            E = expm_skew(0.5 * h * Om)
            Wm = E @ W @ E.conj().T
            Om_new = m.generator(Wm)
            scale = max(float(np.linalg.norm(Om_new)), 1e-300)
            res = float(np.linalg.norm(Om_new - Om)) / scale
            Om = Om_new
            if res < tol:
                break
        else:
            ok = False
        if ok:
            E = expm_skew(h * Om)
            Wn = E @ W @ E.conj().T
            if np.all(np.isfinite(Wn)):
                return Wn, h
        h *= 0.5
    raise RuntimeError("isospectral midpoint step did not converge")


def rk4_step(W: np.ndarray, h: float, f) -> np.ndarray:
    k1 = f(W)
    k2 = f(W + 0.5 * h * k1)
    k3 = f(W + 0.5 * h * k2)
    k4 = f(W + h * k3)
    return W + (h / 6.0) * (k1 + 2 * k2 + 2 * k3 + k4)


def zeitlin_run(N: int = 64, n_frames: int = 120) -> dict:
    m = ZeitlinTorus(N)
    sigma = 0.03
    om0 = m.gaussians([0.44, 0.56], [0.5, 0.5], [1.0, 1.0], sigma)
    W0 = m.assemble(om0)
    assert np.allclose(m.coeffs(W0), om0)
    assert np.linalg.norm(m.vector_field(W0)) > 0
    W0 = 0.5 * (W0 + W0.conj().T)
    herm_err = float(np.linalg.norm(W0 - W0.conj().T))

    ng = 96
    xg = (np.arange(ng) + 0.5) / ng - 0.5
    Xg, Yg = np.meshgrid(xg, xg, indexing="ij")
    Z2 = (Xg + 1j * Yg) ** 2

    def zeta(W: np.ndarray) -> complex:
        return complex(np.mean(m.field(m.coeffs(W), ng) * Z2))

    def step_size(W: np.ndarray) -> float:
        Om = m.vector_field(W)
        P = m.assemble(m.coeffs(W) * m.inv_delta)
        n_om = float(np.linalg.norm(Om, 2))
        n_prod = float(np.linalg.norm(W, 2)) * float(np.linalg.norm(P, 2))
        return min(0.03 / max(n_om, 1e-300), 0.25 / max(n_prod, 1e-300))

    log(f"Zeitlin N={N}: Hermiticity defect of W0 = {herm_err:.1e}")

    # Estimate the duration of the interaction using the second shape moment.
    z0 = abs(zeta(W0))
    W = W0.copy()
    h = step_size(W0)
    t = 0.0
    t_merge = None
    max_steps = 1000
    for step in range(max_steps):
        if step % 20 == 0:
            h = min(step_size(W), 2.0 * h)
        W, h = isospectral_step(m, W, h)
        t += h
        if step % 5 == 0 and abs(zeta(W)) < 0.5 * z0:
            t_merge = t
            break
    t_end = 1.3 * t_merge if t_merge is not None else t
    log(f"Zeitlin N={N}: pass 1 finished at t={t:.4e} after {step + 1} steps, "
        f"merger time {t_merge}, animating to t_end={t_end:.4e}")

    # Pass 2: store frames, with an explicit RK4 run alongside for comparison.
    times = np.linspace(0.0, t_end, n_frames)
    W = W0.copy()
    Wr = W0.copy()
    h = step_size(W0)
    t = 0.0
    frames, rframes, ftimes = [W0.copy()], [Wr.copy()], [0.0]
    fi = 1
    for step in range(2 * max_steps):
        if step % 20 == 0:
            h = min(step_size(W), 2.0 * h)
        W, h = isospectral_step(m, W, h)
        Wr = rk4_step(Wr, h, m.vector_field)
        t += h
        while fi < n_frames and t >= times[fi]:
            frames.append(W.copy())
            rframes.append(Wr.copy())
            ftimes.append(t)
            fi += 1
        if fi >= n_frames:
            break
    log(f"Zeitlin N={N}: pass 2 finished at t={t:.4e} with {len(frames)} frames")
    assert len(frames) == n_frames

    lam0 = np.linalg.eigvalsh(W0)
    scale = float(np.max(np.abs(lam0)))
    e0 = m.energy(m.coeffs(W0))
    d_iso, d_rk, e_iso, e_rk = [], [], [], []
    for Wf, Wrf in zip(frames, rframes):
        d_iso.append(np.max(np.abs(np.linalg.eigvalsh(Wf) - lam0)) / scale)
        d_rk.append(np.max(np.abs(np.linalg.eigvalsh(Wrf) - lam0)) / scale)
        e_iso.append(abs(m.energy(m.coeffs(Wf)) - e0) / e0)
        e_rk.append(abs(m.energy(m.coeffs(Wrf)) - e0) / e0)
    assert max(d_iso) < 1e-10
    assert np.linalg.norm(frames[-1] - W0) > 1e-3
    return {
        "N": N,
        "model": m,
        "W0": W0,
        "frames": frames,
        "rframes": rframes,
        "times": np.array(ftimes),
        "drift_iso": np.array(d_iso),
        "drift_rk": np.array(d_rk),
        "energy_iso": np.array(e_iso),
        "energy_rk": np.array(e_rk),
        "t_merge": t_merge,
        "sigma": sigma,
        "ng": 192,
    }


def vorticity(m: ZeitlinTorus, W: np.ndarray, ng: int) -> np.ndarray:
    """Field samples arranged for imshow: row index is y, column index is x."""
    return m.field(m.coeffs(W), ng).T


def fig_zeitlin_snapshot(run: dict) -> None:
    m = run["model"]
    ng = run["ng"]
    w0 = vorticity(m, run["frames"][0], ng)
    w1 = vorticity(m, run["frames"][-1], ng)
    lim = float(np.percentile(np.abs(w0), 99.5))

    fig, ax = plt.subplots(2, 2, figsize=(7.2, 5.9), gridspec_kw={"hspace": 0.68, "wspace": 0.32})
    im = ax[0, 0].imshow(w0, origin="lower", extent=[0, 1, 0, 1], cmap=VORT, vmin=-0.3 * lim, vmax=lim)
    ax[0, 0].set_title(rf"(a) vorticity at $t=0$, $N={run['N']}$", loc="left")
    im2 = ax[0, 1].imshow(w1, origin="lower", extent=[0, 1, 0, 1], cmap=VORT, vmin=-0.3 * lim, vmax=lim)
    ax[0, 1].set_title(rf"(b) final vorticity, $t={1e3 * run['times'][-1]:.2f}\times 10^{{-3}}$", loc="left")
    for a in ax[0]:
        a.set_xticks([0, 0.5, 1])
        a.set_yticks([0, 0.5, 1])
        a.set_xticklabels(["0", "1/2", "1"])
        a.set_yticklabels(["0", "1/2", "1"])
        a.set_xlabel("$x$")
        a.set_ylabel("$y$")
    cb = fig.colorbar(im2, ax=ax[0].tolist(), fraction=0.035, pad=0.02)
    cb.set_label("vorticity $w$", fontsize=7.5)
    cb.ax.tick_params(labelsize=6.5)

    lam0 = np.linalg.eigvalsh(run["W0"])[::-1]
    N = run["N"]
    di = np.abs(np.linalg.eigvalsh(run["frames"][-1])[::-1] - lam0) / np.max(np.abs(lam0))
    dr = np.abs(np.linalg.eigvalsh(run["rframes"][-1])[::-1] - lam0) / np.max(np.abs(lam0))
    ax[1, 0].axhline(EPS, color=GREY, lw=0.7, ls=":")
    ax[1, 0].semilogy(np.arange(1, N + 1), np.maximum(di, 1e-18), color=TEAL, marker="o", ms=2.5, lw=0.8, label="isospectral midpoint")
    ax[1, 0].semilogy(np.arange(1, N + 1), np.maximum(dr, 1e-18), color=AMBER, marker="x", ms=3, lw=0.8, label="explicit RK4")
    ax[1, 0].set_xlim(0, N + 1)
    ax[1, 0].set_ylim(1e-18, 1e-8)
    log_ticks(ax[1, 0].yaxis, [1e-16, 1e-14, 1e-12, 1e-10, 1e-8])
    ax[1, 0].set_xlabel(r"sorted eigenvalue index $k$")
    ax[1, 0].set_ylabel(r"$|\lambda_k(t)-\lambda_k(0)|\,/\max|\lambda|$")
    ax[1, 0].text(0.02, 0.95, "(c)", transform=ax[1, 0].transAxes, fontsize=9, va="top")
    ax[1, 0].legend(loc="lower left", bbox_to_anchor=(0.0, 1.0), ncol=1, fontsize=6.5, borderaxespad=0.2)

    ax[1, 1].axhline(EPS, color=GREY, lw=0.7, ls=":")
    ax[1, 1].loglog(run["times"][1:], np.maximum(run["drift_iso"][1:], 1e-18), color=TEAL, label="spectrum, isospectral")
    ax[1, 1].loglog(run["times"][1:], np.maximum(run["drift_rk"][1:], 1e-18), color=AMBER, ls="--", label="spectrum, RK4")
    ax[1, 1].loglog(run["times"][1:], np.maximum(run["energy_iso"][1:], 1e-18), color=TEAL, ls=":", label=r"energy $\sum|\omega_{ab}|^2/\delta_{ab}$, isospectral")
    ax[1, 1].loglog(run["times"][1:], np.maximum(run["energy_rk"][1:], 1e-18), color=AMBER, ls=(0, (1, 1)), label="energy, RK4")
    ax[1, 1].set_xlim(run["times"][1], run["times"][-1])
    ax[1, 1].set_ylim(1e-18, 1e-8)
    log_ticks(ax[1, 1].xaxis, [10 ** math.floor(math.log10(run["times"][-1]) - i) for i in (2, 1, 0)])
    log_ticks(ax[1, 1].yaxis, [1e-16, 1e-14, 1e-12, 1e-10, 1e-8])
    ax[1, 1].set_xlabel("time $t$")
    ax[1, 1].set_ylabel("relative change")
    ax[1, 1].text(0.02, 0.95, "(d)", transform=ax[1, 1].transAxes, fontsize=9, va="top")
    ax[1, 1].legend(loc="lower left", bbox_to_anchor=(0.0, 1.0), ncol=1, fontsize=6.5, borderaxespad=0.2)

    save(fig, "fig_zeitlin_snapshot")


# ----------------------------------------------------------------------------------------
# Animation helpers
# ----------------------------------------------------------------------------------------
try:
    DITHER_NONE = Image.Dither.NONE
    QUANT_MEDIAN = Image.Quantize.MEDIANCUT
except AttributeError:  # older Pillow
    DITHER_NONE = 0
    QUANT_MEDIAN = 0


def render_frames(fig, artists, n_frames: int, update, dpi: int) -> list:
    """Call update(i) for each frame and return RGBA buffers."""
    out = []
    fig.set_dpi(dpi)
    for i in range(n_frames):
        artists = update(i) or artists
        fig.canvas.draw()
        out.append(np.asarray(fig.canvas.buffer_rgba()).copy())
    return out


def write_gif(buffers: list, path: str, duration_ms: int, max_bytes: int = 8_000_000) -> None:
    """Global palette, no dithering; colours and frame count drop until the file is small enough."""
    frames = [Image.fromarray(b).convert("RGB") for b in buffers]
    for colours, stride in ((128, 1), (96, 1), (64, 1), (48, 1), (64, 2), (48, 2), (32, 2), (32, 3)):
        sel = frames[::stride]
        strip = Image.new("RGB", (sel[0].width, sum(im.height for im in sel[:: max(1, len(sel) // 6)])))
        y = 0
        for im in sel[:: max(1, len(sel) // 6)]:
            strip.paste(im, (0, y))
            y += im.height
        pal = strip.quantize(colors=colours, method=QUANT_MEDIAN, dither=DITHER_NONE)
        quant = [im.quantize(palette=pal, dither=DITHER_NONE) for im in sel]
        quant[0].save(
            path, save_all=True, append_images=quant[1:], duration=duration_ms * stride, loop=0, optimize=False, disposal=1
        )
        if os.path.getsize(path) <= max_bytes:
            break
    log(f"wrote {os.path.basename(path)} ({os.path.getsize(path) / 1e6:.1f} MB)")


def write_mp4(buffers: list, path: str, fps: int) -> bool:
    ffmpeg = shutil.which("ffmpeg")
    if ffmpeg is None:
        log("ffmpeg not found: no MP4 written")
        return False
    tmp = tempfile.mkdtemp(prefix="entanglement_frames_")
    try:
        for i, b in enumerate(buffers):
            Image.fromarray(b).convert("RGB").save(os.path.join(tmp, f"f_{i:04d}.png"))
        cmd = [
            ffmpeg, "-y", "-loglevel", "error", "-framerate", str(fps), "-i", os.path.join(tmp, "f_%04d.png"),
            "-c:v", "libx264", "-pix_fmt", "yuv420p", "-crf", "18", "-movflags", "+faststart", path,
        ]
        res = subprocess.run(cmd, capture_output=True, text=True)
        if res.returncode != 0:
            log(f"ffmpeg failed: {res.stderr.strip()[:200]}")
            return False
    finally:
        shutil.rmtree(tmp, ignore_errors=True)
    log(f"wrote {os.path.basename(path)}")
    return True


def anim_zeitlin(run: dict, n_frames: int = 100) -> None:
    m = run["model"]
    ng = run["ng"]
    idx = np.unique(np.round(np.linspace(0, len(run["frames"]) - 1, n_frames)).astype(int))
    fields = [vorticity(m, run["frames"][i], ng) for i in idx]
    vmax = float(np.percentile(np.abs(np.concatenate([f.ravel() for f in fields[::6]])), 99.7))
    vmin = -0.3 * vmax
    times = run["times"][idx]
    t_max = float(times[-1]) if times[-1] > 0 else 1.0
    N = run["N"]

    fig = plt.figure(figsize=(7.2, 4.0))
    gs = fig.add_gridspec(2, 2, width_ratios=[1.0, 1.15], height_ratios=[1, 1], wspace=0.38, hspace=0.60, left=0.09, right=0.95, bottom=0.15, top=0.9)
    ax_f = fig.add_subplot(gs[:, 0])
    ax_s = fig.add_subplot(gs[0, 1])
    ax_d = fig.add_subplot(gs[1, 1])

    im = ax_f.imshow(fields[0], origin="lower", extent=[0, 1, 0, 1], cmap=VORT, vmin=vmin, vmax=vmax, interpolation="bilinear")
    ax_f.set_xticks([0, 0.5, 1])
    ax_f.set_yticks([0, 0.5, 1])
    ax_f.set_xticklabels(["0", "1/2", "1"])
    ax_f.set_yticklabels(["0", "1/2", "1"])
    ax_f.set_xlabel("$x$")
    ax_f.set_ylabel("$y$")
    ax_f.set_title(r"vorticity $w(x,y)$ on the torus", loc="left", fontsize=8.5)
    cb = fig.colorbar(im, ax=ax_f, fraction=0.046, pad=0.03)
    cb.ax.tick_params(labelsize=6.5)
    cb.set_label("$w$", fontsize=7.5)

    lam0 = np.linalg.eigvalsh(run["W0"])
    spec, = ax_s.plot(np.arange(1, N + 1), np.sort(lam0)[::-1], color=INK, lw=0.6, ls="--")
    cur, = ax_s.plot([], [], color=TEAL, lw=1.3)
    ax_s.set_xlim(0, N + 1)
    pad = 0.05 * float(np.max(np.abs(lam0)))
    ax_s.set_ylim(lam0.min() - pad, lam0.max() + pad)
    ax_s.set_xlabel("sorted index $k$")
    ax_s.set_ylabel(r"$\lambda_k$ (Casimirs)")
    ax_s.set_title(rf"spectrum of $W$, $N={N}$: dashed $t=0$, solid now", loc="left", fontsize=8)

    ax_d.axhline(EPS, color=GREY, lw=0.7, ls=":")
    li, = ax_d.plot([], [], color=TEAL, lw=1.4, label="isospectral midpoint")
    lr, = ax_d.plot([], [], color=AMBER, lw=1.0, ls="--", label="explicit RK4")
    ax_d.set_xlim(0, t_max)
    ax_d.set_yscale("log")
    ax_d.set_yticks([1e-16, 1e-14, 1e-12, 1e-10])
    ax_d.set_ylim(1e-18, 1e-9)
    time_ticks = np.linspace(0, t_max, 4)
    ax_d.set_xticks(time_ticks, [f"{1e3 * t:.2f}" for t in time_ticks])
    ax_d.set_xlabel(r"time $t$ ($10^{-3}$ units)")
    ax_d.set_ylabel(r"$\max_k|\Delta\lambda_k|/\max|\lambda|$")
    ax_d.legend(loc="lower left", bbox_to_anchor=(0.0, 1.0), ncol=2, fontsize=6.5, borderaxespad=0.2)
    txt = ax_d.text(0.03, 0.93, "", transform=ax_d.transAxes, fontsize=7, va="top")

    lams = [np.linalg.eigvalsh(run["frames"][i]) for i in idx]

    def update(i: int):
        im.set_data(fields[i])
        cur.set_data(np.arange(1, N + 1), lams[i][::-1])
        li.set_data(times[: i + 1], np.maximum(run["drift_iso"][idx[: i + 1]], 1e-18))
        lr.set_data(times[: i + 1], np.maximum(run["drift_rk"][idx[: i + 1]], 1e-18))
        txt.set_text(rf"$t={times[i]:.3e}$" + "\n" + rf"iso {max(run['drift_iso'][idx[i]], 1e-18):.0e}, RK4 {max(run['drift_rk'][idx[i]], 1e-18):.0e}")
        return [im, cur, li, lr, txt]

    n = len(idx)
    buffers = render_frames(fig, None, n, update, dpi=80)
    plt.close(fig)
    write_gif(buffers, os.path.join(FIG, "zeitlin_vorticity.gif"), duration_ms=90)
    write_mp4(buffers, os.path.join(FIG, "zeitlin_vorticity.mp4"), fps=11)


# ----------------------------------------------------------------------------------------
# Animation: the straight path from D_4 to T_2
# ----------------------------------------------------------------------------------------
def t2_tensor() -> np.ndarray:
    T = np.zeros((4, 4, 4))
    for i in range(2):
        for j in range(2):
            for k in range(2):
                T[2 * i + j, 2 * j + k, 2 * k + i] = 1.0
    return T


def d4_tensor() -> np.ndarray:
    D = np.zeros((4, 4, 4))
    D[np.arange(4), np.arange(4), np.arange(4)] = 1.0
    return D


def cut_entropy(X: np.ndarray, leg: int) -> tuple:
    Y = np.moveaxis(X, leg, 0).reshape(4, 16)
    s = np.linalg.svd(Y, compute_uv=False)
    p = s ** 2 / np.sum(s ** 2)
    ent = -float(np.sum(p[p > 1e-15] * np.log(p[p > 1e-15])))
    rank = int(np.sum(s > 1e-9 * s[0]))
    return ent, rank


def anim_triangle(n_frames: int = 90) -> None:
    T, D = t2_tensor(), d4_tensor()
    ss = np.linspace(0.0, 1.0, n_frames)
    ent, rank, obstruction = [], [], []
    for s in ss:
        X = (1.0 - s) * D + s * T
        cuts = [cut_entropy(X, leg) for leg in range(3)]
        assert all(r == 4 for _, r in cuts)
        assert np.allclose([e for e, _ in cuts], cuts[0][0])
        ent.append(cuts[0][0] / math.log(4.0))
        rank.append(4)
        S, _ = separating_test(X[0] + X[3], X[1], X[2])
        obstruction.append(np.linalg.norm(S))
    assert obstruction[0] == 0 and obstruction[-1] > 0
    rel = np.asarray(obstruction) / obstruction[-1]

    fig = plt.figure(figsize=(7.2, 3.6))
    gs = fig.add_gridspec(1, 2, width_ratios=[1.0, 1.15], wspace=0.3, left=0.04, right=0.89, bottom=0.25, top=0.88)
    ax_t = fig.add_subplot(gs[0, 0])
    ax_c = fig.add_subplot(gs[0, 1])

    R = 1.25
    A, B, C = (0.0, R), (-R * math.sqrt(3) / 2, -R / 2), (R * math.sqrt(3) / 2, -R / 2)
    verts = {"1": A, "2": B, "3": C}
    mids = {"j": ((A[0] + B[0]) / 2, (A[1] + B[1]) / 2), "k": ((B[0] + C[0]) / 2, (B[1] + C[1]) / 2), "i": ((C[0] + A[0]) / 2, (C[1] + A[1]) / 2)}
    links = [("1", "j"), ("2", "j"), ("2", "k"), ("3", "k"), ("3", "i"), ("1", "i")]
    ax_t.set_xlim(-2.05, 2.05)
    ax_t.set_ylim(-1.25, 1.7)
    ax_t.set_aspect("equal")
    ax_t.axis("off")
    for name, (x, y) in verts.items():
        ax_t.add_patch(plt.Rectangle((x - 0.36, y - 0.17), 0.72, 0.34, fc="white", ec=INK, lw=0.7, zorder=4))
        ax_t.text(x, y, {"1": r"$1\,(i,j)$", "2": r"$2\,(j,k)$", "3": r"$3\,(k,i)$"}[name], ha="center", va="center", fontsize=7.5, zorder=5)
    lines = [ax_t.plot([], [], color=TEAL, lw=1.4, zorder=1)[0] for _ in links]
    hubs = [plt.Circle((0, 0), 0.105, fc="white", ec=TEAL, lw=1.2, zorder=3) for _ in "jki"]
    for hb in hubs:
        ax_t.add_patch(hb)
    hub_txt = [
        ax_t.text(0, 0, label, ha="center", va="center", fontsize=7.5, color=TEAL, zorder=4)
        for label in ("$j$", "$k$", "$i$")
    ]
    centre_txt = ax_t.text(0, 0, "4", ha="center", va="center", fontsize=7.5, color=AMBER, zorder=4)
    ax_t.text(0.0, 1.62, r"$T_2$: a closed triangle of three EPR pairs", ha="center", fontsize=7.5, color=TEAL)
    ax_t.text(0.0, -1.12, r"$D_4$: one shared label of dimension 4", ha="center", fontsize=7.5, color=AMBER)
    prog = ax_t.text(-2.0, 1.38, "", fontsize=7.5, va="center")
    ax_t.set_title("(a) from a shared label to three pairs", loc="left", fontsize=8)

    ax_c.plot(ss, ent, color=TEAL, label=r"entropy of each cut $/\,\log 4$")
    ax_c.plot(ss, rel, color=AMBER, ls="--", label=r"$\|S\|_F$ relative to its $T_2$ value")
    ax_c.set_xlim(0, 1)
    ax_c.set_ylim(0, 1.08)
    ax_c.set_xticks([0, 0.25, 0.5, 0.75, 1])
    ax_c.set_xticklabels(["$0$\n$D_4$", "", "$0.5$", "", "$1$\n$T_2$"])
    ax_c.set_yticks([0, 0.25, 0.5, 0.75, 1.0])
    ax_c.set_xlabel(r"$s$ in $(1-s)D_4+sT_2$")
    ax_c.set_ylabel("normalised value")
    ax_c2 = ax_c.twinx()
    ax_c2.plot(ss, rank, color=SLATE, lw=0.8, ls=":", label="Schmidt rank of each cut")
    ax_c2.set_ylim(0, 4.32)
    ax_c2.set_yticks([1, 2, 3, 4])
    ax_c2.tick_params(labelsize=7, colors=SLATE)
    ax_c2.spines["right"].set_visible(True)
    ax_c2.spines["right"].set_color(SLATE)
    ax_c2.spines["right"].set_linewidth(0.6)
    ax_c2.set_ylabel("Schmidt rank", color=SLATE, fontsize=7.5)
    ax_c.set_title("(b) cut entropy and rank, with obstruction", loc="left", fontsize=8)
    h1, l1 = ax_c.get_legend_handles_labels()
    h2, l2 = ax_c2.get_legend_handles_labels()
    ax_c.legend(h1 + h2, l1 + l2, loc="center left", bbox_to_anchor=(0.035, 0.53), fontsize=6.5)
    dot_e = ax_c.plot([], [], marker="o", ms=4, color=TEAL)[0]
    dot_r = ax_c.plot([], [], marker="s", ms=4, color=AMBER)[0]

    def update(i: int):
        s = float(ss[i])
        for ln, (p, lab) in zip(lines, links):
            x0, y0 = verts[p]
            x1, y1 = s * mids[lab][0], s * mids[lab][1]
            ln.set_data([x0, x1], [y0, y1])
            ln.set_linewidth(0.8 + 0.9 * s)
        for hb, tx, lab in zip(hubs, hub_txt, "jki"):
            x, y = s * mids[lab][0], s * mids[lab][1]
            hb.center = (x, y)
            hb.set_radius(0.085 + 0.03 * s)
            hb.set_edgecolor(TEAL if s > 0.5 else AMBER)
            tx.set_position((x, y))
            tx.set_color(TEAL if s > 0.5 else AMBER)
            tx.set_alpha(1.0 if s >= 0.24 else 0.0)
        centre_txt.set_alpha(1.0 if s < 0.24 else 0.0)
        prog.set_text(rf"$s={s:.2f}$")
        dot_e.set_data([s], [ent[i]])
        dot_r.set_data([s], [rel[i]])
        return lines + hubs + hub_txt + [centre_txt, prog, dot_e, dot_r]

    buffers = render_frames(fig, None, n_frames, update, dpi=80)
    plt.close(fig)
    write_gif(buffers, os.path.join(FIG, "triangle_closing.gif"), duration_ms=70)
    write_mp4(buffers, os.path.join(FIG, "triangle_closing.mp4"), fps=14)


# ----------------------------------------------------------------------------------------
def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--N", type=int, default=64, help="matrix size of the Zeitlin run (multiple of 4)")
    ap.add_argument("--only", default="", help="comma-separated subset of jobs")
    ap.add_argument("--frames", type=int, default=120, help="stored frames of the Zeitlin run")
    args = ap.parse_args()
    os.makedirs(FIG, exist_ok=True)
    style()

    jobs = {
        "rank_vs_ghz": fig_rank_vs_ghz,
        "cell_count": fig_cell_count,
        "separating_test": fig_separating_test,
        "triangle_closing": anim_triangle,
        "zeitlin_snapshot": lambda: fig_zeitlin_snapshot(_RUN[0]),
        "zeitlin_vorticity": lambda: anim_zeitlin(_RUN[0]),
    }
    wanted = [j for j in args.only.split(",") if j] or list(jobs)

    global _RUN
    _RUN = [None]
    if any(j.startswith("zeitlin") for j in wanted):
        if args.N % 4 != 0 or args.N < 16:
            sys.exit("--N must be a multiple of 4 and at least 16 (N = 2m with m even)")
        _RUN[0] = zeitlin_run(N=args.N, n_frames=args.frames)

    failed = []
    for name in wanted:
        try:
            jobs[name]()
        except Exception:  # noqa: BLE001 - one failing figure must not stop the others
            traceback.print_exc()
            failed.append(name)
    if failed:
        sys.exit("failed: " + ", ".join(failed))


if __name__ == "__main__":
    main()
