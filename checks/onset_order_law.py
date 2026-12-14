#!/usr/bin/env python3
"""Numeric checks for participation-onset coherence tails and Yukawa range cuts.

Verifies polynomial tail exponents k ↦ |Z(t)| ~ t^{-(k+1)} and a blurred-onset frequency cutoff.
"""
from __future__ import annotations

import math

import numpy as np


def z_step(lam: float, t: np.ndarray) -> np.ndarray:
    return lam / (lam - 1j * t)


def z_poly(lam: float, k: int, t: np.ndarray) -> np.ndarray:
    return z_step(lam, t) ** (k + 1)


def tail_exponent(lam: float, k: int, t_lo: float = 50.0, t_hi: float = 500.0, n: int = 40) -> float:
    t = np.logspace(math.log10(t_lo), math.log10(t_hi), n)
    mod = np.abs(z_poly(lam, k, t))
    logt = np.log(t)
    logz = np.log(mod)
    slope, _ = np.polyfit(logt, logz, 1)
    return -slope


def range_cutoff(lam_blur: float, t: np.ndarray) -> float:
    """Effective frequency cutoff where |Z_blur| drops below 1/e of |Z(0)|."""
    z = z_step(lam_blur, t)
    z0 = abs(z_step(lam_blur, 0.0 + 0j))
    thresh = z0 / math.e
    mod = np.abs(z)
    below = np.where(mod < thresh)[0]
    if below.size == 0:
        return float(t[-1])
    return float(t[below[0]])


def main() -> None:
    lam = 1.0
    expected = [1, 2, 3]
    for k, exp in zip((0, 1, 2), expected, strict=True):
        got = tail_exponent(lam, k)
        print(f"tail exponent k={k}: fit slope ≈ {got:.4f} (expect {exp})")
        assert abs(got - exp) < 0.08, f"k={k}: expected ~{exp}, got {got}"

    t_grid = np.logspace(-2, 3, 400)
    w_eff = range_cutoff(2.0, t_grid)
    print(f"blurred onset (lam=2): |Z| falls below 1/e at t ≈ {w_eff:.4g} (range scale a/w)")

    hbar_c_ev_m = 1.973269804e-7
    m0_graviton_ev = 1.27e-23
    m0_photon_ev = 1e-18
    lam_grav = hbar_c_ev_m / m0_graviton_ev
    lam_photon = hbar_c_ev_m / m0_photon_ev
    print(f"graviton m0={m0_graviton_ev:.3g} eV => λ_C > {lam_grav:.3e} m")
    print(f"photon m0={m0_photon_ev:.3g} eV => λ_C > {lam_photon:.3e} m")


if __name__ == "__main__":
    main()