"""Neutron freeze-out and the helium fraction for an expansion rate sourced by f-weighted radiation.

Background-level, Born-approximation weak rates (no Coulomb, radiative or finite-mass corrections),
instantaneous neutrino decoupling for the temperatures (T_nu / T from entropy conservation through
e+e- annihilation). The absolute Y_p of this code is therefore off by about 0.01; only DIFFERENCES
against the code's own standard run are used, added to the precision standard value (see README).

Expansion closures (see docs/UNABSORBED_LIGHT.md, section 2):
  "R"     : the null-null equation only, dH/dt = -4 pi G sum_i f_i (rho_i + p_i), integrated from a
            late reference point where every f is constant (this is what section N's ledger fixes).
  "naive" : H^2 = (8 pi G / 3) sum_i f_i rho_i.
Species: photons, e+e-, three massless neutrino species (N_nu = 3, plus an optional extra dN of
always-gravitating radiation for calibration).
"""
import numpy as np
from scipy import integrate

ME = 0.51099895        # MeV
Q = 1.29333236         # MeV, m_n - m_p
TAU_N = 879.4          # s, neutron lifetime (PDG average, from memory)
MPL = 1.220890e22      # MeV, Planck mass
HBAR = 6.582119569e-22 # MeV s

_X = np.linspace(0, 60, 6001)  # E/T or p/T grid for thermal integrals


def _fermi(x):
    return 1.0 / (np.exp(np.clip(x, -700, 700)) + 1.0)


def electron_thermo(T):
    """rho, p, s of e+e- (4 degrees of freedom), MeV^4 / MeV^3."""
    u = _X[1:]  # p/T
    m = ME / T
    E = np.sqrt(u**2 + m**2)
    occ = _fermi(E)
    rho = 4 / (2 * np.pi**2) * T**4 * np.trapezoid(E * u**2 * occ, u)
    p = 4 / (2 * np.pi**2) * T**4 * np.trapezoid(u**4 / (3 * E) * occ, u)
    return rho, p, (rho + p) / T


S_FERMI4 = 4 * 7 / 8 * 2 * np.pi**2 / 45  # entropy coefficient of a massless 4-dof fermion


def photon_T(Tnu):
    """Photon temperature for a given neutrino temperature (entropy of gamma + e+e- conserved)."""
    target = Tnu**3 * 11 / 2  # (a T_nu)^3 g_s(high) with a T_nu = a T at high temperature

    def g_s(T):
        return 2 + electron_thermo(T)[2] / (2 * np.pi**2 / 45 * T**3)

    lo, hi = Tnu, Tnu * (11 / 4) ** (1 / 3) * 1.0001
    for _ in range(60):
        mid = 0.5 * (lo + hi)
        if mid**3 * g_s(mid) > target:
            hi = mid
        else:
            lo = mid
    return 0.5 * (lo + hi)


def weak_rates(T, Tnu):
    """lambda_{n->p}, lambda_{p->n} in 1/s (Born approximation, zero chemical potentials)."""
    E = np.linspace(ME * (1 + 1e-9), ME + 40 * T + 40 * Tnu + 5, 4000)
    pe = np.sqrt(E**2 - ME**2)
    fe = _fermi(E / T)
    # n + nu -> p + e  (E_nu = E - Q >= 0)
    Enu = E - Q
    ok = Enu > 0
    r1 = np.trapezoid(np.where(ok, E * pe * Enu**2 * _fermi(Enu / Tnu) * (1 - fe), 0), E)
    # n + e+ -> p + nubar  (E_nubar = E + Q)
    En2 = E + Q
    r2 = np.trapezoid(E * pe * fe * En2**2 * (1 - _fermi(En2 / Tnu)), E)
    # n -> p e nubar  (E < Q)
    Ed = np.linspace(ME * (1 + 1e-9), Q, 2000)
    ped = np.sqrt(Ed**2 - ME**2)
    En3 = Q - Ed
    r3 = np.trapezoid(Ed * ped * En3**2 * (1 - _fermi(Ed / T)) * (1 - _fermi(En3 / Tnu)), Ed)
    # p + e -> n + nu  (E_nu = E - Q, E > Q)
    r4 = np.trapezoid(np.where(ok, E * pe * fe * Enu**2 * (1 - _fermi(Enu / Tnu)), 0), E)
    # p + nubar -> n + e+  (E_nubar = E + Q)
    r5 = np.trapezoid(E * pe * (1 - fe) * En2**2 * _fermi(En2 / Tnu), E)
    vac = np.trapezoid(Ed * ped * En3**2, Ed)
    A = 1 / (TAU_N * vac)
    return A * (r1 + r2 + r3), A * (r4 + r5)


def nu_fraction_B(Tnu, Tdec):
    """Probability that a neutrino present at Tnu is absorbed (weakly scattered) again later:
    Gamma/H = (T/Tdec)^3 in the radiation era, so the future optical depth is (T/Tdec)^3 / 3."""
    return 1 - np.exp(-((Tnu / Tdec) ** 3) / 3)


def run(f_gamma, f_nu, closure="R", dN=0.0, T_D=0.078, Tstart=8.0, Tref=0.02):
    """Return dict with Y_p (2 X_n at T_D after decay), the freeze-out X_n, t(T_D), and H ratios.
    f_gamma(T), f_nu(Tnu) are the gravitating fractions; e+e- and the extra dN always have f = 1."""
    # grid in neutrino temperature, high to low
    Tnus = np.geomspace(Tstart, Tref, 900)
    Ts = np.array([photon_T(t) for t in Tnus])
    rows = []
    for Tn, T in zip(Tnus, Ts):
        rg = np.pi**2 / 15 * T**4
        re, pe, _ = electron_thermo(T)
        rn = 3 * 7 / 8 * np.pi**2 / 15 * Tn**4
        rx = dN * 7 / 8 * np.pi**2 / 15 * Tn**4
        rows.append((rg, re, pe, rn, rx))
    rows = np.array(rows)
    rg, re, pe, rn, rx = rows.T
    fg = np.array([f_gamma(T) for T in Ts])
    fn = np.array([f_nu(t) for t in Tnus])
    lna = -np.log(Tnus)  # a ∝ 1/T_nu
    c = 8 * np.pi / (3 * MPL**2)
    if closure == "naive":
        rho_eff = fg * rg + re + fn * rn + rx
    elif closure == "R":
        # integrand 3 sum f (rho + p) d ln a, from the reference (last grid point) back
        src = 3 * (fg * 4 / 3 * rg + (re + pe) + fn * 4 / 3 * rn + 4 / 3 * rx)
        cum = integrate.cumulative_trapezoid(src[::-1], -lna[::-1], initial=0)[::-1]
        rho_ref = fg[-1] * rg[-1] + re[-1] + fn[-1] * rn[-1] + rx[-1]
        rho_eff = rho_ref + cum
    else:
        raise ValueError(closure)
    H = np.sqrt(c * rho_eff) / HBAR  # 1/s
    Hstd = np.sqrt(c * (rg + re + rn)) / HBAR
    t = integrate.cumulative_trapezoid(1 / H, lna, initial=0)
    # neutron fraction
    lam = np.array([weak_rates(T, Tn) for T, Tn in zip(Ts, Tnus)])
    lnp, lpn = lam.T
    Xeq = 1 / (1 + np.exp(Q / Ts[0]))

    def rhs(tt, X):
        lnp_ = np.interp(tt, t, lnp)
        lpn_ = np.interp(tt, t, lpn)
        return [lpn_ * (1 - X[0]) - lnp_ * X[0]]

    sol = integrate.solve_ivp(rhs, (t[0], t[-1]), [Xeq], t_eval=t, rtol=1e-8, atol=1e-11)
    X = sol.y[0]
    iD = np.argmin(np.abs(Ts - T_D))
    # beyond the grid if needed: decay only
    if Ts[-1] > T_D:
        raise ValueError("grid does not reach T_D")
    XD = X[iD]
    return dict(Y=2 * XD, tD=t[iD], XD=XD,
                H_ratio_1MeV=float(np.interp(-np.log(1.0), lna, H / Hstd)),
                H_ratio_0p1MeV=float(np.interp(-np.log(0.1 / 1.401), lna, H / Hstd)),
                H_ratio_TD=float(H[iD] / Hstd[iD]))


if __name__ == "__main__":
    one = lambda T: 1.0
    s = run(one, one)
    print("standard", s)
    for dN in (-1.0, 1.0):
        r = run(one, one, dN=dN)
        print("dN", dN, r["Y"] - s["Y"])
