"""Compute every number in docs/UNABSORBED_LIGHT.md: classification x observable x closure.

Run:  uv run --with numpy --with scipy --with camb python analysis/unabsorbed_light/run_all.py
Writes results.json next to this file and prints the tables.
"""
import json
import os
import sys

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import bbn  # noqa: E402
import cosmo  # noqa: E402

# ---- measured values, ALL FROM MEMORY (see the doc for sources and confidence) ---------------
MEAS = {
    "Y_p": (0.2453, 0.0034),          # Aver et al. 2021, HII regions
    "N_eff": (2.99, 0.17),            # Planck 2018 TT,TE,EE+lowE+lensing+BAO
    "z_eq": (3402.0, 26.0),           # Planck 2018 (derived assuming standard radiation)
    "100theta*": (1.04110, 0.00031),  # Planck 2018
    "A_eISW": (0.988, 0.027),         # Kable, Addison & Bennett 2020 (low confidence in digits)
    "beta_phase": (1.0, 0.3),         # phase-shift amplitude / standard (low confidence)
    "H0_local": (73.04, 1.04),        # SH0ES 2022
}
Y_STD_PRECISION = 0.2470  # standard BBN at Planck omega_b (PRIMAT / PArthENoPE), from memory


def tension(pred, key):
    m, s = MEAS[key]
    return (pred - m) / s


# ---- classifications ------------------------------------------------------------------------
fg_scatter = lambda z, tau: 1 - np.exp(-tau)  # Thomson scattering counts as absorption
fg_never = lambda z, tau: 0.0
one_g = lambda z, tau: 1.0
one = lambda z: 1.0
zero = lambda z: 0.0

CMB_MODELS = {
    # name: (f_gamma(z, tau), f_nu(z))
    "STD": (one_g, one),
    "A": (fg_scatter, one),
    "B": (fg_scatter, zero),
    "C": (fg_never, zero),
    "C+nu": (fg_never, one),
}
# BBN epoch: (f_gamma(T), f_nu(T_nu) builder taking T_dec)
BBN_MODELS = {
    "STD": (lambda T: 1.0, lambda Td: (lambda t: 1.0)),
    "A": (lambda T: 1.0, lambda Td: (lambda t: 1.0)),
    "B": (lambda T: 1.0, lambda Td: (lambda t: bbn.nu_fraction_B(t, Td))),
    # C literal: the photon bath never gravitates, at any epoch
    "C": (lambda T: 0.0, lambda Td: (lambda t: bbn.nu_fraction_B(t, Td))),
    "C+nu": (lambda T: 0.0, lambda Td: (lambda t: 1.0)),
}
# C' (only true absorption counts): at T ~ MeV photons are truly absorbed (pair processes, double
# Compton, bremsstrahlung all far faster than H), so f_gamma = 1 in BBN: C' = B at BBN, C at the CMB.


def run_bbn():
    out = {}
    std = {cl: bbn.run(lambda T: 1.0, lambda t: 1.0, closure=cl) for cl in ("R", "naive")}
    cal = {}
    for cl in ("R", "naive"):
        up = bbn.run(lambda T: 1.0, lambda t: 1.0, closure=cl, dN=1.0)["Y"] - std[cl]["Y"]
        dn = std[cl]["Y"] - bbn.run(lambda T: 1.0, lambda t: 1.0, closure=cl, dN=-1.0)["Y"]
        cal[cl] = dict(up=up, down=dn)
    out["calibration_dY_per_dN"] = cal
    out["code_Y_std"] = {cl: std[cl]["Y"] for cl in std}
    for name, (fgam, fnu_b) in BBN_MODELS.items():
        for cl in ("R", "naive"):
            for Td in (1.0, 1.5, 2.5):
                if name in ("STD", "A", "C+nu") and Td != 1.5:
                    continue
                r = bbn.run(fgam, fnu_b(Td), closure=cl)
                dY = r["Y"] - std[cl]["Y"]
                slope = cal[cl]["down"] if dY < 0 else cal[cl]["up"]
                # equivalent N_eff: invert with the (one-sided) linear slope; beyond |dN| ~ 2 this is
                # an extrapolation and is labelled as such in the doc
                Y = Y_STD_PRECISION + dY
                out[f"{name}|{cl}|Tdec={Td}"] = dict(
                    Y=Y, dY=dY, N_equiv=3.0 + dY / slope, tension=tension(Y, "Y_p"),
                    H_ratio_TD=r["H_ratio_TD"], H_ratio_1MeV=r["H_ratio_1MeV"], tD=r["tD"],
                    tD_std=std[cl]["tD"])
    return out


def run_cmb():
    ion = cosmo.camb_ionisation()
    zs = ion["zstar"]
    out = {"camb": {k: ion[k] for k in ("zstar", "rstar", "thetastar", "zeq", "rdrag")}}
    # standard reference, h fitted to theta*
    mk_std = lambda h, nnu=cosmo.N_STD, omc=cosmo.OMC: cosmo.Model("STD", one_g, one, "R", nnu,
                                                                    omc, h)
    h_std = cosmo.fit_h(lambda h: mk_std(h), ion, zs)
    std = mk_std(h_std).solve(ion)
    ref = dict(rs=std.rs(zs), DM=std.DM(zs), rDrs=std.rD(zs) / std.rs(zs),
               dphi=std.phi_ratio(zs), eps=std.eps_free_streaming(), zeq=std.zeq_grav(), h=h_std)
    out["std"] = ref
    # damping calibration: vary N_eff at fixed z_eq (omega_c rescaled) -- the Planck N_eff direction
    cal = []
    for dn in (-1.0, 1.0):
        nnu = cosmo.N_STD + dn
        scale = (1 + cosmo.NU_PER_SPECIES * nnu) / (1 + cosmo.NU_PER_SPECIES * cosmo.N_STD)
        omc = (cosmo.OMB + cosmo.OMC) * scale - cosmo.OMB
        m = mk_std(h_std, nnu, omc).solve(ion)
        cal.append((dn, m.rD(zs) / m.rs(zs) - ref["rDrs"]))
    slope = (cal[1][1] - cal[0][1]) / 2
    out["damping_slope_per_dN"] = slope
    out["damping_calibration"] = cal

    for name, (fgam, fnu) in CMB_MODELS.items():
        for cl in ("R", "naive"):
            m = cosmo.Model(name, fgam, fnu, cl, h=h_std).solve(ion)
            zeq = m.zeq_grav()
            row = dict(
                N_grav_zstar=float(m.N_grav(zs)), N_grav_2000=float(m.N_grav(2000.0)),
                N_grav_zeq=float(m.N_grav(3400.0)), N_grav_1e4=float(m.N_grav(1e4)),
                zeq_grav=zeq, rs=m.rs(zs), rs_frac=m.rs(zs) / ref["rs"] - 1,
                theta=100 * m.rs(zs) / m.DM(zs) * cosmo.THETA_STAR_MEAS / (ref["rs"] / ref["DM"]),
                rDrs=m.rD(zs) / m.rs(zs),
                A_eISW=m.phi_ratio(zs) / ref["dphi"],
                beta_phase=m.eps_free_streaming() / ref["eps"],
                H_ratio_zstar=float(np.interp(zs, m.z, m.H) / np.interp(zs, std.z, std.H)),
                H_ratio_2000=float(np.interp(2000, m.z, m.H) / np.interp(2000, std.z, std.H)),
                f_gamma_now=float(m.fg[0]), f_gamma_z10=float(np.interp(10, m.z, m.fg)),
                f_gamma_zstar=float(np.interp(zs, m.z, m.fg)), tau_future=m.tau_future,
            )
            row["N_damp_fixed_omc"] = cosmo.N_STD + (row["rDrs"] - ref["rDrs"]) / slope
            # with omega_c refitted to put the gravitating equality at the measured z_eq
            if np.isfinite(zeq):
                rg_over = np.interp(ref["zeq"], m.z, m.rg + m.rn) / (1 + ref["zeq"]) ** 3
                omc_fit = rg_over - cosmo.OMB  # omega_m (1+z)^3 = rho_r_eff at z_eq_std
                m2 = cosmo.Model(name, fgam, fnu, cl, omc=omc_fit, h=h_std).solve(ion)
                row["omc_for_zeq"] = omc_fit
                row["N_damp_zeq_matched"] = cosmo.N_STD + (m2.rD(zs) / m2.rs(zs) - ref["rDrs"]) / slope
                try:
                    row["h_for_theta_zeq_matched"] = cosmo.fit_h(
                        lambda h: cosmo.Model(name, fgam, fnu, cl, omc=omc_fit, h=h), ion, zs)
                except ValueError:
                    row["h_for_theta_zeq_matched"] = None
            try:
                row["h_for_theta"] = cosmo.fit_h(
                    lambda h: cosmo.Model(name, fgam, fnu, cl, h=h), ion, zs)
            except ValueError:
                row["h_for_theta"] = None
            for k_obs, k_meas in (("N_damp_fixed_omc", "N_eff"), ("N_damp_zeq_matched", "N_eff"),
                                  ("theta", "100theta*"), ("A_eISW", "A_eISW"),
                                  ("beta_phase", "beta_phase"), ("zeq_grav", "z_eq")):
                if k_obs in row and row[k_obs] is not None and np.isfinite(row[k_obs]):
                    row["sigma_" + k_obs] = tension(row[k_obs], k_meas)
            out[f"{name}|{cl}"] = row
    return out


def main():
    res = {"measured_from_memory": MEAS, "Y_std_precision": Y_STD_PRECISION}
    res["cmb"] = run_cmb()
    res["bbn"] = run_bbn()
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "results.json")
    with open(path, "w") as fh:
        json.dump(res, fh, indent=1, default=float)
    print(json.dumps(res, indent=1, default=float))


if __name__ == "__main__":
    main()
