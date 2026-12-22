"""Background expansion from decoupling to today with f-weighted radiation, and background-level
proxies for the CMB observables.

Units: densities in omega = Omega h^2; E(z)^2 = (H / 100 km/s/Mpc)^2; H in 1/Mpc = E / 2997.92458.

What is taken from CAMB (standard physics, run once): the free-electron history x_e(z) and the
opacity a n_e sigma_T (1/Mpc), and z* (where the optical depth from today is 1). These depend on
atomic physics and on H(z) only through the freeze-out of recombination; the feedback of a changed
H(z) on x_e is NOT included (stated in the doc). Everything else is computed here.

Closures (docs/UNABSORBED_LIGHT.md section 2):
  "R":     dE^2/dz = 3 sum_i f_i (1 + w_i) omega_i(z) / (1 + z),  E(0)^2 = h^2.
           (The null-null equation, which is all section N's ledger fixes; H^2 is its integral.)
  "naive": E^2 = sum_i f_i omega_i(z) + omega_L,  omega_L = h^2 - sum_i f_i(0) omega_i0.
"""
import numpy as np
from scipy import integrate, optimize

C_KMS = 299792.458
OMEGA_GAMMA = 2.4728e-5            # T0 = 2.7255 K (FIRAS), from memory
NU_PER_SPECIES = 7 / 8 * (4 / 11) ** (4 / 3)   # 0.22711
N_STD = 3.044
OMB, OMC = 0.02237, 0.1200         # Planck 2018 TT,TE,EE+lowE+lensing, from memory
THETA_STAR_MEAS = 1.04110e-2       # 100 theta* = 1.04110 +- 0.00031, from memory
Z_GRID = np.concatenate([np.linspace(0, 30, 301)[:-1], np.geomspace(30, 1e7, 6000)])


def camb_ionisation():
    import camb
    p = camb.set_params(H0=67.36, ombh2=OMB, omch2=OMC, mnu=0.0, num_massive_neutrinos=0,
                        nnu=N_STD, tau=0.0544, As=2.1e-9, ns=0.9649, YHe=0.2454)
    r = camb.get_background(p)
    zz = Z_GRID[Z_GRID < 1.5e4]
    ev = r.get_background_redshift_evolution(zz, ["x_e", "opacity"], format="array")
    der = r.get_derived_params()
    return dict(z=zz, xe=ev[:, 0], opacity=ev[:, 1], zstar=der["zstar"], rstar=der["rstar"],
                thetastar=der["thetastar"] / 100, zeq=der["zeq"], rdrag=der["rdrag"],
                H_camb=r.h_of_z(zz))


class Model:
    """f_gamma(z, tau) and f_nu(z) give the gravitating fractions; matter always has f = 1."""

    def __init__(self, name, f_gamma, f_nu, closure="R", nnu=N_STD, omc=OMC, h=0.6736):
        self.name, self.f_gamma, self.f_nu, self.closure = name, f_gamma, f_nu, closure
        self.nnu, self.omc, self.h = nnu, omc, h

    def omegas(self, z):
        a3 = (1 + z) ** 3
        return (OMB + self.omc) * a3, OMEGA_GAMMA * a3 * (1 + z), \
            self.nnu * NU_PER_SPECIES * OMEGA_GAMMA * a3 * (1 + z)

    def solve(self, ion):
        """Integrate (tau, rho_eff_gamma, rho_eff_nu) upward in z; return interpolants."""
        z = Z_GRID
        zt, ot = ion["z"], ion["opacity"]

        def op(zz):
            zz = np.asarray(zz, dtype=float)
            return np.where(zz <= zt[-1], np.interp(zz, zt, ot),
                            ot[-1] * ((1 + zz) / (1 + zt[-1])) ** 2)
        # future optical depth from today: n_e ∝ a^-3 in a Lambda-dominated future,
        # tau_fut = integral_0^inf a n_e sigma dt ~ opacity(0) / (3 H_Lambda) (comoving units)
        HL = 100 * np.sqrt(self.h**2 - OMB - self.omc) / C_KMS
        self.tau_future = ion["opacity"][0] / (3 * HL)
        wm0, wg0, wn0 = self.omegas(0.0)
        fg0 = self.f_gamma(0.0, self.tau_future)
        fn0 = self.f_nu(0.0)
        self.omL = self.h**2 - wm0 - fg0 * wg0 - fn0 * wn0

        def E2_of(zz, rg, rn):
            wm, wg, wn = self.omegas(zz)
            return wm + rg + rn + self.omL

        def rhs(zz, y):
            tau, rg, rn = y
            wm, wg, wn = self.omegas(zz)
            fg = self.f_gamma(zz, tau + self.tau_future)
            fn = self.f_nu(zz)
            if self.closure == "R":
                E2 = E2_of(zz, rg, rn)
                drg = 4 * fg * wg / (1 + zz)
                drn = 4 * fn * wn / (1 + zz)
            else:
                E2 = wm + fg * wg + fn * wn + self.omL
                drg = drn = 0.0
            H = 100 * np.sqrt(E2) / C_KMS
            return [op(zz) / H, drg, drn]

        sol = integrate.solve_ivp(rhs, (0, z[-1]), [0.0, fg0 * wg0, fn0 * wn0], t_eval=z,
                                  method="LSODA", rtol=1e-9, atol=1e-14)
        tau, rg, rn = sol.y
        wm, wg, wn = self.omegas(z)
        fg = np.array([self.f_gamma(a, b + self.tau_future) for a, b in zip(z, tau)])
        fn = np.array([self.f_nu(a) for a in z])
        if self.closure == "naive":
            rg, rn = fg * wg, fn * wn
        E2 = wm + rg + rn + self.omL
        self.z, self.tau, self.E2, self.rg, self.rn, self.fg, self.fn = z, tau, E2, rg, rn, fg, fn
        self.H = 100 * np.sqrt(E2) / C_KMS
        self.op = op(z)
        return self

    # --- observables -------------------------------------------------------------------------
    def N_grav(self, zz):
        """Gravitating radiation beyond the photons, in neutrino species (Planck's N_eff currency)."""
        wg = OMEGA_GAMMA * (1 + zz) ** 4
        r = np.interp(zz, self.z, self.rg + self.rn)
        return (r - wg) / (NU_PER_SPECIES * wg)

    def zeq_grav(self):
        wm = (OMB + self.omc) * (1 + self.z) ** 3
        d = wm - (self.rg + self.rn)
        idx = np.where(np.diff(np.sign(d)) != 0)[0]
        if len(idx) == 0:
            return np.inf
        i = idx[0]
        return float(np.interp(0, [d[i + 1], d[i]], [self.z[i + 1], self.z[i]])) if d[i] > d[i+1] \
            else float(np.interp(0, [d[i], d[i + 1]], [self.z[i], self.z[i + 1]]))

    def rs(self, zs):
        m = self.z >= zs
        R = 3 * OMB / (4 * OMEGA_GAMMA * (1 + self.z[m]))
        cs = 1 / np.sqrt(3 * (1 + R))
        return integrate.trapezoid(cs / self.H[m], self.z[m])

    def DM(self, zs):
        m = self.z <= zs
        return integrate.trapezoid(1 / self.H[m], self.z[m])

    def rD(self, zs):
        m = (self.z >= zs) & (self.z < 1.4e4)
        R = 3 * OMB / (4 * OMEGA_GAMMA * (1 + self.z[m]))
        integrand = 1 / (self.H[m] * self.op[m]) / (6 * (1 + R)) * (R**2 / (1 + R) + 16 / 15)
        return np.pi / np.sqrt(1 / integrate.trapezoid(integrand, self.z[m]))

    def zstar(self):
        return float(np.interp(1.0, self.tau, self.z))

    def phi_ratio(self, z_from, z_to=30.0):
        """Superhorizon Phi/zeta = 1 - (H/a) int_0^a da'/H (exact for adiabatic modes without
        anisotropic stress, given H(a)); return Phi(z_to) - Phi(z_from) in units of zeta."""
        a = 1 / (1 + self.z[::-1])
        H = self.H[::-1]
        I = integrate.cumulative_trapezoid(1 / H, a, initial=0) + a[0] / H[0] / 2  # rad-era tail
        phi = 1 - H / a * I
        return float(np.interp(1 / (1 + z_to), a, phi) - np.interp(1 / (1 + z_from), a, phi))

    def eps_free_streaming(self, zz=3e4):
        rg = np.interp(zz, self.z, self.rg)
        rn = np.interp(zz, self.z, self.rn)
        return rn / (rg + rn) if rg + rn > 0 else np.nan


def fit_h(model_factory, ion, zs, target=THETA_STAR_MEAS):
    """h that gives theta* = target at fixed z*."""
    def g(h):
        m = model_factory(h).solve(ion)
        return m.rs(zs) / m.DM(zs) - target
    lo = np.sqrt(OMB + model_factory(1.0).omc) + 1e-3  # h^2 > omega_m keeps omega_Lambda > 0
    return optimize.brentq(g, lo, 1.2, xtol=1e-6)
