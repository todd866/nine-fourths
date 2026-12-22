"""COMPUTATION for section AL of docs/archive/REGISTRATION_HEAT_LOG.md (step 4): the window of ball
sizes.

A ball of radius l in d = 4 has signal Q(l) = (2 pi/(hbar c)) (4 pi l^4/15) q (nats), q = T(u,u)+X an
energy density. Whole links moved: k = Q/E (E = ln 2 per qubit link). The ball's matter is on the
hot side when beta(l) = 2 pi eps0 l/(5 hbar c) <= 1, i.e. l <= l1 = 5 hbar c/(2 pi eps0)
(Lean: HotSide.hot_iff_small, window_four). Relative rounding = 1/k (rounding_relative).
The window {l : k(l) >= K, l <= l1} is open iff q >= q_min = 15 K E hbar c (2 pi eps0)^4/(8 pi^2 (5 hbar c)^4).
Also reported: the small-ball parameter 8 pi G q l1^2/c^4 (must be << 1 for the l^4 deficit).
Not part of the Lean library.
"""
import math

hbar_c = 1.054571817e-34 * 2.99792458e8  # J m
G = 6.67430e-11
c = 2.99792458e8
eV = 1.602176634e-19
E = math.log(2)

def q_min(eps0, K=1.0):
    return 15 * K * E * hbar_c * (2 * math.pi * eps0) ** 4 / (8 * math.pi ** 2 * (5 * hbar_c) ** 4)

def l1(eps0):
    return 5 * hbar_c / (2 * math.pi * eps0)

def k_at_l1(eps0, q):
    return (2 * math.pi / hbar_c) * (4 * math.pi * l1(eps0) ** 4 / 15) * q / E

def eps0_max(q, K=1.0):
    # largest eps0 for which the window is open
    return (q * 8 * math.pi ** 2 * (5 * hbar_c) ** 4 / (15 * K * E * hbar_c * (2 * math.pi) ** 4)) ** 0.25

E_planck = math.sqrt(1.054571817e-34 * c ** 5 / G)
densities = {  # mass density kg/m^3 -> energy density q = rho c^2
    "critical (cosmic mean)": 8.5e-27,
    "air": 1.2,
    "water": 1.0e3,
    "lead": 1.13e4,
    "white dwarf": 1.0e9,
    "nuclear": 2.3e17,
}
print("COMPUTATION: window for whole links on the hot side, d = 4, E = ln 2, K = 1")
print(f"{'matter':24s} {'q [J/m^3]':>10s} {'eps0_max (K=1)':>16s} {'eps0_max (K=100)':>17s} {'l1 at eps0_max':>15s}")
for name, rho in densities.items():
    q = rho * c ** 2
    e1, e100 = eps0_max(q, 1), eps0_max(q, 100)
    print(f"{name:24s} {q:10.2e} {e1/eV:13.3e} eV {e100/eV:14.3e} eV {l1(e1):13.3e} m")
print()
for label, eps0 in [("1 eV", eV), ("1 keV", 1e3 * eV), ("electron 511 keV", 0.511e6 * eV),
                    ("proton 938 MeV", 938e6 * eV), ("Planck", E_planck)]:
    qm = q_min(eps0)
    qw = 1e3 * c ** 2
    print(f"eps0 = {label:18s} l1 = {l1(eps0):.3e} m  q_min = {qm:.3e} J/m^3 "
          f"(= {qm / c**2:.3e} kg/m^3)  k(l1) for water = {k_at_l1(eps0, qw):.3e}  "
          f"8piG q_min l1^2/c^4 = {8*math.pi*G*qm*l1(eps0)**2/c**4:.3e}")
print()
const = (8 * math.pi ** 2 * 5 ** 4 / (15 * E * (2 * math.pi) ** 4)) ** 0.25
print(f"eps0_max(K) = {const:.3f} K^(-1/4) (q (hbar c)^3)^(1/4): the window is open iff eps0 is at most "
      f"about the matter's own energy scale. Equivalent (Lean window_quanta): q V(l1)/eps0 >= K ln 2.")
