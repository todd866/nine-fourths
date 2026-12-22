"""COMPUTATION for section AO of docs/archive/REGISTRATION_HEAT_LOG.md: the window with the link
entanglement E free.

Lean (RegistrationHeat/WeakLinks.lean):
  window_iff_le        the window (a ball with its matter on the hot side moving >= K whole links) is
                       open iff E <= E0 = q V(l1)/(K eps0), V(l) = 4 pi l^3/3 in d = 4, l1 = 5 hbar c/(2 pi eps0);
  window_four_eps      equivalently eps0^4 <= 125 q (hbar c)^3/(6 pi^2 K E);
  window_max_entangled branch "maximally entangled": E = ln n;
  entropy_weak, info_weak, locked_weak, newtonG_ratio_unfolded, horizon_capacity_ratio
                       branch "weak": a qubit link with Schmidt weights (1-s, s) has E = h(s), information
                       ln 2 - h(s), locked energy 1/2 - s level spacings, and at the unfolded reference a
                       horizon's lost capacity is (ln 2/h(s)) A/(4 hbar G).
Not part of the Lean library.
"""
import math

hbar = 1.054571817e-34
c = 2.99792458e8
hbar_c = hbar * c  # J m
G = 6.67430e-11
eV = 1.602176634e-19
E_planck = math.sqrt(hbar * c ** 5 / G)


def l1(eps0):
    return 5 * hbar_c / (2 * math.pi * eps0)


def vol(l):
    return 4 * math.pi * l ** 3 / 3


def signal(l, q):
    # Q(l) = (2 pi/(hbar c)) (4 pi l^4/15) q
    return (2 * math.pi / hbar_c) * (4 * math.pi * l ** 4 / 15) * q


def E0(q, eps0, K=1.0):
    return q * vol(l1(eps0)) / eps0 / K


def eps0_max(q, E, K=1.0):
    return (125 * q * hbar_c ** 3 / (6 * math.pi ** 2 * K * E)) ** 0.25


def h(s):
    if s <= 0:
        return 0.0
    return -s * math.log(s) - (1 - s) * math.log1p(-s)


def schmidt_for(E):
    """The s in (0, 1/2] with h(s) = E (E <= ln 2), by bisection in log s."""
    if E >= math.log(2):
        return 0.5
    lo, hi = -745.0, math.log(0.5)
    for _ in range(300):
        mid = (lo + hi) / 2
        if h(math.exp(mid)) < E:
            lo = mid
        else:
            hi = mid
    return math.exp(hi)


densities = {  # kg/m^3; q = rho c^2
    "cosmic mean": 8.5e-27,
    "water": 1.0e3,
    "white dwarf": 1.0e9,
    "nuclear": 2.3e17,
}

# Consistency of the two Lean forms (window_iff_le against window_four_eps), and Q(l1) = qV(l1)/eps0.
for rho in densities.values():
    q = rho * c ** 2
    for eps0 in (eV, 0.511e6 * eV):
        assert abs(signal(l1(eps0), q) / (q * vol(l1(eps0)) / eps0) - 1) < 1e-12
        E = E0(q, eps0)
        assert abs(eps0_max(q, E) / eps0 - 1) < 1e-9

print("Branch 'maximally entangled' (E = ln n): largest eps0 with the window open, K = 1")
print(f"{'matter':12s} {'q [J/m^3]':>10s}" + "".join(f" {'n = ' + str(n):>12s}" for n in (2, 3, 4, 16)))
for name, rho in densities.items():
    q = rho * c ** 2
    row = "".join(f" {eps0_max(q, math.log(n)) / eV:9.3e} eV" for n in (2, 3, 4, 16))
    print(f"{name:12s} {q:10.2e}{row}")
print(f"eps0_max = (125/(6 pi^2 ln n))^(1/4) (q (hbar c)^3)^(1/4); n = 2: factor "
      f"{(125 / (6 * math.pi ** 2 * math.log(2))) ** 0.25:.3f}")
print()

print("Branch 'weak' (E = h(s) free): the largest E for which the window is open, K = 1, and what it costs")
print(f"{'eps0':10s} {'matter':12s} {'E0 [nats]':>10s} {'s0':>10s} {'links/l_P^2':>11s} "
      f"{'I/link':>7s} {'beta_s0':>8s} {'cap/BH':>10s}")
for label, eps0 in [("1 eV", eV), ("electron", 0.511e6 * eV), ("proton", 938.272e6 * eV),
                    ("Planck", E_planck)]:
    for name in ("cosmic mean", "water", "nuclear"):
        q = densities[name] * c ** 2
        E = E0(q, eps0)
        if E >= math.log(2):
            print(f"{label:10s} {name:12s} {E:10.3e}   (open at maximal entanglement: E0 >= ln 2)")
            continue
        s0 = schmidt_for(E)
        beta = math.log((1 - s0) / s0)
        print(f"{label:10s} {name:12s} {E:10.3e} {s0:10.3e} {1 / (4 * E):11.3e} "
              f"{math.log(2) - E:7.4f} {beta:8.2f} {math.log(2) / E:10.3e}")
print()
print("Columns: s0 = Schmidt weight with h(s0) = E0; links/l_P^2 = 1/(4 E0) (links_per_planck_area);")
print("I/link = ln 2 - E0 nats (info_weak); beta_s0 = ln((1-s0)/s0), the link end's own inverse temperature")
print("in level spacings (weakEnd); cap/BH = ln 2/E0, the horizon's lost capacity at the unfolded reference")
print("over A/(4 hbar G) with G from the entropy route (horizon_capacity_ratio, newtonG_ratio_unfolded).")
