"""Reproduce the characteristic-time comparison using published model inputs."""

from dataclasses import dataclass
from math import tau

# NIST SI redefinition, https://www.nist.gov/si-redefinition/meet-constants
HBAR = 6.62607015e-34 / tau  # J s
EV_IN_JOULES = 1.602176634e-19  # exact SI elementary charge
# Hameroff & Penrose (2014), sections 4–5, Phys. Life Rev. 11, 39–78.
HP_N = 2e10
HP_LIFETIME = 25e-3  # s
HP_REPORTED_ENERGY = 1e-29  # J, their rounded figure
HP_REPORTED_EV = 1e-10  # eV, their other rounded figure
HP_LIFETIME_ENERGY = HBAR / HP_LIFETIME  # J, inferred from the lifetime
HP_SOURCE = "Hameroff & Penrose (2014), Phys. Life Rev. 11, 39–78"


@dataclass(frozen=True)
class Estimate:
    label: str
    shortest: float
    longest: float
    source: str

    @property
    def rates(self):
        return 1 / self.longest, 1 / self.shortest


TEGMARK = Estimate(
    "Tegmark (2000), microtubule kink", 1e-13, 1e-13,
    "Tegmark (2000), Phys. Rev. E 61, 4194, Sec. III and Table I",
)
TEGMARK_CONTEXT = Estimate(
    "Tegmark (2000), all processes considered", 1e-20, 1e-13,
    "Tegmark (2000), Phys. Rev. E 61, 4194, abstract and Table I",
)
HAGAN_REVISED = Estimate(
    "Hagan et al. (2002), recalculation", 1e-5, 1e-4,
    "Hagan, Hameroff & Tuszyński (2002), Phys. Rev. E 65, 061901, abstract",
)
HAGAN_PROTECTED = Estimate(
    "Hagan et al. (2002), proposed shielding", 1e-2, 1e-1,
    "Hagan, Hameroff & Tuszyński (2002), Phys. Rev. E 65, 061901, abstract",
)
ESTIMATES = [TEGMARK, TEGMARK_CONTEXT, HAGAN_REVISED, HAGAN_PROTECTED]


def regime(gamma, energy, hbar=HBAR):
    """Compare the environmental rate with the deterministic OR threshold rate."""
    boundary = energy / hbar
    if gamma > boundary:
        return "environment first"
    if gamma < boundary:
        return "OR first"
    return "tie"


def report():
    print("Deterministic threshold comparison of estimates from different models")
    print(f"{HP_SOURCE}: N ≈ {HP_N:.0e}, τ ≈ {HP_LIFETIME:g} s")
    print(f"From τ: E_G = {HP_LIFETIME_ENERGY:.6e} J, "
          f"γ_critical = {1 / HP_LIFETIME:g} s⁻¹")
    print(f"Printed estimates: {HP_REPORTED_ENERGY:.0e} J and "
          f"{HP_REPORTED_EV:.0e} eV. Neither reproduces 25 ms with τ = ℏ/E_G.")
    for label, energy in [
        ("energy inferred from 25 ms", HP_LIFETIME_ENERGY),
        ("printed joule estimate", HP_REPORTED_ENERGY),
        ("printed eV estimate converted to joules", HP_REPORTED_EV * EV_IN_JOULES),
    ]:
        lifetime = HBAR / energy
        print(f"\n{label}: E_G = {energy:.6e} J, τ = {lifetime:.6g} s")
        for estimate in ESTIMATES:
            low, high = estimate.rates
            values = " → ".join(dict.fromkeys(regime(rate, energy) for rate in (low, high)))
            print(f"  {estimate.label} | γ = [{low:.0e}, {high:.0e}] s⁻¹")
            print(f"    γτ = [{low * lifetime:.3g}, {high * lifetime:.3g}] | {values}")
            print(f"    {estimate.source}")


if __name__ == "__main__":
    report()
