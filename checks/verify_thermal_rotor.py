"""One-temperature calorimetry and phase revivals of a compact quantum rotor.

Run: python3 -B checks/verify_thermal_rotor.py
Requires mpmath. The energies are E_{a,n}=a*epsilon*n^2, n in Z, and
beta_star*epsilon=pi. The phase step raises n by one within its sector.
All displayed decimal brackets are certified using interval arithmetic and
a geometric bound beyond the final positive and negative momentum states.
"""

from fractions import Fraction

from mpmath import iv


iv.dps = 55
LAST = 112
PURE = [(Fraction(1), 1)]
CONTROL = [(Fraction(1, 256), 1), (Fraction(1), 10), (Fraction(256), 16)]


def rational(x):
    return iv.mpf(x.numerator) / x.denominator


def tail(lam, order):
    """Two-sided tail for (lam*n^2)^order * exp(-lam*n^2)."""
    first = LAST + 1
    energy = lam * first**2
    ratio = rational(Fraction(first + 1, first))**(2 * order) * iv.exp(-lam * (2 * first + 1))
    assert ratio < 1
    return 2 * energy**order * iv.exp(-energy) / (1 - ratio)


def line_table(scale):
    lam = iv.pi * rational(scale)
    return [(lam * n**2, iv.exp(-lam * n**2)) for n in range(LAST + 1)]


def sector_moments(scale, lines):
    lam = iv.pi * rational(scale)
    values = []
    for order in (0, 1, 2):
        finite = iv.mpf(1 if order == 0 else 0)
        for energy, probability in lines[1:]:
            finite += 2 * energy**order * probability
        values.append(finite + iv.mpf([0, tail(lam, order).b]))
    return values


def phase(argument):
    """exp(-i*pi*argument); rational reductions keep full revivals exact."""
    residue = argument % 2
    quarter_turns = {
        Fraction(0): (1, 0), Fraction(1, 2): (0, -1),
        Fraction(1): (-1, 0), Fraction(3, 2): (0, 1),
    }
    if residue in quarter_turns:
        return quarter_turns[residue]
    angle = iv.pi * rational(residue)
    return iv.cos(angle), -iv.sin(angle)


def phase_numerator(scale, time_ratio, lines):
    # tau=pi*hbar/epsilon. The transitions n -> n+1 have frequencies
    # (2n+1)*scale*epsilon/hbar. Pair +n and -n exactly.
    turns = scale * time_ratio
    real_factor, imag_factor = phase(turns)
    rest = iv.mpf(1)
    for n, (_, probability) in enumerate(lines[1:], start=1):
        cosine, _ = phase(2 * n * turns)
        rest += 2 * probability * cosine
    omitted = tail(iv.pi * rational(scale), 0)
    rest += iv.mpf([-omitted.b, omitted.b])
    return rest * real_factor, rest * imag_factor


def results(sectors, tables):
    moments = [iv.mpf(0) for _ in range(3)]
    for scale, multiplicity in sectors:
        for order, value in enumerate(sector_moments(scale, tables[scale])):
            moments[order] += multiplicity * value
    partition, first, second = moments
    mean = first / partition
    heat = second / partition - mean**2
    amplitudes = {}
    for time_ratio in (Fraction(1, 2), Fraction(1), Fraction(256), Fraction(512)):
        real, imag = iv.mpf(0), iv.mpf(0)
        for scale, multiplicity in sectors:
            re, im = phase_numerator(scale, time_ratio, tables[scale])
            real += multiplicity * re
            imag += multiplicity * im
        magnitude = iv.sqrt(real**2 + imag**2) / partition
        amplitudes[time_ratio] = magnitude
    return mean, heat, amplitudes


def certify(name, interval, lower, upper):
    assert iv.mpf(lower) < interval.a and interval.b < iv.mpf(upper), (name, interval)
    print(f"{name}: ({lower}, {upper})")


def common_revival(sectors, time_ratio):
    """Unit modulus iff every occupied transition has the same phase."""
    ratios = [scale * time_ratio for scale, _ in sectors]
    return (all(r.denominator == 1 for r in ratios)
            and len({r.numerator % 2 for r in ratios}) == 1)


def main():
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled")
    tables = {scale: line_table(scale) for scale, _ in CONTROL}
    targets = (
        ("pure", PURE, ("0.72365849", "0.72365850")),
        ("control", CONTROL, ("0.41671175", "0.41671176")),
    )
    for label, sectors, heat_range in targets:
        mean, heat, amplitudes = results(sectors, tables)
        quarter = rational(Fraction(1, 4))
        assert mean.a <= quarter <= mean.b and mean.delta < iv.mpf("1e-45")
        print(f"{label} beta*U: 1/4 enclosed, width below 1e-45")
        certify(f"{label} C/k_B", heat, *heat_range)
        if label == "pure":
            certify("pure |C(tau/2)|", amplitudes[Fraction(1, 2)], "0.84089641", "0.84089642")
            assert common_revival(sectors, Fraction(1))
            assert amplitudes[1].a <= 1 <= amplitudes[1].b
        else:
            certify("control |C(tau/2)|", amplitudes[Fraction(1, 2)], "0.77589391", "0.77589392")
            certify("control |C(tau)|", amplitudes[1], "0.48852277", "0.48852278")
            certify("control |C(256*tau)|", amplitudes[256], "0.25345884", "0.25345885")
        # The slowest sector forces time_ratio to be a multiple of its
        # inverse scale. At that first candidate the common parity decides.
        first = 1 / min(scale for scale, _ in sectors)
        minimum = first if common_revival(sectors, first) else 2 * first
        assert minimum == (1 if label == "pure" else 512)
        assert common_revival(sectors, minimum)
        assert amplitudes[minimum].a <= 1 <= amplitudes[minimum].b
        print(f"{label} first full phase-magnitude revival: {minimum} tau")


if __name__ == "__main__":
    main()
