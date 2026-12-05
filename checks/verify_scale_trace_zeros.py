"""Enclose four full Weil forms from their zeros, independently of the prime side.

The unit-height triangular pulse h(u)=(1-|u|/w)_+ has w=1/5. For the probe
h(u)-h(u-D), the entire transform of its autocorrelation is

    H_D(z) = w² sinc(wz/2)^4 (2-2 cos(Dz)),  sinc(x)=sin(x)/x.

We sum H_D((rho-1/2)/i) with multiplicities at D=log(16), 2 log(16).
The control is zeta(s)(1+2*16^(-s))(1+8*16^(-s)). Its additional zeros
form two vertical progressions. Full zero-side sums already encode conductor,
gamma, prime and pole terms. There is no assumption on unknown zeta zeros.

The sibling data file is the unmodified numbered plain-text LMFDB export:
https://www.lmfdb.org/zeros/zeta/list?N=1&limit=300&format=plain
Its provenance and rigorous completeness are documented at
https://www.lmfdb.org/zeros/zeta/Source . The enlarged radius below covers
both the stored absolute error (2^-102) and the printed-decimal rounding.
Run with Python 3 and mpmath.
"""

from hashlib import sha256
from pathlib import Path

from mpmath import iv


iv.dps = 40
WIDTH = iv.mpf(1) / 5
GAP = iv.log(16)


def load_ordinates():
    data = Path(__file__).with_name("zeta_zeros_300.txt").read_bytes()
    assert sha256(data).hexdigest() == "ad95c919f77725b87e1833c7ed9656659b9ac6beef328b95729e309e38391cd6"
    uncertainty = iv.mpf(["-1e-28", "1e-28"])
    ordinates = []
    for expected_index, line in enumerate(data.decode("ascii").splitlines(), 1):
        index, decimal = line.split()
        assert int(index) == expected_index
        ordinate = iv.mpf(decimal) + uncertainty
        assert not ordinates or ordinates[-1] < ordinate
        ordinates.append(ordinate)
    assert len(ordinates) == 300
    return ordinates


def cosh(x):
    return (iv.exp(x) + iv.exp(-x)) / 2


def hat_square(z):
    argument = WIDTH * z / 2
    return WIDTH**2 * (iv.sin(argument) / argument)**4


def ordinary(ordinates, delay):
    partial = 2 * sum(hat_square(t) * (2 - 2 * iv.cos(delay * t)) for t in ordinates)
    # The Hadamard product gives sum Re(1/rho+1/(1-rho))=2+gamma-log(4pi).
    # For rho=beta+it every term >=1/(1+t²), since it is the sum of
    # beta/(beta²+t²) and (1-beta)/((1-beta)²+t²). On the critical line
    # this exact term is 1/(1/4+t²); subtract the 300 proved pairs.
    known_mass = 2 * sum(1 / (t**2 + iv.mpf(1) / 4) for t in ordinates)
    remaining_mass = 2 + iv.euler - iv.log(4 * iv.pi) - known_mass
    assert 0 < remaining_mass and remaining_mass < iv.mpf(1) / 16
    # |sin(x+iy)|, |cos(x+iy)| <= cosh(y); |Im z|<=1/2 on the strip.
    # Thus |H_D(z)| <= C/|Re z|^4. (1+t²)/t^4 decreases for t>0.
    constant = 16 / WIDTH**2 * cosh(WIDTH / 4)**4 * (2 + 2 * cosh(delay / 2))
    height = ordinates[-1].a
    error = constant * (1 + height**2) / height**4 * remaining_mass
    return partial + iv.mpf([-error.b, error.b])


def added(multiple, pairs_per_row=700):
    # For positive t=(2j+1)pi/log16, the points ±t±i/4 contribute 4 Re H(t+i/4).
    # The cosine in H equals (-1)^multiple cosh(D/4) exactly at this progression.
    delay = multiple * GAP
    multiplier = 2 - 2 * (-1)**multiple * cosh(delay / 4)
    unit = iv.pi / GAP
    partial = iv.mpf(0)
    for j in range(pairs_per_row):
        z = iv.mpc((2 * j + 1) * unit, iv.mpf(1) / 4)
        partial += 4 * multiplier * hat_square(z).real
    # Bound the rest of each row by its first term and a decreasing integral.
    denominator = 2 * pairs_per_row + 1
    power_tail = iv.mpf(1) / denominator**4 + iv.mpf(1) / (6 * denominator**3)
    constant = 16 / WIDTH**2 * cosh(WIDTH / 8)**4 * abs(multiplier)
    error = 4 * constant / unit**4 * power_tail
    return partial + iv.mpf([-error.b, error.b])


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled to check the certificate.")
    ordinates = load_ordinates()
    for multiple in (1, 2):
        base = ordinary(ordinates, multiple * GAP)
        extra = added(multiple)
        control = base + extra
        assert base.delta < iv.mpf("0.0003") and control.delta < iv.mpf("0.0003")
        # External cross-check only: the added prime weights and conductor
        # predict these changes. Neither quantity enters the zero enclosures.
        predicted_change = (6 if multiple == 1 else -3) * WIDTH * GAP
        assert extra.a < predicted_change and predicted_change < extra.b
        assert 0 < base and (0 < control if multiple == 1 else control < 0)
        print(f"D = {multiple} log 16")
        print(f"  ordinary    {base}")
        print(f"  added zeros {extra}")
        print(f"  27-state    {control}")


if __name__ == "__main__":
    main()
