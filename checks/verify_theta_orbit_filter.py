"""Exact pulse-train response of the centered theta filter on three Mellin lines.

Put L=log(16). The added factor on Re(s)=sigma has symbol
    alpha*exp(itL) + c + beta*exp(-itL),
where alpha=16^(sigma-1/2), beta=1/alpha and c=5/2 for the 27-state
control (c=2 for the balanced control). Changing sigma changes the Mellin
weight on the scale coordinate. It is an additional measurement choice.

Integer coefficient positions below stand for translates by L of one
L2-normalized smooth pulse supported in (0,L). They are orthonormal.
Thus a squared norm ratio can be computed rationally without a sampled
signal. All calculations here concern the added factor on a freely chosen
scale probe. No ordinary zeta zero or theta-record preparation is required.
"""

from fractions import Fraction as F


def apply_filter(weights, alpha, center, beta):
    positions = range(min(weights) - 1, max(weights) + 2)
    return {
        n: alpha * weights.get(n - 1, 0) + center * weights.get(n, 0)
        + beta * weights.get(n + 1, 0)
        for n in positions
    }


def train_response(length, alpha, center, beta):
    train = {j: (-1)**j for j in range(length)}
    output = apply_filter(train, alpha, center, beta)
    ratio = sum(x**2 for x in output.values()) / length
    # Interior, the multiplier is center-alpha-beta. The four boundary
    # terms give the correction after dividing by the input squared norm.
    predicted = (center-alpha-beta)**2 + (2*center*(alpha+beta)-4*alpha*beta) / length
    assert ratio == predicted
    return ratio


def check_inverse():
    # On the critical line the inverse coefficients are (2/3)*(-1/2)^|j|.
    # Their absolute sum is 2. The l1 residual bounds the operator-norm
    # error of this finite reconstruction in every unitary representation.
    for cutoff in (0, 1, 4, 16, 64):
        weights = {j: F(2, 3) * F(-1, 2)**abs(j) for j in range(-cutoff, cutoff+1)}
        residual = apply_filter(weights, 1, F(5, 2), 1)
        residual[0] -= 1
        assert sum(abs(x) for x in residual.values()) == F(2, 2**cutoff)


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled to check the filters.")
    check_inverse()
    print("N   ordinary    27-state (sigma=1/2, 1/4, 3/4)    balanced (1/2)")
    for length in (2, 8, 32, 128, 512):
        ordinary = train_response(length, F(0), F(1), F(0))
        center = train_response(length, F(1), F(5, 2), F(1))
        left = train_response(length, F(1, 2), F(5, 2), F(2))
        right = train_response(length, F(2), F(5, 2), F(1, 2))
        balanced = train_response(length, F(1), F(2), F(1))
        assert ordinary == 1 and center == F(1, 4) + F(6, length)
        assert left == right == F(17, 2*length)
        assert balanced == F(4, length)
        print(f"{length:<4} {ordinary!s:>5}        {center!s:>8} {left!s:>8} {right!s:>8}         {balanced}")


if __name__ == "__main__":
    main()
