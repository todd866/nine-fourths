"""Exact reciprocal Gibbs traces with signed and unsigned level counts.

On the grid k/m take even weights b[k]/2, periodic in k modulo N=m².
The spatial period is m. Poisson summation gives Fourier weights on the
same grid via the unitary N-point DFT. A fixed vector therefore has exact
Gaussian reciprocity at every positive temperature. The ground multiplicity
is b[0]/2; the scalar multiplicity of a positive squared energy is b[k].

The N=4 control has a unique ground and integral scalar multiplicities.
For comparison we enumerate every such reciprocal vector on three grids.
Only finite DFTs are tested here; the infinite state-counting theorem needs
positive definiteness and the subgroup argument in the accompanying guide.
"""

from itertools import product
from math import isqrt


def fixed_by_fourier(weights, prime):
    """Test the DFT using integer arithmetic at a primitive Nth root.

    For N a power of prime p, Phi_N(X) is the sum of X^(j*N/p) for
    0 <= j < p. A polynomial of degree < N is divisible by Phi_N exactly
    when its coefficient vector consists of p identical contiguous blocks.
    """
    size = len(weights)
    root = isqrt(size)
    assert root**2 == size
    power = size
    while power % prime == 0:
        power //= prime
    assert power == 1
    block = size // prime
    for frequency, wanted in enumerate(weights):
        coefficients = [0] * size
        for k, weight in enumerate(weights):
            coefficients[(frequency * k) % size] += weight
        coefficients[0] -= root * wanted
        if any(c != coefficients[j % block] for j, c in enumerate(coefficients)):
            return False
    return True


def enumerate_reciprocal(size, prime):
    """Exhaust all nonnegative integral *scalar* counts on this grid.

    Unitarily fixed nonnegative weights obey b[k] <= sum(b)/sqrt(N) = b[0]
    by the triangle inequality. We fix b[0]=2 for a unique true ground.
    Evenness then leaves only floor(N/2) choices among {0,1,2}.
    """
    fixed = []
    for half in product(range(3), repeat=size // 2):
        weights = (2,) + half
        weights += tuple(weights[min(k, size - k)] for k in range(len(weights), size))
        if sum(weights) == 2 * isqrt(size) and fixed_by_fourier(weights, prime):
            fixed.append(weights)
    return fixed


def main():
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled")
    control = (2, 1, 0, 1)
    assert fixed_by_fourier(control, 2)
    assert control[0] // 2 == 1
    # At positive q=k/2 the +/- labels combine to the scalar count below.
    for k in range(1, 25):
        expected = 1 if k % 2 else (2 if k % 4 == 0 else 0)
        assert control[k % 4] == expected
    assert control[1] % 2 == 1  # The signed q=1/2 mass is exactly 1/2.
    print("Four-residue control: unique ground, scalar multiplicities 0/1/2,")
    print("  signed mass 1/2 at q=1/2; exactly Fourier-fixed.")

    for size, prime in ((4, 2), (9, 3), (16, 2)):
        all_fixed = enumerate_reciprocal(size, prime)
        integer_signed = [w for w in all_fixed if all(b % 2 == 0 for b in w)]
        unit_comb = tuple(2 if k % isqrt(size) == 0 else 0 for k in range(size))
        assert integer_signed == [unit_comb]
        if size == 4:
            assert set(all_fixed) == {unit_comb, control}
        print(f"N={size}: {len(all_fixed)} unsigned-integer reciprocal spectra;"
              f" {len(integer_signed)} with integer signed masses (unit comb).")


if __name__ == "__main__":
    main()
