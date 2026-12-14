"""Resolve the first-energy difference between two distant pulse locations.

This is a closed finite chain at t=4. Comparing decimal precision, chain
length and the RK4 grid is a numerical diagnostic. The universal bounds
and infinite-time conclusions are in the separate Lean proofs.
"""
from decimal import Decimal, localcontext


def require(condition, detail):
    if not condition:
        raise AssertionError(detail)


def endpoint(site, count, steps):
    zero, one = Decimal(0), Decimal(1)
    x = [zero]*count
    x[0] = x[site] = one
    dt = 4 * one / steps

    def rate(v):
        return [a*a - b*c for a, b, c in zip([zero]+v[:-1], v, v[1:]+[zero], strict=True)]

    def advance(d, h):
        return [a + h*b for a, b in zip(x, d, strict=True)]

    for _ in range(steps):
        k = rate(x)
        l = rate(advance(k, dt/2))
        m = rate(advance(l, dt/2))
        n = rate(advance(m, dt))
        x = advance([a + 2*b + 2*c + d for a, b, c, d in zip(k, l, m, n, strict=True)], dt/6)
    require(abs(sum(a*a for a in x)-2) < Decimal("2e-8"), "Energy drift")
    return x[0]**2


def gap(site, count, steps, digits):
    with localcontext() as ctx:
        ctx.prec = digits
        a, b = (endpoint(j, count, steps) for j in (site, site+1))
        return abs(a-b), float(a) == float(b)


def experiment(site):
    small, _ = gap(site, 14, 512, 55)
    fine, rounded_same = gap(site, 14, 1024, 55)
    wider, _ = gap(site, 20, 1024, 55)
    precise, _ = gap(site, 14, 1024, 75)
    require(fine > 0, "Unresolved decimal gap")
    require(abs(small/fine-1) < Decimal("0.001"), "Grid sensitivity")
    require(abs(wider/fine-1) < Decimal("1e-9"), "Truncation sensitivity")
    require(abs(precise/fine-1) < Decimal("1e-12"), "Precision sensitivity")
    print(f"sites {site} and {site+1}  energy gap {fine:.6E}  same after binary64 rounding {rounded_same}")
    return fine, rounded_same


if __name__ == "__main__":
    early, first = experiment(5)
    late, last = experiment(8)
    require(early > late and not first and last, "Expected a change of resolution")
