"""Finite-prefix controls for the full squared signal bound."""
from decimal import MIN_EMIN, Decimal as D, Underflow, localcontext

from verify_boundary_readout import energies, require, total, trajectory


def signal_prefix(k, r, s, horizon, precision):
    """Compare unthresholded boundary energies on this finite horizon only."""
    require(k < r < s and horizon > k, ("signal indices", k, r, s, horizon))
    with localcontext() as ctx:
        ctx.prec = precision
        ctx.Emin = MIN_EMIN
        ctx.traps[Underflow] = True
        records = []
        for j in (r, s):
            state = [D(1)] + [D(0)] * (2*(s+horizon+2)-1)
            state[2*j+1] = D(1)
            require(total(state) == 2, ("signal input", j))
            records.append(energies(trajectory(state, horizon)))
        x, y = records
        require(x[:k+1] == y[:k+1], ("early signal", k, r, s))
        raw = soft = D(0)
        bound = D(1) / (k+1)
        for n, (u, v) in enumerate(zip(x, y, strict=True)):
            # The smooth response R/(1+R) is 1-Lipschitz on nonnegative R.
            raw += (u-v)**2
            soft += (u/(1+u) - v/(1+v))**2
            require(0 <= soft <= raw <= bound, ("signal budget", n, soft, raw, bound))
        require(x[-1] != y[-1] and 0 < soft < raw, ("unresolved signals", k, precision))
        return abs(x[-1]-y[-1]), raw, soft


def check_signal():
    print("k  cells  last tick  final raw gap  sum of squared gaps  smooth sum  1/(k+1)")
    for k, r, s, horizon in ((0, 1, 3, 8), (2, 3, 5, 14), (4, 5, 7, 18),
                              (6, 7, 9, 22), (7, 9, 11, 26)):
        row = signal_prefix(k, r, s, horizon, 160)
        repeat = signal_prefix(k, r, s, horizon, 220)
        for x, y in zip(row, repeat, strict=True):
            require(abs(x-y) < y*D("1e-65"), ("signal precision", k, x, y))
        gap, raw, soft = row
        print(f"{k}  {r},{s}  {horizon:7d}  {gap:.8E}  {raw:.8E}  {soft:.8E}  {D(1)/(k+1):.6f}")


if __name__ == "__main__":
    check_signal()
