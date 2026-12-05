"""Finite count-inversion and passivity tests. No zero ordinates enter the calculations."""
from math import exp, floor, log, pi, sqrt
import numpy as np
from scipy.special import digamma
from verify_forward_record_pulses import continued_unit_count, counted_sectors

SIGMA = 5/8


def inverse_count(limit):
    # Invert the ordinary step multiplicities by proper-divisor subtraction.
    h = np.zeros(limit + 1, dtype=np.int64)
    h[1] = 1
    for n in range(1, limit // 2 + 1):
        if h[n]:
            h[2*n::n] -= h[n]
    return h


def inverse_control(h):
    # Solve (I + 10 D_16 + 16 D_256) g = h, one occupied rank at a time.
    sectors = counted_sectors(True)
    assert sectors.pop(1) == 1
    g = h.copy()
    limit = len(g)-1
    for n in range(1, limit//min(sectors)+1):
        for r, copies in sectors.items():
            if n*r <= limit:
                g[n*r] -= copies*g[n]
    recovered = g.copy()
    for r, copies in sectors.items():
        recovered[r::r] += copies*g[1:limit//r+1]
    assert np.array_equal(recovered, h)
    return g


def energies(h, limit):
    # Prefix signal is constant on [log n,log(n+1)); the integral stops at log(limit).
    n = np.arange(1, limit+1,dtype=float)
    weights = n**(-2*SIGMA)
    increments = -weights[:-1] * np.expm1(-2*SIGMA*np.log1p(1/n[:-1])) / (2*SIGMA)
    signal = h[1:limit+1].astype(float)
    prefix = np.cumsum(signal)
    return np.dot(signal**2,weights),np.dot(prefix[:-1]**2,increments)


def passivity_point():
    L = log(16)
    s = np.array([0.70 + 1j*pi/L])
    scores = []
    for density, order in [(0.4, 7), (0.9, 10)]:
        Z, derivative = continued_unit_count(s,density=density,order=order)
        bare = (1/s + 1/(s-1) - log(pi)/2 + digamma(s/2)/2 + derivative/Z)[0]
        # The symmetric determinant is 16^(s-1/2) times the readout polynomial.
        sectors = counted_sectors(True)
        A = sum(w*np.exp(-s*log(r)) for r,w in sectors.items())
        dA = sum(-w*log(r)*np.exp(-s*log(r)) for r,w in sectors.items())
        dressed = bare + L + (dA/A)[0]
        correction = -2*L*np.sinh(0.2*L)/(2.5-2*np.cosh(0.2*L))
        assert abs(dressed.real-bare.real-correction)<1e-11
        scores.append((bare.real, dressed.real))
    assert np.max(np.abs(np.subtract(*scores))) < 1e-10
    bare, control = scores[-1]
    assert 0.001 < bare < 0.02 and control < -10
    print(f"Re(completed log derivative), s=0.70+i*pi/log(16): {bare:.9f}, {control:.9f}")


def main():
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    h = inverse_count(16**5)
    g = inverse_control(h)
    print("Cutoff  bare diagonal / coherent    control diagonal / coherent")
    for j in (2,3,4,5):
        limit = 16**j
        assert h[limit] == 0
        assert g[limit] == (-1)**j*(8**(j+1)-2**(j+1))//6
        ed,ec = energies(h,limit)
        fd,fc = energies(g,limit)
        print(f"{limit:7d}     {ed:.7f} / {ec:.7f}      {fd:.7f} / {fc:.7f}")
    assert ed < 1 + 1/(2*SIGMA-1) and fd > 50 and fc > ec
    # Independent direct check of the Gram matrix for the coherent response.
    n = np.arange(1,65)
    kernel = (np.maximum.outer(n,n).astype(float)**(-2*SIGMA)-64**(-2*SIGMA))/(2*SIGMA)
    for values in (h,g):
        v = values[1:65]
        assert abs(v @ kernel @ v - energies(values,64)[1]) < 1e-12
    primes = [p for p in range(2,1001) if all(p%d for d in range(2,floor(sqrt(p))+1))]
    print("Prime cutoff  mean-square gain  supremum amplitude gain")
    for cutoff in (11,97,997):
        a = np.array([p**(-SIGMA) for p in primes if p<=cutoff])
        average, peak = exp(np.log1p(a*a).sum()), exp(np.log1p(a).sum())
        print(f"{cutoff:5d}          {average:.7f}         {peak:.7f}")
    passivity_point()


if __name__=='__main__':
    main()
