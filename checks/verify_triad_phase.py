#!/usr/bin/env python3
"""Exact check: a three-mode relation that no single mode and no pair of modes shows.

Model: the Galerkin truncation of the Burgers equation  u_t + u u_x = 0  (viscosity is linear and
plays no part here) to the Fourier modes +-2, +-3, +-5, which form exactly one triad, 2 + 3 = 5.
Write  u_k = a_k exp(i phi_k)  with fixed amplitudes a_k.  The nonlinear term is
    N_k = -(i k / 2) * sum_{p+q=k} u_p u_q ,        d|u_k|^2/dt = 2 Re(conj(u_k) N_k).

Two preparations.  Draw phi_2 and phi_3 independently and uniformly, and set
    phi_5 = phi_2 + phi_3 - s * (quarter turn),   s = +1 or -1,
so that the triad phase  theta = phi_2 + phi_3 - phi_5  is +pi/2 or -pi/2.

Checked here, exactly:
 (1) Statistics.  With phases on a cyclic group Z_M (M = 4, 8, 12), in both preparations every
     single phase is uniform and every PAIR of phases is uniform on Z_M x Z_M.  So the two
     preparations agree on every one-mode and every two-mode statistic.  Their three-mode
     distributions have disjoint supports.  (The same holds for continuous uniform phases:
     phi_5 is phi_2 plus an independent uniform shift, and likewise with 2 and 3 exchanged.)
 (2) Transfer.  For every state of preparation s (M = 4, where exp(i phi) is 1, i, -1 or -i and
     the arithmetic is exact over the Gaussian rationals):
         d|u_5|^2/dt = +10 s a_2 a_3 a_5,   d|u_2|^2/dt = -4 s a_2 a_3 a_5,
         d|u_3|^2/dt =  -6 s a_2 a_3 a_5,   and the three sum to zero.
     So the direction of the energy transfer is the sign s, which no one-mode or two-mode
     statistic contains.
 (3) Full synchronisation shortens the description.  On modes 1..K, if every triad phase
     phi_p + phi_q - phi_{p+q} has one common value c, then phi_k = k phi_1 - (k-1) c: the K
     phases are fixed by two numbers.  Counted exhaustively for K = 4, 5 and M = 4.

This is a classical example.  It shows that a relation visible only to the whole is not by
itself a quantum signature.
"""
import itertools
import sys
from fractions import Fraction as Fr

UNIT = {0: (Fr(1), Fr(0)), 1: (Fr(0), Fr(1)), 2: (Fr(-1), Fr(0)), 3: (Fr(0), Fr(-1))}  # exp(i phi), quarter turns


def cmul(x, y):
    return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def conj(x):
    return (x[0], -x[1])


def check_statistics(M):
    q = M // 4
    supports = {}
    for s in (+1, -1):
        states = [(p2, p3, (p2 + p3 - s * q) % M) for p2 in range(M) for p3 in range(M)]
        for a, b in ((0, 1), (0, 2), (1, 2)):
            table = {}
            for st in states:
                table[(st[a], st[b])] = table.get((st[a], st[b]), 0) + 1
            assert len(table) == M * M and set(table.values()) == {1}, (M, s, a, b)
        for a in range(3):
            counts = [sum(1 for st in states if st[a] == v) for v in range(M)]
            assert counts == [M] * M
        supports[s] = set(states)
    assert not (supports[+1] & supports[-1])
    return len(supports[+1])


def rates(amps, phases):
    """d|u_k|^2/dt for k = 2, 3, 5 in the three-mode truncation; phases in quarter turns."""
    u = {}
    for k in (2, 3, 5):
        e = UNIT[phases[k] % 4]
        u[k] = (amps[k] * e[0], amps[k] * e[1])
        u[-k] = conj(u[k])
    out = {}
    for k in (2, 3, 5):
        tot = (Fr(0), Fr(0))
        for p in u:
            qq = k - p
            if qq in u:
                t = cmul(u[p], u[qq])
                tot = (tot[0] + t[0], tot[1] + t[1])
        n_k = cmul((Fr(0), Fr(-k, 2)), tot)          # -(i k / 2) * sum
        out[k] = 2 * cmul(conj(u[k]), n_k)[0]
    return out


def check_transfer():
    amps = {2: Fr(3), 3: Fr(2), 5: Fr(7, 5)}
    prod = amps[2] * amps[3] * amps[5]
    n = 0
    for s in (+1, -1):
        for p2 in range(4):
            for p3 in range(4):
                r = rates(amps, {2: p2, 3: p3, 5: (p2 + p3 - s) % 4})
                assert r[5] == 10 * s * prod and r[2] == -4 * s * prod and r[3] == -6 * s * prod
                assert r[2] + r[3] + r[5] == 0
                n += 1
    return n


def check_full_sync(K, M=4):
    triads = [(p, q) for p in range(1, K) for q in range(p, K) if p + q <= K]
    synced = 0
    for ph in itertools.product(range(M), repeat=K):
        vals = {(ph[p - 1] + ph[q - 1] - ph[p + q - 1]) % M for p, q in triads}
        if len(vals) == 1:
            c = vals.pop()
            assert all(ph[k - 1] == (k * ph[0] - (k - 1) * c) % M for k in range(1, K + 1))
            synced += 1
    assert synced == M * M
    return synced, M ** K, len(triads)


def main():
    for M in (4, 8, 12):
        n = check_statistics(M)
        print(f"statistics M={M:2d}: {n} states per preparation; every single phase and every pair uniform in"
              f" both; three-mode supports disjoint")
    n = check_transfer()
    print(f"transfer: {n} states; d|u_5|^2/dt = +10 s a2 a3 a5, d|u_2|^2/dt = -4 s a2 a3 a5,"
          f" d|u_3|^2/dt = -6 s a2 a3 a5; sum zero; direction = s")
    for K in (4, 5):
        synced, total, nt = check_full_sync(K)
        print(f"full sync K={K}: {synced} of {total} phase assignments have one common value on all {nt} triads;"
              f" each is fixed by (phi_1, c)")
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    sys.exit(main())
