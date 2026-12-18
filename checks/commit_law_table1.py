# Run: uv run --with scipy --with numpy python -I checks/commit_law_table1.py  (writes table1.json in the working directory)
"""Table 1 of Coherence Time recomputed: paper formula, and the exact alignment-set
probability under the paper's own i.i.d. von Mises closure (Monte Carlo)."""
import math, json, numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq
from scipy.special import i0e, i1e

def kappa_of(r): return brentq(lambda k: i1e(k)/i0e(k) - r, 1e-9, 100)
def p1(eps, k):
    return quad(lambda t: math.exp(k*(math.cos(t)-1))/(2*math.pi*i0e(k)), -eps/2, eps/2, epsabs=1e-13)[0]

rng = np.random.default_rng(20261218)
def mc(M, k, eps, n=4_000_000, chunk=500_000):
    """P(all M phases within eps/2 of their circular mean), phases iid von Mises(k)
    about a common centre (k=0: uniform, the free prime flow's Haar measure).
    Also P(all within eps/2 of phase of module 1) (anchored) and of the fixed centre."""
    hm = ha = hc = 0; tot = 0
    while tot < n:
        x = rng.vonmises(0.0, k, size=(chunk, M)) if k > 0 else rng.uniform(-math.pi, math.pi, (chunk, M))
        mbar = np.angle(np.exp(1j*x).sum(1))
        dev = np.abs(np.angle(np.exp(1j*(x - mbar[:, None]))))
        hm += (dev.max(1) <= eps/2).sum()
        dev1 = np.abs(np.angle(np.exp(1j*(x - x[:, :1]))))
        ha += (dev1.max(1) <= eps/2).sum()
        hc += (np.abs(x).max(1) <= eps/2).sum()
        tot += chunk
    return hm/tot, ha/tot, hc/tot, tot

rows = [('Base case',8,.75,math.pi/2,126,39),('Lower M',6,.75,math.pi/2,126,25),
        ('Higher M',10,.75,math.pi/2,126,61),('Lower r',8,.65,math.pi/2,126,75),
        ('Higher r',8,.85,math.pi/2,126,19),('Narrower eps',8,.75,math.pi/3,126,105),
        ('Faster lambda',8,.75,math.pi/2,189,26)]
out = []
for name, M, r, eps, lam, pub in rows:
    k = kappa_of(r); q = p1(eps, k)
    tau07 = 1000*q**(-0.7*(M-1))/lam
    tau10 = 1000*q**(-(M-1))/lam
    Pm, Pa, Pc, n = mc(M, k, eps)
    se = math.sqrt(Pm*(1-Pm)/n)
    row = dict(name=name, M=M, r=r, eps=eps, lam=lam, published_ms=pub, kappa=k, p1=q,
               paper_P_alpha07=q**(0.7*(M-1)), paper_tau_alpha07_ms=tau07,
               paper_P_alpha1=q**(M-1), paper_tau_alpha1_ms=tau10,
               exact_P_meanphase=Pm, exact_P_se=se, exact_P_anchored=Pa, exact_P_fixedcentre=Pc,
               ratio_exact_over_p1Mminus1=Pm/q**(M-1),
               kac_tau_exact_ms=1000/(lam*Pm),
               min_interval_dwell30_ms=30/Pm, max_dwell_for_paper_tau_ms=tau07*Pm)
    out.append(row)
    print(f"{name:14s} M={M:2d} r={r} eps={eps:.4f} k={k:.4f} p1={q:.4f} pub={pub:4d} paper(a=.7)={tau07:7.2f} "
          f"paper(a=1)={tau10:7.2f} Pexact={Pm:.5f}±{se:.5f} P/p1^(M-1)={Pm/q**(M-1):.3f} "
          f"Kac(exact P)={1000/(lam*Pm):7.2f}ms  30/P={30/Pm:7.1f}ms  Pa={Pa:.5f} Pc={Pc:.5f}")
# uniform (kappa = 0): prime flow Haar
uni = []
for M in [4, 6, 8, 10, 12]:
    for eps in [math.pi/2, math.pi/3]:
        Pm, Pa, Pc, n = mc(M, 0, eps, n=20_000_000, chunk=1_000_000)
        eta = eps/2
        uni.append(dict(M=M, eps=eps, mc_meanphase=Pm, mc_anchored=Pa, mc_fixed=Pc,
                        arc_exact=M*(eta/math.pi)**(M-1), anchored_exact=(eta/math.pi)**(M-1),
                        fixed_exact=(eta/math.pi)**M, paper_kappa0=(eps/(2*math.pi))**(M-1)))
        print(f"uniform M={M:2d} eps={eps:.3f}: meanphase={Pm:.3e} anchored={Pa:.3e} (exact {(eta/math.pi)**(M-1):.3e}) "
              f"some-arc exact={M*(eta/math.pi)**(M-1):.3e} paper p1^(M-1)={(eps/(2*math.pi))**(M-1):.3e}")
json.dump(dict(table=out, uniform=uni), open('table1.json', 'w'), indent=1)

# --- some-arc check and free-flow coherence ---
import math, numpy as np
rng = np.random.default_rng(1)
for M, eta in [(4, math.pi/4), (6, math.pi/4), (8, math.pi/4), (6, math.pi/6)]:
    hit = 0; n = 0
    for _ in range(20):
        x = np.sort(rng.uniform(0, 2*math.pi, (1_000_000, M)), axis=1)
        gaps = np.diff(np.concatenate([x, x[:, :1] + 2*math.pi], axis=1), axis=1)
        hit += ((2*math.pi - gaps.max(1)) <= 2*eta).sum(); n += x.shape[0]
    print(f"M={M} eta={eta:.4f} MC={hit/n:.4e} formula={M*(eta/math.pi)**(M-1):.4e}")
for M in [6, 8, 10]:
    x = rng.uniform(0, 2*math.pi, (1_000_000, M)); r = np.abs(np.exp(1j*x).mean(1))
    print(f"free flow M={M}: mean r_inter = {r.mean():.3f}, P(r>=0.75) = {(r>=0.75).mean():.2e}")
