# Synthetic Validation Results for the H1 Triad Separating-Test Pipeline

**Protocol:** Executed strictly under the frozen specification in [PREREGISTRATION.md](PREREGISTRATION.md) (`alpha = 0.01` two-sided, `|z| >= 3.0`, `N_T = 2,000` canonical closed triads, `B = 500` surrogates per null ensemble).  
**Command:** `PYTHONPATH=turbulence-ninefourths/h1-dns python3 turbulence-ninefourths/h1-dns/run_validation.py`  
**Total wall-clock runtime (CPU only):** `94.16 s` (`93.67 s` for the $N = 48$ DNS; `< 0.5 s` for all triad analyses and surrogate ensembles).  
**Machine-readable output:** [validation_summary.json](validation_summary.json)

---

## Summary Table

| Validation | Grid & Band | $E$ | $\Pi_{\text{mid}}$ | $T_S = \langle \hat{s}(t)\rangle$ | $z_{\text{phase}}$ ($p_{\text{phase}}$) | $z_{\text{sign}}$ ($p_{\text{sign}}$) | $T_{\text{band}}$ ($p_{\text{phase}}$) | $b^2_{\parallel}$ ($z$) | $b^2_{\perp}$ ($z$) | Verdict |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---|
| **(a) Random-phase Gaussian** | $32^3$, $k\in[2,10]$ | $1.000$ | $-6.83\times 10^{-3}$ | $+1.38\times 10^{-3}$ | $+1.59$ ($0.1118$) | $+1.58$ ($0.1058$) | $+3.32\times 10^{-7}$ ($0.2954$) | $2.56\times 10^{-4}$ ($-0.42$) | $3.79\times 10^{-4}$ ($-0.26$) | **NULL** |
| **(b) Imposed triad coupling** | $32^3$, $k\in[2,10]$ | $1.000$ | $+1.82\times 10^{-3}$ | $+1.73\times 10^{-2}$ | $+19.88$ ($0.0020$) | $+15.78$ ($0.0020$) | $+4.70\times 10^{-3}$ ($0.0020$) | $0.217$ ($+418.1$) | $0.252$ ($+528.6$) | **DETECTED** |
| **(c) Forced 3D NS DNS ($t=8.0$)** | $48^3$, $k\in[3,14]$ | $1.111$ | $+4.79\times 10^{-2}$ | $-6.14\times 10^{-4}$ | $-0.69$ ($0.4850$) | $-0.68$ ($0.4830$) | $-9.43\times 10^{-9}$ ($0.8723$) | $1.09\times 10^{-4}$ ($-0.79$) | $2.29\times 10^{-4}$ ($-0.47$) | **NULL** |

---

## Detailed Breakdown

### (a) Random-Phase Solenoidal Gaussian Field ($N = 32$, $E(k) \propto k^{-5/3}$)
- **Result: NULL (passes negative-control calibration).**
- Exact two-point sign-symmetric mean: $\mathbb{E}_{\{\pm u\}}[T_S] = 6.51 \times 10^{-19}$ (machine zero).
- Both primary $T_S$ ($p_{\text{phase}} = 0.1118$, $p_{\text{sign}} = 0.1058$) and co-primary $T_{\text{band}}$ ($p_{\text{phase}} = 0.2954$, $p_{\text{sign}} = 0.3034$) fall cleanly inside the phase-randomised and sign-symmetric null uncertainty bounds ($S \approx 0$).
- Both squared bicoherences sit at the $1/N_T = 5 \times 10^{-4}$ random-phase floor ($b^2_\parallel = 2.56 \times 10^{-4}$, $b^2_\perp = 3.79 \times 10^{-4}$).

### (b) Spectrum-Matched Imposed Triad Phase Coupling ($N = 32$)
- **Result: DETECTED (passes positive-control sensitivity gate).**
- Locked `1,151` unique $k_2$ modes in ascending $|k_2|$ order while preserving every mode's energy $|\hat{u}(k)|^2$ identically: $\max_k \bigl||\hat{u}_{\text{coupled}}(k)|^2 - |\hat{u}_{\text{gauss}}(k)|^2\bigr| = 1.08 \times 10^{-18}$.
- Primary $T_S = +1.73 \times 10^{-2}$ ($\|\bar{\widehat{S}}\|_F = 2.45 \times 10^{-2}$) rejects both null ensembles at the minimum attainable $p = 1/501 = 0.0020$ ($z_{\text{phase}} = +19.88$, $z_{\text{sign}} = +15.78$).
- Co-primary band-averaged commutator $T_{\text{band}} = +4.70 \times 10^{-3}$ also rejects both nulls at $p = 0.0020$ ($z_{\text{phase}} = +8140$, $z_{\text{sign}} = +5248$), and squared bicoherence rises three orders of magnitude above the null floor ($b^2_\parallel = 0.217$, $b^2_\perp = 0.252$).

### (c) Forced 3D Pseudo-Spectral Navier–Stokes DNS ($N = 48$)
- **Simulation parameters & stationary physics:**
  - $N = 48$, dealiased $2/3$-rule ($k_{\max} = 15$), $\nu = 0.018$, constant-power isotropic forcing $\varepsilon_{\text{force}} = 0.30$ on $1 \le |k| \le 2$, RK4 with exact viscous integrating factor, $\Delta t = 0.005$, `1,600` steps ($T = 8.00$, **5.57 eddy turnovers**), CPU time `93.67 s`.
  - Stationary turbulence checks: final kinetic energy $E = 1.1108$, viscous dissipation $\varepsilon = 0.3426 \approx \varepsilon_{\text{force}}$, Taylor-microscale Reynolds number $R_\lambda = 36.5$, Kolmogorov resolution $k_{\max}\eta = 1.03$ (well-resolved), and strictly positive forward energy cascade across the band midpoint $\Pi(|k|^2 \le 72) = +0.0479$ (second-half mean $+0.0478$).
- **Pre-registered assay result: NULL across all 4 stationary snapshots.**

| Snapshot | $t$ | $\Pi(|k|^2 \le 72)$ | $T_S$ | $z_{\text{phase}}$ ($p_{\text{phase}}$) | $z_{\text{sign}}$ ($p_{\text{sign}}$) | $T_{\text{band}}$ ($p_{\text{phase}}$) | $b^2_\parallel$ ($z$) | $b^2_\perp$ ($z$) | Verdict |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---|
| 0 | $4.00$ | $+0.0247$ | $+4.44\times 10^{-4}$ | $+0.69$ ($0.5170$) | $+0.55$ ($0.5928$) | $-3.70\times 10^{-7}$ ($0.2355$) | $6.08\times 10^{-4}$ ($+0.13$) | $7.25\times 10^{-4}$ ($+0.45$) | **NULL** |
| 1 | $5.33$ | $+0.0345$ | $-9.94\times 10^{-4}$ | $-1.25$ ($0.2156$) | $-1.13$ ($0.2635$) | $-6.08\times 10^{-7}$ ($0.1677$) | $5.06\times 10^{-4}$ ($+0.02$) | $5.60\times 10^{-4}$ ($+0.08$) | **NULL** |
| 2 | $6.67$ | $+0.0483$ | $+1.25\times 10^{-3}$ | $+1.51$ ($0.1417$) | $+1.45$ ($0.1417$) | $+1.42\times 10^{-7}$ ($0.4311$) | $7.50\times 10^{-4}$ ($+0.50$) | $1.27\times 10^{-5}$ ($-1.01$) | **NULL** |
| 3 (final) | $8.00$ | $+0.0479$ | $-6.14\times 10^{-4}$ | $-0.69$ ($0.4850$) | $-0.68$ ($0.4830$) | $-9.43\times 10^{-9}$ ($0.8723$) | $1.09\times 10^{-4}$ ($-0.79$) | $2.29\times 10^{-4}$ ($-0.47$) | **NULL** |

- **Honest physical interpretation of the (c) null:**
  1. Despite a verified, stationary forward energy cascade ($\Pi > 0$ on all four snapshots), the pre-registered per-triad separating test $T_S$, band-averaged $T_{\text{band}}$, and single-snapshot squared bicoherence $b^2_\parallel, b^2_\perp$ are **not statistically distinguishable from phase-randomised or sign-symmetric surrogates** at $N = 48$ ($R_\lambda = 36.5$, $N_T = 2{,}000$).
  2. Two physical factors are expected to suppress signal-to-noise in this small DNS: (i) at $R_\lambda = 36.5$ with $k_{\max}\eta = 1.03$, the band $k \in [3, 14]$ corresponds to $k\eta \in [0.21, 0.96]$, i.e. the viscous/dissipation range rather than a developed inertial range; and (ii) in 3D turbulence, total cascade flux $\Pi$ sums coherently over $O(N^6)$ triads while individual triad phase biases are small ($\sim 10^{-3}\text{--}10^{-2}$) and opposite- vs. same-helicity in-plane triads partially cancel under uniform sampling of $N_T = 2{,}000$ triads (where the $b^2$ noise floor is $1/N_T = 5 \times 10^{-4}$).
  3. In keeping with [PREREGISTRATION.md](PREREGISTRATION.md), the decision rule is **not** modified after seeing (c); the same frozen rule will be run unmodified on the high-$R_\lambda$ JHTDB `isotropic1024coarse` inertial range ($R_\lambda \approx 433$, $k \in [4, 24]$), where a null result will transparently weaken H1.
