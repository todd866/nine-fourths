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

---

## Amendment 1 (4 Dec 2026 — Channel Instrumentation & 3D Co-Primary Statistic $T_{S,\perp}$)

**Protocol:** Executed strictly under Amendment 1 of [PREREGISTRATION.md](PREREGISTRATION.md) ($\alpha = 0.01$ two-sided, $|z| \ge 3.0$, $B = 500$ phase-randomised and $B = 500$ Rademacher sign-symmetric surrogates). Every original statistic ($T_S$, $T_{\text{band}}$, $b^2_\parallel$, $b^2_\perp$, and original verdicts) is preserved bit-for-bit unchanged and reported alongside the Amendment 1 co-primary 3D separating statistic
$$T_{S,\perp} = \langle \hat{s}_\perp(t) \rangle = \bigl\langle \operatorname{Whole.separatingTest}(\widehat{M}_2, \widehat{M}_1, \widehat{M}_3)_{01} \bigr\rangle = \bigl\langle -4\,\hat{y}_I(t)\,|\widehat{T}_\parallel(t)|^2 \bigr\rangle$$
and the instrumented per-triad transfer channels: $\hat{t}_R$ (in-plane transfer into $k_2$ is $2\hat{t}_R$), $\hat{y}_I$ (primary 3D out-of-plane transfer into $k_2$ is $-2\hat{y}_I = -\widehat{M}_{2,11}$), complementary 3D out-of-plane transfer $-2\hat{y}'_I$, full normalised triad transfer into $k_2$ ($\widehat{\mathcal{T}}_{k_2} = 2\hat{t}_R - 2\hat{y}_I - 2\hat{y}'_I$), $\hat{s} = 4\hat{t}_R|\hat{Y}|^2$, and $\hat{s}_\perp = -4\hat{y}_I|\widehat{T}_\parallel|^2$.  
**Total wall-clock runtime (CPU only):** `634.9 s` (`146.8 s` for original $T = 8.0$ DNS + `475.5 s` for longer $T = 20.0$ 20-snapshot DNS + `12.6 s` for all triad analyses and surrogate ensembles).  
**Machine-readable output:** [validation_summary.json](validation_summary.json)

### A1 Summary Table (Original $T_S$ vs. Amendment 1 $T_{S,\perp}$)

| Validation | Grid, Band, Sampling | $R_\lambda$ | $k_{\max}\eta$ | $\Pi_{\text{mid}}$ | Original $T_S$ ($z_{\text{ph}}$ / $z_{\text{sg}}$, $p_{\text{ph}}$) | Original Verdict | Amendment 1 $T_{S,\perp}$ ($z_{\text{ph}}$ / $z_{\text{sg}}$, $p_{\text{ph}}$ / $p_{\text{sg}}$) | Amendment 1 Verdict |
|---|---|---:|---:|---:|---|---:|---|---|
| **(a) Random-phase Gaussian** | $32^3$, $k\in[2,10]$, 1 snap, $N_T=2{,}000$ | — | — | $-6.83\times 10^{-3}$ | $+1.38\times 10^{-3}$ ($+1.59$ / $+1.58$, $0.1118$) | **NULL** | $-2.11\times 10^{-4}$ ($-0.29$ / $-0.46$, $0.7964$ / $0.6906$) | **NULL** |
| **(b) Imposed triad coupling** | $32^3$, $k\in[2,10]$, 1 snap, $N_T=2{,}000$ | — | — | $+1.82\times 10^{-3}$ | $+1.73\times 10^{-2}$ ($+19.88$ / $+15.78$, $0.0020$) | **DETECTED** | $+9.41\times 10^{-3}$ ($+16.77$ / $+13.55$, $0.0020$ / $0.0020$) | **DETECTED** |
| **(c) DNS final ($t=8.0$)** | $48^3$, $k\in[3,14]$, 1 snap, $N_T=2{,}000$ | $36.5$ | $1.03$ | $+4.79\times 10^{-2}$ | $-6.14\times 10^{-4}$ ($-0.69$ / $-0.68$, $0.4850$) | **NULL** | $-1.80\times 10^{-4}$ ($-0.25$ / $-0.29$, $0.8343$ / $0.7605$) | **NULL** |
| **(c) DNS 4-snap ens ($t\in[4,8]$)** | $48^3$, $k\in[3,14]$, 4 snaps, $N_T=2{,}000$ | $36.5$ | $1.03$ | $+3.88\times 10^{-2}$ | $+2.22\times 10^{-5}$ ($+0.13$ / $+0.06$, $0.9281$) | **NULL** | $+2.94\times 10^{-4}$ ($+0.98$ / $+1.07$, $0.3214$ / $0.2834$) | **NULL** |
| **(c-long) DNS 20-snap ($2\text{k}$)** | $48^3$, $k\in[3,14]$, 20 snaps, $N_T=2{,}000$ | $42.0$ | $1.07$ | $+4.06\times 10^{-2}$ | $+3.81\times 10^{-4}$ ($+2.03$ / $+2.08$, $0.0399$) | **NULL** | $+1.50\times 10^{-4}$ ($+1.31$ / $+1.31$, $0.1976$ / $0.1936$) | **NULL** |
| **(c-long) DNS 20-snap ($10\text{k}$)** | $48^3$, $k\in[3,14]$, 20 snaps, $N_T=10{,}000$ | $42.0$ | $1.07$ | $+4.06\times 10^{-2}$ | $+8.39\times 10^{-5}$ ($+1.02$ / $+0.96$, $0.2874$) | **NULL** | $+1.74\times 10^{-4}$ ($+3.13$ / $+3.38$, $0.0020$ / $0.0020$) | **DETECTED** |
| **(c-long) DNS final ($t=20.0$, $10\text{k}$)** | $48^3$, $k\in[3,14]$, 1 snap, $N_T=10{,}000$ | $42.0$ | $1.07$ | $+3.78\times 10^{-2}$ | $-2.35\times 10^{-4}$ ($-0.61$ / $-0.63$, $0.5409$) | **NULL** | $+2.01\times 10^{-4}$ ($+0.85$ / $+0.82$, $0.4172$ / $0.3852$) | **NULL** |

### A1 Per-Triad Channel Distributions and Surrogate Means

#### (a) Random-Phase Solenoidal Gaussian Field ($32^3$, $k \in [2, 10]$, $N_T = 2{,}000$) — **NULL**
Exact two-point sign-symmetric means: $\mathbb{E}_{\{\pm u\}}[T_S] = 6.51\times 10^{-19}$, $\mathbb{E}_{\{\pm u\}}[T_{S,\perp}] = 6.78\times 10^{-19}$.

| Channel | Mean | Std | Q25 | Median | Q75 | Skew | Frac $>0$ | Phase $z$ ($p$) | Sign $z$ ($p$) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $\hat{t}_R$ (in-plane; transfer $2\hat{t}_R$) | $+2.62\times 10^{-3}$ | $9.89\times 10^{-2}$ | $-2.99\times 10^{-2}$ | $+4.31\times 10^{-4}$ | $+3.33\times 10^{-2}$ | $+0.18$ | $0.509$ | $+1.20$ ($0.2156$) | $+1.15$ ($0.2415$) |
| $\hat{y}_I$ (out-of-plane; transfer $-2\hat{y}_I$) | $-2.52\times 10^{-3}$ | $2.08\times 10^{-1}$ | $-1.20\times 10^{-1}$ | $+5.73\times 10^{-4}$ | $+1.10\times 10^{-1}$ | $+0.03$ | $0.501$ | $-0.48$ ($0.6607$) | $-0.53$ ($0.5928$) |
| $-2\hat{y}_I$ (primary 3D transfer) | $+5.05\times 10^{-3}$ | $4.16\times 10^{-1}$ | $-2.20\times 10^{-1}$ | $-1.15\times 10^{-3}$ | $+2.40\times 10^{-1}$ | $-0.03$ | $0.499$ | $+0.48$ ($0.6607$) | $+0.53$ ($0.5928$) |
| $-2\hat{y}'_I$ (secondary 3D transfer) | $-4.14\times 10^{-3}$ | $3.02\times 10^{-1}$ | $-1.47\times 10^{-1}$ | $-2.58\times 10^{-3}$ | $+1.50\times 10^{-1}$ | $+0.02$ | $0.491$ | $-0.65$ ($0.5269$) | $-0.66$ ($0.4850$) |
| $\widehat{\mathcal{T}}_{k_2}$ (full normalised transfer) | $+6.14\times 10^{-3}$ | $5.48\times 10^{-1}$ | $-3.50\times 10^{-1}$ | $-3.65\times 10^{-3}$ | $+3.82\times 10^{-1}$ | $-0.01$ | $0.496$ | $+0.44$ ($0.6786$) | $+0.43$ ($0.6747$) |
| $\hat{s} = 4\hat{t}_R|\hat{Y}|^2$ (original $T_S$) | $+1.38\times 10^{-3}$ | $3.81\times 10^{-2}$ | $-4.44\times 10^{-3}$ | $+4.89\times 10^{-6}$ | $+5.28\times 10^{-3}$ | $+0.78$ | $0.509$ | $+1.59$ ($0.1118$) | $+1.58$ ($0.1058$) |
| $\hat{s}_\perp = -4\hat{y}_I|\widehat{T}_\parallel|^2$ (A1 $T_{S,\perp}$) | $-2.11\times 10^{-4}$ | $2.47\times 10^{-2}$ | $-1.35\times 10^{-3}$ | $-6.49\times 10^{-8}$ | $+1.62\times 10^{-3}$ | $-0.85$ | $0.499$ | $-0.29$ ($0.7964$) | $-0.46$ ($0.6906$) |

#### (b) Spectrum-Matched Imposed Triad Coupling ($32^3$, $k \in [2, 10]$, $N_T = 2{,}000$) — **DETECTED**
Exact two-point sign-symmetric means: $\mathbb{E}_{\{\pm u\}}[T_S] = -1.73\times 10^{-17}$, $\mathbb{E}_{\{\pm u\}}[T_{S,\perp}] = 8.67\times 10^{-19}$.

| Channel | Mean | Std | Q25 | Median | Q75 | Skew | Frac $>0$ | Phase $z$ ($p$) | Sign $z$ ($p$) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $\hat{t}_R$ | $+5.67\times 10^{-2}$ | $1.04\times 10^{-1}$ | $+2.82\times 10^{-3}$ | $+3.21\times 10^{-2}$ | $+9.75\times 10^{-2}$ | $+0.94$ | $0.786$ | $+25.75$ ($0.0020$) | $+21.26$ ($0.0020$) |
| $\hat{y}_I$ | $-1.44\times 10^{-1}$ | $2.09\times 10^{-1}$ | $-2.79\times 10^{-1}$ | $-1.34\times 10^{-1}$ | $-2.50\times 10^{-2}$ | $+0.13$ | $0.202$ | $-31.58$ ($0.0020$) | $-24.72$ ($0.0020$) |
| $-2\hat{y}_I$ (primary 3D transfer) | $+2.88\times 10^{-1}$ | $4.18\times 10^{-1}$ | $+5.00\times 10^{-2}$ | $+2.68\times 10^{-1}$ | $+5.59\times 10^{-1}$ | $-0.13$ | $0.798$ | $+31.58$ ($0.0020$) | $+24.72$ ($0.0020$) |
| $-2\hat{y}'_I$ (secondary 3D transfer) | $+8.11\times 10^{-3}$ | $2.96\times 10^{-1}$ | $-1.44\times 10^{-1}$ | $-1.01\times 10^{-3}$ | $+1.58\times 10^{-1}$ | $+0.10$ | $0.496$ | $+1.15$ ($0.2475$) | $+1.26$ ($0.1996$) |
| $\widehat{\mathcal{T}}_{k_2}$ (full normalised transfer) | $+4.09\times 10^{-1}$ | $5.78\times 10^{-1}$ | $+3.11\times 10^{-2}$ | $+4.40\times 10^{-1}$ | $+8.27\times 10^{-1}$ | $-0.32$ | $0.762$ | $+30.94$ ($0.0020$) | $+25.36$ ($0.0020$) |
| $\hat{s} = 4\hat{t}_R|\hat{Y}|^2$ (original $T_S$) | $+1.73\times 10^{-2}$ | $4.46\times 10^{-2}$ | $+6.92\times 10^{-5}$ | $+3.68\times 10^{-3}$ | $+2.13\times 10^{-2}$ | $+2.50$ | $0.786$ | $+19.88$ ($0.0020$) | $+15.78$ ($0.0020$) |
| $\hat{s}_\perp = -4\hat{y}_I|\widehat{T}_\parallel|^2$ (A1 $T_{S,\perp}$) | $+9.41\times 10^{-3}$ | $2.90\times 10^{-2}$ | $+1.48\times 10^{-5}$ | $+8.82\times 10^{-4}$ | $+8.01\times 10^{-3}$ | $+3.31$ | $0.798$ | $+16.77$ ($0.0020$) | $+13.55$ ($0.0020$) |

#### (c) Original Forced 3D NS DNS ($48^3$, $\nu = 0.018$, $T = 8.0$, $R_\lambda = 36.5$, $k_{\max}\eta = 1.03$, $N_T = 2{,}000$)
Single final snapshot ($t = 8.0$, $E = 1.1108$, $\varepsilon = 0.3426$, $\Pi_{\text{mid}} = +0.0479$): **NULL** on both $T_S$ and $T_{S,\perp}$.

| Channel | Final Snap Mean | Final Std | Final Med | Final Phase $z$ ($p$) | Final Sign $z$ ($p$) | 4-Snap Mean (Snap SE) | 4-Snap Phase $z$ ($p$) | 4-Snap Sign $z$ ($p$) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| $\hat{t}_R$ | $-1.66\times 10^{-4}$ | $9.55\times 10^{-2}$ | $+4.29\times 10^{-4}$ | $-0.04$ ($0.9820$) | $-0.04$ ($0.9780$) | $-6.22\times 10^{-4}$ ($1.98\times 10^{-3}$) | $-0.58$ ($0.5649$) | $-0.61$ ($0.5609$) |
| $\hat{y}_I$ | $-3.61\times 10^{-3}$ | $2.07\times 10^{-1}$ | $-2.58\times 10^{-4}$ | $-0.83$ ($0.4012$) | $-0.80$ ($0.3792$) | $-2.03\times 10^{-3}$ ($1.53\times 10^{-3}$) | $-0.90$ ($0.3772$) | $-0.95$ ($0.3353$) |
| $-2\hat{y}_I$ | $+7.22\times 10^{-3}$ | $4.14\times 10^{-1}$ | $+5.15\times 10^{-4}$ | $+0.83$ ($0.4012$) | $+0.80$ ($0.3792$) | $+4.05\times 10^{-3}$ ($3.06\times 10^{-3}$) | $+0.90$ ($0.3772$) | $+0.95$ ($0.3353$) |
| $-2\hat{y}'_I$ | $+1.01\times 10^{-3}$ | $3.02\times 10^{-1}$ | $+6.84\times 10^{-4}$ | $+0.19$ ($0.8303$) | $+0.07$ ($0.9501$) | $+3.45\times 10^{-3}$ ($2.79\times 10^{-3}$) | $+0.95$ ($0.3313$) | $+1.09$ ($0.2295$) |
| $\widehat{\mathcal{T}}_{k_2}$ | $+7.90\times 10^{-3}$ | $5.53\times 10^{-1}$ | $+1.74\times 10^{-2}$ | $+0.69$ ($0.4671$) | $+0.65$ ($0.5349$) | $+6.25\times 10^{-3}$ ($3.86\times 10^{-3}$) | $+0.97$ ($0.3573$) | $+1.11$ ($0.2834$) |
| $\hat{s}$ (original $T_S$) | $-6.14\times 10^{-4}$ | $3.69\times 10^{-2}$ | $+8.32\times 10^{-6}$ | $-0.69$ ($0.4850$) | $-0.68$ ($0.4830$) | $+2.22\times 10^{-5}$ ($5.11\times 10^{-4}$) | $+0.13$ ($0.9281$) | $+0.06$ ($0.9601$) |
| $\hat{s}_\perp$ (A1 $T_{S,\perp}$) | $-1.80\times 10^{-4}$ | $2.56\times 10^{-2}$ | $+3.28\times 10^{-9}$ | $-0.25$ ($0.8343$) | $-0.29$ ($0.7605$) | $+2.94\times 10^{-4}$ ($3.90\times 10^{-4}$) | $+0.98$ ($0.3214$) | $+1.07$ ($0.2834$) |

#### (c-long) Longer Forced 3D NS DNS ($48^3$, $\nu = 0.018$, $T = 20.0$, $12.53$ Eddy Turnovers, 20 Stationary Snapshots $t \in [5.0, 20.0]$)
- **Simulation diagnostics:** Final $E = 1.1749$, viscous dissipation $\varepsilon = 0.2897 \approx \varepsilon_{\text{force}} = 0.30$, Taylor Reynolds number $R_\lambda = 42.0$, Kolmogorov resolution **$k_{\max}\eta = 1.072$** (honestly resolved: $k_{\max}^{\text{dealias}} = 15$, $\eta = 0.0715$, band $k \in [3, 14] \Rightarrow k\eta \in [0.21, 1.00]$), stationary mean scale flux $\Pi(|k|^2 \le 72) = +0.0406$ (last-3/4 time-series mean $+0.0481$).
- **At $N_T = 2{,}000$ triads/snapshot ($40{,}000$ triad-snapshots):** still underpowered for $\alpha = 0.01, |z| \ge 3$ (both $T_S$ and $T_{S,\perp}$ remain **NULL**; full transfer $\widehat{\mathcal{T}}_{k_2}$ reaches $z_{\text{ph}} = +2.03$, $p = 0.0359$; $-2\hat{y}_I$ reaches $z_{\text{ph}} = +1.63$, $p = 0.0938$).
- **At $N_T = 10{,}000$ triads/snapshot ($200{,}000$ triad-snapshots):**
  - **Original primary $T_S$ remains NULL** ($z_{\text{ph}} = +1.02, p = 0.2874$; $z_{\text{sg}} = +0.96, p = 0.3373$).
  - **Amendment 1 co-primary $T_{S,\perp}$ is DETECTED** ($z_{\text{ph}} = +3.13, p = 0.0020$; $z_{\text{sg}} = +3.38, p = 0.0020$; snapshot-to-snapshot $t = \text{mean}/\text{SE} = +4.18$).
  - **Single final snapshot ($t = 20.0$) even at $N_T = 10{,}000$ remains NULL** on both $T_S$ ($z_{\text{ph}} = -0.61$) and $T_{S,\perp}$ ($z_{\text{ph}} = +0.85$), demonstrating that low-$R_\lambda$ single-snapshot power is genuinely limited.

| Channel (20-snap, $N_T = 10{,}000$) | Mean | Snap SE | Pooled Std | Q25 | Median | Q75 | Frac $>0$ | Phase $z$ ($p$) | Sign $z$ ($p$) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $\hat{t}_R$ (in-plane; $2\hat{t}_R = +1.15\times 10^{-3}$, 18.4% of $\widehat{\mathcal{T}}_{k_2}$) | $+5.74\times 10^{-4}$ | $2.29\times 10^{-4}$ | $9.63\times 10^{-2}$ | $-3.07\times 10^{-2}$ | $+1.30\times 10^{-4}$ | $+3.16\times 10^{-2}$ | $0.503$ | $+2.65$ ($0.0140$) | $+2.52$ ($0.0100$) |
| $\hat{y}_I$ | $-2.31\times 10^{-3}$ | $4.39\times 10^{-4}$ | $2.04\times 10^{-1}$ | $-1.14\times 10^{-1}$ | $-1.79\times 10^{-3}$ | $+1.09\times 10^{-1}$ | $0.494$ | $-5.22$ ($0.0020$) | $-4.97$ ($0.0020$) |
| $-2\hat{y}_I$ (primary 3D transfer, **73.9%** of $\widehat{\mathcal{T}}_{k_2}$) | $+4.62\times 10^{-3}$ | $8.79\times 10^{-4}$ | $4.08\times 10^{-1}$ | $-2.18\times 10^{-1}$ | $+3.58\times 10^{-3}$ | $+2.29\times 10^{-1}$ | $0.506$ | $+5.22$ ($0.0020$) | $+4.97$ ($0.0020$) |
| $-2\hat{y}'_I$ (secondary 3D transfer, 7.7% of $\widehat{\mathcal{T}}_{k_2}$) | $+4.83\times 10^{-4}$ | $5.16\times 10^{-4}$ | $2.99\times 10^{-1}$ | $-1.51\times 10^{-1}$ | $+8.47\times 10^{-4}$ | $+1.53\times 10^{-1}$ | $0.502$ | $+0.77$ ($0.4271$) | $+0.66$ ($0.5070$) |
| $-2(\hat{y}_I + \hat{y}'_I)$ (total 3D out-of-plane, 81.6%) | $+5.11\times 10^{-3}$ | $1.01\times 10^{-3}$ | $5.06\times 10^{-1}$ | $-3.14\times 10^{-1}$ | $+6.53\times 10^{-3}$ | $+3.25\times 10^{-1}$ | $0.506$ | $+4.57$ ($0.0020$) | $+4.33$ ($0.0020$) |
| $\widehat{\mathcal{T}}_{k_2}$ (full normalised transfer into $k_2$) | $+6.26\times 10^{-3}$ | $1.15\times 10^{-3}$ | $5.42\times 10^{-1}$ | $-3.51\times 10^{-1}$ | $+7.42\times 10^{-3}$ | $+3.64\times 10^{-1}$ | $0.506$ | $+5.11$ ($0.0020$) | $+5.08$ ($0.0020$) |
| $\hat{s} = 4\hat{t}_R|\hat{Y}|^2$ (original primary $T_S$) | $+8.39\times 10^{-5}$ | $7.13\times 10^{-5}$ | $3.58\times 10^{-2}$ | $-4.26\times 10^{-3}$ | $+1.05\times 10^{-6}$ | $+4.43\times 10^{-3}$ | $0.503$ | $+1.02$ ($0.2874$) | $+0.96$ ($0.3373$) |
| $\hat{s}_\perp = -4\hat{y}_I|\widehat{T}_\parallel|^2$ (A1 co-primary $T_{S,\perp}$) | $+1.74\times 10^{-4}$ | $4.17\times 10^{-5}$ | $2.45\times 10^{-2}$ | $-1.26\times 10^{-3}$ | $+2.26\times 10^{-7}$ | $+1.37\times 10^{-3}$ | $0.506$ | $+3.13$ ($0.0020$) | $+3.38$ ($0.0020$) |

### A1 Honest Assessment of Validation (c)
1. **Channel anatomy confirmed empirically:** In forced 3D Navier–Stokes DNS ($R_\lambda = 42.0$, $k_{\max}\eta = 1.072$), **73.9%** of the mean normalised triad energy transfer into the high-$k$ leg $k_2$ is carried by the primary 3D out-of-plane channel $-2\hat{y}_I$ ($z_{\text{ph}} = +5.22$, $z_{\text{sg}} = +4.97$, $p = 0.0020$), **81.6%** by both 3D out-of-plane channels combined, and only **18.4%** by the 2D-like in-plane channel $2\hat{t}_R$ ($z_{\text{ph}} = +2.65$, $p = 0.0140$).
2. **Why original $T_S$ stays NULL while $T_{S,\perp}$ detects:** Even with $20 \times 10{,}000 = 200{,}000$ triad-snapshots, original $T_S = \langle 4\hat{t}_R|\hat{Y}|^2 \rangle$ stays **NULL** ($z_{\text{ph}} = +1.02, p = 0.2874$), whereas Amendment 1's $T_{S,\perp} = \langle -4\hat{y}_I|\widehat{T}_\parallel|^2 \rangle$ passes the exact same frozen decision rule (**DETECTED**, $z_{\text{ph}} = +3.13$, $z_{\text{sg}} = +3.38$, $p = 0.0020$ against both nulls, snapshot-to-snapshot $t = +4.18$).
3. **Power and epistemic caveats:**
   - Per-triad effect sizes in 3D turbulence are small ($\mu/\sigma = 0.0113$ for $-2\hat{y}_I$, $0.0071$ for $\hat{s}_\perp$ — multiplying by heavy-tailed $|\widehat{T}_\parallel|^2$ reduces SNR by $\sim 1.6\times$ relative to $-2\hat{y}_I$). Consequently, a **single** $48^3$ snapshot is NULL even at $N_T = 10{,}000$ ($z_{\text{ph}} = +0.85$), and even a 20-snapshot ensemble at $N_T = 2{,}000$ is NULL ($z_{\text{ph}} = +1.31$); reaching $|z| \ge 3$ on $T_{S,\perp}$ at $R_\lambda = 42$ requires $\sim 2\times 10^5$ triad-snapshots.
   - As stated in Amendment 1 §A1.4 of [PREREGISTRATION.md](PREREGISTRATION.md), detecting $T_{S,\perp} > 0$ on 3D Navier–Stokes turbulence is consistent with Kolmogorov's 4/5 law and 3D vortex stretching, and does **not** by itself distinguish H1 from established turbulence physics.

## Real-data run 1 (JHTDB isotropic1024coarse, t = 500; 4 Dec 2026)

**Protocol.** The preregistered single-snapshot analysis (README steps 3–4), with Amendment 1 in force:
- Amendment 1 is commit 69ac231, public at 07:43; the first data fetch was 12:26, so it was preregistered for this data.
- Grid: 256³, strided ×4 from the 1024³ field.
- Band: k ∈ [4, 24]; N_T = 2000 triads.
- Nulls: B = 500 phase-randomised and 500 sign-flipped; preregistered seeds; α = 0.01 two-sided, |z| ≥ 3.0.
- Analysis code: 07b0fd0. Fetch code: h1-fetch-fix 24630ef.

**Data-format correction, made before any statistic was computed.** JHTDB returns arrays as (z, y, x, 3), but the analysis indexes axis a as coordinate a. As fetched, the low-k relative divergence was 0.90; reordered to (x, y, z) it is 0.007. The reordered field was analysed. The decision rested on divergence-freeness alone. The loader comment in `h1_dns/cli.py` ("both are cubic periodic/isotropic") is wrong for JHTDB unless axes and components are permuted together. *Reproducibility fix, 4 December 2026 (after an outside review found the published fetcher saved the raw order):* `fetch_jhtdb.py` now reorders the cutout to (x, y, z, 3) with `h1_dns.axes.to_xyz`, which leaves the component axis (ux, uy, uz) unchanged. It computes and stores the low-k relative divergence (`low_k_rel_div`) and warns above 0.02. The loader reorders files saved by the earlier fetcher. Run 1's statistics were computed on the hand-reordered field and are unchanged; `tests/test_axes.py` checks the reorder on a synthetic incompressible field.

**Result: NULL on every channel.**

| Statistic | Observed | z (phase) | p (phase) | z (sign) | p (sign) | Verdict |
|---|---|---|---|---|---|---|
| T_S | +1.27e-3 | +1.49 | 0.138 | +1.54 | 0.128 | NULL |
| T_band | +1.65e-8 | −0.02 | 0.938 | 0.00 | 0.996 | NULL |
| T_S,⊥ (Amendment 1 co-primary) | −1.65e-4 | −0.22 | 0.818 | −0.25 | 0.814 | NULL |

**Reading: the run was underpowered, so this is not evidence of absence.**
- The positive-control channels are null too: transfer_outplane z ≈ +0.68, and the full-transfer channel z ≈ 0.05. Yet the global scale flux is positive (Π_mid = +0.089), so the energy cascade is present in this snapshot. On one snapshot with 2000 triads, the assay cannot detect the cascade itself.
- The preregistered real-data sample (2000 triads) is 100× smaller than the validation sample in which T_S,⊥ was detected (20 snapshots × 10,000 triads = 200,000).
- With per-triad signal-to-noise of about 1e-3 to 1e-2, detection at |z| ≥ 3 needs roughly 10⁵–10⁷ triad samples.
- So the run neither supports nor counts against H1.
- Per Amendment 1 §A1.4, a future detection of T_S,⊥ on Navier–Stokes data is also consistent with Kolmogorov's 4/5 law and vortex stretching. By itself it would not separate H1 from standard turbulence.

**Next step.** Amendment 2, to be frozen before any further data is fetched:
- a required positive control (the cascade channel detected at |z| ≥ 3);
- the sample size (triads × snapshots) set by that control's power on calibration snapshots disjoint from the test snapshots;
- primary thresholds, α and the seed scheme unchanged;
- the t = 500 snapshot excluded from the test set.
