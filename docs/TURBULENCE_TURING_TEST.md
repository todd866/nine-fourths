# The Turbulence Turing Test: A Blind Motion-Platform Protocol for Real vs. Spectrum-Matched Synthetic Turbulence

> **Epistemic status: CONJECTURE.**
> Every empirical identification in this protocol — linking real atmospheric turbulence to a
> high-dimensional whole that resists low-dimensional flattening (`Unification.Upstream.Ghosts`),
> linking Dryden/von Kármán synthetic turbulence to a flattened low-dimensional surrogate, and
> linking an experienced pilot's sensorimotor perception to a flattening-resistant coupled tracker
> (`Unification.Upstream.TurbulenceEfficiency`) — is an **empirical conjecture**, not a proved
> theorem. Lean proves the abstract tracking-error and cost-asymmetry theorems from their stated
> hypotheses; only an experiment can test whether human pilots distinguish real from
> spectrum-matched synthetic turbulence under blind motion-platform conditions.

---

## 1. Motivation and Framing

Experienced pilots routinely report that flight-simulator turbulence — even on certified
six-degree-of-freedom (6-DOF) full-flight simulators using standard MIL-F-8785C / MIL-HDBK-1797
Dryden or von Kármán turbulence models — *"never feels quite right"*.

In the Nine-Fourths upstream framework (`docs/UPSTREAM.md`, `Unification.Upstream.Ghosts`,
`Unification.Upstream.TurbulenceEfficiency`), turbulence enters not through PDE simulation
machinery, but as a **high-dimensional whole whose low-dimensional record is incomplete**:

- **Known scaling (external result):** Resolving all three-dimensional scales of a turbulent
  flow at Reynolds number $\mathrm{Re}$ requires on the order of $\mathrm{Re}^{9/4}$ spatial
  cells (A. N. Kolmogorov, *Dokl. Akad. Nauk SSSR* 30 (1941), 299–303). For a light or
  transport aircraft in atmospheric flight ($\mathrm{Re} \sim 10^7$–$10^8$), $\mathrm{Re}^{9/4}$
  vastly exceeds any real-time simulator budget.
- **Standard simulator surrogates:** Standard simulator models (Dryden and von Kármán) flatten
  the atmospheric velocity field into three independent (or weakly cross-correlated) linear
  shaping filters driven by independent Gaussian excitation, matching the **second-order power
  spectral density (PSD)** and integral length scales $(L_u, L_v, L_w)$ and intensities
  $(\sigma_u, \sigma_v, \sigma_w)$, while discarding higher-order cross-scale phase coupling,
  intermittent coherent gust structures, and multi-axis geometric correlations.
- **Conjectural prediction (`CONJECTURE`):** If (i) real atmospheric turbulence carries
  higher-order cross-scale relational structure that resists flattening into a second-order
  spectral surrogate, and (ii) an experienced pilot's vestibular–proprioceptive–motor loop
  couples directly to that structure rather than merely evaluating a second-order spectral
  summary, then blinded pilots on a high-fidelity 6-DOF motion platform should discriminate
  recorded real atmospheric turbulence from exact PSD-matched Dryden, von Kármán, and
  phase-randomised surrogate stimuli at above-chance accuracy — even when all single-axis
  power spectra, RMS intensities, and platform washout envelopes are matched.

---

## 2. Stimulus Arms (Four-Condition Hierarchy)

All stimuli are delivered as **6-DOF cockpit specific-force and angular-rate time series**
$(a_x, a_y, a_z, p, q, r)$ over fixed **45-second flight segments** (5 s smooth cosine-tapered
entry, 35 s steady evaluation window, 5 s smooth exit), recorded at $\ge 200\text{ Hz}$ on an
instrumented research aircraft (e.g., instrumented twin-engine research aircraft or
flight-test campaign with nose-boom 5-hole air-data probe + tactical-grade INS/IMU) flying
straight-and-level cruise in natural convective, shear, or mountain-wave clear-air turbulence
(moderate intensity, $\sigma_w \in [1.0, 2.5]\text{ m/s}$).

Each recorded real segment $R_k$ is paired with three matched synthetic counterparts driven
through the **exact same aircraft aerodynamic response model and motion-platform cueing
pipeline**:

| Arm | Description | What is matched to Real ($R_k$) | What is stripped / flattened |
| --- | --- | --- | --- |
| **A. Real (`REAL`)** | Unaltered high-rate flight-test airframe 6-DOF response (replayed through platform cueing) | Ground truth | Nothing beyond airframe + platform bandwidth |
| **B. Phase-Randomised Surrogate (`IAAFT` / `PHASE`)** | Exact-spectrum, exact-amplitude-distribution surrogate (iterated amplitude-adjusted Fourier transform, Schreiber & Schmitz 1996) preserving cross-axis linear coherence (Prichard & Theiler 1994) | Exact empirical PSD, exact marginal amplitude distribution (including kurtosis), and exact 6×6 cross-spectral matrix | Nonlinear higher-order cross-scale phase coupling (triad/bicoherence structure and coherent gust geometry) |
| **C. von Kármán (`VK`)** | Continuous rational approximation to MIL-HDBK-1797 von Kármán PSD fitted per-segment to $R_k$'s $(\sigma_u, \sigma_v, \sigma_w, L_u, L_v, L_w)$ | Fitted von Kármán PSD ($k^{-5/3}$ high-frequency roll-off) and RMS intensity | Non-Gaussian intermittency, higher-order cross-scale phase coupling, local coherent structures |
| **D. Dryden (`DRYDEN`)** | Standard MIL-F-8785C Dryden rational filter fitted per-segment to $R_k$'s $(\sigma_u, \sigma_v, \sigma_w, L_u, L_v, L_w)$ | Fitted Dryden PSD ($k^{-2}$ high-frequency roll-off) and RMS intensity | Both $-5/3$ spectral slope and all higher-order phase/intermittency structure |

**Why include Arm B (`PHASE`) alongside `DRYDEN` and `VK`?**
If pilots only beat `DRYDEN`, the effect could merely reflect the $-2$ vs $-5/3$ power-law
slope. If pilots beat `DRYDEN` and `VK` but NOT `PHASE`, the effect could be explained by
marginal non-Gaussian kurtosis (sharp gusts) alone rather than cross-scale relational
coupling. Only above-chance discrimination on **`REAL` vs `PHASE`** isolates genuine
higher-order cross-scale / multi-axis relational structure beyond both second-order spectra
and single-point amplitude distributions.

---

## 3. Hypotheses (Pre-Registered Structure; All Empirical Claims Are `CONJECTURE`)

Let $p_{\text{pair}}$ denote the population probability of a pilot correctly identifying the
`REAL` segment in a two-alternative forced-choice (2AFC) trial pairing `REAL` against a
matched synthetic arm (`DRYDEN`, `VK`, or `PHASE`), and let $\Delta_{\text{real}}$ denote the
mean blinded realism rating difference (`REAL` minus synthetic on a 1–7 anchored Likert scale).

- **Null Hypothesis ($H_0$ — Spectral Sufficiency):**
  Pilots cannot distinguish `REAL` from spectrum-matched synthetic turbulence above chance:
  $$p_{\text{REAL vs VK}} = 0.50, \qquad p_{\text{REAL vs PHASE}} = 0.50, \qquad \Delta_{\text{real}} = 0.$$
  Under $H_0$, a low-dimensional second-order / marginal surrogate is perceptually
  indistinguishable from the atmospheric whole within platform bandwidth.

- **Primary Conjecture ($H_1$ — `CONJECTURE`, Spectral-Model Insufficiency):**
  Experienced pilots discriminate `REAL` from both `DRYDEN` and `VK` above chance:
  $$p_{\text{REAL vs DRYDEN}} > 0.50 \quad \text{and} \quad p_{\text{REAL vs VK}} > 0.50$$
  (one-sided hierarchical test, pre-registered minimum scientifically meaningful effect
  $p \ge 0.60$, corresponding to signal-detection sensitivity $d' = \sqrt{2}\,\Phi^{-1}(p) \ge 0.36$).

- **Strong Conjecture ($H_2$ — `CONJECTURE`, Higher-Order Coupling Sensitivity):**
  Experienced pilots also discriminate `REAL` from exact-PSD + exact-marginal +
  exact-cross-spectrum phase-randomised surrogates (`PHASE`):
  $$p_{\text{REAL vs PHASE}} > 0.50 \quad (\text{and } p \ge 0.60),$$
  and discrimination accuracy scales positively with **active control-in-the-loop** (closed-loop
  hand-flying) compared to **passive riding** (autopilot engaged) — testing the coupling
  prediction of `Unification.Upstream.TurbulenceEfficiency`.

- **Secondary Conjecture ($H_3$ — `CONJECTURE`, Expertise Interaction):**
  Pilot discrimination accuracy $d'$ correlates positively with logged real-aircraft flight
  hours in moderate atmospheric turbulence (contrasting high-time pilots $\ge 1{,}500\text{ h}$
  against low-time/ab-initio pilots $< 150\text{ h}$ and non-pilot controls), while holding
  simulator-only hours as a covariate.

---

## 4. Experimental Design and Platform Controls

### 4.1 Platform and Modality Control
- **Motion platform:** Certified 6-DOF electric hexapod research simulator (e.g., SIMONA,
  NASA VMS, or Level D FFS with research motion-cueing access), verified flat actuator
  bandwidth $0.1$–$15\text{ Hz}$ and transport delay $< 25\text{ ms}$.
- **Identical cueing pipeline:** Every stimulus arm (`REAL`, `PHASE`, `VK`, `DRYDEN`) passes
  through the **exact same classical washout filter** and platform actuator command path.
  Post-cueing cockpit-seat accelerometer + rate-gyro measurements are recorded on every trial
  and verified offline for matched RMS, PSD (within $\pm 1.0\text{ dB}$ across $0.2$–$10\text{ Hz}$),
  and absence of actuator saturation or end-stop clipping. Any segment pair that triggers a
  hexapod limit in either arm is excluded prior to data collection.
- **Visual and auditory blinding:**
  - Out-the-window visual scene set to uniform IMC (instrument meteorological conditions —
    grey overcast fog, zero external horizon texture) so visual optical-flow cues cannot
    leak synthetic vs real artefacts.
  - Primary flight display (PFD) driven identically by the simulated/recorded airframe state
    in both arms; no turbulence-model indicators visible.
  - Cockpit ambient acoustic level held constant via active noise-cancelling headset playing
    constant cruise engine/airflow sound (identical across arms) so actuator motor whine
    cannot cue the pilot.
- **Double blinding:** Neither the pilot nor the simulator operator knows the trial order or
  arm assignment; stimulus sequences are generated by a pre-committed cryptographic seed and
  decoded only after data lock.

### 4.2 Trial Structure (2AFC + Active/Passive Split)
- **Within-subject 2AFC pairs:** Each trial consists of two 45 s segments separated by a 10 s
  calm-air washout return (Interval 1, Interval 2), with counterbalanced AB / BA order.
  After Interval 2, the pilot responds via yoke-mounted switches:
  1. Forced choice: *"Which interval felt more like real atmospheric turbulence? (1 or 2)"*
  2. Confidence rating (1–4)
  3. Blinded realism rating for each interval (1–7)
  4. Optional brief post-session structured debrief (after all trials finish) on qualitative
     cues (heave/roll coupling, gust onset sharpness, predictability, control feel).
- **Control-loop condition (within-subject block design):**
  - **Passive block:** Autopilot engaged (pilot hands off controls; pure vestibular/somatosensory
    coupling).
  - **Active block:** Manual flight-director tracking task (pilot hand-flies pitch/roll/altitude
    through turbulence; closed-loop sensorimotor coupling, with control-input cross-spectrum
    logged for objective pilot-in-the-loop analysis).
- **Trials per pilot:** 36 2AFC pairs per pilot = 12 pairs × 3 contrasts (`REAL vs DRYDEN`,
  `REAL vs VK`, `REAL vs PHASE`), split evenly across Passive (18 pairs) and Active (18 pairs)
  in two 45-minute sessions separated by a 20-minute break to prevent fatigue and simulator
  sickness. Each pair uses a distinct recorded atmospheric segment so pilots cannot memorise
  a specific waveform.

---

## 5. Sample Size and Statistical Power

### 5.1 Primary Analysis Model
Responses $Y_{ijk} \in \{0, 1\}$ (pilot $i \in \{1, \dots, N\}$, contrast $c \in \{\text{DRYDEN},
\text{VK}, \text{PHASE}\}$, trial $j \in \{1, \dots, 12\}$) are analysed with a pre-registered
**generalised linear mixed-effects logistic regression (GLMM)**:
$$\operatorname{logit} P(Y_{icj} = 1) = \beta_{0,c} + \beta_{\text{active},c}\,\mathbf{1}_{\text{active}} + u_i + v_{s(j)},$$
with random intercepts for pilot $u_i \sim \mathcal{N}(0, \sigma_u^2)$ and stimulus pair
$v_s \sim \mathcal{N}(0, \sigma_v^2)$. Holm–Bonferroni correction is applied across the three
primary contrasts ($\alpha_{\text{family}} = 0.05$, one-sided for $H_1 / H_2$; two-sided
sensitivity check reported alongside).

### 5.2 Power Calculation
Target design: **$N = 40$ experienced licensed pilots** ($\ge 1{,}500$ logged real-aircraft
hours, current instrument rating), giving **$12 \times 40 = 480$ 2AFC trials per contrast**
($1{,}440$ total 2AFC trials; $240$ active + $240$ passive per contrast).
(For $H_3$, recruit an additional $N = 20$ low-time pilots / non-pilots on the same protocol.)

Assuming conservative pilot-level and segment-level random-effect variance
$\sigma_u = 0.25$ and $\sigma_v = 0.20$ on the logit scale (intraclass correlation
$\text{ICC} \approx 0.03$, design effect $\text{DEFF} \approx 1 + (12 - 1)\times 0.03 = 1.33$,
effective independent trials per contrast $n_{\text{eff}} \approx 480 / 1.33 \approx 361$):

| True population accuracy $p$ | Corresponding $d'$ | Effective $n_{\text{eff}}$ per contrast | Power ($\alpha = 0.0167$, Holm-adjusted) | Power ($\alpha = 0.05$, unadjusted) |
| ---: | ---: | ---: | ---: | ---: |
| $0.55$ | $0.18$ | $361$ | $0.42$ | $0.60$ |
| **$0.60$** (pre-registered floor) | **$0.36$** | **$361$** | **$0.95$** | **$0.98$** |
| $0.65$ | $0.54$ | $361$ | $> 0.999$ | $> 0.999$ |
| $0.70$ | $0.74$ | $361$ | $> 0.999$ | $> 0.999$ |

For the **Active vs. Passive** interaction within each contrast ($240$ vs $240$ paired
within-pilot trials), the design achieves **$> 85\%$ power** to detect a $+0.10$ accuracy
gain in Active over Passive (e.g., $0.58 \to 0.68$) at $\alpha = 0.05$.

### 5.3 Equivalence Bound for a Clean Null (TOST)
To ensure a null result is genuinely informative rather than merely underpowered, we
pre-register a two-one-sided equivalence test (TOST) against the practical-equivalence band
$p \in [0.45, 0.55]$ ($|d'| \le 0.18$). At $n_{\text{eff}} = 361$, if the true accuracy is
$p = 0.50$, the upper 95% confidence bound lies at $0.543 < 0.55$, giving **$> 80\%$ power**
to positively establish perceptual equivalence within $\pm 5\%$ of chance.

---

## 6. Confounds and Mitigations

| Confound | Failure mechanism | Mitigation / Audit check |
| --- | --- | --- |
| **Motion-cueing washout filter distortion** | High-pass washout strips low-frequency real energy differently from synthetic, or introduces false-cue return kicks | Pass ALL arms through identical washout; verify **measured seat-pan IMU** PSDs and cross-spectra agree within $\pm 1\text{ dB}$ across $0.2$–$10\text{ Hz}$ on every pair before pilot testing; include an **independent physical-cue classifier** check on seat-pan IMU logs |
| **RMS / variance mismatch** | Pilots pick whichever interval feels rougher ("bigger bumps = real") | Match exact seat-pan 6-axis RMS energy to $< 2\%$ per pair AND verify post-hoc whether choice correlates with RMS difference rather than arm label |
| **Spectral slope / bandwidth leakage** | Real recordings have sensor roll-off or $k^{-5/3}$ slope vs Dryden $k^{-2}$ | Band-limit all arms identically ($0.1$–$12\text{ Hz}$ zero-phase Butterworth) AND include both `VK` ($k^{-5/3}$) and `PHASE` (exact empirical PSD) |
| **Marginal non-Gaussianity (kurtosis / gust peaks)** | Real atmospheric gusts have heavy tails while linear Gaussian Dryden/VK filters are Gaussian; pilots might just detect isolated large peaks | `PHASE` (IAAFT) matches the **exact empirical marginal amplitude histogram** (all single-point moments: variance, skewness, kurtosis), isolating multi-scale phase coupling from heavy tails |
| **Actuator acoustics / motor whine** | Hexapod motors emit frequency-dependent hum | Active noise-cancelling headset with constant cruise cockpit soundscape; validate with cockpit microphone recording |
| **Visual / instrument latency differences** | Different rendering paths between recorded and simulated flight states | Drive PFD from the exact same post-filtered state-bus pipeline for all four arms; IMC fog removes out-the-window cues |
| **Control-feel / aircraft-model mismatch (Active block)** | In Active mode, replaying a pre-recorded acceleration trace without closed-loop aerodynamic response feels unnatural | In Active mode, inject the **atmospheric wind-velocity vector field** $(u_g(t), v_g(t), w_g(t), p_g(t))$ (reconstructed from the research aircraft's 5-hole nose-boom air-data + INS) into the **same 6-DOF aircraft aerodynamic model** for all four arms, so pilot yoke inputs couple through identical flight dynamics |
| **Learning / feedback bias** | Pilots learn simulator artefacts during the session | Zero trial-by-trial feedback; distinct atmospheric segments on every trial; randomise contrast and AB/BA order |
| **Simulator sickness / fatigue** | Discomfort degrades sensitivity across trials | Screen with SSQ (Simulator Sickness Questionnaire) before/after; cap sessions at 45 min with 20 min break; log trial index as a covariate |

---

## 7. What Result Would Count Against the Thesis (Falsification Criteria)

To prevent post-hoc rationalisation, the following outcomes are pre-registered as **counting
against** the empirical conjectures ($H_1, H_2, H_3$) and the owner's turbulence-coupling thesis:

1. **Direct refutation of $H_1$ (strongest blow):**
   On a properly verified 6-DOF platform (with confirmed seat-pan fidelity across $0.2$–$10\text{ Hz}$
   and experienced pilots $\ge 1{,}500\text{ h}$), pilots fail to beat chance against **von Kármán**
   turbulence AND the 95% confidence interval for $p_{\text{REAL vs VK}}$ lies entirely inside
   the equivalence band $[0.45, 0.55]$ ($d' < 0.18$). That would directly refute the claim that
   standard second-order spectral turbulence models fail to feel right to experienced pilots
   once RMS, bandwidth, and washout artefacts are controlled.
2. **Reduction to marginal kurtosis (refutation of $H_2$, the relational-whole claim):**
   Pilots beat `DRYDEN` and `VK` ($p > 0.60$), **but** fall to statistical equivalence with
   chance ($p \in [0.45, 0.55]$) on **`REAL` vs `PHASE` (IAAFT)**. That would show that what
   pilots detect is *only* single-point non-Gaussian gust amplitudes (heavy tails / kurtosis),
   not higher-order cross-scale relational geometry — counting directly against the
   flattening-resistance ("ghost") interpretation in `Unification.Upstream.Ghosts`.
3. **Inversion or null of the Active/Passive coupling effect:**
   If pilots distinguish `REAL` equally well or *better* while passively riding than while
   actively hand-flying — and objective closed-loop pilot control inputs show no differential
   coherence with `REAL` over `PHASE` — that counts against the sensorimotor coupling
   interpretation in `Unification.Upstream.TurbulenceEfficiency`.
4. **Pure simulator-artefact confound:**
   If a simple linear classifier trained solely on single-axis seat-pan RMS, bandpower, or
   peak-clipping diagnostics predicts pilot choices as accurately as (or better than) the
   true `REAL` vs synthetic label, then any apparent pilot discrimination is a platform
   artefact rather than evidence for the thesis.
5. **Scope reminder:**
   Even a decisive **positive** result ($p_{\text{REAL vs PHASE}} \ge 0.65$, stronger in Active
   control, increasing with real-flight hours, surviving all seat-pan diagnostics) would
   corroborate the empirical conjecture that human pilots couple to higher-order atmospheric
   turbulence structure missing from spectral surrogates; it would **not** prove the
   philosophical thesis that consciousness is upstream of mathematics (see `docs/UPSTREAM.md`).
