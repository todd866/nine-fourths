# Preregistration: Empirical Separating-Test and Triad Phase Assay for Hypothesis H1 on 3D Turbulence

**Status:** Written and frozen **before** downloading or inspecting any real turbulence dataset (JHTDB `isotropic1024coarse` or any other DNS/experimental archive), and before executing the synthetic Navier–Stokes validation run.  
**Directory:** `turbulence-ninefourths/h1-dns/`  
**Formal Lean references:**
- `lean/mathlib/Whole/SeparatingTest.lean`: `Whole.separatingTest`, `Whole.separatingTest_simultaneous_diagonal`, `Whole.separatingTest_limit_real`
- `lean/mathlib/Unification/Triads.lean`: `Triads.leray`, `Triads.navierQuad`, `Triads.triForm`, `Triads.symTriForm`, `Triads.closedTriads`, `Triads.translate`, `Triads.wBasisVal`, `Triads.wProbeVal`, `Triads.nsSlicesC`, `Triads.nsSlicesR`, `Triads.nsSlicesR_separatingTest_eq`, `Triads.galerkin_separatingTest_ne_zero`, `Triads.ContinuumTurbulenceBridge`
- `lean/mathlib/Unification/PhaseCascade.lean`: `PhaseCascade.modeNormSq`, `PhaseCascade.fieldEnergy`, `PhaseCascade.scaleFlux`, `PhaseCascade.bicoherenceSq`, `PhaseCascade.bicoherenceSq_le_one`, `PhaseCascade.isPosWave`, `PhaseCascade.posRep`, `PhaseCascade.waveSign`, `PhaseCascade.phaseSurrogate`, `PhaseCascade.phaseSurrogate_isIncomp`, `PhaseCascade.phaseSurrogate_isReal`, `PhaseCascade.phaseSurrogate_modeNormSq`, `PhaseCascade.phaseSurrogate_scaleFlux_expectation_zero`, `PhaseCascade.rademacherSurrogate`, `PhaseCascade.rademacherSurrogate_scaleFlux_cubeMean_zero`, `PhaseCascade.SignSymmetricEnsemble`, `PhaseCascade.twoPointSymmetricEnsemble`, `PhaseCascade.signSymmetric_expected_scaleFlux_eq_zero`, `PhaseCascade.collinear_separatingTest_eq_zero`

---

## 1. Scientific Hypothesis and Falsification Commitment

**Hypothesis H1** proposes that real 3D turbulence is a non-separable "whole": its quadratic Navier–Stokes nonlinearity couples Fourier modes strictly through closed wavevector triads $k_1 + k_2 + k_3 = 0$, producing phase-coherent, 3D (in-plane + out-of-plane) trilinear response slices $(M_0, M_1, M_2)$ whose $2 \times 2$ separating commutator
$$S(M_0, M_1, M_2) = M_1 \operatorname{adj}(M_0) M_2 - M_2 \operatorname{adj}(M_0) M_1$$
is strictly nonzero ($S \neq 0$), thereby excluding any two-channel simultaneously diagonalisable factorisation $M_i = U D_i V$ or limit thereof (`Whole.separatingTest_simultaneous_diagonal`, `Whole.separatingTest_limit_real`).

**Explicit null-result commitment:**
> **A null result on real 3D turbulence data (JHTDB `isotropic1024coarse`) weakens H1.**  
> Specifically, if the empirical separating statistic on real 3D inertial-range triads fails to exceed the spectrum-preserving phase-randomised and sign-symmetric surrogate null distributions under the pre-registered decision rule below, that null result will be reported plainly as evidence against H1's empirical triad-response prediction in this flow regime, without post-hoc band hunting, triad re-selection, or metric substitution.

---

## 2. Exact Mathematical Conventions (Matched to Lean)

### 2.1 Fourier Transform Convention
On a periodic $N^3$ grid representing $[0, 2\pi)^3$ with $x_j = 2\pi n_j / N$, the Lean `Triads.lean` convention satisfies $\partial_t \hat{u}(k) = P_k(\sum_{p+q=k} i(\hat{u}(p)\cdot q)\hat{u}(q)) - \nu |k|^2 \hat{u}(k)$ and spatial translation $\hat{u}(k) \mapsto e^{i k\cdot s}\hat{u}(k)$. This corresponds to:
$$\hat{u}(k) = \frac{1}{N^3} \sum_{n \in \{0,\dots,N-1\}^3} u(x_n)\, e^{+i k \cdot x_n} = \operatorname{ifftn}(u)(k), \qquad u(x_n) = \sum_k \hat{u}(k)\, e^{-i k \cdot x_n} = \operatorname{fftn}(\hat{u})(x_n),$$
with integer wavevectors $k \in \{-N/2, \dots, N/2 - 1\}^3$. For any real divergence-free velocity field $u(x)$, $\hat{u}$ satisfies `Triads.IsReal` ($\hat{u}(-k) = \overline{\hat{u}(k)}$) and `Triads.IsIncomp` ($k \cdot \hat{u}(k) = 0$). Before analysis, numerical divergence is removed via exact Leray projection (`Triads.leray`) and the $k = 0$ mean flow is zeroed.

### 2.2 Canonical Solenoidal Triad Basis and Field-Realized $2 \times 2$ Response Slices
For any non-collinear closed triad $t = (k_1, k_2, k_3)$ with $k_1 + k_2 + k_3 = 0$ and $\Delta = |k_1 \times k_2| > 0$, define the unit plane normal $\hat{n} = (k_1 \times k_2)/\Delta$ and the orthonormal solenoidal basis at each leg $a \in \{1, 2, 3\}$:
$$\hat{e}_a^{\parallel} = \frac{\hat{n} \times k_a}{|k_a|}, \qquad \hat{e}_a^{\perp} = \hat{n}.$$
Every incompressible mode $\hat{u}(k_a)$ decomposes uniquely as $\hat{u}(k_a) = u_a^{\parallel}\hat{e}_a^{\parallel} + u_a^{\perp}\hat{e}_a^{\perp}$ with $u_a^{\parallel}, u_a^{\perp} \in \mathbb{C}$.

Matching `Triads.wBasisVal` and `Triads.wProbeVal` directly onto the observed velocity field $\hat{u}$, we construct five solenoidal real fields supported on $K_t = \{\pm k_1, \pm k_2, \pm k_3\}$ (with $f(-k) = \overline{f(k)}$):
- $e_0(k_1) = u_1^{\parallel}\hat{e}_1^{\parallel}$, $e_0(k_3) = u_3^{\parallel}\hat{e}_3^{\parallel}$
- $e_1(k_1) = -i u_1^{\parallel}\hat{e}_1^{\parallel}$, $e_1(k_3) = u_3^{\perp}\hat{e}_3^{\perp}$
- $p_0(k_2) = u_2^{\parallel}\hat{e}_2^{\parallel} + u_2^{\perp}\hat{e}_2^{\perp} = \hat{u}(k_2)$
- $p_1(k_2) = u_2^{\parallel}\hat{e}_2^{\parallel}$
- $p_2(k_2) = -i u_2^{\perp}\hat{e}_2^{\perp}$

On the canonical witness field $\hat{u}(k_1) = (0,1,0)$, $\hat{u}(k_2) = (-i,0,1)$, $\hat{u}(k_3) = (1,-1,1)$ on `Triads.witnessK`, these five fields coincide identically with `Triads.wBasisVal` and `Triads.wProbeVal`.

The three real symmetric $2 \times 2$ response slices are defined via `Triads.symTriForm` (`Triads.nsSlicesR`):
$$M_r(t)_{ij} = \operatorname{Re}\bigl(\operatorname{symTriForm}(e_i, e_j, p_r)\bigr), \qquad r \in \{0, 1, 2\},\; i, j \in \{0, 1\}.$$
To prevent steep $E(k) \propto k^{-5/3}$ spectra from collapsing effective sample size onto the lowest shell, each triad's slices are normalised by the **strictly phase- and sign-invariant** amplitude scale
$$W(t) = |k_2|\,|\hat{u}(k_1)|\,|\hat{u}(k_2)|\,|\hat{u}(k_3)|, \qquad \widehat{M}_r(t) = \frac{M_r(t)}{W(t)}$$
(skipping degenerate zero-energy triads with $W(t) = 0$). Because $W(t)$ depends only on `PhaseCascade.modeNormSq`, it is strictly invariant under spatial translation (`Triads.translate`), Hermitian phase randomisation (`PhaseCascade.phaseSurrogate`), Rademacher sign flips (`PhaseCascade.rademacherSurrogate`), and global sign reversal (`PhaseCascade.twoPointSymmetricEnsemble`).

For each triad $t$, the separating commutator (`Whole.separatingTest`) is:
$$\widehat{S}(t) = \widehat{M}_1(t)\operatorname{adj}(\widehat{M}_0(t))\widehat{M}_2(t) - \widehat{M}_2(t)\operatorname{adj}(\widehat{M}_0(t))\widehat{M}_1(t) = \begin{pmatrix} 0 & \hat{s}(t) \\ -\hat{s}(t) & 0 \end{pmatrix}.$$
Algebraically, $\widehat{M}_r(t)$ and $\hat{s}(t)$ are strictly invariant under:
1. $O(3)$ rotations and reflections (including normal flip $\hat{n} \to -\hat{n}$),
2. Spatial translations $u(x) \mapsto u(x + s)$ (`Triads.triForm_translate_invariant`),
3. Triad negation $(k_1, k_2, k_3) \mapsto (-k_1, -k_2, -k_3)$.

Moreover, $\hat{s}(t) = 4 \hat{t}_R(t) |\hat{Y}(t)|^2$ where $2\hat{t}_R(t)$ is the dimensionless in-plane triad energy transfer into $k_2$ and $-2\hat{y}_I(t)$ is the dimensionless out-of-plane (3D) triad energy transfer into $k_2$. Under both `phaseSurrogate` and `SignSymmetricEnsemble` / `rademacherSurrogate`, $\mathbb{E}[\widehat{M}_r(t)] = 0$ and $\mathbb{E}[\hat{s}(t)] = 0$ identically.

---

## 3. Pre-Registered Band Choice, Triad Selection, and Ensemble Sizes

### 3.1 Triad Canonical Ordering and Filtering
Every closed triad $t = (k_1, k_2, k_3)$ with $k_1 + k_2 + k_3 = 0$ is canonically oriented so that:
1. $k_2$ is the highest-wavenumber (probe/sink) leg and $k_1$ is the lowest-wavenumber leg: $|k_1| < |k_3| < |k_2|$ (strict inequalities so $G_\parallel \propto |k_3|^2 - |k_1|^2 \neq 0$, excluding isosceles in-plane degeneracy).
2. Non-collinearity: $|k_1 \times k_2| / (|k_1|\,|k_2|) \ge 0.25$ (excluding near-collinear shear triads where $S = 0$ by `PhaseCascade.collinear_separatingTest_eq_zero`).
3. Canonical antipodal deduplication: retain only `isPosWave(k_2) == True` (`PhaseCascade.isPosWave`), so each unordered closed triad $\{t, -t\}$ enters at most once.

### 3.2 Wavenumber Shell Band and Triad Count
- **Primary real-data target (`JHTDB isotropic1024coarse`, strided $256^3$ periodic grid, $R_\lambda \approx 433$):**
  - Inertial-range shell band: $k \in [k_{\min}, k_{\max}] = [4, 24]$ (all three legs $k_1, k_2, k_3$ have $k_{\min} \le |k_a| \le k_{\max}$, well above the $k \le 2$ forcing range and well below the $k_{\text{Nyq}} = 128$ Nyquist and dissipation scales).
  - Number of sampled triads: **$N_T = 2{,}000$** distinct canonical closed triads sampled uniformly without replacement from all eligible closed triads in $[4, 24]$ using fixed deterministic RNG seed `20261204` (if fewer than $2{,}000$ eligible triads exist for a smaller grid, use all eligible triads).
- **Synthetic validation grids ($N = 32$ or $N = 48$):**
  - Shell band scaled to resolved dealiased range: $k \in [2, 10]$ for $N = 32$ ($k_{\max}^{\text{dealias}} = 10$) and $k \in [3, 14]$ for $N = 48$ ($k_{\max}^{\text{dealias}} = 15$, strictly above the $1 \le |k| \le 2$ forcing shell for $N = 48$ DNS).
  - Triad count: $N_T = 2{,}000$ (or all eligible triads if $< 2{,}000$), fixed seed `20261204`.

### 3.3 Surrogate Null Ensembles
For every analysed field $u$, generate two spectrum-preserving null ensembles of size **$B = 500$** surrogates each (fixed seeds `100001` and `200001`):
1. **Primary null — Continuous Hermitian phase randomisation (`PhaseCascade.phaseSurrogate`):** independent uniform $\xi(k) \sim \mathrm{Uniform}[0, 2\pi)$ on the positive half-space `isPosWave(k)`, conjugate phase on `-k`, leaving $|\hat{u}(k)|^2$, $E(k)$, incompressibility, and reality exact to machine precision.
2. **Secondary null — Rademacher half-space sign-symmetric ensemble (`PhaseCascade.rademacherSurrogate`):** independent $\xi(k) \in \{0, \pi\}$ ($\pm 1$ flips on antipodal pairs $\{k, -k\}$), plus exact analytical verification of the two-point sign-symmetric ensemble $\{+u, -u\}$ (`PhaseCascade.twoPointSymmetricEnsemble`).

---

## 4. Pre-Registered Test Statistics and Decision Rule

### 4.1 Primary Statistic (Separating Commutator)
We define two tightly coupled separating-test statistics from the normalised $2 \times 2$ slices $\{\widehat{M}_r(t)\}_{t=1}^{N_T}$:
1. **Primary statistic — Mean per-triad separating scalar:**
   $$T_S(u) = \frac{1}{N_T} \sum_{t=1}^{N_T} \hat{s}(t) = \bar{\widehat{S}}_{01}(u),$$
   with associated Frobenius norm $\|\bar{\widehat{S}}(u)\|_F = \sqrt{2}\,|T_S(u)|$.
2. **Co-primary slice-averaged separating commutator:**
   $$T_{\text{band}}(u) = \bigl[\operatorname{separatingTest}(\bar{\widehat{M}}_0, \bar{\widehat{M}}_1, \bar{\widehat{M}}_2)\bigr]_{01}, \qquad \bar{\widehat{M}}_r = \frac{1}{N_T}\sum_{t=1}^{N_T} \widehat{M}_r(t),$$
   which directly tests whether the band-averaged $2 \times 2$ triad response slices $(\bar{\widehat{M}}_0, \bar{\widehat{M}}_1, \bar{\widehat{M}}_2)$ themselves violate simultaneous diagonalisability ($T_{\text{band}} \neq 0$).

### 4.2 Secondary Diagnostics (Reported Alongside, Not Substituted for Primary)
- **In-plane and out-of-plane squared bicoherence** (`PhaseCascade.bicoherenceSq`):
  $$b^2_{\parallel} = \frac{\left|\sum_{t=1}^{N_T} \operatorname{sgn}(G_\parallel(t)) \tilde{u}_1^\parallel \tilde{u}_3^\parallel \tilde{u}_2^\parallel\right|^2}{\left(\sum_t |\tilde{u}_1^\parallel \tilde{u}_3^\parallel|^2\right)\left(\sum_t |\tilde{u}_2^\parallel|^2\right)}, \qquad b^2_{\perp} = \frac{\left|\sum_{t=1}^{N_T} \operatorname{sgn}(c_{13}(t)) \tilde{u}_1^\parallel \tilde{u}_3^\perp \tilde{u}_2^\perp\right|^2}{\left(\sum_t |\tilde{u}_1^\parallel \tilde{u}_3^\perp|^2\right)\left(\sum_t |\tilde{u}_2^\perp|^2\right)},$$
  where $\tilde{u}_a = \hat{u}(k_a) / |\hat{u}(k_a)|$.
- **Scale-crossing energy flux** (`PhaseCascade.scaleFlux`) across the band midpoint $K_{\text{mid}}^2 = \lfloor ((k_{\min} + k_{\max})/2)^2 \rfloor$.

### 4.3 Empirical $p$-Values, Significance Level, and Decision Rule
Using the $B = 500$ surrogate realisations $\{T^{(b)}\}_{b=1}^{B}$ for each null ensemble (phase-randomised and Rademacher sign-symmetric), compute exact two-sided Monte Carlo permutation $p$-values (Phipson & Smyth 2010):
$$p_{\text{phase}} = \frac{1 + \#\{b : |T_S^{(b,\text{phase})}| \ge |T_S(u)|\}}{B + 1}, \qquad p_{\text{sign}} = \frac{1 + \#\{b : |T_S^{(b,\text{sign})}| \ge |T_S(u)|\}}{B + 1},$$
and identically $p_{\text{phase}}^{\text{band}}, p_{\text{sign}}^{\text{band}}$ for $T_{\text{band}}(u)$, together with standardized effect sizes $z = (T_{\text{obs}} - \mu_{\text{null}}) / \sigma_{\text{null}}$.

- **Pre-registered significance threshold:** $\alpha = 0.01$ (two-sided; with $B = 500$, minimum attainable $p = 1/501 \approx 0.0020 < \alpha$), and minimum effect-size floor $|z| \ge 3.0$ to guard against fragile marginal fluctuations.
- **Decision rule for $S \neq 0$ (support for H1 triad non-separability):**
  - **DETECTED ($S \neq 0$):** BOTH $p_{\text{phase}} < 0.01$ AND $p_{\text{sign}} < 0.01$ AND $|z_{\text{phase}}| \ge 3.0$ AND $|z_{\text{sign}}| \ge 3.0$ on the primary statistic $T_S(u)$, **AND** $p_{\text{phase}}^{\text{band}} < 0.01$ and $p_{\text{sign}}^{\text{band}} < 0.01$ on the co-primary band-averaged commutator $T_{\text{band}}(u)$.
  - **PARTIAL / INCONCLUSIVE:** Exactly one of ($T_S$, $T_{\text{band}}$) crosses $\alpha = 0.01$ and $|z| \ge 3.0$, or only one of the two surrogate nulls is rejected. Reported transparently as inconclusive, not as confirmed support.
  - **NULL ($S \approx 0$, weakens H1):** Neither $T_S(u)$ nor $T_{\text{band}}(u)$ passes the $\alpha = 0.01, |z| \ge 3.0$ criterion against both surrogate ensembles. **A null result on real JHTDB turbulence data explicitly weakens H1.**

---

## 5. Pre-Registered Validation Gate (Synthetic Fields)

Before running on real JHTDB data, the pipeline must satisfy all unit tests and pass the three synthetic validations:
1. **(a) Random-phase solenoidal Gaussian field** ($N = 32$, $E(k) \propto k^{-5/3}$): must return **NULL** ($p_{\text{phase}} > 0.05$, $p_{\text{sign}} > 0.05$, $S \approx 0$ within the surrogate uncertainty bound).
2. **(b) Spectrum-matched field with imposed triad phase coupling** ($N = 32$, identical $|\hat{u}(k)|$ to (a) with locked closed-triad phases in the analysis band): must return **DETECTED** ($p_{\text{phase}} < 0.01$, $p_{\text{sign}} < 0.01$, $|z| \ge 3.0$ on both $T_S$ and $T_{\text{band}}$, plus elevated $b^2_\parallel, b^2_\perp$).
3. **(c) Self-written forced 3D pseudo-spectral Navier–Stokes DNS** ($N = 48$, dealiased $2/3$-rule, constant-power isotropic low-$k$ forcing on $1 \le |k| \le 2$, integrated for multiple eddy turnovers until statistically stationary with verified forward cascade $\Pi > 0$): run the exact frozen decision rule and report the result honestly, whatever the outcome.

---

## Amendment 1 (4 Dec 2026 — Post-Validation, Pre-Data)

**Status and timing:** Written and frozen on **4 Dec 2026**, **after** completing the synthetic validation suite (`VALIDATION_RESULTS.md`) and **before** any real turbulence dataset (JHTDB `isotropic1024coarse` or any other DNS/experimental archive) was fetched, downloaded, or inspected. The original primary statistic $T_S$ and co-primary statistic $T_{\text{band}}$ (§4.1–§4.3) are retained **completely unchanged** and will be reported unmodified alongside the Amendment 1 co-primary statistic below.

### A1.1 Reason for Amendment (Algebraic Blindness of $T_S$ to the 3D Channel)
On synthetic validation case (c) (forced 3D pseudo-spectral Navier–Stokes DNS, $N = 48$, $\nu = 0.018$, $R_\lambda = 36.5$, $k_{\max}\eta = 1.03$), the simulated flow reached a statistically stationary forward energy cascade ($\Pi_{\text{mid}} = +4.79 \times 10^{-2} > 0$ across all stationary snapshots), yet the original primary statistic $T_S$ returned **NULL** ($p_{\text{phase}} = 0.4850$, $p_{\text{sign}} = 0.4830$). The preregistration's own algebra (§2.2) explains why:

1. For every triad $t$, the original separating scalar satisfies $\hat{s}(t) = 4\,\hat{t}_R(t)\,|\hat{Y}(t)|^2$, so the **sign** of $\hat{s}(t)$ comes **exclusively** from the in-plane ($\parallel, \parallel \to \parallel$) transfer amplitude $\hat{t}_R(t)$ — the 2D-like channel.
2. The 3D out-of-plane transfer amplitude $\hat{y}_I(t)$ (where $-2\hat{y}_I(t)$ is the dimensionless out-of-plane energy transfer into the high-$k$ leg $k_2$) enters $\hat{s}(t)$ **only** through the non-negative squared modulus $|\hat{Y}(t)|^2 = \hat{y}_R(t)^2 + \hat{y}_I(t)^2$, so its sign is algebraically invisible to $T_S$.
3. In 3D turbulence, the forward energy cascade is driven by 3D vortex stretching / out-of-plane triad transfer, whereas the repository's `Unification.RecordAnomaly` formalisation (`lean/mathlib/Unification/RecordAnomaly.lean`: `RecordAnomaly.zeitlin_no_dissipative_anomaly`, `RecordAnomaly.doubleCommTorus_no_dissipative_anomaly`, `RecordAnomaly.stretching_zero_2d`, `RecordAnomaly.galerkin_2d_enstrophy_antitone`, contrasted with `RecordAnomaly.stretchWitness`, `RecordAnomaly.stretching_positive_3d`, and `RecordAnomaly.stretching_positive_3d_not_antitone`) proves that the 2D planar channel has zero vortex stretching, non-increasing enstrophy, and vanishing dissipation as $\nu \to 0$ — i.e., the 2D channel writes no dissipative record.
4. Consequently, $T_S$ is blind by construction to the signed 3D out-of-plane channel that Hypothesis H1 is physically about.

### A1.2 Derivation of the 3D Out-of-Plane Separating Component and Exact Lean Status

**Exact status of existing Lean definitions:**
- In `lean/mathlib/Whole/SeparatingTest.lean`, `Whole.separatingTest M0 M1 M2 := M1 * adjugate M0 * M2 - M2 * adjugate M0 * M1` is defined for arbitrary square matrices, with non-simultaneous-diagonalisability proved in `Whole.separatingTest_simultaneous_diagonal` and `Whole.separatingTest_limit_real`.
- In `lean/mathlib/Unification/Triads.lean`, `Triads.symTriForm` is defined on arbitrary triples in `Triads.SolenoidalRealSpace T`, and the concrete witness uses `Triads.wBasisVal : Fin 2 → WaveVec → Vec3C` and `Triads.wProbeVal : Fin 3 → WaveVec → Vec3C` to build the three `2 × 2` real symmetric slices `Triads.nsSlicesR` (`nsSlicesR_zero`, `nsSlicesR_one`, `nsSlicesR_two`), yielding `Triads.nsSlicesR_separatingTest_eq` and `Triads.galerkin_separatingTest_ne_zero`.
- **Plain statement of algebraic obstruction on the existing three Lean slices:** No permutation or linear recombination of the existing three Lean slices $(\widehat{M}_0, \widehat{M}_1, \widehat{M}_2)$ (`Triads.nsSlicesR 0, 1, 2`) can carry the sign of $\hat{y}_I$. Because $\widehat{M}_0, \widehat{M}_1, \widehat{M}_2$ lie in the 3-dimensional space $\operatorname{Sym}_2(\mathbb{R})$ of symmetric $2 \times 2$ matrices and $\operatorname{Whole.separatingTest}(A, B, C)_{01}$ vanishes whenever any two arguments coincide ($A\operatorname{adj}(A) = (\det A)I$), it is the unique (up to scale) alternating trilinear form on $\operatorname{Sym}_2(\mathbb{R})$. Because `Triads.wProbeVal` spans one in-plane probe (`wProbeVal 1`) and two out-of-plane probes (`wProbeVal 0 - wProbeVal 1`, `wProbeVal 2`), every permutation of $(\widehat{M}_0, \widehat{M}_1, \widehat{M}_2)$ yields $\pm 4\,\hat{t}_R(t)\,|\hat{Y}(t)|^2$.

**Dual $2 \times 2$ slice construction using `Whole.separatingTest` and `Triads.symTriForm`:**
At probe wavevector $k_2$, the real space of solenoidal probe polarisations is 4-dimensional ($\mathbb{C}^2 \cong \mathbb{R}^4$). Keeping the **exact same** basis $(e_0, e_1)$ (`Triads.wBasisVal 0, 1`), the **exact same** polarized trilinear form `Triads.symTriForm`, and the two existing single-channel probes $p_1(k_2) = u_2^\parallel \hat{e}_2^\parallel$ (`Triads.wProbeVal 1`) and $p_2(k_2) = -i u_2^\perp \hat{n}$ (`Triads.wProbeVal 2`), we pair them with the in-plane quadrature probe
$$p_3(k_2) = -i\, u_2^\parallel \hat{e}_2^\parallel \quad \bigl(p_3(-k_2) = \overline{p_3(k_2)}\bigr),$$
the exact in-plane counterpart to `Triads.wProbeVal 2`. *(Note plainly: `Triads.wProbeVal` in `Unification/Triads.lean` currently indexes only `Fin 3`, so $p_3$ is **not** a named Lean definition in `Triads.lean`; it is an element of `Triads.SolenoidalRealSpace T` on the same 6-wavevector triad, evaluated by `Triads.symTriForm` and tested by `Whole.separatingTest`.)* Its normalised real symmetric $2 \times 2$ response slice is
$$\widehat{M}_3(t)_{ij} = \frac{\operatorname{Re}\bigl(\operatorname{symTriForm}(e_i, e_j, p_3)\bigr)}{W(t)}, \qquad \widehat{M}_3(t) = \begin{pmatrix} 2\hat{t}_I(t) & -\hat{t}_R(t) \\ -\hat{t}_R(t) & 0 \end{pmatrix}.$$
Applying `Whole.separatingTest` to the dual triple $(\widehat{M}_2(t), \widehat{M}_1(t), \widehat{M}_3(t))$ (one out-of-plane probe $p_2$, two in-plane probes $p_1, p_3$) yields:
$$\widehat{S}_\perp(t) := \operatorname{Whole.separatingTest}\bigl(\widehat{M}_2(t), \widehat{M}_1(t), \widehat{M}_3(t)\bigr) = \widehat{M}_1\operatorname{adj}(\widehat{M}_2)\widehat{M}_3 - \widehat{M}_3\operatorname{adj}(\widehat{M}_2)\widehat{M}_1 = \begin{pmatrix} 0 & \hat{s}_\perp(t) \\ -\hat{s}_\perp(t) & 0 \end{pmatrix},$$
with the exact closed-form identity
$$\hat{s}_\perp(t) = -4\,\hat{y}_I(t)\,|\widehat{T}_\parallel(t)|^2 = 2\,\bigl(-2\hat{y}_I(t)\bigr)\,|\widehat{T}_\parallel(t)|^2.$$

**Properties of $\hat{s}_\perp(t)$:**
1. **Exact sign of the 3D out-of-plane cascade channel:** Because $|\widehat{T}_\parallel(t)|^2 \ge 0$, $\hat{s}_\perp(t)$ carries the exact sign of the dimensionless 3D out-of-plane energy transfer $-2\hat{y}_I(t) = -(\widehat{M}_2(t))_{11}$ into $k_2$.
2. **Exact invariances and nulls:** $\widehat{M}_3(t)$ and $\hat{s}_\perp(t)$ are strictly invariant under $O(3)$ rotations/reflections (including $\hat{n} \to -\hat{n}$), spatial translations (`Triads.translate`, `Triads.triForm_translate_invariant`), and triad negation $(k_1, k_2, k_3) \mapsto (-k_1, -k_2, -k_3)$. They vanish identically on any purely 2D planar flow ($u^\perp = 0 \Rightarrow \widehat{M}_2 = 0$), on any collinear 1D shear flow (`PhaseCascade.collinear_separatingTest_eq_zero`), and on any simultaneously diagonalisable slice triple (`Whole.separatingTest_simultaneous_diagonal`, `Whole.separatingTest_limit_real`). Under `PhaseCascade.phaseSurrogate`, `PhaseCascade.rademacherSurrogate`, and `PhaseCascade.twoPointSymmetricEnsemble` (`SignSymmetricEnsemble`), $|\widehat{T}_\parallel(t)|^2$ is strictly invariant and $\mathbb{E}[\hat{s}_\perp(t)] = 0$ identically.

**Amendment 1 Co-Primary Statistic:**
$$T_{S,\perp}(u) = \frac{1}{N_T} \sum_{t=1}^{N_T} \hat{s}_\perp(t) = \bar{\widehat{S}}_{\perp, 01}(u).$$
*(We do **not** require the slice-averaged commutator $\operatorname{Whole.separatingTest}(\bar{\widehat{M}}_2, \bar{\widehat{M}}_1, \bar{\widehat{M}}_3)_{01} = -4\bar{\hat{y}}_I(\bar{\hat{t}}_R^2 + \bar{\hat{t}}_I^2)$ in the Amendment 1 decision rule, because multiplying by $|\bar{\widehat{T}}_\parallel|^2$ would re-introduce suppression whenever the mean 2D in-plane transfer vanishes.)*

**Instrumented Channel Diagnostics (Reported Alongside, Not Substituted for Co-Primary):**
For every analysed field (and multi-snapshot ensemble), report the per-triad empirical distribution (mean, std, median, quantiles, skewness, positive fraction) and dual-surrogate means against both null ensembles for:
- $\hat{t}_R(t)$ (in-plane transfer into $k_2$ is $2\hat{t}_R$),
- $\hat{y}_I(t)$ and $-2\hat{y}_I(t) = -(\widehat{M}_2(t))_{11}$ (primary 3D out-of-plane transfer into $k_2$, directly from existing Lean slice `Triads.nsSlicesR 2`),
- the complementary 3D out-of-plane transfer $-2\hat{y}'_I(t)$ ($Y_{31} = c_{31} u_3^\parallel u_1^\perp u_2^\perp / W$) and full normalised triad transfer into $k_2$, $\widehat{\mathcal{T}}_{k_2}(t) = \operatorname{Re}(\operatorname{triForm}(u, u, u_{\pm k_2}))/W(t) = 2\hat{t}_R(t) - 2\hat{y}_I(t) - 2\hat{y}'_I(t)$,
- $\hat{s}(t) = 4\hat{t}_R(t)|\hat{Y}(t)|^2$ (original primary $T_S$), and $\hat{s}_\perp(t) = -4\hat{y}_I(t)|\widehat{T}_\parallel(t)|^2$ (Amendment 1 co-primary $T_{S,\perp}$).

### A1.3 Decision Rule (Identical to §4.3)
Using the exact same $B = 500$ `PhaseCascade.phaseSurrogate` and $B = 500$ `PhaseCascade.rademacherSurrogate` null ensembles (seeds `100001` and `200001`), two-sided Phipson–Smyth permutation $p$-values, significance threshold $\alpha = 0.01$, and effect-size floor $|z| \ge 3.0$:
- **DETECTED ($S_\perp \neq 0$):** BOTH $p_{\text{phase}} < 0.01$ AND $p_{\text{sign}} < 0.01$ AND $|z_{\text{phase}}| \ge 3.0$ AND $|z_{\text{sign}}| \ge 3.0$ on $T_{S,\perp}(u)$.
- **PARTIAL / INCONCLUSIVE:** Exactly one of the two surrogate nulls crosses $\alpha = 0.01$ and $|z| \ge 3.0$.
- **NULL ($S_\perp \approx 0$):** Neither surrogate null crosses $\alpha = 0.01$ and $|z| \ge 3.0$.

Both the original verdict for $(T_S, T_{\text{band}})$ and the Amendment 1 verdict for $T_{S,\perp}$ will be reported side by side on every dataset. Because synthetic DNS validation shows that single-triad signal-to-noise ratios in 3D turbulence are small ($\mu/\sigma \sim 10^{-2}$), real-data evaluation on JHTDB `isotropic1024coarse` will report the frozen $N_T = 2{,}000$ triad sample and a pre-specified high-power sample ($N_T = 10{,}000$, seed `20261204`, plus multi-snapshot ensemble averaging if multiple independent timesteps are fetched), reporting both transparently.

### A1.4 Epistemic Scope: What a Detection Would and Would NOT Show
1. **What a detection would NOT show:** In any statistically stationary 3D turbulent flow with nonzero mean dissipation $\varepsilon > 0$ and forward energy cascade $\Pi > 0$, **Kolmogorov's 4/5 law** ($\langle (\delta u_\parallel(r))^3 \rangle = -\frac{4}{5}\varepsilon r$) and the exact cross-scale triad flux identity (`PhaseCascade.forward_cascade_exists_coherent_triad`) **already imply** a nonzero, sign-asymmetric third-order triad energy transfer that breaks phase-randomised and sign-symmetric symmetry. Therefore, detecting $T_{S,\perp} \neq 0$ (or $\langle -2\hat{y}_I \rangle \neq 0$ or $\langle \widehat{\mathcal{T}}_{k_2} \rangle \neq 0$) **does not establish Hypothesis H1 beyond established 3D turbulence physics.**
2. **Precisely what extra the separating form $\hat{s}_\perp = -4\hat{y}_I |\widehat{T}_\parallel|^2$ adds — and what it does not add:**
   - *What it adds:* (a) On each triad, $\hat{s}_\perp(t) \neq 0$ is literally a nonvanishing `Whole.separatingTest` commutator on three $2 \times 2$ response slices of `Triads.symTriForm`, certifying via `Whole.separatingTest_simultaneous_diagonal` and `Whole.separatingTest_limit_real` that $(\widehat{M}_2(t), \widehat{M}_1(t), \widehat{M}_3(t))$ cannot be simultaneously diagonalised (border rank $3 > 2$); (b) multiplying $-2\hat{y}_I(t)$ by $2|\widehat{T}_\parallel(t)|^2$ zeroes out both purely 2D triads ($Y = 0$) and purely out-of-plane triads ($T_\parallel = 0$), verifying that the signed 3D transfer occurs on triads where both the $\parallel$ and $\perp$ sectors of the $2 \times 2$ slice are simultaneously active.
   - *What it does **not** add (stated plainly):* Because $|\widehat{T}_\parallel(t)|^2$ is strictly non-negative, **phase-invariant**, and **sign-invariant** (unchanged by both `phaseSurrogate` and `rademacherSurrogate`), **every bit of phase/sign asymmetry that gives $\mathbb{E}[T_{S,\perp}] \neq 0$ comes solely from the third-order signed out-of-plane transfer $-2\hat{y}_I(t)$** (and any amplitude-transfer correlation with $|\widehat{T}_\parallel|^2$). Even if the in-plane modes had completely random phases, a positive mean 3D transfer $\mathbb{E}[-2\hat{y}_I] > 0$ with generic nonzero in-plane amplitudes automatically yields $\mathbb{E}[T_{S,\perp}] > 0$. Moreover, as proved in `lean/mathlib/Unification/TriadRank.lean` (`Triads.nsSliceTripleLaw_borderRank`, `Triads.nsPaddedLaw_cutSize`, `Triads.nsPaddedLaw_not_carriesWhole`), the $2 \times 2 \times 3$ triad response has border rank $3$ equal to its largest flattening rank, so **no $2 \times 2$ separating test on a single triad can certify rank excess over the largest cut (`CarriesWhole`)**.
3. **Summary of evidential weight:** Detecting $T_{S,\perp} \neq 0$ on real 3D turbulence is a **necessary consistency check** for H1's empirical triad-response picture (confirming coherent, sign-asymmetric, non-simultaneously-diagonalisable 3D cascade triads against random-phase, sign-symmetric, 2D, and collinear nulls), **not** an empirical separation of H1 from standard K41 / Navier–Stokes turbulence physics. Conversely, a well-powered **null** result on $T_{S,\perp}$ in the high-$R_\lambda$ JHTDB inertial range would still directly weaken H1.

## Amendment 2 (4 Dec 2026, after real-data run 1, before any further real data)

**Status and timing.** Written after JHTDB run 1 (`isotropic1024coarse`, frame 500; recorded in
`VALIDATION_RESULTS.md`: NULL on $T_S$, $T_{\text{band}}$, $T_{S,\perp}$, with the instrumented transfer channels
also null, so underpowered). Frozen and published before any other frame of any dataset is fetched. No
statistic below has been computed on any frame other than 500.

### A2.1 Reason
Run 1 used $N_T = 2000$ triads on one snapshot, 100× below the validation sample that detected $T_{S,\perp}$
(about $2\times10^5$ triad samples). The full triad transfer into $k_2$, which must be positive on average in a
forward cascade (the run measured a positive scale flux $\Pi(|k|^2 \le 196) = +0.089$), was itself undetected
($z \approx 0.05$). A test that cannot see the known cascade cannot speak to $H1$. This amendment adds a required
positive control and a sizing rule fixed in advance.

### A2.2 Frames (fixed by rule, by frame index of the JHTDB `getCutout` time axis, 1-based)
- **Calibration frames:** 100, 300, 500, 700, 900 (frame 500 is the run-1 field, reused here only for sizing).
- **Test frames:** 1100 + 100 j for j = 0, 1, …, M − 1, with M ≤ 40 (last possible frame 5000), M set by §A2.4.
  Calibration and test frames are disjoint; frame 500 is never a test frame.
- Each frame: the same cutout as run 1 (full domain, strides (4,4,4), 256³, axes reordered to $(x, y, z)$ with
  components permuted together; relative divergence at $|k| \le 24$ checked and reported per frame, and a frame
  with value above 0.02 is excluded before any statistic is computed and the exclusion is reported).

### A2.3 Statistics (unchanged) and pooling
$T_S$, $T_{\text{band}}$, $T_{S,\perp}$; band $k \in [4, 24]$; $\alpha = 0.01$ two-sided; $|z| \ge 3.0$; $B = 500$ phase
and $B = 500$ sign surrogates; seeds 20261204 (triads), 100001 (phase), 200001 (sign); decision rules §4.3 and
A1.3. **Change:** $N_T = 50{,}000$ triads per frame (one triad set from seed 20261204, shared by all frames).
**Pooling:** `evaluate_h1_ensemble`: the statistic is the mean over frames of the per-frame triad means (equal
$N_T$, so equal to the mean over all triad-frames); surrogates are drawn independently per frame and averaged
the same way. The frame-to-frame standard error is reported for every channel.

### A2.4 Positive control and sizing rule
**Control channel:** `transfer_full_k2` (full normalised triad transfer into $k_2$).
1. Fetch and analyse the 5 calibration frames at $N_T = 50{,}000$. Record the per-frame control means $m_i$,
   their mean $\bar m$ and standard deviation $s$, and the calibration null-based $z_{\text{cal}}$ (phase and sign).
2. For candidate $M$, the projected control z is
   $z(M) = \min\bigl(|\bar m| / (s/\sqrt{M}),\ \min(|z^{\text{phase}}_{\text{cal}}|, |z^{\text{sign}}_{\text{cal}}|)\sqrt{M/5}\bigr)$.
   **M is the smallest integer in [5, 40] with $z(M) \ge 5$.**
3. If no $M \le 40$ gives $z(M) \ge 5$, or $\bar m \le 0$, the H1 test on this dataset is reported as
   **INCONCLUSIVE (insufficient power)**; no test frame is fetched and $T_S$, $T_{S,\perp}$ are not evaluated.
4. **Hard cap:** at most 45 frames in total (5 calibration + 40 test), about 192 MiB each, so at most 8.5 GiB
   downloaded. Not fetched while the link is metered.

### A2.5 Gate on the test frames
On the pooled test frames, the control must itself be DETECTED (phase AND sign, $p < 0.01$, $|z| \ge 3$, positive
sign). If it is not, the run is reported as **INCONCLUSIVE**, and $T_S$, $T_{\text{band}}$, $T_{S,\perp}$ are reported
for the record but carry no verdict. Only if the control is detected do the §4.3 and A1.3 verdicts stand.

### A2.6 What the outcomes mean
A detection of $T_{S,\perp}$ with the control detected is, per A1.4, consistent with a forward cascade driven by
out-of-plane transfer and is a necessary consistency check for H1, not proof of it. A NULL on $T_{S,\perp}$ with
the control detected is a real negative for the Amendment 1 picture at this resolution and band, and will be
reported as such. INCONCLUSIVE says only that the assay lacks power on this archive.
