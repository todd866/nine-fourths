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
